import Lean
/-! Probe of the frozen-statement check. `lean --run Probe.lean MODULES NAMES SKIP OUT`.
It loads the compiled modules as data (no `import`, so no syntax, macro or initializer of the package runs here) and
writes JSON lines: `e` shared subterms (children first), `F` frozen names, `C` constants used by their statements,
`T` `sorryAx` in one of them, `A` axioms declared outside the skipped libraries, `END` last. `check.py` hashes. -/
open Lean

def std : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def nj : Name → Array Json
  | .anonymous => #[]
  | .str p s => (nj p).push (.str s)
  | .num p n => (nj p).push (toJson n)

def nm (n : Name) : Json := .arr (nj n)

partial def lv : Level → Json
  | .zero => .str "0"
  | .succ l => .arr #["S", lv l]
  | .max a b => .arr #["M", lv a, lv b]
  | .imax a b => .arr #["I", lv a, lv b]
  | .param n => .arr #["P", nm n]
  | .mvar _ => .str "?"

def emit (h : IO.FS.Handle) (j : Array Json) : IO Unit := h.putStrLn (Json.arr j).compress

/-- Number of a subterm; a new one is written after its children. Bound variable names are not written. -/
partial def ex (h : IO.FS.Handle) (e : Expr) : StateRefT (Std.HashMap Expr Nat) IO Nat := do
  if let .mdata _ b := e then return ← ex h b
  if let some i := (← get)[e]? then return i
  let node : Array Json ← match e with
    | .bvar i => pure #["b", toJson i]
    | .sort l => pure #["s", lv l]
    | .const n ls => pure #["c", nm n, .arr (ls.map lv).toArray]
    | .app f a => pure #["a", toJson (← ex h f), toJson (← ex h a)]
    | .lam _ t b _ => pure #["l", toJson (← ex h t), toJson (← ex h b)]
    | .forallE _ t b _ => pure #["p", toJson (← ex h t), toJson (← ex h b)]
    | .letE _ t v b _ => pure #["t", toJson (← ex h t), toJson (← ex h v), toJson (← ex h b)]
    | .lit (.natVal n) => pure #["n", .str (toString n)]
    | .lit (.strVal s) => pure #["q", .str s]
    | .proj s i b => pure #["j", nm s, toJson i, toJson (← ex h b)]
    | _ => throw (IO.userError "free or meta variable in a stored declaration")
  let i := (← get).size
  emit h (#[Json.str "e", toJson i] ++ node)
  modify (·.insert e i)
  return i

def value (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo d => some d.value
  | .opaqueInfo d => some d.value
  | _ => none

/-- Kind, and the data besides type and value that change the meaning. -/
def shape : ConstantInfo → String × Json
  | .defnInfo d => ("def", .str (match d.safety with | .safe => "safe" | .unsafe => "unsafe" | .partial => "partial"))
  | .thmInfo _ => ("theorem", .null)
  | .axiomInfo _ => ("axiom", .null)
  | .opaqueInfo d => ("opaque", toJson d.isUnsafe)
  | .inductInfo d => ("inductive", .arr #[toJson d.numParams, toJson d.numIndices, .arr (d.all.map nm).toArray,
      .arr (d.ctors.map nm).toArray, toJson d.isUnsafe])
  | .ctorInfo d => ("constructor", .arr #[nm d.induct, toJson d.cidx, toJson d.numParams, toJson d.numFields])
  | .recInfo d => ("recursor", toJson d.k)
  | .quotInfo _ => ("quot", .null)

def links : ConstantInfo → List Name
  | .inductInfo d => d.all ++ d.ctors
  | .ctorInfo d => [d.induct]
  | .recInfo d => d.all
  | _ => []

/-- What a statement uses through `ci`: type, value of a definition, constructors. Never the proof of a theorem. -/
def uses (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (value ci).elim #[] (·.getUsedConstants) ++ (links ci).toArray

/-- Everything `ci` rests on, proofs included. -/
def rests (ci : ConstantInfo) : Array Name :=
  ci.type.getUsedConstants ++ (ci.value? (allowOpaque := true)).elim #[] (·.getUsedConstants) ++ (links ci).toArray

/-- Statement closure, breadth first, remembering who asked for each constant; writes its `C` records. -/
def statements (h : IO.FS.Handle) (env : Environment) (isOwn : Name → Bool) (names : Array Name) :
    StateRefT (Std.HashMap Expr Nat) IO (Array Name) := do
  let mut queue : Array (Name × Name) := names.map fun n => (n, .anonymous)
  let mut seen : NameSet := {}
  let mut cone : Array Name := #[]
  let mut k := 0
  while k < queue.size do
    let (n, parent) := queue[k]!
    k := k + 1
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    unless isOwn n do continue
    cone := cone.push n
    let t ← ex h ci.type
    let v : Json ← match value ci with
      | some e => pure (toJson (← ex h e))
      | none => pure .null
    let (kind, extra) := shape ci
    emit h #["C", nm n, .str kind, .arr (ci.levelParams.map nm).toArray, toJson t, v, extra, nm parent]
    for c in uses ci do
      unless seen.contains c do queue := queue.push (c, n)
  return cone

def main (args : List String) : IO Unit := do
  let [modFile, nameFile, skipDirs, outFile] := args | throw (IO.userError "usage: MODULES NAMES SKIP OUT")
  let sys ← findSysroot
  initSearchPath sys
  let read := fun (f : String) => return ((← IO.FS.lines f).filter (· != "")).map (·.toName)
  let mods ← read modFile
  let names ← read nameFile
  let env ← importModules (mods.map ({ module := · })) {} (trustLevel := 1024)
  let mut skipped : Array String := #[(← IO.FS.realPath sys).toString ++ "/"]
  for d in (← IO.FS.lines skipDirs) do
    if ← System.FilePath.pathExists d then skipped := skipped.push ((← IO.FS.realPath d).toString ++ "/")
  let mut own : Array Bool := #[]
  for m in env.header.moduleNames do
    let p := (← IO.FS.realPath (← findOLean m)).toString
    own := own.push !(skipped.any fun s => s.isPrefixOf p)
  let isOwn := fun (c : Name) => (env.getModuleIdxFor? c).elim false fun i => own[i.toNat]!
  let h ← IO.FS.Handle.mk outFile .write
  let cone ← (statements h env isOwn names).run' {}
  -- Which non-standard axioms each constant rests on: collect the edges, then push the axioms backwards.
  let mut users : Std.HashMap Name (Array Name) := {}
  let mut bad : Std.HashMap Name NameSet := {}
  let mut work : Array (Name × Name) := #[]
  let mut stack : Array Name := names ++ cone
  let mut done : NameSet := {}
  while stack.size > 0 do
    let n := stack.back!
    stack := stack.pop
    if done.contains n then continue
    done := done.insert n
    let some ci := env.find? n | continue
    if ci matches .axiomInfo _ then
      unless std.contains n do work := work.push (n, n)
    unless isOwn n do continue
    for c in rests ci do
      if isOwn c then
        users := users.alter c fun o => some ((o.getD #[]).push n)
        stack := stack.push c
      else if (env.find? c).any (· matches .axiomInfo _) && !std.contains c then
        work := work.push (n, c)
  while work.size > 0 do
    let (n, a) := work.back!
    work := work.pop
    let have_ := bad.getD n {}
    if have_.contains a then continue
    bad := bad.insert n (have_.insert a)
    for u in users.getD n #[] do work := work.push (u, a)
  let axioms := fun (n : Name) => Json.arr (((bad.getD n {}).toList.map toString).toArray.qsort (· < ·) |>.map Json.str)
  for n in names do
    match env.find? n with
    | some ci => emit h #["F", nm n, .str (shape ci).1, axioms n, toJson (isOwn n)]
    | none => emit h #["F", nm n, .null, .arr #[], toJson false]
  for n in cone do
    let some ci := env.find? n | continue
    let direct := (uses ci).contains ``sorryAx
    if direct || (!(ci matches .thmInfo _) && (bad.getD n {}).contains ``sorryAx) then emit h #["T", nm n]
  for i in [0:env.header.moduleNames.size] do
    unless own[i]! do continue
    for n in env.header.moduleData[i]!.constNames do
      if (env.find? n).any (· matches .axiomInfo _) then emit h #["A", nm n]
  emit h #["END", toJson cone.size, toJson names.size]
  h.flush
