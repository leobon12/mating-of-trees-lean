import MoT.SfcCone
import MoT.SfcInverse
import MoT.AncLen
import MoT.Sec23Records
import MoT.Pf.S21_H4Def

/-!
# Words of the border pieces of Sections 17 to 23

* `outPath`, `openHalf`, `beadTimes`: the half of side `e` at the time `a`, read outwards at the times `u ≥ 0` (the time `a + e.sign * u` of the
  curve); the traversal interval of a component. The clock is the one of `c`; for `quantumCurve` it is the quantum area.
* `BeadLift`, `HalfLift`: a component, or all of them, with a chart and with the curve lifted to the closed half-plane *in its clock*. This is
  the intrinsic half `η̂` of the text (report of Sections 21, 22, section 4). `IsBlock` and `IsHalf` say the same without the clock (`HalfLift.isHalf`).
* `SameHat`: two times have the same point of the intrinsic half. `OnBank`: a time is at the point of a bank at a given length.
* `bankOf`: the bank which the walk of colour `i` runs along: `i` in the future, `i.opp` in the past ("colours exchanged").
* `HalfRead`: how the curve reads the half (19.N19.3). `WallRead`: the walls along the banks (19.N19.1). `coveredUpTo`, `coveredFrom`, `extreme`, `ArmAt`: the boundary arcs of 19.N19.4.
* `recAt`, `incAt` (23.recAt): the record and the increments of `[s, s + d]` with labels and times relative to `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.SkB

/-! ## The half, read outwards in the clock of the curve -/

/-- The curve at the outward time `u` of the half of side `e` at `a`. For `u < 0` it is in the other half. -/
def outPath (c : Contour) (a : ℝ) (e : Side) (u : ℝ) : Sph := pt (c.η (a + e.sign * u))

/-- The open half; its components are the beads (for `k ≤ 2` there is one). -/
def openHalf (c : Contour) (a : ℝ) (e : Side) : Region := onSphere (win (halfImage c a e))

/-- The closed traversal interval of the component `V`, in outward time: the closure of the times at which the curve is in `V`. It is
`[o, d]` with `0 < o < d` for `2 < k`, and `[0, ∞)` for `k ≤ 2` (`HalfRead.thin`, `HalfRead.thick`). -/
def beadTimes (c : Contour) (a : ℝ) (e : Side) (V : Region) : Set ℝ := closure (outPath c a e ⁻¹' V)

/-- The bank of the half of side `e` along which the walk of colour `i` runs. -/
def bankOf (e i : Side) : Side := e.select i.opp i

/-! ## The intrinsic half -/

/-- `V` is a component of the half, `p` its field and its curve in the chart `F`, as in `IsBlock`, and `b` is the curve in this chart in the
clock of `c`: continuous on the closed traversal interval, in the closed half-plane, over the curve. `F` and `V` determine `b` on
`beadTimes`, because the curve is in the open component, where `F` is injective, at a dense set of these times. -/
structure BeadLift (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) (V : Region) (p : Dec hWin 1) (F : SphereMap)
    (b : ℝ → Sph) : Prop where
  comp : IsComp (openHalf c a e) V
  chart : ∃ x y, ChordChart F V x y
  field : p.1 = chg γ hWin (localCoord F) h
  start : (p.2 0).start = pt 0
  finish : (p.2 0).finish = pole
  trace : (p.2 0).trace = closure half
  block : (p.2 0).map F = (outward c a e).inBlock V
  cont : ContinuousOn b (beadTimes c a e V)
  maps : ∀ u ∈ beadTimes c a e V, b u ∈ closure half ∧ F (b u) = outPath c a e u

/-- The list `r` of the half (`IsHalf`) with the component, the chart and the timed curve of each entry. -/
structure HalfLift (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region)
    (F : ℕ → SphereMap) (b : ℕ → ℝ → Sph) : Prop where
  entry : ∀ n l p, r n = some (l, p) → l = (outward c a e).firstIn (V n) ∧ BeadLift γ h c a e (V n) p (F n) (b n)
  all : ∀ U, IsComp (openHalf c a e) U → ∃! n, (r n).isSome ∧ V n = U

/-- `η̂(u) = η̂(v)`: the outward times `u` and `v` have the same point of the intrinsic half. The closed traversal intervals are disjoint
(`HalfRead.disjoint`), so this is an equivalence; a time in none of them is equivalent to itself only. -/
def SameHat (c : Contour) (a : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (b : ℕ → ℝ → Sph) (u v : ℝ) : Prop :=
  u = v ∨ ∃ n, (r n).isSome ∧ u ∈ beadTimes c a e (V n) ∧ v ∈ beadTimes c a e (V n) ∧ b n u = b n v

/-- At the outward time `u` the intrinsic half is at the point of the bank `s` at length `y` from the start: either inside a traversal
interval, at a point of the open bank of this bead, or at a pinch, and then `y` is the total length of this bank of the beads closed by `u`.
The lengths are read in the charts of the list, `bankPos`, `bankTotal`. -/
def OnBank (γ : ℝ) (c : Contour) (a : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (b : ℕ → ℝ → Sph) (s : Side)
    (u y : ℝ) : Prop :=
  0 ≤ y ∧
  ((∃ n X, (r n).isSome ∧ u ∈ interior (beadTimes c a e (V n)) ∧ 0 < X ∧ b n u = realPt (s.sign * X) ∧
      bankPos γ (forget r) s n X = ENNReal.ofReal y) ∨
    ((∀ n, (r n).isSome → u ∉ interior (beadTimes c a e (V n))) ∧
      ENNReal.ofReal y = ∑' n, if (r n).isSome ∧ beadTimes c a e (V n) ⊆ Iic u then bankTotal γ (fieldAt (forget r) n) s else 0))

/-- `u` is a time of a running minimum of `z` on `[0, u]`, weak sense. -/
def IsRecord (z : ℝ → ℝ) (u : ℝ) : Prop := 0 ≤ u ∧ ∀ v ∈ Icc 0 u, z u ≤ z v

/-- The path of the half: the increments of colour `i` in outward time. -/
def halfZ (z : ℝ → ℝ × ℝ) (a : ℝ) (e i : Side) (u : ℝ) : ℝ := coord i (z (a + e.sign * u) - z a)

/-- The times of the half of side `e` at `a`. -/
def sideTimes (a : ℝ) (e : Side) : Set ℝ := e.select (Iic a) (Ici a)

/-! ## How the curve reads its half, and the arms of a walk in a bead -/

/-- The reading of a half by its curve: the traversal intervals, their order, the clock, and what the timed curve of a bead does. -/
structure HalfRead (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region)
    (b : ℕ → ℝ → Sph) : Prop where
  /-- the closed intervals of different beads are disjoint -/
  disjoint : ∀ n m, (r n).isSome → (r m).isSome → n ≠ m → Disjoint (beadTimes c a e (V n)) (beadTimes c a e (V m))
  /-- the beads are visited in the order of the labels -/
  order : ∀ n m, (r n).isSome → (r m).isSome →
    (lab r n < lab r m ↔ ∀ u ∈ beadTimes c a e (V n), ∀ v ∈ beadTimes c a e (V m), u < v)
  /-- `2 < k`: compact intervals, not beginning at the time zero, with infinitely many beads before each time -/
  thin : 2 < γ ^ 2 → (∀ n, (r n).isSome → ∃ o d, 0 < o ∧ o < d ∧ beadTimes c a e (V n) = Icc o d) ∧
    ∀ u > 0, {n | (r n).isSome ∧ beadTimes c a e (V n) ⊆ Iic u}.Infinite
  /-- `k ≤ 2`: one bead, for all times -/
  thick : γ ^ 2 ≤ 2 → ∃ n, (r n).isSome ∧ (∀ m, (r m).isSome → m = n) ∧ beadTimes c a e (V n) = Ici 0
  /-- each visit of the open bead is inside its interval -/
  visits : ∀ n, (r n).isSome → outPath c a e ⁻¹' V n ⊆ interior (beadTimes c a e (V n))
  /-- the times outside all open intervals are null -/
  null : volume (Ici 0 \ ⋃ n ∈ {n | (r n).isSome}, interior (beadTimes c a e (V n))) = 0
  /-- almost every time of the interval is in the open bead -/
  inside : ∀ n, (r n).isSome → volume (beadTimes c a e (V n) \ outPath c a e ⁻¹' V n) = 0
  /-- the closed bead is what the curve covers in its interval -/
  image : ∀ n, (r n).isSome → outPath c a e '' beadTimes c a e (V n) = closure (V n) \ {pole}
  /-- the timed curve covers the closed half-plane -/
  full : ∀ n, (r n).isSome → insert pole (b n '' beadTimes c a e (V n)) = closure half
  /-- it is at the opening mark only at the start -/
  opening : ∀ n, (r n).isSome → ∀ u ∈ beadTimes c a e (V n), b n u = pt 0 ↔ IsLeast (beadTimes c a e (V n)) u
  /-- and at the closing mark only at the end -/
  closing : ∀ n, (r n).isSome → ∀ u ∈ beadTimes c a e (V n), b n u = pole ↔ IsGreatest (beadTimes c a e (V n)) u
  /-- its clock is the area of the field in the chart -/
  clock : ∀ n l p, r n = some (l, p) → qArea γ p.1 = (volume.restrict (beadTimes c a e (V n))).map fun u => value (b n u)
  /-- the local time of the bead is the time since the opening -/
  local' : ∀ n, (r n).isSome → ∀ u ∈ beadTimes c a e (V n), filledIn γ h c a e (V n) u = u - sInf (beadTimes c a e (V n))
  /-- without the clock it is the curve of the list -/
  untimed : ∀ n l p, r n = some (l, p) → ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ioo 0 1) ∧ ContinuousOn τ (Ioo 0 1) ∧
    τ '' Ioo 0 1 = interior (beadTimes c a e (V n)) ∧ ∀ s ∈ Ioo (0 : ℝ) 1, (p.2 0).run s = b n (τ s)

/-- The wall `A` runs along the banks `s` of the listed beads (`r` the fields, `F` the charts): along the bead `n` during the time interval
`(α n, β n)`, in the order of the labels; the quantum length of the wall up to a bank point is the length of the bank of the whole chain up to
there, finite; and the rest of the wall has no length. -/
def WallRead (γ : ℝ) (h : PlaneField) (r : RawChain HField) (F : ℕ → SphereMap) (A : Curve) (s : Side) : Prop :=
  ∃ (α β : ℕ → ℝ) (u : ℕ → ℝ → ℝ),
    (∀ n, (r n).isSome → RunsAlong (F n) s A (α n) (β n) (u n) ∧
      ∀ X > 0, wallLen γ h A (Icc 0 (u n X)) = bankPos γ r s n X ∧ bankPos γ r s n X < ⊤) ∧
    (∀ n m, (r n).isSome → (r m).isSome → (lab r n < lab r m ↔ n ≠ m ∧ β n ≤ α m)) ∧
    wallLen γ h A (Icc 0 1 \ ⋃ n ∈ {n | (r n).isSome}, Ioo (α n) (β n)) = 0

/-- The part of the closed half-plane covered by the timed curve of the bead up to `u`. -/
def coveredUpTo (c : Contour) (a : ℝ) (e : Side) (V : Region) (b : ℝ → Sph) (u : ℝ) : Set Sph := b '' (beadTimes c a e V ∩ Iic u)

/-- The part covered from `u` on. -/
def coveredFrom (c : Contour) (a : ℝ) (e : Side) (V : Region) (b : ℝ → Sph) (u : ℝ) : Set Sph := b '' (beadTimes c a e V ∩ Ici u)

/-- `x_i(u)`: the extreme point, on the bank `s`, of the part of the bead covered up to `u`, as a distance from `0` in the chart. -/
def extreme (c : Contour) (a : ℝ) (e : Side) (V : Region) (b : ℝ → Sph) (s : Side) (u : ℝ) : ℝ :=
  sSup {x | 0 ≤ x ∧ realPt (s.sign * x) ∈ coveredUpTo c a e V b u}

/-- The walk of colour `i` from the time `u` of a bead, up to its merger with the walk of colour `i` from the time `a`, is the arc `α` in the
chart of the bead, from the present point to the extreme point `X = x_i(u)` on the bank `bankOf e i`; and the merger is the point of
the walk from `a` at the length of the bank point `X`. -/
structure ArmAt (γ : ℝ) (h : PlaneField) (c : Contour) (a : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region)
    (F : ℕ → SphereMap) (b : ℕ → ℝ → Sph) (n : ℕ) (u : ℝ) (i : Side) (α : ℝ → Sph) : Prop where
  pos : 0 < extreme c a e (V n) (b n) (bankOf e i) u
  bdd : BddAbove {x | 0 ≤ x ∧ realPt ((bankOf e i).sign * x) ∈ coveredUpTo c a e (V n) (b n) u}
  cont : ContinuousOn α (Icc 0 ((walk (γ ^ 2) c (a + e.sign * u) i).merger (walk (γ ^ 2) c a i)).1)
  maps : ∀ v ∈ Icc 0 ((walk (γ ^ 2) c (a + e.sign * u) i).merger (walk (γ ^ 2) c a i)).1,
    α v ∈ closure half ∧ F n (α v) = (walk (γ ^ 2) c (a + e.sign * u) i).run v
  start : α 0 = b n u
  finish : α ((walk (γ ^ 2) c (a + e.sign * u) i).merger (walk (γ ^ 2) c a i)).1 =
    realPt ((bankOf e i).sign * extreme c a e (V n) (b n) (bankOf e i) u)
  prefix' : wallLen γ h (walk (γ ^ 2) c a i) (Icc 0 ((walk (γ ^ 2) c (a + e.sign * u) i).merger (walk (γ ^ 2) c a i)).2) =
    bankPos γ (forget r) (bankOf e i) n (extreme c a e (V n) (b n) (bankOf e i) u)

/-! ## 23.recAt: records with relative labels -/

/-- The record of the curve on `[s, s + d]` with the labels `s + q`, `q` rational: an instance of `intervalRec`. -/
def recAt (s d : ℝ) (η : ℝ → ℂ) : ℚ × ℚ × ℚ → OnePoint ℂ := Sec23.intervalRec (fun q : ℚ => s + (q : ℝ)) s (s + d) η

/-- The increments on `[s, s + d]` in relative time: `u ↦ z (s + u) - z s`, zero for `u ≤ 0`, constant for `u ≥ d`. -/
def incAt (s d : ℝ) (z : C(ℝ, ℝ × ℝ)) : C(ℝ, ℝ × ℝ) := Sec23.incr 0 d (z.comp ⟨fun u => s + u, by fun_prop⟩)

theorem recAt_zero (d : ℝ) (η : ℝ → ℂ) : recAt 0 d η = Sec23.intervalRec (fun q : ℚ => (q : ℝ)) 0 d η := by
  simp [recAt]

/-- The value of the relative increments. -/
theorem incAt_apply {s d u : ℝ} (hu : u ∈ Icc 0 d) (z : C(ℝ, ℝ × ℝ)) : incAt s d z u = z (s + u) - z s := by
  simp [incAt, Sec23.incr, min_eq_left hu.2, max_eq_right hu.1]

/-! ## First tests -/

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side}

theorem BeadLift.isBlock {V : Region} {p : Dec hWin 1} {F : SphereMap} {b : ℝ → Sph} (H : BeadLift γ h c a e V p F b) :
    IsBlock γ h (outward c a e) V p := by
  obtain ⟨x, y, hF⟩ := H.chart
  exact ⟨F, x, y, hF, H.field, H.start, H.finish, H.trace, H.block⟩

/-- The timed list is a list of the half. -/
theorem HalfLift.isHalf {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}
    (H : HalfLift γ h c a e r V F b) : IsHalf γ h c a e r :=
  ⟨V, fun n l p hn => ⟨(H.entry n l p hn).2.comp, (H.entry n l p hn).1, (H.entry n l p hn).2.isBlock⟩, H.all⟩

/-- If every block has a timed lift, every list of the half has one. -/
theorem exists_halfLift (hL : ∀ V p, IsComp (openHalf c a e) V → IsBlock γ h (outward c a e) V p → ∃ F b, BeadLift γ h c a e V p F b)
    {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c a e r) : ∃ V F b, HalfLift γ h c a e r V F b := by
  obtain ⟨V, h1, h2⟩ := hr
  have key : ∀ n, ∃ (F : SphereMap) (b : ℝ → Sph), ∀ l p, r n = some (l, p) → BeadLift γ h c a e (V n) p F b := by
    intro n
    rcases hn : r n with _ | ⟨l, p⟩
    · exact ⟨id, fun _ => pole, fun l p h => by simp at h⟩
    · obtain ⟨F, b, H⟩ := hL (V n) p (h1 n l p hn).1 (h1 n l p hn).2.2
      refine ⟨F, b, fun l' p' h => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h)
      exact H
  choose F b H using key
  exact ⟨V, F, b, fun n l p hn => ⟨(h1 n l p hn).2.1, H n l p hn⟩, h2⟩

theorem SameHat.symm {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {b : ℕ → ℝ → Sph} {u v : ℝ} (H : SameHat c a e r V b u v) :
    SameHat c a e r V b v u := by
  rcases H with rfl | ⟨n, h1, h2, h3, h4⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨n, h1, h3, h2, h4.symm⟩

/-- Equal points of the intrinsic half are equal points of the plane. -/
theorem SameHat.eq {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}
    (H : HalfLift γ h c a e r V F b) {u v : ℝ} (hs : SameHat c a e r V b u v) :
    c.η (a + e.sign * u) = c.η (a + e.sign * v) := by
  rcases hs with rfl | ⟨n, h1, h2, h3, h4⟩
  · rfl
  · obtain ⟨⟨l, p⟩, hn⟩ := Option.isSome_iff_exists.1 h1
    have hm := (H.entry n l p hn).2.maps
    have := (hm u h2).2.symm.trans ((congrArg (F n) h4).trans (hm v h3).2)
    exact OnePoint.coe_injective this

theorem mem_sideTimes {t : ℝ} : t ∈ sideTimes a e ↔ ∃ u, 0 ≤ u ∧ t = a + e.sign * u := by
  cases e
  · refine ⟨fun h => ⟨a - t, sub_nonneg.2 h, by simp [Side.sign]⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    show _ ≤ a
    simp [Side.sign, hu]
  · refine ⟨fun h => ⟨t - a, sub_nonneg.2 h, by simp [Side.sign]⟩, ?_⟩
    rintro ⟨u, hu, rfl⟩
    show a ≤ _
    simp [Side.sign, hu]

end MoT.SkB
