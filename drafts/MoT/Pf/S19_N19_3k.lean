import MoT.Pf.S19_N19_3j
import IGBlueprint.S36Jordan

/-!
# 19.N19.3: filling the beads of two chains of surfaces by independent chords

The law of the two filled chains depends only on the law of the two chains of fields, through their surfaces. This
is the clause `decorationLaw` of Proposition 19.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_3

/-- A decorated wedge of any weight is the wedge averaged against the filling kernel. -/
theorem decorated_eq {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) (W : ℝ) :
    (rawDecorated γ W (fillLaw γ)).map (beads γ) = (wedge γ W).bind (chainKer γ) := by
  have ha : Measurable (attach (U := hWin) (n := 1)) :=
    MoT.Pf.S19_N19_2.measurable_attach (w := Prod.fst) (u := Prod.snd) measurable_fst measurable_snd
  unfold rawDecorated wedge
  rw [asProb_eq (fillLaw γ), Measure.map_map (measurable_beads γ 1) ha,
    map_prod_eq_bind (F := beads γ ∘ attach) _ _ (measurable_beads_attach γ),
    bind_map_comp _ (measurable_plainBeads γ) (measurable_chainKer h36)]
  exact congrArg _ (funext fun c => map_beads_attach h36 c)

/-- Two chains of surfaces with the law of two independent wedges of weight `W`, filled independently. -/
theorem map_pair_weight {γ : ℝ} (h36 : intrinsicPlain (dual (γ ^ 2)) (plainFill (dual (γ ^ 2)))) (W : ℝ)
    (lam : Measure (RawChain HField × RawChain HField)) [IsProbabilityMeasure lam]
    (hlam : lam.map (fun c => (plainBeads γ c.1, plainBeads γ c.2)) = (wedge γ W).prod (wedge γ W)) :
    (lam.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (fun q => (beads γ (attach (q.1.1, fun n => q.2 (Side.left, n))),
          beads γ (attach (q.1.2, fun n => q.2 (Side.right, n))))) =
      ((rawDecorated γ W (fillLaw γ)).map (beads γ)).prod ((rawDecorated γ W (fillLaw γ)).map (beads γ)) := by
  set N := Measure.infinitePi fun _ : ℕ => fillLaw γ with hN
  have hb := measurable_beads_attach γ
  have hF : Measurable fun q : (RawChain HField × RawChain HField) × (Side × ℕ → Fin 1 → Curve) =>
      (beads γ (attach (q.1.1, fun n => q.2 (Side.left, n))),
        beads γ (attach (q.1.2, fun n => q.2 (Side.right, n)))) := by
    refine Measurable.prodMk (hb.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) ?_))
      (hb.comp (Measurable.prodMk (measurable_snd.comp measurable_fst) ?_))
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp measurable_snd
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp measurable_snd
  have h1 : ∀ c : RawChain HField × RawChain HField,
      (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ).map
          (fun b => (beads γ (attach (c.1, fun n => b (Side.left, n))),
            beads γ (attach (c.2, fun n => b (Side.right, n))))) =
        (chainKer γ (plainBeads γ c.1)).prod (chainKer γ (plainBeads γ c.2)) := by
    intro c
    have m1 : Measurable fun b : ℕ → Fin 1 → Curve => beads γ (attach (c.1, b)) :=
      hb.comp measurable_prodMk_left
    have m2 : Measurable fun b : ℕ → Fin 1 → Curve => beads γ (attach (c.2, b)) :=
      hb.comp measurable_prodMk_left
    have m3 : Measurable fun b : Side × ℕ → Fin 1 → Curve =>
        (fun n => b (Side.left, n), fun n => b (Side.right, n)) :=
      (measurable_pi_iff.2 fun n => measurable_pi_apply _).prodMk
        (measurable_pi_iff.2 fun n => measurable_pi_apply _)
    rw [← map_beads_attach h36 c.1, ← map_beads_attach h36 c.2, Measure.map_prod_map _ _ m1 m2,
      ← infinitePi_sides (fillLaw γ), Measure.map_map (m1.prodMap m2) m3]
    rfl
  have hk : Measurable fun d : Chain (Bead γ) × Chain (Bead γ) => (chainKer γ d.1).prod (chainKer γ d.2) :=
    measurable_prod_kernels (measurable_chainKer h36) (measurable_chainKer h36)
  have hp : Measurable fun c : RawChain HField × RawChain HField => (plainBeads γ c.1, plainBeads γ c.2) :=
    ((measurable_plainBeads γ).comp measurable_fst).prodMk ((measurable_plainBeads γ).comp measurable_snd)
  rw [map_prod_eq_bind _ _ hF, decorated_eq h36,
    prod_bind_bind _ _ (measurable_chainKer h36) (measurable_chainKer h36), ← hlam, bind_map_comp _ hp hk]
  exact congrArg _ (funext h1)

/-- **Proposition 19.1, the filling.** Filling the beads by independent chords gives a law of chains which depends
only on the law of the chains of fields. -/
theorem decorationLaw (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (W : ℝ) (_hW : 0 < W) (ν : Measure (Side → RawChain HField))
    [IsProbabilityMeasure ν]
    (hν : ν.map (fun x => (plainBeads γ (x .left), plainBeads γ (x .right))) = (wedge γ W).prod (wedge γ W)) :
    (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (fun q => (beads γ (attach (q.1 .left, fun n => q.2 (.left, n))),
          beads γ (attach (q.1 .right, fun n => q.2 (.right, n))))) =
      (((rawDecorated γ W (fillLaw γ)).map (beads γ)).prod ((rawDecorated γ W (fillLaw γ)).map (beads γ))) := by
  have h4 : 4 < dual (γ ^ 2) := by
    have h0 : 0 < γ ^ 2 := pow_pos hγ.1 2
    unfold dual
    rw [lt_div_iff₀ h0]
    nlinarith [hγ.1, hγ.2]
  have h36 := (IGBlueprint.n36_2 (dual (γ ^ 2)) h4).1
  have hpair : Measurable fun x : Side → RawChain HField => (x .left, x .right) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  set lam := ν.map (fun x => (x .left, x .right)) with hlam
  have : IsProbabilityMeasure lam := by
    rw [hlam]
    exact (Measure.isProbabilityMeasure_map_iff hpair.aemeasurable).2 inferInstance
  have hp : Measurable fun c : RawChain HField × RawChain HField => (plainBeads γ c.1, plainBeads γ c.2) :=
    ((measurable_plainBeads γ).comp measurable_fst).prodMk ((measurable_plainBeads γ).comp measurable_snd)
  have hl : lam.map (fun c => (plainBeads γ c.1, plainBeads γ c.2)) = (wedge γ W).prod (wedge γ W) := by
    rw [hlam, Measure.map_map hp hpair]
    exact hν
  have hb := measurable_beads_attach γ
  have hF : Measurable fun q : (RawChain HField × RawChain HField) × (Side × ℕ → Fin 1 → Curve) =>
      (beads γ (attach (q.1.1, fun n => q.2 (Side.left, n))),
        beads γ (attach (q.1.2, fun n => q.2 (Side.right, n)))) := by
    refine Measurable.prodMk (hb.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) ?_))
      (hb.comp (Measurable.prodMk (measurable_snd.comp measurable_fst) ?_))
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp measurable_snd
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply _).comp measurable_snd
  rw [← map_pair_weight h36 W lam hl, hlam]
  have hm : Measurable (Prod.map (fun x : Side → RawChain HField => (x .left, x .right))
      (id : (Side × ℕ → Fin 1 → Curve) → _)) := hpair.prodMap measurable_id
  have e : (ν.map (fun x => (x .left, x .right))).prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ) =
      (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (Prod.map (fun x : Side → RawChain HField => (x .left, x .right)) id) := by
    rw [← Measure.map_prod_map _ _ hpair measurable_id, Measure.map_id]
  rw [e, Measure.map_map hF hm]
  rfl

end MoT.Pf.S19_N19_3
