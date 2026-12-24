import MoT.S24N6CF
import MoT.S04J0B

/-!
# 24.N6b1, part I: the right side of the prefix formula is an integral against a product measure

`alp`: the law of the tagged bead with its mark, `e^{-x} n(dB) ν_{B,right}(dz)`; `kap`: the law of one remaining chain, `∫ e^{-Φa} da` of the law of the prefix of length
`a` of the tilted Poisson chain; neither is normalized.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a

instance : Inhabited (ℝ × Dec hWin 1) := ⟨(0, (0, fun _ => default))⟩

theorem leb_eq : (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal = leb := by
  rw [leb, Measure.restrict_congr_set Ioi_ae_eq_Ici]

/-- A Poisson list has a Poisson point measure also with labels in `ℝ≥0`. -/
theorem isPoisson_pts {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → Lst} {n : Measure (Dec hWin 1)} [SigmaFinite n]
    (h : IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod n) P) : IsPoisson (fun x => pts (r x)) (leb.prod n) P := by
  have h1 := isPoisson_map h measurable_down
  have e := Measure.map_prod_map (volume.restrict (Ioi (0 : ℝ))) n measurable_real_toNNReal measurable_id
  rw [Measure.map_id, leb_eq] at e
  rw [e]; exact h1

/-- The tilted intensity. -/
def tn (γ : ℝ) (n : Measure (Dec hWin 1)) : Measure (Dec hWin 1) := n.withDensity fun b => nexp (leftLen γ b)

theorem measurable_wt (γ : ℝ) : Measurable fun b : Dec hWin 1 => nexp (leftLen γ b) := POIA.measurable_nexp.comp (measurable_leftLen γ).coe_nnreal_ennreal

variable (γ : ℝ) (n : Measure (Dec hWin 1)) [SigmaFinite n]

instance : SigmaFinite (tn γ n) := SigmaFinite.withDensity_of_ne_top (.of_forall fun _ => nexp_ne_top _)

/-- The law of the tilted list. -/
def Pt : Measure Lst := poissonSeq (S04J0.labelled (tn γ n))

instance : IsProbabilityMeasure (Pt γ n) := by unfold Pt; infer_instance

theorem poisson_Pt : IsPoisson pts (leb.prod (n.withDensity fun b => nexp (leftLen γ b))) (Pt γ n) :=
  isPoisson_pts (n := tn γ n) (r := fun r => r) (S04J0.isPoisson_poissonSeq _)

theorem pos_Pt : ∀ᵐ r ∂Pt γ n, ∀ m, occ r m → 0 < lab r m := by
  filter_upwards [S04J0.ae_mark (tn γ n) (p := fun _ => True) (.of_forall fun _ => trivial)] with r hr m hm
  exact (hr m _ _ (eq_some hm)).1

/-- The unnormalized law of a remaining chain. -/
def kap (Φ : ℝ≥0∞) : Measure (Measure (ℝ × Dec hWin 1)) := ((leb.withDensity fun a => nexp (Φ * a)).prod (Pt γ n)).map fun q => part q.2 0 q.1

instance (Φ : ℝ≥0∞) : SigmaFinite (leb.withDensity fun a : ℝ≥0 => nexp (Φ * a)) :=
  SigmaFinite.withDensity_of_ne_top (.of_forall fun _ => nexp_ne_top _)

instance (Φ : ℝ≥0∞) : SFinite (kap γ n Φ) := by unfold kap; infer_instance

theorem measurable_rate (Φ : ℝ≥0∞) : Measurable fun a : ℝ≥0 => nexp (Φ * a) := POIA.measurable_nexp.comp (measurable_coe_nnreal_ennreal.const_mul Φ)

section

attribute [local irreducible] part

theorem measurable_pre : Measurable fun q : ℝ≥0 × Lst => part q.2 0 q.1 := Measurable.part measurable_snd measurable_const measurable_fst.coe_nnreal_real

theorem lintegral_kap (Φ : ℝ≥0∞) {g : Measure (ℝ × Dec hWin 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ m, g m ∂kap γ n Φ = ∫⁻ a, nexp (Φ * a) * ∫⁻ r, g (part r 0 a) ∂Pt γ n ∂leb := by
  have h : Measurable fun q : ℝ≥0 × Lst => g (part q.2 0 q.1) := hg.comp measurable_pre
  rw [kap, lintegral_map hg measurable_pre, lintegral_prod _ h.aemeasurable]
  exact lintegral_withDensity_eq_lintegral_mul _ (measurable_rate Φ) h.lintegral_prod_right'

/-- Two independent chains, in the order of the integrals of 24.N6a. -/
theorem lintegral_kap₂ (Φ : ℝ≥0∞) {g : Measure (ℝ × Dec hWin 1) × Measure (ℝ × Dec hWin 1) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ a, ∫⁻ a', nexp (Φ * ((a : ℝ≥0∞) + a')) * ∫⁻ r, ∫⁻ r', g (part r 0 a, part r' 0 a') ∂Pt γ n ∂Pt γ n ∂leb ∂leb =
      ∫⁻ q, g q ∂(kap γ n Φ).prod (kap γ n Φ) := by
  rw [lintegral_prod _ hg.aemeasurable, lintegral_kap γ n Φ hg.lintegral_prod_right']
  refine lintegral_congr fun a => ?_
  have h1 : Measurable fun q : (Lst × ℝ≥0) × Lst => g (part q.1.1 0 a, part q.2 0 q.1.2) :=
    hg.comp ((Measurable.part measurable_fst.fst measurable_const measurable_const).prodMk
      (Measurable.part measurable_snd measurable_const measurable_fst.snd.coe_nnreal_real))
  have h2 : Measurable fun q : Lst × ℝ≥0 => nexp (Φ * q.2) * ∫⁻ r', g (part q.1 0 a, part r' 0 q.2) ∂Pt γ n :=
    ((measurable_rate Φ).comp measurable_snd).mul h1.lintegral_prod_right'
  have h3 : ∀ r : Lst, ∫⁻ m', g (part r 0 a, m') ∂kap γ n Φ = ∫⁻ a', nexp (Φ * a') * ∫⁻ r', g (part r 0 a, part r' 0 a') ∂Pt γ n ∂leb := fun r =>
    lintegral_kap γ n Φ (hg.comp (measurable_const.prodMk measurable_id))
  simp only [h3]
  rw [lintegral_lintegral_swap (f := fun (r : Lst) (a' : ℝ≥0) => nexp (Φ * a') * ∫⁻ r', g (part r 0 a, part r' 0 a') ∂Pt γ n) h2.aemeasurable,
    ← lintegral_const_mul' _ _ (nexp_ne_top _)]
  refine lintegral_congr fun a' => ?_
  rw [lintegral_const_mul' _ _ (nexp_ne_top _), mul_add, nexp_add, mul_assoc]

/-- The unnormalized law of the tagged bead with its mark. -/
def alp (κ : Kernel HField ℝ) : Measure (Dec hWin 1 × ℝ) := (tn γ n).compProd (κ.comap Prod.fst measurable_fst)

/-- **The right side of 24.N6a** for `Fun κ G`. -/
theorem prefix_integral (κ : Kernel HField ℝ) [IsSFiniteKernel κ] (Φ : ℝ≥0∞) {G : Val → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ b, nexp (leftLen γ b) * ∫⁻ a, ∫⁻ a', nexp (Φ * ((a : ℝ≥0∞) + a')) *
        ∫⁻ r, ∫⁻ r', Fun κ G (chainBefore (pts r) a) b (chainBefore (pts r') a') ∂Pt γ n ∂Pt γ n ∂leb ∂leb ∂n =
      ∫⁻ v, G v ∂(alp γ n κ).prod ((kap γ n Φ).prod (kap γ n Φ)) := by
  have hR : Measurable fun p : Dec hWin 1 × ℝ => ∫⁻ q, G (p, q) ∂(kap γ n Φ).prod (kap γ n Φ) := hG.lintegral_prod_right'
  have hR2 : Measurable fun b : Dec hWin 1 => ∫⁻ x, ∫⁻ q, G ((b, x), q) ∂(kap γ n Φ).prod (kap γ n Φ) ∂(κ.comap Prod.fst measurable_fst) b :=
    hR.lintegral_kernel_prod_right'
  rw [lintegral_prod _ hG.aemeasurable, alp, Measure.lintegral_compProd hR, tn,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_wt γ) hR2]
  refine lintegral_congr fun b => ?_
  rw [Pi.mul_apply]
  congr 1
  have h1 : Measurable fun q : (Measure (ℝ × Dec hWin 1) × Measure (ℝ × Dec hWin 1)) × ℝ => G ((b, q.2), q.1) :=
    hG.comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst)
  let κb : Measure ℝ := κ b.1
  have h2 : Measurable fun q : Measure (ℝ × Dec hWin 1) × Measure (ℝ × Dec hWin 1) => ∫⁻ x, G ((b, x), q) ∂κ b.1 := h1.lintegral_prod_right'
  have h3 := lintegral_kap₂ γ n Φ h2
  have h4 : ∫⁻ x, ∫⁻ q, G ((b, x), q) ∂(kap γ n Φ).prod (kap γ n Φ) ∂κ b.1 = ∫⁻ q, ∫⁻ x, G ((b, x), q) ∂κ b.1 ∂(kap γ n Φ).prod (kap γ n Φ) :=
    lintegral_lintegral_swap (hG.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).aemeasurable
  rw [Kernel.comap_apply, h4, ← h3]
  refine lintegral_congr fun a => lintegral_congr fun a' => ?_
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [pos_Pt γ n] with r hr
  refine lintegral_congr_ae ?_
  filter_upwards [pos_Pt γ n] with r' hr'
  rw [Fun, up_before hr, up_before hr']

end

end MoT.S24N6C
