import MoT.S24N6CG
import MoT.S24N6CD

/-!
# 24.N6b1, part H: measurability of the data of the tag, and their integrals
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a MoT.Pf.S27_G1

theorem measurable_tilt : Measurable (Lev.tilt 0) := by
  unfold Lev.tilt
  exact Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const

theorem tilt_ne_top (z : ℝ × ℝ) : Lev.tilt 0 z ≠ ⊤ := by unfold Lev.tilt; split_ifs <;> simp

/-- The weight `e^{-X} Y`, read from the list. -/
def wgt (γ : ℝ) (y : (Lst × ℝ≥0) × ℝ) : ℝ≥0∞ := Lev.tilt 0 (-(tot γ .left y.1.1 y.1.2).toReal, -(tot γ .right y.1.1 y.1.2).toReal)

theorem measurable_wgt (γ : ℝ) : Measurable (wgt γ) := measurable_tilt.comp ((measurable_Y γ .left).neg.prodMk (measurable_Y γ .right).neg)

theorem wgt_eq {γ : ℝ} {ℓ : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} {r : Lst} (L : Lists γ ℓ z r) (s : ℝ≥0) (u : ℝ) :
    Lev.tilt 0 (z (invR ℓ s)) = wgt γ ((r, s), u) := by
  rw [wgt, tot_toReal L s .left, tot_toReal L s .right, neg_neg, neg_neg]; rfl

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → Set ℝ≥0}
  {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {r : Ω → Lst}

namespace Std

variable {r' : Ω → Lst} {N : Set Ω} (H : Std γ P F Z ℓ r r' N)
include H

/-- **The data of the tag are measurable** up to null sets. -/
theorem aem_data : AEMeasurable (data γ ℓ Z r) ((recPot P ℓ).prod uni) := by
  have hu : ((recPot P ℓ).prod uni).restrict (⋃ n, toS ℓ N r' ⁻¹' hit γ n) = (recPot P ℓ).prod uni := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    filter_upwards [H.ae_tag] with q hq
    exact mem_iUnion.2 hq.2.2
  rw [← hu, aemeasurable_iUnion_iff]
  intro n
  refine ((measurable_val γ n).comp H.measurable_toS).aemeasurable.congr ?_
  refine (ae_restrict_iff' (H.measurable_toS (measurableSet_hit γ n))).2 ?_
  filter_upwards [H.ae_tag] with q hq hn
  have e : toS ℓ N r' q = ((r q.1.1, clk ℓ N q.1), q.2) := by rw [toS, H.eq _ hq.1]
  have hn' : ((r q.1.1, clk ℓ N q.1), q.2) ∈ hit γ n := e ▸ hn
  show val γ n (toS ℓ N r' q) = data γ ℓ Z r q
  rw [e]
  exact (data_eq (H.clock _ hq.1) (H.lists _ hq.1) hq.2.1 hn').symm

theorem aem_tilt : AEMeasurable (fun q : (Ω × ℝ≥0) × ℝ => Lev.tilt 0 (Z q.1.2 q.1.1)) ((recPot P ℓ).prod uni) := by
  refine ((measurable_wgt γ).comp H.measurable_toS).aemeasurable.congr ?_
  filter_upwards [H.ae_tag] with q hq
  have h := wgt_eq (H.lists _ hq.1) (clk ℓ N q.1) q.2
  rw [← hq.2.1] at h
  show wgt γ (toS ℓ N r' q) = _
  rw [toS, ← H.eq _ hq.1]; exact h.symm

/-- **The integral of a function of the data.** -/
theorem tag_integral {κ : Kernel HField ℝ} [IsSFiniteKernel κ] (hκ : ∀ h, κ h = bankLen γ h .right) {G : Val → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, Lev.tilt 0 (Z q.1.2 q.1.1) * G (data γ ℓ Z r q) ∂(recPot P ℓ).prod uni =
      ∫⁻ s, ∫⁻ ω, nexp (∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < s}, (leftLen γ p.2 : ℝ≥0∞) ∂pts (r ω)) *
        ∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < s}, Fun κ G (chainBefore (pts (r ω)) p.1) p.2 (chainBetween (pts (r ω)) p.1 s) ∂pts (r ω) ∂P ∂leb := by
  have m1 : AEMeasurable (fun q : (Ω × ℝ≥0) × ℝ => Lev.tilt 0 (Z q.1.2 q.1.1) * G (data γ ℓ Z r q)) ((recPot P ℓ).prod uni) :=
    H.aem_tilt.mul (hG.comp_aemeasurable H.aem_data)
  have m2 : AEMeasurable (fun x : (Ω × ℝ≥0) × ℝ => Lev.tilt 0 (Z (toT ℓ N x).1.2 (toT ℓ N x).1.1) * G (data γ ℓ Z r (toT ℓ N x))) ((P.prod leb).prod uni) := by
    rw [← H.map_toT] at m1
    exact m1.comp_measurable H.measurable_toT
  have key : ∀ᵐ x ∂P.prod leb, ∫⁻ u, Lev.tilt 0 (Z (toT ℓ N (x, u)).1.2 (toT ℓ N (x, u)).1.1) * G (data γ ℓ Z r (toT ℓ N (x, u))) ∂uni =
      nexp (∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < x.2}, (leftLen γ p.2 : ℝ≥0∞) ∂pts (r x.1)) *
        ∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < x.2}, Fun κ G (chainBefore (pts (r x.1)) p.1) p.2 (chainBetween (pts (r x.1)) p.1 x.2) ∂pts (r x.1) := by
    filter_upwards [H.ae_good] with x hx
    have L := H.lists _ hx.1
    have hT : tim ℓ N x = invR (path ℓ x.1) x.2 := by simp only [tim, hx.1, ite_false]
    have h0 : 0 < -(path Z x.1 (invR (path ℓ x.1) x.2)).2 := by
      have := hx.2.2
      rwa [tot_toReal L x.2 .right] at this
    rw [← path_formula L hx.2.1 h0 hκ hG (D := fun u => data γ ℓ Z r ((x.1, tim ℓ N x), u))
      (fun u n hn => data_eq (H.clock _ hx.1) L hT hn), ← hT]
    exact lintegral_const_mul' (μ := uni) (Lev.tilt 0 (Z (tim ℓ N x) x.1)) (fun u => G (data γ ℓ Z r ((x.1, tim ℓ N x), u))) (tilt_ne_top _)
  have m3 := m2.lintegral_prod_right'
  rw [← H.map_toT, lintegral_map' (H.map_toT.symm ▸ m1) H.measurable_toT.aemeasurable, lintegral_prod _ m2, lintegral_congr_ae key,
    lintegral_prod_symm _ (m3.congr key)]

end Std

omit [IsProbabilityMeasure P] in
/-- The setting of 24.N6b gives the null set and the Borel list. -/
theorem exists_std {β : ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hℓ : IsLocalTime 𝓕 F Z β ℓ P) (hr : AEMeasurable r P)
    (hL : ∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x)) (hY : ∀ᵐ q ∂recPot P ℓ, 0 < bankY Z q) : ∃ r' N, Std γ P F Z ℓ r r' N := by
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 (hℓ.clock.and (hL.and hr.ae_eq_mk)))
  have h : ∀ ω ∉ N, _ := fun ω hω => not_not.1 fun h' => hω (hN h')
  have had : ∀ t, Measurable (ℓ t) := fun t => (hℓ.adapted t).mono (𝓕.le t) le_rfl
  refine ⟨hr.mk r, N, hNm, hN0, had, hr.measurable_mk, fun ω hω => (h ω hω).1, fun ω hω => (h ω hω).2.1, fun ω hω => (h ω hω).2.2, ?_⟩
  have h2 : ∀ᵐ x ∂P.prod leb, x.1 ∉ N := Measure.quasiMeasurePreserving_fst.ae (measure_eq_zero_iff_ae_notMem.1 hN0)
  have hm : AEMeasurable (fun q : Ω × ℝ≥0 => (q.1, invR (path ℓ q.1) q.2)) (P.prod leb) := by
    refine ⟨fun x => (x.1, tim ℓ N x), measurable_fst.prodMk (measurable_tim' hNm had fun ω hω => (h ω hω).1), ?_⟩
    filter_upwards [h2] with x hx
    simp [tim, hx]
  exact ae_of_ae_map hm hY

end MoT.S24N6C
