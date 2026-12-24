import MoT.S26TR13H
import MoT.S27GDBBase
import MoT.S26DA
import MoT.S26TR13G

/-!
# 26.Tr13: links and positions on the boundary

Text `39-transfer` 25-40, 487-518.

Proof. On the coupling (parts E, F) links and positions of the tagged beads pass to the limit; so all gaps of colour `L` and size above one fit, on a standard Borel space
(part G). All sizes: the sample enlarged by `n + 1` (`S26TR15B.exists_scaled`). Colour `R`: the mirror (26.J3). Any sample: both statements are almost sure properties
of field and curve, whose law is the same in all samples (`law_transfer`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.S26TR15

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- All gaps of the pair (field, curve) fit. -/
def AllFit (γ : ℝ) (k : PlaneField) (c : Contour) : Prop :=
  ∀ j a b, IsJumpGap (futPath γ k (quantumCurve γ k c)) j a b → ∀ q, IsTimedDisk γ k (quantumCurve γ k c) a b q →
    Fits γ (futPath γ k (quantumCurve γ k c)) j a b q

/-- **All gaps of colour `L`**, on a standard Borel space. -/
theorem ae_left [StandardBorelSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) :
    ∀ᵐ x ∂P, let z := futPath γ (h x) (quantumCurve γ (h x) (ξ x))
      ∀ a b, IsJumpGap z .left a b → ∀ q, IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) a b q → Fits γ z .left a b q := by
  have hc : ∀ n : ℕ, (0 : ℝ≥0) < n + 1 := fun n => by positivity
  choose h' ξ' ℓ' hS' H using fun n : ℕ => exists_scaled hγ hS (hc n)
  filter_upwards [ae_all_iff.2 H, ae_all_iff.2 fun n => ae_big hγ (hS' n), S27CB.ae_nice_gap hγ (S26TRH.corr_mem hγ) hS, hS.bm.cont] with x h1 h2 h3 h4
  intro z a b hab q hq
  have hpos : 0 < coord .left (z b) - coord .left (z a) := sub_pos.2 hab.2
  obtain ⟨n, hn⟩ := exists_nat_gt (coord .left (z b) - coord .left (z a))⁻¹
  obtain ⟨hz, hd⟩ := h1 n
  have hc2 : ((n + 1 : ℝ≥0) ^ 2) ≠ 0 := (pow_pos (hc n) 2).ne'
  have e : ∀ t, futPath γ (h' n x) (quantumCurve γ (h' n x) (ξ' n x)) ((n + 1 : ℝ≥0) ^ 2 * t) = ((n + 1 : ℝ≥0) : ℝ) • z t := fun t => by
    rw [hz, inv_mul_cancel_left₀ hc2]
  refine fits_scaled ((Real.sqrt_nonneg 2).trans_lt hγ.1) h4 (hc n) hz (h3 a b hab.1 q hq) (h2 n _ _ (gap_scaled (hc n) hz hab.1) ?_ _ ?_)
  · rw [e, e, coord_smul, coord_smul, ← mul_sub]
    have h5 := (inv_lt_iff_one_lt_mul₀ hpos).1 hn
    push_cast
    nlinarith
  · have := hd a b q hq
    push_cast at this ⊢
    exact this

/-- **All gaps**, on a standard Borel space. -/
theorem ae_std [StandardBorelSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) : ∀ᵐ x ∂P, AllFit γ (h x) (ξ x) := by
  have := hS.coupled.prob
  obtain ⟨h', ξ', hS', H⟩ := S26J3.n26_J3 hγ hS
  filter_upwards [ae_left hγ hS, ae_left hγ hS', H, S27CB.ae_nice_gap hγ (S26TRH.corr_mem hγ) hS, hS.bm.cont,
    S26TR5.n26_Tr5 hS.pos (S26TRH.corr_mem hγ) hS.bm] with x h1 h2 ⟨_, h3, h4⟩ h5 h6 h7
  intro j a b hab q hq
  cases j
  · exact h1 a b hab q hq
  · have hg : IsGap (ancFree (futPath γ (h' x) (quantumCurve γ (h' x) (ξ' x)))) a b := by
      rw [show futPath γ (h' x) (quantumCurve γ (h' x) (ξ' x)) = fun t => (futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t).swap from funext h3,
        S26J3.ancFree_swap]
      exact hab.1
    refine fits_mirror h6 h3 (h5 a b hab.1 q hq) (fun u v hu => ?_) (h2 a b ⟨hg, ?_⟩ _ (h4 a b q hq))
    · obtain ⟨j, -, hback, hin, hE⟩ := h7 a b hab.1
      cases j
      · exact absurd hback hab.2.ne'
      · exact stop_level h6 hab.1.lt hin hE hu
    · rw [h3, h3]; exact hab.2

/-- **Only the law of (field, curve) counts**, also for a property which is not measurable: field and continuous curve are given by a point of a standard Borel space. -/
theorem law_transfer (hγ : γ ∈ Ioo 0 2) {p : PlaneField → Contour → Prop} {Ω₀ : Type} [MeasurableSpace Ω₀] [StandardBorelSpace Ω₀] {P₀ : Measure Ω₀}
    {h₀ : Ω₀ → PlaneField} {ξ₀ : Ω₀ → Contour} (hC₀ : Coupled γ P₀ h₀ ξ₀) (H : ∀ᵐ x ∂P₀, p (h₀ x) (ξ₀ x)) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, p (h x) (ξ x) := by
  have := hC₀.prob
  have := hC.prob
  have : Nonempty Ω₀ := nonempty_of_isProbabilityMeasure P₀
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have hη : Measurable fun c : Contour => c.η := measurable_fst.comp (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η)))
  have hr : Measurable fun y : PlaneField × Contour => (y.1, fun q : ℚ => y.2.η q) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun q => ((measurable_pi_apply (q : ℝ)).comp hη).comp measurable_snd)
  have hc : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {h' : Ω' → PlaneField} {ξ' : Ω' → Contour}, Coupled γ P' h' ξ' →
      ∀ᵐ x ∂P', Continuous (ξ' x).η := fun hC' => by
    refine ae_of_ae_map (p := fun c : Contour => Continuous c.η) hC'.curve.1 ?_
    rw [hC'.curve.2]; exact (curveLaw_good hγ).mono fun c hc => hc.1.1.1
  have hl : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {h' : Ω' → PlaneField} {ξ' : Ω' → Contour}, Coupled γ P' h' ξ' →
      P'.map (fun x => (h' x, fun q : ℚ => (ξ' x).η q)) = ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)).map fun y => (y.1, fun q : ℚ => y.2.η q) := fun {_ _ P' _ _} hC' => by
    have := hC'.prob
    have h1 := (indepFun_iff_map_prod_eq_prod_map_map hC'.field.1 hC'.curve.1).1 hC'.indep
    rw [hC'.field.2, hC'.curve.2] at h1
    rw [← h1, AEMeasurable.map_map_of_aemeasurable hr.aemeasurable (hC'.field.1.prodMk hC'.curve.1)]
    rfl
  have hm : ∀ {Ω' : Type} [MeasurableSpace Ω'] {P' : Measure Ω'} {h' : Ω' → PlaneField} {ξ' : Ω' → Contour}, Coupled γ P' h' ξ' →
      AEMeasurable (fun x => (h' x, fun q : ℚ => (ξ' x).η q)) P' := fun hC' => hr.comp_aemeasurable (hC'.field.1.prodMk hC'.curve.1)
  let p' : PlaneField × (ℚ → ℂ) → Prop := fun y => ∀ c : Contour, Continuous c.η → (fun q : ℚ => c.η q) = y.2 → p y.1 c
  have h1 : ∀ᵐ x ∂P₀, p' (h₀ x, fun q : ℚ => (ξ₀ x).η q) := by
    filter_upwards [H, hc hC₀] with x h2 h3 c h4 h5
    have e : c.η = (ξ₀ x).η := Continuous.ext_on (Rat.denseRange_cast (𝕜 := ℝ)) h4 h3 (by rintro _ ⟨q, rfl⟩; exact congrFun h5 q)
    have e' : c = ξ₀ x := by cases c; cases hx : ξ₀ x; rw [hx] at e; exact congrArg Contour.mk e
    rw [e']; exact h2
  have h2 : ∀ᵐ x ∂P₀, p' ((hm hC₀).mk _ x) := by
    filter_upwards [h1, (hm hC₀).ae_eq_mk] with x h3 h4
    rw [← h4]; exact h3
  have h3 := S26DA.ae_law (hm hC₀).measurable_mk h2
  rw [← Measure.map_congr (hm hC₀).ae_eq_mk, hl hC₀, ← hl hC] at h3
  filter_upwards [ae_of_ae_map (hm hC) h3, hc hC] with x h4 h5
  exact h4 _ h5 rfl

/-- **All gaps of every sample fit.** -/
theorem ae_all (hγ : γ ∈ Ioo (√2) 2) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, AllFit γ (h x) (ξ x) := by
  obtain ⟨Ω₀, _, _, P₀, h₀, ξ₀, σ₀, ℓ₀, hS₀⟩ := S27GD.exists_std_sample hγ
  exact law_transfer ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩ hS₀.coupled (ae_std hγ hS₀) hC

theorem n26_Tr13a : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ a b, IsGap (ancFree z) a b → ∀ q, IsTimedDisk γ (h x) η a b q →
        q.2 (b - a) = pole ∧
        ∀ (i : Side) (s t : ℝ≥0), a < s → s ≤ t → t < b → coord i (z s) = coord i (z t) →
          (∀ w ∈ Icc s t, coord i (z s) ≤ coord i (z w)) → q.2 (s - a) = q.2 (t - a) := by
  intro γ σ Ω _ P h ξ ℓ hγ hS
  have := hS.coupled.prob
  filter_upwards [ae_all hγ hS.coupled, S26TR5.n26_Tr5 hS.pos (S26TRH.corr_mem hγ) hS.bm, MoT.S26DA.n26_D γ hγ P h ξ hS.coupled] with x h1 h2 h3
  intro η z a b hab q hq
  obtain ⟨j, hj, -⟩ := h2 a b hab
  obtain ⟨d, hd, hd', -⟩ := h3 a b hab
  obtain rfl : q = d := S26DU.n26_D2 _ _ _ _ _ _ _ hq hd
  exact ⟨hd', (h1 j a b hj q hq).links⟩

theorem n26_Tr13b : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ j a b, IsJumpGap z j a b → ∀ q, IsTimedDisk γ (h x) η a b q →
        let l := coord j (z b) - coord j (z a)
        For.rootLen γ q.1 univ = ENNReal.ofReal l ∧ ∀ u v, IsStop (gapExc z a b) j u v → q.2 u = sidePt γ q.1 j l v := by
  intro γ σ Ω _ P h ξ ℓ hγ hS
  filter_upwards [ae_all hγ hS.coupled] with x h1
  intro η z j a b hab q hq
  exact ⟨(h1 j a b hab q hq).len, (h1 j a b hab q hq).pos⟩

end MoT.S26TR13
