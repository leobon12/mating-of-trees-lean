import MoT.Pf.S19_N7a
import MoT.SkBJoinDef

/-!
# 19.N19.7, second part: independence, stationarity, the reversed setting

The increments satisfy the hypotheses of 19.N19.6. Reversal of time keeps the coupled setting.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- A finite family is independent if each member is independent of the ones before it. -/
theorem iIndepFun_of_prefix {Ω β : Type*} [MeasurableSpace Ω] [MeasurableSpace β] {P : Measure Ω}
    [IsProbabilityMeasure P] {n : ℕ} {f : Fin n → Ω → β}
    (h : ∀ k : Fin n, IndepFun (fun x (j : {j : Fin n // j < k}) => f j x) (f k) P) : iIndepFun f P := by
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s hlt ih =>
    have has : a ∉ s := fun ha => lt_irrefl a (hlt a ha)
    set A : Set ({j : Fin n // j < a} → β) := ⋂ i, ⋂ hi : i ∈ s, (fun v => v ⟨i, hlt i hi⟩) ⁻¹' sets i with hA
    have hAm : MeasurableSet A := MeasurableSet.iInter fun i => MeasurableSet.iInter fun hi =>
      measurable_pi_apply _ (hsets i (Finset.mem_insert_of_mem hi))
    have e : (⋂ i ∈ s, f i ⁻¹' sets i) = (fun x (j : {j : Fin n // j < a}) => f j x) ⁻¹' A := by
      ext x; simp [hA]
    rw [Finset.prod_insert has, Finset.set_biInter_insert, inter_comm, e,
      (h a).measure_inter_preimage_eq_mul _ _ hAm (hsets a (Finset.mem_insert_self _ _)), mul_comm, ← e,
      ih fun i hi => hsets i (Finset.mem_insert_of_mem hi)]

theorem good_mono {h : PlaneField} {c : Contour} {S S' : Set ℝ} (hG : GoodWalks γ h c S') (hS : S ⊆ S') :
    GoodWalks γ h c S where
  single t ht := hG.single t (hS ht)
  ends t ht := hG.ends t (hS ht)
  frontier t ht := hG.frontier t (hS ht)
  merge s hs t ht := hG.merge s (hS hs) t (hS ht)
  between s hs t ht := hG.between s (hS hs) t (hS ht)
  common t ht := hG.common t (hS ht)
  simple t ht := hG.simple t (hS ht)
  other s hs t ht := hG.other s (hS hs) t (hS ht)
  same s hs t ht := hG.same s (hS hs) t (hS ht)
  tails s hs t ht := hG.tails s (hS hs) t (hS ht)
  low hk s hs t ht := hG.low hk s (hS hs) t (hS ht)
  lowMerge hk s hs t ht := hG.lowMerge hk s (hS hs) t (hS ht)
  weyl f hf t ht := hG.weyl f hf t (hS ht)

/-- At countably many fixed times the conclusions of Lemma 18.1 hold together. -/
theorem ae_good (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, GoodWalks γ (h x) (eta γ h ξ x) (range T) := by
  filter_upwards [(MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) T 1).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact good_mono hs fun y hy => Or.inl (Or.inr hy)

/-! ### Reversal of time -/

theorem measurable_retime_neg : Measurable fun c : Contour => retime c fun t => -t := by
  refine measurable_comap_iff.2 ?_
  have hF : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have e : ∀ c : Contour, decide (Continuous (c.η ∘ fun t => -t)) = decide (Continuous c.η) := by
    refine fun c => decide_eq_decide.2 ⟨fun hc => ?_, fun hc => hc.comp continuous_neg⟩
    have := hc.comp continuous_neg
    simpa [Function.comp_def] using this
  have hm : Measurable fun c : Contour => (c.η ∘ fun t => -t, decide (Continuous c.η)) :=
    (Measurable.of_eval fun t => (measurable_pi_apply (-t)).comp (measurable_fst.comp hF)).prodMk
      (measurable_snd.comp hF)
  convert hm using 1
  funext c
  exact Prod.ext rfl (e c)

/-- Reversing the time of a curve reverses its parametrization by a measure. -/
theorem clocked_rev (μ : Measure ℂ) (c : Contour) (τ : ℝ ≃o ℝ) (hτ : ∀ t, τ t = clock μ c t) (h0 : τ 0 = 0) :
    clocked μ (retime c fun t => -t) = retime (clocked μ c) fun t => -t := by
  have hint : ∀ s u, (retime c fun t => -t).interval s u = c.interval (-u) (-s) := by
    intro s u
    show (c.η ∘ fun t => -t) '' Icc s u = c.η '' Icc (-u) (-s)
    rw [image_comp, image_neg_eq_neg, neg_Icc]
  have hrev : ∀ t, clock μ (retime c fun t => -t) t = -τ (-t) := by
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have h1 : (0 : ℝ) ≤ -t := by linarith
      rw [hτ (-t)]
      simp only [clock, if_neg (not_le.2 ht), if_pos h1, hint, neg_zero]
    · have h1 : clock μ (retime c fun t => -t) 0 = τ 0 := by
        rw [hτ 0]
        simp only [clock, le_refl, if_true, hint, neg_zero]
      rw [h1, neg_zero, h0, neg_zero]
    · have h1 : ¬ (0 : ℝ) ≤ -t := by linarith
      rw [hτ (-t)]
      simp only [clock, if_pos ht.le, if_neg h1, hint, neg_zero, neg_neg]
  have hinv : ∀ (f g : ℝ → ℝ), (∀ s, f (g s) = s) → Function.Injective f → Function.invFun f = g := by
    intro f g hfg hf
    funext s
    exact hf ((Function.invFun_eq ⟨g s, hfg s⟩).trans (hfg s).symm)
  have h1 : Function.invFun (clock μ c) = τ.symm := by
    refine hinv _ _ (fun s => ?_) (fun a b hab => ?_)
    · rw [← hτ, τ.apply_symm_apply]
    · rw [← hτ, ← hτ] at hab; exact τ.injective hab
  have h2 : Function.invFun (clock μ (retime c fun t => -t)) = fun s => -τ.symm (-s) := by
    refine hinv _ _ (fun s => ?_) (fun a b hab => ?_)
    · rw [hrev, neg_neg, τ.apply_symm_apply, neg_neg]
    · rw [hrev, hrev] at hab
      exact neg_injective (τ.injective (neg_injective hab))
  unfold clocked
  rw [h1, h2]
  simp only [retime, Function.comp_def, neg_neg]

end MoT.Pf.S19_N7
