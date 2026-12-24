import MoT.Pf.S19_N7a
import MoT.Pf.S17_N17_2
import MoT.Pf.S19_N5a

/-!
# 19.N19.7, second part: independence, stationarity, reversal

The increments satisfy the hypotheses of 19.N19.6, and the two colours have the same variance, by reversing time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Pf.S19_N7o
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
  filter_upwards [(lemma18_1 γ hγ P h ξ hC (fun _ => 0) T 1).1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact good_mono hs fun y hy => Or.inl (Or.inr hy)

/-- Additivity of the increments at three fixed times. -/
theorem ae_add (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (s t u : ℝ) :
    ∀ᵐ x ∂P, Dx γ h ξ s u x = Dx γ h ξ s t x + Dx γ h ξ t u x := by
  filter_upwards [ae_good hγ hC fun n => if n = 0 then s else if n = 1 then t else u] with x hx
  have hs : s ∈ range fun n : ℕ => if n = 0 then s else if n = 1 then t else u := ⟨0, by simp⟩
  have ht : t ∈ range fun n : ℕ => if n = 0 then s else if n = 1 then t else u := ⟨1, by simp⟩
  have hu : u ∈ range fun n : ℕ => if n = 0 then s else if n = 1 then t else u := ⟨2, by simp⟩
  exact Prod.ext (Pf.S19_N5a.increment_add hx hs ht hu .left) (Pf.S19_N5a.increment_add hx hs ht hu .right)

theorem indep_Dx (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : HasIndepIncrements (Dx γ h ξ 0) P := by
  have := hC.prob
  intro n t ht
  set f : Fin n → Ω → ℝ × ℝ := fun i x => Dx γ h ξ (t i.castSucc) (t i.succ) x with hf
  have hfi : iIndepFun f P := by
    refine iIndepFun_of_prefix fun k => ?_
    set a := t k.castSucc with ha
    obtain ⟨B, -, -, hind, hread⟩ := halves hγ hC a
    have hpast : ∀ j : {j : Fin n // j < k}, t j.1.succ ≤ a := fun j => ht (Fin.succ_le_castSucc_iff.2 j.2)
    have hpast' : ∀ j : {j : Fin n // j < k}, t j.1.castSucc ≤ a := fun j =>
      (ht (Fin.castSucc_le_succ _)).trans (hpast j)
    have hnext : a ≤ t k.succ := ht (Fin.castSucc_le_succ _)
    choose g1 hg1m hg1 using fun j => exists_reads hγ .left (a - t j.1.succ) (sub_nonneg.2 (hpast j))
    choose g2 hg2m hg2 using fun j => exists_reads hγ .left (a - t j.1.castSucc) (sub_nonneg.2 (hpast' j))
    obtain ⟨g3, hg3m, hg3⟩ := exists_reads hγ .right (t k.succ - a) (sub_nonneg.2 hnext)
    have h0 : IndepFun (fun x j => g1 j (B .left x) - g2 j (B .left x)) (fun x => g3 (B .right x)) P :=
      hind.comp (φ := fun b j => g1 j b - g2 j b) (Measurable.of_eval fun j => (hg1m j).sub (hg2m j)) hg3m
    refine h0.congr ?_ ?_
    · have hj : ∀ᵐ x ∂P, ∀ j : {j : Fin n // j < k}, g1 j (B .left x) - g2 j (B .left x) = f j x := by
        refine ae_all_iff.2 fun j => ?_
        have e1 : a + Side.left.sign * (a - t j.1.succ) = t j.1.succ := by simp [Side.sign]
        have e2 : a + Side.left.sign * (a - t j.1.castSucc) = t j.1.castSucc := by simp [Side.sign]
        filter_upwards [hread _ _ _ (hg1 j), hread _ _ _ (hg2 j),
          ae_add hγ hC a (t j.1.castSucc) (t j.1.succ)] with x h1 h2 h3
        rw [h1, h2, e1, e2, h3, add_sub_cancel_left]
      filter_upwards [hj] with x hx
      exact funext hx
    · have e3 : a + Side.right.sign * (t k.succ - a) = t k.succ := by simp [Side.sign]
      filter_upwards [hread _ _ _ hg3] with x hx
      rw [hx, e3]
  refine hfi.congr fun i => ?_
  filter_upwards [ae_add hγ hC 0 (t i.castSucc) (t i.succ)] with x hx
  simp only [hf, hx, add_sub_cancel_left]

/-- The increments satisfy the hypotheses of 19.N19.6. -/
theorem statIncr (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : StatIncr P (Dx γ h ξ) where
  prob := hC.prob
  meas := aemeasurable_Dx hγ hC
  add := ae_add hγ hC
  stat s t hst := identDistrib_Dx hγ hC hC hst (by ring)
  indep := indep_Dx hγ hC
  scale c hc := n19_7_scale γ hγ P h ξ hC c hc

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

theorem coupled_rev (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    Coupled γ P h fun x => retime (ξ x) fun t => -t where
  prob := hC.prob
  field := hC.field
  curve := by
    have hr := Pf.S17_N17_2.curveLaw_reverse γ hγ
    refine ⟨measurable_retime_neg.comp_aemeasurable hC.curve.1, ?_⟩
    have e := AEMeasurable.map_map_of_aemeasurable (μ := P) measurable_retime_neg.aemeasurable hC.curve.1
    rw [hC.curve.2] at e
    exact e.symm.trans hr.2
  indep := hC.indep.comp measurable_id measurable_retime_neg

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

theorem ae_Dx_rev (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (u : ℝ) :
    ∀ᵐ x ∂P, Dx γ h (fun x => retime (ξ x) fun t => -t) 0 u x = (Dx γ h ξ 0 (-u) x).swap := by
  filter_upwards [quantum_clock γ hγ P h ξ hC, n19_7_rev γ hγ P h ξ hC (-u),
    n19_7_rev γ hγ P h ξ hC 0] with x hq h1 h2
  obtain ⟨-, -, -, -, -, τ, hτ, h0, -⟩ := hq
  have e : quantumCurve γ (h x) (retime (ξ x) fun t => -t)
      = retime (quantumCurve γ (h x) (ξ x)) fun t => -t := clocked_rev _ _ τ hτ h0
  simp only [neg_neg] at h1
  simp only [neg_zero] at h2
  have key : ∀ i, increment γ (h x) (retime (quantumCurve γ (h x) (ξ x)) fun t => -t) i 0 u
      = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i.opp 0 (-u) := by
    intro i
    unfold increment
    rw [h1 i, h2 i]
  show D γ (h x) (quantumCurve γ (h x) (retime (ξ x) fun t => -t)) 0 u
    = (D γ (h x) (quantumCurve γ (h x) (ξ x)) 0 (-u)).swap
  rw [e]
  exact Prod.ext (key .left) (key .right)

/-- The two colours have the same variance. -/
theorem var_eq (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∫ x, (Dx γ h ξ 0 1 x).1 ^ 2 ∂P = ∫ x, (Dx γ h ξ 0 1 x).2 ^ 2 ∂P := by
  have hC' := coupled_rev hγ hC
  have h1 := (identDistrib_Dx hγ hC' hC (s := 0) (t := 1) (s' := 0) (t' := 1) zero_le_one rfl).comp
    (u := fun p : ℝ × ℝ => p.1 ^ 2) (by fun_prop)
  have h2 := (identDistrib_Dx hγ hC hC (s := -1) (t := 0) (s' := 0) (t' := 1) (by norm_num) (by norm_num)).comp
    (u := fun p : ℝ × ℝ => p.2 ^ 2) (by fun_prop)
  have i1 := h1.integral_eq
  have i2 := h2.integral_eq
  simp only [Function.comp_apply] at i1 i2
  rw [← i1, ← i2]
  refine integral_congr_ae ?_
  filter_upwards [ae_Dx_rev hγ hC 1, ae_add hγ hC (-1) 0 (-1)] with x hx ha
  have h0 : Dx γ h ξ (-1) (-1) x = 0 := by
    simp [Dx, D, increment_self, Prod.ext_iff]
  rw [h0] at ha
  have h3 : Dx γ h ξ 0 (-1) x = -Dx γ h ξ (-1) 0 x := eq_neg_of_add_eq_zero_right ha.symm
  simp only [hx, Prod.fst_swap, h3, Prod.snd_neg, neg_sq]

end MoT.Pf.S19_N7
