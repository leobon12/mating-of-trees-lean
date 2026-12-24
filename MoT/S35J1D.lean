import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.LevBasic

/-!
# 35.J1, part D: projections of a product of probability spaces

* `IsProj`: a projection of a product of probability measures; it keeps the measure of *every* set and the integral of *every* function;
* `IsProj.marks`: conditionally independent marks pass to the product (the marks need not be measurable);
* `posStable_comp`: so does the stable process;
* `indep_rect`: independence of two pairs whose first and second coordinates live on different factors.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

variable {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]

/-- A projection of a product: also non-measurable sets and functions keep measure and integral. -/
structure IsProj (P : Measure A) (φ : A → B) (μ : Measure B) : Prop where
  meas : Measurable φ
  set : ∀ S, P (φ ⁻¹' S) = μ S
  int : ∀ f : B → ℝ≥0∞, ∫⁻ a, f (φ a) ∂P = ∫⁻ b, f b ∂μ

theorem IsProj.fst (μ : Measure A) (ν : Measure B) [SFinite μ] [IsProbabilityMeasure ν] : IsProj (μ.prod ν) Prod.fst μ := by
  refine ⟨measurable_fst, fun S => ?_, fun f => le_antisymm ?_ ?_⟩
  · rw [← prod_univ, Measure.prod_prod, measure_univ, mul_one]
  · refine (lintegral_prod_le _).trans (lintegral_mono fun a => ?_)
    simp
  · have h : (μ.prod ν).map Prod.fst = μ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    calc ∫⁻ a, f a ∂μ = ∫⁻ a, f a ∂(μ.prod ν).map Prod.fst := by rw [h]
      _ ≤ _ := lintegral_map_le _ measurable_fst.aemeasurable

theorem IsProj.snd (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [SFinite ν] : IsProj (μ.prod ν) Prod.snd ν := by
  refine ⟨measurable_snd, fun S => ?_, fun f => le_antisymm ?_ ?_⟩
  · rw [← univ_prod, Measure.prod_prod, measure_univ, one_mul]
  · refine (lintegral_prod_le _).trans ?_
    simp
  · have h : (μ.prod ν).map Prod.snd = ν := by rw [Measure.map_snd_prod, measure_univ, one_smul]
    calc ∫⁻ a, f a ∂ν = ∫⁻ a, f a ∂(μ.prod ν).map Prod.snd := by rw [h]
      _ ≤ _ := lintegral_map_le _ measurable_snd.aemeasurable

theorem IsProj.comp {P : Measure A} {φ : A → B} {μ : Measure B} {ψ : B → C} {ν : Measure C} (h : IsProj P φ μ) (h' : IsProj μ ψ ν) :
    IsProj P (fun a => ψ (φ a)) ν :=
  ⟨h'.meas.comp h.meas, fun S => (h.set (ψ ⁻¹' S)).trans (h'.set S), fun f => (h.int fun b => f (ψ b)).trans (h'.int f)⟩

theorem IsProj.law {P : Measure A} {φ : A → B} {μ : Measure B} (h : IsProj P φ μ) : HasLawOn P φ μ :=
  ⟨h.meas.aemeasurable, by ext S hS; rw [Measure.map_apply h.meas hS, h.set]⟩

theorem IsProj.ae {P : Measure A} {φ : A → B} {μ : Measure B} (h : IsProj P φ μ) {p : B → Prop} (hp : ∀ᵐ a ∂P, p (φ a)) :
    ∀ᵐ b ∂μ, p b := by
  rw [ae_iff] at hp ⊢
  rw [← h.set]; exact hp

theorem map_comp {P : Measure A} {φ : A → B} {μ : Measure B} (h : HasLawOn P φ μ) {g : B → C} (hg : AEMeasurable g μ) :
    P.map (fun a => g (φ a)) = μ.map g := by
  obtain ⟨h1, rfl⟩ := h
  exact (AEMeasurable.map_map_of_aemeasurable hg h1).symm

/-- Marks which are independent given a path keep this property on the product. -/
theorem IsProj.marks {P : Measure A} {φ : A → B} {μ : Measure B} (h : IsProj P φ μ) {X : ℝ≥0 → B → ℝ} (hX : Measurable (Lev.path X))
    {J : B → Set ℝ≥0} {m : ℝ≥0 → B → D} {κ : ℝ≥0 → B → Measure D}
    (hm : Lev.CondIndepMarks μ (MeasurableSpace.comap (Lev.path X) MeasurableSpace.pi) J m κ) :
    Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path fun t a => X t (φ a)) MeasurableSpace.pi) (fun a => J (φ a))
      (fun t a => m t (φ a)) fun t a => κ t (φ a) := by
  intro n V hV hVJ hVi G hG S hS
  choose g hg hgV using fun i => (hV i).exists_eq_measurable_comp
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  have e : ∀ i a, V i a = g i (Lev.path X (φ a)) := fun i a => congrFun (hgV i) a
  have h1 := hm n (fun i b => g i (Lev.path X b)) (fun i => (hg i).comp (comap_measurable _))
    (h.ae (by filter_upwards [hVJ] with a ha i; rw [← e i a]; exact ha i))
    (h.ae (p := fun b => Function.Injective fun i => g i (Lev.path X b))
      (by filter_upwards [hVi] with a ha i j hij; exact ha (by simpa only [e] using hij)))
    (Lev.path X ⁻¹' G₀) ⟨G₀, hG₀, rfl⟩ S hS
  have e1 : (Lev.path (fun t a => X t (φ a)) ⁻¹' G₀ ∩ {a | ∀ i, m (V i a) (φ a) ∈ S i}) =
      φ ⁻¹' (Lev.path X ⁻¹' G₀ ∩ {b | ∀ i, m (g i (Lev.path X b)) b ∈ S i}) := by
    ext a
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, e]
    rfl
  have e2 : (Lev.path (fun t a => X t (φ a)) ⁻¹' G₀) = φ ⁻¹' (Lev.path X ⁻¹' G₀) := rfl
  rw [e1, h.set, h1, e2, ← lintegral_indicator (hX hG₀), ← lintegral_indicator (h.meas (hX hG₀)), ← h.int]
  refine lintegral_congr fun a => ?_
  simp only [indicator, mem_preimage, e]

theorem posStable_comp {P : Measure A} {ν : Measure B} {p a : ℝ} {X : ℝ≥0 → B → ℝ} (hX : Lev.IsPosStable p a X ν)
    [IsProbabilityMeasure P] {f : A → B} (hf : HasLawOn P f ν) : Lev.IsPosStable p a (fun t ω => X t (f ω)) P := by
  obtain ⟨hf1, rfl⟩ := hf
  have : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hf1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm : ∀ t, AEMeasurable (fun ω => X t (f ω)) P := fun t => (hX.meas t).comp_aemeasurable hf1
  have hmap : ∀ {B' : Type} [MeasurableSpace B'] {g : B → B'}, AEMeasurable g (P.map f) → (P.map f).map g = P.map fun ω => g (f ω) :=
    fun hg => AEMeasurable.map_map_of_aemeasurable hg hf1
  refine { meas := hm, zero := ae_of_ae_map hf1 hX.zero, indep := fun n t ht => ?_, stat := fun s t hst => ?_,
           cadlag := ae_of_ae_map hf1 hX.cadlag, laplace := fun t l hl => ?_ }
  · have h1 := hX.indep n t ht
    have h2 : ∀ i : Fin n, AEMeasurable (fun z => X (t i.succ) z - X (t i.castSucc) z) (P.map f) := fun i => (hX.meas _).sub (hX.meas _)
    rw [iIndepFun_iff_map_fun_eq_pi_map h2] at h1
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) ω => X (t i.succ) (f ω) - X (t i.castSucc) (f ω))
      fun i => (hm _).sub (hm _)).2 ?_
    rw [hmap (aemeasurable_pi_iff.2 h2)] at h1
    refine h1.trans (congrArg Measure.pi (funext fun i => hmap (h2 i)))
  · exact ⟨(hm t).sub (hm s), hm _, (hmap (g := fun z => X t z - X s z) ((hX.meas t).sub (hX.meas s))).symm.trans
      ((hX.stat s t hst).map_eq.trans (hmap (hX.meas _)))⟩
  · rw [← hX.laplace t l hl, integral_map hf1]
    exact (Real.measurable_exp.comp_aemeasurable ((hX.meas t).const_mul _)).aestronglyMeasurable

/-! ## Independence on a product -/

theorem rect_comm (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D) [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    ((a.prod b).prod (c.prod d)).map (fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))) = (a.prod c).prod (b.prod d) := by
  have hT : Measurable fun q : (A × B) × C × D => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by fun_prop
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hg := hf.comp hT
  rw [lintegral_map hf hT]
  have l1 : ∫⁻ q, f ((q.1.1, q.2.1), (q.1.2, q.2.2)) ∂((a.prod b).prod (c.prod d)) =
      ∫⁻ x, ∫⁻ y, ∫⁻ z, ∫⁻ w, f ((x, z), (y, w)) ∂d ∂c ∂b ∂a := by
    refine (lintegral_prod _ hg.aemeasurable).trans ?_
    rw [lintegral_prod _ (Measurable.lintegral_prod_right' hg).aemeasurable]
    refine lintegral_congr fun x => lintegral_congr fun y => ?_
    exact lintegral_prod _ (hf.comp (by fun_prop : Measurable fun q : C × D => ((x, q.1), (y, q.2)))).aemeasurable
  have l2 : ∫⁻ q, f q ∂((a.prod c).prod (b.prod d)) = ∫⁻ x, ∫⁻ z, ∫⁻ y, ∫⁻ w, f ((x, z), (y, w)) ∂d ∂b ∂c ∂a := by
    rw [lintegral_prod _ hf.aemeasurable, lintegral_prod _ (Measurable.lintegral_prod_right' hf).aemeasurable]
    refine lintegral_congr fun x => lintegral_congr fun z => ?_
    exact lintegral_prod _ (hf.comp (by fun_prop : Measurable fun q : B × D => ((x, z), q))).aemeasurable
  rw [l1, l2]
  refine lintegral_congr fun x => ?_
  refine lintegral_lintegral_swap (f := fun y z => ∫⁻ w, f ((x, z), (y, w)) ∂d) ?_
  exact (Measurable.lintegral_prod_right' (f := fun q : (B × C) × D => f ((x, q.1.2), (q.1.1, q.2)))
    (hf.comp (by fun_prop))).aemeasurable

/-- `X₁, X₂` on the first factor and `Y₁, Y₂` on the second one, each pair independent: `(X₁, Y₁)` and `(X₂, Y₂)` are independent. -/
theorem indep_rect {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {X₁ : Ω → A} {X₂ : Ω → B} {Y₁ : Ω' → C} {Y₂ : Ω' → D} (h₁ : AEMeasurable X₁ μ) (h₂ : AEMeasurable X₂ μ)
    (g₁ : AEMeasurable Y₁ ν) (g₂ : AEMeasurable Y₂ ν) (h : IndepFun X₁ X₂ μ) (g : IndepFun Y₁ Y₂ ν) :
    IndepFun (fun q : Ω × Ω' => (X₁ q.1, Y₁ q.2)) (fun q : Ω × Ω' => (X₂ q.1, Y₂ q.2)) (μ.prod ν) := by
  have m1 := h₁.comp_fst (ν := ν)
  have m2 := h₂.comp_fst (ν := ν)
  have n1 := g₁.comp_snd (μ := μ)
  have n2 := g₂.comp_snd (μ := μ)
  have pX := (Measure.isProbabilityMeasure_map_iff h₁).2 ‹_›
  have pX' := (Measure.isProbabilityMeasure_map_iff h₂).2 ‹_›
  have pY := (Measure.isProbabilityMeasure_map_iff g₁).2 ‹_›
  have pY' := (Measure.isProbabilityMeasure_map_iff g₂).2 ‹_›
  have e : ∀ {E E' : Type} [MeasurableSpace E] [MeasurableSpace E'] {U : Ω → E} {V : Ω' → E'}, AEMeasurable U μ → AEMeasurable V ν →
      (μ.prod ν).map (fun q => (U q.1, V q.2)) = (μ.map U).prod (ν.map V) := fun {E E'} _ _ {U V} hU hV => by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hU.comp_fst (ν := ν)) (hV.comp_snd (μ := μ))).1 (indepFun_prod₀ hU hV)]
    congr 1
    · exact map_comp (IsProj.fst μ ν).law hU
    · exact map_comp (IsProj.snd μ ν).law hV
  rw [indepFun_iff_map_prod_eq_prod_map_map (m1.prodMk n1) (m2.prodMk n2), e h₁ g₁, e h₂ g₂]
  rw [indepFun_iff_map_prod_eq_prod_map_map h₁ h₂] at h
  rw [indepFun_iff_map_prod_eq_prod_map_map g₁ g₂] at g
  have k := e (h₁.prodMk h₂) (g₁.prodMk g₂)
  rw [h, g] at k
  have hT : Measurable fun q : (A × B) × C × D => ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by fun_prop
  rw [← rect_comm, ← k]
  exact (AEMeasurable.map_map_of_aemeasurable hT.aemeasurable ((m1.prodMk m2).prodMk (n1.prodMk n2))).symm

end MoT.S35J1
