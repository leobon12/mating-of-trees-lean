import Mathlib.Probability.CondVar
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# The Efron-Stein inequality for factors which are independent given a random variable

`T7_efronStein_pi` is the inequality for a product of probability measures. `T7_efronStein` is its
conditional form: if the factors are independent given `G`, the expected conditional variance of a
bounded function of `G` and the factors is at most the sum of the expected squared changes when one
factor is drawn again. `piKernel` is the kernel `y ↦ pi (κ i y)` which the hypothesis of the latter
asks for.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory

namespace MoT.Pf.S23_T7

/-! ## The product kernel -/

section Kernel

variable {𝒴 : Type*} [MeasurableSpace 𝒴] {ι : Type*} [Fintype ι] {S : ι → Type*}
  [∀ i, MeasurableSpace (S i)]

/-- The product of finitely many Markov kernels with a common source. -/
noncomputable def piKernel (κ : ∀ i, Kernel 𝒴 (S i)) [∀ i, IsMarkovKernel (κ i)] :
    Kernel 𝒴 (∀ i, S i) where
  toFun y := Measure.pi fun i => κ i y
  measurable' := by
    refine Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm
      isPiSystem_pi ?_
    rintro _ ⟨t, ht, rfl⟩
    simp only [Measure.pi_pi]
    exact Finset.measurable_prod _ fun i _ => (κ i).measurable_coe (ht i (Set.mem_univ i))

theorem piKernel_apply (κ : ∀ i, Kernel 𝒴 (S i)) [∀ i, IsMarkovKernel (κ i)] (y : 𝒴) :
    piKernel κ y = Measure.pi fun i => κ i y := rfl

instance (κ : ∀ i, Kernel 𝒴 (S i)) [∀ i, IsMarkovKernel (κ i)] :
    IsMarkovKernel (piKernel κ) :=
  ⟨fun y => by rw [piKernel_apply]; infer_instance⟩

end Kernel

/-! ## Product measures -/

private theorem integrable_of_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => hC x)

private theorem sq_sub_le {a b C : ℝ} (ha : |a| ≤ C) (hb : |b| ≤ C) :
    |(a - b) ^ 2| ≤ (C + C) ^ 2 := by
  have h : |a - b| ≤ C + C := (abs_sub a b).trans (add_le_add ha hb)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) h 2

private theorem abs_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} {C : ℝ} (hC : ∀ x, |f x| ≤ C) : |∫ x, f x ∂μ| ≤ C := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := C) (ae_of_all _ fun x => hC x)
  simpa using this

private theorem sq_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) :
    (∫ x, f x ∂μ) ^ 2 ≤ ∫ x, f x ^ 2 ∂μ := by
  have hL : MemLp f 2 μ := MemLp.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => hC x)
  have h := variance_nonneg f μ
  rw [variance_eq_sub hL] at h
  simp only [Pi.pow_apply] at h
  linarith

/-- The variance of a bounded function of two independent variables, split over the first. -/
private theorem variance_prod_split {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν : Measure β) [IsProbabilityMeasure ν]
    (g : α × β → ℝ) (hg : Measurable g) (C : ℝ) (hC : ∀ p, |g p| ≤ C) :
    variance g (μ.prod ν)
      = (∫ a, variance (fun b => g (a, b)) ν ∂μ) + variance (fun a => ∫ b, g (a, b) ∂ν) μ := by
  have hga : ∀ a, Measurable fun b => g (a, b) := fun a => hg.comp measurable_prodMk_left
  set h : α → ℝ := fun a => ∫ b, g (a, b) ∂ν with hh
  have hhm : Measurable h := (hg.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hhC : ∀ a, |h a| ≤ C := fun a => abs_integral_le fun b => hC (a, b)
  have hL : MemLp g 2 (μ.prod ν) :=
    MemLp.of_bound hg.aestronglyMeasurable C (ae_of_all _ fun x => hC x)
  have hLa : ∀ a, MemLp (fun b => g (a, b)) 2 ν := fun a =>
    MemLp.of_bound (hga a).aestronglyMeasurable C (ae_of_all _ fun b => hC (a, b))
  have hLh : MemLp h 2 μ := MemLp.of_bound hhm.aestronglyMeasurable C (ae_of_all _ fun a => hhC a)
  have hg2 : Integrable (fun p => g p ^ 2) (μ.prod ν) := hL.integrable_sq
  have h1 : Integrable (fun a => ∫ b, g (a, b) ^ 2 ∂ν) μ := hg2.integral_prod_left
  have h2 : Integrable (fun a => h a ^ 2) μ := hLh.integrable_sq
  have e1 : (fun a => variance (fun b => g (a, b)) ν)
      = fun a => (∫ b, g (a, b) ^ 2 ∂ν) - h a ^ 2 := by
    funext a
    rw [variance_eq_sub (hLa a)]
    rfl
  have e2 : ∫ p, g p ∂(μ.prod ν) = ∫ a, h a ∂μ :=
    integral_prod _ (integrable_of_le hg hC)
  rw [e1, integral_sub h1 h2, variance_eq_sub hL, variance_eq_sub hLh]
  simp only [Pi.pow_apply]
  rw [integral_prod _ hg2, e2]
  ring

private theorem efronStein_fin : ∀ (n : ℕ) (S : Fin n → Type*) [∀ i, MeasurableSpace (S i)]
    (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)] (f : (∀ i, S i) → ℝ),
    Measurable f → ∀ C : ℝ, (∀ x, |f x| ≤ C) →
    variance f (Measure.pi μ)
      ≤ ∑ i, ∫ x, ∫ z, (f x - f (Function.update x i z)) ^ 2 ∂μ i ∂Measure.pi μ := by
  intro n
  induction n with
  | zero =>
    intro S _ μ _ f hf C _
    have x₀ : ∀ i : Fin 0, S i := fun i => i.elim0
    have hc : f = fun _ => f x₀ := funext fun x => congrArg f (Subsingleton.elim _ _)
    rw [variance_eq_integral hf.aemeasurable, hc]
    simp
  | succ n ih =>
    intro S _ μ _ f hf C hC
    set ν := Measure.pi fun j : Fin n => μ j.succ with hν
    set c : S 0 × (∀ j : Fin n, S j.succ) → ∀ i, S i := fun p => Fin.cons p.1 p.2 with hc
    have hmp : MeasurePreserving c ((μ 0).prod ν) (Measure.pi μ) := by
      have h := (measurePreserving_piFinSuccAbove μ 0).symm
      have e : c = (MeasurableEquiv.piFinSuccAbove S 0).symm := by
        funext p
        exact (Fin.insertNth_zero (α := S) p.1 p.2).symm
      rw [e]
      exact h
    have hcm : Measurable c := hmp.measurable
    set g : S 0 × (∀ j : Fin n, S j.succ) → ℝ := fun p => f (c p) with hg
    have hgm : Measurable g := hf.comp hcm
    have hgC : ∀ p, |g p| ≤ C := fun p => hC _
    have hvar : variance f (Measure.pi μ) = variance g ((μ 0).prod ν) := by
      rw [← hmp.map_eq, variance_map (hmp.map_eq ▸ hf.aemeasurable) hcm.aemeasurable]
      rfl
    -- the terms on the right, read on the product
    set D : ∀ i, (∀ i, S i) → ℝ := fun i x => ∫ z, (f x - f (Function.update x i z)) ^ 2 ∂μ i
      with hD
    have hFm : ∀ i, Measurable fun q : (∀ i, S i) × S i =>
        (f q.1 - f (Function.update q.1 i q.2)) ^ 2 := fun i =>
      ((hf.comp measurable_fst).sub (hf.comp measurable_update')).pow_const 2
    have hDm : ∀ i, Measurable (D i) := fun i =>
      ((hFm i).stronglyMeasurable.integral_prod_right' (ν := μ i)).measurable
    have hDC : ∀ i x, |D i x| ≤ (C + C) ^ 2 := fun i x =>
      abs_integral_le fun z => sq_sub_le (hC _) (hC _)
    have hDi : ∀ i, Integrable (fun p => D i (c p)) ((μ 0).prod ν) := fun i =>
      integrable_of_le ((hDm i).comp hcm) fun p => hDC i _
    have hterm : ∀ i, ∫ x, D i x ∂Measure.pi μ = ∫ a, ∫ y, D i (c (a, y)) ∂ν ∂μ 0 := by
      intro i
      rw [← hmp.map_eq, integral_map hcm.aemeasurable (hDm i).aestronglyMeasurable]
      exact integral_prod _ (hDi i)
    change _ ≤ ∑ i, ∫ x, D i x ∂Measure.pi μ
    rw [Fin.sum_univ_succ, hvar, variance_prod_split (μ 0) ν g hgm C hgC,
      add_comm (∫ x, D 0 x ∂Measure.pi μ)]
    refine add_le_add ?_ ?_
    · -- the later factors, by induction
      have hbound : ∀ a, variance (fun y => g (a, y)) ν
          ≤ ∑ j : Fin n, ∫ y, D j.succ (c (a, y)) ∂ν := by
        intro a
        refine (ih (fun j => S j.succ) (fun j => μ j.succ) (fun y => g (a, y))
          (hgm.comp measurable_prodMk_left) C fun y => hgC _).trans_eq ?_
        refine Finset.sum_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun y => ?_)
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [hg, hc, Fin.cons_update]
      have hint : ∀ j : Fin n, Integrable (fun a => ∫ y, D j.succ (c (a, y)) ∂ν) (μ 0) :=
        fun j => (hDi j.succ).integral_prod_left
      simp_rw [hterm]
      rw [← integral_finsetSum _ fun j _ => hint j]
      refine integral_mono_of_nonneg (ae_of_all _ fun a => variance_nonneg _ _)
        (integrable_finsetSum _ fun j _ => hint j) (ae_of_all _ hbound)
    · -- the first factor, by Jensen twice
      set h : S 0 → ℝ := fun a => ∫ y, g (a, y) ∂ν with hh
      have hhm : Measurable h := (hgm.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      have hhC : ∀ a, |h a| ≤ C := fun a => abs_integral_le fun y => hgC _
      have hsec : ∀ a, Integrable (fun y => g (a, y)) ν := fun a =>
        integrable_of_le (hgm.comp measurable_prodMk_left) fun y => hgC _
      -- the square of a difference of two values of `f`, as a function of all three variables
      set F : S 0 × (∀ j : Fin n, S j.succ) → S 0 → ℝ := fun p z => (g p - g (z, p.2)) ^ 2 with hF
      have hFm' : Measurable (Function.uncurry F) :=
        ((hgm.comp measurable_fst).sub
          (hgm.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))).pow_const 2
      have hFC : ∀ p z, |F p z| ≤ (C + C) ^ 2 := fun p z => sq_sub_le (hgC _) (hgC _)
      have hterm0 : ∫ x, D 0 x ∂Measure.pi μ = ∫ a, ∫ y, ∫ z, F (a, y) z ∂μ 0 ∂ν ∂μ 0 := by
        rw [hterm 0]
        refine integral_congr_ae (ae_of_all _ fun a => integral_congr_ae (ae_of_all _ fun y => ?_))
        refine integral_congr_ae (ae_of_all _ fun z => ?_)
        simp only [hF, hg, hc, Fin.update_cons_zero]
      have hswap : ∀ a, ∫ y, ∫ z, F (a, y) z ∂μ 0 ∂ν = ∫ z, ∫ y, F (a, y) z ∂ν ∂μ 0 := by
        intro a
        refine integral_integral_swap (integrable_of_le (C := (C + C) ^ 2) ?_ fun q => hFC _ _)
        exact hFm'.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
      have hinner : ∀ a z, (h a - h z) ^ 2 ≤ ∫ y, F (a, y) z ∂ν := by
        intro a z
        have e : h a - h z = ∫ y, (g (a, y) - g (z, y)) ∂ν := (integral_sub (hsec a) (hsec z)).symm
        rw [e]
        exact sq_integral_le (C := C + C)
          ((hgm.comp measurable_prodMk_left).sub (hgm.comp measurable_prodMk_left))
          fun y => (abs_sub _ _).trans (add_le_add (hgC _) (hgC _))
      have hFz : Measurable fun q : S 0 × S 0 => ∫ y, F (q.1, y) q.2 ∂ν := by
        have : Measurable fun r : (S 0 × S 0) × (∀ j : Fin n, S j.succ) => F (r.1.1, r.2) r.1.2 :=
          hFm'.comp (((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
            (measurable_snd.comp measurable_fst))
        exact (this.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
      have hFzC : ∀ q : S 0 × S 0, |∫ y, F (q.1, y) q.2 ∂ν| ≤ (C + C) ^ 2 := fun q =>
        abs_integral_le fun y => hFC _ _
      have hFzi : ∀ a, Integrable (fun z => ∫ y, F (a, y) z ∂ν) (μ 0) := fun a =>
        integrable_of_le (hFz.comp measurable_prodMk_left) fun z => hFzC (a, z)
      have hFai : Integrable (fun a => ∫ z, ∫ y, F (a, y) z ∂ν ∂μ 0) (μ 0) :=
        integrable_of_le (C := (C + C) ^ 2)
          (hFz.stronglyMeasurable.integral_prod_right' (ν := μ 0)).measurable
          fun a => abs_integral_le fun z => hFzC (a, z)
      have houter : ∀ a, (h a - ∫ z, h z ∂μ 0) ^ 2 ≤ ∫ z, ∫ y, F (a, y) z ∂ν ∂μ 0 := by
        intro a
        have hhi : Integrable h (μ 0) := integrable_of_le hhm hhC
        have e : h a - ∫ z, h z ∂μ 0 = ∫ z, (h a - h z) ∂μ 0 := by
          rw [integral_sub (integrable_const _) hhi]
          simp
        rw [e]
        refine (sq_integral_le (C := C + C) (measurable_const.sub hhm)
          fun z => (abs_sub _ _).trans (add_le_add (hhC _) (hhC _))).trans ?_
        refine integral_mono (integrable_of_le (C := (C + C) ^ 2)
          ((measurable_const.sub hhm).pow_const 2) fun z => sq_sub_le (hhC _) (hhC _)) (hFzi a)
          fun z => hinner a z
      rw [hterm0, variance_eq_integral hhm.aemeasurable]
      simp_rw [hswap]
      exact integral_mono_of_nonneg (ae_of_all _ fun a => sq_nonneg _) hFai (ae_of_all _ houter)

/-- Efron-Stein for a product of probability measures and a bounded function of the factors. -/
theorem T7_efronStein_pi {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*}
    [∀ i, MeasurableSpace (S i)] (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : (∀ i, S i) → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    variance f (Measure.pi μ)
      ≤ ∑ i, ∫ x, ∫ z, (f x - f (Function.update x i z)) ^ 2 ∂μ i ∂Measure.pi μ := by
  set e := (Fintype.equivFin ι).symm with he
  set Φ := MeasurableEquiv.piCongrLeft S e with hΦ
  have hmp := measurePreserving_piCongrLeft μ e
  have hupd : ∀ (x : ∀ k, S (e k)) (k : Fin (Fintype.card ι)) (z : S (e k)),
      Function.update (Φ x) (e k) z = Φ (Function.update x k z) := by
    intro x k z
    funext i
    obtain ⟨k', rfl⟩ := e.surjective i
    have h1 : ∀ y : ∀ k, S (e k), Φ y (e k') = y k' := fun y =>
      Equiv.piCongrLeft_apply_apply S e y k'
    rw [h1]
    by_cases hk : k' = k
    · subst hk
      simp
    · rw [Function.update_of_ne (e.injective.ne hk), Function.update_of_ne hk, h1]
  have hvar : variance f (Measure.pi μ) = variance (fun x => f (Φ x)) (Measure.pi fun k => μ (e k)) := by
    rw [← hmp.map_eq, variance_map (hmp.map_eq ▸ hf.aemeasurable) Φ.measurable.aemeasurable]
    rfl
  have hterm : ∀ k, ∫ x, ∫ z, (f x - f (Function.update x (e k) z)) ^ 2 ∂μ (e k) ∂Measure.pi μ
      = ∫ x, ∫ z, (f (Φ x) - f (Φ (Function.update x k z))) ^ 2 ∂μ (e k)
          ∂Measure.pi fun k => μ (e k) := by
    intro k
    rw [← hmp.integral_comp Φ.measurableEmbedding]
    simp only [← hΦ, hupd]
  rw [hvar, ← Equiv.sum_comp e]
  simp_rw [hterm]
  exact efronStein_fin _ (fun k => S (e k)) (fun k => μ (e k)) (fun x => f (Φ x))
    (hf.comp Φ.measurable) C fun x => hC _

/-! ## Given a random variable -/

/-- **Node 23.T7.** The factors `X i` are independent given `G`, with conditional laws `κ i`; `W` is a
bounded measurable function of `G` and the factors. The expected conditional variance of `W` given `G`
is at most the sum over `i` of the expected square of the change of `W` when the `i`-th factor is drawn
again from `κ i`. -/
theorem T7_efronStein {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Ω → 𝒴) (hG : Measurable G)
    (X : ∀ i, Ω → S i) (hX : ∀ i, Measurable (X i))
    (κ : ∀ i, Kernel 𝒴 (S i)) [∀ i, IsMarkovKernel (κ i)]
    (K : Kernel 𝒴 (∀ i, S i)) [IsMarkovKernel K]
    (hK : ∀ y, K y = Measure.pi fun i => κ i y)
    (hlaw : P.map (fun ω => (G ω, fun i => X i ω)) = (P.map G) ⊗ₘ K)
    (w : 𝒴 → (∀ i, S i) → ℝ) (hw : Measurable (Function.uncurry w)) (C : ℝ)
    (hC : ∀ y x, |w y x| ≤ C) :
    ∫ ω, condVar (MeasurableSpace.comap G inferInstance) (fun ω => w (G ω) fun i => X i ω) P ω ∂P
      ≤ ∑ i, ∫ y, ∫ x, ∫ z, (w y x - w y (Function.update x i z)) ^ 2 ∂κ i y ∂K y ∂(P.map G) := by
  set ρ := P.map G with hρ
  have : IsProbabilityMeasure ρ :=
    ⟨by rw [hρ, Measure.map_apply hG MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  set Z : Ω → 𝒴 × (∀ i, S i) := fun ω => (G ω, fun i => X i ω) with hZ
  have hZm : Measurable Z := hG.prodMk (measurable_pi_iff.2 hX)
  have hm : MeasurableSpace.comap G inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    hG.comap_le
  set W : Ω → ℝ := fun ω => w (G ω) fun i => X i ω with hW
  have hWm : Measurable W := hw.comp hZm
  have hWi : Integrable W P := integrable_of_le hWm fun ω => hC _ _
  -- the conditional expectation is the mean under the conditional law
  set g : 𝒴 → ℝ := fun y => ∫ x, w y x ∂K y with hg
  have hgm : Measurable g := (hw.stronglyMeasurable.integral_kernel_prod_right' (κ := K)).measurable
  have hgC : ∀ y, |g y| ≤ C := fun y => abs_integral_le fun x => hC _ _
  have hce : (fun ω => g (G ω)) =ᵐ[P] P[W | MeasurableSpace.comap G inferInstance] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hm hWi (fun s _ _ => ?_) (fun s hs _ => ?_) ?_
    · exact (integrable_of_le (hgm.comp hG) fun ω => hgC _).integrableOn
    · obtain ⟨t, ht, rfl⟩ := hs
      have h1 : ∫ ω in G ⁻¹' t, g (G ω) ∂P = ∫ y in t, g y ∂ρ :=
        (setIntegral_map ht hgm.aestronglyMeasurable hG.aemeasurable).symm
      have h2 : ∫ ω in G ⁻¹' t, W ω ∂P = ∫ p in t ×ˢ Set.univ, w p.1 p.2 ∂(P.map Z) := by
        rw [setIntegral_map (ht.prod MeasurableSet.univ) (f := fun p => w p.1 p.2)
          (show AEStronglyMeasurable (Function.uncurry w) (P.map Z) from hw.aestronglyMeasurable)
          hZm.aemeasurable]
        have : Z ⁻¹' (t ×ˢ Set.univ) = G ⁻¹' t := by
          ext ω
          simp [hZ]
        rw [this]
      rw [h1, h2, hlaw, Measure.setIntegral_compProd ht MeasurableSet.univ]
      · simp only [Measure.restrict_univ, hg]
      · exact (integrable_of_le (f := fun p : 𝒴 × (∀ i, S i) => w p.1 p.2) hw
          fun p => hC _ _).integrableOn
    · exact (hgm.comp (comap_measurable G)).aestronglyMeasurable
  -- the left side is the mean of the variances under the conditional laws
  have hsqm : Measurable fun p : 𝒴 × (∀ i, S i) => (w p.1 p.2 - g p.1) ^ 2 :=
    (hw.sub (hgm.comp measurable_fst)).pow_const 2
  have hlhs : ∫ ω, condVar (MeasurableSpace.comap G inferInstance) W P ω ∂P
      = ∫ y, variance (w y) (K y) ∂ρ := by
    rw [condVar, integral_condExp hm]
    have h1 : ∫ ω, ((W - P[W | MeasurableSpace.comap G inferInstance]) ^ 2) ω ∂P
        = ∫ ω, (w (Z ω).1 (Z ω).2 - g (Z ω).1) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hce] with ω hω
      rw [Pi.pow_apply, Pi.sub_apply, ← hω]
    rw [h1, ← integral_map (f := fun p : 𝒴 × (∀ i, S i) => (w p.1 p.2 - g p.1) ^ 2)
      hZm.aemeasurable hsqm.aestronglyMeasurable, hlaw, Measure.integral_compProd]
    · refine integral_congr_ae (ae_of_all _ fun y => ?_)
      have hwy : AEMeasurable (w y) (K y) := (hw.comp measurable_prodMk_left).aemeasurable
      change ∫ x, (w y x - g y) ^ 2 ∂K y = variance (w y) (K y)
      rw [variance_eq_integral hwy]
    · exact integrable_of_le hsqm fun p => sq_sub_le (hC _ _) (hgC _)
  -- the terms on the right are integrable in the value of `G`
  set D : ι → 𝒴 → ℝ := fun i y => ∫ x, ∫ z, (w y x - w y (Function.update x i z)) ^ 2 ∂κ i y ∂K y
    with hD
  have hDm : ∀ i, Measurable (D i) := by
    intro i
    have hF : Measurable fun r : (𝒴 × (∀ i, S i)) × S i =>
        (w r.1.1 r.1.2 - w r.1.1 (Function.update r.1.2 i r.2)) ^ 2 := by
      have h2 : Measurable fun r : (𝒴 × (∀ i, S i)) × S i => (r.1.1, Function.update r.1.2 i r.2) :=
        (measurable_fst.comp measurable_fst).prodMk
          (measurable_update'.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact ((hw.comp measurable_fst).sub (hw.comp h2)).pow_const 2
    have h1 := (hF.stronglyMeasurable.integral_kernel_prod_right'
      (κ := (κ i).comap Prod.fst measurable_fst))
    simp only [Kernel.comap_apply] at h1
    exact (h1.integral_kernel_prod_right' (κ := K)).measurable
  have hDi : ∀ i, Integrable (D i) ρ := fun i =>
    integrable_of_le (C := (C + C) ^ 2) (hDm i) fun y =>
      abs_integral_le fun x => abs_integral_le fun z => sq_sub_le (hC _ _) (hC _ _)
  change _ ≤ ∑ i, ∫ y, D i y ∂ρ
  rw [hlhs, ← integral_finsetSum _ fun i _ => hDi i]
  refine integral_mono_of_nonneg (ae_of_all _ fun y => variance_nonneg _ _)
    (integrable_finsetSum _ fun i _ => hDi i) (ae_of_all _ fun y => ?_)
  have h := T7_efronStein_pi (fun i => κ i y) (w y) (hw.comp measurable_prodMk_left) C (hC y)
  rw [← hK y] at h
  exact h

end MoT.Pf.S23_T7
