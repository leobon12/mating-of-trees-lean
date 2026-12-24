import MoT.Pf.S21_main

/-!
# Theorem 23.2 in every chart

The ratio of the diameter of an interval of the curve and the capacity of the hull does not change under a similarity (`ratio_smul`), so 23.2 holds
in every chart, also in one which is chosen with the sample: `thm23_2_any`, with ordinary integrals. `capacity_genuine`: the word `capacity` is the leading
coefficient of every exterior map of the hull and does not depend on the enumeration `e`. `uniform`: one mesh for all partitions.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Pointwise
namespace MoT.FullTB
open MoT MoT.Sfc MoT.Sec23
open MoT.Pf.S23_C1 (out)

/-- An exterior map can be turned to a normalizer; the modulus of the coefficient does not change. -/
theorem turn {A : Set ℂ} {F : ℂ → ℂ} {a b z : ℂ} (h : IsExtMap A F a b) (hz : z ∈ out A) :
    ∃ a', IsNormalizer A z a' b ∧ ‖a'‖ = ‖a‖ := by
  obtain ⟨ha, hd, hi, him, hb⟩ := h
  rw [← him] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' : 1 < ‖w‖ := hw
  have hw0 : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (zero_lt_one.trans hw').ne'
  set u : ℂ := w / ‖w‖ with hu
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self (zero_lt_one.trans hw').ne']
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hrot : MapsTo (fun v => u * v) {w | 1 < ‖w‖} {w | 1 < ‖w‖} := fun v (hv : 1 < ‖v‖) => by
    show 1 < ‖u * v‖
    rwa [norm_mul, hu1, one_mul]
  refine ⟨a * u, ⟨fun v => F (u * v), ⟨mul_ne_zero ha hu0, ?_, ?_, ?_, ?_⟩, ‖w‖, hw', ?_⟩, by rw [norm_mul, hu1, mul_one]⟩
  · exact hd.comp ((differentiable_id.const_mul u).differentiableOn) hrot
  · exact fun v₁ h₁ v₂ h₂ h => mul_left_cancel₀ hu0 (hi (hrot h₁) (hrot h₂) h)
  · have : (fun v => u * v) '' {w | 1 < ‖w‖} = {w | 1 < ‖w‖} := by
      refine Subset.antisymm hrot.image_subset fun v (hv : 1 < ‖v‖) => ⟨u⁻¹ * v, ?_, ?_⟩
      · show 1 < ‖u⁻¹ * v‖
        rwa [norm_mul, norm_inv, hu1, inv_one, one_mul]
      · simp only [mul_inv_cancel_left₀ hu0]
    rw [show (fun v => F (u * v)) = F ∘ fun v => u * v from rfl, image_comp, this, him]
  · have htend : Tendsto (fun v => u * v) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine (tendsto_norm_cobounded_atTop (E := ℂ)).congr fun v => ?_
      rw [norm_mul, hu1, one_mul]
    refine (hb.comp htend).congr fun v => ?_
    simp only [Function.comp_apply, mul_assoc]
  · have : u * (‖w‖ : ℂ) = w := by rw [hu, div_mul_cancel₀ _ hw0]
    simp only [this]

/-- The word `capacity` is the leading coefficient in modulus of EVERY exterior map of the hull, for every dense
enumeration: it does not depend on `e`, and the default `(1, 0)` is never taken. -/
theorem capacity_genuine {η : ℝ → ℂ} (hη : Continuous η) (hs : Function.Surjective η) {e : ℕ → ℝ} (he : DenseRange e)
    {T : ℝ} (hn : (η '' Icc (-T) T).Nontrivial) :
    (∃ F a b, IsExtMap (η '' Icc (-T) T) F a b) ∧
      ∀ F a b, IsExtMap (η '' Icc (-T) T) F a b → capacity e T η = ‖a‖ := by
  set K := η '' Icc (-T) T with hK
  have hKc : IsCompact K := isCompact_Icc.image hη
  have hKn : IsConnected K := ⟨hn.nonempty, isPreconnected_Icc.image η hη.continuousOn⟩
  obtain ⟨F₀, a₀, b₀, hF₀⟩ : ∃ F a b, IsExtMap K F a b := MoT.Pf.S23_C1.exterior_exists hKc hKn hn
  refine ⟨⟨F₀, a₀, b₀, hF₀⟩, fun F a b hF => ?_⟩
  have hne : (out K).Nonempty := by
    rw [← hF₀.2.2.2.1]
    exact ⟨F₀ 2, mem_image_of_mem _ (by simp)⟩
  have hopen : IsOpen (out K) := by
    refine isOpen_iff_forall_mem_open.2 fun w hw => ?_
    refine ⟨connectedComponentIn Kᶜ w, fun x hx => ?_, hKc.isClosed.isOpen_compl.connectedComponentIn,
      mem_connectedComponentIn hw.1⟩
    refine ⟨connectedComponentIn_subset _ _ hx, ?_⟩
    rw [← connectedComponentIn_eq hx]
    exact hw.2
  have hfirst : η (e (firstOutside e K η)) ∈ out K := by
    have h1 : (η ⁻¹' out K).Nonempty := by
      obtain ⟨w, hw⟩ := hne
      obtain ⟨t, rfl⟩ := hs w
      exact ⟨t, hw⟩
    obtain ⟨n, hn'⟩ := he.exists_mem_open (hopen.preimage hη) h1
    exact Nat.sInf_mem (s := {n | η (e n) ∈ out K}) ⟨n, hn'⟩
  obtain ⟨a', h', hn'⟩ := turn hF hfirst
  have hex : ∃ p : ℂ × ℂ, IsNormalizer K (η (e (firstOutside e K η))) p.1 p.2 := ⟨(a', b), h'⟩
  have h : IsNormalizer K (η (e (firstOutside e K η))) (normPair e T η).1 (normPair e T η).2 := by
    have e1 : normPair e T η = hex.choose := dite_eq_left hex
    rw [e1]
    exact hex.choose_spec
  rw [← hn', ← (h.unique hKc hKn hn h').1]
  rfl

/-- A similarity `z ↦ f z` multiplies the capacity by `‖f‖`. -/
theorem extMap_smul {A : Set ℂ} {F : ℂ → ℂ} {a b f : ℂ} (hf : f ≠ 0) (h : IsExtMap A F a b) :
    IsExtMap ((fun z => f * z) '' A) (fun w => f * F w) (f * a) (f * b) := by
  obtain ⟨ha, hd, hi, him, hb⟩ := h
  refine ⟨mul_ne_zero hf ha, hd.const_mul f, fun x hx y hy hxy => hi hx hy (mul_left_cancel₀ hf hxy), ?_, ?_⟩
  · rw [show (fun w => f * F w) = (fun z => f * z) ∘ F from rfl, image_comp, him]
    set H : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ f hf with hH
    have hfun : (fun z => f * z) = H := rfl
    rw [hfun]
    have key : ∀ z, H z ∈ out (H '' A) ↔ z ∈ out A := fun z => by
      have hc : (H '' A)ᶜ = H '' Aᶜ := (image_compl_eq H.bijective).symm
      have hb' : ∀ s : Set ℂ, Bornology.IsBounded (H '' s) ↔ Bornology.IsBounded s := fun s => by
        have e1 : H '' s = f • s := rfl
        refine ⟨fun h => ?_, fun h => e1 ▸ h.smul₀ f⟩
        have h2 := h.smul₀ f⁻¹
        rwa [e1, inv_smul_smul₀ hf] at h2
      constructor
      · rintro ⟨h1, h2⟩
        have hz : z ∈ Aᶜ := fun hz => h1 (mem_image_of_mem _ hz)
        refine ⟨hz, fun hbd => h2 ?_⟩
        rw [hc, ← H.image_connectedComponentIn hz]
        exact (hb' _).2 hbd
      · rintro ⟨hz, h2⟩
        refine ⟨fun h1 => hz ((H.injective.mem_set_image).1 h1), fun hbd => h2 ?_⟩
        rw [hc, ← H.image_connectedComponentIn hz] at hbd
        exact (hb' _).1 hbd
    ext w
    obtain ⟨z, rfl⟩ := H.surjective w
    rw [key, H.injective.mem_set_image]
  · refine (hb.const_mul f).congr fun w => ?_
    ring

/-- The ratio of 23.2 is the same in every chart: the choice of the first-hit chart costs nothing. -/
theorem ratio_smul {η : ℝ → ℂ} (hη : Continuous η) (hs : Function.Surjective η) {e : ℕ → ℝ} (he : DenseRange e)
    {T : ℝ} (hn : (η '' Icc (-T) T).Nontrivial) {f : ℂ} (hf : f ≠ 0) (I : Set ℝ) :
    Metric.diam ((fun t => f * η t) '' I) / capacity e T (fun t => f * η t) =
      Metric.diam (η '' I) / capacity e T η := by
  have him : ∀ J : Set ℝ, (fun t => f * η t) '' J = (fun z => f * z) '' (η '' J) := fun J => by rw [image_image]
  obtain ⟨⟨F, a, b, hF⟩, h1⟩ := capacity_genuine hη hs he hn
  have hs' : Function.Surjective fun t => f * η t := fun w => by
    obtain ⟨t, ht⟩ := hs (f⁻¹ * w)
    exact ⟨t, by simp only [ht, mul_inv_cancel_left₀ hf]⟩
  have hn' : ((fun t => f * η t) '' Icc (-T) T).Nontrivial := by
    rw [him]; exact hn.image (mul_right_injective₀ hf)
  have h2 := (capacity_genuine (hη.const_mul f) hs' he hn').2 (fun w => f * F w) (f * a) (f * b) (by
    rw [him]; exact extMap_smul hf hF)
  rw [h2, h1 F a b hF, him, norm_mul, show (fun z => f * z) '' (η '' I) = f • (η '' I) from rfl, diam_smul₀,
    mul_div_mul_left _ _ (norm_ne_zero_iff.2 hf)]

variable {Ω : Type} [MeasurableSpace Ω]

/-- On almost every sample the hull is not one point, the capacity is that of every exterior map, positive, and the
diameter of the hull is at most a constant times it. -/
theorem ae_capacity (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) (e : ℕ → ℝ) (he : DenseRange e) :
    ∀ᵐ x ∂P, let η := (quantumCurve γ (h x) (ξ x)).η
      Continuous η ∧ Function.Surjective η ∧ (η '' Icc (-T) T).Nontrivial ∧ 0 < capacity e T η ∧
        ∀ F a b, IsExtMap (η '' Icc (-T) T) F a b → capacity e T η = ‖a‖ := by
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
  obtain ⟨hm, hp, hs, h0, h00, -⟩ := hx
  have hn : ((quantumCurve γ (h x) (ξ x)).η '' Icc (-T) T).Nontrivial := by
    refine not_subsingleton_iff.1 fun hsub => ?_
    have e0 : (quantumCurve γ (h x) (ξ x)).η T = (quantumCurve γ (h x) (ξ x)).η 0 :=
      hsub ⟨T, ⟨by linarith, le_rfl⟩, rfl⟩ ⟨0, ⟨by linarith, hT.le⟩, rfl⟩
    have h1 : T ∈ (quantumCurve γ (h x) (ξ x)).η ⁻¹' {0} := e0.trans h00
    have h2 : (0 : ℝ) ∈ (quantumCurve γ (h x) (ξ x)).η ⁻¹' {0} := h00
    rw [h0] at h1 h2
    exact hT.ne' (h1.trans h2.symm)
  exact ⟨hp.1, hs, hn, (MoT.Pf.S23_C4a.diam_le_capacity hp.1 hs he hn).2, (capacity_genuine hp.1 hs he hn).2⟩

/-- **23.2 in every chart**: the curve may be multiplied by any factor `f x ≠ 0`, chosen with the sample;
the expectations are finite from some `n` on, and the ordinary integrals tend to zero. -/
theorem thm23_2_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T) (f : Ω → ℂ) (hf : ∀ x, f x ≠ 0)
    (e : ℕ → ℝ) (he : DenseRange e) (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ)
    (hmono : ∀ n, Monotone (t n)) (h0 : ∀ n, t n 0 = -T) (h1 : ∀ n, t n (Fin.last (N n)) = T)
    (hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) :
    let c : Ω → ℝ → ℂ := fun x s => f x * (quantumCurve γ (h x) (ξ x)).η s
    let S : ℕ → Ω → ℝ := fun n x => ∑ i : Fin (N n),
      (Metric.diam (c x '' Icc (t n i.castSucc) (t n i.succ)) / capacity e T (c x)) ^ 3
    (∀ n, AEMeasurable (S n) P) ∧ (∀ᶠ n in atTop, Integrable (S n) P) ∧ Tendsto (fun n => ∫ x, S n x ∂P) atTop (𝓝 0) := by
  intro c S
  obtain ⟨hm, hl⟩ := MoT.Pf.S21_main.thm23_2 γ hγ P h ξ hC T hT e he N t hmono h0 h1 hmesh
  set S' : ℕ → Ω → ℝ := fun n x => ∑ i : Fin (N n),
      (Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (t n i.castSucc) (t n i.succ)) /
        capacity e T (quantumCurve γ (h x) (ξ x)).η) ^ 3 with hS'
  have hE : ∀ n, S' n =ᵐ[P] S n := fun n => by
    filter_upwards [ae_capacity γ hγ P h ξ hC T hT e he] with x hx
    exact Finset.sum_congr rfl fun i _ => by rw [ratio_smul hx.1 hx.2.1 he hx.2.2.1 (hf x)]
  have hnn : ∀ n x, 0 ≤ S n x := fun n x =>
    Finset.sum_nonneg fun i _ => pow_nonneg (div_nonneg Metric.diam_nonneg (norm_nonneg _)) 3
  have hm' : ∀ n, AEMeasurable (S n) P := fun n => (hm n).congr (hE n)
  have hl' : Tendsto (fun n => ∫⁻ x, ENNReal.ofReal (S n x) ∂P) atTop (𝓝 0) :=
    hl.congr fun n => lintegral_congr_ae ((hE n).mono fun x hx => congrArg ENNReal.ofReal hx)
  refine ⟨hm', ?_, ?_⟩
  · filter_upwards [hl'.eventually_lt_const ENNReal.zero_lt_top] with n hn
    refine ⟨(hm' n).aestronglyMeasurable, ?_⟩
    rwa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall (hnn n))]
  · have h3 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl'
    refine h3.congr fun n => ?_
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (hnn n)) (hm' n).aestronglyMeasurable]
    rfl

/-- The same with one mesh for all partitions: `δ` depends on `ε` only, not on the partition. -/
theorem uniform (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℝ) (hT : 0 < T)
    (e : ℕ → ℝ) (he : DenseRange e) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (N : ℕ) (t : Fin (N + 1) → ℝ), Monotone t → t 0 = -T → t (Fin.last N) = T →
      (∀ i : Fin N, t i.succ - t i.castSucc ≤ δ) →
      ∫⁻ x, ENNReal.ofReal (∑ i : Fin N, (Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (t i.castSucc) (t i.succ)) /
        capacity e T (quantumCurve γ (h x) (ξ x)).η) ^ 3) ∂P < ε := by
  by_contra hno
  push Not at hno
  choose N t h1 h2 h3 h4 h5 using fun n : ℕ => hno (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  have hl := (MoT.Pf.S21_main.thm23_2 γ hγ P h ξ hC T hT e he N t h1 h2 h3 (fun r hr => by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hr] with n hn i
    exact (h4 n i).trans hn.le)).2
  obtain ⟨n, hn⟩ := (hl.eventually_lt_const hε).exists
  exact absurd (h5 n) (not_le.2 hn)

end MoT.FullTB
