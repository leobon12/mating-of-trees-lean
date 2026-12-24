import MoT.Pf.S02_C7
import MoT.Pf.S02_Dynkin

/-!
# Number 24.N1, estimates: how often the simultaneous running minima meet a short interval

For `p = expo ρ` the probability that a simultaneous running minimum of both coordinates lies in `[1, 1+ε]` is of the
order `ε^{p/2}`: the past must stay in a sector shifted by `√ε` (survival of planar Brownian motion, 2.C3), and the
future, which is independent of it, has size `√ε`. The same independence gives that the minima are unbounded.
-/

set_option autoImplicit false

universe u

noncomputable section

namespace MoT.Pf.S24_N1

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev InteractingSLE MoT.Pf.S02_C0 MoT.Pf.S02_C5 MoT.Pf.S02_C6

/-! ## Events on the path space -/

/-- The paths with a simultaneous running minimum in `[a,b]`. -/
def meets (a b : ℝ≥0) : Set C(ℝ≥0, ℝ × ℝ) := {y | (simMin y ∩ Icc a b).Nonempty}

/-- The paths whose value at time `t` is nowhere more than `x` above an earlier value. -/
def low (t : ℝ≥0) (x : ℝ) : Set C(ℝ≥0, ℝ × ℝ) := {v | ∀ s ≤ t, (v t).1 - (v s).1 ≤ x ∧ (v t).2 - (v s).2 ≤ x}

/-- The paths with a simultaneous running minimum in `[1,2]` at which both coordinates are below `-1`. -/
def deep : Set C(ℝ≥0, ℝ × ℝ) := {y | ∃ t ∈ Icc (1 : ℝ≥0) 2, t ∈ simMin y ∧ (y t).1 ≤ -1 ∧ (y t).2 ≤ -1}

lemma isClosed_record : IsClosed {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1} := by
  have e : {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1} =
      ⋂ s : ℝ≥0, {q | (q.1 q.2).1 ≤ (q.1 (min s q.2)).1} ∩ {q | (q.1 q.2).2 ≤ (q.1 (min s q.2)).2} := by
    ext q
    simp only [mem_iInter, mem_inter_iff, mem_ofPred_eq]
    constructor
    · exact fun h s => h _ (min_le_right _ _)
    · intro h s hs
      have := h s
      rwa [min_eq_left hs] at this
  rw [e]
  refine isClosed_iInter fun s => ?_
  have h1 : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => q.1 q.2 := continuous_eval
  have h2 : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => q.1 (min s q.2) :=
    continuous_eval.comp (continuous_fst.prodMk (continuous_const.min continuous_snd))
  exact (isClosed_le h1.fst h2.fst).inter (isClosed_le h1.snd h2.snd)

lemma isClosed_proj (a b : ℝ≥0) {C : Set (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} (hC : IsClosed C) :
    IsClosed {y | ∃ t ∈ Icc a b, (y, t) ∈ C} := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have h : IsClosed ((fun q : C(ℝ≥0, ℝ × ℝ) × Icc a b => (q.1, (q.2 : ℝ≥0))) ⁻¹' C) :=
    hC.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have e : {y | ∃ t ∈ Icc a b, (y, t) ∈ C} =
      Prod.fst '' ((fun q : C(ℝ≥0, ℝ × ℝ) × Icc a b => (q.1, (q.2 : ℝ≥0))) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(y, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨y', t⟩, h, rfl⟩
      exact ⟨t, t.2, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

lemma isClosed_meets (a b : ℝ≥0) : IsClosed (meets a b) := by
  have e : meets a b = {y | ∃ t ∈ Icc a b, (y, t) ∈ {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1}} := by
    ext y
    exact ⟨fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩, fun ⟨t, h1, h2⟩ => ⟨t, h2, h1⟩⟩
  rw [e]
  exact isClosed_proj a b isClosed_record

lemma isClosed_low (t : ℝ≥0) (x : ℝ) : IsClosed (low t x) := by
  have e : low t x = ⋂ s ∈ Iic t, {v | (v t).1 - (v s).1 ≤ x} ∩ {v | (v t).2 - (v s).2 ≤ x} := by
    ext v
    simp only [low, mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_Iic]
  rw [e]
  refine isClosed_biInter fun s _ => ?_
  have h : ∀ r : ℝ≥0, Continuous fun v : C(ℝ≥0, ℝ × ℝ) => v r := fun r => continuous_eval_const r
  exact (isClosed_le ((h t).fst.sub (h s).fst) continuous_const).inter
    (isClosed_le ((h t).snd.sub (h s).snd) continuous_const)

lemma isClosed_deep : IsClosed deep := by
  have e : deep = {y | ∃ t ∈ Icc (1 : ℝ≥0) 2, (y, t) ∈
      ({q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1} ∩
        ({q | (q.1 q.2).1 ≤ -1} ∩ {q | (q.1 q.2).2 ≤ -1}))} := rfl
  rw [e]
  have h1 : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => q.1 q.2 := continuous_eval
  exact isClosed_proj _ _ (isClosed_record.inter
    ((isClosed_le h1.fst continuous_const).inter (isClosed_le h1.snd continuous_const)))

/-! ## The size of a path on `[0,1]` -/

instance : CompactSpace (Icc (0 : ℝ≥0) 1) := isCompact_iff_compactSpace.1 isCompact_Icc

/-- The supremum norm on `[0,1]`, plus one. -/
def size (y : C(ℝ≥0, ℝ × ℝ)) : ℝ := ‖y.restrict (Icc (0 : ℝ≥0) 1)‖ + 1

lemma one_le_size (y : C(ℝ≥0, ℝ × ℝ)) : 1 ≤ size y := le_add_of_nonneg_left (norm_nonneg _)

lemma continuous_size : Continuous size :=
  (continuous_norm.comp (ContinuousMap.continuous_restrict _)).add continuous_const

lemma norm_le_size (y : C(ℝ≥0, ℝ × ℝ)) {u : ℝ≥0} (hu : u ≤ 1) : ‖y u‖ ≤ size y :=
  ((y.restrict (Icc (0 : ℝ≥0) 1)).norm_coe_le_norm ⟨u, zero_le, hu⟩).trans (le_add_of_nonneg_right zero_le_one)

/-! ## The closed sector -/

lemma mem_cone_whiten {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (z : ℝ × ℝ) :
    whiten σ ρ z ∈ cone (angle ρ) (angle ρ) ↔ 0 ≤ z.1 ∧ 0 ≤ z.2 := by
  have hs := sin_angle_pos hρ
  have h1 : turn (angle ρ) (angle ρ) = 1 := by simp [turn]
  have h2 : (whiten σ ρ z).im = z.2 / σ := whiten_im σ ρ z
  have h4 : (whiten σ ρ z).re = (z.1 + z.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := whiten_re σ ρ z
  have h3 : (MoT.Pf.S02_C3.refl (angle ρ) (whiten σ ρ z)).im = z.1 / σ := by
    unfold MoT.Pf.S02_C3.refl
    rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Complex.conj_re, Complex.conj_im,
      h2, h4]
    have := hs.ne'
    have := hσ.ne'
    field_simp
    ring
  simp only [cone, mem_ofPred_eq, h1, one_mul, h2, h3, le_div_iff₀ hσ, zero_mul]
  exact and_comm

lemma whiten_add (σ ρ : ℝ) (z z' : ℝ × ℝ) : whiten σ ρ (z + z') = whiten σ ρ z + whiten σ ρ z' := by
  unfold whiten
  simp only [Prod.fst_add, Prod.snd_add]
  push_cast
  ring

lemma whiten_diag {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (x : ℝ) :
    whiten σ ρ (x, x) = ((x / (σ * Real.sin (angle ρ / 2)) : ℝ) : ℂ) * mid (angle ρ) := by
  have hθ := angle_mem hρ
  have hs : 0 < Real.sin (angle ρ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hθ.1])
  have hc : 0 < Real.cos (angle ρ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have e : angle ρ = 2 * (angle ρ / 2) := by ring
  have hsin : Real.sin (angle ρ) = 2 * Real.sin (angle ρ / 2) * Real.cos (angle ρ / 2) := by
    conv_lhs => rw [e]
    rw [Real.sin_two_mul]
  have hcos : Real.cos (angle ρ) = 2 * Real.cos (angle ρ / 2) ^ 2 - 1 := by
    conv_lhs => rw [e]
    rw [Real.cos_two_mul]
  have := hs.ne'
  have := hc.ne'
  have := hσ.ne'
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, mid, Complex.exp_ofReal_mul_I_re]
    have h : (whiten σ ρ (x, x)).re = (x + x * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := whiten_re σ ρ (x, x)
    rw [h, hsin, hcos]
    field_simp
    ring
  · rw [Complex.im_ofReal_mul, mid, Complex.exp_ofReal_mul_I_im]
    have h : (whiten σ ρ (x, x)).im = x / σ := whiten_im σ ρ (x, x)
    rw [h]
    field_simp

/-! ## The past stays in a shifted sector -/

section Survival

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {σ ρ : ℝ} {W : ℝ≥0 → Ω → ℝ × ℝ}

/-- The event in terms of the reversed path. -/
lemma low_reversed (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (x : ℝ) :
    ∃ (𝓗 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓗 X P ∧ (∀ ω, X 0 ω = 0) ∧
      (pathC W hWc ⁻¹' low 1 x : Set Ω) =ᵐ[P]
        {ω | ∀ u ≤ (1 : ℝ≥0), X u ω + ((x / (σ * Real.sin (angle ρ / 2)) : ℝ) : ℂ) * mid (angle ρ)
          ∈ cone (angle ρ) (angle ρ)} := by
  obtain ⟨𝓗, X, hX, hX0, hae⟩ := exists_reversed hσ hρ hW (B := fun t ω => whiten σ ρ (W t ω))
    (ae_of_all _ fun _ _ => rfl) 1
  refine ⟨𝓗, X, hX, hX0, ?_⟩
  filter_upwards [hae] with ω h
  have key : ∀ u ≤ (1 : ℝ≥0), (X u ω + ((x / (σ * Real.sin (angle ρ / 2)) : ℝ) : ℂ) * mid (angle ρ)
      ∈ cone (angle ρ) (angle ρ) ↔ (W 1 ω).1 - (W (1 - u) ω).1 ≤ x ∧ (W 1 ω).2 - (W (1 - u) ω).2 ≤ x) := by
    intro u hu
    rw [h u hu, ← whiten_diag hσ hρ, ← whiten_sub, ← whiten_add, mem_cone_whiten hσ hρ]
    simp only [Prod.fst_add, Prod.fst_sub, Prod.snd_add, Prod.snd_sub]
    exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)
  refine propext ⟨fun hl u hu => (key u hu).2 (hl (1 - u) tsub_le_self), fun hr s hs => ?_⟩
  have := (key (1 - s) tsub_le_self).1 (hr (1 - s) tsub_le_self)
  rwa [tsub_tsub_cancel_of_le hs] at this

lemma low_le (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ W P →
      ∀ hWc : ∀ ω, Continuous fun t => W t ω, ∀ x : ℝ, 0 < x →
        P (pathC W hWc ⁻¹' low 1 x) ≤ ENNReal.ofReal (K * x ^ expo ρ) := by
  have hθ := angle_mem hρ
  obtain ⟨K, hK0, h⟩ := staying_le.{u} (θ := angle ρ) hθ
  have hs : 0 < σ * Real.sin (angle ρ / 2) :=
    mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hθ.1]))
  refine ⟨K * (σ * Real.sin (angle ρ / 2))⁻¹ ^ expo ρ, by positivity, fun Ω mΩ P W hW hWc x hx => ?_⟩
  obtain ⟨𝓗, X, hX, hX0, hae⟩ := low_reversed hσ hρ hW hWc x
  rw [measure_congr hae]
  refine (h Ω mΩ P 𝓗 X hX hX0 _ (div_pos hx hs) 1 one_pos).trans_eq ?_
  rw [NNReal.coe_one, Real.one_rpow, mul_one, div_eq_inv_mul x,
    Real.mul_rpow (inv_nonneg.2 hs.le) hx.le, ← mul_assoc]
  rfl

lemma low_ge (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : ∃ k x₁ : ℝ, 0 < k ∧ 0 < x₁ ∧
    ∀ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ W P →
      ∀ hWc : ∀ ω, Continuous fun t => W t ω, ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ENNReal.ofReal (k * x ^ expo ρ) ≤ P (pathC W hWc ⁻¹' low 1 x) := by
  have hθ := angle_mem hρ
  obtain ⟨k, ε₁, hk, hε₁, h⟩ := staying_ge.{u} (θ := angle ρ) (m := 1) (r := (mid (angle ρ)).im) hθ one_pos
    (mid_im_pos hθ) (by rw [one_mul])
  have hs : 0 < σ * Real.sin (angle ρ / 2) :=
    mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hθ.1]))
  refine ⟨k * (σ * Real.sin (angle ρ / 2))⁻¹ ^ expo ρ, ε₁ * (σ * Real.sin (angle ρ / 2)), by positivity,
    mul_pos hε₁ hs, fun Ω mΩ P W hW hWc x hx hx1 => ?_⟩
  obtain ⟨𝓗, X, hX, hX0, hae⟩ := low_reversed hσ hρ hW hWc x
  rw [measure_congr hae]
  refine le_trans (le_of_eq ?_) ((h Ω mΩ P 𝓗 X hX hX0 _ (div_pos hx hs) ((div_le_iff₀ hs).2 hx1) 1 le_rfl
    one_le_two).trans (measure_mono fun ω hω => hω.1))
  rw [div_eq_inv_mul x, Real.mul_rpow (inv_nonneg.2 hs.le) hx.le, ← mul_assoc]
  rfl

end Survival

/-! ## Moments, independence, and the two bounds -/

section Bounds

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
  {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

lemma lintegral_size_lt_top (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) {p : ℝ} (hp : p ≤ 2) :
    ∫⁻ ω, ENNReal.ofReal (size (pathC W hWc ω) ^ p) ∂P < ⊤ := by
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := exists_isIncrFilt hσ hρ hW
  obtain ⟨B, hB, hB0, haeB⟩ := isPlanarBrownian_whiten hσ hρ hZ' hZf
  set S : Ω → ℝ := fun ω => ⨆ s : Iic (1 : ℝ≥0), ‖B s ω‖ with hS
  have hint : Integrable (fun ω => (4 * σ * S ω) ^ 2 / 2 + 2) P := by
    have h := MoT.Pf.S02_Dynkin.integrable_sup_pow hB hB0 1 2
    have e : (fun ω => (4 * σ * S ω) ^ 2 / 2 + 2) = fun ω => 8 * σ ^ 2 * S ω ^ 2 + 2 := by
      funext ω
      ring
    rw [e]
    exact (h.const_mul _).add (integrable_const _)
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hint.lintegral_lt_top
  filter_upwards [haeB, haeZ] with ω h1 h2
  refine ENNReal.ofReal_le_ofReal ?_
  have hbdd : BddAbove (range fun s : Iic (1 : ℝ≥0) => ‖B s ω‖) := by
    have : CompactSpace (Iic (1 : ℝ≥0)) := by
      have e : Iic (1 : ℝ≥0) = Icc 0 1 := by
        ext
        simp
      rw [e]
      infer_instance
    exact (isCompact_range (((hB.continuous ω).comp continuous_subtype_val).norm)).bddAbove
  have hS0 : 0 ≤ S ω := Real.iSup_nonneg fun _ => norm_nonneg _
  have hle : size (pathC W hWc ω) ≤ 2 * σ * S ω + 1 := by
    refine add_le_add ?_ le_rfl
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
    have hu : ‖B u ω‖ ≤ S ω := le_ciSup hbdd ⟨u.1, u.2.2⟩
    have e : W u ω = unwhiten σ ρ (B u ω) := by
      rw [h1, h2, unwhiten_whiten hσ hρ]
    change ‖W u ω‖ ≤ _
    rw [e]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
    have hre := Complex.abs_re_le_norm (B u ω)
    have him := Complex.abs_im_le_norm (B u ω)
    have hsin : |Real.sin (angle ρ)| ≤ 1 := Real.abs_sin_le_one _
    have hcos : |Real.cos (angle ρ)| ≤ 1 := Real.abs_cos_le_one _
    have hb : ∀ a c : ℝ, |a| ≤ ‖B u ω‖ → |c| ≤ 1 → |a * σ * c| ≤ σ * ‖B u ω‖ := by
      intro a c ha hc
      rw [abs_mul, abs_mul, abs_of_pos hσ, mul_comm σ]
      exact (mul_le_of_le_one_right (by positivity) hc).trans (mul_le_mul_of_nonneg_right ha hσ.le)
    refine max_le ?_ ?_
    · change |(B u ω).re * σ * Real.sin (angle ρ) - (B u ω).im * σ * Real.cos (angle ρ)| ≤ _
      refine (abs_sub _ _).trans ?_
      have := add_le_add (hb _ _ hre hsin) (hb _ _ him hcos)
      linarith
    · change |(B u ω).im * σ| ≤ _
      rw [abs_mul, abs_of_pos hσ]
      have := mul_le_mul_of_nonneg_right him hσ.le
      nlinarith [norm_nonneg (B u ω)]
  refine (Real.rpow_le_rpow_of_exponent_le (one_le_size _) hp).trans ?_
  rw [Real.rpow_two]
  have h0 : 0 ≤ size (pathC W hWc ω) := zero_le_one.trans (one_le_size _)
  nlinarith [mul_le_mul hle hle h0 (h0.trans hle), sq_nonneg (2 * σ * S ω - 1)]

/-- The path after `n`, in the scale `c`. -/
def after (W : ℝ≥0 → Ω → ℝ × ℝ) (n c : ℝ≥0) : ℝ≥0 → Ω → ℝ × ℝ :=
  fun u ω => (Real.sqrt c)⁻¹ • (W (n + c * u) ω - W n ω)

omit mΩ in
lemma continuous_after (hWc : ∀ ω, Continuous fun t => W t ω) (n c : ℝ≥0) :
    ∀ ω, Continuous fun t => after W n c t ω := fun ω => by
  have h : Continuous fun u : ℝ≥0 => W (n + c * u) ω - W n ω :=
    ((hWc ω).comp (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const
  exact h.const_smul (Real.sqrt c)⁻¹

/-- The path stopped at `b`. -/
def stopC (W : ℝ≥0 → Ω → ℝ × ℝ) (hWc : ∀ ω, Continuous fun t => W t ω) (b : ℝ≥0) : Ω → C(ℝ≥0, ℝ × ℝ) :=
  pathC (fun t ω => W (min t b) ω) fun ω => (hWc ω).comp (continuous_id.min continuous_const)

omit [IsProbabilityMeasure P] in
lemma measurable_stopC (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) (b : ℝ≥0) :
    Measurable[𝓕 b] (stopC W hWc b) := by
  refine measurable_pathC (m := 𝓕 b) _ fun t => ?_
  exact (hW𝓕.adapted _).mono (𝓕.mono (min_le_right _ _)) le_rfl

omit mΩ in
lemma stopC_low (hWc : ∀ ω, Continuous fun t => W t ω) (b : ℝ≥0) (x : ℝ) (ω : Ω) :
    stopC W hWc b ω ∈ low b x ↔ pathC W hWc ω ∈ low b x := by
  refine forall₂_congr fun s hs => ?_
  change ((W (min b b) ω).1 - (W (min s b) ω).1 ≤ x ∧ (W (min b b) ω).2 - (W (min s b) ω).2 ≤ x) ↔ _
  rw [min_self, min_eq_left hs]
  rfl

omit mΩ in
lemma stopC_meets (hWc : ∀ ω, Continuous fun t => W t ω) (a b : ℝ≥0) (ω : Ω) :
    stopC W hWc b ω ∈ meets a b ↔ pathC W hWc ω ∈ meets a b := by
  have h : ∀ t ≤ b, (t ∈ simMin (stopC W hWc b ω) ↔ t ∈ simMin (pathC W hWc ω)) := by
    intro t ht
    refine forall₂_congr fun s hs => ?_
    change ((W (min t b) ω).1 ≤ (W (min s b) ω).1 ∧ (W (min t b) ω).2 ≤ (W (min s b) ω).2) ↔ _
    rw [min_eq_left ht, min_eq_left (hs.trans ht)]
    rfl
  exact ⟨fun ⟨t, h1, h2⟩ => ⟨t, (h t h2.2).1 h1, h2⟩, fun ⟨t, h1, h2⟩ => ⟨t, (h t h2.2).2 h1, h2⟩⟩

omit [IsProbabilityMeasure P] in
lemma measurableSet_meets_path (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) (a b : ℝ≥0) :
    MeasurableSet[𝓕 b] (pathC W hWc ⁻¹' meets a b) := by
  have e : pathC W hWc ⁻¹' meets a b = stopC W hWc b ⁻¹' meets a b := by
    ext ω
    exact (stopC_meets hWc a b ω).symm
  rw [e]
  exact measurable_stopC hW𝓕 hWc b (isClosed_meets a b).measurableSet

omit [IsProbabilityMeasure P] in
lemma measurableSet_low_path (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) (b : ℝ≥0) (x : ℝ) :
    MeasurableSet[𝓕 b] (pathC W hWc ⁻¹' low b x) := by
  have e : pathC W hWc ⁻¹' low b x = stopC W hWc b ⁻¹' low b x := by
    ext ω
    exact (stopC_low hWc b x ω).symm
  rw [e]
  exact measurable_stopC hW𝓕 hWc b (isClosed_low b x).measurableSet

lemma isPlanarBM_after (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (n : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) : IsPlanarBM σ ρ (after W n c) P := by
  obtain ⟨hY, -, -⟩ := isPlanarBM_restart hσ hρ hW hW𝓕 hWc (fun _ => n) (isStoppingTime_const 𝓕 n)
  exact isPlanarBM_scale hY hc

/-- The future in the scale `c` is independent of `𝓕 n` and has the law of the path. -/
lemma after_law (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (n : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) :
    Measurable (pathC (after W n c) (continuous_after hWc n c)) ∧
    Indep (𝓕 n) (MeasurableSpace.comap (pathC (after W n c) (continuous_after hWc n c)) inferInstance) P ∧
    P.map (pathC (after W n c) (continuous_after hWc n c)) = P.map (pathC W hWc) := by
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have ham : ∀ t, Measurable (after W n c t) := fun t => by
    have h : Measurable fun ω => W (n + c * t) ω - W n ω := (hWm _).sub (hWm _)
    exact h.const_smul (Real.sqrt c)⁻¹
  refine ⟨measurable_pathC _ ham, ?_, ?_⟩
  · refine indep_of_indep_of_le_right (hW𝓕.indep n) ?_
    set m' : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (u : ℝ≥0) => W (n + u) ω - W n ω) MeasurableSpace.pi
    have h : Measurable[m'] (pathC (after W n c) (continuous_after hWc n c)) := by
      refine measurable_pathC (m := m') _ fun t => ?_
      have h1 : Measurable[m'] fun ω (u : ℝ≥0) => W (n + u) ω - W n ω := comap_measurable _
      exact ((measurable_pi_apply (c * t)).comp h1).const_smul (Real.sqrt c)⁻¹
    exact h.comap_le
  · exact (identDistrib_pathC (isPlanarBM_after hσ hρ hW hW𝓕 hWc n hc) hW ham hWm
      (continuous_after hWc n c) hWc).map_eq

lemma prob_inter_after (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (n : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) {A : Set Ω}
    (hA : MeasurableSet[𝓕 n] A) {B : Set C(ℝ≥0, ℝ × ℝ)} (hB : MeasurableSet B) :
    P (A ∩ pathC (after W n c) (continuous_after hWc n c) ⁻¹' B) = P A * P.map (pathC W hWc) B := by
  obtain ⟨hm, hind, hlaw⟩ := after_law hσ hρ hW hW𝓕 hWc n hc
  rw [← hlaw, Measure.map_apply hm hB]
  exact (Indep_iff _ _ _).1 hind A _ hA ⟨B, hB, rfl⟩

omit mΩ in
/-- A past which is low and a future which goes deep give a record in the scale `c`. -/
lemma glue (hWc : ∀ ω, Continuous fun t => W t ω) (n : ℝ≥0) {c : ℝ≥0} (hc : c ≠ 0) (ω : Ω)
    (hlow : pathC W hWc ω ∈ low n (Real.sqrt c))
    (hdeep : pathC (after W n c) (continuous_after hWc n c) ω ∈ deep) :
    pathC W hWc ω ∈ meets (n + c) (n + 2 * c) := by
  obtain ⟨t, ht, hrec, h1, h2⟩ := hdeep
  have hc0 : 0 < c := pos_iff_ne_zero.2 hc
  have hsq : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc0)
  set z : ℝ≥0 → ℝ × ℝ := fun u => W (n + u) ω - W n ω with hz
  have hrec' : c * t ∈ simMin z :=
    (MoT.Pf.S02_C7.simMin_scale z (inv_pos.2 hsq) hc0 t).1 hrec
  have hdown : ∀ a : ℝ, (Real.sqrt c)⁻¹ * a ≤ -1 → a ≤ -Real.sqrt c := by
    intro a ha
    rw [inv_mul_le_iff₀ hsq] at ha
    linarith
  have hd1 : (z (c * t)).1 ≤ -Real.sqrt c := hdown _ h1
  have hd2 : (z (c * t)).2 ≤ -Real.sqrt c := hdown _ h2
  have hz' : ∀ u, W (n + u) ω = W n ω + z u := fun u => by simp only [hz, add_sub_cancel]
  refine ⟨n + c * t, fun r hr => ?_, add_le_add le_rfl (le_mul_of_one_le_right' ht.1),
    add_le_add le_rfl (by rw [mul_comm 2 c]; exact mul_le_mul_of_nonneg_left ht.2 zero_le)⟩
  change (W (n + c * t) ω).1 ≤ (W r ω).1 ∧ (W (n + c * t) ω).2 ≤ (W r ω).2
  rcases le_or_gt r n with h | h
  · have hl : (W n ω).1 - (W r ω).1 ≤ Real.sqrt c ∧ (W n ω).2 - (W r ω).2 ≤ Real.sqrt c := hlow r h
    rw [hz']
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨by linarith [hl.1], by linarith [hl.2]⟩
  · have h' := hrec' (r - n) (tsub_le_iff_left.2 hr)
    have e : W r ω = W n ω + z (r - n) := by rw [← hz', add_tsub_cancel_of_le h.le]
    rw [hz', e]
    simp only [Prod.fst_add, Prod.snd_add]
    exact ⟨add_le_add le_rfl h'.1, add_le_add le_rfl h'.2⟩

lemma deep_pos (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) : 0 < P.map (pathC W hWc) deep := by
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  rw [Measure.map_apply (measurable_pathC _ hWm) isClosed_deep.measurableSet]
  refine (exists_cone_record hσ hρ hW).trans_le (measure_mono fun ω hω => ?_)
  obtain ⟨t, ht, h, h1, h2⟩ := hω
  refine ⟨t, ht, fun s hs => ?_, h1.le, h2.le⟩
  change (W t ω).1 ≤ (W s ω).1 ∧ (W t ω).2 ≤ (W s ω).2
  rcases h s hs with h0 | h0
  · rw [sub_eq_zero] at h0
    rw [h0]
    exact ⟨le_rfl, le_rfl⟩
  · exact ⟨(sub_pos.1 h0.1).le, (sub_pos.1 h0.2).le⟩

/-- The upper bound. -/
lemma meets_le (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ≥0, 0 < ε →
      P.real (pathC W hWc ⁻¹' meets 1 (1 + ε)) ≤ C * (ε : ℝ) ^ (expo ρ / 2) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hθ := angle_mem hρ'
  have hp0 : 0 < expo ρ := div_pos Real.pi_pos hθ.1
  have hp2 : expo ρ ≤ 2 := by
    have h1 : angle ρ = π - Real.arccos ρ := by rw [angle, Real.arccos_neg]
    have h2 := Real.arccos_lt_pi_div_two.2 hρ.1
    rw [expo, div_le_iff₀ hθ.1]
    linarith
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hWC : Measurable (pathC W hWc) := measurable_pathC _ hWm
  obtain ⟨K, hK0, hK⟩ := low_le.{u} hσ hρ'
  set I : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (size y ^ expo ρ) ∂(P.map (pathC W hWc)) with hI
  have hIfin : I < ⊤ := by
    rw [hI, lintegral_map (continuous_size.measurable.pow_const _).ennreal_ofReal hWC]
    exact lintegral_size_lt_top hσ hρ' hW hWc hp2
  refine ⟨K * I.toReal, mul_nonneg hK0 ENNReal.toReal_nonneg, fun ε hε => ?_⟩
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε'
  obtain ⟨hm, hind, hlaw⟩ := after_law hσ hρ' hW hW𝓕 hWc 1 hε.ne'
  set V := stopC W hWc 1 with hV
  set Y := pathC (after W 1 ε) (continuous_after hWc 1 ε) with hY
  have hVm : Measurable V := (measurable_stopC hW𝓕 hWc 1).mono (𝓕.le 1) le_rfl
  set S : Set (C(ℝ≥0, ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) := {q | q.1 ∈ low 1 (Real.sqrt ε * size q.2)} with hSdef
  have hS : MeasurableSet S := by
    have e : S = ⋂ s ∈ Iic (1 : ℝ≥0), {q | (q.1 1).1 - (q.1 s).1 ≤ Real.sqrt ε * size q.2} ∩
        {q | (q.1 1).2 - (q.1 s).2 ≤ Real.sqrt ε * size q.2} := by
      ext q
      simp only [hSdef, low, mem_iInter, mem_inter_iff, mem_ofPred_eq, mem_Iic]
    rw [e]
    refine (isClosed_biInter fun s _ => ?_).measurableSet
    have h : ∀ r : ℝ≥0, Continuous fun q : C(ℝ≥0, ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) => q.1 r := fun r =>
      (continuous_eval_const r).comp continuous_fst
    have hr : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) => Real.sqrt ε * size q.2 :=
      continuous_const.mul (continuous_size.comp continuous_snd)
    exact (isClosed_le ((h 1).fst.sub (h s).fst) hr).inter (isClosed_le ((h 1).snd.sub (h s).snd) hr)
  have hsub : pathC W hWc ⁻¹' meets 1 (1 + ε) ⊆ (fun ω => (V ω, Y ω)) ⁻¹' S := by
    rintro ω ⟨t, ht, ht1, ht2⟩
    refine (stopC_low hWc 1 _ ω).2 fun s hs => ?_
    change (W 1 ω).1 - (W s ω).1 ≤ _ ∧ (W 1 ω).2 - (W s ω).2 ≤ _
    set u : ℝ≥0 := (t - 1) / ε with hu
    have hu1 : u ≤ 1 := by
      rw [hu, div_le_one hε]
      exact tsub_le_iff_left.2 ht2
    have htu : 1 + ε * u = t := by rw [hu, mul_div_cancel₀ _ hε.ne', add_tsub_cancel_of_le ht1]
    have hY' : W t ω - W 1 ω = Real.sqrt ε • Y ω u := by
      change _ = Real.sqrt ε • ((Real.sqrt ε)⁻¹ • (W (1 + ε * u) ω - W 1 ω))
      rw [smul_inv_smul₀ hsq.ne', htu]
    have hn := (norm_le_size (Y ω) hu1)
    have hb1 : -size (Y ω) ≤ (Y ω u).1 := (abs_le.1 ((norm_fst_le (Y ω u)).trans hn)).1
    have hb2 : -size (Y ω) ≤ (Y ω u).2 := (abs_le.1 ((norm_snd_le (Y ω u)).trans hn)).1
    have h1 := congrArg Prod.fst hY'
    have h2 := congrArg Prod.snd hY'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h1 h2
    have h3 : (W t ω).1 ≤ (W s ω).1 ∧ (W t ω).2 ≤ (W s ω).2 := ht s (hs.trans ht1)
    have h4 := mul_le_mul_of_nonneg_left hb1 hsq.le
    have h5 := mul_le_mul_of_nonneg_left hb2 hsq.le
    rw [mul_neg] at h4 h5
    exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
  have hprod : P.map (fun ω => (V ω, Y ω)) = (P.map V).prod (P.map (pathC W hWc)) := by
    have h : IndepFun V Y P :=
      (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left hind (measurable_stopC hW𝓕 hWc 1).comap_le)
    rw [(indepFun_iff_map_prod_eq_prod_map_map hVm.aemeasurable hm.aemeasurable).1 h, hlaw]
  have hbound : P (pathC W hWc ⁻¹' meets 1 (1 + ε)) ≤ ENNReal.ofReal (K * (ε : ℝ) ^ (expo ρ / 2)) * I := by
    refine (measure_mono hsub).trans ?_
    rw [← Measure.map_apply (hVm.prodMk hm) hS, hprod, Measure.prod_apply_symm hS, hI,
      ← lintegral_const_mul _ (continuous_size.measurable.pow_const _).ennreal_ofReal]
    refine lintegral_mono fun y => ?_
    have hx : 0 < Real.sqrt ε * size y := mul_pos hsq (zero_lt_one.trans_le (one_le_size y))
    have e : (fun v => (v, y)) ⁻¹' S = low 1 (Real.sqrt ε * size y) := rfl
    have e2 : V ⁻¹' low 1 (Real.sqrt ε * size y) = pathC W hWc ⁻¹' low 1 (Real.sqrt ε * size y) := by
      ext ω
      exact stopC_low hWc 1 _ ω
    rw [e, Measure.map_apply hVm (isClosed_low _ _).measurableSet, e2]
    refine (hK Ω mΩ P W hW hWc _ hx).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hsq.le (zero_le_one.trans (one_le_size y)), Real.sqrt_eq_rpow, ← Real.rpow_mul hε'.le,
      mul_assoc]
    congr 3
    ring
  rw [Measure.real]
  refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin.ne) hbound).trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- The lower bound. -/
lemma meets_ge (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) : ∃ c ε₀ : ℝ, 0 < c ∧ 0 < ε₀ ∧ ∀ ε : ℝ≥0, 0 < ε → (ε : ℝ) ≤ ε₀ →
      c * (ε : ℝ) ^ (expo ρ / 2) ≤ P.real (pathC W hWc ⁻¹' meets 1 (1 + ε)) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨k, x₁, hk, hx₁, hlow⟩ := low_ge.{u} hσ hρ'
  set q : ℝ := (P.map (pathC W hWc)).real deep with hq
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have : IsProbabilityMeasure (P.map (pathC W hWc)) :=
    ⟨by rw [Measure.map_apply (measurable_pathC _ hWm) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hq0 : 0 < q := ENNReal.toReal_pos (deep_pos hσ hρ hW hW𝓕 hWc).ne' (measure_ne_top _ _)
  refine ⟨k * (2⁻¹ : ℝ) ^ (expo ρ / 2) * q, 2 * x₁ ^ 2, by positivity, by positivity, fun ε hε hε0 => ?_⟩
  have hε' : (0 : ℝ) < ε := by exact_mod_cast hε
  set c : ℝ≥0 := ε / 2 with hc
  have hc0 : 0 < c := div_pos hε two_pos
  have hcr : (c : ℝ) = ε / 2 := by rw [hc, NNReal.coe_div, NNReal.coe_ofNat]
  have h2c : 2 * c = ε := by rw [hc, mul_div_cancel₀ _ (two_ne_zero)]
  have hx : 0 < Real.sqrt c := Real.sqrt_pos.2 (by exact_mod_cast hc0)
  have hxle : Real.sqrt c ≤ x₁ := by
    rw [Real.sqrt_le_left hx₁.le, hcr]
    linarith
  have hsub : pathC W hWc ⁻¹' low 1 (Real.sqrt c) ∩ pathC (after W 1 c) (continuous_after hWc 1 c) ⁻¹' deep
      ⊆ pathC W hWc ⁻¹' meets 1 (1 + ε) := by
    rintro ω ⟨h1, h2⟩
    obtain ⟨t, ht, ht1, ht2⟩ := glue hWc 1 hc0.ne' ω h1 h2
    exact ⟨t, ht, (le_self_add).trans ht1, ht2.trans_eq (by rw [h2c])⟩
  have h := measure_mono (μ := P) hsub
  rw [prob_inter_after hσ hρ' hW hW𝓕 hWc 1 hc0.ne' (measurableSet_low_path hW𝓕 hWc 1 _)
    isClosed_deep.measurableSet] at h
  have h' := ENNReal.toReal_mono (measure_ne_top _ _) h
  rw [ENNReal.toReal_mul] at h'
  refine le_trans ?_ h'
  have hl := ENNReal.toReal_mono (measure_ne_top _ _) (hlow Ω mΩ P W hW hWc _ hx hxle)
  rw [ENNReal.toReal_ofReal (by positivity)] at hl
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hl ENNReal.toReal_nonneg)
  have e : Real.sqrt c ^ expo ρ = (2⁻¹ : ℝ) ^ (expo ρ / 2) * (ε : ℝ) ^ (expo ρ / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (NNReal.coe_nonneg _), hcr, div_eq_inv_mul,
      Real.mul_rpow (by positivity) hε'.le]
    congr 2 <;> ring
  change _ = k * Real.sqrt c ^ expo ρ * q
  rw [e]
  ring

/-- The simultaneous running minima are unbounded. -/
lemma ae_unbounded (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) : ∀ᵐ ω ∂P, ¬ BddAbove (simMin (path W ω)) := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have : IsProbabilityMeasure (P.map (pathC W hWc)) :=
    ⟨by rw [Measure.map_apply (measurable_pathC _ hWm) MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set q : ℝ≥0∞ := P.map (pathC W hWc) deep with hq
  have hqtop : q ≠ ⊤ := measure_ne_top _ _
  have hq0 : 0 < q.toReal := ENNReal.toReal_pos (deep_pos hσ hρ hW hW𝓕 hWc).ne' hqtop
  set ℱ : Filtration ℕ mΩ :=
    { seq := fun n => 𝓕 (n : ℝ≥0)
      mono' := fun a b h => 𝓕.mono (by exact_mod_cast h)
      le' := fun n => 𝓕.le _ } with hℱ
  set E : ℕ → Set Ω := fun N => ⋃ m : ℕ, pathC W hWc ⁻¹' meets N (N + m) with hE
  set U : Set Ω := ⋂ N, E N with hU
  have hEm : ∀ N, MeasurableSet[⨆ n, ℱ n] (E N) := by
    intro N
    refine MeasurableSet.iUnion fun m => ?_
    have h : 𝓕 ((N : ℝ≥0) + m) ≤ ⨆ n, ℱ n := by
      refine le_trans (le_of_eq ?_) (le_iSup (fun n => ℱ n) (N + m))
      change _ = 𝓕 (((N + m : ℕ)) : ℝ≥0)
      rw [Nat.cast_add]
    exact h _ (measurableSet_meets_path hW𝓕 hWc _ _)
  have hUs : MeasurableSet[⨆ n, ℱ n] U := MeasurableSet.iInter hEm
  have hUm : MeasurableSet U := (iSup_le ℱ.le) _ hUs
  have hEanti : Antitone E := by
    refine fun a b hab ω hω => ?_
    obtain ⟨m, t, ht, h1, h2⟩ := mem_iUnion.1 hω
    refine mem_iUnion.2 ⟨b + m - a, t, ht, le_trans (by exact_mod_cast hab) h1, h2.trans_eq ?_⟩
    have : (a : ℕ) + (b + m - a) = b + m := by omega
    exact_mod_cast this.symm
  have hkey : ∀ n : ℕ, ∀ A, MeasurableSet[ℱ n] A → q * P A ≤ P (A ∩ U) := by
    intro n A hA
    set G : ℕ → Set Ω := fun k => pathC W hWc ⁻¹' low n (Real.sqrt ((k + 1 : ℕ) : ℝ≥0)) with hG
    have hstep : ∀ k : ℕ, q * P (A ∩ G k) ≤ P (A ∩ E (k + 1)) := by
      intro k
      have hc : ((k + 1 : ℕ) : ℝ≥0) ≠ 0 := by positivity
      have h1 := prob_inter_after hσ hρ' hW hW𝓕 hWc (n : ℝ≥0) hc (A := A ∩ G k)
        (hA.inter (measurableSet_low_path hW𝓕 hWc _ _)) isClosed_deep.measurableSet
      rw [mul_comm, hq, ← h1]
      refine measure_mono fun ω hω => ⟨hω.1.1, ?_⟩
      obtain ⟨t, ht, ht1, ht2⟩ := glue hWc (n : ℝ≥0) hc ω hω.1.2 hω.2
      refine mem_iUnion.2 ⟨n + 2 * (k + 1), t, ht, le_trans ?_ ht1, ht2.trans ?_⟩
      · exact le_add_self
      · push_cast
        exact le_add_self
    have hGmono : Monotone G := by
      intro a b hab ω hω s hs
      have h : Real.sqrt ((a + 1 : ℕ) : ℝ≥0) ≤ Real.sqrt ((b + 1 : ℕ) : ℝ≥0) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_le_succ hab)
      exact ⟨(hω s hs).1.trans h, (hω s hs).2.trans h⟩
    have hGuniv : ⋃ k, A ∩ G k = A := by
      rw [← inter_iUnion, inter_eq_left]
      intro ω _
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := n)).exists_bound_of_continuousOn
        (f := fun s => W s ω) (hWc ω).continuousOn
      obtain ⟨k, hk⟩ := exists_nat_ge ((2 * M) ^ 2)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
      have h2M : 2 * M ≤ Real.sqrt ((k + 1 : ℕ) : ℝ≥0) := by
        refine Real.le_sqrt_of_sq_le (hk.trans ?_)
        push_cast
        linarith
      refine mem_iUnion.2 ⟨k, fun s hs => ?_⟩
      have h1 := (norm_sub_le (W n ω) (W s ω)).trans
        (add_le_add (hM n ⟨zero_le, le_rfl⟩) (hM s ⟨zero_le, hs⟩))
      rw [← two_mul] at h1
      have h3 := h1.trans h2M
      exact ⟨(le_abs_self _).trans ((norm_fst_le (W n ω - W s ω)).trans h3),
        (le_abs_self _).trans ((norm_snd_le (W n ω - W s ω)).trans h3)⟩
    have h1 : Tendsto (fun k => q * P (A ∩ G k)) atTop (𝓝 (q * P A)) := by
      have h := tendsto_measure_iUnion_atTop (μ := P) (s := fun k => A ∩ G k)
        fun a b hab => inter_subset_inter_right _ (hGmono hab)
      rw [hGuniv] at h
      exact ENNReal.Tendsto.const_mul h (Or.inr hqtop)
    have h2 : Tendsto (fun k => P (A ∩ E (k + 1))) atTop (𝓝 (P (A ∩ U))) := by
      have h := tendsto_measure_iInter_atTop (μ := P) (s := fun k => A ∩ E (k + 1))
        (fun k => ((ℱ.le n _ hA).inter ((iSup_le ℱ.le) _ (hEm _))).nullMeasurableSet)
        (fun a b hab => inter_subset_inter_right _ (hEanti (Nat.succ_le_succ hab)))
        ⟨0, measure_ne_top _ _⟩
      have e : ⋂ k, A ∩ E (k + 1) = A ∩ U := by
        rw [← inter_iInter]
        congr 1
        refine Subset.antisymm (fun ω hω => mem_iInter.2 fun N => ?_) fun ω hω =>
          mem_iInter.2 fun k => mem_iInter.1 hω _
        exact hEanti (Nat.le_succ N) (mem_iInter.1 hω N)
      rwa [e] at h
    exact le_of_tendsto_of_tendsto' h1 h2 hstep
  set g : Ω → ℝ := U.indicator fun _ => (1 : ℝ) with hg
  have hgi : Integrable g P := (integrable_const _).indicator hUm
  have hlim := hgi.tendsto_ae_condExp (ℱ := ℱ) (stronglyMeasurable_const.indicator hUs)
  have hge : ∀ n : ℕ, ∀ᵐ ω ∂P, q.toReal ≤ (P[g|ℱ n]) ω := by
    intro n
    refine ae_le_of_ae_le_trim (hm := ℱ.le n) ?_
    refine ae_le_of_forall_setIntegral_le (integrable_const _)
      (integrable_condExp.trim (ℱ.le n) stronglyMeasurable_condExp) fun A hA _ => ?_
    rw [← setIntegral_trim (ℱ.le n) stronglyMeasurable_const hA,
      ← setIntegral_trim (ℱ.le n) stronglyMeasurable_condExp hA, setIntegral_condExp (ℱ.le n) hgi hA,
      setIntegral_const, hg, setIntegral_indicator hUm, setIntegral_const]
    have h := ENNReal.toReal_mono (measure_ne_top _ _) (hkey n A hA)
    rw [ENNReal.toReal_mul] at h
    simpa only [smul_eq_mul, mul_one, one_mul, mul_comm, Measure.real] using h
  filter_upwards [hlim, ae_all_iff.2 hge] with ω h1 h2
  have h3 : q.toReal ≤ g ω := ge_of_tendsto' h1 h2
  have h4 : ω ∈ U := by
    by_contra h
    rw [hg, indicator_of_notMem h] at h3
    exact absurd h3 (not_le.2 hq0)
  rintro ⟨M, hM⟩
  obtain ⟨N, hN⟩ := exists_nat_gt M
  obtain ⟨m, t, ht, h5, -⟩ := mem_iUnion.1 (mem_iInter.1 h4 N)
  exact not_le.2 hN (h5.trans (hM ht))

end Bounds

end MoT.Pf.S24_N1
