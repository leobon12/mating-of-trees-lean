import MoT.Sk22Def
import MoT.Pf.S24_N1a

/-!
# Piece 22.C3a: both coordinates of a correlated planar Brownian motion stay above `-δ`

Text 29-records 78-100, 31-comparison 1-33 (`eq:Epower`).

Proof. Whitening takes the event to "the planar Brownian motion, started at the point `ε e^{iθ/2}` of the bisector, stays in the closed sector up to
`t`", `ε = δ / (σ sin(θ/2))`. Upper bound: `S02_C6.staying_le`; lower bound: `S02_C3.survival_bisector`; box at time one: `S02_C6.staying_ge` with a small
disk around the image of `(3/2,3/2)`, for small `δ`; the other `δ ≤ 1` by monotonicity in `δ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev MoT.Sk22 InteractingSLE MoT.Pf.S02_C0 MoT.Pf.S02_C6 MoT.Pf.S24_N1

namespace MoT.S22C3A

universe u

/-- `σ sin(θ/2)`: the point `(δ,δ)` is whitened to the point of the bisector at distance `δ / (σ sin(θ/2))`. -/
def scale (σ ρ : ℝ) : ℝ := σ * Real.sin (angle ρ / 2)

lemma scale_pos {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) : 0 < scale σ ρ := by
  have hθ := angle_mem hρ
  exact mul_pos hσ (Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2, hθ.1]))

/-- The event in whitened coordinates. -/
lemma shallow_whiten {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℝ≥0 → Ω → ℝ × ℝ} (hZ : IsPlanarBM σ ρ Z P) :
    ∃ (𝓕 : Filtration ℝ≥0 mΩ) (X : ℝ≥0 → Ω → ℂ), IsPlanarBrownian 𝓕 X P ∧ (∀ ω, X 0 ω = 0) ∧
      ∀ᵐ ω ∂P, (∀ t, X t ω = whiten σ ρ (Z t ω)) ∧ ∀ (δ : ℝ) (t : ℝ≥0), path Z ω ∈ shallow δ t ↔
        ∀ u ≤ t, X u ω + ((δ / scale σ ρ : ℝ) : ℂ) * mid (angle ρ) ∈ MoT.Pf.S02_C6.cone (angle ρ) (angle ρ) := by
  obtain ⟨Z', 𝓕, hZ', h𝓕, hae⟩ := exists_isIncrFilt hσ hρ hZ
  obtain ⟨X, hX, hX0, hXZ⟩ := isPlanarBrownian_whiten hσ hρ hZ' h𝓕
  refine ⟨𝓕, X, hX, hX0, ?_⟩
  filter_upwards [hae, hXZ] with ω h1 h2
  have h3 : ∀ t, X t ω = whiten σ ρ (Z t ω) := fun t => by rw [h2, h1]
  refine ⟨h3, fun δ t => forall₂_congr fun u _ => ?_⟩
  rw [h3, scale, ← whiten_diag hσ hρ, ← whiten_add, mem_cone_whiten hσ hρ]
  simp only [path, Prod.fst_add, Prod.snd_add]
  exact and_congr (by constructor <;> intro <;> linarith) (by constructor <;> intro <;> linarith)

/-- Upper bound, `δ > 0` arbitrary. -/
lemma shallow_le {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {t : ℝ≥0} (ht : 0 < t) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ Z P →
      ∀ δ : ℝ, 0 < δ → P.real {ω | path Z ω ∈ shallow δ t} ≤ C * δ ^ expo ρ := by
  have hs := scale_pos hσ hρ
  obtain ⟨K, hK, h⟩ := staying_le.{u} (θ := angle ρ) (angle_mem hρ)
  set A : ℝ := K * (scale σ ρ)⁻¹ ^ expo ρ * (t : ℝ) ^ (-(expo ρ) / 2) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨A + 1, by linarith, fun {Ω} _ P Z hZ δ hδ => ?_⟩
  obtain ⟨𝓕, X, hX, hX0, hae⟩ := shallow_whiten hσ hρ hZ
  have hd : 0 ≤ δ ^ expo ρ := Real.rpow_nonneg hδ.le _
  have e : ({ω | path Z ω ∈ shallow δ t} : Set Ω) =ᵐ[P]
      {ω | ∀ u ≤ t, X u ω + ((δ / scale σ ρ : ℝ) : ℂ) * mid (angle ρ) ∈ MoT.Pf.S02_C6.cone (angle ρ) (angle ρ)} :=
    hae.mono fun ω hω => propext (hω.2 δ t)
  rw [measureReal_def, measure_congr e]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top (h Ω _ P 𝓕 X hX hX0 _ (div_pos hδ hs) t ht)).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity), div_eq_inv_mul, Real.mul_rpow (inv_nonneg.2 hs.le) hδ.le]
  change K * ((scale σ ρ)⁻¹ ^ expo ρ * δ ^ expo ρ) * (t : ℝ) ^ (-(expo ρ) / 2) ≤ _
  have : K * ((scale σ ρ)⁻¹ ^ expo ρ * δ ^ expo ρ) * (t : ℝ) ^ (-(expo ρ) / 2) = A * δ ^ expo ρ := by rw [hA]; ring
  rw [this]
  exact mul_le_mul_of_nonneg_right (by linarith) hd

/-- Lower bound for `δ ≤ 1`, any time. -/
lemma shallow_ge {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {t : ℝ≥0} (ht : 0 < t) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ Z P →
      ∀ δ ∈ Ioc (0 : ℝ) 1, c * δ ^ expo ρ ≤ P.real {ω | path Z ω ∈ shallow δ t} := by
  have hs := scale_pos hσ hρ
  have hθ := angle_mem hρ
  have hp : 0 < expo ρ := div_pos Real.pi_pos hθ.1
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hq : 0 < scale σ ρ * Real.sqrt t := mul_pos hs (Real.sqrt_pos.2 ht')
  obtain ⟨c, C, hc, -, h⟩ := MoT.Pf.S02_C3.survival_bisector.{u} hθ
  set a : ℝ := min 1 ((scale σ ρ * Real.sqrt t)⁻¹ ^ expo ρ) with ha
  have ha0 : 0 < a := lt_min one_pos (Real.rpow_pos_of_pos (inv_pos.2 hq) _)
  refine ⟨c * a, mul_pos hc ha0, fun {Ω} _ P Z hZ δ hδ => ?_⟩
  obtain ⟨𝓕, X, hX, hX0, hae⟩ := shallow_whiten hσ hρ hZ
  have := hX.isProbabilityMeasure
  set ε : ℝ := δ / scale σ ρ with hε
  have hε0 : 0 < ε := div_pos hδ.1 hs
  set V : ℝ≥0 → Ω → ℂ := fun t ω => turn (angle ρ) (angle ρ) * ((ε : ℂ) * mid (angle ρ) + X t ω) with hV
  have hVB : IsPlanarBrownian 𝓕 V P := isPlanarBrownian_move hX (norm_turn _ _) _
  have hV0 : ∀ ω, V 0 ω = (ε : ℂ) * Complex.exp (((angle ρ / 2 : ℝ) : ℂ) * Complex.I) := fun ω => by
    simp only [hV, hX0, add_zero]
    rw [mul_left_comm, turn_mul_mid, mid]
  have h1 := (h Ω _ P 𝓕 V hVB ε hε0 hV0 t ht).1
  have hd : 0 ≤ δ ^ expo ρ := Real.rpow_nonneg hδ.1.le _
  have hd1 : δ ^ expo ρ ≤ 1 := Real.rpow_le_one hδ.1.le hδ.2 hp.le
  have h2 : a * δ ^ expo ρ ≤ min 1 ((ε / Real.sqrt t) ^ (π / angle ρ)) := by
    refine le_min ((mul_le_mul (min_le_left _ _) hd1 hd zero_le_one).trans_eq (one_mul 1)) ?_
    have e : ε / Real.sqrt t = (scale σ ρ * Real.sqrt t)⁻¹ * δ := by rw [hε, div_div, div_eq_inv_mul]
    rw [e, Real.mul_rpow (inv_nonneg.2 hq.le) hδ.1.le]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hd
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h2 hc.le).trans (h1.trans ?_)
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae (hae.mono fun ω hω hlt => ?_))
  refine (hω.2 δ t).2 fun u hu => ?_
  rw [add_comm]
  exact mem_cone_of_open hθ (mem_of_lt_exitTime (γ := fun t => V t ω) (lt_of_le_of_lt (ENNReal.coe_le_coe.2 hu) hlt))

/-- A small disk around the image of `(3/2,3/2)` lies in the image of the box `[1,2]²`. -/
lemma exists_box_disk {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ m r : ℝ, 0 < m ∧ 0 < r ∧ r ≤ m * (mid (angle ρ)).im ∧ ∀ z : ℝ × ℝ,
      whiten σ ρ z ∈ Metric.closedBall ((m : ℂ) * mid (angle ρ)) r → z.1 ∈ Icc (1 : ℝ) 2 ∧ z.2 ∈ Icc (1 : ℝ) 2 := by
  have hs := scale_pos hσ hρ
  set m : ℝ := 3 / 2 / scale σ ρ with hm
  have hm0 : 0 < m := by positivity
  set U : Set ℂ := unwhiten σ ρ ⁻¹' (Ioo (1 : ℝ) 2 ×ˢ Ioo (1 : ℝ) 2) with hU
  have hUo : IsOpen U := (isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_unwhiten σ ρ)
  have hmem : (m : ℂ) * mid (angle ρ) ∈ U := by
    rw [hm, scale, ← whiten_diag hσ hρ, hU, mem_preimage, unwhiten_whiten hσ hρ]
    constructor <;> constructor <;> norm_num
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hUo _ hmem
  have hk : 0 < m * (mid (angle ρ)).im := mul_pos hm0 (mid_im_pos (angle_mem hρ))
  refine ⟨m, min (r / 2) (m * (mid (angle ρ)).im), hm0, lt_min (by linarith) hk, min_le_right _ _, fun z hz => ?_⟩
  have h1 : whiten σ ρ z ∈ U :=
    hball (Metric.mem_ball.2 (((Metric.mem_closedBall.1 hz).trans (min_le_left _ _)).trans_lt (by linarith)))
  rw [hU, mem_preimage, unwhiten_whiten hσ hρ] at h1
  exact ⟨Ioo_subset_Icc_self h1.1, Ioo_subset_Icc_self h1.2⟩

/-- Lower bound at time one with the end in the box `[1,2]²`. -/
lemma shallow_box_ge {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ Z P → ∀ δ ∈ Ioc (0 : ℝ) 1,
      c * δ ^ expo ρ ≤ P.real {ω | path Z ω ∈ shallow δ 1 ∧ (Z 1 ω).1 ∈ Icc (1 : ℝ) 2 ∧ (Z 1 ω).2 ∈ Icc (1 : ℝ) 2} := by
  have hs := scale_pos hσ hρ
  have hθ := angle_mem hρ
  have hp : 0 < expo ρ := div_pos Real.pi_pos hθ.1
  obtain ⟨m, r, hm, hr, hrm, hbox⟩ := exists_box_disk hσ hρ
  obtain ⟨k, ε₁, hk, hε₁, h⟩ := staying_ge.{u} (θ := angle ρ) hθ hm hr hrm
  -- the largest `δ` for which `staying_ge` is used
  set δ₁ : ℝ := min 1 (ε₁ * scale σ ρ) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min one_pos (mul_pos hε₁ hs)
  have hδ₁1 : δ₁ ≤ 1 := min_le_left _ _
  set b : ℝ := (scale σ ρ)⁻¹ ^ expo ρ with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos (inv_pos.2 hs) _
  refine ⟨k * b * δ₁ ^ expo ρ, by positivity, fun {Ω} _ P Z hZ δ hδ => ?_⟩
  obtain ⟨𝓕, X, hX, hX0, hae⟩ := shallow_whiten hσ hρ hZ
  have := hX.isProbabilityMeasure
  -- the bound at a small `η ≤ δ`
  have key : ∀ η : ℝ, 0 < η → η ≤ δ₁ → η ≤ δ → k * b * η ^ expo ρ ≤
      P.real {ω | path Z ω ∈ shallow δ 1 ∧ (Z 1 ω).1 ∈ Icc (1 : ℝ) 2 ∧ (Z 1 ω).2 ∈ Icc (1 : ℝ) 2} := by
    intro η hη hη1 hηδ
    have h1 := h Ω _ P 𝓕 X hX hX0 (η / scale σ ρ) (div_pos hη hs)
      ((div_le_iff₀ hs).2 (hη1.trans (min_le_right _ _))) 1 le_rfl one_le_two
    have h2 : k * (η / scale σ ρ) ^ (π / angle ρ) = k * b * η ^ expo ρ := by
      rw [div_eq_inv_mul, Real.mul_rpow (inv_nonneg.2 hs.le) hη.le, ← mul_assoc]
      rfl
    rw [h2] at h1
    refine (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)).1 (h1.trans (measure_mono_ae ?_))
    filter_upwards [hae] with ω hω hE
    have h3 : path Z ω ∈ shallow η 1 := (hω.2 η 1).2 hE.1
    refine ⟨fun s hs1 => ⟨?_, ?_⟩, hbox _ (hω.1 1 ▸ hE.2)⟩
    · linarith [(h3 s hs1).1]
    · linarith [(h3 s hs1).2]
  have hd1 : δ₁ ^ expo ρ ≤ 1 := Real.rpow_le_one hδ₁0.le hδ₁1 hp.le
  have hkb : 0 < k * b := mul_pos hk hb0
  have hD : 0 ≤ δ₁ ^ expo ρ := Real.rpow_nonneg hδ₁0.le _
  have hd : 0 ≤ δ ^ expo ρ := Real.rpow_nonneg hδ.1.le _
  rw [mul_assoc]
  rcases le_total δ δ₁ with hle | hle
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hd hd1) hkb.le).trans (key δ hδ.1 hle le_rfl)
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hD (Real.rpow_le_one hδ.1.le hδ.2 hp.le)) hkb.le).trans
      (key δ₁ hδ₁0 le_rfl hle)

/-- **22.C3 (a).** Both coordinates of a planar Brownian motion of correlation `ρ` stay above `-δ` up to the time `t` with probability of order `δ^p`,
`p = π / arccos(-ρ)`; for `t = 1` the same order from below with the extra requirement that both coordinates are in `[1,2]` at the end. All
`-1 < ρ < 1`. -/
theorem survival {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) :
    (∀ t : ℝ≥0, 0 < t → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ),
      IsPlanarBM σ ρ Z P → ∀ δ ∈ Ioc (0 : ℝ) 1,
        c * δ ^ expo ρ ≤ P.real {ω | path Z ω ∈ shallow δ t} ∧ P.real {ω | path Z ω ∈ shallow δ t} ≤ C * δ ^ expo ρ) ∧
    ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) (Z : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ Z P → ∀ δ ∈ Ioc (0 : ℝ) 1,
      c * δ ^ expo ρ ≤ P.real {ω | path Z ω ∈ shallow δ 1 ∧ (Z 1 ω).1 ∈ Icc (1 : ℝ) 2 ∧ (Z 1 ω).2 ∈ Icc (1 : ℝ) 2} := by
  refine ⟨fun t ht => ?_, shallow_box_ge hσ hρ⟩
  obtain ⟨c, hc, h1⟩ := shallow_ge.{u} hσ hρ ht
  obtain ⟨C, hC, h2⟩ := shallow_le.{u} hσ hρ ht
  exact ⟨c, C, hc, hC, fun P Z hZ δ hδ => ⟨h1 P Z hZ δ hδ, h2 P Z hZ δ hδ.1⟩⟩

end MoT.S22C3A
