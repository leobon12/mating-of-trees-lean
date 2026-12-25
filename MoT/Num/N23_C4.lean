import MoT.Num.N23_C4Const
import MoT.Num.N23_C4Split

/-! # The decorrelation estimate of the chord

`chord_decorrelation`: for `κ ∈ (0,4)`, in every domain, `|E[Q_r(z) Q_r(w)]| ≤ C e^{-βr} max(1, |z-w|^{β-2})` if the
unit discs about `z` and `w` lie in the domain. It is Theorem 3.2 of Lawler and Rezaei (arXiv 1211.4146v2) for `κ <
4`, with three differences: absolute values; every domain, with one constant; and the maximum with `1`, which only
matters for `|z-w| > 1`, where the text does not prove its own power. The one-point estimate with a rate is the
hypothesis `OnePointWith`.

Assembly, with `d = |z-w|` and the numbers of `exists_constants`: for bounded `r` the two-point bound at time `0`
gives the claim (`decor_trivial`, `far_start`), and so it does for `d ≤ e^{-ur}` (`near_le`). Otherwise `decor_split`
applies with `c = e^{-qr}`, `c₁ = e^{-q'r}`, `x = e^{-ζr}`, and each of its terms is at most `e^{-βr}`
(`splitBound_le`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric
open scoped NNReal ENNReal

namespace MoT.N23

open QuantumZipper

-- One declaration with four long products of exponentials.
set_option maxHeartbeats 800000 in
/-- The terms of `splitBound` at the levels `e^{-qr}`, `e^{-q'r}`, `e^{-ζr}`, for points with `d > e^{-ur}`. -/
theorem splitBound_le {κ η α β q q' ζ u r d : ℝ} (hl : 0 < 1 - κ / 8) (hu : 0 ≤ u) (hr : 0 ≤ r)
    (h2 : η * (1 + q') + (1 - κ / 8) * u + β ≤ α * (1 - q'))
    (h3 : β + (1 - κ / 8) * u + 2 * η ≤ (q' - u) / 8)
    (h4 : β + 2 * ζ + (1 - κ / 8) * u + 2 * η ≤ (q - u) / 8)
    (h5 : β + (1 - κ / 8) * q' ≤ min ζ α)
    (h6 : β + 2 * ζ + (1 - κ / 8) * q' ≤ (q - u) / 8)
    (hd : Real.exp (-(u * r)) < d) :
    Real.exp (2 * (1 - κ / 8) * r) *
        splitBound κ η α (Real.exp (-(q * r))) (Real.exp (-(q' * r))) (Real.exp (-(ζ * r))) (Real.exp (-r)) d ≤
      9 * Real.exp (-(β * r)) := by
  have hd0 : 0 < d := (Real.exp_pos _).trans hd
  unfold splitBound
  set l := 1 - κ / 8 with hldef
  have hD : 1 + d ^ (-l) ≤ 2 * Real.exp (l * u * r) := by
    have h7 : d ^ (-l) ≤ Real.exp (l * u * r) := by
      refine (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hd.le (by linarith)).trans_eq ?_
      rw [← Real.exp_mul]; congr 1; ring
    have h8 : 1 ≤ Real.exp (l * u * r) := Real.one_le_exp (mul_nonneg (mul_nonneg hl.le hu) hr)
    linarith
  have hratio : ∀ a : ℝ, (Real.exp (-(a * r)) / d) ^ (1 / 8 : ℝ) ≤ Real.exp (-((a - u) * r / 8)) := by
    intro a
    have h7 : Real.exp (-(a * r)) / d ≤ Real.exp (-((a - u) * r)) := by
      rw [div_le_iff₀ hd0]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hd.le (Real.exp_pos _).le)
      rw [← Real.exp_add]; congr 1; ring
    refine (Real.rpow_le_rpow (by positivity) h7 (by norm_num)).trans_eq ?_
    rw [← Real.exp_mul]; congr 1; ring
  have hx : Real.exp (-(ζ * r)) ^ (-2 : ℝ) = Real.exp (2 * ζ * r) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hee : (Real.exp (-r) * Real.exp (-r)) ^ (l - η) = Real.exp (-(2 * (l - η) * r)) := by
    rw [← Real.exp_add, ← Real.exp_mul]; congr 1; ring
  have he : Real.exp (-r) ^ l = Real.exp (-(l * r)) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hc : Real.exp (-(q' * r)) ^ (-l) = Real.exp (l * q' * r) := by
    rw [← Real.exp_mul]; congr 1; ring
  have hediv : Real.exp (-r) / Real.exp (-(q' * r)) = Real.exp (-((1 - q') * r)) := by
    rw [← Real.exp_sub]; congr 1; ring
  have hea : (Real.exp (-r) / Real.exp (-(q' * r))) ^ α = Real.exp (-(α * (1 - q') * r)) := by
    rw [hediv, ← Real.exp_mul]; congr 1; ring
  have hel : (Real.exp (-r) / Real.exp (-(q' * r))) ^ l = Real.exp (-(l * (1 - q') * r)) := by
    rw [hediv, ← Real.exp_mul]; congr 1; ring
  have hec : (Real.exp (-r) * Real.exp (-(q' * r))) ^ (l - η) = Real.exp (-((l - η) * (1 + q') * r)) := by
    rw [← Real.exp_add, ← Real.exp_mul]; congr 1; ring
  have hα : Real.exp (-r) ^ α = Real.exp (-(α * r)) := by
    rw [← Real.exp_mul]; congr 1; ring
  rw [hx, hee, he, hc, hea, hel, hec, hα]
  have key : ∀ a : ℝ, a ≤ -(β * r) → Real.exp a ≤ Real.exp (-(β * r)) := fun a ha => Real.exp_le_exp.2 ha
  have T1 : Real.exp (2 * l * r) * ((Real.exp (-(q' * r)) / d) ^ (1 / 8 : ℝ) * Real.exp (-(2 * (l - η) * r)) *
      (1 + d ^ (-l))) ≤ 2 * Real.exp (-(β * r)) := by
    calc _ ≤ Real.exp (2 * l * r) * (Real.exp (-((q' - u) * r / 8)) * Real.exp (-(2 * (l - η) * r)) *
          (2 * Real.exp (l * u * r))) := by
          gcongr
          exact hratio q'
      _ = 2 * Real.exp (2 * l * r + -((q' - u) * r / 8) + -(2 * (l - η) * r) + l * u * r) := by
          simp only [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (key _ (by linarith only [mul_le_mul_of_nonneg_right h3 hr])) (by norm_num)
  have T2 : Real.exp (2 * l * r) * (Real.exp (-(l * r)) * (Real.exp (l * q' * r) * Real.exp (-(α * (1 - q') * r)) *
      Real.exp (-((l - η) * (1 + q') * r)) * (1 + d ^ (-l)))) ≤ 2 * Real.exp (-(β * r)) := by
    calc _ ≤ Real.exp (2 * l * r) * (Real.exp (-(l * r)) * (Real.exp (l * q' * r) * Real.exp (-(α * (1 - q') * r)) *
          Real.exp (-((l - η) * (1 + q') * r)) * (2 * Real.exp (l * u * r)))) := by gcongr
      _ = 2 * Real.exp (2 * l * r + -(l * r) + l * q' * r + -(α * (1 - q') * r) +
        -((l - η) * (1 + q') * r) + l * u * r) := by
          simp only [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (key _ (by linarith only [mul_le_mul_of_nonneg_right h2 hr])) (by norm_num)
  have T3 : Real.exp (2 * l * r) * ((Real.exp (-(q * r)) / d) ^ (1 / 8 : ℝ) * Real.exp (2 * ζ * r) *
      Real.exp (-(2 * (l - η) * r)) * (1 + d ^ (-l))) ≤ 2 * Real.exp (-(β * r)) := by
    calc _ ≤ Real.exp (2 * l * r) * (Real.exp (-((q - u) * r / 8)) * Real.exp (2 * ζ * r) *
          Real.exp (-(2 * (l - η) * r)) * (2 * Real.exp (l * u * r))) := by
          gcongr
          exact hratio q
      _ = 2 * Real.exp (2 * l * r + -((q - u) * r / 8) + 2 * ζ * r + -(2 * (l - η) * r) + l * u * r) := by
          simp only [Real.exp_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (key _ (by linarith only [mul_le_mul_of_nonneg_right h4 hr])) (by norm_num)
  have T4 : Real.exp (2 * l * r) * (Real.exp (-(l * (1 - q') * r)) * Real.exp (-(l * r)) *
      (Real.exp (-(ζ * r)) + Real.exp (-(α * r)) + (Real.exp (-(q * r)) / d) ^ (1 / 8 : ℝ) * Real.exp (2 * ζ * r))) ≤
      3 * Real.exp (-(β * r)) := by
    have e0 : Real.exp (2 * l * r) * (Real.exp (-(l * (1 - q') * r)) * Real.exp (-(l * r))) =
        Real.exp (l * q' * r) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have h51 := mul_le_mul_of_nonneg_right (h5.trans (min_le_left _ _)) hr
    have h52 := mul_le_mul_of_nonneg_right (h5.trans (min_le_right _ _)) hr
    have t1 : Real.exp (l * q' * r) * Real.exp (-(ζ * r)) ≤ Real.exp (-(β * r)) := by
      rw [← Real.exp_add]; exact key _ (by linarith only [h51])
    have t2 : Real.exp (l * q' * r) * Real.exp (-(α * r)) ≤ Real.exp (-(β * r)) := by
      rw [← Real.exp_add]; exact key _ (by linarith only [h52])
    have t3 : Real.exp (l * q' * r) * ((Real.exp (-(q * r)) / d) ^ (1 / 8 : ℝ) * Real.exp (2 * ζ * r)) ≤
        Real.exp (-(β * r)) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hratio q) (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, ← Real.exp_add]
      exact key _ (by linarith only [mul_le_mul_of_nonneg_right h6 hr])
    rw [← mul_assoc, e0, mul_add, mul_add]
    linarith
  rw [mul_add, mul_add, mul_add]
  linarith

/-- **The decorrelation estimate.** The constants `C`, `β` depend on `κ` and on the constants of the one-point
estimate only. -/
theorem chord_decorrelation {κ c₀ C₀ α : ℝ} (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w →
      ∀ r δ : ℝ, 0 ≤ r → 0 < δ → δ ≤ 1 / 10 →
      Integrable (fun ω => hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ) P ∧
      |∫ ω, hitDiff κ D f (drive κ B ω) z r δ * hitDiff κ D f (drive κ B ω) w r δ ∂P| ≤
        C * Real.exp (-β * r) * max 1 (‖z - w‖ ^ (β - 2)) := by
  obtain ⟨q, q', ζ, u, η, β, hu, huq, hqq, hq1, hζ, hβ, hβ1, hη, hη2, i1, i2, i3, i4, i5, i6⟩ :=
    exists_constants hκ h1.2.2.1
  obtain ⟨C1, hC1, H1⟩ := far_start hη hη2
  obtain ⟨C2, hC2, H2⟩ := near_le hη hη2 hu.le hβ1 i1
  obtain ⟨C3, hC3, H3⟩ := decor_split hη hη2 h1
  have hl : 0 < 1 - κ / 8 := by linarith [hκ.2]
  have hl1 : 1 - κ / 8 ≤ 1 := by linarith [hκ.1]
  have hη0 : 0 < η := hη.2.2.1
  set m : ℝ := min (min (1 - q) (q - q')) (min (min q' (q' - u)) ζ) with hm
  have hm0 : 0 < m := lt_min (lt_min (by linarith) (by linarith)) (lt_min (lt_min (by linarith) (by linarith)) hζ)
  set r₀ : ℝ := 10 / m with hr₀
  set K : ℝ := 18 * C1 * Real.exp ((2 * η + β) * r₀) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨K + C2 + 9 * C3, β, by positivity, hβ, hβ1, ?_⟩
  intro Ω _ P _ B hB D f z w h r δ hr hδ hδ1
  refine ⟨decor_integrable hκ hB h r δ, ?_⟩
  set d := ‖z - w‖ with hd
  have hd0 : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 h.ne)
  set M := max 1 (d ^ (β - 2)) with hM
  have hM1 : (1 : ℝ) ≤ M := le_max_left _ _
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  rw [neg_mul]
  have fin : ∀ A : ℝ, A ≤ K + C2 + 9 * C3 → ∀ X : ℝ, X ≤ A * Real.exp (-(β * r)) * M →
      X ≤ (K + C2 + 9 * C3) * Real.exp (-(β * r)) * M := fun A hA X hX =>
    hX.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le) hM0.le)
  rcases le_or_gt d (Real.exp (-(u * r))) with hnear | hfar
  · refine fin C2 (by linarith) _ ?_
    refine (H2 P B hB D f z w h r δ hr hδ.le hδ1 hnear).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  rcases le_or_gt r r₀ with hsmall | hlarge
  · refine fin K (by linarith) _ ?_
    refine (decor_trivial hκ hB h hδ hδ1).trans ?_
    have h2 := H1 P B hB D f z w h _ _ (Real.exp_pos (-r)) (Real.exp_pos (-r))
    have h3 : 1 + d ^ (-(1 - κ / 8)) ≤ 2 * M := by
      have : d ^ (-(1 - κ / 8)) ≤ M := by
        rcases le_total 1 d with h4 | h4
        · exact (Real.rpow_le_one_of_one_le_of_nonpos h4 (by linarith)).trans hM1
        · exact (Real.rpow_le_rpow_of_exponent_ge hd0 h4 (by linarith)).trans (le_max_right _ _)
      linarith
    have h5 : Real.exp (2 * (1 - κ / 8) * r) * (Real.exp (-r) * Real.exp (-r)) ^ (1 - κ / 8 - η) ≤
        Real.exp ((2 * η + β) * r₀) * Real.exp (-(β * r)) := by
      rw [← Real.exp_add (-r), ← Real.exp_mul, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ 2 * η + β)
      nlinarith
    calc _ ≤ 9 * (Real.exp (2 * (1 - κ / 8) * r) * (C1 * ((Real.exp (-r) * Real.exp (-r)) ^ (1 - κ / 8 - η) *
            (1 + d ^ (-(1 - κ / 8)))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le) (by norm_num)
      _ = 9 * C1 * (Real.exp (2 * (1 - κ / 8) * r) * (Real.exp (-r) * Real.exp (-r)) ^ (1 - κ / 8 - η)) *
            (1 + d ^ (-(1 - κ / 8))) := by ring
      _ ≤ 9 * C1 * (Real.exp ((2 * η + β) * r₀) * Real.exp (-(β * r))) * (2 * M) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h5 (by positivity)) h3 (by positivity) (by positivity)
      _ = K * Real.exp (-(β * r)) * M := by rw [hK]; ring
  · refine fin (9 * C3) (by linarith) _ ?_
    have h10 : 10 ≤ m * r := by
      have := mul_le_mul_of_nonneg_left hlarge.le hm0.le
      rwa [hr₀, mul_div_cancel₀ _ hm0.ne'] at this
    have big : ∀ a : ℝ, m ≤ a → ∀ n : ℝ, 0 < n → n ≤ 10000 → n * Real.exp (-(a * r)) ≤ 1 := by
      intro a ha n hn hn1
      have h7 : (10000 : ℝ) ≤ Real.exp 10 := by
        have h8 : (2.7 : ℝ) ^ 10 ≤ Real.exp 1 ^ 10 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.exp_one_gt_d9]) 10
        rw [← Real.exp_nat_mul] at h8
        norm_num at h8
        linarith
      have h9 : n ≤ Real.exp (a * r) :=
        hn1.trans (h7.trans (Real.exp_le_exp.2 (h10.trans (mul_le_mul_of_nonneg_right ha hr))))
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
      exact h9
    have step : ∀ a b : ℝ, m ≤ a - b → ∀ n : ℝ, 0 < n → n ≤ 10000 → n * Real.exp (-(a * r)) ≤ Real.exp (-(b * r)) := by
      intro a b ha n hn hn1
      have e0 : Real.exp (-(a * r)) = Real.exp (-((a - b) * r)) * Real.exp (-(b * r)) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [e0, ← mul_assoc]
      exact mul_le_of_le_one_left (Real.exp_pos _).le (big _ ha n hn hn1)
    have m1 : m ≤ 1 - q := (min_le_left _ _).trans (min_le_left _ _)
    have m2 : m ≤ q - q' := (min_le_left _ _).trans (min_le_right _ _)
    have m3 : m ≤ q' := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    have m4 : m ≤ q' - u := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have m5 : m ≤ ζ := (min_le_right _ _).trans (min_le_right _ _)
    have s1 : 10000 * Real.exp (-r) ≤ Real.exp (-(q * r)) := by
      have := step 1 q m1 10000 (by norm_num) le_rfl
      rwa [one_mul] at this
    have s2 : 100 * Real.exp (-(q * r)) ≤ Real.exp (-(q' * r)) := step q q' m2 100 (by norm_num) (by norm_num)
    have s3 : 100 * Real.exp (-(q' * r)) ≤ 1 := big q' m3 100 (by norm_num) (by norm_num)
    have s4 : 100 * Real.exp (-(q' * r)) ≤ d := (step q' u m4 100 (by norm_num) (by norm_num)).trans hfar.le
    have s5 : Real.exp (-(ζ * r)) ≤ 1 / 2 := by
      have := big ζ m5 2 (by norm_num) (by norm_num)
      linarith
    refine (H3 P B hB D f z w h r δ _ _ _ hr hδ hδ1 s1 s2 s3 s4 (Real.exp_pos _) s5).trans ?_
    have h6 := splitBound_le (κ := κ) (η := η) (α := α) (β := β) (q := q) (q' := q') (ζ := ζ)
      hl hu.le hr i2 i3 i4 i5 i6 hfar
    calc _ ≤ C3 * (9 * Real.exp (-(β * r))) := mul_le_mul_of_nonneg_left h6 hC3.le
      _ = 9 * C3 * Real.exp (-(β * r)) * 1 := by ring
      _ ≤ 9 * C3 * Real.exp (-(β * r)) * M := mul_le_mul_of_nonneg_left hM1 (by positivity)

/-- **In the upper half-plane**, for points of height at least `1`. Here `Hits` means that the distance to the curve
is less than the radius, see `hits_id_iff`. -/
theorem chord_decorrelation_half {κ c₀ C₀ α : ℝ} (hκ : κ ∈ Ioo 0 4) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C β : ℝ, 0 < C ∧ 0 < β ∧ β ≤ 1 ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ z w : ℂ, 1 ≤ z.im → 1 ≤ w.im → z ≠ w →
      ∀ r δ : ℝ, 0 ≤ r → 0 < δ → δ ≤ 1 / 10 →
      Integrable (fun ω => hitDiff κ {u | 0 < u.im} id (drive κ B ω) z r δ *
        hitDiff κ {u | 0 < u.im} id (drive κ B ω) w r δ) P ∧
      |∫ ω, hitDiff κ {u | 0 < u.im} id (drive κ B ω) z r δ * hitDiff κ {u | 0 < u.im} id (drive κ B ω) w r δ ∂P| ≤
        C * Real.exp (-β * r) * max 1 (‖z - w‖ ^ (β - 2)) := by
  obtain ⟨C, β, hC, hβ, hβ1, H⟩ := chord_decorrelation hκ h1
  refine ⟨C, β, hC, hβ, hβ1, fun P _ B hB z w hz hw hzw => H P B hB _ _ z w ?_⟩
  have hb : ∀ u : ℂ, 1 ≤ u.im → ball u 1 ⊆ {v : ℂ | 0 < v.im} := fun u hu v hv => by
    have h2 := (Complex.abs_im_le_norm (v - u)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < v.im
    linarith [h2.1]
  exact ⟨isOpen_lt continuous_const Complex.continuous_im, differentiableOn_id, bijOn_id _, hb z hz, hb w hw, hzw⟩

/-- In the upper half-plane, for discs that lie in it, `Hits` is a bound for the distance. -/
theorem hits_id_iff {U : ℝ → ℝ} {z : ℂ} {e : ℝ} (he : e ≤ z.im) :
    Hits {u | 0 < u.im} id U z e ↔ infDist z (trace U '' Ici 0) < e := by
  have hsub : ball z e ⊆ {v : ℂ | 0 < v.im} := fun v hv => by
    have h2 := (Complex.abs_im_le_norm (v - z)).trans_lt (mem_ball_iff_norm.1 hv)
    rw [Complex.sub_im, abs_lt] at h2
    show 0 < v.im
    linarith [h2.1]
  have hne : (trace U '' Ici 0).Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
  rw [Hits, inter_eq_left.2 hsub, image_id, infDist_lt_iff hne]
  exact ⟨fun ⟨v, h2, h3⟩ => ⟨v, h3, by rwa [dist_comm]⟩, fun ⟨v, h3, h2⟩ => ⟨v, by rwa [mem_ball, dist_comm], h3⟩⟩

end MoT.N23
