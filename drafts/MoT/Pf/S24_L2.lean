import MoT.Pf.S24_L2Aux

/-!
# 24.L2: the conformal part

Montel is applied once, to `f n` composed with contractions `z ↦ (1-t)z - tρ` of the disk into the domains. Near a point
`x ≠ ρ` of the circle the maps omit a neighbourhood of `w₀ = Φ 0` (Hurwitz), so `M ∘ f n`, with `M` the automorphism sending
`w₀` to `0`, reflects to a uniformly bounded family (Schwarz reflection, read in half-plane coordinates near each point), which
converges because its limit is fixed on the disk side. The limit `h = M ∘ Φ` then has `‖h z / z‖ = 1` on the disk (Schwarz
lemma, and the maximum principle for `z / h z` with one exceptional boundary point), so `h` is a rotation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace MoT.Pf.S24_L2

open QuantumZipper QuantumZipper.CA

/-- The automorphism `z ↦ c (z - a) / (1 - ā z)` of the disk. -/
def mob (a c z : ℂ) : ℂ := c * ((z - a) / (1 - conj a * z))

/-! ### The theorem -/

theorem norm_diskMobius_circle {a v : ℂ} (ha : ‖a‖ < 1) (hv : ‖v‖ = 1) : ‖diskMobius a v‖ = 1 := by
  have h := one_sub_sq_norm_diskMobius ha hv.le
  rw [hv, one_pow, sub_self, mul_zero, zero_div, sub_eq_zero, eq_comm, sq_eq_one_iff] at h
  exact h.resolve_right (by linarith [norm_nonneg (diskMobius a v)])

/-- **24.L2.** -/
theorem conformal_part (ρ : ℂ) (hρ : ‖ρ‖ = 1) (U : ℕ → Set ℂ) (ε : ℕ → ℝ) (hε : Tendsto ε atTop (𝓝 0))
    (_hUo : ∀ n, IsOpen (U n)) (_hUc : ∀ n, IsPreconnected (U n)) (_hUD : ∀ n, U n ⊆ ball 0 1)
    (hUbig : ∀ n, ball 0 1 \ closedBall ρ (ε n) ⊆ U n)
    (f : ℕ → ℂ → ℂ) (hf : ∀ n, DifferentiableOn ℂ (f n) (U n)) (hinj : ∀ n, InjOn (f n) (U n))
    (hmaps : ∀ n, MapsTo (f n) (U n) (ball 0 1))
    (hnc : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ w : ℂ, ¬ TendstoLocallyUniformlyOn (fun k => f (ψ k)) (fun _ => w) atTop (ball 0 1))
    (hbd : ∀ δ > 0, ∀ᶠ n in atTop, ContinuousOn (f n) (closedBall 0 1 \ ball ρ δ) ∧
      MapsTo (f n) (sphere 0 1 \ ball ρ δ) (sphere 0 1)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      (∀ δ > 0, TendstoUniformlyOn (fun k => f (ψ k)) (mob a c) atTop (closedBall 0 1 \ ball ρ δ)) ∧
      ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → ∃ r > 0, ∃ F : ℕ → ℂ → ℂ,
        (∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball x r) ∧ EqOn (F k) (f (ψ k)) (ball x r ∩ closedBall 0 1)) ∧
          TendstoUniformlyOn F (mob a c) atTop (ball x r) := by
  set D : Set ℂ := ball 0 1 with hD
  have hDo : IsOpen D := isOpen_ball
  have hDc : IsPreconnected D := (convex_ball (0 : ℂ) 1).isPreconnected
  have h0D : (0 : ℂ) ∈ D := mem_ball_self one_pos
  -- the contractions
  set t : ℕ → ℝ := fun n => min (|ε n| + 1 / (n + 1)) (1 / 2) with htdef
  have htpos : ∀ n, 0 < t n := fun n =>
    lt_min (add_pos_of_nonneg_of_pos (abs_nonneg _) Nat.one_div_pos_of_nat) (by norm_num)
  have ht2 : ∀ n, t n ≤ 1 / 2 := fun n => min_le_right _ _
  have hsum : Tendsto (fun n : ℕ => |ε n| + 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    simpa using hε.abs.add tendsto_one_div_add_atTop_nhds_zero_nat
  have ht0 : Tendsto t atTop (𝓝 0) := by
    have := hsum.min (tendsto_const_nhds (x := (1 / 2 : ℝ)))
    rwa [min_eq_left (by norm_num : (0 : ℝ) ≤ 1 / 2)] at this
  set s : ℕ → ℂ → ℂ := fun n z => (1 - t n) * z - t n * ρ with hsdef
  have hsn : ∀ n, ∀ z : ℂ, ‖s n z‖ ≤ (1 - t n) * ‖z‖ + t n := by
    intro n z
    refine (norm_sub_le _ _).trans_eq ?_
    have h1 : ‖(1 : ℂ) - t n‖ = 1 - t n := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [ht2 n])]
    rw [norm_mul, norm_mul, h1, hρ, norm_real, Real.norm_of_nonneg (htpos n).le, mul_one]
  have hsD : ∀ n, MapsTo (s n) D D := by
    intro n z hz
    rw [hD, mem_ball_zero_iff] at hz ⊢
    refine (hsn n z).trans_lt ?_
    nlinarith [ht2 n]
  have hsU : ∀ᶠ n in atTop, MapsTo (s n) D (U n) := by
    filter_upwards [hsum.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)] with n hn z hz
    have htn : t n = |ε n| + 1 / (n + 1) := min_eq_left hn.le
    have hεt : ε n < t n := by
      rw [htn]
      exact (le_abs_self _).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)
    refine hUbig n ⟨hsD n hz, fun hcl => ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hcl
    have h1 : (1 + t n) - (1 - t n) * ‖z‖ ≤ ‖s n z - ρ‖ := by
      have e : s n z - ρ = (1 - t n) * z - (1 + t n) * ρ := by simp only [hsdef]; ring
      have ha : ‖(1 - t n : ℂ) * z‖ = (1 - t n) * ‖z‖ := by
        rw [norm_mul, ← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith [ht2 n])]
      have hb : ‖(1 + t n : ℂ) * ρ‖ = 1 + t n := by
        rw [norm_mul, ← ofReal_one, ← ofReal_add, norm_real,
          Real.norm_of_nonneg (by linarith [htpos n]), hρ, mul_one]
      have h2 := norm_sub_norm_le ((1 + t n : ℂ) * ρ) ((1 - t n : ℂ) * z)
      rw [ha, hb, norm_sub_rev] at h2
      rwa [e]
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    nlinarith [htpos n, ht2 n, norm_nonneg z]
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 hsU
  set g : ℕ → ℂ → ℂ := fun k z => f (k + N0) (s (k + N0) z) with hgdef
  have hsd : ∀ n, Differentiable ℂ (s n) := fun n => by
    simp only [hsdef]; fun_prop
  have hgd : ∀ k, DifferentiableOn ℂ (g k) D := fun k =>
    (hf _).comp (hsd _).differentiableOn (hN0 _ (Nat.le_add_left _ _))
  have hgD : ∀ k, MapsTo (g k) D D := fun k z hz => hmaps _ (hN0 _ (Nat.le_add_left _ _) hz)
  obtain ⟨φ, Φ, hφ, hΦd, hgΦ⟩ := montel hDo hgd
    fun K hK _ => ⟨1, fun n z hz => (mem_ball_zero_iff.1 (hgD n (hK hz))).le⟩
  set ψ : ℕ → ℕ := fun k => φ k + N0 with hψdef
  have hψ : StrictMono ψ := fun a b h => Nat.add_lt_add_right (hφ h) N0
  have hgψ : ∀ k z, g (φ k) z = f (ψ k) (s (ψ k) z) := fun _ _ => rfl
  -- the limit on the disk
  have hfΦ : TendstoLocallyUniformlyOn (fun k => f (ψ k)) Φ atTop D := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).2 fun K hK hKc => ?_
    obtain ⟨r, hr, hKr⟩ : ∃ r < 1, K ⊆ closedBall (0 : ℂ) r := by
      rcases K.eq_empty_or_nonempty with rfl | hne
      · exact ⟨0, one_pos, empty_subset _⟩
      obtain ⟨y, hy, hm⟩ := hKc.exists_isMaxOn hne continuous_norm.continuousOn
      exact ⟨‖y‖, mem_ball_zero_iff.1 (hK hy), fun z hz => mem_closedBall_zero_iff.2 (hm hz)⟩
    set r' := (1 + r) / 2 with hr'
    have hr'1 : r' < 1 := by rw [hr']; linarith
    have hsub : closedBall (0 : ℂ) r' ⊆ D := closedBall_subset_ball hr'1
    have hu1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 hgΦ _ hsub (isCompact_closedBall _ _)
    have hu2 := (isCompact_closedBall (0 : ℂ) r').uniformContinuousOn_of_continuous (hΦd.continuousOn.mono hsub)
    rw [Metric.tendstoUniformlyOn_iff]
    intro η hη
    obtain ⟨d, hd, hdΦ⟩ := Metric.uniformContinuousOn_iff.1 hu2 (η / 2) (half_pos hη)
    have htψ : Tendsto (fun k => t (ψ k)) atTop (𝓝 0) := ht0.comp hψ.tendsto_atTop
    have hsmall : ∀ᶠ k in atTop, t (ψ k) < min (d / 4) ((r' - r) / 4) :=
      htψ.eventually_lt_const (lt_min (by linarith) (by rw [hr']; linarith))
    filter_upwards [hsmall, Metric.tendstoUniformlyOn_iff.1 hu1 (η / 2) (half_pos hη)] with k hk hk1 z hz
    set τ := t (ψ k) with hτ
    have hτ0 : 0 < τ := htpos _
    have hτ2 : τ ≤ 1 / 2 := ht2 _
    have h1τ : (1 : ℂ) - τ ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith
    set v : ℂ := (z + τ * ρ) / (1 - τ) with hv
    have hsv : s (ψ k) v = z := by
      simp only [hsdef, ← hτ, hv]
      field_simp
      ring
    have hzr : ‖z‖ ≤ r := mem_closedBall_zero_iff.1 (hKr hz)
    have hvz : dist v z ≤ 4 * τ := by
      have e : v - z = τ * (z + ρ) / (1 - τ) := by rw [hv]; field_simp; ring
      have hn : ‖(1 : ℂ) - τ‖ = 1 - τ := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_of_nonneg (by linarith)]
      have h2 : ‖z + ρ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hρ]; linarith)
      rw [dist_eq_norm, e, norm_div, norm_mul, hn, norm_real, Real.norm_of_nonneg hτ0.le,
        div_le_iff₀ (by linarith)]
      nlinarith
    have hvr : v ∈ closedBall (0 : ℂ) r' := by
      rw [mem_closedBall_zero_iff]
      have h2 : ‖v‖ ≤ ‖z‖ + dist v z := by
        rw [dist_eq_norm]; exact norm_le_norm_add_norm_sub' v z
      have h3 := (min_le_right (d / 4) ((r' - r) / 4))
      linarith
    have hzr' : z ∈ closedBall (0 : ℂ) r' :=
      closedBall_subset_closedBall (by rw [hr']; linarith) (hKr hz)
    have h4 : dist (Φ v) (Φ z) < η / 2 :=
      hdΦ v hvr z hzr' (hvz.trans_lt (by linarith [min_le_left (d / 4) ((r' - r) / 4)]))
    have h5 := hk1 v hvr
    rw [hgψ, hsv] at h5
    calc dist (Φ z) (f (ψ k) z) ≤ dist (Φ z) (Φ v) + dist (Φ v) (f (ψ k) z) := dist_triangle _ _ _
      _ < η / 2 + η / 2 := add_lt_add (by rwa [dist_comm]) h5
      _ = η := add_halves η
  have hΦ1 : ∀ z ∈ D, ‖Φ z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (hgΦ.tendsto_at hz).norm (Eventually.of_forall fun k => (mem_ball_zero_iff.1 (hgD _ hz)).le)
  have hΦnc : ¬ ∃ c, EqOn Φ (fun _ => c) D := by
    rintro ⟨c, hc⟩
    exact hnc ψ hψ c (hfΦ.congr_right hc)
  have hginj : ∀ k, InjOn (g k) D := by
    intro k a ha b hb hab
    have h1 := hN0 (k + N0) (Nat.le_add_left _ _)
    have h2 := hinj _ (h1 ha) (h1 hb) hab
    have h3 : (1 : ℂ) - t (k + N0) ≠ 0 := by
      rw [← ofReal_one, ← ofReal_sub, ofReal_ne_zero]; linarith [ht2 (k + N0)]
    simp only [hsdef] at h2
    exact mul_left_cancel₀ h3 (by linear_combination h2)
  have hΦinj : InjOn Φ D :=
    hurwitz_injOn hDo hDc (F := fun k => g (φ k)) (fun k => hgd _) (fun k => hginj _) hgΦ hΦnc
  have hΦD : ∀ z ∈ D, ‖Φ z‖ < 1 := by
    intro z hz
    refine lt_of_le_of_ne (hΦ1 z hz) fun h => hΦnc ⟨Φ z, ?_⟩
    have hmax : IsMaxOn (norm ∘ Φ) D z := fun y hy => by
      change ‖Φ y‖ ≤ ‖Φ z‖
      rw [h]; exact hΦ1 y hy
    exact eqOn_of_isPreconnected_of_isMaxOn_norm hDc hDo hΦd hz hmax
  set w₀ := Φ 0 with hw₀def
  have hw₀ : ‖w₀‖ < 1 := hΦD 0 h0D
  set h : ℂ → ℂ := fun z => diskMobius w₀ (Φ z) with hhdef
  -- near a point of the circle other than `ρ` the maps omit a neighbourhood of `w₀`
  have homit : ∀ x : ℂ, ‖x‖ = 1 → ∀ r : ℝ, r ≤ 1 / 2 → r ≤ ‖x - ρ‖ / 2 → 0 < r →
      ∃ η > 0, ∀ᶠ k in atTop, ∀ z ∈ D ∩ ball x r, η ≤ ‖f (ψ k) z - w₀‖ := by
    intro x hx r hr2 hrρ hr0
    by_contra hcon
    push Not at hcon
    have hfreq : ∀ j : ℕ, ∃ᶠ k in atTop, ∃ z ∈ D ∩ ball x r, ‖f (ψ k) z - w₀‖ < 1 / (j + 1) := fun j =>
      (hcon (1 / (j + 1)) Nat.one_div_pos_of_nat)
    obtain ⟨χ, hχ, hz⟩ := extraction_forall_of_frequently hfreq
    choose z hz hzw using hz
    set δ : ℕ → ℂ := fun j => f (ψ (χ j)) (z j) - w₀ with hδ
    have hδ0 : Tendsto δ atTop (𝓝 0) :=
      squeeze_zero_norm (fun j => (hzw j).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : TendstoLocallyUniformlyOn (fun j y => g (φ (χ j)) y - δ j) Φ atTop D := by
      refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).2 fun K hK hKc => ?_
      have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 hgΦ K hK hKc
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      intro η hη
      have h2 : ∀ᶠ j in atTop, ‖δ j‖ < η / 2 := by
        have := hδ0.norm
        rw [norm_zero] at this
        exact this.eventually_lt_const (half_pos hη)
      filter_upwards [hχ.tendsto_atTop.eventually (h1 (η / 2) (half_pos hη)), h2] with j hj hj2 y hy
      have h3 := hj y hy
      rw [dist_eq_norm] at h3 ⊢
      have e : Φ y - (g (φ (χ j)) y - δ j) = (Φ y - g (φ (χ j)) y) + δ j := by ring
      rw [e]
      exact (norm_add_le _ _).trans_lt (by linarith)
    have hnw : ¬ ∀ᶠ y in 𝓝 (0 : ℂ), Φ y = w₀ := by
      intro hev
      have h1 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), Φ y = w₀ ∧ y ∈ D :=
        (hev.and (hDo.mem_nhds h0D)).filter_mono nhdsWithin_le_nhds
      obtain ⟨y, ⟨hy, hyD⟩, hy0⟩ := (h1.and self_mem_nhdsWithin).exists
      exact hy0 (hΦinj hyD h0D hy)
    have hur := hurwitz_eventually_exists_eq hDo (F := fun j y => g (φ (χ j)) y - δ j)
      (fun j => (hgd _).sub_const _) hlim h0D (w := w₀) rfl hnw (ε := 1 / 4) (by norm_num)
    have hψχ : Tendsto (fun j => ψ (χ j)) atTop atTop := (hψ.comp hχ).tendsto_atTop
    have h1 : ∀ᶠ j in atTop, t (ψ (χ j)) < 1 / 8 := (ht0.comp hψχ).eventually_lt_const (by norm_num)
    have h2 : ∀ᶠ j in atTop, ε (ψ (χ j)) < r := (hε.comp hψχ).eventually_lt_const hr0
    obtain ⟨j, ⟨y, hyD, hy4, hyw⟩, ht8, hεr⟩ := (hur.and (h1.and h2)).exists
    have hsy : s (ψ (χ j)) y ∈ U (ψ (χ j)) := hN0 _ (Nat.le_add_left _ _) hyD
    have hzρ : r ≤ dist (z j) ρ := by
      have h3 : dist (z j) x < r := (hz j).2
      have h4 := dist_triangle x (z j) ρ
      rw [dist_comm x (z j), dist_eq_norm x ρ] at h4
      linarith
    have hzU : z j ∈ U (ψ (χ j)) :=
      hUbig _ ⟨(hz j).1, fun hc => by
        rw [mem_closedBall] at hc
        linarith⟩
    have hfeq : f (ψ (χ j)) (s (ψ (χ j)) y) = f (ψ (χ j)) (z j) := by
      rw [hgψ] at hyw
      simp only [hδ] at hyw
      linear_combination hyw
    have hsz := hinj _ hsy hzU hfeq
    have h5 : ‖s (ψ (χ j)) y‖ < 1 / 2 := by
      refine (hsn _ y).trans_lt ?_
      rw [mem_ball_zero_iff] at hy4
      nlinarith [htpos (ψ (χ j)), norm_nonneg y]
    have h6 : 1 / 2 ≤ ‖z j‖ := by
      have h7 : dist (z j) x < r := (hz j).2
      rw [dist_comm, dist_eq_norm] at h7
      have h8 := norm_sub_norm_le x (z j)
      linarith
    rw [hsz] at h5
    linarith
  -- the reflected maps
  set M : ℂ → ℂ := diskMobius w₀ with hMdef
  have hMden : ∀ v : ℂ, ‖v‖ ≤ 1 → 1 - conj w₀ * v ≠ 0 := fun v hv => diskMobius_denom_ne_zero hw₀ hv
  have hMd : ∀ v : ℂ, ‖v‖ ≤ 1 → DifferentiableAt ℂ M v := fun v hv => by
    rw [hMdef]
    unfold diskMobius
    exact (differentiableAt_id.sub_const _).div ((differentiableAt_id.const_mul _).const_sub _) (hMden v hv)
  have hhD : MapsTo h D D := fun z hz =>
    diskMobius_mem_ball hw₀ (mem_ball_zero_iff.2 (hΦD z hz))
  have hhd : DifferentiableOn ℂ h D := fun z hz =>
    ((hMd _ (hΦD z hz).le).comp z (hΦd.differentiableAt (hDo.mem_nhds hz))).differentiableWithinAt
  have hrefl : ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → ∃ r > 0, ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball x r) ∧
      EqOn G h (D ∩ ball x r) ∧ (∀ z ∈ ball x r, ‖z‖ = 1 → ‖G z‖ = 1) ∧
      (∀ᶠ k in atTop, DifferentiableOn ℂ (refl (M ∘ f (ψ k))) (ball x r)) ∧
      (∀ᶠ k in atTop, ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball x r, ‖f (ψ k) z‖ ≤ 1) ∧
      TendstoLocallyUniformlyOn (fun k => refl (M ∘ f (ψ k))) G atTop (ball x r) := by
    intro x hx hxρ
    have hδx : 0 < ‖x - ρ‖ := norm_pos_iff.2 (sub_ne_zero.2 hxρ)
    set r := min (1 / 2) (‖x - ρ‖ / 2) with hr
    have hr0 : 0 < r := lt_min (by norm_num) (half_pos hδx)
    have hr2 : r ≤ 1 / 2 := min_le_left _ _
    have hrρ : r ≤ ‖x - ρ‖ / 2 := min_le_right _ _
    obtain ⟨η, hη, hηk⟩ := homit x hx r hr2 hrρ hr0
    have hfar : ∀ z ∈ ball x r, ‖x - ρ‖ / 2 ≤ dist z ρ := by
      intro z hz
      rw [mem_ball] at hz
      have h4 := dist_triangle x z ρ
      rw [dist_comm x z, dist_eq_norm x ρ] at h4
      linarith
    have hcl : closedBall (0 : ℂ) 1 ∩ ball x r ⊆ closure (D ∩ ball x r) := by
      rw [← closure_ball (0 : ℂ) one_ne_zero]
      rintro z ⟨h1, h2⟩
      rw [inter_comm]
      exact isOpen_ball.inter_closure ⟨h2, h1⟩
    have hgood : ∀ᶠ k in atTop, DifferentiableOn ℂ (refl (M ∘ f (ψ k))) (ball x r) ∧
        (∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball x r, ‖f (ψ k) z‖ ≤ 1) ∧
        ∀ z ∈ ball x r, ‖refl (M ∘ f (ψ k)) z‖ ≤ max 1 (2 / η) := by
      filter_upwards [hψ.tendsto_atTop.eventually (hbd _ (half_pos hδx)),
        (hε.comp hψ.tendsto_atTop).eventually_lt_const (half_pos hδx), hηk] with k hk hεk hηk'
      have hKsub : closedBall (0 : ℂ) 1 ∩ ball x r ⊆ closedBall 0 1 \ ball ρ (‖x - ρ‖ / 2) :=
        fun z hz => ⟨hz.1, fun h => (not_lt.2 (hfar z hz.2)) (mem_ball.1 h)⟩
      have hfc : ContinuousOn (f (ψ k)) (closedBall 0 1 ∩ ball x r) := hk.1.mono hKsub
      have hDU : D ∩ ball x r ⊆ U (ψ k) := by
        intro z hz
        refine hUbig _ ⟨hz.1, fun hc => ?_⟩
        rw [mem_closedBall] at hc
        have := hfar z hz.2
        have : ε (ψ k) < ‖x - ρ‖ / 2 := hεk
        linarith
      have hboth : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball x r, ‖f (ψ k) z‖ ≤ 1 ∧ η ≤ ‖f (ψ k) z - w₀‖ := by
        intro z hz
        have hne : (𝓝[D ∩ ball x r] z).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hcl hz)
        have htd : Tendsto (f (ψ k)) (𝓝[D ∩ ball x r] z) (𝓝 (f (ψ k) z)) :=
          (hfc z hz).mono_left (nhdsWithin_mono _ (inter_subset_inter_left _ ball_subset_closedBall))
        constructor
        · refine le_of_tendsto htd.norm ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact (mem_ball_zero_iff.1 (hmaps _ (hDU hy))).le
        · refine ge_of_tendsto (htd.sub_const w₀).norm ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          exact hηk' y hy
      have hlow : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball x r, η / 2 ≤ ‖M (f (ψ k) z)‖ := by
        intro z hz
        obtain ⟨h1, h2⟩ := hboth z hz
        have h3 : ‖1 - conj w₀ * f (ψ k) z‖ ≤ 2 := by
          refine (norm_sub_le _ _).trans ?_
          rw [norm_one, norm_mul, norm_conj]
          nlinarith [norm_nonneg w₀, norm_nonneg (f (ψ k) z)]
        have h4 : 0 < ‖1 - conj w₀ * f (ψ k) z‖ := norm_pos_iff.2 (hMden _ h1)
        rw [hMdef, diskMobius, norm_div, le_div_iff₀ h4]
        nlinarith
      have hhk0 : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ ball x r, (M ∘ f (ψ k)) z ≠ 0 := fun z hz =>
        norm_pos_iff.1 ((half_pos hη).trans_le (hlow z hz))
      have hd1 : DifferentiableOn ℂ (M ∘ f (ψ k)) (D ∩ ball x r) := fun z hz => by
        have h1 := (hboth z ⟨ball_subset_closedBall hz.1, hz.2⟩).1
        have h2 : DifferentiableAt ℂ (f (ψ k)) z := by
          refine ((hf _).mono hDU).differentiableAt ((hDo.inter isOpen_ball).mem_nhds hz)
        exact ((hMd _ h1).comp z h2).differentiableWithinAt
      have hc1 : ContinuousOn (M ∘ f (ψ k)) (closedBall 0 1 ∩ ball x r) := fun z hz =>
        (hMd _ (hboth z hz).1).continuousAt.comp_continuousWithinAt (hfc z hz)
      have hun : ∀ z ∈ ball x r, ‖z‖ = 1 → ‖(M ∘ f (ψ k)) z‖ = 1 := by
        intro z hz hz1
        have h1 : z ∈ sphere (0 : ℂ) 1 \ ball ρ (‖x - ρ‖ / 2) :=
          ⟨mem_sphere_zero_iff_norm.2 hz1, fun h => (not_lt.2 (hfar z hz)) (mem_ball.1 h)⟩
        exact norm_diskMobius_circle hw₀ (mem_sphere_zero_iff_norm.1 (hk.2 h1))
      refine ⟨differentiableOn_refl hx hd1 hc1 hun hhk0, fun z hz => (hboth z hz).1, fun z hz => ?_⟩
      unfold refl
      split_ifs with hz1
      · have h1 := (hboth z ⟨mem_closedBall_zero_iff.2 hz1, hz⟩).1
        refine le_trans ?_ (le_max_left _ _)
        have h2 := one_sub_sq_norm_diskMobius hw₀ h1
        have h3 : 0 ≤ 1 - ‖diskMobius w₀ (f (ψ k) z)‖ ^ 2 := by
          rw [h2]
          refine div_nonneg (mul_nonneg ?_ ?_) (normSq_nonneg _)
          · nlinarith [norm_nonneg w₀]
          · nlinarith [norm_nonneg (f (ψ k) z)]
        change ‖diskMobius w₀ (f (ψ k) z)‖ ≤ 1
        exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
      · have h1 : (conj z)⁻¹ ∈ closedBall (0 : ℂ) 1 ∩ ball x r := by
          refine ⟨?_, reflect_mem hx hz (not_le.1 hz1).le⟩
          rw [mem_closedBall_zero_iff, norm_inv, norm_conj]
          exact inv_le_one_of_one_le₀ (not_le.1 hz1).le
        have h2 := hlow _ h1
        rw [norm_inv, norm_conj]
        refine le_trans ?_ (le_max_right _ _)
        rw [show (2 : ℝ) / η = (η / 2)⁻¹ by rw [inv_div]]
        exact inv_anti₀ (half_pos hη) h2
    obtain ⟨K, hK⟩ := eventually_atTop.1 hgood
    have hVne : (D ∩ ball x r).Nonempty := by
      have h1 : x ∈ closure (D ∩ ball x r) :=
        hcl ⟨mem_closedBall_zero_iff.2 hx.le, mem_ball_self hr0⟩
      exact closure_nonempty_iff.1 ⟨x, h1⟩
    have hptw : ∀ z ∈ D ∩ ball x r, Tendsto (fun n => refl (M ∘ f (ψ (n + K))) z) atTop (𝓝 (h z)) := by
      intro z hz
      have h1 : Tendsto (fun n => M (f (ψ (n + K)) z)) atTop (𝓝 (h z)) :=
        (hMd _ (hΦD z hz.1).le).continuousAt.tendsto.comp
          ((hfΦ.tendsto_at hz.1).comp (tendsto_add_atTop_nat K))
      refine h1.congr fun n => ?_
      exact (ite_eq_left (mem_ball_zero_iff.1 hz.1).le).symm
    obtain ⟨G, hGd, hGh, hGlim⟩ := vitali isOpen_ball (convex_ball x r).isPreconnected (hDo.inter isOpen_ball)
      hVne inter_subset_right (F := fun n => refl (M ∘ f (ψ (n + K))))
      (fun n => (hK _ (Nat.le_add_left _ _)).1) (fun n => (hK _ (Nat.le_add_left _ _)).2.2) hptw
    have hfull : TendstoLocallyUniformlyOn (fun k => refl (M ∘ f (ψ k))) G atTop (ball x r) := by
      refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).2 fun L hL hLc => ?_
      have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hGlim L hL hLc
      rw [Metric.tendstoUniformlyOn_iff] at h1 ⊢
      intro e he
      obtain ⟨n0, hn0⟩ := eventually_atTop.1 (h1 e he)
      refine eventually_atTop.2 ⟨n0 + K, fun n hn => ?_⟩
      have := hn0 (n - K) (by omega)
      rwa [Nat.sub_add_cancel (by omega : K ≤ n)] at this
    refine ⟨r, hr0, G, hGd, hGh, fun z hz hz1 => ?_, ?_, ?_, hfull⟩
    · have h1 := (hfull.tendsto_at hz).norm
      refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
      filter_upwards [hψ.tendsto_atTop.eventually (hbd _ (half_pos hδx))] with k hk
      have h2 : z ∈ sphere (0 : ℂ) 1 \ ball ρ (‖x - ρ‖ / 2) :=
        ⟨mem_sphere_zero_iff_norm.2 hz1, fun h => (not_lt.2 (hfar z hz)) (mem_ball.1 h)⟩
      rw [refl, ite_eq_left hz1.le]
      exact (norm_diskMobius_circle hw₀ (mem_sphere_zero_iff_norm.1 (hk.2 h2))).symm
    · exact eventually_atTop.2 ⟨K, fun k hk => (hK k hk).1⟩
    · exact eventually_atTop.2 ⟨K, fun k hk => (hK k hk).2.1⟩
  -- `h` is a rotation
  have hh0 : h 0 = 0 := by
    change diskMobius w₀ w₀ = 0
    simp [diskMobius]
  have hhinj : InjOn h D := by
    intro a ha b hb hab
    refine hΦinj ha hb ?_
    have h1 := congrArg (diskMobius (-w₀)) hab
    simp only [hhdef] at h1
    rwa [diskMobius_neg_diskMobius hw₀ (hΦD a ha).le, diskMobius_neg_diskMobius hw₀ (hΦD b hb).le] at h1
  set q := dslope h 0 with hq
  have hqd : DifferentiableOn ℂ q D := (differentiableOn_dslope (hDo.mem_nhds h0D)).2 hhd
  have hqz : ∀ z : ℂ, z ≠ 0 → q z = h z / z := fun z hz => by
    rw [hq, dslope_of_ne _ hz, slope_def_field, hh0, sub_zero, sub_zero]
  have hq0 : ∀ z ∈ D, q z ≠ 0 := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0, hq, dslope_same]
      exact QuantumZipper.CA.deriv_ne_zero_of_injOn hDo hhd hhinj h0D
    · rw [hqz z h0]
      exact div_ne_zero (fun hc => h0 (hhinj hz h0D (hc.trans hh0.symm))) h0
  have hq1 : ∀ z ∈ D, ‖q z‖ ≤ 1 := by
    intro z hz
    have h1 := norm_dslope_le_div_of_mapsTo_ball (f := h) (c := 0) (R₁ := 1) (R₂ := 1) (z := z) hhd
      (by rw [hh0]; exact fun y hy => ball_subset_closedBall (hhD hy)) hz
    rwa [div_one] at h1
  obtain ⟨c0, hc0, hlow⟩ : ∃ c0 > 0, ∀ z ∈ D, c0 * ‖z‖ ≤ ‖h z‖ := by
    have hsub : closedBall (0 : ℂ) (1 / 2) ⊆ D := closedBall_subset_ball (by norm_num)
    obtain ⟨y, hy, hm⟩ := (isCompact_closedBall (0 : ℂ) (1 / 2)).exists_isMinOn ⟨0, mem_closedBall_self (by norm_num)⟩
      (hqd.continuousOn.mono hsub).norm
    have hm0 : 0 < ‖q y‖ := norm_pos_iff.2 (hq0 y (hsub hy))
    have hopen : 𝓝 (h 0) ≤ map h (𝓝 0) := by
      have han : AnalyticAt ℂ h 0 := hhd.analyticAt (hDo.mem_nhds h0D)
      refine han.eventually_constant_or_nhds_le_map_nhds.resolve_left fun hev => ?_
      have h1 : ∀ᶠ y in 𝓝[≠] (0 : ℂ), h y = h 0 ∧ y ∈ D :=
        (hev.and (hDo.mem_nhds h0D)).filter_mono nhdsWithin_le_nhds
      obtain ⟨y, ⟨hy, hyD⟩, hy0⟩ := (h1.and self_mem_nhdsWithin).exists
      exact hy0 (hhinj hyD h0D hy)
    have himg : h '' ball 0 (1 / 2) ∈ 𝓝 (0 : ℂ) := by
      have := hopen (image_mem_map (ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)))
      rwa [hh0] at this
    obtain ⟨d, hd, hds⟩ := Metric.mem_nhds_iff.1 himg
    refine ⟨min d ‖q y‖, lt_min hd hm0, fun z hz => ?_⟩
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    by_cases hz2 : ‖z‖ ≤ 1 / 2
    · by_cases h0 : z = 0
      · simp [h0]
      have h1 : ‖q y‖ ≤ ‖q z‖ := hm (mem_closedBall_zero_iff.2 hz2)
      rw [hqz z h0, norm_div, le_div_iff₀ (norm_pos_iff.2 h0)] at h1
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)).trans h1
    · have h1 : d ≤ ‖h z‖ := by
        by_contra hlt
        obtain ⟨y', hy', hyz⟩ := hds (mem_ball_zero_iff.2 (not_le.1 hlt))
        have hy'D : y' ∈ D := ball_subset_ball (by norm_num) hy'
        have := hhinj hy'D hz hyz
        rw [this, mem_ball_zero_iff] at hy'
        exact hz2 hy'.le
      refine le_trans ?_ h1
      exact (mul_le_of_le_one_right (le_min hd.le hm0.le) hz1.le).trans (min_le_left _ _)
  have hlowq : ∀ z ∈ D, c0 ≤ ‖q z‖ := by
    intro z hz
    by_cases h0 : z = 0
    · have h1 : Tendsto (fun y => ‖q y‖) (𝓝[≠] 0) (𝓝 ‖q 0‖) :=
        ((hqd.differentiableAt (hDo.mem_nhds h0D)).continuousAt.norm.tendsto).mono_left nhdsWithin_le_nhds
      rw [h0]
      refine ge_of_tendsto h1 ?_
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hDo.mem_nhds h0D), self_mem_nhdsWithin] with y hy hy0
      rw [hqz y hy0, norm_div, le_div_iff₀ (norm_pos_iff.2 hy0)]
      exact hlow y hy
    · rw [hqz z h0, norm_div, le_div_iff₀ (norm_pos_iff.2 h0)]
      exact hlow z hz
  have hqinv : ∀ z ∈ D, ‖(q z)⁻¹‖ ≤ 1 := by
    refine norm_le_one_of_boundary (g := fun z => (q z)⁻¹) hρ (hqd.inv hq0) (M := c0⁻¹) (fun z hz => ?_)
      (fun x hx hxρ e he => ?_)
    · rw [norm_inv]
      exact inv_anti₀ hc0 (hlowq z hz)
    obtain ⟨r, hr0, G, hGd, hGh, hGu, -⟩ := hrefl x hx hxρ
    have hxb : x ∈ ball x r := mem_ball_self hr0
    have hGx : ‖G x‖ = 1 := hGu x hxb hx
    have hhx : Tendsto (fun z => ‖h z‖) (𝓝[D] x) (𝓝 1) := by
      have h1 : Tendsto (fun z => ‖G z‖) (𝓝[D] x) (𝓝 1) := by
        rw [← hGx]
        exact ((hGd.differentiableAt (isOpen_ball.mem_nhds hxb)).continuousAt.norm.tendsto).mono_left
          nhdsWithin_le_nhds
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr0)] with z hz hz'
      rw [hGh ⟨hz, hz'⟩]
    have hzx : Tendsto (fun z : ℂ => ‖z‖) (𝓝[D] x) (𝓝 1) := by
      rw [← hx]
      exact continuous_norm.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun z => ‖z‖ / ‖h z‖) (𝓝[D] x) (𝓝 (1 / 1)) := hzx.div hhx one_ne_zero
    rw [div_one] at h2
    have hz0 : ∀ᶠ z in 𝓝[D] x, z ≠ 0 := by
      refine mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds fun h => ?_)
      rw [h, norm_zero] at hx
      exact zero_ne_one hx
    filter_upwards [h2.eventually_le_const (by linarith : (1 : ℝ) < 1 + e), hz0] with z hz h0
    rw [hqz z h0, inv_div, norm_div]
    exact hz
  have hqn : ∀ z ∈ D, ‖q z‖ = 1 := by
    intro z hz
    refine le_antisymm (hq1 z hz) ?_
    have h1 := hqinv z hz
    rw [norm_inv] at h1
    exact (inv_le_one₀ (norm_pos_iff.2 (hq0 z hz))).1 h1
  set c := q 0 with hcdef
  have hc1 : ‖c‖ = 1 := hqn 0 h0D
  have hqc : EqOn q (fun _ => c) D := by
    have hmax : IsMaxOn (norm ∘ q) D 0 := fun y hy => by
      change ‖q y‖ ≤ ‖q 0‖
      rw [hqn y hy, hqn 0 h0D]
    exact eqOn_of_isPreconnected_of_isMaxOn_norm hDc hDo hqd h0D hmax
  have hhc : ∀ z ∈ D, h z = c * z := by
    intro z hz
    by_cases h0 : z = 0
    · rw [h0, hh0, mul_zero]
    have h1 : q z = c := hqc hz
    rw [hqz z h0, div_eq_iff h0] at h1
    exact h1
  -- the automorphism
  set a : ℂ := -(w₀ * conj c) with hadef
  have hcc : c * conj c = 1 := by rw [mul_conj', hc1]; norm_num
  have ha1 : ‖a‖ < 1 := by
    rw [hadef, norm_neg, norm_mul, norm_conj, hc1, mul_one]; exact hw₀
  have hmob : ∀ z : ℂ, diskMobius (-w₀) (c * z) = mob a c z := by
    intro z
    have h1 : conj a * z = -(conj w₀ * (c * z)) := by
      simp only [hadef, map_neg, map_mul, conj_conj]; ring
    have h2 : c * (z - a) = c * z + w₀ := by
      simp only [hadef]; linear_combination w₀ * hcc
    unfold mob diskMobius
    rw [h1, mul_div_assoc', h2, map_neg, sub_neg_eq_add, neg_mul]
  have hΦmob : ∀ z ∈ D, Φ z = mob a c z := by
    intro z hz
    rw [← hmob, ← hhc z hz]
    exact (diskMobius_neg_diskMobius hw₀ (hΦD z hz).le).symm
  -- near the circle
  have hnear : ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → ∃ r > 0, ∃ F : ℕ → ℂ → ℂ,
      (∀ᶠ k in atTop, DifferentiableOn ℂ (F k) (ball x r) ∧ EqOn (F k) (f (ψ k)) (ball x r ∩ closedBall 0 1)) ∧
        TendstoUniformlyOn F (mob a c) atTop (ball x r) := by
    intro x hx hxρ
    obtain ⟨r, hr0, G, hGd, hGh, -, hHd, hf1, hHlim⟩ := hrefl x hx hxρ
    have hxb : x ∈ ball x r := mem_ball_self hr0
    have hGc : EqOn G (fun z => c * z) (ball x r) := by
      have hVne : (D ∩ ball x r).Nonempty := by
        have h1 : x ∈ closure D := by
          rw [hD, closure_ball (0 : ℂ) one_ne_zero]
          exact mem_closedBall_zero_iff.2 hx.le
        obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 h1 _ isOpen_ball hxb
        exact ⟨y, hyD, hy⟩
      obtain ⟨v, hv⟩ := hVne
      refine (hGd.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
        ((differentiable_id.const_mul c).differentiableOn.analyticOnNhd isOpen_ball)
        (convex_ball x r).isPreconnected hv.2 ?_
      filter_upwards [(hDo.inter isOpen_ball).mem_nhds hv] with z hz
      rw [hGh hz]
      exact hhc z hz.1
    set τ : ℝ := (1 - ‖w₀‖) / 4 with hτ
    have hτ0 : 0 < τ := by rw [hτ]; linarith
    set r' : ℝ := min (r / 2) τ with hr'
    have hr'0 : 0 < r' := lt_min (half_pos hr0) hτ0
    have hr'r : closedBall x r' ⊆ ball x r :=
      closedBall_subset_ball ((min_le_left _ _).trans_lt (half_lt_self hr0))
    set R : ℝ := 1 + 2 * τ with hR
    have hw₀R : ‖w₀‖ * R < 1 := by
      rw [hR, hτ]
      nlinarith [norm_nonneg w₀]
    set N : ℂ → ℂ := diskMobius (-w₀) with hN
    have hNd : ∀ v : ℂ, ‖v‖ ≤ R → DifferentiableAt ℂ N v := by
      intro v hv
      have h1 : (1 : ℂ) - conj (-w₀) * v ≠ 0 := by
        intro h0
        have h2 : ‖conj (-w₀) * v‖ = 1 := by
          rw [← sub_eq_zero.1 h0, norm_one]
        rw [norm_mul, norm_conj, norm_neg] at h2
        have := mul_le_mul_of_nonneg_left hv (norm_nonneg w₀)
        linarith
      rw [hN]
      unfold diskMobius
      exact (differentiableAt_id.sub_const _).div ((differentiableAt_id.const_mul _).const_sub _) h1
    have hGR : ∀ z ∈ closedBall x r', ‖c * z‖ ≤ 1 + τ := by
      intro z hz
      rw [norm_mul, hc1, one_mul]
      rw [mem_closedBall, dist_eq_norm] at hz
      have h1 := norm_le_norm_add_norm_sub' z x
      linarith [min_le_right (r / 2) τ]
    have hunif : TendstoUniformlyOn (fun k => refl (M ∘ f (ψ k))) (fun z => c * z) atTop (closedBall x r') :=
      ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).1 hHlim _ hr'r (isCompact_closedBall _ _)).congr_right
        (hGc.mono hr'r)
    have hHR : ∀ᶠ k in atTop, ∀ z ∈ closedBall x r', ‖refl (M ∘ f (ψ k)) z‖ ≤ R := by
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif τ hτ0] with k hk z hz
      have h1 := hk z hz
      rw [dist_comm, dist_eq_norm] at h1
      have h2 := norm_le_norm_add_norm_sub' (refl (M ∘ f (ψ k)) z) (c * z)
      have h3 := hGR z hz
      rw [hR]; linarith
    refine ⟨r', hr'0, fun k => N ∘ refl (M ∘ f (ψ k)), ?_, ?_⟩
    · filter_upwards [hHd, hf1, hHR] with k hk1 hk2 hk3
      have hsub : ball x r' ⊆ ball x r := ball_subset_closedBall.trans hr'r
      constructor
      · intro z hz
        have h1 : DifferentiableAt ℂ (refl (M ∘ f (ψ k))) z := hk1.differentiableAt (isOpen_ball.mem_nhds (hsub hz))
        exact ((hNd _ (hk3 z (ball_subset_closedBall hz))).comp z h1).differentiableWithinAt
      · rintro z ⟨hz, hz1⟩
        have h1 := hk2 z ⟨hz1, hsub hz⟩
        rw [mem_closedBall_zero_iff] at hz1
        change N (refl (M ∘ f (ψ k)) z) = f (ψ k) z
        rw [refl, ite_eq_left hz1]
        exact diskMobius_neg_diskMobius hw₀ h1
    · have hNu : UniformContinuousOn N (closedBall 0 R) :=
        (isCompact_closedBall (0 : ℂ) R).uniformContinuousOn_of_continuous fun v hv =>
          (hNd v (mem_closedBall_zero_iff.1 hv)).continuousAt.continuousWithinAt
      rw [Metric.tendstoUniformlyOn_iff]
      intro e he
      obtain ⟨d, hd, hdN⟩ := Metric.uniformContinuousOn_iff.1 hNu e he
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 hunif d hd, hHR] with k hk1 hk2 z hz
      have hz' := ball_subset_closedBall hz
      rw [← hmob]
      refine hdN _ (mem_closedBall_zero_iff.2 ((hGR z hz').trans ?_)) _ (mem_closedBall_zero_iff.2 (hk2 z hz')) (hk1 z hz')
      rw [hR]; linarith
  refine ⟨ψ, hψ, a, c, ha1, hc1, fun δ hδ => ?_, hnear⟩
  have hKc : IsCompact (closedBall (0 : ℂ) 1 \ ball ρ δ) := (isCompact_closedBall _ _).diff isOpen_ball
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hKc).1 ?_
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro e he y hy
  rcases (mem_closedBall_zero_iff.1 hy.1).lt_or_eq with hy1 | hy1
  · set d : ℝ := (1 - ‖y‖) / 2 with hd
    have hd0 : 0 < d := by rw [hd]; linarith
    have hsub : closedBall y d ⊆ D := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      rw [hD, mem_ball_zero_iff]
      have h1 := norm_le_norm_add_norm_sub' z y
      rw [hd] at hz; linarith
    have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact hDo).1 hfΦ _ hsub (isCompact_closedBall _ _)
    refine ⟨closedBall y d, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds y hd0), ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h1 e he] with k hk z hz
    rw [← hΦmob z (hsub hz)]
    exact hk z hz
  · have hyρ : y ≠ ρ := fun h => hy.2 (h ▸ mem_ball_self hδ)
    obtain ⟨r, hr0, F, hF, hFu⟩ := hnear y hy1 hyρ
    refine ⟨ball y r ∩ closedBall 0 1, ?_, ?_⟩
    · exact mem_nhdsWithin.2 ⟨ball y r, isOpen_ball, mem_ball_self hr0, fun z hz => ⟨hz.1, hz.2.1⟩⟩
    · filter_upwards [hF, Metric.tendstoUniformlyOn_iff.1 hFu e he] with k hk1 hk2 z hz
      rw [← hk1.2 hz]
      exact hk2 z hz.1

end MoT.Pf.S24_L2
