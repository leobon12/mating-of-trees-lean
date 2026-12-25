import Mathlib
import MoT.Num.N23_4Pieces

/-! # 23.4 (d), plane maps alone

A homeomorphism of the plane which fixes `0` and sends two consecutive equal rational steps to two steps in one
direction is real linear. Such a map sends lines into lines and onto lines, hence parallels to parallels. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace MoT.N23.PlaneMap

/-- The cross product of two plane vectors. -/
def cr (x y : ℂ) : ℝ := x.re * y.im - x.im * y.re

lemma cr_eq_zero_iff {x y : ℂ} (hy : y ≠ 0) : cr x y = 0 ↔ ∃ s : ℝ, x = s • y := by
  constructor
  · intro h
    have hn : Complex.normSq y ≠ 0 := by simpa using hy
    refine ⟨(x.re * y.re + x.im * y.im) / Complex.normSq y, ?_⟩
    unfold cr at h
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hn, Complex.normSq_apply]
      linear_combination y.im * h
    · simp only [Complex.smul_im, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff hn, Complex.normSq_apply]
      linear_combination (-y.re) * h
  · rintro ⟨s, rfl⟩
    simp only [cr, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring

/-- Every point of the line through `φ p` and `φ q` is the image of a point of the line through `p` and `q`, and
conversely. -/
lemma line (φ : ℂ ≃ₜ ℂ)
    (hray : ∀ a b : ℂ, SameRay ℝ (φ (a + b) - φ a) (φ (a + 2 * b) - φ (a + b))) {p q : ℂ} (hpq : p ≠ q) :
    (∀ t : ℝ, cr (φ (p + t • (q - p)) - φ p) (φ q - φ p) = 0) ∧
      ∀ w : ℂ, cr (w - φ p) (φ q - φ p) = 0 → ∃ t : ℝ, φ (p + t • (q - p)) = w := by
  set h := q - p with hh
  have h0 : h ≠ 0 := sub_ne_zero.2 hpq.symm
  set d := φ q - φ p with hd
  have d0 : d ≠ 0 := sub_ne_zero.2 (φ.injective.ne hpq.symm)
  have hq : p + (1 : ℝ) • h = q := by rw [one_smul, hh]; ring
  set g : ℝ → ℝ := fun t => cr (φ (p + t • h) - φ p) d with hg
  have g0 : g 0 = 0 := by simp [hg, cr]
  have g1 : g 1 = 0 := by
    simp only [hg, hq, ← hd, cr]
    ring
  have rel : ∀ x δ : ℝ, δ ≠ 0 → ∃ k : ℝ, 0 < k ∧ g (x + 2 * δ) = (1 + k) * g (x + δ) - k * g x := by
    intro x δ hδ
    have e1 : p + x • h + δ • h = p + (x + δ) • h := by rw [add_smul]; ring
    have e2 : p + x • h + 2 * (δ • h) = p + (x + 2 * δ) • h := by
      simp only [Complex.real_smul]; push_cast; ring
    have hb : δ • h ≠ 0 := smul_ne_zero hδ h0
    have n1 : φ (p + (x + δ) • h) - φ (p + x • h) ≠ 0 := by
      refine sub_ne_zero.2 (φ.injective.ne ?_)
      rw [← e1]
      exact fun hc => hb (by simpa using hc)
    have n2 : φ (p + (x + 2 * δ) • h) - φ (p + (x + δ) • h) ≠ 0 := by
      refine sub_ne_zero.2 (φ.injective.ne ?_)
      rw [← e1, ← e2]
      intro hc
      exact hb (by linear_combination hc)
    have hs := hray (p + x • h) (δ • h)
    rw [e1, e2] at hs
    obtain ⟨r1, r2, hr1, hr2, he⟩ := hs.exists_pos n1 n2
    refine ⟨r1 / r2, div_pos hr1 hr2, ?_⟩
    have he' : φ (p + (x + 2 * δ) • h) - φ (p + (x + δ) • h) =
        (r1 / r2) • (φ (p + (x + δ) • h) - φ (p + x • h)) := by
      rw [div_eq_inv_mul, mul_smul, he, inv_smul_smul₀ hr2.ne']
    have hre := congrArg Complex.re he'
    have him := congrArg Complex.im he'
    simp only [Complex.sub_re, Complex.sub_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre him
    simp only [hg, cr, Complex.sub_re, Complex.sub_im]
    linear_combination d.im * hre - d.re * him
  have half : ∀ n : ℕ, g ((2 : ℝ)⁻¹ ^ n) = 0 := by
    intro n
    induction n with
    | zero => simpa using g1
    | succ n ih =>
      have hδ : ((2 : ℝ)⁻¹ ^ (n + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
      obtain ⟨k, hk, he⟩ := rel 0 _ hδ
      have e : (0 : ℝ) + 2 * (2 : ℝ)⁻¹ ^ (n + 1) = (2 : ℝ)⁻¹ ^ n := by rw [pow_succ]; ring
      rw [e, zero_add, ih, g0, mul_zero, sub_zero] at he
      exact (mul_eq_zero.1 he.symm).resolve_left (by positivity)
  have dy : ∀ (n : ℕ) (m : ℤ), g (m * (2 : ℝ)⁻¹ ^ n) = 0 := by
    intro n m
    set δ := (2 : ℝ)⁻¹ ^ n with hδd
    have hδ : δ ≠ 0 := pow_ne_zero _ (by norm_num)
    have two : ∀ m : ℤ, g (m * δ) = 0 ∧ g ((m + 1) * δ) = 0 := by
      intro m
      induction m using Int.induction_on with
      | zero =>
        refine ⟨by rw [Int.cast_zero, zero_mul]; exact g0, ?_⟩
        rw [Int.cast_zero, zero_add, one_mul]
        exact half n
      | succ i ih =>
        obtain ⟨h1, h2⟩ := ih
        obtain ⟨k, hk, he⟩ := rel (((i : ℤ) : ℝ) * δ) δ hδ
        have a1 : ((i : ℤ) : ℝ) * δ + δ = (((i : ℤ) : ℝ) + 1) * δ := by ring
        have a2 : ((i : ℤ) : ℝ) * δ + 2 * δ = ((((i : ℤ) + 1 : ℤ) : ℝ) + 1) * δ := by push_cast; ring
        rw [a1, a2, h1, h2] at he
        refine ⟨by push_cast at h2 ⊢; exact h2, by simpa using he⟩
      | pred i ih =>
        obtain ⟨h1, h2⟩ := ih
        obtain ⟨k, hk, he⟩ := rel (((-(i : ℤ) - 1 : ℤ) : ℝ) * δ) δ hδ
        have a1 : ((-(i : ℤ) - 1 : ℤ) : ℝ) * δ + δ = ((-(i : ℤ) : ℤ) : ℝ) * δ := by push_cast; ring
        have a2 : ((-(i : ℤ) - 1 : ℤ) : ℝ) * δ + 2 * δ = (((-(i : ℤ) : ℤ) : ℝ) + 1) * δ := by push_cast; ring
        rw [a1, a2, h1, h2] at he
        have h3 : g (((-(i : ℤ) - 1 : ℤ) : ℝ) * δ) = 0 := by
          have : k * g (((-(i : ℤ) - 1 : ℤ) : ℝ) * δ) = 0 := by linear_combination he
          exact (mul_eq_zero.1 this).resolve_left hk.ne'
        refine ⟨h3, ?_⟩
        have a3 : (((-(i : ℤ) - 1 : ℤ) : ℝ) + 1) * δ = ((-(i : ℤ) : ℤ) : ℝ) * δ := by push_cast; ring
        rw [a3]
        exact h1
    exact (two m).1
  have hφc : Continuous fun t : ℝ => φ (p + t • h) :=
    φ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have gc : Continuous g := by
    simp only [hg, cr]
    fun_prop
  have gall : ∀ t, g t = 0 := by
    intro t
    have hcl : IsClosed {x : ℝ | g x = 0} := isClosed_eq gc continuous_const
    have hlim : Tendsto (fun n : ℕ => (⌊t * 2 ^ n⌋ : ℝ) * (2 : ℝ)⁻¹ ^ n) atTop (𝓝 t) := by
      have hz : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have hlow : Tendsto (fun n : ℕ => t - (2 : ℝ)⁻¹ ^ n) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub hz
      have hmul : ∀ n : ℕ, t * 2 ^ n * (2 : ℝ)⁻¹ ^ n = t := fun n => by
        rw [mul_assoc, ← mul_pow]; norm_num
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun n => ?_) (fun n => ?_)
      · have h1 := (Int.lt_floor_add_one (t * 2 ^ n)).le
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
        rw [hmul, add_mul, one_mul] at h2
        change t - (2 : ℝ)⁻¹ ^ n ≤ _
        linarith
      · have h2 := mul_le_mul_of_nonneg_right (Int.floor_le (t * 2 ^ n))
          (show (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ n by positivity)
        rwa [hmul] at h2
    exact hcl.mem_of_tendsto hlim (Eventually.of_forall fun n => dy n _)
  refine ⟨gall, fun w hw => ?_⟩
  set s : ℝ → ℝ := fun t => ((φ (p + t • h) - φ p) / d).re with hs
  have hsm : ∀ t, φ (p + t • h) - φ p = s t • d := by
    intro t
    obtain ⟨c, hc⟩ := (cr_eq_zero_iff d0).1 (gall t)
    have : s t = c := by
      change ((φ (p + t • h) - φ p) / d).re = c
      rw [hc, Complex.real_smul, mul_div_assoc, div_self d0, mul_one, Complex.ofReal_re]
    rw [this, hc]
  have sc : Continuous s := by
    simp only [hs]
    exact Complex.continuous_re.comp ((hφc.sub continuous_const).div_const _)
  have si : Function.Injective s := by
    intro a b hab
    have : φ (p + a • h) = φ (p + b • h) := by
      have := hsm a
      rw [hab, ← hsm b] at this
      exact sub_left_inj.1 this
    have := add_left_cancel (φ.injective this)
    exact smul_left_injective ℝ h0 this
  have s0 : s 0 = 0 := by simp [hs]
  have s1 : s 1 = 1 := by simp only [hs, hq, ← hd, div_self d0, Complex.one_re]
  have sm : StrictMono s := by
    rcases sc.strictMono_of_inj si with hm | hm
    · exact hm
    · have := hm (zero_lt_one' ℝ)
      rw [s0, s1] at this
      exact absurd this (by norm_num)
  have big : ∀ l : Filter ℝ, Tendsto (fun t : ℝ => |t|) l atTop → Tendsto (fun t => |s t|) l atTop := by
    intro l hl
    have h1 : Tendsto (fun t : ℝ => p + t • h) l (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      refine tendsto_atTop_mono (fun t => ?_)
        (tendsto_atTop_add_const_right l (-‖p‖) (hl.atTop_mul_const (norm_pos_iff.2 h0)))
      have := norm_sub_norm_le (t • h) (-p)
      rw [norm_smul, Real.norm_eq_abs, norm_neg, sub_neg_eq_add, add_comm (t • h)] at this
      simpa [sub_eq_add_neg] using this
    have h2 : Tendsto (fun t : ℝ => ‖φ (p + t • h)‖) l atTop :=
      tendsto_norm_cocompact_atTop.comp (Tendsto.comp φ.map_cocompact.le h1)
    have h3 : Tendsto (fun t : ℝ => ‖φ (p + t • h) - φ p‖) l atTop :=
      tendsto_atTop_mono (fun t => by
        simpa [sub_eq_add_neg] using norm_sub_norm_le (φ (p + t • h)) (φ p))
        (tendsto_atTop_add_const_right l (-‖φ p‖) h2)
    have h4 := h3.atTop_mul_const (inv_pos.2 (norm_pos_iff.2 d0))
    refine h4.congr fun t => ?_
    rw [hsm t, norm_smul, Real.norm_eq_abs, mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.2 d0), mul_one]
  have top : Tendsto s atTop atTop := by
    refine (big atTop tendsto_abs_atTop_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact abs_of_nonneg (s0 ▸ sm.monotone ht)
  have bot : Tendsto s atBot atBot := by
    rw [← tendsto_neg_atTop_iff]
    refine (big atBot tendsto_abs_atBot_atTop).congr' ?_
    filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
    exact abs_of_nonpos (s0 ▸ sm.monotone ht)
  obtain ⟨c, hc⟩ := (cr_eq_zero_iff d0).1 hw
  obtain ⟨t, ht⟩ := sc.surjective top bot c
  refine ⟨t, ?_⟩
  have := hsm t
  rw [ht, ← hc] at this
  exact sub_left_inj.1 this

/-- The map is additive on independent vectors. -/
lemma add_of_cr_ne (φ : ℂ ≃ₜ ℂ) (h0 : φ 0 = 0)
    (hray : ∀ a b : ℂ, SameRay ℝ (φ (a + b) - φ a) (φ (a + 2 * b) - φ (a + b))) {a b : ℂ} (hab : cr a b ≠ 0) :
    φ (a + b) = φ a + φ b := by
  have indep : ∀ a b : ℂ, cr a b ≠ 0 → a ≠ 0 ∧ ∀ t1 t2 : ℝ, t1 • a ≠ b + t2 • a := by
    intro a b hab
    refine ⟨fun h => hab (by simp [h, cr]), fun t1 t2 h => hab ?_⟩
    have hb : b = (t1 - t2) • a := by rw [sub_smul, h]; abel
    rw [hb]
    simp only [cr, Complex.smul_re, Complex.smul_im, smul_eq_mul]
    ring
  have img : ∀ a : ℂ, a ≠ 0 → φ a ≠ 0 := fun a ha h => ha (φ.injective (h.trans h0.symm))
  have on1 : ∀ a : ℂ, a ≠ 0 → ∀ w : ℂ, cr w (φ a) = 0 → ∃ t : ℝ, φ (t • a) = w := by
    intro a ha w hw
    have := (line φ hray (p := 0) (q := a) ha.symm).2 w (by simpa [h0] using hw)
    simpa using this
  have par : ∀ a b : ℂ, cr a b ≠ 0 → ∃ l : ℝ, φ (a + b) - φ b = l • φ a := by
    intro a b hab
    obtain ⟨ha, hne⟩ := indep a b hab
    refine (cr_eq_zero_iff (img a ha)).1 ?_
    by_contra hc
    set d := φ (a + b) - φ b with hd
    set σ := -cr (φ b) (φ a) / cr d (φ a) with hσ
    have hw1 : cr (φ b + σ • d) (φ a) = 0 := by
      have e : cr (φ b + σ • d) (φ a) = cr (φ b) (φ a) + σ * cr d (φ a) := by
        simp only [cr, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
        ring
      rw [e, hσ, div_mul_cancel₀ _ hc]
      ring
    have hbq : b ≠ b + a := fun h => ha (by simpa using h)
    have hw2 : cr (φ b + σ • d - φ b) (φ (b + a) - φ b) = 0 := by
      rw [add_sub_cancel_left, add_comm b a, ← hd]
      simp only [cr, Complex.smul_re, Complex.smul_im, smul_eq_mul]
      ring
    obtain ⟨t1, h1⟩ := on1 a ha _ hw1
    obtain ⟨t2, h2⟩ := (line φ hray hbq).2 _ hw2
    rw [add_sub_cancel_left] at h2
    exact hne t1 t2 (φ.injective (h1.trans h2.symm))
  have hba : cr b a ≠ 0 := by
    have : cr b a = -cr a b := by simp only [cr]; ring
    rw [this]
    exact neg_ne_zero.2 hab
  obtain ⟨l, hl⟩ := par a b hab
  obtain ⟨m, hm⟩ := par b a hba
  rw [add_comm b a] at hm
  have hind : cr (φ b) (φ a) ≠ 0 := by
    intro hc
    obtain ⟨ha, hne⟩ := indep a b hab
    obtain ⟨t, ht⟩ := on1 a ha _ hc
    exact hne t 0 (by simpa using φ.injective ht)
  have e : φ b + l • φ a = φ a + m • φ b := by
    rw [← hl, ← hm]; ring
  have hcr : (l - 1) * cr (φ b) (φ a) = 0 := by
    have hre := congrArg Complex.re e
    have him := congrArg Complex.im e
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul] at hre him
    unfold cr
    linear_combination (φ b).re * him - (φ b).im * hre
  have l1 : l = 1 := sub_eq_zero.1 ((mul_eq_zero.1 hcr).resolve_right hind)
  rw [l1, one_smul] at hl
  exact sub_eq_iff_eq_add.1 hl

/-- **The plane map is linear.** The hypothesis is read at the points with rational coordinates. -/
theorem linear_of_sameRay (φ : ℂ ≃ₜ ℂ) (h0 : φ 0 = 0) (ρ : ℚ × ℚ → ℂ)
    (hρ : ∀ q, ρ q = ((q.1 : ℝ) : ℂ) + ((q.2 : ℝ) : ℂ) * Complex.I)
    (hr : ∀ a b : ℚ × ℚ, SameRay ℝ (φ (ρ a + ρ b) - φ (ρ a)) (φ (ρ a + 2 * ρ b) - φ (ρ a + ρ b))) :
    ∃ L : ℂ →L[ℝ] ℂ, ∀ z, φ z = L z := by
  have hd : DenseRange ρ := by
    have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h2 := Complex.equivRealProdCLM.symm.surjective.denseRange.comp h1 Complex.equivRealProdCLM.symm.continuous
    have e : ρ = Complex.equivRealProdCLM.symm ∘ Prod.map (↑) (↑) := by
      funext q
      rw [hρ]
      apply Complex.ext <;> simp
    rw [e]
    exact h2
  have hφ := φ.continuous
  have hray : ∀ a b : ℂ, SameRay ℝ (φ (a + b) - φ a) (φ (a + 2 * b) - φ (a + b)) := by
    intro a b
    have hcl : IsClosed {z : ℂ × ℂ | ‖(φ (z.1 + z.2) - φ z.1) + (φ (z.1 + 2 * z.2) - φ (z.1 + z.2))‖ =
        ‖φ (z.1 + z.2) - φ z.1‖ + ‖φ (z.1 + 2 * z.2) - φ (z.1 + z.2)‖} :=
      isClosed_eq (by fun_prop) (by fun_prop)
    have hall := (hd.prodMap hd).induction_on (p := fun z => z ∈ {z : ℂ × ℂ |
        ‖(φ (z.1 + z.2) - φ z.1) + (φ (z.1 + 2 * z.2) - φ (z.1 + z.2))‖ =
          ‖φ (z.1 + z.2) - φ z.1‖ + ‖φ (z.1 + 2 * z.2) - φ (z.1 + z.2)‖}) (a, b) hcl
      (fun c => sameRay_iff_norm_add.1 (hr c.1 c.2))
    exact sameRay_iff_norm_add.2 hall
  have add : ∀ a b : ℂ, φ (a + b) = φ a + φ b := by
    intro a b
    by_cases ha : a = 0
    · simp [ha, h0]
    have e : ∀ ε : ℝ, cr a (b + ε • (Complex.I * a)) = cr a b + ε * Complex.normSq a := by
      intro ε
      simp only [cr, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.normSq_apply]
      ring
    have hn : Complex.normSq a ≠ 0 := by simpa using ha
    have ev : ∀ᶠ ε : ℝ in 𝓝[≠] 0, cr a (b + ε • (Complex.I * a)) ≠ 0 := by
      by_cases hc : cr a b = 0
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        rw [e, hc, zero_add]
        exact mul_ne_zero hε hn
      · refine eventually_nhdsWithin_of_eventually_nhds (ContinuousAt.eventually_ne ?_ (by simpa [e] using hc))
        simp only [e]
        fun_prop
    have lim : Tendsto (fun ε : ℝ => b + ε • (Complex.I * a)) (𝓝[≠] 0) (𝓝 b) := by
      have : Continuous fun ε : ℝ => b + ε • (Complex.I * a) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    have l1 : Tendsto (fun ε : ℝ => φ (a + (b + ε • (Complex.I * a)))) (𝓝[≠] 0) (𝓝 (φ (a + b))) :=
      (hφ.tendsto _).comp (tendsto_const_nhds.add lim)
    have l2 : Tendsto (fun ε : ℝ => φ a + φ (b + ε • (Complex.I * a))) (𝓝[≠] 0) (𝓝 (φ a + φ b)) :=
      tendsto_const_nhds.add ((hφ.tendsto _).comp lim)
    refine tendsto_nhds_unique (l1.congr' ?_) l2
    filter_upwards [ev] with ε hε
    exact add_of_cr_ne φ h0 hray hε
  let A : ℂ →+ ℂ := AddMonoidHom.mk' φ add
  exact ⟨A.toRealLinearMap hφ, fun z => rfl⟩

end MoT.N23.PlaneMap

namespace MoT.N23

/-- (d), plane maps alone: such a homeomorphism fixing `0` is real linear. -/
theorem n23_4_linear (φ : ℂ ≃ₜ ℂ) (h0 : φ 0 = 0) (hr : ∀ a b : ℚ × ℚ,
    SameRay ℝ (φ (ratPt a + ratPt b) - φ (ratPt a)) (φ (ratPt a + 2 * ratPt b) - φ (ratPt a + ratPt b))) :
    ∃ L : ℂ →L[ℝ] ℂ, ∀ z, φ z = L z :=
  PlaneMap.linear_of_sameRay φ h0 ratPt (fun _ => rfl) hr

end MoT.N23
