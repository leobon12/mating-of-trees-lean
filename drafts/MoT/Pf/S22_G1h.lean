import MoT.Pf.S22_G1
import InteractingSLE.Foundations.Loewner.ConformalImageReflect

/-! 22.G1, half-plane hulls: the reflected mapping-out map sends the complement of the doubled hull onto the
complement of a real segment, whose length is comparable to the diameter of the hull. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open QuantumZipper (H Hbar)
open InteractingSLE (IsHPHull IsMapOut)
open scoped ComplexConjugate Real

namespace MoT.Pf.S22_G1h

/-- A symmetric continuum through two real points cannot be kept off a path from a real point between them. -/
lemma no_gap {K : Set ℂ} (hK : IsPreconnected K) {R x1 x2 m : ℝ} (hR : 0 < R) (hKR : ∀ a ∈ K, ‖a‖ < R / 2)
    (h1 : (x1 : ℂ) ∈ K) (h2 : (x2 : ℂ) ∈ K) (hm1 : x1 < m) (hm2 : m < x2) (γ : Path (m : ℂ) ((R : ℂ) * I))
    (him : ∀ s, 0 ≤ (γ s).im) (hγ : ∀ s, γ s ∉ K) (hγc : ∀ s, conj (γ s) ∉ K) : False := by
  have hne : ∀ (s : unitInterval) (a : K), γ s - (a : ℂ) ≠ 0 := fun s a h =>
    hγ s (by rw [sub_eq_zero.1 h]; exact a.2)
  have hnec : ∀ (s : unitInterval) (a : K), conj (γ s) - (a : ℂ) ≠ 0 := fun s a h =>
    hγc s (by rw [sub_eq_zero.1 h]; exact a.2)
  have : PreconnectedSpace K := Subtype.preconnectedSpace hK
  set Hm : C(unitInterval × K, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨(γ p.1 - (p.2 : ℂ)) / (conj (γ p.1) - (p.2 : ℂ)), div_ne_zero (hne _ _) (hnec _ _)⟩,
      by
        refine Continuous.subtype_mk (Continuous.div ?_ ?_ fun p => hnec _ _) _
        · exact (γ.continuous.comp continuous_fst).sub (continuous_subtype_val.comp continuous_snd)
        · exact (continuous_conj.comp (γ.continuous.comp continuous_fst)).sub
            (continuous_subtype_val.comp continuous_snd)⟩ with hHm
  have h0 : ∀ a : K, Hm (0, a) = ⟨_, ((0 : C(K, ℂ)) a).exp_ne_zero⟩ := fun a => by
    apply Subtype.ext
    have h := hne 0 a
    simp only [γ.source] at h
    simp [hHm, γ.source, h]
  set L := isCoveringMap_exp.liftHomotopy Hm 0 h0 with hL
  have hexp : ∀ p : unitInterval × K, exp (L p) = (Hm p : ℂ) := fun p =>
    congrArg Subtype.val (congrFun (isCoveringMap_exp.liftHomotopy_lifts Hm 0 h0) p)
  have hL0 : ∀ a : K, L (0, a) = 0 := fun a => isCoveringMap_exp.liftHomotopy_zero Hm 0 h0 a
  -- the value at the end of the path
  set W : K → ℂ := fun a => ((R : ℂ) * I - a) / ((R : ℂ) * I + a) with hW
  have hden : ∀ a : K, (R : ℂ) * I + a ≠ 0 := fun a h => by
    have h' : ‖(R : ℂ) * I‖ = ‖(a : ℂ)‖ := by rw [eq_neg_of_add_eq_zero_left h, norm_neg]
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hR.le] at h'
    have := hKR a a.2
    linarith
  have hH1 : ∀ a : K, (Hm (1, a) : ℂ) = -W a := fun a => by
    have e : conj ((R : ℂ) * I) - (a : ℂ) = -((R : ℂ) * I + a) := by
      rw [map_mul, conj_ofReal, conj_I]; ring
    show (γ 1 - (a : ℂ)) / (conj (γ 1) - (a : ℂ)) = -W a
    rw [γ.target, e, div_neg]
  have hWre : ∀ a : K, 0 < (W a).re := fun a => by
    have hn : ‖(a : ℂ)‖ < R := (hKR a a.2).trans (half_lt_self hR)
    have hsq : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 < R ^ 2 := by
      have := pow_lt_pow_left₀ hn (norm_nonneg _) two_ne_zero
      rw [← Complex.normSq_eq_norm_sq, normSq_apply] at this
      nlinarith
    have hpos := normSq_pos.2 (hden a)
    rw [hW]
    simp only [div_re, ← add_div]
    refine div_pos ?_ hpos
    simp only [sub_re, sub_im, add_re, add_im, mul_re, mul_im, ofReal_re, ofReal_im, I_re, I_im,
      mul_zero, mul_one, sub_self, add_zero, zero_sub, zero_add]
    nlinarith
  have hWc : Continuous W :=
    (continuous_const.sub continuous_subtype_val).div (continuous_const.add continuous_subtype_val) hden
  set Φ : K → ℝ := fun a => (L (1, a)).im - arg (W a) with hΦ
  have hΦc : Continuous Φ := by
    refine (continuous_im.comp (L.continuous.comp (by fun_prop))).sub ?_
    exact continuous_iff_continuousAt.2 fun a =>
      (continuousAt_arg (mem_slitPlane_iff.2 (Or.inl (hWre a)))).comp hWc.continuousAt
  have hΦne : ∀ a : K, Φ a ≠ 0 := fun a h => by
    have hi : (L (1, a)).im = arg (W a) := sub_eq_zero.1 h
    have e1 := hexp (1, a)
    rw [hH1] at e1
    have e2 : exp (L (1, a)) = (Real.exp (L (1, a)).re : ℂ) * exp (arg (W a) * I) := by
      conv_lhs => rw [← re_add_im (L (1, a)), exp_add, hi, ← ofReal_exp]
    have e3 := norm_mul_exp_arg_mul_I (W a)
    rw [e2] at e1
    have e4 : ((Real.exp (L (1, a)).re + ‖W a‖ : ℝ) : ℂ) * exp (arg (W a) * I) = 0 := by
      rw [ofReal_add, add_mul]
      linear_combination e1 + e3
    rcases mul_eq_zero.1 e4 with h5 | h5
    · rw [ofReal_eq_zero] at h5
      linarith [Real.exp_pos (L (1, a)).re, norm_nonneg (W a)]
    · exact exp_ne_zero _ h5
  -- at a real point of `K` the lift is explicit
  have hreal : ∀ (x : ℝ) (hx : (x : ℂ) ∈ K), Φ ⟨x, hx⟩ = π - 2 * arg ((m : ℂ) - x) := by
    intro x hx
    set θ : unitInterval → ℝ := fun s => arg (γ s - x) with hθ
    have hθc : Continuous θ := by
      refine continuous_iff_continuousAt.2 fun s => ?_
      have hu : γ s - (x : ℂ) ≠ 0 := hne s ⟨x, hx⟩
      have hui : 0 ≤ (γ s - (x : ℂ)).im := by simpa using him s
      have hg : ContinuousAt (fun t => γ t - (x : ℂ)) s := (γ.continuous.sub continuous_const).continuousAt
      by_cases hs : γ s - (x : ℂ) ∈ slitPlane
      · exact ContinuousAt.comp (g := arg) (f := fun t => γ t - (x : ℂ)) (continuousAt_arg hs) hg
      · rw [mem_slitPlane_iff, not_or, not_lt, not_not] at hs
        have hre : (γ s - (x : ℂ)).re < 0 := lt_of_le_of_ne hs.1 fun h => hu (Complex.ext h hs.2)
        refine (continuousWithinAt_arg_of_re_neg_of_im_zero hre hs.2).tendsto.comp ?_
        refine tendsto_nhdsWithin_iff.2 ⟨hg, Eventually.of_forall fun t => ?_⟩
        show 0 ≤ (γ t - (x : ℂ)).im
        simpa using him t
    have hθ0 : θ 0 = arg ((m : ℂ) - x) := by simp [hθ, γ.source]
    have h20 : exp (2 * (θ 0 : ℂ) * I) = 1 := by
      have : θ 0 = 0 ∨ θ 0 = π := by
        rw [hθ0, ← ofReal_sub]
        rcases le_or_gt 0 (m - x) with h | h
        · exact Or.inl (arg_ofReal_of_nonneg h)
        · exact Or.inr (arg_ofReal_of_neg h)
      rcases this with h | h
      · simp [h]
      · rw [h, show 2 * (π : ℂ) * I = 2 * π * I from rfl, exp_two_pi_mul_I]
    have hlift : (fun s => L (s, ⟨x, hx⟩)) = fun s => 2 * (θ s - θ 0 : ℂ) * I := by
      refine isCoveringMap_exp.eq_of_comp_eq (L.continuous.comp (by fun_prop)) (by fun_prop) ?_ 0 ?_
      · funext s
        apply Subtype.ext
        show exp (L (s, ⟨x, hx⟩)) = exp (2 * (θ s - θ 0 : ℂ) * I)
        rw [hexp, show 2 * (θ s - θ 0 : ℂ) * I = 2 * θ s * I - 2 * θ 0 * I by ring, exp_sub, h20, div_one]
        show (γ s - (x : ℂ)) / (conj (γ s) - (x : ℂ)) = exp (2 * θ s * I)
        set u := γ s - (x : ℂ) with hu
        have hcu : conj (γ s) - (x : ℂ) = conj u := by rw [hu, map_sub, conj_ofReal]
        have hu0 : u ≠ 0 := hne s ⟨x, hx⟩
        have hpu : (‖u‖ : ℂ) * exp (θ s * I) = u := norm_mul_exp_arg_mul_I u
        have hpc : conj u = (‖u‖ : ℂ) * exp (-(θ s * I)) := by
          conv_lhs => rw [← hpu]
          rw [map_mul, conj_ofReal, ← exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
        have hn0 : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hu0).ne'
        rw [hcu, hpc, div_eq_iff (mul_ne_zero hn0 (exp_ne_zero _)), mul_left_comm, ← exp_add,
          show 2 * (θ s : ℂ) * I + -(θ s * I) = θ s * I by ring]
        exact hpu.symm
      · show L (0, ⟨x, hx⟩) = 2 * (θ 0 - θ 0 : ℂ) * I
        rw [hL0, sub_self, mul_zero, zero_mul]
    have h1 := congrFun hlift 1
    have hθ1 : θ 1 = arg ((R : ℂ) * I - x) := by simp [hθ, γ.target]
    have him1 : 0 < ((R : ℂ) * I - x).im := by simpa using hR
    have h1pos : 0 ≤ θ 1 := by rw [hθ1]; exact arg_nonneg_iff.2 him1.le
    have h1lt : θ 1 < π := by
      rw [hθ1]
      exact lt_of_le_of_ne (arg_le_pi _) fun h => him1.ne' (arg_eq_pi_iff.1 h).2
    have h1ne : θ 1 ≠ 0 := by
      rw [hθ1]
      exact fun h => him1.ne' (arg_eq_zero_iff.1 h).2
    have h1pos' : 0 < θ 1 := lt_of_le_of_ne h1pos h1ne.symm
    have hWx : arg (W ⟨x, hx⟩) = 2 * θ 1 - π := by
      have e1 := hexp (1, ⟨x, hx⟩)
      rw [hH1, h1] at e1
      have e2 : W ⟨x, hx⟩ = exp ((2 * θ 1 - π : ℝ) * I) := by
        have : exp (2 * (θ 1 : ℂ) * I) = -W ⟨x, hx⟩ := by
          rw [← e1, show 2 * (θ 1 - θ 0 : ℂ) * I = 2 * θ 1 * I - 2 * θ 0 * I by ring, exp_sub, h20,
            div_one]
        push_cast
        rw [sub_mul, exp_sub, exp_pi_mul_I, this]
        ring
      rw [e2, arg_exp_mul_I, toIocMod_eq_self]
      constructor <;> linarith
    show (L (1, ⟨x, hx⟩)).im - arg (W ⟨x, hx⟩) = _
    rw [h1, hWx, ← hθ0]
    simp
    ring
  have hΦ1 : Φ ⟨x1, h1⟩ = π := by
    rw [hreal, ← ofReal_sub, arg_ofReal_of_nonneg (sub_pos.2 hm1).le]
    ring
  have hΦ2 : Φ ⟨x2, h2⟩ = -π := by
    rw [hreal, ← ofReal_sub, arg_ofReal_of_neg (sub_neg.2 hm2)]
    ring
  obtain ⟨a, ha⟩ := intermediate_value_univ (⟨x2, h2⟩ : K) ⟨x1, h1⟩ hΦc
    (show (0 : ℝ) ∈ Icc (Φ ⟨x2, h2⟩) (Φ ⟨x1, h1⟩) by
      rw [hΦ1, hΦ2]; exact ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩)
  exact hΦne a ha


/-- A continuous injective function on a half-line which tends to infinity is increasing. -/
lemma strictMonoOn_Ioi {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ioi a)) (hi : InjOn f (Ioi a))
    (ht : Tendsto f atTop atTop) : StrictMonoOn f (Ioi a) := by
  intro x hx y hy hxy
  by_contra h
  have h' : f y < f x := lt_of_le_of_ne (not_lt.1 h) fun e => hxy.ne' (hi hy hx e)
  obtain ⟨z, hz1, hz2⟩ := ((ht.eventually_gt_atTop (f x)).and (eventually_gt_atTop y)).exists
  obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc hz2.le
    (hc.mono fun t ht => lt_of_lt_of_le hy ht.1) ⟨h'.le, hz1.le⟩
  exact (hxy.trans_le hw.1).ne' (hi (lt_of_lt_of_le hy hw.1) hx hwe)

lemma image_Ioi {f : ℝ → ℝ} {a : ℝ} (hc : ContinuousOn f (Ioi a)) (hi : InjOn f (Ioi a))
    (ht : Tendsto f atTop atTop) (hb : BddBelow (f '' Ioi a)) : f '' Ioi a = Ioi (sInf (f '' Ioi a)) := by
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨y, hay, hyx⟩ := exists_between (mem_Ioi.1 hx)
    exact (csInf_le hb (mem_image_of_mem f hay)).trans_lt (strictMonoOn_Ioi hc hi ht hay hx hyx)
  · intro hv
    obtain ⟨s, hs, hsv⟩ := exists_lt_of_csInf_lt ((nonempty_Ioi (a := a)).image f) hv
    obtain ⟨z, hz1, hz2⟩ := ((ht.eventually_gt_atTop v).and (eventually_gt_atTop a)).exists
    exact (isPreconnected_Ioi.image f hc).Icc_subset hs (mem_image_of_mem f hz2) ⟨hsv.le, hz1.le⟩

/-- The Joukowski map takes the exterior of the disk onto the complement of `[-2, 2]`, injectively. -/
lemma joukowski_inj : InjOn (fun z : ℂ => z + z⁻¹) {z | 1 < ‖z‖} := by
  intro a ha b hb h
  have ha0 : a ≠ 0 := norm_pos_iff.1 (one_pos.trans ha)
  have hb0 : b ≠ 0 := norm_pos_iff.1 (one_pos.trans hb)
  have h' : (a - b) * (a * b - 1) = 0 := by
    have h2 : a + a⁻¹ = b + b⁻¹ := h
    field_simp at h2
    linear_combination h2
  rcases mul_eq_zero.1 h' with h1 | h1
  · exact sub_eq_zero.1 h1
  · have := congrArg norm (sub_eq_zero.1 h1)
    rw [norm_mul, norm_one] at this
    exact absurd this (one_lt_mul_of_lt_of_le ha (le_of_lt hb)).ne'

lemma joukowski_notMem {z : ℂ} (hz : 1 < ‖z‖) : z + z⁻¹ ∉ ((↑) : ℝ → ℂ) '' Icc (-2) 2 := by
  rintro ⟨t, ht, h⟩
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans hz)
  have hn : 1 < normSq z := by
    rw [Complex.normSq_eq_norm_sq]
    exact one_lt_pow₀ hz two_ne_zero
  have him := congrArg Complex.im h
  rw [ofReal_im, add_im, inv_im] at him
  have hz0im : z.im = 0 := by
    have hn0 : normSq z ≠ 0 := (one_pos.trans hn).ne'
    have h1 : z.im * (normSq z - 1) = 0 := by
      field_simp at him
      linear_combination -him
    exact (mul_eq_zero.1 h1).resolve_right (sub_pos.2 hn).ne'
  have hzr : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz0im])
  rw [hzr, ← ofReal_inv, ← ofReal_add, ofReal_inj] at h
  have hx : 1 < |z.re| := by
    rwa [hzr, norm_real, Real.norm_eq_abs] at hz
  have hx0 : z.re ≠ 0 := abs_pos.1 (one_pos.trans hx)
  have hsq : 1 < z.re ^ 2 := by
    rw [← sq_abs]
    exact one_lt_pow₀ hx two_ne_zero
  have h2 : t * z.re = z.re ^ 2 + 1 := by
    rw [h]
    field_simp
  have h3 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
  have h4 : (t * z.re) ^ 2 ≤ 4 * z.re ^ 2 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
  rw [h2] at h4
  nlinarith [mul_pos (sub_pos.2 hsq) (sub_pos.2 hsq)]

lemma joukowski_surj {v : ℂ} (hv : v ∉ ((↑) : ℝ → ℂ) '' Icc (-2) 2) : ∃ z : ℂ, 1 < ‖z‖ ∧ z + z⁻¹ = v := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v ^ 2 - 4) two_pos
  set p := (v + s) / 2 with hp
  set q := (v - s) / 2 with hq
  have hpq : p * q = 1 := by
    rw [hp, hq]
    linear_combination (-1 / 4 : ℂ) * hs
  have hsum : p + q = v := by rw [hp, hq]; ring
  have hp0 : p ≠ 0 := left_ne_zero_of_mul_eq_one hpq
  have hqi : q = p⁻¹ := eq_inv_of_mul_eq_one_right hpq
  rcases lt_trichotomy ‖p‖ 1 with h | h | h
  · refine ⟨q, ?_, ?_⟩
    · rw [hqi, norm_inv]
      exact one_lt_inv_iff₀.2 ⟨norm_pos_iff.2 hp0, h⟩
    · rw [hqi, inv_inv, ← hqi, add_comm, hsum]
  · refine (hv ⟨2 * p.re, ?_, ?_⟩).elim
    · have := abs_le.1 (h ▸ abs_re_le_norm p)
      constructor <;> linarith [this.1, this.2]
    · rw [← hsum, hqi, inv_eq_conj h, add_conj]
  · exact ⟨p, h, by rw [← hqi, hsum]⟩

/-- 22.G1 for half-plane hulls. -/
theorem hull_exterior {A : Set ℂ} (hA : IsHPHull A) (hc : IsConnected (closure A)) (h0 : (0 : ℂ) ∈ closure A)
    {g : ℂ → ℂ} (hg : IsMapOut A g) :
    ∃ (α β : ℝ) (G : ℂ → ℂ), α ≤ 0 ∧ 0 ≤ β ∧ Metric.diam A ≤ β - α ∧ β - α ≤ 8 * Metric.diam A ∧
      EqOn G g (H \ A) ∧
      DifferentiableOn ℂ G (closure A ∪ conj '' closure A)ᶜ ∧
      BijOn G (closure A ∪ conj '' closure A)ᶜ (((↑) : ℝ → ℂ) '' Icc α β)ᶜ ∧
      (∀ z ∈ (closure A ∪ conj '' closure A)ᶜ, G (conj z) = conj (G z)) ∧
      (∀ x : ℝ, (x : ℂ) ∉ closure A → (G x).im = 0 ∧ (0 < x → β < (G x).re) ∧ (x < 0 → (G x).re < α)) ∧
      ∀ z : ℂ, 2 * Metric.diam A ≤ ‖z‖ →
        ‖G z - z‖ ≤ 3 * Metric.diam A ^ 2 / ‖z‖ ∧ ‖deriv G z - 1‖ ≤ 6 * Metric.diam A ^ 2 / ‖z‖ ^ 2 := by
  set K : Set ℂ := closure A ∪ conj '' closure A with hKdef
  have hAH : A ⊆ H := hA.1
  have hHA : IsOpen (H \ A) := hA.2.2.1
  have hcl : ∀ z ∈ closure A, 0 < z.im → z ∈ A := fun z hz him => by
    by_contra hzA
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hz _ hHA ⟨him, hzA⟩
    exact hw1.2 hw2
  have hclim : ∀ z ∈ closure A, 0 ≤ z.im := fun z hz =>
    closure_minimal (fun w hw => le_of_lt (show (0 : ℝ) < w.im from hAH hw))
      (isClosed_le continuous_const continuous_im) hz
  have himg : conj '' closure A = conj ⁻¹' closure A :=
    congrFun (image_eq_preimage_of_inverse (f := conj) (g := conj) conj_conj conj_conj) _
  have hmem : ∀ z, z ∈ K ↔ z ∈ closure A ∨ conj z ∈ closure A := fun z => by
    rw [hKdef, himg]; rfl
  have hEc : ∀ z, z ∈ Kᶜ → conj z ∈ Kᶜ := fun z hz h => by
    rw [hmem, conj_conj, or_comm, ← hmem] at h
    exact hz h
  have hopen : IsOpen Kᶜ := by
    rw [hKdef, himg]
    exact (isClosed_closure.union (isClosed_closure.preimage continuous_conj)).isOpen_compl
  have hEup : ∀ z : ℂ, 0 < z.im → (z ∈ Kᶜ ↔ z ∈ H \ A) := fun z him => by
    constructor
    · exact fun h => ⟨him, fun hz => h ((hmem z).2 (Or.inl (subset_closure hz)))⟩
    · intro h hz
      rcases (hmem z).1 hz with h1 | h1
      · exact h.2 (hcl z h1 him)
      · have := hclim _ h1
        rw [conj_im] at this
        linarith
  have hHE : H \ A ⊆ Kᶜ := fun z hz => (hEup z hz.1).2 hz
  have hlow : ∀ z ∈ Kᶜ, z.im < 0 → conj z ∈ H \ A := fun z hz him =>
    (hEup _ (by simpa using him)).1 (hEc z hz)
  -- the reflected map
  set G : ℂ → ℂ := fun z => if 0 < z.im then g z else if z.im < 0 then conj (g (conj z))
    else limUnder (𝓝[H] z) g with hGdef
  have hGup : ∀ z : ℂ, 0 < z.im → G z = g z := fun z h => if_pos h
  have hGlow : ∀ z : ℂ, z.im < 0 → G z = conj (g (conj z)) := fun z h => by
    simp only [hGdef, if_neg (not_lt.2 h.le), if_pos h]
  have hHne : ∀ z : ℂ, z.im = 0 → (𝓝[H] z).NeBot := fun z hz => by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    show z ∈ closure {w : ℂ | 0 < w.im}
    rw [Complex.closure_setOfPred_lt_im]
    exact hz.ge
  have hloc : ∀ y : ℝ, (y : ℂ) ∉ closure A → ∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball y r) ∧
      EqOn G F (ball y r) ∧ (∀ z ∈ ball (y : ℂ) r, F (conj z) = conj (F z)) ∧
      (∀ z ∈ ball (y : ℂ) r, z.im = 0 → (F z).im = 0) ∧ ball (y : ℂ) r ⊆ Kᶜ := by
    intro y hy
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl _ hy
    have hdisj : Disjoint (ball (y : ℂ) ρ) A :=
      disjoint_left.2 fun z hz hzA => hsub hz (subset_closure hzA)
    obtain ⟨F, hFd, hFg, hFc, hFim, -, -⟩ := InteractingSLE.IsMapOut.exists_reflection hA hg hdisj
    have hconj : ∀ z : ℂ, z ∈ ball (y : ℂ) (ρ / 2) → conj z ∈ ball (y : ℂ) (ρ / 2) := fun z hz => by
      rw [mem_ball] at hz ⊢
      rwa [← conj_ofReal y, dist_conj_conj]
    refine ⟨ρ / 2, by positivity, F, hFd, fun z hz => ?_, hFc, hFim, fun z hz h => ?_⟩
    swap
    · have hb : ball (y : ℂ) (ρ / 2) ⊆ ball y ρ := ball_subset_ball (by linarith)
      rcases (hmem z).1 h with h1 | h1
      · exact hsub (hb hz) h1
      · exact hsub (hb (hconj z hz)) h1
    rcases lt_trichotomy z.im 0 with him | him | him
    · rw [hGlow z him, ← hFg ⟨hconj z hz, show 0 < (conj z).im by simpa using him⟩, hFc z hz, conj_conj]
    · have := hHne z him
      have ht : Tendsto g (𝓝[H] z) (𝓝 (F z)) := by
        refine Tendsto.congr' ?_ ((hFd.differentiableAt (isOpen_ball.mem_nhds hz)).continuousAt.mono_left
          nhdsWithin_le_nhds)
        filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds hz)]
          with w hw hwb
        exact hFg ⟨hwb, hw⟩
      simp only [hGdef, him, lt_self_iff_false, ite_false]
      exact ht.limUnder_eq
    · rw [hGup z him, hFg ⟨hz, him⟩]
  have hofre : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z h => Complex.ext rfl (by simp [h])
  have hrealE : ∀ z ∈ Kᶜ, z.im = 0 → (z.re : ℂ) ∉ closure A := fun z hz h hcontra =>
    hz ((hmem z).2 (Or.inl (by rwa [hofre z h])))
  have hGd : DifferentiableOn ℂ G Kᶜ := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    rcases lt_trichotomy z.im 0 with him | him | him
    · have h1 := hg.1.1.differentiableAt (hHA.mem_nhds (hlow z hz him))
      have h2 := h1.conj_conj
      rw [conj_conj] at h2
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_im continuous_const).mem_nhds him] with w hw
      exact hGlow w hw
    · obtain ⟨r, hr, F, hFd, hFG, -, -, -⟩ := hloc z.re (hrealE z hz him)
      rw [← hofre z him] at hFd hFG
      exact (hFd.differentiableAt (ball_mem_nhds _ hr)).congr_of_eventuallyEq
        (hFG.eventuallyEq_of_mem (ball_mem_nhds _ hr))
    · refine (hg.1.1.differentiableAt (hHA.mem_nhds ((hEup z him).1 hz))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds him] with w hw
      exact hGup w hw
  have hGreal : ∀ z ∈ Kᶜ, z.im = 0 → (G z).im = 0 := fun z hz him => by
    obtain ⟨r, hr, F, -, hFG, -, hFim, -⟩ := hloc z.re (hrealE z hz him)
    rw [← hofre z him] at hFG hFim
    rw [hFG (mem_ball_self hr)]
    exact hFim z (mem_ball_self hr) him
  have hGpos : ∀ z ∈ Kᶜ, 0 < z.im → 0 < (G z).im := fun z hz him => by
    rw [hGup z him]
    exact hg.1.2.mapsTo ((hEup z him).1 hz)
  have hGneg : ∀ z ∈ Kᶜ, z.im < 0 → (G z).im < 0 := fun z hz him => by
    have h : 0 < (g (conj z)).im := hg.1.2.mapsTo (hlow z hz him)
    rw [hGlow z him, conj_im]
    linarith
  have hsym : ∀ z ∈ Kᶜ, G (conj z) = conj (G z) := fun z hz => by
    rcases lt_trichotomy z.im 0 with him | him | him
    · rw [hGup (conj z) (by simpa using him), hGlow z him, conj_conj]
    · have h1 : conj z = z := Complex.conj_eq_iff_im.2 him
      rw [h1, Complex.conj_eq_iff_im.2 (hGreal z hz him)]
    · rw [hGlow (conj z) (by simpa using him), hGup z him, conj_conj]
  have hbound : ∀ R C : ℝ, (∀ w ∈ H \ A, R < ‖w‖ → ‖g w - w‖ ≤ C) → ∀ z ∈ Kᶜ, R < ‖z‖ → ‖G z - z‖ ≤ C := by
    intro R C h z hz hzR
    rcases lt_trichotomy z.im 0 with him | him | him
    · have h1 := h _ (hlow z hz him) (by rwa [norm_conj])
      rw [← norm_conj, map_sub, conj_conj] at h1
      rwa [hGlow z him]
    · have := hHne z him
      have ht : Tendsto (fun w => ‖G w - w‖) (𝓝[H] z) (𝓝 ‖G z - z‖) :=
        (((hGd.differentiableAt (hopen.mem_nhds hz)).continuousAt.sub continuousAt_id).norm).mono_left
          nhdsWithin_le_nhds
      refine le_of_tendsto ht ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hz),
        mem_nhdsWithin_of_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds hzR)]
        with w hw hwE hwR
      rw [hGup w hw]
      exact h w ((hEup w hw).1 hwE) hwR
    · rw [hGup z him]
      exact h z ((hEup z him).1 hz) hzR
  obtain ⟨M, hM⟩ := InteractingSLE.IsMapOut.exists_norm_sub_le hA hg
  have hGM : ∀ z ∈ Kᶜ, ‖G z - z‖ ≤ M := fun z hz =>
    hbound (-1) M (fun w hw _ => hM w hw) z hz (by linarith [norm_nonneg z])
  obtain ⟨C, hC⟩ := (hA.2.1.closure).exists_norm_le
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0 h0)
  have hKC : ∀ z ∈ K, ‖z‖ ≤ C := fun z hz => by
    rcases (hmem z).1 hz with h | h
    · exact hC z h
    · simpa using hC _ h
  have hKb : Bornology.IsBounded K :=
    isBounded_closedBall.subset (show K ⊆ closedBall (0 : ℂ) C from fun z hz => by simpa using hKC z hz)
  have hKcl : IsClosed K := isOpen_compl_iff.1 hopen
  have hEev : ∀ᶠ z in Bornology.cobounded ℂ, z ∈ Kᶜ := hKb
  have hG0 : Tendsto (fun z => G z - z) (Bornology.cobounded ℂ) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h := Metric.tendsto_nhds.1 hg.2 (ε / 2) (by positivity)
    obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_norm.inf_principal (H \ A)).eventually_iff.1 h
    have h' : ∀ w ∈ H \ A, R < ‖w‖ → ‖g w - w‖ ≤ ε / 2 := fun w hw hwR => by
      have := hR ⟨hwR.le, hw⟩
      rw [dist_zero_right] at this
      exact this.le
    filter_upwards [hEev, tendsto_norm_cobounded_atTop.eventually_gt_atTop R] with z hz hzR
    rw [dist_zero_right]
    exact (hbound R _ h' z hz hzR).trans_lt (half_lt_self hε)
  -- the hull meets the real line in an interval
  set T : Set ℝ := {x : ℝ | (x : ℂ) ∈ closure A} with hT
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_closure.preimage continuous_ofReal) ?_
    refine (isBounded_closedBall (x := (0 : ℝ)) (r := C)).subset fun x hx => ?_
    have := hC _ (show (x : ℂ) ∈ closure A from hx)
    simpa using this
  have hT0 : (0 : ℝ) ∈ T := by simpa [hT] using h0
  set xm := sInf T with hxm
  set xp := sSup T with hxp
  have hxmT : xm ∈ T := hTc.sInf_mem ⟨0, hT0⟩
  have hxpT : xp ∈ T := hTc.sSup_mem ⟨0, hT0⟩
  have hxm0 : xm ≤ 0 := csInf_le hTc.bddBelow hT0
  have hxp0 : 0 ≤ xp := le_csSup hTc.bddAbove hT0
  have hKc : IsPreconnected K :=
    hc.isPreconnected.union 0 h0 ⟨0, h0, map_zero _⟩ (hc.isPreconnected.image _ continuous_conj.continuousOn)
  have hRI : ∀ t : ℝ, C < t → (t : ℂ) * I ∈ H \ A := fun t ht => by
    have ht0 : 0 < t := hC0.trans_lt ht
    refine ⟨show 0 < ((t : ℂ) * I).im by simpa using ht0, fun h => ?_⟩
    have := hC _ (subset_closure h)
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht0.le] at this
    linarith
  have hpath : IsPathConnected (H \ A) := by
    have : SimplyConnectedSpace (H \ A : Set ℂ) := hA.2.2.2
    exact isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have hgap : ∀ x ∈ Icc xm xp, x ∈ T := by
    intro m hm
    by_contra hmT
    have hm1 : xm < m := lt_of_le_of_ne hm.1 fun h => hmT (h ▸ hxmT)
    have hm2 : m < xp := lt_of_le_of_ne hm.2 fun h => hmT (h ▸ hxpT)
    obtain ⟨r, hr, F, -, -, -, -, hrE⟩ := hloc m hmT
    set S : Set ℂ := {z | 0 ≤ z.im ∧ z ∈ Kᶜ} with hS
    set p : ℂ := m + (r / 2 : ℝ) * I with hp
    have hpim : p.im = r / 2 := by simp [hp]
    have hpb : p ∈ ball (m : ℂ) r := by
      rw [mem_ball, dist_eq_norm, hp, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hj1 : JoinedIn S (m : ℂ) p := by
      have hconv : Convex ℝ (ball (m : ℂ) r ∩ {z | 0 ≤ z.im}) :=
        (convex_ball _ _).inter (convex_halfSpace_ge imLm.isLinear 0)
      have hm' : (m : ℂ) ∈ ball (m : ℂ) r ∩ {z | 0 ≤ z.im} := ⟨mem_ball_self hr, by simp⟩
      have hp' : p ∈ ball (m : ℂ) r ∩ {z | 0 ≤ z.im} :=
        ⟨hpb, show 0 ≤ p.im by rw [hpim]; positivity⟩
      exact ((hconv.isPathConnected ⟨_, hm'⟩).joinedIn _ hm' _ hp').mono fun z hz => ⟨hz.2, hrE hz.1⟩
    have hj2 : JoinedIn S p (((2 * C + 2 : ℝ) : ℂ) * I) := by
      have hpE : p ∈ H \ A := (hEup p (by rw [hpim]; positivity)).1 (hrE hpb)
      exact (hpath.joinedIn _ hpE _ (hRI _ (by linarith))).mono fun z hz =>
        ⟨le_of_lt (show 0 < z.im from hz.1), hHE hz⟩
    have hj := hj1.trans hj2
    refine no_gap hKc (R := 2 * C + 2) (x1 := xm) (x2 := xp) (by linarith)
      (fun a ha => (hKC a ha).trans_lt (by linarith)) ((hmem _).2 (Or.inl hxmT))
      ((hmem _).2 (Or.inl hxpT)) hm1 hm2 hj.somePath (fun s => (hj.somePath_mem s).1)
      (fun s => (hj.somePath_mem s).2) (fun s => hEc _ (hj.somePath_mem s).2)
  have hxE : ∀ x : ℝ, (x : ℂ) ∈ Kᶜ ↔ x ∉ Icc xm xp := fun x => by
    have h1 : (x : ℂ) ∈ K ↔ x ∈ T := by
      rw [hmem, conj_ofReal, or_self]; rfl
    have h2 : x ∈ T ↔ x ∈ Icc xm xp :=
      ⟨fun h => ⟨csInf_le hTc.bddBelow h, le_csSup hTc.bddAbove h⟩, hgap x⟩
    rw [mem_compl_iff, h1, h2]
  -- injectivity
  have hsign : ∀ z ∈ Kᶜ, (0 < (G z).im → 0 < z.im) ∧ ((G z).im < 0 → z.im < 0) ∧
      ((G z).im = 0 → z.im = 0) := by
    intro z hz
    rcases lt_trichotomy z.im 0 with him | him | him
    · have := hGneg z hz him
      exact ⟨fun h => by linarith, fun _ => him, fun h => by linarith⟩
    · have := hGreal z hz him
      exact ⟨fun h => by linarith, fun h => by linarith, fun _ => him⟩
    · have := hGpos z hz him
      exact ⟨fun _ => him, fun h => by linarith, fun h => by linarith⟩
  have hinjup : ∀ z ∈ Kᶜ, ∀ w ∈ Kᶜ, 0 < z.im → 0 < w.im → G z = G w → z = w := by
    intro z hz w hw hzi hwi h
    rw [hGup z hzi, hGup w hwi] at h
    exact hg.1.2.injOn ((hEup z hzi).1 hz) ((hEup w hwi).1 hw) h
  have hinj : InjOn G Kᶜ := by
    intro z hz w hw h
    rcases lt_trichotomy (G z).im 0 with hs | hs | hs
    · have hzi := (hsign z hz).2.1 hs
      have hwi := (hsign w hw).2.1 (h ▸ hs)
      have h' : conj z = conj w := by
        refine hinjup _ (hEc z hz) _ (hEc w hw) (by simpa using hzi) (by simpa using hwi) ?_
        rw [hsym z hz, hsym w hw, h]
      exact (starRingEnd ℂ).injective h'
    swap
    · exact hinjup z hz w hw ((hsign z hz).1 hs) ((hsign w hw).1 (h ▸ hs)) h
    have hzi := (hsign z hz).2.2 hs
    have hwi := (hsign w hw).2.2 (h ▸ hs)
    by_contra hne
    have hd : 0 < dist z w / 2 := half_pos (dist_pos.2 hne)
    -- every small ball at a real point of the domain has an image which is a neighbourhood
    have hopenmap : ∀ x ∈ Kᶜ, x.im = 0 → ∀ r > 0, G '' (ball x r ∩ Kᶜ) ∈ 𝓝 (G x) := by
      intro x hx hxi r hr
      rcases (hGd.analyticAt (hopen.mem_nhds hx)).eventually_constant_or_nhds_le_map_nhds with hcst | hmap
      · obtain ⟨e, he, hsub⟩ := Metric.eventually_nhds_iff_ball.1 (hcst.and (hopen.mem_nhds hx))
        have hpt : ∀ t : ℝ, 0 < t → t < e → x + (t : ℂ) * I ∈ ball x e ∧ 0 < (x + (t : ℂ) * I).im := by
          intro t ht hte
          refine ⟨?_, by simpa [hxi] using ht⟩
          rwa [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
            Real.norm_of_nonneg ht.le]
        have h1 := hpt (e / 2) (by positivity) (by linarith)
        have h2 := hpt (e / 4) (by positivity) (by linarith)
        have h3 := hinjup _ (hsub _ h1.1).2 _ (hsub _ h2.1).2 h1.2 h2.2
          ((hsub _ h1.1).1.trans (hsub _ h2.1).1.symm)
        have h4 := congrArg Complex.im h3
        simp [hxi] at h4
        linarith
      · exact hmap (image_mem_map (inter_mem (ball_mem_nhds x hr) (hopen.mem_nhds hx)))
    have h1 := hopenmap z hz hzi _ hd
    have h2 := hopenmap w hw hwi _ hd
    rw [← h] at h2
    obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.1 (inter_mem h1 h2)
    set v : ℂ := G z + (e / 2 : ℝ) * I with hv
    have hvb : v ∈ ball (G z) e := by
      rw [mem_ball, dist_eq_norm, hv, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
        Real.norm_of_nonneg (by positivity)]
      linarith
    have hvi : 0 < v.im := by
      have : v.im = e / 2 := by simp [hv, hs]
      rw [this]; positivity
    obtain ⟨⟨z1, hz1, hz1v⟩, ⟨w1, hw1, hw1v⟩⟩ := hsub hvb
    have h3 := hinjup z1 hz1.2 w1 hw1.2 ((hsign z1 hz1.2).1 (hz1v ▸ hvi))
      ((hsign w1 hw1.2).1 (hw1v ▸ hvi)) (hz1v.trans hw1v.symm)
    have h4 := dist_triangle_left z w z1
    have h5 := mem_ball.1 hz1.1
    have h6 := mem_ball.1 (h3 ▸ hw1.1 : z1 ∈ ball w (dist z w / 2))
    linarith
  -- the images of the two real rays
  set k : ℝ → ℝ := fun x => (G x).re with hk
  have hGk : ∀ x : ℝ, x ∉ Icc xm xp → G x = (k x : ℂ) := fun x hx =>
    hofre _ (hGreal _ ((hxE x).2 hx) (ofReal_im x))
  have hkM : ∀ x : ℝ, x ∉ Icc xm xp → |k x - x| ≤ M := fun x hx => by
    have := (abs_re_le_norm _).trans (hGM _ ((hxE x).2 hx))
    simpa [hk] using this
  have hkc : ∀ x : ℝ, x ∉ Icc xm xp → ContinuousAt k x := fun x hx =>
    continuous_re.continuousAt.comp ((hGd.differentiableAt (hopen.mem_nhds ((hxE x).2 hx))).continuousAt.comp
      continuous_ofReal.continuousAt)
  have hki : ∀ x y : ℝ, x ∉ Icc xm xp → y ∉ Icc xm xp → k x = k y → x = y := fun x y hx hy h => by
    have := hinj ((hxE x).2 hx) ((hxE y).2 hy) (by rw [hGk x hx, hGk y hy, h])
    exact_mod_cast this
  have hr1 : ∀ x ∈ Ioi xp, x ∉ Icc xm xp := fun x hx h => not_le.2 (mem_Ioi.1 hx) h.2
  have hr2 : ∀ x ∈ Ioi (-xm), -x ∉ Icc xm xp := fun x hx h => by
    have := mem_Ioi.1 hx
    linarith [h.1]
  have himage : ∀ (f : ℝ → ℝ) (a : ℝ), (∀ x ∈ Ioi a, ContinuousAt f x) → InjOn f (Ioi a) →
      (∀ x ∈ Ioi a, x - M ≤ f x) → f '' Ioi a = Ioi (sInf (f '' Ioi a)) := by
    intro f a hfc hfi hfM
    refine image_Ioi (fun x hx => (hfc x hx).continuousWithinAt) hfi ?_ ⟨a - M, ?_⟩
    · refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right atTop (-M) tendsto_id)
      filter_upwards [eventually_gt_atTop a] with x hx
      simpa [sub_eq_add_neg] using hfM x hx
    · rintro _ ⟨x, hx, rfl⟩
      have := hfM x hx
      linarith [mem_Ioi.1 hx]
  set β := sInf (k '' Ioi xp) with hβ
  have hβim : k '' Ioi xp = Ioi β :=
    himage k xp (fun x hx => hkc x (hr1 x hx)) (fun x hx y hy h => hki x y (hr1 x hx) (hr1 y hy) h)
      fun x hx => by linarith [(abs_le.1 (hkM x (hr1 x hx))).1]
  set k' : ℝ → ℝ := fun x => -k (-x) with hk'
  set α := -sInf (k' '' Ioi (-xm)) with hα
  have hαim' : k' '' Ioi (-xm) = Ioi (-α) := by
    rw [hα, neg_neg]
    refine himage k' (-xm) (fun x hx => ?_) (fun x hx y hy h => ?_) fun x hx => ?_
    · exact ((hkc _ (hr2 x hx)).comp continuous_neg.continuousAt).neg
    · exact neg_injective (hki _ _ (hr2 x hx) (hr2 y hy) (neg_injective h))
    · have := (abs_le.1 (hkM _ (hr2 x hx))).2
      simp only [hk']
      linarith
  have hαim : ∀ v : ℝ, v < α → ∃ x : ℝ, x < xm ∧ k x = v := fun v hv => by
    have : -v ∈ k' '' Ioi (-xm) := by rw [hαim']; exact neg_lt_neg hv
    obtain ⟨x, hx, h⟩ := this
    exact ⟨-x, by linarith [mem_Ioi.1 hx], neg_injective h⟩
  have hkα : ∀ x : ℝ, x < xm → k x < α := fun x hx => by
    have : k' (-x) ∈ Ioi (-α) := by
      rw [← hαim']; exact mem_image_of_mem _ (neg_lt_neg hx)
    simp only [hk', neg_neg] at this
    exact neg_lt_neg_iff.1 this
  have hkβ : ∀ x : ℝ, xp < x → β < k x := fun x hx => by
    have : k x ∈ Ioi β := by rw [← hβim]; exact mem_image_of_mem _ hx
    exact this
  have hβim' : ∀ v : ℝ, β < v → ∃ x : ℝ, xp < x ∧ k x = v := fun v hv => by
    have : v ∈ k '' Ioi xp := by rw [hβim]; exact hv
    exact this
  have hout : ∀ x : ℝ, x < xm → x ∉ Icc xm xp := fun x hx h => not_le.2 hx h.1
  have hαβ : α ≤ β := by
    by_contra h
    rw [not_le] at h
    obtain ⟨v, hv1, hv2⟩ := exists_between h
    obtain ⟨x, hx, hxv⟩ := hαim v hv2
    obtain ⟨y, hy, hyv⟩ := hβim' v hv1
    have := hki x y (hout x hx) (hr1 y hy) (hxv.trans hyv.symm)
    linarith
  -- the bijection
  set W : Set ℂ := (((↑) : ℝ → ℂ) '' Icc α β)ᶜ with hWdef
  have hWreal : ∀ t : ℝ, (t : ℂ) ∈ W ↔ t ∉ Icc α β := fun t => by
    rw [hWdef, mem_compl_iff, ofReal_injective.mem_set_image]
  have hWim : ∀ w : ℂ, w.im ≠ 0 → w ∈ W := fun w hw ⟨t, _, h⟩ => hw (h ▸ ofReal_im t)
  have hbij : BijOn G Kᶜ W := by
    refine ⟨fun z hz => ?_, hinj, fun w hw => ?_⟩
    · rcases lt_trichotomy z.im 0 with him | him | him
      · exact hWim _ (hGneg z hz him).ne
      swap
      · exact hWim _ (hGpos z hz him).ne'
      have hx : z.re ∉ Icc xm xp := (hxE _).1 (by rwa [← hofre z him])
      rw [hofre z him, hGk _ hx, hWreal]
      intro h
      rcases lt_or_ge z.re xm with h1 | h1
      · exact not_le.2 (hkα _ h1) h.1
      · have h2 : xp < z.re := lt_of_not_ge fun h3 => hx ⟨h1, h3⟩
        exact not_le.2 (hkβ _ h2) h.2
    · have hup : ∀ u : ℂ, 0 < u.im → ∃ z ∈ Kᶜ, G z = u := fun u hu => by
        obtain ⟨z, hz, rfl⟩ := hg.1.2.surjOn (show u ∈ H from hu)
        exact ⟨z, hHE hz, hGup z hz.1⟩
      rcases lt_trichotomy w.im 0 with him | him | him
      · obtain ⟨z, hz, h⟩ := hup (conj w) (by simpa using him)
        exact ⟨conj z, hEc z hz, by rw [hsym z hz, h, conj_conj]⟩
      swap
      · exact hup w him
      rw [hofre w him, hWreal, mem_Icc, not_and_or, not_le, not_le] at hw
      rcases hw with h | h
      · obtain ⟨x, hx, hxv⟩ := hαim _ h
        exact ⟨x, (hxE x).2 (hout x hx), by rw [hGk x (hout x hx), hxv, ← hofre w him]⟩
      · obtain ⟨x, hx, hxv⟩ := hβim' _ h
        exact ⟨x, (hxE x).2 (hr1 x hx), by rw [hGk x (hr1 x hx), hxv, ← hofre w him]⟩
  -- the inverse map
  have hWo : IsOpen W := (isCompact_Icc.image continuous_ofReal).isClosed.isOpen_compl
  set P : ℂ → ℂ := invFunOn G Kᶜ with hP
  have hPm : ∀ w ∈ W, P w ∈ Kᶜ := fun w hw => invFunOn_mem (hbij.surjOn hw)
  have hGP : ∀ w ∈ W, G (P w) = w := fun w hw => invFunOn_eq (hbij.surjOn hw)
  have hPd : ∀ w ∈ W, DifferentiableAt ℂ P w := fun w hw => by
    have := MoT.Pf.S22_G1.differentiableAt_invFunOn hopen hGd hinj (hPm w hw)
    rwa [hGP w hw] at this
  have hWev : ∀ᶠ w in Bornology.cobounded ℂ, w ∈ W :=
    (isCompact_Icc.image continuous_ofReal).isBounded
  have hPinf : Tendsto P (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    refine tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right _ (-M) (tendsto_norm_cobounded_atTop (E := ℂ)))
    filter_upwards [hWev] with w hw
    have h1 := hGM _ (hPm w hw)
    rw [hGP w hw] at h1
    have h2 := norm_sub_norm_le w (P w)
    linarith
  have hP0 : Tendsto (fun w => P w - w) (Bornology.cobounded ℂ) (𝓝 0) := by
    have h := (hG0.comp hPinf).neg
    rw [neg_zero] at h
    refine h.congr' ?_
    filter_upwards [hWev] with w hw
    simp only [comp_apply]
    rw [hGP w hw, neg_sub]
  have hPinj : InjOn P W := fun a ha b hb h => by
    rw [← hGP a ha, ← hGP b hb, h]
  obtain ⟨a0, ha0⟩ : A.Nonempty := closure_nonempty_iff.1 hc.nonempty
  have ha00 : a0 ≠ 0 := fun h => by
    have : 0 < a0.im := hAH ha0
    simp [h] at this
  have h0K : (0 : ℂ) ∈ K := (hmem _).2 (Or.inl h0)
  have ha0K : a0 ∈ K := (hmem _).2 (Or.inl (subset_closure ha0))
  have hext : IsOpen {z : ℂ | 1 < ‖z‖} := isOpen_lt continuous_const continuous_norm
  have hαβ' : α < β := by
    refine lt_of_le_of_ne hαβ fun hEq => ?_
    set t : ℝ := ‖a0‖ / 8 with ht
    have ht0 : 0 < t := by
      have := norm_pos_iff.2 ha00
      positivity
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hin : ∀ ζ : ℂ, 1 < ‖ζ‖ → (α : ℂ) + t * ζ ∈ W := by
      rintro ζ hζ ⟨s, hs, h⟩
      rw [← hEq, Icc_self, mem_singleton_iff] at hs
      rw [hs, left_eq_add, mul_eq_zero] at h
      rcases h with h | h
      · exact htc h
      · rw [h, norm_zero] at hζ
        exact absurd hζ (by norm_num)
    set F : ℂ → ℂ := fun ζ => P (α + t * ζ) with hF
    have hFd : DifferentiableOn ℂ F {z | 1 < ‖z‖} := fun ζ hζ =>
      ((hPd _ (hin ζ hζ)).comp ζ ((differentiableAt_id.const_mul _).const_add _)).differentiableWithinAt
    have hFi : InjOn F {z | 1 < ‖z‖} := fun x hx y hy h =>
      mul_left_cancel₀ htc (add_left_cancel (hPinj (hin x hx) (hin y hy) h))
    have hFb : Tendsto (fun z => F z - t * z) (Bornology.cobounded ℂ) (𝓝 α) := by
      have hin' : Tendsto (fun ζ : ℂ => (α : ℂ) + t * ζ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun ζ => ?_) (tendsto_atTop_add_const_right _ (-‖(α : ℂ)‖)
          ((tendsto_norm_cobounded_atTop (E := ℂ)).const_mul_atTop ht0))
        have := norm_sub_norm_le ((t : ℂ) * ζ) (-(α : ℂ))
        rw [norm_neg, sub_neg_eq_add, add_comm ((t : ℂ) * ζ), norm_mul, norm_real,
          Real.norm_of_nonneg ht0.le] at this
        linarith
      have h := (hP0.comp hin').add_const (α : ℂ)
      rw [zero_add] at h
      refine h.congr fun ζ => ?_
      simp only [hF, comp_apply]
      ring
    have homit : ∀ v ∈ K, v ∉ F '' {z | 1 < ‖z‖} := fun v hv ⟨ζ, hζ, h⟩ => hPm _ (hin ζ hζ) (by
      rw [show P (α + t * ζ) = v from h]; exact hv)
    have h := MoT.Pf.S22_G1.norm_omitted_sub_le htc hFd hFi hFb (homit 0 h0K) (homit a0 ha0K)
    rw [sub_zero, norm_real, Real.norm_of_nonneg ht0.le, ht] at h
    linarith [norm_pos_iff.2 ha00]
  -- capacity and span
  set c : ℝ := (α + β) / 2 with hcdef
  set r : ℝ := (β - α) / 4 with hrdef
  have hr0 : 0 < r := by rw [hrdef]; linarith
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hseg : ∀ u : ℂ, (c : ℂ) + r * u ∈ W ↔ u ∉ ((↑) : ℝ → ℂ) '' Icc (-2) 2 := by
    intro u
    rw [hWdef, mem_compl_iff, not_iff_not]
    constructor
    · rintro ⟨s, hs, h⟩
      refine ⟨(s - c) / r, ⟨?_, ?_⟩, ?_⟩
      · rw [le_div_iff₀ hr0, hcdef, hrdef]
        linarith [hs.1]
      · rw [div_le_iff₀ hr0, hcdef, hrdef]
        linarith [hs.2]
      · push_cast
        rw [div_eq_iff hrc, h]
        ring
    · rintro ⟨s, hs, rfl⟩
      refine ⟨c + r * s, ⟨?_, ?_⟩, by push_cast; ring⟩
      · have := mul_le_mul_of_nonneg_left hs.1 hr0.le
        rw [hcdef]; rw [hrdef] at this ⊢; linarith
      · have := mul_le_mul_of_nonneg_left hs.2 hr0.le
        rw [hcdef]; rw [hrdef] at this ⊢; linarith
  set F : ℂ → ℂ := fun ζ => P (c + r * (ζ + ζ⁻¹)) with hF
  have hin : ∀ ζ : ℂ, 1 < ‖ζ‖ → (c : ℂ) + r * (ζ + ζ⁻¹) ∈ W := fun ζ hζ =>
    (hseg _).2 (joukowski_notMem hζ)
  have hFd : DifferentiableOn ℂ F {z | 1 < ‖z‖} := fun ζ hζ => by
    have hζ0 : ζ ≠ 0 := norm_pos_iff.1 (one_pos.trans hζ)
    exact ((hPd _ (hin ζ hζ)).comp ζ (((differentiableAt_id.add (differentiableAt_inv hζ0)).const_mul
      _).const_add _)).differentiableWithinAt
  have hFi : InjOn F {z | 1 < ‖z‖} := fun x hx y hy h =>
    joukowski_inj hx hy (mul_left_cancel₀ hrc (add_left_cancel (hPinj (hin x hx) (hin y hy) h)))
  have hunb : ¬ Bornology.IsBounded (H \ A) := fun h => by
    obtain ⟨R, hR⟩ := h.exists_norm_le
    have hC' : C < |R| + C + 1 := by linarith [abs_nonneg R]
    have := hR _ (hRI _ hC')
    rw [norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (hC0.trans hC'.le)] at this
    linarith [le_abs_self R]
  have hcomp : ∀ z ∈ Kᶜ, ¬ Bornology.IsBounded (connectedComponentIn Kᶜ z) := by
    intro z hz hb
    have hup : ∀ u ∈ Kᶜ, 0 < u.im → ¬ Bornology.IsBounded (connectedComponentIn Kᶜ u) := fun u hu hui h =>
      hunb (h.subset (hpath.isConnected.isPreconnected.subset_connectedComponentIn ((hEup u hui).1 hu) hHE))
    rcases lt_trichotomy z.im 0 with him | him | him
    rotate_left 2
    · exact hup z hz him hb
    · have hsub : H \ A ⊆ conj ⁻¹' connectedComponentIn Kᶜ z := by
        have hpre : IsPreconnected (conj '' (H \ A)) :=
          hpath.isConnected.isPreconnected.image _ continuous_conj.continuousOn
        have h1 := hpre.subset_connectedComponentIn (x := z) (F := Kᶜ)
          ⟨conj z, hlow z hz him, conj_conj z⟩ (by
            rintro _ ⟨u, hu, rfl⟩
            exact hEc u (hHE hu))
        exact fun u hu => h1 (mem_image_of_mem _ hu)
      obtain ⟨R, hR⟩ := hb.exists_norm_le
      exact hunb (isBounded_iff_forall_norm_le.2 ⟨R, fun u hu => by
        simpa using hR _ (hsub hu)⟩)
    · obtain ⟨e, he, -, -, -, -, -, heE⟩ := hloc z.re (hrealE z hz him)
      rw [← hofre z him] at heE
      set p : ℂ := z + (e / 2 : ℝ) * I with hp
      have hpim : 0 < p.im := by
        have : p.im = e / 2 := by simp [hp, him]
        rw [this]; positivity
      have hpb : p ∈ ball z e := by
        rw [mem_ball, dist_eq_norm, hp, add_sub_cancel_left, norm_mul, norm_I, mul_one, norm_real,
          Real.norm_of_nonneg (by positivity)]
        linarith
      have hpre : IsPreconnected (ball z e ∪ (H \ A)) :=
        (convex_ball z e).isPreconnected.union p hpb ((hEup p hpim).1 (heE hpb))
          hpath.isConnected.isPreconnected
      exact hunb (hb.subset (subset_union_right.trans
        (hpre.subset_connectedComponentIn (Or.inl (mem_ball_self he)) (union_subset heE hHE))))
  have hFim : F '' {z | 1 < ‖z‖} = {w | w ∈ Kᶜ ∧ ¬ Bornology.IsBounded (connectedComponentIn Kᶜ w)} := by
    apply Subset.antisymm
    · rintro _ ⟨ζ, hζ, rfl⟩
      exact ⟨hPm _ (hin ζ hζ), hcomp _ (hPm _ (hin ζ hζ))⟩
    · rintro z ⟨hz, -⟩
      have hGz : G z ∈ W := hbij.mapsTo hz
      have hu : (c : ℂ) + r * ((G z - c) / r) = G z := by
        rw [mul_div_cancel₀ _ hrc, add_sub_cancel]
      obtain ⟨ζ, hζ, hζu⟩ := joukowski_surj ((hseg _).1 (hu.symm ▸ hGz))
      refine ⟨ζ, hζ, ?_⟩
      simp only [hF]
      rw [hζu, hu]
      exact hinj.leftInvOn_invFunOn hz
  have hFb : Tendsto (fun z => F z - r * z) (Bornology.cobounded ℂ) (𝓝 c) := by
    have hin' : Tendsto (fun ζ : ℂ => (c : ℂ) + r * (ζ + ζ⁻¹)) (Bornology.cobounded ℂ)
        (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono' _ ?_ (tendsto_atTop_add_const_right _ (-(r + ‖(c : ℂ)‖))
        ((tendsto_norm_cobounded_atTop (E := ℂ)).const_mul_atTop hr0))
      filter_upwards [(tendsto_norm_cobounded_atTop (E := ℂ)).eventually_ge_atTop 1] with ζ hζ
      have h1 := norm_sub_norm_le ((r : ℂ) * ζ) (-((r : ℂ) * ζ⁻¹ + c))
      rw [norm_neg, sub_neg_eq_add, show (r : ℂ) * ζ + (r * ζ⁻¹ + c) = c + r * (ζ + ζ⁻¹) by ring,
        norm_mul, norm_real, Real.norm_of_nonneg hr0.le] at h1
      have h2 := norm_add_le ((r : ℂ) * ζ⁻¹) c
      rw [norm_mul, norm_real, Real.norm_of_nonneg hr0.le, norm_inv] at h2
      have h3 : r * ‖ζ‖⁻¹ ≤ r := mul_le_of_le_one_right hr0.le (inv_le_one_of_one_le₀ hζ)
      linarith
    have h := ((hP0.comp hin').add (tendsto_inv₀_cobounded.const_mul (r : ℂ))).add_const (c : ℂ)
    rw [mul_zero, add_zero, zero_add] at h
    refine h.congr fun ζ => ?_
    simp only [hF, comp_apply]
    ring
  have hcap := MoT.Pf.S22_G1.exterior_cap_diam (A := K) (Metric.isCompact_of_isClosed_isBounded hKcl hKb)
    ⟨⟨0, h0K⟩, hKc⟩ ⟨0, h0K, a0, ha0K, ha00.symm⟩ hFd hFi hFim hFb
  obtain ⟨hcap1, hcap2, hcap3⟩ := hcap
  rw [norm_real, Real.norm_of_nonneg hr0.le] at hcap1 hcap2
  set d := Metric.diam A with hddef
  have hdcl : ∀ z ∈ closure A, ‖z‖ ≤ d := fun z hz => by
    rw [hddef, ← Metric.diam_closure, ← dist_zero_right]
    exact dist_le_diam_of_mem hA.2.1.closure hz h0
  have hKd : ∀ z ∈ K, ‖z‖ ≤ d := fun z hz => by
    rcases (hmem z).1 hz with h | h
    · exact hdcl z h
    · simpa using hdcl _ h
  have hd0 : 0 < d := (norm_pos_iff.2 ha00).trans_le (hdcl _ (subset_closure ha0))
  have hdK : d ≤ Metric.diam K := Metric.diam_mono (fun z hz => (hmem z).2 (Or.inl (subset_closure hz))) hKb
  have hKd2 : Metric.diam K ≤ 2 * d := by
    refine diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    have := dist_le_norm_add_norm x y
    linarith [hKd x hx, hKd y hy]
  have hc0 : ‖(c : ℂ)‖ ≤ 2 * r := by
    have := hcap3 0 h0K
    rwa [sub_zero, norm_real r, Real.norm_of_nonneg hr0.le] at this
  rw [norm_real, Real.norm_eq_abs, abs_le] at hc0
  have hα0 : α ≤ 0 := by
    have := hc0.2
    rw [hcdef, hrdef] at this
    linarith
  have hβ0 : 0 ≤ β := by
    have := hc0.1
    rw [hcdef, hrdef] at this
    linarith
  refine ⟨α, β, G, hα0, hβ0, by rw [hrdef] at hcap2; linarith, by rw [hrdef] at hcap1; linarith,
    fun z hz => hGup z hz.1, hGd, hbij, hsym, fun x hx => ?_, fun z hz => ?_⟩
  · have hxT : x ∉ T := hx
    have hxI : x ∉ Icc xm xp := fun h => hxT (hgap x h)
    refine ⟨by rw [hGk x hxI, ofReal_im], fun h => ?_, fun h => ?_⟩
    · exact hkβ x (lt_of_not_ge fun h' => hxI ⟨hxm0.trans h.le, h'⟩)
    · exact hkα x (lt_of_not_ge fun h' => hxI ⟨h', h.le.trans hxp0⟩)
  · have hdc : (d : ℂ) ≠ 0 := by exact_mod_cast hd0.ne'
    set F2 : ℂ → ℂ := fun ζ => G (d * ζ) / d with hF2
    have hnd : ∀ ζ : ℂ, ‖(d : ℂ) * ζ‖ = d * ‖ζ‖ := fun ζ => by
      rw [norm_mul, norm_real, Real.norm_of_nonneg hd0.le]
    have hE2 : ∀ ζ : ℂ, 1 < ‖ζ‖ → (d : ℂ) * ζ ∈ Kᶜ := fun ζ hζ h => by
      have h1 := hKd _ h
      rw [hnd] at h1
      nlinarith [mul_lt_mul_of_pos_left hζ hd0]
    have hF2d : ∀ ζ : ℂ, 1 < ‖ζ‖ → HasDerivAt F2 (deriv G (d * ζ)) ζ := fun ζ hζ => by
      have h1 := ((hGd.differentiableAt (hopen.mem_nhds (hE2 ζ hζ))).hasDerivAt.comp ζ
        ((hasDerivAt_id ζ).const_mul (d : ℂ))).div_const (d : ℂ)
      rwa [mul_one, mul_div_cancel_right₀ _ hdc] at h1
    have hF2i : InjOn F2 {z | 1 < ‖z‖} := fun x hx y hy h =>
      mul_left_cancel₀ hdc (hinj (hE2 x hx) (hE2 y hy) ((div_left_inj' hdc).1 h))
    have hF2b : Tendsto (fun z => F2 z - 1 * z) (Bornology.cobounded ℂ) (𝓝 0) := by
      have hin' : Tendsto (fun ζ : ℂ => (d : ℂ) * ζ) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
        rw [← tendsto_norm_atTop_iff_cobounded]
        simp only [hnd]
        exact (tendsto_norm_cobounded_atTop (E := ℂ)).const_mul_atTop hd0
      have h := (hG0.comp hin').div_const (d : ℂ)
      rw [zero_div] at h
      refine h.congr fun ζ => ?_
      simp only [hF2, comp_apply]
      field_simp
    have hz2 : 2 ≤ ‖z / d‖ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hd0.le, le_div_iff₀ hd0]
      exact hz
    have htail := MoT.Pf.S22_G1.exterior_tail one_ne_zero
      (fun ζ hζ => (hF2d ζ hζ).differentiableAt.differentiableWithinAt) hF2i hF2b hz2
    have hdz : (d : ℂ) * (z / d) = z := mul_div_cancel₀ _ hdc
    have h1 : F2 (z / d) - 1 * (z / d) - 0 = (G z - z) / d := by
      simp only [hF2, hdz]
      ring
    rw [h1, (hF2d _ (one_lt_two.trans_le hz2)).deriv, hdz, norm_one, norm_div, norm_div, norm_real,
      Real.norm_of_nonneg hd0.le] at htail
    have hz0 : 0 < ‖z‖ := (mul_pos two_pos hd0).trans_le hz
    refine ⟨?_, htail.2.trans_eq (by field_simp)⟩
    have := (div_le_iff₀ hd0).1 htail.1
    exact this.trans_eq (by field_simp)

end MoT.Pf.S22_G1h
