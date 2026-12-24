import MoT.Pf.S17_N17_3
import MoT.Anc_3_2
import MoT.Anc_3_text2
import InteractingSLE.Spec.ZhanGT4.DualGirsanovQ
import InteractingSLE.Spec.ZhanGT4.A1RefCDProduct
import BrownianMotion.StochasticIntegral.DoobLp

/-!
# 23.C3, large windows, from the disk property 23.1 (`HolderDisk`)

`P(diam η[-T,T] ≥ R) ≤ C R^(-c)`. A large diameter forces a crossing of the annulus `R/8 ≤ |z| ≤ R/4`, hence (23.1) a disk of
radius `R^(1-ε)/32` inside the window, hence a disk of a net of `R^(2ε)` many whose quantum area is at most `2T`. Outside
a Gaussian tail event for the radial Brownian motion the cone's area there is at least `R^(-γd/2-γ²)` times the lateral
area, and the lateral area has a first negative moment (Section 3), moved to scale `R` by dilation invariance.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.Pf.S23_C3

open MoT MoT.Sfc MoT.Anc MoT.Pf.S17_N17_3b

/-- Statement 23.1 (node 23.P7) in the form used here: at every dyadic scale there is a Borel constant of the contour, with a
first moment bounded uniformly in the scale, such that every piece in `B(0, 2·2^m)` contains a disk. -/
def HolderDisk (γ : ℝ) : Prop :=
  ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ m : ℤ, ∃ Cm : Contour → ℝ, Measurable Cm ∧ (∀ c, 1 ≤ Cm c) ∧
    ∫⁻ c, ENNReal.ofReal (Cm c) ∂curveLaw γ ≤ M ∧
    ∀ᵐ c ∂curveLaw γ, ∀ σ τ : ℝ, σ < τ → c.η '' Icc σ τ ⊆ closedBall 0 (2 * (2 : ℝ) ^ m) →
      0 < diam (c.η '' Icc σ τ) →
        ∃ w : ℂ, ball w ((2 : ℝ) ^ m * (diam (c.η '' Icc σ τ) / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) / Cm c) ⊆ c.η '' Icc σ τ

/-! ## The Brownian tail -/

theorem bm_low {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    wiener {b | ∃ t : ℝ≥0, (t : ℝ) ≤ n ∧ b t ≤ -a} ≤ ENNReal.ofReal (Real.exp (-(a ^ 2 / (8 * n)))) := by
  have hB : IsBrownianReal (fun t (b : HalfPath) => b t) wiener := isWiener_wiener
  have hm : ∀ t : ℝ≥0, Measurable fun b : HalfPath => b t := fun t =>
    (continuous_eval_const t).measurable
  have F := InteractingSLE.ZhanGT4.A1RefCD.isFilteredBrownianReal_natural hB hm
  set 𝓕 := Filtration.natural (fun t (b : HalfPath) => b t) (fun t => (hm t).stronglyMeasurable)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set θ : ℝ := a / (2 * n) with hθ
  have hθ0 : 0 < θ := div_pos ha (by linarith)
  set M := InteractingSLE.ZhanGT4.wald (-θ) (fun t (b : HalfPath) => b t) with hMdef
  have hM : Martingale M 𝓕 wiener := InteractingSLE.ZhanGT4.martingale_wald F (-θ)
  let 𝓖 : Filtration ℚ≥0 (inferInstance : MeasurableSpace HalfPath) :=
    { seq := fun q => 𝓕 (q : ℝ≥0)
      mono' := fun i j h => 𝓕.mono (by exact_mod_cast h)
      le' := fun q => 𝓕.le _ }
  have hN : Martingale (fun q : ℚ≥0 => M q) 𝓖 wiener :=
    ⟨fun q => hM.stronglyAdapted q, fun i j h => hM.condExp_ae_eq (by exact_mod_cast h)⟩
  have hpos : (0 : ℚ≥0 → HalfPath → ℝ) ≤ fun q : ℚ≥0 => M q := fun q b => (Real.exp_pos _).le
  have hnq : (((n : ℚ≥0)) : ℝ≥0) = (n : ℝ≥0) := by simp
  have hint : ∫ b, M (n : ℝ≥0) b ∂wiener = 1 := by
    have h1 : ∫ b, M (n : ℝ≥0) b ∂wiener = ∫ b, M 0 b ∂wiener := by
      rw [← integral_condExp (𝓕.le 0) (f := M (n : ℝ≥0))]
      exact integral_congr_ae (hM.condExp_ae_eq zero_le)
    have h2 : (fun b => M 0 b) =ᵐ[wiener] fun _ => (1 : ℝ) := by
      filter_upwards [wiener_zero] with b hb
      simp [hMdef, InteractingSLE.ZhanGT4.wald, hb]
    rw [h1, integral_congr_ae h2]
    simp
  set lam : ℝ≥0 := ⟨Real.exp (a ^ 2 / (8 * n)), (Real.exp_pos _).le⟩ with hlam
  set S : Set HalfPath := {b | (lam : ℝ) ≤ ⨆ i : Set.Iic (n : ℚ≥0), M (i : ℚ≥0) b} with hS
  have hsub : {b : HalfPath | ∃ t : ℝ≥0, (t : ℝ) ≤ n ∧ b t ≤ -a} ⊆ S := by
    rintro b ⟨t, ht, hbt⟩
    have htn : t ≤ (n : ℝ≥0) := by exact_mod_cast ht
    have hopen : IsOpen ({s : ℝ≥0 | b s < -(a / 2)} ∩ Iio (n : ℝ≥0)) :=
      (isOpen_lt b.continuous continuous_const).inter isOpen_Iio
    have hne : ({s : ℝ≥0 | b s < -(a / 2)} ∩ Iio (n : ℝ≥0)).Nonempty := by
      have h1 : b t < -(a / 2) := by linarith
      rcases htn.lt_or_eq with h | h
      · exact ⟨t, h1, h⟩
      · have hU : IsOpen {s : ℝ≥0 | b s < -(a / 2)} := isOpen_lt b.continuous continuous_const
        have hmem : t ∈ closure (Iio (n : ℝ≥0)) := by
          rw [closure_Iio' (a := (n : ℝ≥0)) ⟨0, show (0 : ℝ≥0) < (n : ℝ≥0) from Nat.cast_pos.2 hn⟩]
          exact htn
        exact mem_closure_iff.1 hmem _ hU h1
    have hd : DenseRange (fun q : ℚ≥0 => (q : ℝ≥0)) := by
      refine dense_of_exists_between fun x y hxy => ?_
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (x : ℝ) < y by exact_mod_cast hxy)
      have hq0 : (0 : ℚ) ≤ q := by
        have : (0 : ℝ) ≤ q := x.2.trans hq1.le
        exact_mod_cast this
      lift q to ℚ≥0 using hq0
      exact ⟨(q : ℝ≥0), ⟨q, rfl⟩, by exact_mod_cast hq1, by exact_mod_cast hq2⟩
    obtain ⟨q, hq1, hq2⟩ := hd.exists_mem_open hopen hne
    have hqn : q ≤ (n : ℚ≥0) := by
      have h : (q : ℝ≥0) < ((n : ℚ≥0) : ℝ≥0) := by rw [hnq]; exact hq2
      exact (NNRat.cast_lt.1 h).le
    have hbdd : BddAbove (range fun i : Set.Iic (n : ℚ≥0) => M (i : ℚ≥0) b) := by
      have hc : Continuous fun s : ℝ≥0 => M s b := by
        rw [hMdef]
        unfold InteractingSLE.ZhanGT4.wald
        exact Real.continuous_exp.comp ((continuous_const.mul b.continuous).sub (by fun_prop))
      refine (isCompact_Icc.image hc : IsCompact ((fun s => M s b) '' Icc 0 (n : ℝ≥0))).bddAbove.mono ?_
      rintro _ ⟨i, rfl⟩
      refine ⟨((i : ℚ≥0) : ℝ≥0), ⟨zero_le, ?_⟩, rfl⟩
      rw [← hnq]
      exact NNRat.cast_le.2 i.2
    show (lam : ℝ) ≤ ⨆ i : Set.Iic (n : ℚ≥0), M (i : ℚ≥0) b
    refine le_trans ?_ (le_ciSup hbdd ⟨q, hqn⟩)
    show Real.exp (a ^ 2 / (8 * n)) ≤ Real.exp (-θ * b (q : ℝ≥0) - (-θ) ^ 2 * ((q : ℝ≥0) : ℝ) / 2)
    refine Real.exp_le_exp.2 ?_
    have h1 : b (q : ℝ≥0) < -(a / 2) := hq1
    have h2 : ((q : ℝ≥0) : ℝ) ≤ n := by exact_mod_cast (mem_Iio.1 hq2).le
    have h3 : a ^ 2 / (8 * n) = θ * (a / 2) - θ ^ 2 * n / 2 := by
      rw [hθ]
      field_simp
      ring
    have h4 : θ * (a / 2) ≤ -θ * b (q : ℝ≥0) := by nlinarith
    have h5 : θ ^ 2 * ((q : ℝ≥0) : ℝ) ≤ θ ^ 2 * n := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    rw [h3, neg_sq]
    linarith
  have hdoob := maximal_ineq_countable hN.submartingale hpos lam (n : ℚ≥0)
  have h2 : lam • wiener.real S ≤ 1 := by
    refine hdoob.trans ?_
    refine (setIntegral_le_integral (hN.integrable _) (Eventually.of_forall fun b => hpos _ b)).trans_eq ?_
    rw [hnq]
    exact hint
  have h3 : wiener.real S ≤ Real.exp (-(a ^ 2 / (8 * n))) := by
    have h4 : Real.exp (a ^ 2 / (8 * n)) * wiener.real S ≤ 1 := h2
    rw [Real.exp_neg, ← one_div, le_div_iff₀' (Real.exp_pos _)]
    exact h4
  refine (measure_mono hsub).trans ?_
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h3

/-! ## The crossing of an annulus -/

theorem cross_pos {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 0) {s r₁ r₂ : ℝ} (hs : 0 ≤ s) (h1 : 0 < r₁)
    (h12 : r₁ < r₂) (h2 : r₂ ≤ ‖f s‖) :
    ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ s ∧ (∀ t ∈ Icc a b, r₁ ≤ ‖f t‖ ∧ ‖f t‖ ≤ r₂) ∧ ‖f a‖ = r₁ ∧ ‖f b‖ = r₂ := by
  have hg : Continuous fun t => ‖f t‖ := hf.norm
  set B := Icc 0 s ∩ {t | r₂ ≤ ‖f t‖} with hB
  have hBc : IsCompact B := isCompact_Icc.inter_right (isClosed_le continuous_const hg)
  have hBne : B.Nonempty := ⟨s, ⟨hs, le_rfl⟩, h2⟩
  set b := sInf B with hb
  have hbB : b ∈ B := hBc.sInf_mem hBne
  have hbmin : ∀ t ∈ Icc 0 s, r₂ ≤ ‖f t‖ → b ≤ t := fun t ht h => csInf_le hBc.bddBelow ⟨ht, h⟩
  set A := Icc 0 b ∩ {t | ‖f t‖ ≤ r₁} with hA
  have hAc : IsCompact A := isCompact_Icc.inter_right (isClosed_le hg continuous_const)
  have hAne : A.Nonempty := ⟨0, ⟨le_rfl, hbB.1.1⟩, by simp [h0, h1.le]⟩
  set a := sSup A with ha
  have haA : a ∈ A := hAc.sSup_mem hAne
  have hamax : ∀ t ∈ Icc 0 b, ‖f t‖ ≤ r₁ → t ≤ a := fun t ht h => le_csSup hAc.bddAbove ⟨ht, h⟩
  have hab : a < b := by
    refine lt_of_le_of_ne haA.1.2 fun h => ?_
    have h3 : ‖f b‖ ≤ r₁ := h ▸ haA.2
    exact absurd (hbB.2.trans h3) (not_le.2 h12)
  have hfa : ‖f a‖ = r₁ := by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hab.le hg.continuousOn
      (show r₁ ∈ Icc ‖f a‖ ‖f b‖ from ⟨haA.2, h12.le.trans hbB.2⟩)
    have hta : t = a := le_antisymm (hamax t ⟨haA.1.1.trans ht.1, ht.2⟩ hte.le) ht.1
    rw [← hta]
    exact hte
  have hfb : ‖f b‖ = r₂ := by
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc hab.le hg.continuousOn
      (show r₂ ∈ Icc ‖f a‖ ‖f b‖ from ⟨haA.2.trans h12.le, hbB.2⟩)
    have htb : t = b :=
      le_antisymm ht.2 (hbmin t ⟨haA.1.1.trans ht.1, ht.2.trans hbB.1.2⟩ hte.ge)
    rw [← htb]
    exact hte
  refine ⟨a, b, haA.1.1, hab, hbB.1.2, fun t ht => ⟨?_, ?_⟩, hfa, hfb⟩
  · by_contra h
    have h3 := hamax t ⟨haA.1.1.trans ht.1, ht.2⟩ (not_le.1 h).le
    have hta : t = a := le_antisymm h3 ht.1
    rw [hta, hfa] at h
    exact h le_rfl
  · by_contra h
    have h3 := hbmin t ⟨haA.1.1.trans ht.1, ht.2.trans hbB.1.2⟩ (not_le.1 h).le
    have htb : t = b := le_antisymm ht.2 h3
    rw [htb, hfb] at h
    exact h le_rfl

/-- A continuous curve from `0` whose window has diameter `≥ R` crosses `R/8 ≤ |z| ≤ R/4` within the window. -/
theorem cross {f : ℝ → ℂ} (hf : Continuous f) (h0 : f 0 = 0) {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    (hd : R ≤ diam (f '' Icc (-T) T)) :
    ∃ a b, a < b ∧ Icc a b ⊆ Icc (-T) T ∧ (∀ t ∈ Icc a b, R / 8 ≤ ‖f t‖ ∧ ‖f t‖ ≤ R / 4) ∧
      R / 8 ≤ diam (f '' Icc a b) := by
  have hex : ∃ s ∈ Icc (-T) T, R / 3 ≤ ‖f s‖ := by
    by_contra h
    push Not at h
    have : diam (f '' Icc (-T) T) ≤ 2 * (R / 3) := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩
      calc dist (f s) (f t) ≤ ‖f s‖ + ‖f t‖ := by
            rw [dist_eq_norm]
            exact norm_sub_le _ _
        _ ≤ 2 * (R / 3) := by linarith [(h s hs).le, (h t ht).le]
    linarith
  obtain ⟨s, hs, hfs⟩ := hex
  have key : ∀ g : ℝ → ℂ, Continuous g → g 0 = 0 → ∀ s : ℝ, 0 ≤ s → R / 3 ≤ ‖g s‖ →
      ∃ a b, 0 ≤ a ∧ a < b ∧ b ≤ s ∧ (∀ t ∈ Icc a b, R / 8 ≤ ‖g t‖ ∧ ‖g t‖ ≤ R / 4) ∧
        R / 8 ≤ diam (g '' Icc a b) := by
    intro g hg hg0 s hs0 hgs
    obtain ⟨a, b, ha, hab, hbs, hmem, hga, hgb⟩ := cross_pos hg hg0 (s := s) (r₁ := R / 8) (r₂ := R / 4) hs0
      (by positivity) (by linarith) (by linarith)
    refine ⟨a, b, ha, hab, hbs, hmem, ?_⟩
    have h1 : dist (g b) (g a) ≤ diam (g '' Icc a b) :=
      dist_le_diam_of_mem (isCompact_Icc.image hg).isBounded ⟨b, right_mem_Icc.2 hab.le, rfl⟩
        ⟨a, left_mem_Icc.2 hab.le, rfl⟩
    have h2 : ‖g b‖ - ‖g a‖ ≤ dist (g b) (g a) := by
      rw [dist_eq_norm]
      exact norm_sub_norm_le _ _
    linarith
  rcases le_total 0 s with hs0 | hs0
  · obtain ⟨a, b, ha, hab, hbs, hmem, hdm⟩ := key f hf h0 s hs0 hfs
    exact ⟨a, b, hab, Icc_subset_Icc (by linarith) (hbs.trans hs.2), hmem, hdm⟩
  · obtain ⟨a, b, ha, hab, hbs, hmem, hdm⟩ := key (fun t => f (-t)) (hf.comp continuous_neg) (by simpa using h0)
      (-s) (by linarith) (by simpa using hfs)
    have himg : (fun t => f (-t)) '' Icc a b = f '' Icc (-b) (-a) := by
      rw [← image_neg_Icc, image_image]
    refine ⟨-b, -a, neg_lt_neg hab, Icc_subset_Icc (by linarith [hs.1]) (by linarith), fun t ht => ?_,
      himg ▸ hdm⟩
    have := hmem (-t) ⟨le_neg_of_le_neg ht.2, neg_le.1 ht.1⟩
    simpa using this

/-! ## The net -/

/-- The lattice point of mesh `ρ` with the integer coordinates `p`. -/
def node (ρ : ℝ) (p : ℤ × ℤ) : ℂ := (ρ : ℂ) * ⟨(p.1 : ℝ), (p.2 : ℝ)⟩

theorem near_node {ρ : ℝ} (hρ : 0 < ρ) (w : ℂ) {K : ℝ} (hK : ‖w‖ / ρ + 1 ≤ K) :
    ∃ p : ℤ × ℤ, ‖node ρ p - w‖ ≤ ρ ∧ |(p.1 : ℝ)| ≤ K ∧ |(p.2 : ℝ)| ≤ K := by
  set p : ℤ × ℤ := (round (w.re / ρ), round (w.im / ρ))
  have h1 : |w.re / ρ - p.1| ≤ 1 / 2 := abs_sub_round _
  have h2 : |w.im / ρ - p.2| ≤ 1 / 2 := abs_sub_round _
  have hb : ∀ (x : ℝ) (k : ℤ), |x| ≤ ‖w‖ → |x / ρ - k| ≤ 1 / 2 → |(k : ℝ)| ≤ K := by
    intro x k hx h
    have h3 : |(k : ℝ)| ≤ |x / ρ| + |x / ρ - k| := by
      have := abs_sub_abs_le_abs_sub (k : ℝ) (x / ρ)
      rw [abs_sub_comm] at this
      linarith
    have h4 : |x / ρ| ≤ ‖w‖ / ρ := by
      rw [abs_div, abs_of_pos hρ]
      gcongr
    linarith
  refine ⟨p, ?_, hb _ _ (Complex.abs_re_le_norm w) h1, hb _ _ (Complex.abs_im_le_norm w) h2⟩
  have h3 : ∀ (x : ℝ) (k : ℤ), |x / ρ - k| ≤ 1 / 2 → |ρ * k - x| ≤ ρ / 2 := by
    intro x k h
    have e : ρ * k - x = -(ρ * (x / ρ - k)) := by
      field_simp
      ring
    rw [e, abs_neg, abs_mul, abs_of_pos hρ]
    calc ρ * |x / ρ - k| ≤ ρ * (1 / 2) := mul_le_mul_of_nonneg_left h hρ.le
      _ = ρ / 2 := by ring
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have e1 : (node ρ p - w).re = ρ * p.1 - w.re := by simp [node]
  have e2 : (node ρ p - w).im = ρ * p.2 - w.im := by simp [node]
  rw [e1, e2]
  linarith [h3 _ _ h1, h3 _ _ h2]

end MoT.Pf.S23_C3
