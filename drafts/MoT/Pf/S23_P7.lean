import MoT.Pf.S23_P7a
import MoT.Pf.S23_P4
import MoT.Pf.S23_P5b

/-!
# Packing: a disk in every interval image of the contour (node P7 of Section 23, Statement 23.1)

The constant is read from the contour: it is `2 ^ (N + 3)` where `N` is the first dyadic scale after which no interval
between rational times is thin. The tail of `N` is bounded by the local tests (P3), their smallness (P4), their
near independence on disjoint disks (P5b) and the paths of squares (P6).
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric TopologicalSpace
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N29_11Fin (sd_r)
open IGBlueprint.Lib.N32_2Fin (reduce_law)
open MoT.Sfc (ThinPiece)
open MoT.Pf.S23_P1 (zoom zoom_law planeContour_zoom)
open MoT.Pf.S23_P3a MoT.Pf.S23_P3b MoT.Pf.S23_P3c
open MoT.Pf.S23_P6 (centre square Adjacent NoDisk)
open scoped ENNReal Real

namespace MoT.Pf.S23_P7

/-! ## The probability of a bad scale -/

/-- The length of the tested paths at scale `j`. -/
def len (n0 j : ℕ) : ℕ := ⌈δ⁻¹ ^ j / 2 ^ (n0 + 2)⌉₊

lemma bad_scale (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (T : ℚ → Set (ModField (ballWin 0 4) (period (γ ^ 2))))
    (hTm : ∀ β, 0 < β → MeasurableSet (T β))
    (hT : ∀ β : ℚ, 0 < β → ∀ᵐ H ∂wpField (period (γ ^ 2)),
      (H.part (ballWin 0 4) ∈ T β ↔ ThinPiece (planeContour (γ ^ 2) H) β))
    (C₁ ζ : ℝ) (n0 : ℕ)
    (hsep : ∀ (m : ℕ) (z : Fin m → ℂ) (s : ℝ), 0 < s →
      Pairwise (fun i j => Disjoint (Metric.ball (z i) (6 * s)) (Metric.ball (z j) (6 * s))) →
      ∀ S : Set (ModField (ballWin 0 4) (period (γ ^ 2))), MeasurableSet S →
        wpField (period (γ ^ 2))
            {H | ∀ j, (H.inChart ⊤ (fun w => z j + (s : ℂ) * w) (fun _ => 0)).part (ballWin 0 4) ∈ S} ≤
          (ENNReal.ofReal C₁ * gffLaw (ballWin 0 6) (fun _ => 0)
              {D | reduceField (period (γ ^ 2)) (restrictField (ballWin 0 4) D) ∈ S} ^ ζ) ^ m)
    (hsmall : ENNReal.ofReal C₁ * gffLaw (ballWin 0 6) (fun _ => 0)
        {D | reduceField (period (γ ^ 2)) (restrictField (ballWin 0 4) D) ∈ T ((2 : ℚ)⁻¹ ^ n0)} ^ ζ ≤
      (18 : ℝ≥0∞)⁻¹ ^ 169)
    (j : ℕ) (hj : 5 * (n0 + 3) + 1 ≤ j) :
    wpField (period (γ ^ 2)) {H | Bd (planeContour (γ ^ 2) H) j} ≤
      ((2 : ℝ≥0∞) ^ (j + 4)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ len n0 j := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  set β0 : ℚ := (2 : ℚ)⁻¹ ^ n0 with hβ0
  have β0pos : 0 < β0 := by positivity
  set m : ℤ := (n0 : ℤ) + 1 - j with hm
  set s : ℝ := (2 : ℝ) ^ m with hs
  have spos : 0 < s := by positivity
  set a : ℝ := (2 : ℝ)⁻¹ ^ j with ha
  set Δ : ℝ := δ ^ (4 * j) with hΔ
  set N : ℕ := len n0 j with hN
  have sval : s = 2 ^ (n0 + 1) * a := by
    rw [hs, hm, ha, zpow_sub₀ (two_ne_zero), inv_pow, ← div_eq_mul_inv]
    norm_cast
  have adelta : a = δ ^ (5 * j) := by rw [ha, pow_mul, δ_five]
  have h4s : 4 * s < Δ := by
    obtain ⟨e, he⟩ : ∃ e, j = 5 * (n0 + 3) + (e + 1) := ⟨j - 5 * (n0 + 3) - 1, by omega⟩
    have h1 : 4 * s = Δ * δ ^ (e + 1) := by
      have h2 : δ ^ j = (2 : ℝ)⁻¹ ^ (n0 + 3) * δ ^ (e + 1) := by
        conv_lhs => rw [he]
        rw [pow_add, pow_mul, δ_five]
      have h3 : δ ^ (5 * j) = δ ^ (4 * j) * δ ^ j := by
        rw [← pow_add]
        congr 1
        omega
      have h4 : (4 : ℝ) * 2 ^ (n0 + 1) * (2 : ℝ)⁻¹ ^ (n0 + 3) = 1 := by
        rw [show (4 : ℝ) * 2 ^ (n0 + 1) = 2 ^ (n0 + 3) by ring, ← mul_pow]
        norm_num
      rw [sval, adelta, h3, h2, hΔ]
      linear_combination (δ ^ (4 * j) * δ ^ (e + 1)) * h4
    rw [h1]
    exact mul_lt_of_lt_one_right (pow_pos δ_pos _) (pow_lt_one₀ δ_pos.le δ_lt (by omega))
  have hΔs : Δ / (2 * s) = δ⁻¹ ^ j / 2 ^ (n0 + 2) := by
    have h3 : δ ^ (5 * j) = δ ^ (4 * j) * δ ^ j := by
      rw [← pow_add]
      congr 1
      omega
    have hd4 : δ ^ (4 * j) ≠ 0 := (pow_pos δ_pos _).ne'
    have hdj : δ ^ j ≠ 0 := (pow_pos δ_pos _).ne'
    rw [sval, adelta, h3, hΔ, inv_pow]
    field_simp
    ring
  have Npos : 0 < N := Nat.ceil_pos.2 (div_pos (pow_pos (inv_pos.2 δ_pos) _) (by positivity))
  set E : (ℤ × ℤ) × (Fin N → ℤ × ℤ) → Set (WPField (period (γ ^ 2))) := fun x =>
    {H | ∀ i : Fin N, (zoom (γ ^ 2) (MoT.Sfc.ratPoint (cp m (path x.1 x.2 i))) m H).part (ballWin 0 4) ∈ T β0} with hE
  set K : ℕ := 2 ^ (j + 2) with hK
  classical
  set I : Finset ((ℤ × ℤ) × (Fin N → ℤ × ℤ)) :=
    (starts K ×ˢ Fintype.piFinset fun _ : Fin N => off).filter
      (fun x => Function.Injective fun i : Fin N => path x.1 x.2 i) with hI
  -- every bad field passes the tests of some path
  have hK2 : 2 / s + 1 ≤ (K : ℝ) := by
    have h1 : 2 / s ≤ 2 ^ j := by
      have : a * 2 ^ j = 1 := by
        rw [ha, ← mul_pow]
        norm_num
      rw [div_le_iff₀ spos, sval, show (2 : ℝ) ^ j * (2 ^ (n0 + 1) * a) = 2 ^ (n0 + 1) * (a * 2 ^ j) by ring,
        this, mul_one]
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (n0 + 1) := pow_le_pow_right₀ one_le_two (by omega)
    have h2 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
    rw [hK]
    push_cast
    rw [pow_add]
    linarith
  have hcover : ∀ᵐ H ∂wpField (period (γ ^ 2)), Bd (planeContour (γ ^ 2) H) j → H ∈ ⋃ x ∈ I, E x := by
    have hzoomed : ∀ᵐ H ∂wpField (period (γ ^ 2)), ∀ z : ℚ × ℚ,
        planeContour (γ ^ 2) (zoom (γ ^ 2) (MoT.Sfc.ratPoint z) m H) =
          MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ m)⁻¹
              (MoT.Sfc.reroot (planeContour (γ ^ 2) H) ((planeContour (γ ^ 2) H).through (MoT.Sfc.ratPoint z))))
            (fun t => (4 : ℝ) ^ m * t) ∧
        ((zoom (γ ^ 2) (MoT.Sfc.ratPoint z) m H).part (ballWin 0 4) ∈ T β0 ↔
          ThinPiece (planeContour (γ ^ 2) (zoom (γ ^ 2) (MoT.Sfc.ratPoint z) m H)) β0) := by
      refine ae_all_iff.2 fun z => (planeContour_zoom hγ (MoT.Sfc.ratPoint z) m).and ?_
      have h1 := zoom_law hγ (MoT.Sfc.ratPoint z) m
      have h2 := hT β0 β0pos
      refine ae_of_ae_map (p := fun H => H.part (ballWin 0 4) ∈ T β0 ↔ ThinPiece (planeContour (γ ^ 2) H) β0) h1.1 ?_
      rw [h1.2]
      exact h2
    filter_upwards [marks hk, hzoomed] with H ⟨hcont, hM, hdense⟩ hz hbad
    set c := planeContour (γ ^ 2) H with hc
    obtain ⟨u, t, hut, hbox, ⟨x, x', hx1, hx2, hx'1, hx'2, hxx⟩, hnd⟩ := hbad
    have hutR : (u : ℝ) < t := by exact_mod_cast hut
    have hcl : IsClosed (c.η '' Icc (u : ℝ) t) := (isCompact_Icc.image hcont).isClosed
    have hB : c.η '' Icc (u : ℝ) t ⊆ closedBall 0 2 := by
      rintro _ ⟨v, hv, rfl⟩
      have h1 : v ∈ {y | ‖c.η y‖ ≤ 2} :=
        on_Icc hutR (isClosed_le hcont.norm continuous_const) hbox hv
      rwa [mem_closedBall, dist_zero_right]
    have hd : Δ ≤ diam (c.η '' Icc (u : ℝ) t) :=
      hxx.le.trans (dist_le_diam_of_mem (isCompact_Icc.image hcont).isBounded
        (mem_image_of_mem _ ⟨hx1.le, hx2.le⟩) (mem_image_of_mem _ ⟨hx'1.le, hx'2.le⟩))
    have hno : NoDisk (c.η '' Icc (u : ℝ) t) (2 * a) := by
      intro w hw
      obtain ⟨p, hp⟩ := MoT.Pf.S23_P3c.dense_ratPoint.exists_dist_lt w (show 0 < a by positivity)
      obtain ⟨v, hv, hn⟩ := hnd p
      refine (MoT.Pf.S23_P3c.notMem_iff_rat hcont hutR _).2 hn (hw ?_)
      rw [mem_ball]
      calc dist (MoT.Sfc.ratPoint v) w ≤ dist (MoT.Sfc.ratPoint v) (MoT.Sfc.ratPoint p) + dist (MoT.Sfc.ratPoint p) w := dist_triangle _ _ _
        _ < a + a := by
          rw [dist_comm (MoT.Sfc.ratPoint v), dist_comm (MoT.Sfc.ratPoint p) w]
          exact add_lt_add hv hp
        _ = 2 * a := by ring
    obtain ⟨n, q, hn, hinj, hmeet, hadj, hpiece⟩ := MoT.Pf.S23_P6.P6_crossing c.η hcont s (2 * a) Δ u t spos hutR
      h4s hB hd hno (range fun p => c.through (MoT.Sfc.ratPoint p)) hdense
    have hNn : N ≤ n := by
      rw [hN]
      exact Nat.ceil_le.2 (hΔs ▸ hn)
    set q0 : ℤ × ℤ := q ⟨0, Npos.trans_le hNn⟩ with hq0
    set st : Fin N → ℤ × ℤ := fun k =>
      if h : (k : ℕ) + 1 < N then q ⟨k + 1, h.trans_le hNn⟩ - q ⟨k, k.2.trans_le hNn⟩ else 0 with hst
    have hpath : ∀ i (hi : i < N), path q0 st i = q ⟨i, hi.trans_le hNn⟩ := by
      intro i
      induction i with
      | zero =>
        intro _
        simp [path, hq0]
      | succ i ih =>
        intro hi
        have hi' : i < N := by omega
        have h1 := ih hi'
        unfold path at h1 ⊢
        rw [Finset.sum_range_succ, ← add_assoc, h1, dif_pos hi']
        simp only [hst, dif_pos hi]
        abel
    have hxI : (q0, st) ∈ I := by
      rw [hI, Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨mem_starts spos hK2 (hmeet _), Fintype.mem_piFinset.2 fun k => ?_⟩, fun i i' h => ?_⟩
      · simp only [hst]
        split
        · next h =>
          have h1 := hadj ⟨k, k.2.trans_le hNn⟩ ⟨k + 1, h.trans_le hNn⟩ rfl
          obtain ⟨-, h2, h3⟩ := h1
          rw [abs_le] at h2 h3
          refine Finset.mem_product.2 ⟨Finset.mem_Icc.2 ?_, Finset.mem_Icc.2 ?_⟩
          · simp only [Prod.fst_sub]
            omega
          · simp only [Prod.snd_sub]
            omega
        · decide
      · simp only [hpath i i.2, hpath i' i'.2] at h
        have := hinj h
        exact Fin.ext (by simpa using this)
    refine mem_iUnion₂.2 ⟨(q0, st), hxI, fun i => ?_⟩
    set z := cp m (path q0 st i) with hzdef
    obtain ⟨e1, e2⟩ := hz z
    refine e2.2 ?_
    have hzc : MoT.Sfc.ratPoint z = centre s (q ⟨i, i.2.trans_le hNn⟩) := by
      rw [hzdef, ratPoint_cp, hpath i i.2]
    obtain ⟨t1, ⟨⟨p1, hp1⟩, -⟩, t2, ⟨⟨p2, hp2⟩, -⟩, -, hsub, hdm, hnodisk⟩ := hpiece ⟨i, i.2.trans_le hNn⟩
    simp only at hp1 hp2
    subst hp1 hp2
    rw [← hzc] at hsub
    have hsC : ((s : ℝ) : ℂ) = (2 : ℂ) ^ m := by
      rw [hs]
      push_cast
      rfl
    rw [e1, ← hsC]
    refine thin_of_square c hM s (2 * a) β0 spos ?_ ((4 : ℝ) ^ m) (by positivity) z p1 p2 _ _
      (ratPoint_scaled m p1 z) (ratPoint_scaled m p2 z) hsub hdm hnodisk
    have h1 : ((β0 : ℚ) : ℝ) = (2 : ℝ)⁻¹ ^ n0 := by
      rw [hβ0]
      push_cast
      rfl
    rw [h1, sval, inv_pow, pow_succ]
    have : a ≠ 0 := by positivity
    field_simp
  -- the tests of one path
  have hone : ∀ x ∈ I, wpField (period (γ ^ 2)) (E x) ≤ (18 : ℝ≥0∞)⁻¹ ^ N := by
    intro x hx
    have hinj : Function.Injective fun i : Fin N => path x.1 x.2 i := (Finset.mem_filter.1 hx).2
    set Q : Finset (ℤ × ℤ) := Finset.univ.image fun i : Fin N => path x.1 x.2 i with hQ
    have hQc : Q.card = N := by
      rw [hQ, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    obtain ⟨Q', hsub, hcard, hdis⟩ := MoT.Pf.S23_P6.P6_separated s spos Q
    set e := Q'.equivFin with he
    have h1 := hsep Q'.card (fun i => centre s (e.symm i)) s spos (by
      intro i i' hii
      have hne : ((e.symm i : ℤ × ℤ)) ≠ e.symm i' := fun h => hii (e.symm.injective (Subtype.ext h))
      exact (hdis (e.symm i).2 (e.symm i').2 hne).mono ball_subset_closedBall ball_subset_closedBall)
      (T β0) (hTm _ β0pos)
    refine (measure_mono fun H hH i => ?_).trans (h1.trans ?_)
    · obtain ⟨k, -, hk'⟩ := Finset.mem_image.1 (hsub (e.symm i).2)
      have h2 := hH k
      unfold zoom at h2
      have hsC : ((s : ℝ) : ℂ) = (2 : ℂ) ^ m := by
        rw [hs]
        push_cast
        rfl
      rw [ratPoint_cp, hk', ← hsC] at h2
      exact h2
    · refine (pow_le_pow_left' hsmall _).trans ?_
      rw [← pow_mul]
      refine pow_le_pow_of_le_one zero_le' (ENNReal.inv_le_one.2 (by norm_num)) ?_
      omega
  refine (measure_mono_ae (t := ⋃ x ∈ I, E x) (hcover.mono fun H h => h)).trans ?_
  refine (measure_biUnion_finset_le I E).trans ((Finset.sum_le_card_nsmul I _ _ hone).trans ?_)
  have hIc : I.card ≤ (2 * K + 1) ^ 2 * 9 ^ N := by
    refine (Finset.card_filter_le _ _).trans_eq ?_
    rw [Finset.card_product, card_starts, Fintype.card_piFinset, Finset.prod_const, card_off, Finset.card_univ,
      Fintype.card_fin]
  rw [nsmul_eq_mul]
  have hKle : 2 * K + 1 ≤ 2 ^ (j + 4) := by
    have : 2 ^ (j + 4) = 4 * K := by
      rw [hK, pow_add, pow_add]
      ring
    have : 0 < K := by positivity
    omega
  have h9 : (9 : ℝ≥0∞) * (18 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have : (18 : ℝ≥0∞) = 9 * 2 := by norm_num
    rw [this, ENNReal.mul_inv (by norm_num) (by norm_num), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  calc (I.card : ℝ≥0∞) * (18 : ℝ≥0∞)⁻¹ ^ N
      ≤ (((2 ^ (j + 4)) ^ 2 * 9 ^ N : ℕ) : ℝ≥0∞) * (18 : ℝ≥0∞)⁻¹ ^ N := by
        refine mul_le_mul_left (Nat.cast_le.2 (hIc.trans ?_)) _
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hKle 2)
    _ = ((2 : ℝ≥0∞) ^ (j + 4)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ N := by
        push_cast
        rw [mul_assoc, ← mul_pow, h9]

/-! ## Summability -/

lemma summable_bound (n0 : ℕ) (p : ℝ) :
    Summable fun j : ℕ => ((j : ℝ) + 1) * (2 : ℝ) ^ (p * j) * (((2 : ℝ) ^ (j + 4)) ^ 2 * (2 : ℝ)⁻¹ ^ len n0 j) := by
  have hr : 1 < δ⁻¹ := (one_lt_inv₀ δ_pos).2 δ_lt
  have ev : ∀ᶠ j : ℕ in atTop, ((p + 5) * j + 10) * 2 ^ (n0 + 2) ≤ δ⁻¹ ^ j := by
    have h1 : Tendsto (fun j : ℕ => ((p + 5) * 2 ^ (n0 + 2)) * ((j : ℝ) ^ 1 / δ⁻¹ ^ j) +
        (10 * 2 ^ (n0 + 2)) * ((j : ℝ) ^ 0 / δ⁻¹ ^ j)) atTop (𝓝 0) := by
      have h2 := ((tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul ((p + 5) * 2 ^ (n0 + 2))).add
        ((tendsto_pow_const_div_const_pow_of_one_lt 0 hr).const_mul (10 * 2 ^ (n0 + 2)))
      simpa only [mul_zero, add_zero] using h2
    filter_upwards [h1.eventually_le_const one_pos] with j hj
    have h3 : 0 < δ⁻¹ ^ j := pow_pos (inv_pos.2 δ_pos) _
    have h4 : ((p + 5) * 2 ^ (n0 + 2)) * ((j : ℝ) ^ 1 / δ⁻¹ ^ j) + (10 * 2 ^ (n0 + 2)) * ((j : ℝ) ^ 0 / δ⁻¹ ^ j)
        = (((p + 5) * j + 10) * 2 ^ (n0 + 2)) / δ⁻¹ ^ j := by
      rw [pow_one, pow_zero]
      ring
    rw [h4, div_le_one h3] at hj
    exact hj
  refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
  filter_upwards [ev] with j hj
  have hN : (p + 5) * j + 10 ≤ (len n0 j : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil _)
    rw [le_div_iff₀ (by positivity)]
    exact hj
  have hj1 : (j : ℝ) + 1 ≤ 2 ^ (j : ℝ) := by
    rw [Real.rpow_natCast]
    have : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    exact_mod_cast this
  have h0 : 0 ≤ ((j : ℝ) + 1) * (2 : ℝ) ^ (p * j) * (((2 : ℝ) ^ (j + 4)) ^ 2 * (2 : ℝ)⁻¹ ^ len n0 j) := by
    positivity
  rw [Real.norm_of_nonneg h0]
  have e1 : ((2 : ℝ) ^ (j + 4)) ^ 2 = (2 : ℝ) ^ (2 * (j : ℝ) + 8) := by
    rw [← pow_mul, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have e2 : (2 : ℝ)⁻¹ ^ len n0 j = (2 : ℝ) ^ (-(len n0 j : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, inv_pow]
  have e3 : ((1 : ℝ) / 2) ^ j = (2 : ℝ) ^ (-(j : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  rw [e1, e2, e3]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hj1 (by positivity)) (by positivity)).trans ?_
  rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
  refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
  nlinarith

lemma tsum_ne_top_of_tail {f : ℕ → ℝ≥0∞} {g : ℕ → ℝ} (J : ℕ) (hf : ∀ j, f j ≠ ⊤) (hg : Summable g)
    (h : ∀ j, J ≤ j → f j = ENNReal.ofReal (g j)) : ∑' j, f j ≠ ⊤ := by
  rw [← Summable.sum_add_tsum_nat_add' (k := J) (f := f) ENNReal.summable]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => hf j, ?_⟩
  rw [tsum_congr fun j => h (j + J) (Nat.le_add_left _ _)]
  exact ((summable_nat_add_iff J).2 hg).tsum_ofReal_ne_top

/-! ## The statement -/

/-- The contour at the scale `2 ^ m`. -/
def atScale (m : ℤ) (c : Contour) : Contour :=
  MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ m)⁻¹ c) fun t => (4 : ℝ) ^ m * t

lemma measurable_flag : Measurable fun c : Contour => @decide (Continuous c.η) (Classical.propDecidable _) := by
  have h : Measurable fun c : Contour => (c.η, @decide (Continuous c.η) (Classical.propDecidable _)) :=
    Measurable.of_comap_le le_rfl
  exact measurable_snd.comp h

lemma measurable_atScale (m : ℤ) : Measurable (atScale m) := by
  have h4 : (4 : ℝ) ^ m ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hiff : ∀ c : Contour, Continuous (atScale m c).η ↔ Continuous c.η := by
    intro c
    constructor
    · intro h
      have : c.η = fun t => ((2 : ℂ) ^ m) * (atScale m c).η (((4 : ℝ) ^ m)⁻¹ * t) := by
        funext t
        show c.η t = (2 : ℂ) ^ m * (((2 : ℂ) ^ m)⁻¹ * c.η ((4 : ℝ) ^ m * (((4 : ℝ) ^ m)⁻¹ * t)))
        rw [mul_inv_cancel_left₀ (zpow_ne_zero _ two_ne_zero), mul_inv_cancel_left₀ h4]
      rw [this]
      exact continuous_const.mul (h.comp (continuous_const.mul continuous_id))
    · intro h
      exact continuous_const.mul (h.comp (continuous_const.mul continuous_id))
  have he : ∀ u : ℝ, Measurable fun c : Contour => c.η u := MoT.Pf.S23_P3.measurable_eta
  have hf : Measurable fun c : Contour => (atScale m c).η :=
    measurable_pi_iff.2 fun t => (he ((4 : ℝ) ^ m * t)).const_mul ((2 : ℂ) ^ m)⁻¹
  have e : (fun c : Contour => @decide (Continuous (atScale m c).η) (Classical.propDecidable _)) =
      fun c => @decide (Continuous c.η) (Classical.propDecidable _) :=
    funext fun c => decide_eq_decide.2 (hiff c)
  have hg : Measurable fun c : Contour =>
      ((atScale m c).η, @decide (Continuous (atScale m c).η) (Classical.propDecidable _)) := by
    refine hf.prodMk ?_
    rw [e]
    exact measurable_flag
  exact measurable_comap_iff.2 hg

set_option maxHeartbeats 1000000 in
theorem P7_packing (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ C : Contour → ℝ, Measurable C ∧ (∀ c, 1 ≤ C c) ∧
      (∀ p : ℝ, 0 < p → ∫⁻ c, ENNReal.ofReal (C c ^ p) ∂contourLaw (γ ^ 2) < ⊤) ∧
      (∀ᵐ c ∂contourLaw (γ ^ 2), ∀ σ τ : ℝ, σ < τ → c.interval σ τ ⊆ Metric.closedBall 0 2 →
        0 < Metric.diam (c.interval σ τ) →
        ∃ w : ℂ, Metric.ball w (Metric.diam (c.interval σ τ) ^ (5 / 4 : ℝ) / C c) ⊆ c.interval σ τ) ∧
      (∀ m : ℤ, (contourLaw (γ ^ 2)).map
        (fun c => MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ m)⁻¹ c) fun t => (4 : ℝ) ^ m * t) =
          contourLaw (γ ^ 2)) ∧
      ∀ᵐ c ∂contourLaw (γ ^ 2), ∀ (m : ℤ) (σ τ : ℝ), σ < τ →
        c.interval σ τ ⊆ Metric.closedBall 0 (2 * (2 : ℝ) ^ m) → 0 < Metric.diam (c.interval σ τ) →
        ∃ w : ℂ, Metric.ball w ((2 : ℝ) ^ m * (Metric.diam (c.interval σ τ) / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) /
          C (MoT.Sfc.retime (MoT.Sfc.dilate ((2 : ℂ) ^ m)⁻¹ c) fun t => (4 : ℝ) ^ m * t)) ⊆
            c.interval σ τ := by
  have hk : flowing (γ ^ 2) := ⟨by have := hγ.1; positivity, by nlinarith [hγ.1, hγ.2]⟩
  obtain ⟨T, hTm, hmono, hT⟩ := MoT.Pf.S23_P3.P3_test γ hγ
  have h4 := MoT.Pf.S23_P4.P4_small γ hγ T hTm hmono hT
  obtain ⟨C₁, ζ, hC₁, hζ, -, hsep⟩ := MoT.Pf.S23_P5b.P5b_separated γ hγ
  -- the scale of the test
  obtain ⟨n0, hsmall⟩ : ∃ n0 : ℕ, ENNReal.ofReal C₁ * gffLaw (ballWin 0 6) (fun _ => 0)
      {D | reduceField (period (γ ^ 2)) (restrictField (ballWin 0 4) D) ∈ T ((2 : ℚ)⁻¹ ^ n0)} ^ ζ ≤
        (18 : ℝ≥0∞)⁻¹ ^ 169 := by
    have h1 : Tendsto (fun n : ℕ => (2 : ℚ)⁻¹ ^ n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n => show (0 : ℚ) < (2 : ℚ)⁻¹ ^ n by positivity⟩
    have h2 := ((ENNReal.continuous_rpow_const (y := ζ)).tendsto 0).comp (h4.comp h1)
    rw [ENNReal.zero_rpow_of_pos hζ] at h2
    have h3 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C₁) h2 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h3
    exact (h3.eventually_le_const (ENNReal.pow_pos (ENNReal.inv_pos.2 (by norm_num)) _)).exists
  have h32 := n32_2 (γ ^ 2) hk
  have Fm : Measurable (planeContour (γ ^ 2)) := h32.1.1
  set μ := contourLaw (γ ^ 2) with hμ
  have μmap : μ = (wpField (period (γ ^ 2))).map (planeContour (γ ^ 2)) := rfl
  have Bm : ∀ j, MeasurableSet {c : Contour | Bd c j} := fun j => measurableSet_setOfPred.2 (measurable_Bd j)
  have prob : IsProbabilityMeasure (wpField (period (γ ^ 2))) := by
    have hrs : (sd (γ ^ 2)).r = period (γ ^ 2) := sd_r hk
    have h1 := reduce_law hk
    rw [hrs] at h1
    rw [← h1]
    have := isProb_plaw (good hk)
    exact (Measure.isProbabilityMeasure_map_iff
      (IGBlueprint.Lib.N22_1Fin.measurable_reduceField (period (γ ^ 2))).aemeasurable).2 this
  have μprob : IsProbabilityMeasure μ := by
    rw [μmap]
    exact (Measure.isProbabilityMeasure_map_iff Fm.aemeasurable).2 prob
  -- the bound at one scale
  set J0 : ℕ := 5 * (n0 + 3) + 1 with hJ0
  set b : ℕ → ℝ≥0∞ := fun j => if J0 ≤ j then ((2 : ℝ≥0∞) ^ (j + 4)) ^ 2 * (2 : ℝ≥0∞)⁻¹ ^ len n0 j else 1
    with hb
  have hBd : ∀ j, μ {c | Bd c j} ≤ b j := by
    intro j
    simp only [hb]
    split
    · next hj =>
      rw [μmap, Measure.map_apply Fm (Bm j)]
      exact bad_scale γ hγ T hTm hT C₁ ζ n0 hsep hsmall j hj
    · exact prob_le_one
  have hsum : ∀ p : ℝ, ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * ENNReal.ofReal ((2 : ℝ) ^ (p * j)) * b j ≠ ⊤ := by
    intro p
    have h1 := summable_bound n0 p
    have h2 : ∀ j : ℕ, J0 ≤ j → ((j : ℝ≥0∞) + 1) * ENNReal.ofReal ((2 : ℝ) ^ (p * j)) * b j =
        ENNReal.ofReal (((j : ℝ) + 1) * (2 : ℝ) ^ (p * j) *
          (((2 : ℝ) ^ (j + 4)) ^ 2 * (2 : ℝ)⁻¹ ^ len n0 j)) := by
      intro j hj
      have e1 : ENNReal.ofReal ((j : ℝ) + 1) = (j : ℝ≥0∞) + 1 := by
        rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
      have e2 : ENNReal.ofReal ((2 : ℝ)⁻¹) = (2 : ℝ≥0∞)⁻¹ := by
        rw [ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      simp only [hb, if_pos hj]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_ofNat, e1, e2]
    refine tsum_ne_top_of_tail J0 (fun j => ?_) h1 h2
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) ?_
    simp only [hb]
    split
    · exact ENNReal.mul_ne_top (ENNReal.pow_ne_top (ENNReal.pow_ne_top (by norm_num)))
        (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 (by norm_num)))
    · exact ENNReal.one_ne_top
  -- after some scale nothing is bad
  have hev : ∀ᵐ c ∂μ, Continuous c.η ∧ ∃ N, ∀ j, N ≤ j → ¬ Bd c j := by
    have h1 : ∑' j, μ {c | Bd c j} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (hsum 0) (ENNReal.tsum_le_tsum fun j => (hBd j).trans ?_)
      rw [zero_mul, Real.rpow_zero, ENNReal.ofReal_one, mul_one]
      exact le_mul_of_one_le_left zero_le' le_add_self
    have h2 := ae_eventually_notMem h1
    filter_upwards [h2, h32.2] with c h3 h4
    exact ⟨h4.1.1.1, eventually_atTop.1 h3⟩
  set G : Contour → Prop := fun c => Continuous c.η ∧ ∃ N, ∀ j, N ≤ j → ¬ Bd c j with hG
  have Gm : MeasurableSet {c | G c} := by
    refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.exists fun N =>
      Measurable.forall fun j => measurable_const.imp (measurable_Bd j).not))
    have h1 := measurable_flag (measurableSet_singleton true)
    exact measurableSet_setOfPred.1 (by simpa [preimage, decide_eq_true_eq] using h1)
  have hdisk : ∀ c, G c → ∀ σ τ : ℝ, σ < τ → c.interval σ τ ⊆ Metric.closedBall 0 2 →
      0 < Metric.diam (c.interval σ τ) →
      ∃ w : ℂ, Metric.ball w (Metric.diam (c.interval σ τ) ^ (5 / 4 : ℝ) / Cf c) ⊆ c.interval σ τ :=
    fun c hc σ τ h1 h2 h3 => disk_of hc.1 (Nf c) (Nf_spec c hc.2) σ τ h1 h2 h3
  -- the law at another scale
  have hlaw : ∀ m : ℤ, μ.map (atScale m) = μ := by
    intro m
    have hz := zoom_law hγ (MoT.Sfc.ratPoint (0, 0)) m
    have h0 : MoT.Sfc.ratPoint (0, 0) = 0 := by
      apply Complex.ext <;> simp [MoT.Sfc.ratPoint]
    have hae : (atScale m ∘ planeContour (γ ^ 2)) =ᵐ[wpField (period (γ ^ 2))]
        (planeContour (γ ^ 2) ∘ zoom (γ ^ 2) (MoT.Sfc.ratPoint (0, 0)) m) := by
      have hc : ∀ᵐ H ∂wpField (period (γ ^ 2)), (planeContour (γ ^ 2) H).centered := by
        refine ae_of_ae_map Fm.aemeasurable ?_
        filter_upwards [h32.2] with c hc using hc.2
      filter_upwards [planeContour_zoom hγ (MoT.Sfc.ratPoint (0, 0)) m, marks hk, hc] with H h1 h2 h3
      rw [Function.comp_apply, Function.comp_apply, h1]
      set c := planeContour (γ ^ 2) H with hcdef
      have h4 : c.through (MoT.Sfc.ratPoint (0, 0)) = 0 := by
        rw [h0]
        exact h3
      have h5 : c.η 0 = 0 := by
        have h6 : c.through (MoT.Sfc.ratPoint (0, 0)) ∈ c.η ⁻¹' {MoT.Sfc.ratPoint (0, 0)} := by
          rw [h2.2.1 (0, 0)]
          exact rfl
        rw [h4, h0] at h6
        exact h6
      have h7 : MoT.Sfc.reroot c 0 = c := by
        show (⟨fun s => c.η (0 + s) - c.η 0⟩ : Contour) = c
        simp only [zero_add, h5, sub_zero]
      rw [h4, h7]
      rfl
    rw [μmap, Measure.map_map (measurable_atScale m) Fm, Measure.map_congr hae,
      ← AEMeasurable.map_map_of_aemeasurable Fm.aemeasurable hz.1, hz.2]
  refine ⟨Cf, ?_, fun c => one_le_pow₀ one_le_two, fun p hp => ?_, ?_, hlaw, ?_⟩
  · exact (measurable_from_nat (f := fun n : ℕ => (2 : ℝ) ^ (n + 3))).comp measurable_Nf
  · -- the moments
    set g : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((2 : ℝ) ^ (n + 3)) ^ p) with hg
    have h1 : ∫⁻ c, ENNReal.ofReal (Cf c ^ p) ∂μ = ∑' n, g n * μ (Nf ⁻¹' {n}) := by
      rw [show (fun c => ENNReal.ofReal (Cf c ^ p)) = fun c => g (Nf c) from rfl,
        ← lintegral_map (measurable_from_nat (f := g)) measurable_Nf, lintegral_countable']
      exact tsum_congr fun n => by rw [Measure.map_apply measurable_Nf (measurableSet_singleton n)]
    have gsplit : ∀ n : ℕ, g n = ENNReal.ofReal ((2 : ℝ) ^ (p * 3)) * ENNReal.ofReal ((2 : ℝ) ^ (p * n)) := by
      intro n
      simp only [hg]
      rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      congr 2
      push_cast
      ring
    have gmono : ∀ i j : ℕ, i ≤ j → g i ≤ g j := fun i j h => by
      refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity) ?_ hp.le)
      exact pow_le_pow_right₀ one_le_two (by omega)
    have h2 : ∑' k, g (k + 1) * μ (Nf ⁻¹' {k + 1}) ≤ ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * g (j + 1) * b j := by
      have h3 : ∀ k : ℕ, μ (Nf ⁻¹' {k + 1}) ≤ ∑' j : ℕ, if k ≤ j then b j else 0 := by
        intro k
        have h4 : Nf ⁻¹' {k + 1} ⊆ ⋃ j, {c | k ≤ j ∧ Bd c j} := fun c hc => by
          obtain ⟨j, hj⟩ := Nf_succ c k hc
          exact mem_iUnion.2 ⟨j, hj⟩
        refine (measure_mono h4).trans ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => ?_))
        split
        · exact (measure_mono fun c hc => hc.2).trans (hBd j)
        · next h =>
          have : {c : Contour | k ≤ j ∧ Bd c j} = ∅ := eq_empty_of_forall_notMem fun c hc => h hc.1
          rw [this, measure_empty]
      refine (ENNReal.tsum_le_tsum fun k => mul_le_mul_right (h3 k) _).trans ?_
      rw [tsum_congr fun k => (ENNReal.tsum_mul_left).symm, ENNReal.tsum_comm]
      refine ENNReal.tsum_le_tsum fun j => ?_
      rw [tsum_eq_sum (s := Finset.range (j + 1)) fun k hk' => by
        rw [Finset.mem_range] at hk'
        rw [if_neg (by omega), mul_zero]]
      refine (Finset.sum_le_card_nsmul _ _ (g (j + 1) * b j) fun k hk' => ?_).trans_eq ?_
      · rw [Finset.mem_range] at hk'
        rw [if_pos (by omega)]
        exact mul_le_mul_left (gmono _ _ (by omega)) _
      · rw [Finset.card_range, nsmul_eq_mul, mul_assoc]
        push_cast
        rfl
    rw [h1, tsum_eq_zero_add' ENNReal.summable]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _), ?_⟩
    refine lt_of_le_of_lt h2 ?_
    have h5 : ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * g (j + 1) * b j =
        (ENNReal.ofReal ((2 : ℝ) ^ (p * 3)) * ENNReal.ofReal ((2 : ℝ) ^ p)) *
          ∑' j : ℕ, ((j : ℝ≥0∞) + 1) * ENNReal.ofReal ((2 : ℝ) ^ (p * j)) * b j := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_congr fun j => ?_
      have : ENNReal.ofReal ((2 : ℝ) ^ (p * ((j + 1 : ℕ) : ℝ))) =
          ENNReal.ofReal ((2 : ℝ) ^ p) * ENNReal.ofReal ((2 : ℝ) ^ (p * j)) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add two_pos]
        congr 2
        push_cast
        ring
      rw [gsplit, this]
      ring
    rw [h5]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) (hsum p).lt_top
  · exact hev.mono hdisk
  · have h1 : ∀ᵐ c ∂μ, ∀ m : ℤ, G (atScale m c) := by
      refine ae_all_iff.2 fun m => ?_
      have h2 : ∀ᵐ c ∂μ.map (atScale m), G c := by
        rw [hlaw m]
        exact hev
      exact ae_of_ae_map (measurable_atScale m).aemeasurable h2
    filter_upwards [h1] with c hc m σ τ hστ hB hD
    set c' := atScale m c with hc'
    have l0 : (0 : ℝ) < 4 ^ m := zpow_pos (by norm_num) _
    have s0 : (0 : ℝ) < 2 ^ m := zpow_pos two_pos _
    have hsC : (((2 : ℝ) ^ m : ℝ) : ℂ) = (2 : ℂ) ^ m := by
      push_cast
      rfl
    set f : ℂ → ℂ := fun w => ((2 : ℂ) ^ m)⁻¹ * w with hf
    have h2m : (2 : ℂ) ^ m ≠ 0 := zpow_ne_zero _ two_ne_zero
    have hnorm : ∀ w : ℂ, ‖f w‖ = ((2 : ℝ) ^ m)⁻¹ * ‖w‖ := fun w => by
      simp only [hf]
      rw [← hsC, norm_mul, norm_inv, Complex.norm_of_nonneg s0.le]
    have htime : (fun u => (4 : ℝ) ^ m * u) '' Icc (σ / 4 ^ m) (τ / 4 ^ m) = Icc σ τ := by
      rw [image_mul_left_Icc' l0, mul_div_cancel₀ _ l0.ne', mul_div_cancel₀ _ l0.ne']
    have himage : c'.interval (σ / 4 ^ m) (τ / 4 ^ m) = f '' c.interval σ τ := by
      unfold Contour.interval
      rw [← htime, image_image, image_image]
      exact image_congr fun u _ => rfl
    have hball : f '' c.interval σ τ ⊆ closedBall 0 2 := by
      rintro _ ⟨w, hw, rfl⟩
      have := hB hw
      rw [mem_closedBall, dist_zero_right] at this
      rw [mem_closedBall, dist_zero_right, hnorm, inv_mul_le_iff₀ s0, mul_comm]
      exact this
    have hbdd : Bornology.IsBounded (c.interval σ τ) := isBounded_closedBall.subset hB
    have hbdd' : Bornology.IsBounded (f '' c.interval σ τ) := isBounded_closedBall.subset hball
    have hdist : ∀ x y : ℂ, dist (f x) (f y) = ((2 : ℝ) ^ m)⁻¹ * dist x y := fun x y => by
      rw [dist_eq_norm, dist_eq_norm, ← hnorm]
      simp only [hf]
      rw [mul_sub]
    have hdiam : diam (f '' c.interval σ τ) = diam (c.interval σ τ) / 2 ^ m := by
      refine le_antisymm ?_ ?_
      · refine diam_le_of_forall_dist_le (div_nonneg diam_nonneg s0.le) ?_
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
        rw [hdist, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hbdd hx hy) (inv_nonneg.2 s0.le)
      · rw [div_le_iff₀ s0]
        refine diam_le_of_forall_dist_le (mul_nonneg diam_nonneg s0.le) fun x hx y hy => ?_
        have h3 := dist_le_diam_of_mem hbdd' (mem_image_of_mem f hx) (mem_image_of_mem f hy)
        rw [hdist, inv_mul_le_iff₀ s0, mul_comm] at h3
        exact h3
    have hlt : σ / 4 ^ m < τ / 4 ^ m := div_lt_div_of_pos_right hστ l0
    obtain ⟨w, hw⟩ := hdisk c' (hc m) _ _ hlt (himage ▸ hball) (by
      rw [himage, hdiam]
      exact div_pos hD s0)
    rw [himage, hdiam] at hw
    refine ⟨(2 : ℂ) ^ m * w, fun y hy => ?_⟩
    have h3 : f y ∈ ball w ((diam (c.interval σ τ) / 2 ^ m) ^ (5 / 4 : ℝ) / Cf c') := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have e : f y - w = f (y - (2 : ℂ) ^ m * w) := by
        simp only [hf]
        rw [mul_sub, inv_mul_cancel_left₀ h2m]
      rw [e, hnorm, inv_mul_lt_iff₀ s0, ← mul_div_assoc]
      exact hy
    obtain ⟨x, hx, h4⟩ := hw h3
    have : x = y := mul_left_cancel₀ (inv_ne_zero h2m) h4
    exact this ▸ hx

/-- Statement 23.1 at every dyadic scale: a Borel constant of the contour at scale `2 ^ m`, with a first moment bounded
uniformly in `m`, such that every interval image in `B(0, 2 · 2 ^ m)` contains a disk. -/
theorem P7_holder (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) :
    ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ m : ℤ, ∃ Cm : Contour → ℝ, Measurable Cm ∧ (∀ c, 1 ≤ Cm c) ∧
      ∫⁻ c, ENNReal.ofReal (Cm c) ∂MoT.Sfc.curveLaw γ ≤ M ∧
      ∀ᵐ c ∂MoT.Sfc.curveLaw γ, ∀ σ τ : ℝ, σ < τ → c.η '' Icc σ τ ⊆ closedBall 0 (2 * (2 : ℝ) ^ m) →
        0 < diam (c.η '' Icc σ τ) →
          ∃ w : ℂ, ball w ((2 : ℝ) ^ m * (diam (c.η '' Icc σ τ) / (2 : ℝ) ^ m) ^ (5 / 4 : ℝ) / Cm c) ⊆
            c.η '' Icc σ τ := by
  obtain ⟨C, hC, h1, hmom, -, hlaw, hsc⟩ := P7_packing γ hγ
  refine ⟨∫⁻ c, ENNReal.ofReal (C c ^ (1 : ℝ)) ∂contourLaw (γ ^ 2), hmom 1 one_pos, fun m =>
    ⟨fun c => C (atScale m c), hC.comp (measurable_atScale m), fun c => h1 _, le_of_eq ?_, ?_⟩⟩
  · simp only [Real.rpow_one]
    conv_rhs => rw [← hlaw m]
    exact (lintegral_map hC.ennreal_ofReal (measurable_atScale m)).symm
  · filter_upwards [hsc] with c hc
    exact hc m

end MoT.Pf.S23_P7
