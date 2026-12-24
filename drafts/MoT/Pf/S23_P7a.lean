import MoT.Pf.S23_P1
import MoT.Pf.S23_P3
import MoT.Pf.S23_P6

/-!
# Packing (node P7 of Section 23): the pathwise half

The bad event of a dyadic scale is read from the contour at rational times. After the last bad scale every interval
image contains a disk. A square of a path of squares, inside a bad interval, is a passed local test.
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

/-! ## The bad event of a scale, read from the rational times -/

/-- No disk of radius `a` is read in `η [s, t]` from the rational points and times. -/
def Nd (η : ℝ → ℂ) (s t a : ℝ) : Prop :=
  ∀ p : ℚ × ℚ, ∃ v : ℚ × ℚ, dist (MoT.Sfc.ratPoint p) (MoT.Sfc.ratPoint v) < a ∧
    ∃ n : ℕ, ∀ q : ℚ, s < q → (q : ℝ) < t → 1 / ((n : ℝ) + 1) ≤ dist (η q) (MoT.Sfc.ratPoint v)

/-- `2 ^ (-1/5)`, so that the disk radius at scale `j` is `δ ^ (5 j)` and the diameter is `δ ^ (4 j)`. -/
def δ : ℝ := (2 : ℝ) ^ (-(1 / 5) : ℝ)

lemma δ_pos : 0 < δ := Real.rpow_pos_of_pos two_pos _

lemma δ_five : δ ^ 5 = (2 : ℝ)⁻¹ := by
  unfold δ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num [Real.rpow_neg_one]

lemma δ_lt : δ < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- Between rational times there is an interval in `B₂`, of diameter above `δ ^ (4 j)`, with no disk of radius
`2 ^ (-j)`. -/
def Bd (c : Contour) (j : ℕ) : Prop :=
  ∃ s t : ℚ, s < t ∧ (∀ q : ℚ, (s : ℝ) < q → (q : ℝ) < t → ‖c.η q‖ ≤ 2) ∧
    (∃ q q' : ℚ, (s : ℝ) < q ∧ (q : ℝ) < t ∧ (s : ℝ) < q' ∧ (q' : ℝ) < t ∧ δ ^ (4 * j) < dist (c.η q) (c.η q')) ∧
    Nd c.η s t ((2 : ℝ)⁻¹ ^ j)

lemma measurable_Bd (j : ℕ) : Measurable fun c : Contour => Bd c j := by
  have he : ∀ u : ℝ, Measurable fun c : Contour => c.η u := MoT.Pf.S23_P3.measurable_eta
  unfold Bd Nd
  refine Measurable.exists fun s => Measurable.exists fun t => measurable_const.and ((Measurable.forall fun q =>
    measurable_const.imp (measurable_const.imp ?_)).and ((Measurable.exists fun q => Measurable.exists fun q' =>
      measurable_const.and (measurable_const.and (measurable_const.and (measurable_const.and ?_)))).and
    (Measurable.forall fun p => Measurable.exists fun v => measurable_const.and (Measurable.exists fun n =>
      Measurable.forall fun q => measurable_const.imp (measurable_const.imp ?_)))))
  · exact measurableSet_setOfPred.1 (measurableSet_le (he q).norm measurable_const)
  · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_const ((he q).dist (he q')))
  · exact measurableSet_setOfPred.1 (measurableSet_le measurable_const ((he q).dist measurable_const))

/-! ## The constant -/

lemma exists_N (c : Contour) : ∃ N, (∀ j, N ≤ j → ¬ Bd c j) ∨ ∀ M, ¬ ∀ j, M ≤ j → ¬ Bd c j := by
  by_cases h : ∃ N, ∀ j, N ≤ j → ¬ Bd c j
  · exact h.imp fun N hN => Or.inl hN
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

open Classical in
/-- The first scale after which there is no bad scale; `0` if there is none. -/
def Nf (c : Contour) : ℕ := Nat.find (exists_N c)

lemma measurable_Nf : Measurable Nf := by
  classical
  refine measurable_find exists_N fun N => ?_
  have h : ∀ M : ℕ, Measurable fun c : Contour => ∀ j, M ≤ j → ¬ Bd c j := fun M =>
    Measurable.forall fun j => measurable_const.imp (measurable_Bd j).not
  exact measurableSet_setOfPred.2 ((h N).or (Measurable.forall fun M => (h M).not))

lemma Nf_spec (c : Contour) (h : ∃ N, ∀ j, N ≤ j → ¬ Bd c j) : ∀ j, Nf c ≤ j → ¬ Bd c j := by
  classical
  refine (Nat.find_spec (exists_N c)).resolve_right fun h' => ?_
  obtain ⟨N, hN⟩ := h
  exact h' N hN

lemma Nf_succ (c : Contour) (k : ℕ) (h : Nf c = k + 1) : ∃ j, k ≤ j ∧ Bd c j := by
  classical
  have h1 := Nat.find_min (exists_N c) (show k < Nat.find (exists_N c) by
    have : Nat.find (exists_N c) = k + 1 := h
    omega)
  have h2 := (not_or.1 h1).1
  push Not at h2
  exact h2

def Cf (c : Contour) : ℝ := 2 ^ (Nf c + 3)

/-! ## A disk in every interval, after the last bad scale -/

lemma disk_of {c : Contour} (hc : Continuous c.η) (N : ℕ) (hN : ∀ j, N ≤ j → ¬ Bd c j) (σ τ : ℝ) (hστ : σ < τ)
    (hB : c.interval σ τ ⊆ closedBall 0 2) (hD : 0 < diam (c.interval σ τ)) :
    ∃ w : ℂ, ball w (diam (c.interval σ τ) ^ (5 / 4 : ℝ) / 2 ^ (N + 3)) ⊆ c.interval σ τ := by
  set D := diam (c.interval σ τ) with hDdef
  have hD4 : D ≤ 4 := by
    refine (diam_mono hB isBounded_closedBall).trans ?_
    exact (diam_closedBall (by norm_num)).trans (by norm_num)
  -- two rational times far apart
  have huv : ∃ u ∈ Ioo σ τ, ∃ v ∈ Ioo σ τ, D / 2 < dist (c.η u) (c.η v) := by
    have h1 : ∃ u ∈ Icc σ τ, ∃ v ∈ Icc σ τ, D / 2 < dist (c.η u) (c.η v) := by
      by_contra h
      push Not at h
      have : D ≤ D / 2 := by
        refine diam_le_of_forall_dist_le (by positivity) ?_
        rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
        exact h u hu v hv
      linarith
    obtain ⟨u, hu, v, hv, h⟩ := h1
    have hVo : IsOpen {x : ℝ × ℝ | D / 2 < dist (c.η x.1) (c.η x.2)} :=
      isOpen_lt continuous_const ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
    have hcl : (u, v) ∈ closure (Ioo σ τ ×ˢ Ioo σ τ) := by
      rw [closure_prod_eq, closure_Ioo hστ.ne]
      exact ⟨hu, hv⟩
    obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hcl _ hVo h
    exact ⟨x.1, hx2.1, x.2, hx2.2, hx1⟩
  have hq : ∃ q q' : ℚ, (q : ℝ) ∈ Ioo σ τ ∧ (q' : ℝ) ∈ Ioo σ τ ∧ D / 2 < dist (c.η q) (c.η q') := by
    obtain ⟨u, hu, v, hv, h⟩ := huv
    set V : Set (ℝ × ℝ) := {x | D / 2 < dist (c.η x.1) (c.η x.2)} ∩ (Ioo σ τ ×ˢ Ioo σ τ) with hV
    have hVo : IsOpen V := (isOpen_lt continuous_const
      ((hc.comp continuous_fst).dist (hc.comp continuous_snd))).inter (isOpen_Ioo.prod isOpen_Ioo)
    obtain ⟨x, hx⟩ := (Rat.denseRange_cast.prodMap Rat.denseRange_cast).exists_mem_open hVo ⟨(u, v), h, hu, hv⟩
    exact ⟨x.1, x.2, hx.2.1, hx.2.2, hx.1⟩
  obtain ⟨q, q', hqI, hq'I, hdist⟩ := hq
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show σ < min (q : ℝ) q' from lt_min hqI.1 hq'I.1)
  obtain ⟨t, ht1, ht2⟩ := exists_rat_btwn (show max (q : ℝ) q' < τ from max_lt hqI.2 hq'I.2)
  have hsq : (s : ℝ) < q := hs2.trans_le (min_le_left _ _)
  have hsq' : (s : ℝ) < q' := hs2.trans_le (min_le_right _ _)
  have hqt : (q : ℝ) < t := (le_max_left _ _).trans_lt ht1
  have hq't : (q' : ℝ) < t := (le_max_right _ _).trans_lt ht1
  have hstR : (s : ℝ) < t := hsq.trans hqt
  have hsub : c.η '' Icc (s : ℝ) t ⊆ c.interval σ τ := image_mono (Icc_subset_Icc hs1.le ht2.le)
  -- the scale
  have hex : ∃ j, N ≤ j ∧ δ ^ (4 * j) < D / 2 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (half_pos hD) δ_lt
    refine ⟨max N n, le_max_left _ _, lt_of_le_of_lt ?_ hn⟩
    refine pow_le_pow_of_le_one δ_pos.le δ_lt.le ?_
    have := le_max_right N n
    omega
  classical
  set j := Nat.find hex with hj
  obtain ⟨hNj, hjD⟩ := Nat.find_spec hex
  rw [← hj] at hNj hjD
  have hNd : ¬ Nd c.η s t ((2 : ℝ)⁻¹ ^ j) := by
    intro h
    refine hN j hNj ⟨s, t, by exact_mod_cast hstR, fun x h1 h2 => ?_,
      ⟨q, q', hsq, hqt, hsq', hq't, hjD.trans hdist⟩, h⟩
    have := hB (hsub (mem_image_of_mem c.η ⟨h1.le, h2.le⟩))
    rwa [mem_closedBall, dist_zero_right] at this
  unfold Nd at hNd
  push Not at hNd
  obtain ⟨p, hp⟩ := hNd
  have hcl : IsClosed (c.η '' Icc (s : ℝ) t) := (isCompact_Icc.image hc).isClosed
  have hball : ball (MoT.Sfc.ratPoint p) ((2 : ℝ)⁻¹ ^ j) ⊆ c.η '' Icc (s : ℝ) t := by
    refine (MoT.Pf.S23_P3c.dense_ratPoint.open_subset_closure_inter isOpen_ball).trans
      (closure_minimal ?_ hcl)
    rintro x ⟨hx, v, rfl⟩
    by_contra hv
    obtain ⟨n, hn⟩ := (MoT.Pf.S23_P3c.notMem_iff_rat hc hstR _).1 hv
    obtain ⟨y, h1, h2, h3⟩ := hp v (by rwa [mem_ball, dist_comm] at hx) n
    exact absurd (hn y h1 h2) (not_le.2 h3)
  refine ⟨MoT.Sfc.ratPoint p, (ball_subset_ball ?_).trans (hball.trans hsub)⟩
  have h54 : D ^ (5 / 4 : ℝ) ≤ 8 * (2 : ℝ)⁻¹ ^ j ∨ j = N := by
    by_cases hjN : j = N
    · exact Or.inr hjN
    · refine Or.inl ?_
      have hlt : j - 1 < j := by omega
      have h1 := Nat.find_min hex (hj ▸ hlt)
      have h2 : D / 2 ≤ δ ^ (4 * (j - 1)) := by
        rw [not_and] at h1
        exact not_lt.1 (h1 (by omega))
      have h3 : (D / 2) ^ (5 / 4 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (j - 1) := by
        refine (Real.rpow_le_rpow (by positivity) h2 (by norm_num)).trans_eq ?_
        rw [← δ_five, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul δ_pos.le, ← Real.rpow_natCast]
        congr 1
        push_cast
        ring
      have h4 : D ^ (5 / 4 : ℝ) = 2 ^ (5 / 4 : ℝ) * (D / 2) ^ (5 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by norm_num) (by positivity)]
        congr 1
        ring
      have h5 : (2 : ℝ) ^ (5 / 4 : ℝ) ≤ 4 := by
        refine (Real.rpow_le_rpow_of_exponent_le one_le_two (show (5 / 4 : ℝ) ≤ (2 : ℕ) by norm_num)).trans ?_
        rw [Real.rpow_natCast]
        norm_num
      have h6 : (2 : ℝ)⁻¹ ^ (j - 1) = 2 * (2 : ℝ)⁻¹ ^ j := by
        obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
        rw [hi, Nat.add_sub_cancel, pow_succ]
        ring
      rw [h4]
      refine (mul_le_mul h5 h3 (by positivity) (by norm_num)).trans_eq ?_
      rw [h6]
      ring
  rw [div_le_iff₀ (by positivity)]
  have hpow : (2 : ℝ)⁻¹ ^ N * 2 ^ (N + 3) = 8 := by
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  rcases h54 with h | h
  · refine h.trans ?_
    rw [mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (N + 3) := pow_le_pow_right₀ one_le_two (by omega)
  · rw [h, hpow]
    have h4 : (4 : ℝ) ^ (5 / 4 : ℝ) ≤ 8 := by
      have e : (4 : ℝ) ^ (5 / 4 : ℝ) = (2 : ℝ) ^ (5 / 2 : ℝ) := by
        rw [show (5 / 2 : ℝ) = (2 : ℕ) * (5 / 4) by norm_num, Real.rpow_natCast_mul (by norm_num)]
        norm_num
      refine e.le.trans ((Real.rpow_le_rpow_of_exponent_le one_le_two
        (show (5 / 2 : ℝ) ≤ (3 : ℕ) by norm_num)).trans ?_)
      rw [Real.rpow_natCast]
      norm_num
    exact (Real.rpow_le_rpow hD.le hD4 (by norm_num)).trans h4

/-! ## The contour at almost every field -/

/-- The contour is continuous, visits every rational point once, and these visits are dense in time. -/
lemma marks {k : ℝ} (hk : flowing k) : ∀ᵐ H ∂wpField (period k),
    Continuous (planeContour k H).η ∧
    (∀ p, (planeContour k H).atMark (MoT.Sfc.ratPoint p)) ∧
    DenseRange fun p => (planeContour k H).through (MoT.Sfc.ratPoint p) := by
  set en : ℕ ≃ ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm with hen
  set q : ℕ → ℂ := fun i => MoT.Sfc.ratPoint (en i) with hq
  have hqi : Function.Injective q := by
    intro i j h
    have h1 : ((en i).1 : ℝ) = (en j).1 := congrArg Complex.re h
    have h2 : ((en i).2 : ℝ) = (en j).2 := congrArg Complex.im h
    exact en.injective (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
  have hqd : DenseRange q := by
    have h : range q = range MoT.Sfc.ratPoint := en.surjective.range_comp MoT.Sfc.ratPoint
    show Dense (range q)
    rw [h]
    exact MoT.Pf.S23_P3c.dense_ratPoint
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hr : (sd k).r = period k := sd_r hk
  choose L _ hL _ using fun i => exists_ray_sample hk hF (π / 2) (q i)
  choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (q i)
  have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray),
      (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (q i) θ id (A i)) →
      planeSamples k θ (plaw (sd k)) q id fun h i => A i h := fun θ A hA => by
    have : SameField (.plane (sd k).r) k (plaw (sd k)) q (fun _ => θ) id fun h i => A i h :=
      ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
    rw [sd_r hk] at this
    exact this
  have ht : WholeTrees k (plaw (sd k)) q id (fun h i => L i h) (fun h i => R i h) :=
    ⟨⟨hqd, hqi⟩, fam _ L hL, fam _ R hR⟩
  have hlaw : (plaw (sd k)).map (reduceField (period k)) = wpField (period k) := by
    have := reduce_law hk
    rwa [hr] at this
  have hrm : Measurable (reduceField (U := ⊤) (period k)) :=
    IGBlueprint.Lib.N22_1Fin.measurable_reduceField (period k)
  have hFm := (n32_2 k hk).1.1
  -- a Borel form of the three properties
  have he : ∀ u : ℝ, Measurable fun c : Contour => c.η u := MoT.Pf.S23_P3.measurable_eta
  set good' : Contour → Prop := fun c => MoT.Pf.S23_P3.fine q c ∧
    ∀ a b : ℚ, a < b → ∃ i, tau c.η (q i) ∈ Ioo (a : ℝ) b with hgood
  have gm : Measurable good' := by
    refine (MoT.Pf.S23_P3.measurable_fine q).and (Measurable.forall fun a => Measurable.forall fun b =>
      measurable_const.imp (Measurable.exists fun i => ?_))
    exact measurableSet_setOfPred.1 (measurable_tau he (q i) measurableSet_Ioo)
  have hg : ∀ᵐ H ∂wpField (period k), good' (planeContour k H) := by
    rw [← hlaw, ae_map_iff hrm.aemeasurable]
    · filter_upwards [(n32_2 k hk).1.2 (plaw (sd k)) q id _ _ ht] with x hreal
      simp only [id_eq] at hreal
      set c := planeContour k (reduceField (period k) x) with hcdef
      obtain ⟨hA, -, hU, hM, -⟩ := hreal
      obtain ⟨hcont, T, hTd, -, -, hTz⟩ := hU.1
      have hth : ∀ i, c.through (q i) = T i := fun i => by
        have : T i ∈ c.η ⁻¹' {q i} := hTz i
        rw [hM i] at this
        exact this.symm
      have hT : ∀ i u, c.η u = q i ↔ u = c.through (q i) := fun i u => by
        have := Set.ext_iff.1 (hM i) u
        simpa using this
      refine ⟨⟨hcont, fun i => (once_iff hcont).2 ⟨_, hT i⟩⟩, fun a b hab => ?_⟩
      have hab' : (a : ℝ) < b := by exact_mod_cast hab
      obtain ⟨i, hi⟩ := hTd.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hab')
      refine ⟨i, ?_⟩
      rw [tau_eq hcont (hT i), hth i]
      exact hi
    · exact measurableSet_setOfPred.2 (gm.comp hFm)
  filter_upwards [hg] with H h
  set c := planeContour k H with hcdef
  obtain ⟨⟨hcont, honce⟩, hdense⟩ := h
  have hT : ∀ i, c.η ⁻¹' {q i} = {c.through (q i)} ∧ tau c.η (q i) = c.through (q i) := fun i => by
    obtain ⟨T, hT⟩ := (once_iff hcont).1 (honce i)
    have h1 := MoT.Pf.S23_P3.through_of hT
    rw [h1, tau_eq hcont hT]
    refine ⟨?_, rfl⟩
    ext u
    exact hT u
  refine ⟨hcont, fun p => ?_, ?_⟩
  · have := (hT (en.symm p)).1
    simp only [hq, en.apply_symm_apply] at this
    exact this
  · refine dense_iff_inter_open.2 fun U hU ⟨x, hx⟩ => ?_
    obtain ⟨l, u, hxlu, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.1 (hU.mem_nhds hx)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn hxlu.1
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn hxlu.2
    obtain ⟨i, hi⟩ := hdense a b (by exact_mod_cast ha2.trans hb1)
    rw [(hT i).2] at hi
    exact ⟨_, hlu ⟨ha1.trans hi.1, hi.2.trans hb2⟩, en i, rfl⟩

/-! ## From a square of the path to a passed test -/

lemma reroot_dilate_eta (c : Contour) (a : ℂ) (t₀ l u : ℝ) :
    (MoT.Sfc.retime (MoT.Sfc.dilate a (MoT.Sfc.reroot c t₀)) fun t => l * t).η u =
      a * (c.η (t₀ + l * u) - c.η t₀) := rfl

lemma thin_of_square (c : Contour) (hM : ∀ p, c.atMark (MoT.Sfc.ratPoint p)) (s a β : ℝ) (hs : 0 < s) (hβ : a / s = β)
    (l : ℝ) (hl : 0 < l) (z p1 p2 : ℚ × ℚ) (p1' p2' : ℚ × ℚ)
    (h1 : MoT.Sfc.ratPoint p1' = ((s : ℂ))⁻¹ * (MoT.Sfc.ratPoint p1 - MoT.Sfc.ratPoint z))
    (h2 : MoT.Sfc.ratPoint p2' = ((s : ℂ))⁻¹ * (MoT.Sfc.ratPoint p2 - MoT.Sfc.ratPoint z))
    (hball : c.η '' Icc (c.through (MoT.Sfc.ratPoint p1)) (c.through (MoT.Sfc.ratPoint p2)) ⊆ ball (MoT.Sfc.ratPoint z) (3 * s))
    (hdiam : s / 2 ≤ diam (c.η '' Icc (c.through (MoT.Sfc.ratPoint p1)) (c.through (MoT.Sfc.ratPoint p2))))
    (hno : NoDisk (c.η '' Icc (c.through (MoT.Sfc.ratPoint p1)) (c.through (MoT.Sfc.ratPoint p2))) a) :
    ThinPiece (MoT.Sfc.retime (MoT.Sfc.dilate ((s : ℂ))⁻¹ (MoT.Sfc.reroot c (c.through (MoT.Sfc.ratPoint z))))
      fun t => l * t) β := by
  set T0 := c.through (MoT.Sfc.ratPoint z) with hT0
  set T1 := c.through (MoT.Sfc.ratPoint p1) with hT1
  set T2 := c.through (MoT.Sfc.ratPoint p2) with hT2
  set c' := MoT.Sfc.retime (MoT.Sfc.dilate ((s : ℂ))⁻¹ (MoT.Sfc.reroot c T0)) fun t => l * t with hc'
  set f : ℂ → ℂ := fun w => ((s : ℂ))⁻¹ * (w - MoT.Sfc.ratPoint z) with hf
  have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h0 : c.η T0 = MoT.Sfc.ratPoint z := by
    have : T0 ∈ c.η ⁻¹' {MoT.Sfc.ratPoint z} := by
      rw [hM z]
      exact rfl
    exact this
  have heta : ∀ u, c'.η u = f (c.η (T0 + l * u)) := fun u => by
    rw [hc', reroot_dilate_eta, h0]
  have finj : Function.Injective f := fun x y h => by
    have := mul_left_cancel₀ (inv_ne_zero hsC) h
    exact sub_left_injective this
  have hthrough : ∀ p p' : ℚ × ℚ, MoT.Sfc.ratPoint p' = f (MoT.Sfc.ratPoint p) →
      c'.through (MoT.Sfc.ratPoint p') = (c.through (MoT.Sfc.ratPoint p) - T0) / l := by
    intro p p' h
    have hpre : c'.η ⁻¹' {MoT.Sfc.ratPoint p'} = {(c.through (MoT.Sfc.ratPoint p) - T0) / l} := by
      ext u
      rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, heta, h, finj.eq_iff]
      have h3 : c.η (T0 + l * u) = MoT.Sfc.ratPoint p ↔ T0 + l * u = c.through (MoT.Sfc.ratPoint p) := by
        have := Set.ext_iff.1 (hM p) (T0 + l * u)
        simpa using this
      rw [h3, eq_div_iff hl.ne']
      constructor
      · intro h4
        linarith
      · intro h4
        linarith
    unfold Contour.through at hpre ⊢
    rw [hpre, csInf_singleton]
  have htime : (fun u => T0 + l * u) '' Icc ((T1 - T0) / l) ((T2 - T0) / l) = Icc T1 T2 := by
    rw [show (fun u => T0 + l * u) = (fun x => T0 + x) ∘ fun u => l * u from rfl, image_comp,
      image_mul_left_Icc' hl, image_const_add_Icc, mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne',
      add_sub_cancel, add_sub_cancel]
  have himage : c'.interval (c'.through (MoT.Sfc.ratPoint p1')) (c'.through (MoT.Sfc.ratPoint p2')) = f '' (c.η '' Icc T1 T2) := by
    rw [hthrough p1 p1' h1, hthrough p2 p2' h2]
    unfold Contour.interval
    rw [← htime, image_image, image_image]
    exact image_congr fun u _ => heta u
  refine ⟨p1', p2', _, rfl, ?_, ?_, ?_⟩
  · rw [himage]
    rintro _ ⟨w, hw, rfl⟩
    have := hball hw
    rw [mem_ball, dist_eq_norm] at this
    rw [mem_ball, dist_zero_right]
    show ‖((s : ℂ))⁻¹ * (w - MoT.Sfc.ratPoint z)‖ < 3
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, mul_comm]
    exact this
  · rw [himage]
    set K := c.η '' Icc T1 T2 with hK
    have hb : Bornology.IsBounded (f '' K) := by
      refine isBounded_ball.subset (show f '' K ⊆ ball 0 3 from ?_)
      rintro _ ⟨w, hw, rfl⟩
      have := hball hw
      rw [mem_ball, dist_eq_norm] at this
      rw [mem_ball, dist_zero_right]
      show ‖((s : ℂ))⁻¹ * (w - MoT.Sfc.ratPoint z)‖ < 3
      rw [norm_mul, norm_inv, Complex.norm_of_nonneg hs.le, inv_mul_lt_iff₀ hs, mul_comm]
      exact this
    have h3 : diam K ≤ s * diam (f '' K) := by
      refine diam_le_of_forall_dist_le (mul_nonneg hs.le diam_nonneg) fun x hx y hy => ?_
      have h4 : dist x y = s * dist (f x) (f y) := by
        rw [dist_eq_norm, dist_eq_norm]
        have : f x - f y = ((s : ℂ))⁻¹ * (x - y) := by
          simp only [hf]
          ring
        rw [this, norm_mul, norm_inv, Complex.norm_of_nonneg hs.le, mul_inv_cancel_left₀ hs.ne']
      rw [h4]
      exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hb (mem_image_of_mem f hx) (mem_image_of_mem f hy)) hs.le
    have h5 := hdiam.trans h3
    have h6 : s * (1 / 2) ≤ s * diam (f '' K) := by
      rw [mul_one_div]
      exact h5
    exact le_of_mul_le_mul_left h6 hs
  · intro w hw
    rw [himage] at hw
    refine hno ((s : ℂ) * w + MoT.Sfc.ratPoint z) fun y hy => ?_
    have h3 : f y ∈ ball w β := by
      rw [mem_ball, dist_eq_norm] at hy ⊢
      have : f y - w = ((s : ℂ))⁻¹ * (y - ((s : ℂ) * w + MoT.Sfc.ratPoint z)) := by
        simp only [hf]
        field_simp
        ring
      rw [this, norm_mul, norm_inv, Complex.norm_of_nonneg hs.le, ← hβ, inv_mul_eq_div]
      exact div_lt_div_of_pos_right hy hs
    obtain ⟨x, hx, h4⟩ := hw h3
    rwa [finj h4] at hx

/-! ## Paths of squares -/

/-- The steps to a neighbouring square. -/
def off : Finset (ℤ × ℤ) := Finset.Icc (-1) 1 ×ˢ Finset.Icc (-1) 1

lemma card_off : off.card = 9 := by
  unfold off
  rw [Finset.card_product, Int.card_Icc]
  rfl

def path {N : ℕ} (q0 : ℤ × ℤ) (st : Fin N → ℤ × ℤ) (i : ℕ) : ℤ × ℤ :=
  q0 + ∑ k ∈ Finset.range i, if h : k < N then st ⟨k, h⟩ else 0

/-- The starting squares. -/
def starts (K : ℕ) : Finset (ℤ × ℤ) := Finset.Icc (-(K : ℤ)) K ×ˢ Finset.Icc (-(K : ℤ)) K

lemma card_starts (K : ℕ) : (starts K).card = (2 * K + 1) ^ 2 := by
  have h : (Finset.Icc (-(K : ℤ)) K).card = 2 * K + 1 := by
    rw [Int.card_Icc]
    omega
  unfold starts
  rw [Finset.card_product, h, sq]

lemma mem_starts {s : ℝ} (hs : 0 < s) {K : ℕ} (hK : 2 / s + 1 ≤ K) {q : ℤ × ℤ}
    (h : (square s q ∩ closedBall 0 2).Nonempty) : q ∈ starts K := by
  obtain ⟨z, ⟨hre, him⟩, hz⟩ := h
  rw [mem_closedBall, dist_zero_right] at hz
  have key : ∀ (m : ℤ) (x : ℝ), |x| ≤ 2 → x ∈ Icc ((m : ℝ) * s) (((m : ℝ) + 1) * s) →
      m ∈ Finset.Icc (-(K : ℤ)) K := by
    intro m x hx hm
    have h1 := abs_le.1 hx
    have h2 : (m : ℝ) ≤ 2 / s := by
      rw [le_div_iff₀ hs]
      exact hm.1.trans h1.2
    have h3 : -(2 / s) - 1 ≤ (m : ℝ) := by
      have : -2 / s ≤ (m : ℝ) + 1 := by
        rw [div_le_iff₀ hs]
        exact h1.1.trans hm.2
      rw [neg_div] at this
      linarith
    rw [Finset.mem_Icc]
    constructor
    · have : (-(K : ℤ) : ℝ) ≤ m := by
        push_cast
        linarith
      exact_mod_cast this
    · have : (m : ℝ) ≤ ((K : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast this
  exact Finset.mem_product.2 ⟨key _ _ ((Complex.abs_re_le_norm z).trans hz) hre,
    key _ _ ((Complex.abs_im_le_norm z).trans hz) him⟩

/-- The rational centre of the square `q` of side `2 ^ m`. -/
def cp (m : ℤ) (q : ℤ × ℤ) : ℚ × ℚ := (((q.1 : ℚ) + 1 / 2) * 2 ^ m, ((q.2 : ℚ) + 1 / 2) * 2 ^ m)

lemma ratPoint_cp (m : ℤ) (q : ℤ × ℤ) : MoT.Sfc.ratPoint (cp m q) = centre ((2 : ℝ) ^ m) q := by
  unfold MoT.Sfc.ratPoint cp centre
  congr 1 <;> push_cast <;> rfl

lemma ratPoint_scaled (m : ℤ) (p z : ℚ × ℚ) :
    MoT.Sfc.ratPoint ((p.1 - z.1) / 2 ^ m, (p.2 - z.2) / 2 ^ m) =
      ((((2 : ℝ) ^ m : ℝ)) : ℂ)⁻¹ * (MoT.Sfc.ratPoint p - MoT.Sfc.ratPoint z) := by
  rw [← Complex.ofReal_inv]
  apply Complex.ext
  · rw [Complex.re_ofReal_mul, Complex.sub_re]
    show (((p.1 - z.1) / 2 ^ m : ℚ) : ℝ) = ((2 : ℝ) ^ m)⁻¹ * ((p.1 : ℝ) - (z.1 : ℝ))
    push_cast
    rw [div_eq_inv_mul]
  · rw [Complex.im_ofReal_mul, Complex.sub_im]
    show (((p.2 - z.2) / 2 ^ m : ℚ) : ℝ) = ((2 : ℝ) ^ m)⁻¹ * ((p.2 : ℝ) - (z.2 : ℝ))
    push_cast
    rw [div_eq_inv_mul]

end MoT.Pf.S23_P7
