import MoT.Num.N14_EC
import MoT.Num.N14_ED
import MoT.Num.N14_Weyl
import MoT.Num.N14_Pin
import MoT.Anc_8_2
import MoT.S06P9B
import MoT.S15A1E
import MoT.S15A4K
import MoT.S15A6I
import MoT.SRO3B

/-! # For a chord and an independent field, the normalized counts satisfy the countable condition -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Anc6 MoT.Anc8 MoT.S08A MoT.Sk15

variable {γ w : ℝ}

/-- The masses at the left ends of the gaps with `ν_h > ε`, without the normalization. -/
def gapMeas (γ : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) : Measure ℝ :=
  Measure.sum (fun g : bigGaps γ E h ε => Measure.dirac g.1.1)

theorem countMeas_eq_cm (γ w : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) :
    countMeas γ w E h ε = cm (aExp γ w) (bankK γ w) (gapMeas γ E h) ε := rfl

theorem gapMeas_anti (γ : ℝ) (E : Set ℝ) (h : HField) (ε ε' : ℝ) (_ : 0 < ε) (hle : ε ≤ ε') :
    gapMeas γ E h ε' ≤ gapMeas γ E h ε := by
  refine Measure.le_iff.2 fun s hs => ?_
  have hsub : bigGaps γ E h ε' ⊆ bigGaps γ E h ε := fun g hg =>
    ⟨hg.1, (ENNReal.ofReal_le_ofReal hle).trans_lt hg.2⟩
  simp only [gapMeas, Measure.sum_apply _ hs]
  exact ENNReal.tsum_comp_le_tsum_of_injective (Set.inclusion_injective hsub)
    (fun g : bigGaps γ E h ε => Measure.dirac g.1.1 s)

/-- The same masses through the listed excursions. -/
def listMeas (γ : ℝ) (p : Stage × HField) (ε : ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ =>
    if Rep p.1 n ∧ ENNReal.ofReal ε < qLen γ p.2 (Ioo (posAt p.1 (gapStart p.1 (rt n))) (posAt p.1 (gapEnd p.1 (rt n))))
    then Measure.dirac (posAt p.1 (gapStart p.1 (rt n))) else 0

theorem countList_eq_cm (γ w ε : ℝ) (p : Stage × HField) :
    countList γ w ε p = cm (aExp γ w) (bankK γ w) (listMeas γ p) ε := rfl

theorem cm_list_eq_gap {p : Stage × HField} (h : Chord p.1) (γ w ε : ℝ) :
    cm (aExp γ w) (bankK γ w) (listMeas γ p) ε = cm (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) p.2) ε := by
  rw [← countList_eq_cm, ← countMeas_eq_cm, countMeas_eq_countList h]

theorem CCond.congr {α K : ℝ} {ν ν' : ℝ → Measure ℝ} {B : ℚ} (e : ∀ ε, cm α K ν ε = cm α K ν' ε)
    (C : CCond α K ν B) : CCond α K ν' B := by
  have h : ∀ y b : ℝ, lsup α K ν' y b = lsup α K ν y b := fun y b => by simp only [lsup, e]
  refine ⟨fun y b h1 h2 h3 => ?_, fun N n => ?_, ?_⟩
  · simp only [h, ← e]; exact C.lim y b h1 h2 h3
  · simpa only [h] using C.cont N n
  · simpa only [h] using C.bdd

/-- `eq:tails` for the left bank, with the constant `bankK`. -/
theorem tail_left (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    0 < bankK γ w ∧ ∀ ε : ℝ, 0 < ε → (tailOf γ w (.bank .left) ε).toReal = bankK γ w * ε ^ (-aExp γ w) := by
  obtain ⟨K, k0, k1, -, -, hT⟩ := S04C2B.tail_gauge hγ hw hw' (.len .left)
  have hc : -wedgeDrift γ w = cExp γ w := by
    have := hγ.1.ne'; unfold wedgeDrift cExp; field_simp; ring
  have hr : -wedgeDrift γ w / Anc.Gauge.rate γ (.len .left) = aExp γ w := by
    rw [hc]
    have := hγ.1.ne'
    simp only [Anc.Gauge.rate, cExp, aExp]; field_simp
  have hK : bankK γ w = K.toReal := by
    have h1 := hT 1 one_pos
    rw [Real.one_rpow, ENNReal.ofReal_one, mul_one] at h1
    unfold bankK
    rw [← hc]
    exact congrArg ENNReal.toReal h1
  refine ⟨hK ▸ ENNReal.toReal_pos k0.ne' k1.ne, fun ε hε => ?_⟩
  change (beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < Anc.Gauge.total γ (.len .left) h}).toReal = _
  rw [hT ε hε, hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), hK]

theorem aExp_pos (hγ : γ ∈ Ioo 0 2) (hw' : w < γ ^ 2 / 2) : 0 < aExp γ w := by
  have h0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have : 2 * w / γ ^ 2 < 1 := (div_lt_one h0).2 (by linarith)
  unfold aExp; linarith

/-- The counts below `x_T` have the clock as their limit. -/
theorem tendsto_of_clock (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Stage} (h : Chord a) {T : ℝ≥0}
    (hT : T ∈ zeros a) {hf : HField} {c : ℝ} {f : ArcGap a T → HField}
    (hbank : ∀ g, bankTotal γ (f g) .left = qLen γ (shift hf c) (Ioo g.p g.q))
    {lam : ℝ≥0 → ℝ≥0} (lc : Continuous lam) (la : Antitone lam) (l0 : lam T = 0)
    (lflat : ∀ g : ArcGap a T, ∀ v ∈ Icc g.1.1 g.1.2, lam v = lam g.1.1)
    (hb : BackClock γ w f (.bank .left) lam) :
    ∃ k0 : ℝ, 0 < k0 ∧ ∀ y b : ℝ, 0 < y → y ≤ b → b < pos a T →
      Tendsto (fun ε => cm (aExp γ w) (bankK γ w) (gapMeas γ (contacts a) hf) ε (Ico y b)) (𝓝[>] 0)
        (𝓝 (ENNReal.ofReal (k0 * posClock a T lam y - k0 * posClock a T lam b))) := by
  obtain ⟨hK, htail⟩ := tail_left hγ hw hw'
  set κ : ℝ := Real.exp (γ / 2 * c) with hκd
  have hκ : 0 < κ := Real.exp_pos _
  set k0 : ℝ := (κ ^ aExp γ w)⁻¹ with hk0d
  have hk0 : 0 < k0 := by rw [hk0d]; exact inv_pos.2 (Real.rpow_pos_of_pos hκ _)
  refine ⟨k0, hk0, fun y b y0 hyb' hbT => ?_⟩
  have hyT : y ≤ pos a T := hyb'.trans hbT.le
  set S : ℝ≥0 → ℝ → Set (ArcGap a T) := fun v ε =>
    {g | v ≤ g.1.1 ∧ ENNReal.ofReal ε < Anc6.Size.of γ (.bank .left) (f g)} with hS
  have hfin : ∀ v ε, 0 < ε → (S v ε).Finite := fun v ε hε => (hb.1 ε hε).subset fun g hg => hg.2
  have hφ : Tendsto (fun ε => κ * ε) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => κ * ε) (𝓝 0) (𝓝 (κ * 0)) := tendsto_id.const_mul κ
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hκ hε
  have hlim : ∀ t : ℝ, t ≤ pos a T → Tendsto (fun ε => ((S (firstAt a t) (κ * ε)).ncard : ℝ) /
      (tailOf γ w (.bank .left) (κ * ε)).toReal) (𝓝[>] 0) (𝓝 (lam (firstAt a t))) := by
    intro t ht
    exact (hb.2.tendsto_at ⟨zero_le, (firstAt_mem h hT ht).2.2⟩).comp hφ
  have hcount : ∀ ε : ℝ, 0 < ε → countMeas γ w (contacts a) hf ε (Ico y b) =
      ENNReal.ofReal (k0 * (((S (firstAt a y) (κ * ε)).ncard : ℝ) / (tailOf γ w (.bank .left) (κ * ε)).toReal -
        ((S (firstAt a b) (κ * ε)).ncard : ℝ) / (tailOf γ w (.bank .left) (κ * ε)).toReal)) := by
    intro ε hε
    have hκε : 0 < κ * ε := mul_pos hκ hε
    have hbig : ∀ g : ArcGap a T, ENNReal.ofReal (κ * ε) < Anc6.Size.of γ (.bank .left) (f g) ↔
        ENNReal.ofReal ε < qLen γ hf (Ioo g.p g.q) := by
      intro g
      change ENNReal.ofReal (κ * ε) < bankTotal γ (f g) .left ↔ _
      rw [hbank g, S15A4.qLen_shift, ← hκd, ENNReal.ofReal_mul hκ.le]
      exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hκ).ne' ENNReal.ofReal_ne_top
    set A : Set (ArcGap a T) := S (firstAt a y) (κ * ε) \ S (firstAt a b) (κ * ε) with hA
    have hsub : S (firstAt a b) (κ * ε) ⊆ S (firstAt a y) (κ * ε) := by
      intro g hg
      refine ⟨?_, hg.2⟩
      have hb' := (firstAt_le_iff h hT hbT.le g.2.1.left).1 hg.1
      exact (firstAt_le_iff h hT hyT g.2.1.left).2 (hyb'.trans hb')
    have hAfin : A.Finite := (hfin _ _ hκε).subset diff_subset
    have hAmem : ∀ g : ArcGap a T, g ∈ A ↔ (g.p ∈ Ico y b) ∧ ENNReal.ofReal ε < qLen γ hf (Ioo g.p g.q) := by
      intro g
      have e1 := firstAt_le_iff h hT hyT g.2.1.left
      have e2 := firstAt_le_iff h hT hbT.le g.2.1.left
      have ep : pos a g.1.1 = g.p := rfl
      rw [ep] at e1 e2
      simp only [hA, hS, mem_diff, mem_setOf_eq, mem_Ico, e1, e2, hbig g, not_and]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, not_le.1 fun h4 => h3 h4 h2⟩, h2⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨h1, h3⟩, fun h4 => absurd h4 (not_le.2 h2)⟩
    let F : A → bigGaps γ (contacts a) hf ε := fun g =>
      ⟨(g.1.p, g.1.q), realGap_of_arcGap h g.1, ((hAmem g.1).1 g.2).2⟩
    have hF : Function.Injective F := fun g g' e =>
      Subtype.ext (arcGap_p_injective h (congrArg (fun x => x.1.1) e))
    have hsum : ∑' g : bigGaps γ (contacts a) hf ε, (Ico y b).indicator (1 : ℝ → ℝ≥0∞) g.1.1 =
        (A.ncard : ℝ≥0∞) := by
      rw [← hF.tsum_eq]
      · have : ∀ g : A, (Ico y b).indicator (1 : ℝ → ℝ≥0∞) (F g).1.1 = 1 := fun g =>
          indicator_of_mem ((hAmem g.1).1 g.2).1 _
        simp only [this]
        rw [ENNReal.tsum_set_one, ← hAfin.cast_ncard_eq]
        rfl
      · intro x hx
        have hx1 : x.1.1 ∈ Ico y b := mem_of_indicator_ne_zero hx
        have hr : x.1.2 ≤ pos a T := by
          refine not_lt.1 fun hlt => ?_
          have hT0 : 0 < T := by
            refine pos_iff_ne_zero.2 fun h0 => ?_
            rw [h0, pos_zero h] at hbT
            exact absurd (hbT.trans_le' (y0.le.trans hyb')) (lt_irrefl _)
          exact Set.disjoint_left.1 x.2.1.2.2.2.2 ⟨hx1.2.trans hbT, hlt⟩ (pos_mem_contacts h hT0 hT)
        obtain ⟨g, gp, gq⟩ := exists_arcGap h hT x.2.1 hr
        have hg : g ∈ A := (hAmem g).2 ⟨gp ▸ hx1, by rw [gp, gq]; exact x.2.2⟩
        exact ⟨⟨g, hg⟩, Subtype.ext (Prod.ext gp gq)⟩
    rw [countMeas_apply _ _ _ _ _ measurableSet_Ico, hsum]
    have hn : (A.ncard : ℝ) = ((S (firstAt a y) (κ * ε)).ncard : ℝ) - ((S (firstAt a b) (κ * ε)).ncard : ℝ) := by
      rw [hA, ncard_diff hsub (hfin _ _ hκε), Nat.cast_sub (ncard_le_ncard hsub (hfin _ _ hκε))]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (show 0 ≤ countConst γ w ε by
      unfold countConst; exact div_nonneg (Real.rpow_nonneg hε.le _) hK.le), hn]
    congr 1
    have e : countConst γ w ε = k0 / (tailOf γ w (.bank .left) (κ * ε)).toReal := by
      rw [htail _ hκε, Real.rpow_neg hκε.le, Real.mul_rpow hκ.le hε.le, countConst, hk0d]
      have h1 := (Real.rpow_pos_of_pos hκ (aExp γ w)).ne'
      have h2 := (Real.rpow_pos_of_pos hε (aExp γ w)).ne'
      field_simp
    rw [e]; ring
  have eH : k0 * posClock a T lam y - k0 * posClock a T lam b = k0 * ((lam (firstAt a y) : ℝ) - lam (firstAt a b)) := by
    rw [posClock, posClock, min_eq_left hyT, min_eq_left hbT.le, mul_sub]
  rw [eH]
  refine (ENNReal.tendsto_ofReal (((hlim y hyT).sub (hlim b hbT.le)).const_mul k0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← countMeas_eq_cm, hcount ε hε]

/-- The counts below `x_T` satisfy the countable condition. -/
theorem ccond_of_clock (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Stage} (h : Chord a) {T : ℝ≥0}
    (hT : T ∈ zeros a) {hf : HField} {c : ℝ} {f : ArcGap a T → HField}
    (hbank : ∀ g, bankTotal γ (f g) .left = qLen γ (shift hf c) (Ioo g.p g.q))
    {lam : ℝ≥0 → ℝ≥0} (lc : Continuous lam) (la : Antitone lam) (l0 : lam T = 0)
    (lflat : ∀ g : ArcGap a T, ∀ v ∈ Icc g.1.1 g.1.2, lam v = lam g.1.1)
    (hb : BackClock γ w f (.bank .left) lam) {B : ℚ} (hB : (B : ℝ) < pos a T) :
    CCond (aExp γ w) (bankK γ w) (gapMeas γ (contacts a) hf) B := by
  obtain ⟨k0, hk0, H⟩ := tendsto_of_clock hγ hw hw' h hT hbank lc la l0 lflat hb
  exact ccond_of_tendsto (H := fun y => k0 * posClock a T lam y)
    (continuous_const.mul (posClock_continuous h hT lc la l0 lflat))
    (fun x y hxy => mul_le_mul_of_nonneg_left (posClock_antitone h hT la hxy) hk0.le) fun y b y0 hyb hbB =>
    H y b (Rat.cast_pos.2 y0) (Rat.cast_le.2 hyb) ((Rat.cast_le.2 hbB).trans_lt hB)

/-- Some count is positive in the limit, once the clock is positive at the start. -/
theorem lsup_ne_zero_of_clock (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {a : Stage} (h : Chord a)
    {T : ℝ≥0} (hT : T ∈ zeros a) {hf : HField} {c : ℝ} {f : ArcGap a T → HField}
    (hbank : ∀ g, bankTotal γ (f g) .left = qLen γ (shift hf c) (Ioo g.p g.q))
    {lam : ℝ≥0 → ℝ≥0} (lc : Continuous lam) (la : Antitone lam) (l0 : lam T = 0)
    (lflat : ∀ g : ArcGap a T, ∀ v ∈ Icc g.1.1 g.1.2, lam v = lam g.1.1)
    (hb : BackClock γ w f (.bank .left) lam) (hpos : 0 < lam 0) :
    ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ (b : ℝ) < pos a T ∧
      lsup (aExp γ w) (bankK γ w) (gapMeas γ (contacts a) hf) y b ≠ 0 := by
  obtain ⟨k0, hk0, H⟩ := tendsto_of_clock hγ hw hw' h hT hbank lc la l0 lflat hb
  have hc := posClock_continuous h hT lc la l0 lflat
  have hT0 : 0 < T := pos_iff_ne_zero.2 fun h0 => by rw [h0] at l0; exact hpos.ne' l0
  have hX : 0 < pos a T := by
    have := pos_lt h hT0 (zero_mem_zeros h) hT
    rwa [pos_zero h] at this
  have h0z : firstAt a 0 = 0 :=
    le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨zero_mem_zeros h, (pos_zero h).ge⟩) zero_le
  have e0 : posClock a T lam 0 = lam 0 := by rw [posClock, min_eq_left hX.le, h0z]
  have hTT : firstAt a (pos a T) = T := by
    obtain ⟨h1, h2, h3⟩ := firstAt_mem h hT le_rfl
    exact le_antisymm h3 (le_of_pos_le h hT h1 h2)
  have eX : posClock a T lam (pos a T) = 0 := by rw [posClock, min_self, hTT, l0, NNReal.coe_zero]
  have hl0 : (0 : ℝ) < lam 0 := by exact_mod_cast hpos
  set half : ℝ := (lam 0 : ℝ) / 2 with hh
  have hhalf : 0 < half := by positivity
  obtain ⟨y, y0, hyX, hy⟩ : ∃ y : ℚ, 0 < y ∧ (y : ℝ) < pos a T ∧ half < (posClock a T lam y : ℝ) := by
    have ho : IsOpen {y : ℝ | half < (posClock a T lam y : ℝ)} :=
      isOpen_lt continuous_const (hc)
    have hm : (0 : ℝ) ∈ {y : ℝ | half < (posClock a T lam y : ℝ)} := by
      show half < (posClock a T lam 0 : ℝ)
      rw [e0]; linarith
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 ho 0 hm
    obtain ⟨y, y1, y2⟩ := exists_rat_btwn (lt_min δ0 hX)
    refine ⟨y, Rat.cast_pos.1 y1, y2.trans_le (min_le_right _ _), hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos y1]
    exact y2.trans_le (min_le_left _ _)
  obtain ⟨b, hyb, hbX, hbh⟩ : ∃ b : ℚ, y ≤ b ∧ (b : ℝ) < pos a T ∧ (posClock a T lam b : ℝ) < half := by
    have ho : IsOpen {b : ℝ | (posClock a T lam b : ℝ) < half} :=
      isOpen_lt (hc) continuous_const
    have hm : pos a T ∈ {b : ℝ | (posClock a T lam b : ℝ) < half} := by
      show (posClock a T lam (pos a T) : ℝ) < half
      rw [eX]; simpa using hhalf
    obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 ho _ hm
    obtain ⟨b, b1, b2⟩ := exists_rat_btwn (max_lt hyX (sub_lt_self (pos a T) δ0))
    refine ⟨b, Rat.cast_le.1 ((le_max_left _ _).trans b1.le), b2, hδ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.2 b2)]
    have := (le_max_right _ _).trans_lt b1
    linarith
  refine ⟨y, b, y0, hyb, hbX, ?_⟩
  have e := ((H y b (Rat.cast_pos.2 y0) (Rat.cast_le.2 hyb) hbX).comp tendsto_ek).limsup_eq
  rw [lsup]
  refine ne_of_eq_of_ne e (ENNReal.ofReal_pos.2 ?_).ne'
  rw [← mul_sub]
  exact mul_pos hk0 (sub_pos.2 (hbh.trans hy))

/-- A positive clock forces two excursions. -/
theorem two_gaps {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 1) {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (hg : Lev.GapClock β F ℓ) {t : ℝ≥0}
    (ht : 0 < ℓ t) : ∃ a b c d : ℝ≥0, Lev.IsGap F a b ∧ Lev.IsGap F c d ∧ b ≤ t ∧ d ≤ t ∧ a < c := by
  have h2 : ∃ δ : ℝ, 1 < Lev.gapCount F δ t := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    have h1 : Tendsto (fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β * Lev.gapCount F δ t) (𝓝[>] 0) (𝓝 (ℓ t : ℝ)) :=
      (tendstoLocallyUniformlyOn_univ.2 hg).tendsto_at (mem_univ t)
    have hΓ : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith [hβ.2])
    have h3 : Tendsto (fun δ : ℝ => Real.Gamma (1 - β) * δ ^ β) (𝓝[>] 0) (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 β (Or.inr hβ.1.le)).tendsto.const_mul (Real.Gamma (1 - β)))
      rw [Real.zero_rpow hβ.1.ne', mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h4 : (ℓ t : ℝ) ≤ 0 := by
      refine le_of_tendsto_of_tendsto h1 h3 ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have h5 : (Lev.gapCount F δ t : ℝ) ≤ 1 := by exact_mod_cast hcon δ
      exact mul_le_of_le_one_right (mul_nonneg hΓ.le (Real.rpow_nonneg (le_of_lt hδ) _)) h5
    exact absurd (NNReal.coe_pos.2 ht) (not_lt.2 h4)
  obtain ⟨δ, hδ⟩ := h2
  rw [Lev.gapCount] at hδ
  obtain ⟨g, g', hg1, hg2, hne⟩ := (one_lt_ncard_iff (finite_of_ncard_pos (by omega))).1 hδ
  have hl : g.1 ≠ g'.1 := by
    intro e
    refine hne (Prod.ext e ?_)
    rcases lt_trichotomy g.2 g'.2 with h | h | h
    · exact absurd hg1.1.right (hg2.1.empty _ ⟨e ▸ hg1.1.lt, h⟩)
    · exact h
    · exact absurd hg2.1.right (hg1.1.empty _ ⟨e ▸ hg2.1.lt, h⟩)
  rcases lt_or_gt_of_ne hl with h | h
  · exact ⟨g.1, g.2, g'.1, g'.2, hg1.1, hg2.1, hg1.2.1, hg2.2.1, h⟩
  · exact ⟨g'.1, g'.2, g.1, g.2, hg2.1, hg1.1, hg2.2.1, hg1.2.1, h⟩

/-- The time at which the clock passes `u`, read on the rational times. -/
def clockAt (ℓm : ℝ≥0 → Stage → ℝ≥0) (u : ℝ≥0) (a : Stage) : ℝ≥0 :=
  (⨅ (k : ℕ) (_ : u < ℓm (rt k) a), (rt k : ℝ≥0∞)).toNNReal

theorem measurable_clockAt {ℓm : ℝ≥0 → Stage → ℝ≥0} (hm : ∀ t, Measurable (ℓm t)) (u : ℝ≥0) :
    Measurable (clockAt ℓm u) := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun k => ?_)
  have e : (fun a : Stage => ⨅ (_ : u < ℓm (rt k) a), (rt k : ℝ≥0∞)) =
      fun a => if a ∈ {a : Stage | u < ℓm (rt k) a} then (rt k : ℝ≥0∞) else ⊤ := by
    funext a
    by_cases ha : u < ℓm (rt k) a <;> simp [ha]
  rw [e]
  exact Measurable.ite (measurableSet_lt measurable_const (hm _)) measurable_const measurable_const

theorem clockAt_eq {ℓm : ℝ≥0 → Stage → ℝ≥0} {u : ℝ≥0} {a : Stage} {ℓ : ℝ≥0 → ℝ≥0} {F : Set ℝ≥0} (hc : Lev.IsClock F ℓ)
    (e : ∀ k, ℓm (rt k) a = ℓ (rt k)) : clockAt ℓm u a = Lev.invR ℓ u := by
  obtain ⟨t1, ht1⟩ := (hc.top.eventually_gt_atTop u).exists
  have key : (⨅ (k : ℕ) (_ : u < ℓm (rt k) a), (rt k : ℝ≥0∞)) = (Lev.invR ℓ u : ℝ≥0∞) := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun x hx => ?_) (le_iInf₂ fun k hk => ?_)
    · obtain ⟨y, hy1, hy2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hx
      obtain ⟨t, ht, hty⟩ := exists_lt_of_csInf_lt (s := {t | u < ℓ t}) ⟨t1, ht1⟩ (ENNReal.coe_lt_coe.1 hy1)
      obtain ⟨k, h1, h2⟩ := exists_rt_btwn hty
      have hk : u < ℓm (rt k) a := by rw [e]; exact lt_of_lt_of_le ht (hc.mono h1.le)
      exact (iInf₂_le k hk).trans ((ENNReal.coe_le_coe.2 h2.le).trans hy2.le)
    · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) (by rw [e] at hk; exact hk))
  rw [clockAt, key, ENNReal.toNNReal_coe]

/-- The chord with an independent free field is the chordal experiment of Section 8. -/
theorem chord_pair_free (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {ℓ : Stage → ℝ≥0 → ℝ≥0} (hℓ : MoT.Sk15.ContactClock γ w ℓ)
    {μ : Measure HField} (hμ : S03F1.IsFree hWin S03F1.kerH μ id) :
    ChordPair γ w ((fwdLaw γ w).prod μ) Prod.fst (fun ω => ℓ ω.1) (fun ω => (S15A6.addLog (w / γ) ω).2) := by
  have := S15A1.prob_fwd hγ.1 w
  have := hμ.prob
  refine ⟨measurable_fst, ?_, ?_, ?_⟩
  · rw [Measure.map_fst_prod, measure_univ, one_smul]; rfl
  · refine (Measure.quasiMeasurePreserving_fst.ae hℓ.clock).mono fun ω h => ⟨h.1, ?_⟩
    have e : 1 / 2 - w / γ ^ 2 = (1 - 2 * w / γ ^ 2) / 2 := by ring
    rw [e]; exact h.2
  · have hG : S03F1.IsFree hWin S03F1.kerH ((fwdLaw γ w).prod μ) Prod.snd := by
      refine ⟨inferInstance, measurable_snd.aemeasurable, fun φ hφ => ?_⟩
      have h2 := hμ.char φ hφ
      have h3 := integral_prod_mul (μ := fwdLaw γ w) (ν := μ) (fun _ => (1 : ℂ)) (fun G : HField => cis (G φ))
      simp only [one_mul, integral_const, probReal_univ, one_smul] at h3
      exact h3.trans h2
    have hi : ProbabilityTheory.Indep (MeasurableSpace.comap (Prod.fst : Stage × HField → Stage) inferInstance)
        (MeasurableSpace.comap (Prod.snd : Stage × HField → HField) inferInstance) ((fwdLaw γ w).prod μ) :=
      (ProbabilityTheory.indepFun_prod (μ := fwdLaw γ w) (ν := μ) measurable_id measurable_id)
    have hm : LocallyIntegrableOn (fun z : ℂ => -(w / γ) * Real.log ‖z‖) (points hWin) := by
      simpa using S11S1.locInt_logs (-(w / γ)) 0 0
    exact S11S1.free_terminal measurable_fst.comap_le hG measurable_snd hi hm (ae_of_all _ fun _ => rfl)

theorem isFree_fieldR {R : ℝ} (hR : 0 < R) : S03F1.IsFree hWin S03F1.kerH (fieldR R) id :=
  (S03S2.free_pinned .half (isPin_foldedCircle hR)).2

theorem isFree_gfH : S03F1.IsFree hWin S03F1.kerH S15A6.gfH id :=
  (S03S2.free_pinned .half S03F1.semi_isPin).2

/-- **The condition holds almost surely**, for the chord and `G - (w/γ) log` with an independent free field `G`,
and the counts are positive at arbitrarily small points. -/
theorem ae_ccond_free (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    {μ : Measure HField} (hμ : S03F1.IsFree hWin S03F1.kerH μ id) :
    ∀ᵐ p ∂(fwdLaw γ w).prod μ, Chord p.1 ∧
      (∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) B) ∧
      ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
        lsup (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) y b ≠ 0 := by
  have := S15A1.prob_fwd hγ.1 w
  have := hμ.prob
  obtain ⟨ℓ, hℓ⟩ := S15A1.ex_clock hγ hw hw'
  have E := chord_pair_free hγ hw hℓ hμ
  set P := (fwdLaw γ w).prod μ with hP
  have haL : Measurable (S15A6.addLog (w / γ)) :=
    measurable_fst.prodMk ((S11S1.measurable_add_const _).comp measurable_snd)
  set ℓm : ℝ≥0 → Stage → ℝ≥0 := fun t => (hℓ.meas t).mk _ with hℓm
  have hℓmm : ∀ t, Measurable (ℓm t) := fun t => (hℓ.meas t).measurable_mk
  have hℓe : ∀ᵐ a ∂fwdLaw γ w, ∀ k, ℓ a (rt k) = ℓm (rt k) a := ae_all_iff.2 fun k => (hℓ.meas (rt k)).ae_eq_mk
  have hch : ∀ᵐ a ∂fwdLaw γ w, Chord a :=
    ae_chord (k := γ ^ 2) (w := w) (by have := hγ.1; positivity) (by nlinarith [hγ.1, hγ.2]) hw
  set β : ℝ := (1 - 2 * w / γ ^ 2) / 2 with hβd
  have hβ : β ∈ Ioo (0 : ℝ) 1 := by
    have h1 := aExp_pos hγ hw'
    have h2 : 0 < 2 * w / γ ^ 2 := div_pos (by linarith) (pow_pos hγ.1 2)
    unfold aExp at h1
    exact ⟨by rw [hβd]; linarith, by rw [hβd]; linarith⟩
  set Good : Stage → Prop := fun a => Chord a ∧ (∀ k, ℓ a (rt k) = ℓm (rt k) a) ∧ Lev.IsClock (zeros a) (ℓ a) ∧
    Lev.GapClock β (zeros a) (ℓ a) with hGood
  have hgood : ∀ᵐ a ∂fwdLaw γ w, Good a := by
    filter_upwards [hch, hℓe, hℓ.clock] with a h1 h2 h3
    exact ⟨h1, h2, h3.1, h3.2⟩
  have hgoodP : ∀ᵐ p ∂P, Good p.1 := Measure.quasiMeasurePreserving_fst.ae hgood
  obtain ⟨ρ, -, hρ⟩ := SRO3.exists_unit_test
  -- what `anc_8_2` gives at the label `u`
  set Data : ℝ≥0 → Stage × HField → Prop := fun u p =>
    ∃ (c : ℝ) (f : ArcGap p.1 (Lev.invR (ℓ p.1) u) → HField) (lam : ℝ≥0 → ℝ≥0),
      (∀ g, bankTotal γ (f g) .left = qLen γ (shift (S15A6.addLog (w / γ) p).2 c) (Ioo g.p g.q)) ∧
      Continuous lam ∧ Antitone lam ∧ lam (Lev.invR (ℓ p.1) u) = 0 ∧
      (∀ g : ArcGap p.1 (Lev.invR (ℓ p.1) u), ∀ v ∈ Icc g.1.1 g.1.2, lam v = lam g.1.1) ∧
      BackClock γ w f (.bank .left) lam ∧ 0 < lam 0 with hData
  have tr : ∀ u : ℝ≥0, 0 < u → ∀ S : Set (Stage × HField), MeasurableSet S →
      (∀ p : Stage × HField, Good p.1 → Data u p → p ∈ S) → ∀ᵐ p ∂P, p ∈ S := by
    intro u hu S hS himp
    obtain ⟨Ω', mΩ', P', q, r, Λ, e, hq, -, -, hae⟩ :=
      (anc_8_2 hγ hw hw' (Ω := Stage × HField) (P := P)).1 Prod.fst (fun p => ℓ p.1)
        (fun p => (S15A6.addLog (w / γ) p).2) E u ρ hu hρ
    have hP' : ∀ᵐ ω' ∂P', q ω' ∈ S := by
      filter_upwards [hae, hq.quasiMeasurePreserving.ae hgoodP] with ω' h1 h2
      refine himp _ h2 ?_
      obtain ⟨hC, -, hc, hgap⟩ := h2
      obtain ⟨-, hex, hall⟩ := h1
      choose F x y hF using hex
      obtain ⟨hsits, ⟨lam, lc, la, l0, llab, hback⟩, hbank⟩ := hall F x y hF
      have hflat : ∀ g : ArcGap (q ω').1 (Lev.invR (ℓ (q ω').1) u), ∀ v ∈ Icc g.1.1 g.1.2,
          lam v = lam g.1.1 := fun g v hv => by
        refine NNReal.coe_injective ?_
        rw [llab g v hv, llab g g.1.1 ⟨le_rfl, g.2.1.lt.le⟩]
      have hℓu : 0 < ℓ (q ω').1 (Lev.invR (ℓ (q ω').1) u) := by
        rw [(S08I.invR_spec hc _).1]; exact hu
      obtain ⟨g1, g2, g3, g4, G, G', k1, k2, k3⟩ := two_gaps hβ hgap hℓu
      let A : ArcGap (q ω').1 (Lev.invR (ℓ (q ω').1) u) := ⟨(g1, g2), G, k1⟩
      let A' : ArcGap (q ω').1 (Lev.invR (ℓ (q ω').1) u) := ⟨(g3, g4), G', k2⟩
      have hlt : lab (r ω') (e ω' A') < lab (r ω') (e ω' A) := (hsits.order A' A).1 k3
      have hpos : 0 < lam 0 := by
        have h5 : (lam g3 : ℝ) < lam g1 := by
          rw [llab A' g3 ⟨le_rfl, G'.lt.le⟩, llab A g1 ⟨le_rfl, G.lt.le⟩]; exact hlt
        have h6 : lam g3 < lam g1 := by exact_mod_cast h5
        exact lt_of_le_of_lt zero_le (h6.trans_le (la zero_le))
      exact ⟨_, _, lam, fun g => (hbank g).1, lc, la, l0, hflat, hback _, hpos⟩
    rw [← hq.map_eq]
    exact (ae_map_iff hq.measurable.aemeasurable hS).2 hP'
  have hQm : ∀ B : ℚ, MeasurableSet {p : Stage × HField | CCond (aExp γ w) (bankK γ w) (listMeas γ p) B} := by
    intro B
    refine measurableSet_ccond (ν := listMeas γ) B fun k y b => ?_
    exact (Measure.measurable_coe measurableSet_Ico).comp (measurable_countList γ w (ek k))
  have hlm : ∀ y b : ℚ, MeasurableSet {p : Stage × HField | lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} := by
    intro y b
    have hm : Measurable fun p => lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b :=
      Measurable.limsup fun k => (Measure.measurable_coe measurableSet_Ico).comp (measurable_countList γ w (ek k))
    exact (hm (measurableSet_singleton 0)).compl
  -- the two readings at one point of the model with the chord
  have hcm : ∀ (p : Stage × HField), Chord p.1 → ∀ y b : ℝ,
      lsup (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) y b =
        lsup (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) (S15A6.addLog (w / γ) p).2) y b := by
    intro p hC y b
    simp only [lsup, cm_list_eq_gap (p := S15A6.addLog (w / γ) p) hC γ w]
    rfl
  have hn : ∀ (n : ℕ) (B : ℚ), ∀ᵐ p ∂P, (B : ℝ) < posAt p.1 (clockAt ℓm (n + 1 : ℕ) p.1) →
      CCond (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) B := by
    intro n B
    have h1 : MeasurableSet {p : Stage × HField | (B : ℝ) < posAt p.1 (clockAt ℓm (n + 1 : ℕ) p.1)} :=
      measurableSet_lt measurable_const ((measurable_posAt (measurable_clockAt hℓmm _)).comp measurable_fst)
    refine tr ((n + 1 : ℕ) : ℝ≥0) (by positivity) _ (MeasurableSet.imp h1 (haL (hQm B))) ?_
    rintro p ⟨hC, he, hc, -⟩ ⟨c, f, lam, hbank, lc, la, l0, hflat, hback, -⟩ hB
    have hT : clockAt ℓm (n + 1 : ℕ) p.1 = Lev.invR (ℓ p.1) ((n + 1 : ℕ) : ℝ≥0) := clockAt_eq hc fun k => (he k).symm
    have hz : Lev.invR (ℓ p.1) ((n + 1 : ℕ) : ℝ≥0) ∈ zeros p.1 := (S08I.invR_spec hc _).2
    rw [posAt_eq hC, hT] at hB
    have C := ccond_of_clock hγ hw hw' hC hz (hf := (S15A6.addLog (w / γ) p).2) hbank lc la l0 hflat hback hB
    exact C.congr fun ε => (cm_list_eq_gap (p := S15A6.addLog (w / γ) p) hC γ w ε).symm
  have hz : ∀ k : ℕ, ∀ᵐ p ∂P, ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ (b : ℝ) < posAt p.1 (clockAt ℓm ((k : ℝ≥0) + 1)⁻¹ p.1) ∧
      lsup (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) y b ≠ 0 := by
    intro k
    set u : ℝ≥0 := ((k : ℝ≥0) + 1)⁻¹ with hud
    have hu : 0 < u := by rw [hud]; positivity
    set S : Set (Stage × HField) := {p | ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ (b : ℝ) < posAt p.1 (clockAt ℓm u p.1) ∧
      lsup (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) y b ≠ 0} with hSd
    have hS : MeasurableSet S := by
      have e : S = ⋃ (y : ℚ) (b : ℚ) (_ : 0 < y) (_ : y ≤ b),
          {p | (b : ℝ) < posAt p.1 (clockAt ℓm u p.1)} ∩
          S15A6.addLog (w / γ) ⁻¹' {p | lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} := by
        ext p; simp only [hSd, mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
      rw [e]
      refine .iUnion fun y => .iUnion fun b => .iUnion fun _ => .iUnion fun _ => ?_
      exact (measurableSet_lt measurable_const
        ((measurable_posAt (measurable_clockAt hℓmm _)).comp measurable_fst)).inter (haL (hlm y b))
    refine tr u hu S hS ?_
    rintro p ⟨hC, he, hc, -⟩ ⟨c, f, lam, hbank, lc, la, l0, hflat, hback, hpos⟩
    have hT : clockAt ℓm u p.1 = Lev.invR (ℓ p.1) u := clockAt_eq hc fun k => (he k).symm
    have hz : Lev.invR (ℓ p.1) u ∈ zeros p.1 := (S08I.invR_spec hc _).2
    obtain ⟨y, b, y0, yb, hb, hne⟩ := lsup_ne_zero_of_clock hγ hw hw' hC hz (hf := (S15A6.addLog (w / γ) p).2)
      hbank lc la l0 hflat hback hpos
    exact ⟨y, b, y0, yb, by rwa [posAt_eq hC, hT], ne_of_eq_of_ne (hcm p hC y b) hne⟩
  -- the statement under the model with the pinned field
  set N : ℚ → Set (Stage × HField) := fun x => {p | ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
    lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} with hNd
  have hNm : ∀ x, MeasurableSet (N x) := by
    intro x
    have e : N x = ⋃ (y : ℚ) (b : ℚ) (_ : 0 < y) (_ : y ≤ b) (_ : b < x),
        {p | lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} := by
      ext p; simp only [hNd, mem_setOf_eq, mem_iUnion, exists_prop]
    rw [e]
    exact .iUnion fun y => .iUnion fun b => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => hlm y b
  have hall : ∀ᵐ p ∂P, (∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) B) ∧
      ∀ x : ℚ, 0 < x → S15A6.addLog (w / γ) p ∈ N x := by
    filter_upwards [hgoodP, ae_all_iff.2 fun n => ae_all_iff.2 fun B => hn n B, ae_all_iff.2 hz] with p h1 h2 h3
    obtain ⟨hC, he, hc, -⟩ := h1
    refine ⟨fun B _ => ?_, fun x hx => ?_⟩
    · have htr := IGBlueprint.Lib.N8_3.Root.norm_atTop hC.shore.gen hC.shore.top
      obtain ⟨t0, ht0⟩ := eventually_atTop.1 (htr.eventually_gt_atTop (B : ℝ))
      obtain ⟨n, hn'⟩ := exists_nat_gt (ℓ p.1 t0 : ℝ)
      set u : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0) with hu
      have hz : Lev.invR (ℓ p.1) u ∈ zeros p.1 := (S08I.invR_spec hc u).2
      have ht : t0 < Lev.invR (ℓ p.1) u := by
        refine not_le.1 fun hle => ?_
        have h4 := hc.mono hle
        rw [(S08I.invR_spec hc u).1] at h4
        have h5 : ((n + 1 : ℕ) : ℝ) ≤ ℓ p.1 t0 := by exact_mod_cast h4
        push_cast at h5
        linarith
      refine h2 n B ?_
      rw [← hu, posAt_eq hC, clockAt_eq hc fun k => (he k).symm]
      have h6 := ht0 _ ht.le
      rw [eta_eq_pos hC hz, Complex.norm_real, Real.norm_of_nonneg
        (show (0 : ℝ) ≤ pos p.1 (Lev.invR (ℓ p.1) u) from hC.re_nonneg ((mem_zeros hC).1 hz))] at h6
      exact h6
    · have hx' : (0 : ℝ) < x := Rat.cast_pos.2 hx
      have hev : ∀ᶠ s in 𝓝 (0 : ℝ≥0), ‖p.1.η s‖ < x := by
        have h4 : Tendsto (fun s => ‖p.1.η s‖) (𝓝 (0 : ℝ≥0)) (𝓝 ‖p.1.η 0‖) := (hC.cont.tendsto 0).norm
        rw [hC.start, norm_zero] at h4
        exact h4.eventually_lt_const hx'
      obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 hev
      set t : ℝ≥0 := (δ / 2).toNNReal with htd
      have htR : (t : ℝ) = δ / 2 := Real.coe_toNNReal _ (by linarith)
      have t0 : 0 < t := Real.toNNReal_pos.2 (by linarith)
      have hℓt : 0 < ℓ p.1 t := by
        have h4 := (hc.supp 0).1 (zero_mem_zeros hC) t t0
        rwa [zero_tsub, zero_add, hc.zero] at h4
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ℓ p.1 t from NNReal.coe_pos.2 hℓt)
      set u : ℝ≥0 := ((k : ℝ≥0) + 1)⁻¹ with hud
      have huℓ : u < ℓ p.1 t := by
        rw [← NNReal.coe_lt_coe, hud]; push_cast; rwa [one_div] at hk
      have hTt : Lev.invR (ℓ p.1) u ≤ t := csInf_le (OrderBot.bddBelow _) huℓ
      have hz' : Lev.invR (ℓ p.1) u ∈ zeros p.1 := (S08I.invR_spec hc u).2
      obtain ⟨y, b, y0, yb, hb, hne⟩ := h3 k
      refine ⟨y, b, y0, yb, ?_, hne⟩
      rw [← hud, posAt_eq hC, clockAt_eq hc fun k => (he k).symm] at hb
      have h5 : ‖p.1.η (Lev.invR (ℓ p.1) u)‖ < x := by
        refine hδ ?_
        rw [NNReal.dist_eq, NNReal.coe_zero, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)]
        exact (NNReal.coe_le_coe.2 hTt).trans_lt (by rw [htR]; linarith)
      rw [eta_eq_pos hC hz', Complex.norm_real, Real.norm_of_nonneg
        (show (0 : ℝ) ≤ pos p.1 (Lev.invR (ℓ p.1) u) from hC.re_nonneg ((mem_zeros hC).1 hz'))] at h5
      exact Rat.cast_lt.1 (hb.trans h5)
  filter_upwards [hall, Measure.quasiMeasurePreserving_fst.ae hch] with p h1 h2
  exact ⟨h2, h1.1, h1.2⟩

/-- The same, read on the gaps of the field with the log, for `G = G_R`. -/
theorem ae_ccond_pin (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R), Chord p.1 ∧
      (∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w)
        (gapMeas γ (contacts p.1) (S15A6.addLog (w / γ) p).2) B) ∧
      ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
        lsup (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) (S15A6.addLog (w / γ) p).2) y b ≠ 0 := by
  filter_upwards [ae_ccond_free hγ hw hw' (isFree_fieldR hR)] with p ⟨h2, C, h3⟩
  have ec : ∀ ε, cm (aExp γ w) (bankK γ w) (listMeas γ (S15A6.addLog (w / γ) p)) ε =
      cm (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) (S15A6.addLog (w / γ) p).2) ε := fun ε =>
    cm_list_eq_gap (p := S15A6.addLog (w / γ) p) h2 γ w ε
  refine ⟨h2, fun B hB => (C B hB).congr ec, fun x hx => ?_⟩
  obtain ⟨y, b, y0, yb, bx, hne⟩ := h3 x hx
  refine ⟨y, b, y0, yb, bx, ne_of_eq_of_ne ?_ hne⟩
  simp only [lsup, ec]

/-- The same for the field of the model, `G_1 - (w/γ) log`. -/
theorem ae_ccond (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)), Chord p.1 ∧
      (∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) p.2) B) ∧
      ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
        lsup (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) p.2) y b ≠ 0 := by
  have := S15A1.prob_fwd hγ.1 w
  have := (isFree_gfH).prob
  have hmp := S15A6.addLog_mp hγ hw (w / γ)
  have hch : ∀ᵐ a ∂fwdLaw γ w, Chord a :=
    ae_chord (k := γ ^ 2) (w := w) (by have := hγ.1; positivity) (by nlinarith [hγ.1, hγ.2]) hw
  have hQm : ∀ B : ℚ, MeasurableSet {p : Stage × HField | CCond (aExp γ w) (bankK γ w) (listMeas γ p) B} := by
    intro B
    refine measurableSet_ccond (ν := listMeas γ) B fun k y b => ?_
    exact (Measure.measurable_coe measurableSet_Ico).comp (measurable_countList γ w (ek k))
  have hlm : ∀ y b : ℚ, MeasurableSet {p : Stage × HField | lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} := by
    intro y b
    have hm : Measurable fun p => lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b :=
      Measurable.limsup fun k => (Measure.measurable_coe measurableSet_Ico).comp (measurable_countList γ w (ek k))
    exact (hm (measurableSet_singleton 0)).compl
  have hmod : ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)), (∀ B : ℚ, 0 < B →
      CCond (aExp γ w) (bankK γ w) (listMeas γ p) B) ∧ ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
        lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0 := by
    have hm : MeasurableSet {p : Stage × HField | (∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (listMeas γ p) B) ∧
        ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
          lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} := by
      have e : {p : Stage × HField | (∀ B : ℚ, 0 < B → CCond (aExp γ w) (bankK γ w) (listMeas γ p) B) ∧
          ∀ x : ℚ, 0 < x → ∃ y b : ℚ, 0 < y ∧ y ≤ b ∧ b < x ∧
            lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} =
          (⋂ (B : ℚ) (_ : 0 < B), {p | CCond (aExp γ w) (bankK γ w) (listMeas γ p) B}) ∩
            ⋂ (x : ℚ) (_ : 0 < x), ⋃ (y : ℚ) (b : ℚ) (_ : 0 < y) (_ : y ≤ b) (_ : b < x),
              {p | lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b ≠ 0} := by
        ext p; simp only [mem_setOf_eq, mem_inter_iff, mem_iInter, mem_iUnion, exists_prop]
      rw [e]
      exact (MeasurableSet.iInter fun B => .iInter fun _ => hQm B).inter (.iInter fun x => .iInter fun _ =>
        .iUnion fun y => .iUnion fun b => .iUnion fun _ => .iUnion fun _ => .iUnion fun _ => hlm y b)
    rw [← hmp.map_eq]
    refine (ae_map_iff hmp.measurable.aemeasurable hm).2 ?_
    exact (ae_ccond_free hγ hw hw' isFree_gfH).mono fun p hp => ⟨hp.2.1, hp.2.2⟩
  have hch' : ∀ᵐ p ∂(fwdLaw γ w).prod (modelH (w / γ)), Chord p.1 := by
    have h1 : SFinite (modelH (w / γ)) := by unfold modelH; infer_instance
    exact Measure.quasiMeasurePreserving_fst.ae hch
  filter_upwards [hmod, hch'] with p h1 h2
  have el : ∀ y b : ℝ, lsup (aExp γ w) (bankK γ w) (listMeas γ p) y b =
      lsup (aExp γ w) (bankK γ w) (gapMeas γ (contacts p.1) p.2) y b := by
    intro y b
    simp only [lsup, cm_list_eq_gap h2 γ w]
  refine ⟨h2, fun B hB => (h1.1 B hB).congr fun ε => cm_list_eq_gap h2 γ w ε, fun x hx => ?_⟩
  obtain ⟨y, b, y0, yb, bx, hne⟩ := h1.2 x hx
  exact ⟨y, b, y0, yb, bx, ne_of_eq_of_ne (el y b).symm hne⟩

end MoT.N14
