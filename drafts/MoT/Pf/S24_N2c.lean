import MoT.Pf.S24_N2b
import MoT.POIA

/-!
# Number 24.N2, third part: the occupation time as a sum over the gaps

Before the inverse clock `T_w` the occupation time of the set near the minima is the sum over the gaps with labels `≤ w` of the
occupation time of the excursion in the gap, because the simultaneous running minima have Lebesgue measure zero.
-/

set_option autoImplicit false

noncomputable section

namespace MoT.Pf.S24_N2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev MoT.Sec24N2 MoT.Pf.S24_N1 MoT.Pf.S02_B6b

instance : IsLocallyFiniteMeasure leb :=
  ⟨fun x => ⟨Iic (x + 1), Iic_mem_nhds (lt_add_one x), by rw [leb_Iic]; exact ENNReal.coe_lt_top⟩⟩

/-! ## The gaps and their labels -/

variable {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0}

/-- The clock does not move on an interval without points of `F`. -/
lemma clock_const (h : IsClock F l) {x y : ℝ≥0} (hxy : x ≤ y) (hF : ∀ t ∈ Icc x y, t ∉ F) : l x = l y := by
  set A : Set ℝ≥0 := Icc x y ∩ {t | l t = l x} with hA
  have hAc : IsClosed A := isClosed_Icc.inter (isClosed_eq h.cont continuous_const)
  have hne : A.Nonempty := ⟨x, ⟨le_rfl, hxy⟩, rfl⟩
  have hbd : BddAbove A := ⟨y, fun t ht => ht.1.2⟩
  have hs : sSup A ∈ A := hAc.csSup_mem hne hbd
  set s := sSup A with hsdef
  rcases eq_or_lt_of_le hs.1.2 with e | hlt
  · rw [← e]; exact hs.2.symm
  have hsF := hF s hs.1
  rw [h.supp] at hsF
  push Not at hsF
  obtain ⟨ε, hε, hle⟩ := hsF
  have h1 : l (s + ε) = l s :=
    le_antisymm (hle.trans (h.mono tsub_le_self)) (h.mono (le_add_of_nonneg_right zero_le))
  have h2 : min (s + ε) y ∈ A := by
    refine ⟨⟨le_min (hs.1.1.trans (le_add_of_nonneg_right zero_le)) hxy, min_le_right _ _⟩, ?_⟩
    change l (min (s + ε) y) = l x
    refine le_antisymm ?_ ?_
    · exact (h.mono (min_le_left _ _)).trans_eq (h1.trans hs.2)
    · exact h.mono (le_min (hs.1.1.trans (le_add_of_nonneg_right zero_le)) hxy)
  exact absurd (le_csSup hbd h2) (not_le.2 (lt_min (lt_add_of_pos_right s hε) hlt))

/-- A label with a jump of the inverse clock is the label of a gap. -/
lemma isGap_label (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) {v : ℝ≥0} (hv : v ∈ gapLabels l) :
    IsGap F (invL l v) (invR l v) := by
  set a := invL l v with ha
  set b := invR l v with hb
  have hab : a < b := hv
  have hla : l a = v := l_invL h v
  have hlb : l b = v := l_invR h v
  have hmid : ∀ t, a ≤ t → t ≤ b → l t = v := fun t h1 h2 =>
    le_antisymm ((h.mono h2).trans_eq hlb) (hla.symm.trans_le (h.mono h1))
  have hbmem : ∀ ε, 0 < ε → v < l (b + ε) := by
    intro ε hε
    have hne : {t | v < l t}.Nonempty := (h.top.eventually_gt_atTop v).exists
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne (show invR l v < b + ε from lt_add_of_pos_right b hε)
    exact lt_of_lt_of_le ht (h.mono htb.le)
  refine ⟨hab, ?_, ?_, fun t ht htF => ?_⟩
  · rcases eq_or_ne a 0 with e | e
    · rwa [e]
    refine (h.supp a).2 fun ε hε => ?_
    have h1 : a - ε < a := tsub_lt_self (pos_iff_ne_zero.2 e) hε
    have h2 : l (a - ε) < v := by
      refine lt_of_not_ge fun hc => ?_
      exact absurd (csInf_le (OrderBot.bddBelow _) (show a - ε ∈ {t | v ≤ l t} from hc)) (not_le.2 h1)
    exact h2.trans_le (hla.symm.trans_le (h.mono (le_add_of_nonneg_right zero_le)))
  · refine (h.supp b).2 fun ε hε => ?_
    exact ((h.mono tsub_le_self).trans_eq hlb).trans_lt (hbmem ε hε)
  · have hε : 0 < min (t - a) (b - t) := lt_min (tsub_pos_of_lt ht.1) (tsub_pos_of_lt ht.2)
    have h1 : a ≤ t - min (t - a) (b - t) := by
      refine le_tsub_of_add_le_left ?_
      exact (add_le_add_left (min_le_left _ _) a).trans_eq (tsub_add_cancel_of_le ht.1.le)
    have h2 : t + min (t - a) (b - t) ≤ b :=
      (add_le_add_right (min_le_right _ _) t).trans_eq (add_tsub_cancel_of_le ht.2.le)
    have h3 := (h.supp t).1 htF _ hε
    rw [hmid _ h1 (tsub_le_self.trans ht.2.le), hmid _ (ht.1.le.trans (le_add_of_nonneg_right zero_le)) h2] at h3
    exact lt_irrefl _ h3

/-- The inverse clock is a point of `F`. -/
lemma invR_mem (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) (w : ℝ≥0) : invR l w ∈ F := by
  set b := invR l w with hb
  rcases eq_or_ne b 0 with e | e
  · rwa [e]
  refine (h.supp b).2 fun ε hε => ?_
  have hne : {t | w < l t}.Nonempty := (h.top.eventually_gt_atTop w).exists
  obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne (show invR l w < b + ε from lt_add_of_pos_right b hε)
  exact ((h.mono tsub_le_self).trans_eq (l_invR h w)).trans_lt (lt_of_lt_of_le ht (h.mono htb.le))

/-- The label of a gap is the value of the clock at its end. -/
lemma label_of_gap (h : IsClock F l) {a b : ℝ≥0} (hg : IsGap F a b) : a = invL l (l b) ∧ b = invR l (l b) := by
  set v := l b with hv
  obtain ⟨m, ham, hmb⟩ := exists_between hg.lt
  have hin : Ioo a b ⊆ {t | l t = l m} := by
    intro t ht
    rcases le_total t m with htm | hmt
    · exact clock_const h htm fun s hs => hg.empty s ⟨ht.1.trans_le hs.1, hs.2.trans_lt hmb⟩
    · exact (clock_const h hmt fun s hs => hg.empty s ⟨ham.trans_le hs.1, hs.2.trans_lt ht.2⟩).symm
  have hcl : Icc a b ⊆ {t | l t = l m} := by
    rw [← closure_Ioo hg.lt.ne]
    exact closure_minimal hin (isClosed_eq h.cont continuous_const)
  have hmid : ∀ t, a ≤ t → t ≤ b → l t = v := fun t h1 h2 =>
    (hcl ⟨h1, h2⟩).trans (hcl (right_mem_Icc.2 hg.lt.le)).symm
  have hla : l a = v := hmid a le_rfl hg.lt.le
  constructor
  · refine le_antisymm ?_ (csInf_le (OrderBot.bddBelow _) (show a ∈ {t | v ≤ l t} from hla.ge))
    refine le_csInf ⟨a, hla.ge⟩ fun t ht => le_of_not_gt fun hta => ?_
    have hε : 0 < min (a - t) (b - a) := lt_min (tsub_pos_of_lt hta) (tsub_pos_of_lt hg.lt)
    have h1 : t ≤ a - min (a - t) (b - a) := by
      refine le_tsub_of_add_le_left ?_
      exact (add_le_add_left (min_le_left _ _) t).trans_eq (tsub_add_cancel_of_le hta.le)
    have h2 : a + min (a - t) (b - a) ≤ b :=
      (add_le_add_right (min_le_right _ _) a).trans_eq (add_tsub_cancel_of_le hg.lt.le)
    have h3 := (h.supp a).1 hg.left _ hε
    rw [hmid _ (le_add_of_nonneg_right zero_le) h2] at h3
    exact absurd (h3.trans_le' (ht.trans (h.mono h1))) (lt_irrefl _)
  · have hne : {t | v < l t}.Nonempty := (h.top.eventually_gt_atTop v).exists
    refine le_antisymm (le_csInf hne fun t ht => le_of_not_gt fun htb => ?_)
      (le_of_forall_gt_imp_ge_of_dense fun t hbt => ?_)
    · exact absurd (lt_of_lt_of_le ht (h.mono htb.le)) (lt_irrefl _)
    · have hε : 0 < min (t - b) (b - a) := lt_min (tsub_pos_of_lt hbt) (tsub_pos_of_lt hg.lt)
      have h1 : a ≤ b - min (t - b) (b - a) := by
        refine le_tsub_of_add_le_left ?_
        exact (add_le_add_left (min_le_right _ _) a).trans_eq (tsub_add_cancel_of_le hg.lt.le)
      have h2 : b + min (t - b) (b - a) ≤ t :=
        (add_le_add_right (min_le_left _ _) b).trans_eq (add_tsub_cancel_of_le hbt.le)
      have h3 := (h.supp b).1 hg.right _ hε
      rw [hmid _ h1 tsub_le_self] at h3
      exact csInf_le (OrderBot.bddBelow _) (show t ∈ {s | v < l s} from h3.trans_le (h.mono h2))

/-! ## Translation -/

lemma leb_preimage_add {a : ℝ≥0} {A : Set ℝ≥0} (hA : MeasurableSet A) (ha : A ⊆ Ioi a) :
    leb ((fun u => a + u) ⁻¹' A) = leb A := by
  have e : Real.toNNReal ⁻¹' ((fun u => a + u) ⁻¹' A) ∩ Ici 0 = (fun x => x + (a : ℝ)) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ici]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, add_nonneg h2 a.coe_nonneg⟩
      rwa [Real.toNNReal_add h2 a.coe_nonneg, Real.toNNReal_coe, add_comm]
    · rintro ⟨h1, h2⟩
      have h3 := NNReal.coe_lt_coe.2 (ha h1 : a < (x + a).toNNReal)
      rw [Real.coe_toNNReal _ h2] at h3
      have hx : 0 ≤ x := by linarith
      refine ⟨?_, hx⟩
      rwa [Real.toNNReal_add hx a.coe_nonneg, Real.toNNReal_coe, add_comm] at h1
  rw [leb_apply (hA.preimage (measurable_const_add a)), leb_apply hA, e, measure_preimage_add_right]

/-! ## The excursion in a gap -/

/-- The occupation time of an excursion near its own running minima. -/
def rexc (q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : ℝ≥0∞ := leb (nearMin q.1 1 ∩ Iio q.2)

lemma rexc_le (q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : rexc q ≤ q.2 :=
  (measure_mono (inter_subset_right.trans Iio_subset_Iic_self)).trans_eq (leb_Iic _)

lemma rexc_ne_top (q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : rexc q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.coe_ne_top (rexc_le q)

lemma measurable_rexc : Measurable rexc := by
  have : SFinite leb := by unfold leb; infer_instance
  have h : MeasurableSet {p : (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) × ℝ≥0 | p.2 ∈ nearMin p.1.1 1 ∩ Iio p.1.2} :=
    (measurableSet_near.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).inter
      (measurableSet_lt measurable_snd (measurable_snd.comp measurable_fst))
  exact measurable_measure_prodMk_left h

lemma measurableSet_near_one (z : C(ℝ≥0, ℝ × ℝ)) : MeasurableSet (nearMin z 1) :=
  measurableSet_near.preimage (measurable_prodMk_left (x := z))

lemma rexc_gapMark {z : C(ℝ≥0, ℝ × ℝ)} {a b : ℝ≥0} (ha : a ∈ simMin z) (hab : a ≤ b) :
    rexc (toC (piece z a b), b - a) = leb (nearMin z 1 ∩ Ioo a b) := by
  have hc : Continuous (piece z a b) :=
    (z.continuous.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const
  set e : C(ℝ≥0, ℝ × ℝ) := toC (piece z a b) with he
  have hev : ∀ u, u ≤ b - a → e u = z (a + u) - z a := fun u hu => by
    rw [he, toC, dif_pos hc]
    change z (a + min u (b - a)) - z a = _
    rw [min_eq_left hu]
  have key : ∀ u, u ≤ b - a → (u ∈ nearMin e 1 ↔ a + u ∈ nearMin z 1) := by
    intro u hu
    constructor
    · intro h r hr
      rcases le_total r a with hra | har
      · have h1 := h 0 zero_le
        rw [hev u hu, hev 0 zero_le] at h1
        simp only [Prod.fst_sub, Prod.snd_sub, add_zero, sub_self, Prod.fst_zero, Prod.snd_zero, sub_zero] at h1
        have h2 := ha r hra
        exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
      · have hru : r - a ≤ u := tsub_le_iff_left.2 hr
        have h1 := h _ hru
        rw [hev u hu, hev _ (hru.trans hu), add_tsub_cancel_of_le har] at h1
        simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using h1
    · intro h r hr
      have h1 := h (a + r) (add_le_add_right hr a)
      rw [hev u hu, hev r (hr.trans hu)]
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right] using h1
  have hA : MeasurableSet (nearMin z 1 ∩ Ioo a b) := (measurableSet_near_one z).inter measurableSet_Ioo
  rw [← leb_preimage_add hA (inter_subset_right.trans Ioo_subset_Ioi_self)]
  have e2 : (fun u => a + u) ⁻¹' (nearMin z 1 ∩ Ioo a b) = (nearMin e 1 ∩ Iio (b - a)) \ {0} := by
    ext u
    simp only [mem_preimage, mem_inter_iff, mem_Ioo, mem_diff, mem_Iio, mem_singleton_iff, lt_add_iff_pos_right,
      pos_iff_ne_zero, lt_tsub_iff_left]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨(key u (le_tsub_of_add_le_left h3.le)).2 h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨(key u (le_tsub_of_add_le_left h3.le)).1 h1, h2, h3⟩
  have h0 : leb {(0 : ℝ≥0)} = 0 := by
    rw [leb_apply (measurableSet_singleton _)]
    refine measure_mono_null (fun x hx => ?_) (Real.volume_singleton (a := 0))
    exact le_antisymm (Real.toNNReal_eq_zero.1 hx.1) hx.2
  rw [e2, measure_diff_null h0]
  rfl

/-! ## The sum over the gaps -/

/-- The mark function of the label interval `[0,w]`. -/
def fw (w : ℝ≥0) (x : ℝ≥0 × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) : ℝ≥0∞ := (Iic w).indicator 1 x.1 * rexc x.2

lemma measurable_fw (w : ℝ≥0) : Measurable (fw w) :=
  ((measurable_const.indicator measurableSet_Iic).comp measurable_fst).mul (measurable_rexc.comp measurable_snd)

lemma leb_near_eq_sum {z : C(ℝ≥0, ℝ × ℝ)} {l : ℝ≥0 → ℝ≥0} (h : IsClock (simMin z) l) {w : ℝ≥0}
    (hnull : leb (simMin z ∩ Iic (invR l w)) = 0) :
    leb (nearMin z 1 ∩ Iic (invR l w)) =
      ∫⁻ x, fw w x ∂markMeasure (gapLabels l) (gapMark l z) := by
  set F := simMin z with hF
  have h0 : (0 : ℝ≥0) ∈ F := zero_mem_simMin z
  have hc : IsClosed F := isClosed_simMinC z
  set J : Set ℝ≥0 := gapLabels l ∩ Iic w with hJ
  set I : ℝ≥0 → Set ℝ≥0 := fun v => nearMin z 1 ∩ Ioo (invL l v) (invR l v) with hI
  have hgap : ∀ v ∈ gapLabels l, IsGap F (invL l v) (invR l v) := fun v hv => isGap_label h h0 hv
  have hlv : ∀ v, ∀ t ∈ Ioo (invL l v) (invR l v), l t = v := fun v t ht =>
    le_antisymm ((h.mono ht.2.le).trans_eq (l_invR h v)) ((l_invL h v).symm.trans_le (h.mono ht.1.le))
  have hdisj : ∀ v v', v ≠ v' → Disjoint (Ioo (invL l v) (invR l v)) (Ioo (invL l v') (invR l v')) := by
    intro v v' hne
    exact Set.disjoint_left.2 fun t ht ht' => hne ((hlv v t ht).symm.trans (hlv v' t ht'))
  have hJc : J.Countable := by
    refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun v => Ioo (invL l v) (invR l v))
      (fun v _ v' _ hne => hdisj v v' hne) (fun _ _ => isOpen_Ioo) fun v hv => ?_
    exact nonempty_Ioo.2 hv.1
  have hdiff : (nearMin z 1 ∩ Iic (invR l w)) \ F = ⋃ v ∈ J, I v := by
    ext s
    simp only [mem_diff, mem_inter_iff, mem_Iic, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨⟨hsn, hsT⟩, hsF⟩
      have hne1 : (F ∩ Iic s).Nonempty := ⟨0, h0, mem_Iic.2 zero_le⟩
      have hne2 : (F ∩ Ici s).Nonempty := ⟨invR l w, invR_mem h h0 w, hsT⟩
      have ha : sSup (F ∩ Iic s) ∈ F ∩ Iic s := (hc.inter isClosed_Iic).csSup_mem hne1 ⟨s, fun _ h => h.2⟩
      have hb : sInf (F ∩ Ici s) ∈ F ∩ Ici s := (hc.inter isClosed_Ici).csInf_mem hne2 (OrderBot.bddBelow _)
      set a := sSup (F ∩ Iic s) with had
      set b := sInf (F ∩ Ici s) with hbd
      have has : a < s := lt_of_le_of_ne ha.2 fun e => hsF (e ▸ ha.1)
      have hsb : s < b := lt_of_le_of_ne hb.2 fun e => hsF (e ▸ hb.1)
      have hg : IsGap F a b := by
        refine ⟨has.trans hsb, ha.1, hb.1, fun x hx hxF => ?_⟩
        rcases le_total x s with h' | h'
        · exact absurd (le_csSup ⟨s, fun _ h => h.2⟩ (show x ∈ F ∩ Iic s from ⟨hxF, h'⟩)) (not_le.2 hx.1)
        · exact absurd (csInf_le (OrderBot.bddBelow _) (show x ∈ F ∩ Ici s from ⟨hxF, h'⟩)) (not_le.2 hx.2)
      obtain ⟨e1, e2⟩ := label_of_gap h hg
      have hbT : b ≤ invR l w := csInf_le (OrderBot.bddBelow _) ⟨invR_mem h h0 w, hsT⟩
      refine ⟨l b, ⟨?_, ?_⟩, hsn, ?_, ?_⟩
      · change invL l (l b) < invR l (l b)
        rw [← e1, ← e2]; exact hg.lt
      · exact (h.mono hbT).trans_eq (l_invR h w)
      · rw [← e1]; exact has
      · rw [← e2]; exact hsb
    · rintro ⟨v, ⟨hv, hvw⟩, hsn, hs⟩
      refine ⟨⟨hsn, hs.2.le.trans ?_⟩, (hgap v hv).empty s hs⟩
      exact (strictMono_invR h).monotone hvw
  have h1 : leb (nearMin z 1 ∩ Iic (invR l w)) = leb (⋃ v ∈ J, I v) := by
    rw [← hdiff, measure_diff_null' (measure_mono_null
      (show nearMin z 1 ∩ Iic (invR l w) ∩ F ⊆ F ∩ Iic (invR l w) from fun _ h => ⟨h.2, h.1.2⟩) hnull)]
  have h2 : leb (⋃ v ∈ J, I v) = ∑' v : J, leb (I v) :=
    measure_biUnion hJc (fun v _ v' _ hne => (hdisj v v' hne).mono inter_subset_right inter_subset_right)
      fun v _ => (measurableSet_near_one z).inter measurableSet_Ioo
  have h3 : ∫⁻ x, fw w x ∂markMeasure (gapLabels l) (gapMark l z) = ∑' v : J, leb (I v) := by
    unfold markMeasure
    rw [lintegral_sum_measure]
    simp_rw [lintegral_dirac' _ (measurable_fw w)]
    have e1 : ∀ v : gapLabels l, fw w ((v : ℝ≥0), gapMark l z v) = (Iic w).indicator (fun v => leb (I v)) (v : ℝ≥0) := by
      intro v
      unfold fw
      by_cases hv : (v : ℝ≥0) ∈ Iic w
      · rw [indicator_of_mem hv, indicator_of_mem hv, Pi.one_apply, one_mul]
        exact rexc_gapMark (hgap v v.2).left (hgap v v.2).lt.le
      · rw [indicator_of_notMem hv, indicator_of_notMem hv, zero_mul]
    simp_rw [e1]
    rw [tsum_subtype (gapLabels l) ((Iic w).indicator fun v => leb (I v)), indicator_indicator,
      ← tsum_subtype J fun v => leb (I v)]
  rw [h1, h2, h3]

end MoT.Pf.S24_N2
