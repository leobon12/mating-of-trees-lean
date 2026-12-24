import IGBlueprint.Lib.N36_2FinBlo
import IGBlueprint.S76QuantumData
import MoT.Pf.S02_Gap
import MoT.Pf.S02_B6b
import MoT.Pf.S17_N1a
import MoT.LevConeDef
import MoT.SfcSides

/-!
# 24.N1b1, part A: the components of the future half, their times, and the labels of the gaps (paths only)

`Tm η V`: the times `u ≥ 0` at which the curve is in the component `V`. `Frame η F`: what 22.C1 says at the time zero, for one curve. Then
* `Frame.ae_mem`: up to the times on the cut, the times in `V` are the open interval of `V`, so its area is the length of the interval;
* `Frame.vol_eq`: a record time is the sum of the lengths of the intervals before it;
* `Frame.firstIn_lt`: the outward curve enters the components in the order of the intervals;
* `Labels`: a list of all gaps, labelled by the clock at the closing times.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.Lev MoT.Sfc
open scoped NNReal ENNReal unitInterval

namespace MoT.S24N1C

/-! ## Gaps and labels -/

section Labels

variable {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} {a b : ℝ≥0}

/-- The clock at the closing time is a label with the ends of the gap, and it is positive. -/
theorem gap_label (h : IsClock F ℓ) (h0 : 0 ∈ F) (hz : invR ℓ 0 = 0) (g : IsGap F a b) :
    ℓ b ∈ gapLabels ℓ ∧ a = invL ℓ (ℓ b) ∧ b = invR ℓ (ℓ b) ∧ 0 < ℓ b := by
  obtain ⟨h1, h2, h3⟩ := (Pf.S02_Gap.isGap_iff h h0 a b).1 g
  refine ⟨h1, h2, h3, pos_iff_ne_zero.2 fun e => ?_⟩
  rw [e, hz] at h3
  exact not_lt_zero (h3 ▸ g.lt)

theorem label_le (h : IsClock F ℓ) (h0 : 0 ∈ F) (g : IsGap F a b) (s : ℝ≥0) : ℓ b ≤ s ↔ b ≤ invR ℓ s := by
  have h3 := ((Pf.S02_Gap.isGap_iff h h0 a b).1 g).2.2
  constructor
  · intro hs
    rw [h3]
    exact (Pf.S02_B6b.strictMono_invR h).monotone hs
  · intro hs
    exact (h.mono hs).trans_eq (Pf.S02_B6b.l_invR h s)

/-- A label with a gap comes from a gap. -/
theorem label_gap (h : IsClock F ℓ) (h0 : 0 ∈ F) {s : ℝ≥0} (hs : s ∈ gapLabels ℓ) :
    IsGap F (invL ℓ s) (invR ℓ s) ∧ ℓ (invR ℓ s) = s := by
  have e := Pf.S02_B6b.l_invR h s
  exact ⟨(Pf.S02_Gap.isGap_iff h h0 _ _).2 (by rw [e]; exact ⟨hs, rfl, rfl⟩), e⟩

theorem invR_mem (h : IsClock F ℓ) (s : ℝ≥0) : invR ℓ s ∈ F := by
  rw [h.supp]
  intro ε hε
  have h1 : s < ℓ (invR ℓ s + ε) := Pf.S02_Gap.lt_clock_of_invR_lt h (lt_add_of_pos_right _ hε)
  exact ((h.mono tsub_le_self).trans_eq (Pf.S02_B6b.l_invR h s)).trans_lt h1

theorem zero_mem_simMin (z : ℝ≥0 → ℝ × ℝ) : (0 : ℝ≥0) ∈ simMin z := fun s hs => by
  rw [nonpos_iff_eq_zero.1 hs]; exact ⟨le_rfl, le_rfl⟩

end Labels

/-! ## The components -/

/-- The open future half on the sphere. -/
def Half (η : Contour) : Region := onSphere (win (future η 0))

/-- The times after zero in `V`. -/
def Tm (η : Contour) (V : Region) : Set ℝ≥0 := {u | pt (η.η u) ∈ V}

/-- 22.C1 at the time zero, for one curve, and the null cut. -/
structure Frame (η : Contour) (F : Set ℝ≥0) : Prop where
  proper : η.proper
  facts : ContourFacts η
  null : volume (η.η ⁻¹' cut η 0) = 0
  recs : F = (⋃ (V : Region) (_ : IsComp (Half η) V), Ioo (sInf (Tm η V)) (sSup (Tm η V)))ᶜ
  gap : ∀ V, IsComp (Half η) V → BddAbove (Tm η V) ∧ IsGap F (sInf (Tm η V)) (sSup (Tm η V))
  disj : ∀ V V', IsComp (Half η) V → IsComp (Half η) V' → V ≠ V' →
    Disjoint (Ioo (sInf (Tm η V)) (sSup (Tm η V))) (Ioo (sInf (Tm η V')) (sSup (Tm η V')))

variable {η : Contour} {F : Set ℝ≥0} {V V' : Region}

theorem isOpen_half (η : Contour) : IsOpen (Half η) := OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior

theorem comp_open (hV : IsComp (Half η) V) : IsOpen V := by
  obtain ⟨z, -, rfl⟩ := hV; exact (isOpen_half η).connectedComponentIn

theorem comp_sub (hV : IsComp (Half η) V) : V ⊆ Half η := by
  obtain ⟨z, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _

theorem comp_eq (hV : IsComp (Half η) V) (hV' : IsComp (Half η) V') {p : Sph} (h : p ∈ V) (h' : p ∈ V') : V = V' := by
  obtain ⟨z, -, rfl⟩ := hV
  obtain ⟨w, -, rfl⟩ := hV'
  rw [connectedComponentIn_eq h, connectedComponentIn_eq h']

theorem mem_half {z : ℂ} : pt z ∈ Half η ↔ z ∈ interior (future η 0) :=
  ⟨fun ⟨w, hw, e⟩ => (OnePoint.coe_injective e : w = z) ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem pole_not_mem (hV : IsComp (Half η) V) : pole ∉ V := fun h => by
  obtain ⟨w, -, e⟩ := comp_sub hV h
  exact OnePoint.coe_ne_infty w e

namespace Frame

variable (G : Frame η F)
include G

theorem not_cut (hV : IsComp (Half η) V) {z : ℂ} (hz : pt z ∈ V) : z ∉ cut η 0 := by
  rw [G.facts.cut_future 0]
  exact fun h => h.2 (mem_half.1 (comp_sub hV hz))

theorem zero_not_mem (hV : IsComp (Half η) V) : pt (η.η 0) ∉ V := fun h =>
  G.not_cut hV h ⟨⟨0, self_mem_Iic, rfl⟩, ⟨0, self_mem_Ici, rfl⟩⟩

/-- A time in a component is positive. -/
theorem pos_of_mem (hV : IsComp (Half η) V) {t : ℝ} (ht : pt (η.η t) ∈ V) : 0 < t := by
  by_contra h
  exact G.not_cut hV ht ⟨⟨t, not_lt.1 h, rfl⟩, interior_subset (mem_half.1 (comp_sub hV ht))⟩

/-- A time off the cut is in a component. -/
theorem exists_comp {t : ℝ} (h0 : 0 < t) (ht : η.η t ∉ cut η 0) : ∃ V, IsComp (Half η) V ∧ pt (η.η t) ∈ V := by
  have hf : η.η t ∈ future η 0 := ⟨t, h0.le, rfl⟩
  have hi : pt (η.η t) ∈ Half η := mem_half.2 (by
    by_contra h
    exact ht (by rw [G.facts.cut_future 0]; exact ⟨subset_closure hf, h⟩))
  exact ⟨_, ⟨_, hi, rfl⟩, mem_connectedComponentIn hi⟩

theorem open_tm (hV : IsComp (Half η) V) : IsOpen (Tm η V) :=
  (comp_open hV).preimage (OnePoint.continuous_coe.comp (G.proper.1.comp NNReal.continuous_coe))

/-- The times in a component are inside its open interval. -/
theorem mem_Ioo (hV : IsComp (Half η) V) {u : ℝ≥0} (hu : u ∈ Tm η V) : u ∈ Ioo (sInf (Tm η V)) (sSup (Tm η V)) := by
  have h0 : 0 < u := NNReal.coe_pos.1 (G.pos_of_mem hV hu)
  have ho := (G.open_tm hV).mem_nhds hu
  obtain ⟨a, ha, haV⟩ := exists_Ioc_subset_of_mem_nhds ho ⟨0, h0⟩
  obtain ⟨b, hb, hbV⟩ := exists_Ico_subset_of_mem_nhds ho ⟨u + 1, lt_add_one u⟩
  obtain ⟨a', h1, h2⟩ := exists_between ha
  obtain ⟨b', h3, h4⟩ := exists_between hb
  exact ⟨(csInf_le (OrderBot.bddBelow _) (haV ⟨h1, h2.le⟩)).trans_lt h2,
    h3.trans_le (le_csSup (G.gap V hV).1 (hbV ⟨h3.le, h4⟩))⟩

theorem eq_of_Ioo (hV : IsComp (Half η) V) (hV' : IsComp (Half η) V') {u : ℝ≥0} (h : u ∈ Ioo (sInf (Tm η V)) (sSup (Tm η V)))
    (h' : u ∈ Ioo (sInf (Tm η V')) (sSup (Tm η V'))) : V = V' :=
  by_contra fun hne => disjoint_left.1 (G.disj V V' hV hV' hne) h h'

/-- Every gap of the records is the interval of a component. -/
theorem exists_of_gap {a b : ℝ≥0} (g : IsGap F a b) : ∃ V, IsComp (Half η) V ∧ sInf (Tm η V) = a ∧ sSup (Tm η V) = b := by
  obtain ⟨u, hu⟩ := exists_between g.lt
  have h := g.empty u hu
  rw [G.recs, notMem_compl_iff] at h
  obtain ⟨V, hV, hm⟩ := mem_iUnion₂.1 h
  have g' := (G.gap V hV).2
  refine ⟨V, hV, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact not_lt.1 fun h => g.empty _ ⟨h, hm.1.trans hu.2⟩ g'.left
  · exact not_lt.1 fun h => g'.empty _ ⟨h, hu.1.trans hm.2⟩ g.left
  · exact not_lt.1 fun h => g'.empty _ ⟨hm.1.trans hu.2, h⟩ g.right
  · exact not_lt.1 fun h => g.empty _ ⟨hu.1.trans hm.2, h⟩ g'.right

/-! ## Lengths of the intervals -/

/-- Up to the times on the cut the curve is in `V` exactly during the interval of `V`. -/
theorem ae_mem (hV : IsComp (Half η) V) :
    {t : ℝ | pt (η.η t) ∈ V} =ᵐ[volume] Ioo ((sInf (Tm η V) : ℝ≥0) : ℝ) (sSup (Tm η V) : ℝ≥0) := by
  have hn : ∀ᵐ t : ℝ, η.η t ∉ cut η 0 := compl_mem_ae_iff.2 G.null
  filter_upwards [hn] with t ht
  refine propext ⟨fun h => ?_, fun h => ?_⟩
  · have h0 := G.pos_of_mem hV h
    have := G.mem_Ioo hV (u := ⟨t, h0.le⟩) h
    exact ⟨NNReal.coe_lt_coe.2 this.1, NNReal.coe_lt_coe.2 this.2⟩
  · have h0 : 0 < t := (NNReal.coe_nonneg _).trans_lt h.1
    obtain ⟨V', hV', hm⟩ := G.exists_comp h0 ht
    have e := G.eq_of_Ioo hV hV' (u := ⟨t, h0.le⟩) ⟨NNReal.coe_lt_coe.1 h.1, NNReal.coe_lt_coe.1 h.2⟩ (G.mem_Ioo hV' hm)
    exact e ▸ hm

theorem vol_mem (hV : IsComp (Half η) V) :
    volume {t : ℝ | pt (η.η t) ∈ V} = ((sSup (Tm η V) - sInf (Tm η V) : ℝ≥0) : ℝ≥0∞) := by
  rw [measure_congr (G.ae_mem hV), Real.volume_Ioo, ← NNReal.coe_sub (G.gap V hV).2.lt.le, ENNReal.ofReal_coe_nnreal]

/-- **A record time is the sum of the intervals before it**, for every list of the components without repetition. -/
theorem vol_eq {N : Set ℕ} [DecidablePred (· ∈ N)] {U : ℕ → Region} (hU : ∀ n ∈ N, IsComp (Half η) (U n))
    (hall : ∀ V, IsComp (Half η) V → ∃! n, n ∈ N ∧ U n = V) {T : ℝ≥0} (hT : T ∈ F) :
    (T : ℝ≥0∞) = ∑' n, if n ∈ N ∧ sSup (Tm η (U n)) ≤ T then
      ((sSup (Tm η (U n)) - sInf (Tm η (U n)) : ℝ≥0) : ℝ≥0∞) else 0 := by
  classical
  set J : ℕ → Set ℝ := fun n => if n ∈ N ∧ sSup (Tm η (U n)) ≤ T then
    Ioo ((sInf (Tm η (U n)) : ℝ≥0) : ℝ) (sSup (Tm η (U n)) : ℝ≥0) else ∅ with hJ
  have e : (⋃ n, J n) =ᵐ[volume] Ioo (0 : ℝ) T := by
    have hn : ∀ᵐ t : ℝ, η.η t ∉ cut η 0 := compl_mem_ae_iff.2 G.null
    filter_upwards [hn] with t ht
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨n, hm⟩ := mem_iUnion.1 h
      simp only [hJ] at hm
      split_ifs at hm with hc
      · exact ⟨(NNReal.coe_nonneg _).trans_lt hm.1, hm.2.trans_le (NNReal.coe_le_coe.2 hc.2)⟩
      · exact hm.elim
    · obtain ⟨V, hV, hm⟩ := G.exists_comp h.1 ht
      obtain ⟨n, ⟨hnN, rfl⟩, -⟩ := hall V hV
      have h1 := G.mem_Ioo hV (u := ⟨t, h.1.le⟩) hm
      have h2 : sSup (Tm η (U n)) ≤ T := not_lt.1 fun hlt =>
        (G.gap _ hV).2.empty T ⟨h1.1.trans (NNReal.coe_lt_coe.1 h.2), hlt⟩ hT
      refine mem_iUnion.2 ⟨n, ?_⟩
      simp only [hJ]
      rw [ite_eq_left ⟨hnN, h2⟩]
      exact ⟨NNReal.coe_lt_coe.2 h1.1, NNReal.coe_lt_coe.2 h1.2⟩
  have hd : Pairwise fun n m => Disjoint (J n) (J m) := by
    intro n m hnm
    refine disjoint_left.2 fun t h h' => ?_
    simp only [hJ] at h h'
    split_ifs at h h' with hc hc'
    · have h0 : 0 ≤ t := (NNReal.coe_nonneg _).trans h.1.le
      have := G.eq_of_Ioo (hU n hc.1) (hU m hc'.1) (u := ⟨t, h0⟩) ⟨NNReal.coe_lt_coe.1 h.1, NNReal.coe_lt_coe.1 h.2⟩
        ⟨NNReal.coe_lt_coe.1 h'.1, NNReal.coe_lt_coe.1 h'.2⟩
      exact hnm ((hall _ (hU n hc.1)).unique ⟨hc.1, rfl⟩ ⟨hc'.1, this.symm⟩)
    · exact h'
    · exact h
    · exact h
  have hm : ∀ n, MeasurableSet (J n) := fun n => by
    simp only [hJ]; split_ifs
    · exact measurableSet_Ioo
    · exact MeasurableSet.empty
  have h1 := measure_iUnion hd hm (μ := (volume : Measure ℝ))
  rw [measure_congr e, Real.volume_Ioo, sub_zero, ENNReal.ofReal_coe_nnreal] at h1
  rw [h1]
  refine tsum_congr fun n => ?_
  simp only [hJ]
  split_ifs with hc
  · rw [Real.volume_Ioo, ← NNReal.coe_sub (G.gap _ (hU n hc.1)).2.lt.le, ENNReal.ofReal_coe_nnreal]
  · exact measure_empty

end Frame

/-! ## The order of the outward curve -/

/-- The outward curve as a function on `[0,1]`. -/
def outF (η : Contour) (u : ℝ) : Sph := if u < 1 then pt (η.η (0 + Side.right.sign * u / (1 - u))) else pole

theorem outF_cont (h : η.proper) : ContinuousOn (outF η) unitInterval := by
  intro u hu
  rcases hu.2.lt_or_eq with h1 | rfl
  · have e : (fun v : ℝ => pt (η.η (0 + Side.right.sign * v / (1 - v)))) =ᶠ[𝓝 u] outF η := by
      filter_upwards [Iio_mem_nhds h1] with v hv
      exact (ite_eq_left hv).symm
    refine (ContinuousAt.congr ?_ e).continuousWithinAt
    have h2 : ContinuousAt (fun v : ℝ => 0 + Side.right.sign * v / (1 - v)) u :=
      continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div (continuousAt_const.sub continuousAt_id) (sub_pos.2 h1).ne')
    exact (OnePoint.continuous_coe.comp h.1).continuousAt.comp h2
  · have e1 : outF η 1 = pole := ite_eq_right (lt_irrefl _)
    rw [ContinuousWithinAt, e1]
    have h3 : Tendsto (fun v : ℝ => 0 + Side.right.sign * v / (1 - v)) (𝓝[<] 1) atTop := by
      have k1 : Tendsto (fun v : ℝ => 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_nhdsWithin_of_forall fun v hv => mem_Ioi.2 (sub_pos.2 (mem_Iio.1 hv))⟩
        have : Tendsto (fun v : ℝ => 1 - v) (𝓝 1) (𝓝 (1 - 1)) := (continuous_const.sub continuous_id).tendsto 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      have k2 : Tendsto (fun v : ℝ => (1 - v)⁻¹ - 1) (𝓝[<] 1) atTop :=
        tendsto_atTop_add_const_right _ _ (tendsto_inv_nhdsGT_zero.comp k1)
      refine k2.congr' (eventually_nhdsWithin_of_forall fun v hv => ?_)
      have : (1 : ℝ) - v ≠ 0 := (sub_pos.2 hv).ne'
      simp only [Side.sign]
      field_simp
      ring
    have h4 : Tendsto (outF η) (𝓝[<] 1) (𝓝 pole) :=
      (h.2.2.comp h3).congr' (eventually_nhdsWithin_of_forall fun v hv => (ite_eq_left hv).symm)
    have h5 : Tendsto (outF η) (pure 1) (𝓝 pole) := by
      rw [tendsto_pure_left]; intro s hs; rw [e1]; exact mem_of_mem_nhds hs
    refine (h4.sup h5).mono_left ?_
    rw [← nhdsWithin_singleton, ← nhdsWithin_union]
    exact nhdsWithin_mono _ fun v hv => hv.2.lt_or_eq

/-- **The outward curve enters the components in the order of their intervals.** -/
theorem Frame.firstIn_lt (G : Frame η F) (hV : IsComp (Half η) V) (hV' : IsComp (Half η) V') (h : sInf (Tm η V) < sInf (Tm η V')) :
    (outward η 0 .right).firstIn V < (outward η 0 .right).firstIn V' := by
  have g := (G.gap V hV).2
  have g' := (G.gap V' hV').2
  have hle : sSup (Tm η V) ≤ sInf (Tm η V') := not_lt.1 fun hlt => g.empty _ ⟨h, hlt⟩ g'.left
  obtain ⟨φ, hm, hs, hφ⟩ := Lib.N5_2Fin.exists_clock (outF_cont G.proper)
  have hA : outward η 0 .right = Curve.ofFun (outF η) := rfl
  -- a time of the outward curve in a component is the image of a time in its interval
  have key : ∀ {U : Region}, IsComp (Half η) U → ∀ x ∈ (outward η 0 .right).inRegion U,
      ∃ (u : unitInterval) (t : ℝ≥0), (φ u : ℝ) = x ∧ (u : ℝ) < 1 ∧ (t : ℝ) = u / (1 - u) ∧ t ∈ Tm η U := by
    rintro U hU x ⟨hx, hxU⟩
    obtain ⟨u, hu⟩ := hs ⟨x, hx⟩
    have e : (φ u : ℝ) = x := congrArg Subtype.val hu
    rw [hA, ← e, hφ u] at hxU
    have hu1 : (u : ℝ) < 1 := by
      by_contra hc
      rw [outF, ite_eq_right hc] at hxU
      exact pole_not_mem hU hxU
    have h0 : (0 : ℝ) ≤ u / (1 - u) := div_nonneg u.2.1 (sub_pos.2 hu1).le
    refine ⟨u, ⟨u / (1 - u), h0⟩, e, hu1, rfl, ?_⟩
    rw [outF, ite_eq_left hu1] at hxU
    simp only [Side.sign, one_mul, zero_add] at hxU
    exact hxU
  have hne : ∀ {U : Region}, IsComp (Half η) U → ((outward η 0 .right).inRegion U).Nonempty := by
    intro U hU
    have hn : (Tm η U).Nonempty := by
      by_contra hc
      have := (G.gap U hU).2.lt
      rw [not_nonempty_iff_eq_empty.1 hc, NNReal.sInf_empty, csSup_empty] at this
      exact lt_irrefl _ this
    obtain ⟨t, ht⟩ := hn
    have h1 : (0 : ℝ) < 1 + t := by positivity
    have hlt : (t : ℝ) / (1 + t) < 1 := by rw [div_lt_one h1]; linarith
    set u : unitInterval := ⟨t / (1 + t), by positivity, hlt.le⟩ with hu
    refine ⟨φ u, (φ u).2, ?_⟩
    rw [hA, hφ u, outF, ite_eq_left hlt]
    have e : 0 + Side.right.sign * (u : ℝ) / (1 - u) = t := by
      simp only [Side.sign, hu]; field_simp; ring
    rw [e]; exact ht
  refine (Lib.N36_2Fin.region_lt (comp_open hV) (hne hV)).trans_le (csSup_le (hne hV) fun x hx => le_csInf (hne hV') fun x' hx' => ?_)
  obtain ⟨u, t, e, hu, ht, hmem⟩ := key hV x hx
  obtain ⟨u', t', e', hu', ht', hmem'⟩ := key hV' x' hx'
  have htt : t ≤ t' := (G.mem_Ioo hV hmem).2.le.trans (hle.trans (G.mem_Ioo hV' hmem').1.le)
  rw [← e, ← e']
  refine Subtype.coe_le_coe.2 (hm (Subtype.coe_le_coe.1 ?_))
  have h1 : (u : ℝ) / (1 - u) ≤ u' / (1 - u') := by rw [← ht, ← ht']; exact NNReal.coe_le_coe.2 htt
  rw [div_le_div_iff₀ (sub_pos.2 hu) (sub_pos.2 hu')] at h1
  linarith

end MoT.S24N1C
