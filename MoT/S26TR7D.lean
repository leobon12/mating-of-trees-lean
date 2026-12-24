import IGBlueprint.Lib.N77_5FinFstRerAcc
import MoT.S26TR7C

/-!
# 26.Tr7, part D: the fibre bound, and `meas_cand`

The bound (F) of 24.L3 is the complement of the projection of a locally closed set along a compact space, so a Borel condition. `meas_cand` puts all conditions
together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal unitInterval

namespace MoT.S26TR7

open MoT.Sfc MoT.Sk26 MoT.Lev
open MoT.S02C9 (Mk)
open MoT.Pf.S24_N10

/-! ## The fibre bound -/

theorem continuous_coord (c : Side) : Continuous fun p : ℝ × ℝ => coord c p := by
  cases c
  · exact continuous_fst
  · exact continuous_snd

/-- A link of the colour `c` between two times. -/
def Lk (c : Side) : Set (Pt × ℝ≥0 × ℝ≥0) := {q | ((q.2.1 : ℝ), (q.2.2 : ℝ)) ∈ treeRel fun v => coord c (ext q.1.1.1 v)}

theorem closed_lk (c : Side) : IsClosed (Lk c) := by
  have h0 : ∀ g : Pt × ℝ≥0 × ℝ≥0 → ℝ, Continuous g → Continuous fun q => coord c (ext q.1.1.1 (g q)) := fun g hg => by
    refine (continuous_coord c).comp ?_
    exact (by fun_prop : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => q.1 q.2).comp
      ((by fun_prop : Continuous fun q : Pt × ℝ≥0 × ℝ≥0 => q.1.1.1).prodMk (continuous_real_toNNReal.comp hg))
  have e : Lk c = {q | coord c (ext q.1.1.1 q.2.1) = coord c (ext q.1.1.1 q.2.2)} ∩
      ⋂ θ : I, {q | coord c (ext q.1.1.1 q.2.1) ≤ coord c (ext q.1.1.1 ((1 - (θ : ℝ)) * q.2.1 + θ * q.2.2))} := by
    ext q
    simp only [Lk, treeRel, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    refine and_congr_right fun _ => ?_
    rw [← segment_eq_uIcc, segment_eq_image]
    simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, smul_eq_mul]
    exact ⟨fun h θ => h θ θ.2, fun h θ hθ => h ⟨θ, hθ⟩⟩
  rw [e]
  refine (isClosed_eq (h0 _ (by fun_prop)) (h0 _ (by fun_prop))).inter (isClosed_iInter fun θ => ?_)
  exact isClosed_le (h0 _ (by fun_prop)) (h0 _ (by fun_prop))

/-- The two times are joined by `m` links. -/
def Ch (m : ℕ) (q : Pt × I × I) (w : ℕ → I) : Prop :=
  tm q.1 (w 0) = tm q.1 q.2.1 ∧ tm q.1 (w m) = tm q.1 q.2.2 ∧ ∀ i < m, ∃ c, (q.1, tm q.1 (w i), tm q.1 (w (i + 1))) ∈ Lk c

theorem closed_ch (m : ℕ) : IsClosed {q : Pt × I × I | ∃ w, Ch m q w} := by
  have ht : ∀ f : (Pt × I × I) × (ℕ → I) → I, Continuous f → Continuous fun r => tm r.1.1 (f r) := fun f hf =>
    continuous_tm.comp ((by fun_prop : Continuous fun r : (Pt × I × I) × (ℕ → I) => r.1.1).prodMk hf)
  refine closed_proj (C := {r : (Pt × I × I) × (ℕ → I) | Ch m r.1 r.2}) ?_
  have e : {r : (Pt × I × I) × (ℕ → I) | Ch m r.1 r.2} = {r | tm r.1.1 (r.2 0) = tm r.1.1 r.1.2.1} ∩
      ({r | tm r.1.1 (r.2 m) = tm r.1.1 r.1.2.2} ∩
        ⋂ (i : ℕ) (_ : i < m), ⋃ c, (fun r : (Pt × I × I) × (ℕ → I) => (r.1.1, tm r.1.1 (r.2 i), tm r.1.1 (r.2 (i + 1)))) ⁻¹' Lk c) := by
    ext r
    simp only [Ch, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_preimage]
  rw [e]
  refine (isClosed_eq (ht _ (by fun_prop)) (ht _ (by fun_prop))).inter ((isClosed_eq (ht _ (by fun_prop)) (ht _ (by fun_prop))).inter ?_)
  refine isClosed_iInter fun i => isClosed_iInter fun _ => ?_
  have hfin : Finite Side := Finite.of_injective (fun s : Side => s.select true false) (by intro a b; cases a <;> cases b <;> simp [Side.select])
  exact isClosed_iUnion_of_finite fun c => (closed_lk c).preimage
    ((by fun_prop : Continuous fun r : (Pt × I × I) × (ℕ → I) => r.1.1).prodMk ((ht _ (by fun_prop)).prodMk (ht _ (by fun_prop))))

/-- The points at which the bound fails. -/
def BadF (M : ℕ) : Set Pt := {x | ∃ v : I × I, x.2 (tm x v.1) = x.2 (tm x v.2) ∧
  (x.2 (tm x v.1) ∈ half ∧ ¬ ∃ m ∈ Finset.range (6 * M + 1), ∃ w, Ch m (x, v) w)}

theorem meas_badF (M : ℕ) : MeasurableSet (BadF M) := by
  have h1 : Continuous fun q : Pt × I × I => q.1.2 (tm q.1 q.2.1) :=
    continuous_at_tm.comp (by fun_prop : Continuous fun q : Pt × I × I => (q.1, q.2.1))
  have h2 : Continuous fun q : Pt × I × I => q.1.2 (tm q.1 q.2.2) :=
    continuous_at_tm.comp (by fun_prop : Continuous fun q : Pt × I × I => (q.1, q.2.2))
  refine meas_proj (C := {q : Pt × I × I | q.1.2 (tm q.1 q.2.1) = q.1.2 (tm q.1 q.2.2)})
    (O := {q | q.1.2 (tm q.1 q.2.1) ∈ half ∧ ¬ ∃ m ∈ Finset.range (6 * M + 1), ∃ w, Ch m q w}) (isClosed_eq h1 h2) ?_
  refine (isOpen_half.preimage h1).inter (isOpen_compl_iff.2 ?_)
  have e : {q : Pt × I × I | ∃ m ∈ Finset.range (6 * M + 1), ∃ w, Ch m q w} =
      ⋃ m ∈ Finset.range (6 * M + 1), {q | ∃ w, Ch m q w} := by ext q; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
  exact (congrArg IsClosed e).mpr (isClosed_biUnion_finset fun m _ => closed_ch m)

theorem coe_tm_mem (x : Pt) (v : I) : ((tm x v : ℝ≥0) : ℝ) ∈ Icc (0 : ℝ) x.1.2 := ⟨NNReal.coe_nonneg _, NNReal.coe_le_coe.2 (tm_le x v)⟩

theorem fib_iff (M : ℕ) {x : Pt} (hx : ∀ u, x.2 u ∈ closure half) : FibreBound M (ext x.1.1) 0 x.1.2 (crv x.2) ↔ x ∉ BadF M := by
  have hcr : ∀ v, crv x.2 (tm x v) = cayley (x.2 (tm x v)) := fun v => by unfold crv; rw [Real.toNNReal_coe]
  constructor
  · rintro h ⟨⟨v, v'⟩, h1, h2, h3⟩
    obtain ⟨m, hm, p, hp0, hpm, hp, hl⟩ := h _ (coe_tm_mem x v) _ (coe_tm_mem x v') (by rw [hcr, hcr]; exact congrArg cayley h1)
      (by rw [hcr]; exact norm_cayley h2)
    refine h3 ⟨m, by simpa [Nat.lt_succ_iff] using hm, ?_⟩
    have h4 : ∀ q, ∃ w, q ≤ m → ((tm x w : ℝ≥0) : ℝ) = p q := fun q => by
      by_cases hq : q ≤ m
      · obtain ⟨w, hw⟩ := exists_tm x (u := (p q).toNNReal) (Real.toNNReal_le_iff_le_coe.2 (hp q hq).2)
        exact ⟨w, fun _ => by rw [hw, Real.coe_toNNReal _ (hp q hq).1]⟩
      · exact ⟨0, fun h => absurd h hq⟩
    choose w hw using h4
    refine ⟨w, NNReal.coe_injective ((hw 0 bot_le).trans hp0), NNReal.coe_injective ((hw m le_rfl).trans hpm), fun i hi => ?_⟩
    obtain ⟨c, hc⟩ := hl i hi
    refine ⟨c, ?_⟩
    show (((tm x (w i) : ℝ≥0) : ℝ), ((tm x (w (i + 1)) : ℝ≥0) : ℝ)) ∈ treeRel fun v => coord c (ext x.1.1 v)
    rw [hw i hi.le, hw (i + 1) hi]
    exact hc
  · intro h s hs t ht hst hlt
    obtain ⟨v, hv⟩ := exists_tm x (u := s.toNNReal) (Real.toNNReal_le_iff_le_coe.2 hs.2)
    obtain ⟨v', hv'⟩ := exists_tm x (u := t.toNNReal) (Real.toNNReal_le_iff_le_coe.2 ht.2)
    by_contra hn
    refine h ⟨(v, v'), ?_, ?_, ?_⟩
    · show x.2 (tm x v) = x.2 (tm x v')
      rw [hv, hv']; exact (crv_eq hx s t).1 hst
    · show x.2 (tm x v) ∈ half
      rw [hv]; exact (crv_lt hx s).1 hlt
    · rintro ⟨m, hm, w, h1, h2, h3⟩
      refine hn ⟨m, by simpa [Nat.lt_succ_iff] using hm, fun q => (tm x (w q) : ℝ≥0), ?_, ?_, fun q _ => coe_tm_mem x _, h3⟩
      · show ((tm x (w 0) : ℝ≥0) : ℝ) = s
        rw [h1]; show ((tm x v : ℝ≥0) : ℝ) = s; rw [hv, Real.coe_toNNReal _ hs.1]
      · show ((tm x (w m) : ℝ≥0) : ℝ) = t
        rw [h2]; show ((tm x v' : ℝ≥0) : ℝ) = t; rw [hv', Real.coe_toNNReal _ ht.1]

/-! ## The closed-disk curve -/

theorem leb_null {A : Set ℝ≥0} (hA : MeasurableSet A) : leb A = 0 ↔ ∀ᵐ t : ℝ, 0 ≤ t → t.toNNReal ∉ A := by
  unfold leb
  rw [Measure.map_apply measurable_real_toNNReal hA, Measure.restrict_apply (measurable_real_toNNReal hA), measure_eq_zero_iff_ae_notMem]
  refine eventually_congr (Eventually.of_forall fun t => ?_)
  simp only [mem_inter_iff, mem_preimage, mem_Ici, not_and]
  exact ⟨fun h h0 h1 => h h1 h0, fun h h1 h0 => h h0 h1⟩

theorem exists_half {y : ℂ} (hy : y ∈ closedBall (0 : ℂ) 1) : ∃ p ∈ closure half, cayley p = y := by
  by_cases h : y = 1
  · exact ⟨pole, Lib.N4_5.pole_mem_closure_half, h.symm⟩
  · exact ⟨pt (QuantumZipper.CA.cayleyInv y), Lib.N77_5FinFst.mem_of_im (QuantumZipper.CA.cayleyInv_mem_Hbar hy),
      QuantumZipper.CA.cayley_cayleyInv h⟩

theorem disk_iff {x : Pt} (hx : ∀ u, x.2 u ∈ closure half) (hpos : 0 < x.1.2) (h0 : x.2 0 = pole) (hs : ∀ u, x.1.2 ≤ u → x.2 u = pole) :
    DiskCurve x.1.2 0 x.1.2 (crv x.2) ↔ (∀ p ∈ closure half, ∃ v, x.2 (tm x v) = p) ∧ leb {t | t ≤ x.1.2 ∧ (x, t) ∈ Mult} = 0 ∧
      ∀ p q : ℚ≥0, p < q → (q : ℝ≥0) < x.1.2 → ∃ r : ℚ≥0, p < r ∧ r < q ∧ x.2 r ∈ half := by
  have hc := continuous_crv hx
  have h1 : ∀ v, crv x.2 (tm x v) = cayley (x.2 (tm x v)) := fun v => by unfold crv; rw [Real.toNNReal_coe]
  have hM : MeasurableSet {t : ℝ≥0 | t ≤ x.1.2 ∧ (x, t) ∈ Mult} :=
    measurableSet_Iic.inter (meas_mult.preimage measurable_prodMk_left)
  have hpos' : (0 : ℝ) < x.1.2 := hpos
  have hle : ∀ {t : ℝ}, t ≤ x.1.2 → t.toNNReal ≤ x.1.2 := fun h => Real.toNNReal_le_iff_le_coe.2 h
  rw [leb_null hM]
  constructor
  · intro H
    refine ⟨fun p hp => ?_, H.once.mono fun t ht h2 => ?_, fun p q hpq hq => ?_⟩
    · obtain ⟨t, ht, htp⟩ := H.onto.symm.subset (S26TR2.cayley_mem_closedBall hp)
      obtain ⟨v, hv⟩ := exists_tm x (hle ht.2)
      exact ⟨v, by rw [hv]; exact S26F.cayley_inj (hx _) hp htp⟩
    · rintro ⟨h3, v, h4, h5⟩
      refine h5 ?_
      have h6 := ht ⟨h2, Real.toNNReal_le_iff_le_coe.1 h3⟩ _ (coe_tm_mem x v) ((crv_eq hx _ _).2 (by rw [Real.toNNReal_coe]; exact h4))
      show tm x v = t.toNNReal
      rw [← h6, Real.toNNReal_coe]
    · have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
      have hq' : (q : ℝ) < x.1.2 := by exact_mod_cast NNReal.coe_lt_coe.2 hq
      have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast p.2
      obtain ⟨m, hm1, hm2⟩ := exists_between hpq'
      obtain ⟨t, ht1, ht2, ht3⟩ := mem_closure_iff.1 (H.dense (show m ∈ Icc (0 : ℝ) x.1.2 from ⟨by linarith, by linarith⟩)) _ isOpen_Ioo
        (show m ∈ Ioo (p : ℝ) q from ⟨hm1, hm2⟩)
      have ho : IsOpen (Ioo (p : ℝ) q ∩ {t | ‖crv x.2 t‖ < 1}) := isOpen_Ioo.inter (isOpen_lt hc.norm continuous_const)
      obtain ⟨r, hr1, hr2⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨t, ht1, ht3⟩
      have hr0 : (0 : ℚ) ≤ r := by exact_mod_cast hp0.trans hr1.1.le
      obtain ⟨r', hr'⟩ : ∃ r' : ℚ≥0, (r' : ℚ) = r := ⟨⟨r, hr0⟩, rfl⟩
      refine ⟨r', ?_, ?_, ?_⟩
      · have : ((p : ℚ) : ℝ) < ((r' : ℚ) : ℝ) := by rw [hr']; exact_mod_cast hr1.1
        exact_mod_cast this
      · have : ((r' : ℚ) : ℝ) < ((q : ℚ) : ℝ) := by rw [hr']; exact_mod_cast hr1.2
        exact_mod_cast this
      · have h7 := (crv_lt hx r).1 hr2
        have h8 : (r : ℝ).toNNReal = (r' : ℝ≥0) := by
          apply NNReal.coe_injective
          rw [Real.coe_toNNReal _ (by exact_mod_cast hr0), ← hr']
          norm_cast
        rwa [h8] at h7
  · rintro ⟨g1, g2, g3⟩
    have e0 : crv x.2 0 = 1 := by unfold crv; rw [Real.toNNReal_zero, h0]; rfl
    have e1 : crv x.2 x.1.2 = 1 := by unfold crv; rw [Real.toNNReal_coe, hs _ le_rfl]; rfl
    refine ⟨le_rfl, hpos', le_rfl, hc.continuousOn, ?_, ?_, ?_, by rw [e0, norm_one], by rw [e1, norm_one], ?_, ?_⟩
    · refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨t, -, rfl⟩; exact S26TR2.cayley_mem_closedBall (hx _)
      · obtain ⟨p, hp, rfl⟩ := exists_half hy
        obtain ⟨v, hv⟩ := g1 p hp
        exact ⟨_, coe_tm_mem x v, by rw [h1, hv]⟩
    · rintro t ⟨ha, hb⟩; rw [le_antisymm hb ha]
    · rintro t ⟨ha, hb⟩; rw [le_antisymm hb ha]
    · filter_upwards [g2] with t ht h2 s hs' hst
      obtain ⟨v, hv⟩ := exists_tm x (hle hs'.2)
      by_contra hne
      refine ht h2.1 ⟨hle h2.2, v, ?_, ?_⟩
      · show x.2 (tm x v) = x.2 t.toNNReal
        rw [hv]; exact (crv_eq hx _ _).1 hst
      · show tm x v ≠ t.toNNReal
        rw [hv]; exact fun h => hne ((Real.toNNReal_eq_toNNReal_iff hs'.1 h2.1).1 h)
    · have h2 : Ioo (0 : ℝ) x.1.2 ⊆ closure {t ∈ Icc (0 : ℝ) x.1.2 | ‖crv x.2 t‖ < 1} := by
        intro t ht
        refine Metric.mem_closure_iff.2 fun ε hε => ?_
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show t < min (x.1.2 : ℝ) (t + ε) from lt_min ht.2 (by linarith))
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show max 0 (t - ε) < t from max_lt ht.1 (by linarith))
        have hp0 : (0 : ℚ) ≤ p := by exact_mod_cast (le_max_left _ _).trans hp1.le
        have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast ht.1.le.trans hq1.le
        obtain ⟨r, hr1, hr2, hr3⟩ := g3 ⟨p, hp0⟩ ⟨q, hq0⟩ (by exact_mod_cast hp2.trans hq1)
          (by rw [← NNReal.coe_lt_coe]; have := hq2.trans_le (min_le_left _ _); exact_mod_cast this)
        have k1 : (p : ℝ) < r := by exact_mod_cast hr1
        have k2 : (r : ℝ) < q := by exact_mod_cast hr2
        have k3 := (le_max_right _ _).trans_lt hp1
        have k4 := (le_max_left _ _).trans_lt hp1
        have k5 := hq2.trans_le (min_le_right _ _)
        have k6 := hq2.trans_le (min_le_left _ _)
        refine ⟨r, ⟨⟨by linarith, by linarith⟩, (crv_lt hx _).2 ?_⟩, ?_⟩
        · have h8 : (r : ℝ).toNNReal = (r : ℝ≥0) := by
            apply NNReal.coe_injective
            rw [Real.coe_toNNReal _ (by linarith)]; norm_cast
          rw [h8]; exact hr3
        · rw [Real.dist_eq, abs_lt]; constructor <;> linarith
      exact (closure_Ioo hpos'.ne).symm.subset.trans (closure_minimal h2 isClosed_closure)

/-- **The candidates are a Borel relation.** -/
theorem meas_cand (M : ℕ) (Δ : ℝ) {Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)} (hΦ : ∀ d, Measurable (Φ d)) :
    MeasurableSet {x : Pt | Cand M Δ Φ x.1 x.2} := by
  have h1 : MeasurableSet {x : Pt | 0 < x.1.2} := measurableSet_lt measurable_const (by fun_prop)
  have h2 : MeasurableSet {x : Pt | x.2 0 = pole} :=
    (isClosed_eq (by fun_prop : Continuous fun x : Pt => x.2 0) continuous_const).measurableSet
  convert (meas_recs Δ hΦ).inter (h1.inter (h2.inter (closed_stop.measurableSet.inter (closed_onto.measurableSet.inter
    (meas_once.inter (meas_dense.inter ((meas_badF M).compl.inter meas_bal))))))) using 1
  ext x
  constructor
  · intro H
    obtain ⟨k1, k2, k3⟩ := (disk_iff H.mem H.pos H.zero H.stop).1 H.disk
    exact ⟨⟨H.mem, H.recs⟩, H.pos, H.zero, H.stop, k1, k2, k3, (fib_iff M H.mem).1 H.fib, H.bal⟩
  · rintro ⟨⟨a1, a2⟩, a3, a4, a5, k1, k2, k3, a6, a7⟩
    exact ⟨a3, a1, a4, a5, (disk_iff a1 a3 a4 a5).2 ⟨k1, k2, k3⟩, (fib_iff M a1).2 a6, a7, a2⟩

end MoT.S26TR7
