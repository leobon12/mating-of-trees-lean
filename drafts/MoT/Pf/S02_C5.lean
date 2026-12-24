import MoT.Pf.S02_C4
import MoT.Pf.S02_Hit

/-!
# Section 2, piece C5: the ancestor-free set of correlated planar Brownian motion is regenerative

The restart property rests on two facts. Path by path: at a time `s ∈ F` after which the path goes down at once, the shifted
set `F - s` is the ancestor-free set of the path restarted at `s`. In law: along a continuous path the next point of `F` is a
measurable function of the path, outside a null set for the given law. The same two facts give the scaling property.

At a gap `(a,b)` exactly one coordinate returns to its value at `a`: both would mean that the motion restarted at a time
`q ∈ (a,b)` hits a point fixed by the past, and points are polar. After `b` both coordinates go below their values at `b`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S02_C5

open MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_C4

/-! ## Path by path -/

/-- Multiplying the values by a positive number does not change who is whose ancestor. -/
lemma isAnc_smul {z : ℝ≥0 → ℝ × ℝ} {k : ℝ} (hk : 0 < k) (s t : ℝ≥0) :
    IsAnc (fun u => k • z u) s t ↔ IsAnc z s t := by
  refine and_congr_right fun _ => forall₂_congr fun r _ => ?_
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_lt_mul_iff_right₀ hk]

/-- Scaling of time scales the ancestor-free set. -/
lemma ancFree_scale (z : ℝ≥0 → ℝ × ℝ) {k : ℝ} (hk : 0 < k) {c : ℝ≥0} (hc : 0 < c) :
    ancFree (fun u => k • z (c⁻¹ * u)) = (fun t => c * t) '' ancFree z := by
  have hc0 : c ≠ 0 := hc.ne'
  have hci : (0 : ℝ≥0) < c⁻¹ := inv_pos.2 hc
  have key : ∀ s t, IsAnc (fun u => k • z (c⁻¹ * u)) s t ↔ IsAnc z (c⁻¹ * s) (c⁻¹ * t) := by
    intro s t
    rw [isAnc_smul (z := fun u => z (c⁻¹ * u)) hk]
    constructor
    · rintro ⟨hst, h⟩
      refine ⟨mul_lt_mul_of_pos_left hst hci, fun r hr => ?_⟩
      have hr' : c * r ∈ Ioc s t := by
        constructor
        · have := mul_lt_mul_of_pos_left hr.1 hc
          rwa [mul_inv_cancel_left₀ hc0] at this
        · have := mul_le_mul_of_nonneg_left hr.2 (bot_le : (0 : ℝ≥0) ≤ c)
          rwa [mul_inv_cancel_left₀ hc0] at this
      have := h _ hr'
      simpa only [inv_mul_cancel_left₀ hc0] using this
    · rintro ⟨hst, h⟩
      refine ⟨lt_of_mul_lt_mul_left hst bot_le, fun r hr => h _ ⟨?_, ?_⟩⟩
      · exact mul_lt_mul_of_pos_left hr.1 hci
      · exact mul_le_mul_of_nonneg_left hr.2 bot_le
  ext t
  constructor
  · intro ht
    refine ⟨c⁻¹ * t, fun s hs h => ?_, mul_inv_cancel_left₀ hc0 t⟩
    refine ht (c * s) (mul_pos hc hs) ((key _ _).2 ?_)
    rwa [inv_mul_cancel_left₀ hc0]
  · rintro ⟨u, hu, rfl⟩ s hs h
    have := (key _ _).1 h
    rw [inv_mul_cancel_left₀ hc0] at this
    exact hu _ (mul_pos hci hs) this

/-- At an ancestor-free time after which the first coordinate goes down at once, `F - s` is the ancestor-free set of the path
restarted at `s`. -/
lemma shiftSet_ancFree {z : ℝ≥0 → ℝ × ℝ} {s : ℝ≥0} (hs : s ∈ ancFree z)
    (hosc : ∀ ε : ℝ≥0, 0 < ε → ∃ t ∈ Ioo 0 ε, (z (s + t) - z s).1 < 0) :
    shiftSet (ancFree z) s = ancFree (fun u => z (s + u) - z s) := by
  have key : ∀ r t : ℝ≥0, IsAnc (fun u => z (s + u) - z s) r t ↔ IsAnc z (s + r) (s + t) := by
    intro r t
    constructor
    · rintro ⟨hrt, h⟩
      refine ⟨add_lt_add_right hrt s, fun q hq => ?_⟩
      have hsq : s ≤ q := le_trans le_self_add hq.1.le
      have hq' : q - s ∈ Ioc r t := ⟨lt_tsub_iff_left.2 hq.1, tsub_le_iff_left.2 hq.2⟩
      have := h _ hq'
      simpa only [add_tsub_cancel_of_le hsq, Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this
    · rintro ⟨hrt, h⟩
      refine ⟨lt_of_add_lt_add_left hrt, fun q hq => ?_⟩
      have := h (s + q) ⟨add_lt_add_right hq.1 s, add_le_add_right hq.2 s⟩
      simpa only [Prod.fst_sub, Prod.snd_sub, sub_lt_sub_iff_right] using this
  ext t
  constructor
  · intro ht r hr h
    exact ht (s + r) (lt_of_lt_of_le hr le_add_self) ((key r t).1 h)
  · intro ht r hr h
    rcases lt_trichotomy r s with h1 | h1 | h1
    · exact hs r hr (isAnc_restrict h h1 le_self_add)
    · subst h1
      have ht0 : 0 < t := by
        have := h.1
        exact pos_of_lt_add_right this
      obtain ⟨u, hu, hneg⟩ := hosc t ht0
      have := (h.2 (r + u) ⟨lt_add_of_pos_right r hu.1, add_le_add_right hu.2.le r⟩).1
      rw [Prod.fst_sub] at hneg
      linarith
    · have e : s + (r - s) = r := add_tsub_cancel_of_le h1.le
      refine ht (r - s) (tsub_pos_of_lt h1) ((key _ _).2 ?_)
      rwa [e]

/-- At a positive gap `(a,b)` the path at `b` is, in each coordinate, at least its value at `a`, with equality in one of the
two; and `a` is `a(q)` and `b` is `b(q)` for every `q ∈ (a,b)`. -/
lemma gap_facts {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) {a b q : ℝ≥0}
    (h : IsGap (ancFree z) a b) (ha : 0 < a) (hq : q ∈ Ioo a b) :
    ancOrigin z q = a ∧ next (ancFree z) q = b ∧ IsAnc z a q ∧ (z a).1 ≤ (z b).1 ∧ (z a).2 ≤ (z b).2 ∧
      ((z b).1 = (z a).1 ∨ (z b).2 = (z a).2) := by
  obtain ⟨hanc, -⟩ := gap_isAnc hz h ha
  have haq : IsAnc z a q := hanc q hq
  have horig : ancOrigin z q = a := by
    have hne : {s | 0 < s ∧ IsAnc z s q}.Nonempty := ⟨a, ha, haq⟩
    have hle : ancOrigin z q ≤ a := csInf_le (OrderBot.bddBelow _) ⟨ha, haq⟩
    rcases hle.lt_or_eq with hlt | heq
    · obtain ⟨s, ⟨hs0, hsq⟩, hsa⟩ := exists_lt_of_csInf_lt hne hlt
      exact absurd (isAnc_restrict hsq hsa hq.1.le) (h.left s hs0)
    · exact heq
  have hnext : next (ancFree z) q = b := by
    have hm := next_mem hz hF q
    refine le_antisymm ((next_le_iff hz hF q b).2 ⟨b, h.right, hq.2.le, le_rfl⟩) ?_
    by_contra hc
    exact h.empty _ ⟨lt_of_lt_of_le hq.1 hm.2, not_le.1 hc⟩ hm.1
  have hab : a < b := h.lt
  have hstrict : ∀ r ∈ Ioo a b, (z a).1 < (z r).1 ∧ (z a).2 < (z r).2 := fun r hr =>
    (hanc r hr).2 r ⟨hr.1, le_rfl⟩
  have hclos : b ∈ closure (Ioo a b) := by
    rw [closure_Ioo hab.ne]; exact right_mem_Icc.2 hab.le
  have h1 : (z a).1 ≤ (z b).1 :=
    le_on_closure (fun r hr => (hstrict r hr).1.le) continuousOn_const (continuous_fst.comp hz).continuousOn hclos
  have h2 : (z a).2 ≤ (z b).2 :=
    le_on_closure (fun r hr => (hstrict r hr).2.le) continuousOn_const (continuous_snd.comp hz).continuousOn hclos
  refine ⟨horig, hnext, haq, h1, h2, ?_⟩
  by_contra hc
  rw [not_or] at hc
  refine h.right a ha ⟨hab, fun r hr => ?_⟩
  rcases hr.2.lt_or_eq with hrb | hrb
  · exact hstrict r ⟨hr.1, hrb⟩
  · rw [hrb]
    exact ⟨lt_of_le_of_ne h1 (Ne.symm hc.1), lt_of_le_of_ne h2 (Ne.symm hc.2)⟩

/-! ## The next point of `F` as a function of the path -/

lemma next_le_iff_of_continuous {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (d u : ℝ≥0) :
    next (ancFree z) d ≤ u ↔
      (ancFree z ∩ Icc d u).Nonempty ∨ ∀ m : ℕ, ¬ (ancFree z ∩ Icc d m).Nonempty := by
  have hcl : IsClosed (ancFree z ∩ Ici d) := (isClosed_ancFree hz).inter isClosed_Ici
  by_cases hne : (ancFree z ∩ Ici d).Nonempty
  · have hm := hcl.csInf_mem hne (OrderBot.bddBelow _)
    have hex : ¬ ∀ m : ℕ, ¬ (ancFree z ∩ Icc d m).Nonempty := by
      intro h
      obtain ⟨x, hx⟩ := hne
      obtain ⟨m, hm⟩ := exists_nat_ge x
      exact h m ⟨x, hx.1, hx.2, hm⟩
    rw [or_iff_left hex]
    constructor
    · intro h
      exact ⟨_, hm.1, hm.2, h⟩
    · rintro ⟨x, hx, hdx, hxu⟩
      exact le_trans (csInf_le (OrderBot.bddBelow _) (show x ∈ ancFree z ∩ Ici d from ⟨hx, hdx⟩)) hxu
  · have h0 : next (ancFree z) d = 0 := by
      unfold next
      rw [not_nonempty_iff_eq_empty.1 hne, NNReal.sInf_empty]
    rw [h0]
    refine iff_of_true bot_le (Or.inr fun m ⟨x, hx⟩ => hne ⟨x, hx.1, hx.2.1⟩)

lemma nullMeasurableSet_meets (μ : Measure C(ℝ≥0, ℝ × ℝ)) [IsFiniteMeasure μ] (d u : ℝ≥0) :
    NullMeasurableSet {f : C(ℝ≥0, ℝ × ℝ) | (ancFree f ∩ Icc d u).Nonempty} μ := by
  by_cases hdu : d ≤ u
  · set S : Set C(ℝ≥0, ℝ × ℝ) := Prod.fst '' {p : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | p.2 ∈ Ioo 0 d ∧ IsAnc p.1 p.2 u} with hSdef
    have hS : AnalyticSet S := (measurableSet_anc d u).analyticSet.image_of_continuous continuous_fst
    have hnull := QuantumZipper.Thm18Asm.G4Core.analyticSet_nullMeasurableSet hS μ
    have e : {f : C(ℝ≥0, ℝ × ℝ) | (ancFree f ∩ Icc d u).Nonempty} = Sᶜ := by
      ext f
      have h1 : f ∈ S ↔ ∃ r ∈ Ioo 0 d, IsAnc f r u := by
        constructor
        · rintro ⟨⟨g, r⟩, ⟨hr, h⟩, rfl⟩; exact ⟨r, hr, h⟩
        · rintro ⟨r, hr, h⟩; exact ⟨(f, r), ⟨hr, h⟩, rfl⟩
      rw [mem_compl_iff, h1, ← disjoint_Icc_iff f.continuous hdu, Set.not_disjoint_iff_nonempty_inter]
      rfl
    rw [e]
    exact hnull.compl
  · have e : {f : C(ℝ≥0, ℝ × ℝ) | (ancFree f ∩ Icc d u).Nonempty} = ∅ := by
      refine eq_empty_of_forall_notMem fun f hf => ?_
      obtain ⟨x, -, h1, h2⟩ := hf
      exact hdu (h1.trans h2)
    rw [e]
    exact nullMeasurableSet_empty

lemma aemeasurable_next (μ : Measure C(ℝ≥0, ℝ × ℝ)) [IsFiniteMeasure μ] (d : ℝ≥0) :
    AEMeasurable (fun f : C(ℝ≥0, ℝ × ℝ) => next (ancFree f) d) μ := by
  refine NullMeasurable.aemeasurable ?_
  have h : @Measurable (NullMeasurableSpace C(ℝ≥0, ℝ × ℝ) μ) ℝ≥0 _ _
      (fun f : C(ℝ≥0, ℝ × ℝ) => next (ancFree f) d) := by
    refine measurable_of_Iic fun u => ?_
    have e : {f : C(ℝ≥0, ℝ × ℝ) | next (ancFree f) d ≤ u} =
        {f : C(ℝ≥0, ℝ × ℝ) | (ancFree f ∩ Icc d u).Nonempty} ∪
          ⋂ m : ℕ, {f : C(ℝ≥0, ℝ × ℝ) | (ancFree f ∩ Icc d m).Nonempty}ᶜ := by
      ext f
      simp only [mem_union, mem_iInter, mem_compl_iff, Set.mem_ofPred_eq]
      exact next_le_iff_of_continuous f.continuous d u
    change NullMeasurableSet {f : C(ℝ≥0, ℝ × ℝ) | next (ancFree f) d ≤ u} μ
    rw [e]
    exact (nullMeasurableSet_meets μ d u).union
      (NullMeasurableSet.iInter fun m => (nullMeasurableSet_meets μ d m).compl)
  exact h

/-- The next point of an unbounded closed set containing `0` is left continuous, hence determined by its values at a dense
sequence. -/
lemma next_eq_iSup {F : Set ℝ≥0} (hF : IsClosed F) (hu : ¬ BddAbove F) {t : ℝ≥0} (ht : 0 < t) :
    next F t = ⨆ n, if TopologicalSpace.denseSeq ℝ≥0 n < t then next F (TopologicalSpace.denseSeq ℝ≥0 n) else 0 := by
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hne : ∀ x, (F ∩ Ici x).Nonempty := by
    intro x
    obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.1 hu x
    exact ⟨y, hy, hxy.le⟩
  have hmem : ∀ x, next F x ∈ F ∩ Ici x := fun x =>
    (hF.inter isClosed_Ici).csInf_mem (hne x) (OrderBot.bddBelow _)
  have hmin : ∀ x y, y ∈ F → x ≤ y → next F x ≤ y := fun x y hy hxy =>
    csInf_le (OrderBot.bddBelow _) ⟨hy, hxy⟩
  set g : ℕ → ℝ≥0 := fun n => if d n < t then next F (d n) else 0 with hg
  have hle : ∀ n, g n ≤ next F t := by
    intro n
    simp only [hg]
    split_ifs with h
    · exact hmin _ _ (hmem t).1 (h.le.trans (hmem t).2)
    · exact bot_le
  have hbdd : BddAbove (range g) := ⟨next F t, by rintro _ ⟨n, rfl⟩; exact hle n⟩
  refine le_antisymm ?_ (ciSup_le hle)
  set L := ⨆ n, g n with hL
  have htL : t ≤ L := by
    refine le_of_forall_lt_imp_le_of_dense fun x hx => ?_
    obtain ⟨_, ⟨hy1, hy2⟩, n, rfl⟩ :=
      (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo x t) isOpen_Ioo (nonempty_Ioo.2 hx)
        |>.imp fun y hy => (show y ∈ Ioo x t ∧ y ∈ range d from hy)
    have : g n = next F (d n) := ite_eq_left hy2
    exact hy1.le.trans ((hmem (d n)).2.trans (this ▸ le_ciSup hbdd n))
  by_cases hex : ∃ n, d n < t ∧ t ≤ next F (d n)
  · obtain ⟨n, hn, htn⟩ := hex
    have : g n = next F (d n) := ite_eq_left hn
    exact (hmin _ _ (hmem (d n)).1 htn).trans (this ▸ le_ciSup hbdd n)
  · push Not at hex
    have hLt : L ≤ t := by
      refine ciSup_le fun n => ?_
      simp only [hg]
      split_ifs with h
      · exact (hex n h).le
      · exact bot_le
    have hLF : L ∈ F := by
      refine hF.closure_subset (Metric.mem_closure_iff.2 fun ε hε => ?_)
      set δ : ℝ≥0 := ⟨ε, hε.le⟩ with hδ
      have hδ0 : 0 < δ := hε
      have hL0 : 0 < L := lt_of_lt_of_le ht htL
      obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (show L - min δ L < L from
        tsub_lt_self hL0 (lt_min hδ0 hL0))
      have hn0 : d n < t := by
        by_contra h
        simp only [hg, ite_eq_right h] at hn
        exact not_lt_bot hn
      have hgn : g n = next F (d n) := ite_eq_left hn0
      refine ⟨g n, hgn ▸ (hmem (d n)).1, ?_⟩
      have h1 : g n ≤ L := le_ciSup hbdd n
      have h2 : L < g n + δ := by
        have := tsub_lt_iff_right (min_le_right δ L) |>.1 hn
        exact this.trans_le (add_le_add_right (min_le_left _ _) _)
      have h1' : (g n : ℝ) ≤ L := by exact_mod_cast h1
      have h2' : (L : ℝ) < g n + ε := by exact_mod_cast h2
      rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    exact hmin _ _ hLF htL

/-- **The next point of `F` is a measurable function of the path**, outside a null set for a given law. -/
lemma exists_measurable_next (μ : Measure C(ℝ≥0, ℝ × ℝ)) [IsFiniteMeasure μ] :
    ∃ G : C(ℝ≥0, ℝ × ℝ) → ℝ≥0 → ℝ≥0, Measurable G ∧
      ∀ᵐ (f : C(ℝ≥0, ℝ × ℝ)) ∂μ, ¬ BddAbove (ancFree f) → next (ancFree f) = G f := by
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  set g : ℕ → C(ℝ≥0, ℝ × ℝ) → ℝ≥0 := fun n => (aemeasurable_next μ (d n)).mk _ with hg
  have hgm : ∀ n, Measurable (g n) := fun n => (aemeasurable_next μ (d n)).measurable_mk
  refine ⟨fun f t => if t = 0 then 0 else ⨆ n, if d n < t then g n f else 0, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun t => ?_
    by_cases ht : t = 0
    · simp only [ite_eq_left ht]; exact measurable_const
    · simp only [ite_eq_right ht]
      refine Measurable.iSup fun n => ?_
      by_cases hn : d n < t
      · simp only [ite_eq_left hn]; exact hgm n
      · simp only [ite_eq_right hn]; exact measurable_const
  · have h : ∀ᵐ (f : C(ℝ≥0, ℝ × ℝ)) ∂μ, ∀ n, next (ancFree f) (d n) = g n f :=
      ae_all_iff.2 fun n => (aemeasurable_next μ (d n)).ae_eq_mk
    filter_upwards [h] with f hf hu
    funext t
    by_cases ht : t = 0
    · rw [ite_eq_left ht, ht]
      exact le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨zero_mem_ancFree, le_refl (0 : ℝ≥0)⟩) bot_le
    · rw [ite_eq_right ht, next_eq_iSup (isClosed_ancFree f.continuous) hu (pos_iff_ne_zero.2 ht)]
      simp only [← hd, hf]

/-! ## Two planar Brownian motions have the same law -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}

omit [IsProbabilityMeasure P] in
lemma identDistrib_process {X Y : ℝ≥0 → Ω → ℝ × ℝ} [IsFiniteMeasure P] (hX : IsPlanarBM σ ρ X P)
    (hY : IsPlanarBM σ ρ Y P) (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) :
    IdentDistrib (fun ω t => X t ω) (fun ω t => Y t ω) P P := by
  refine (identDistrib_iff_forall_finset_identDistrib (measurable_pi_iff.2 hXm).aemeasurable
    (measurable_pi_iff.2 hYm).aemeasurable).2 fun I => ?_
  have hXI : Measurable (fun ω => I.restrict (fun t => X t ω)) := measurable_pi_iff.2 fun i => hXm i
  have hYI : Measurable (fun ω => I.restrict (fun t => Y t ω)) := measurable_pi_iff.2 fun i => hYm i
  refine ⟨hXI.aemeasurable, hYI.aemeasurable, ?_⟩
  have gX : HasGaussianLaw (fun ω => I.restrict (fun t => X t ω)) P := hX.gauss.hasGaussianLaw I
  have gY : HasGaussianLaw (fun ω => I.restrict (fun t => Y t ω)) P := hY.gauss.hasGaussianLaw I
  have := gX.isGaussian_map
  have := gY.isGaussian_map
  refine Measure.ext_of_charFunDual (funext fun L => ?_)
  -- the functional in coordinates
  set e : Bool → ℝ × ℝ := fun b => bif b then (1, 0) else (0, 1) with he
  set c : I × Bool → ℝ := fun p => L (Pi.single p.1 (e p.2)) with hc
  have hdec : ∀ x : I → ℝ × ℝ, L x = ∑ p : I × Bool, c p * cr p.2 (x p.1) := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hxi : x i = cr true (x i) • e true + cr false (x i) • e false := by
      ext <;> simp [he, cr]
    have : (Pi.single i (x i) : I → ℝ × ℝ) =
        cr true (x i) • (Pi.single i (e true) : I → ℝ × ℝ) +
          cr false (x i) • (Pi.single i (e false) : I → ℝ × ℝ) := by
      rw [← Pi.single_smul, ← Pi.single_smul, ← Pi.single_add, ← hxi]
    rw [this, map_add, map_smul, map_smul, Fintype.sum_bool]
    simp only [hc, smul_eq_mul, mul_comm]
  have law : ∀ (W : ℝ≥0 → Ω → ℝ × ℝ), IsPlanarBM σ ρ W P → (∀ t, Measurable (W t)) →
      ∫ x, L x ∂(P.map fun ω => I.restrict (fun t => W t ω)) = 0 ∧
      Var[L; P.map fun ω => I.restrict (fun t => W t ω)] =
        ∑ p : I × Bool, ∑ p' : I × Bool,
          c p * c p' * (kc ρ p.2 p'.2 * σ ^ 2 * min ((p.1 : ℝ≥0) : ℝ) ((p'.1 : ℝ≥0) : ℝ)) := by
    intro W hW hWm
    have hWI : Measurable (fun ω => I.restrict (fun t => W t ω)) := measurable_pi_iff.2 fun i => hWm i
    have eL : (fun ω => L (I.restrict (fun t => W t ω))) =
        fun ω => ∑ p : I × Bool, c p * cr p.2 (W p.1 ω) := by
      funext ω; rw [hdec]; rfl
    have hmem : ∀ p : I × Bool, MemLp (fun ω => c p * cr p.2 (W p.1 ω)) 2 P := fun p =>
      (memLp_cr hW.gauss p.2 p.1).const_mul (c p)
    constructor
    · rw [integral_map hWI.aemeasurable L.continuous.aestronglyMeasurable, eL,
        integral_finsetSum _ fun p _ => (hmem p).integrable one_le_two]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [integral_const_mul, mean_cr hW, mul_zero]
    · rw [variance_map L.continuous.aemeasurable hWI.aemeasurable]
      change Var[fun ω => L (I.restrict (fun t => W t ω)); P] = _
      rw [eL, variance_fun_sum hmem]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun p' _ => ?_
      rw [covariance_const_mul_left, covariance_const_mul_right, cov_cr hW]
      ring
  rw [IsGaussian.charFunDual_eq, IsGaussian.charFunDual_eq, integral_complex_ofReal, integral_complex_ofReal,
    (law X hX hXm).1, (law X hX hXm).2, (law Y hY hYm).1, (law Y hY hYm).2]

/-- A continuous process as a random element of the path space. -/
def pathC (X : ℝ≥0 → Ω → ℝ × ℝ) (hc : ∀ ω, Continuous fun t => X t ω) (ω : Ω) : C(ℝ≥0, ℝ × ℝ) :=
  ⟨fun t => X t ω, hc ω⟩

omit mΩ in
lemma measurable_pathC {m : MeasurableSpace Ω} {X : ℝ≥0 → Ω → ℝ × ℝ} (hc : ∀ ω, Continuous fun t => X t ω)
    (hm : ∀ t, Measurable (X t)) : Measurable (pathC X hc) :=
  ContinuousMap.measurable_iff_eval.2 hm

lemma measurableSpace_le_comap_coe :
    (inferInstance : MeasurableSpace C(ℝ≥0, ℝ × ℝ)) ≤
      MeasurableSpace.comap (fun (f : C(ℝ≥0, ℝ × ℝ)) (t : ℝ≥0) => f t) MeasurableSpace.pi := by
  have h : @Measurable _ _ (MeasurableSpace.comap (fun (f : C(ℝ≥0, ℝ × ℝ)) (t : ℝ≥0) => f t) MeasurableSpace.pi) _
      (id : C(ℝ≥0, ℝ × ℝ) → C(ℝ≥0, ℝ × ℝ)) := by
    let : MeasurableSpace C(ℝ≥0, ℝ × ℝ) → True := fun _ => trivial
    refine (@ContinuousMap.measurable_iff_eval ℝ≥0 (ℝ × ℝ) _ _ _ _ _ _ _ _ C(ℝ≥0, ℝ × ℝ)
      (MeasurableSpace.comap (fun (f : C(ℝ≥0, ℝ × ℝ)) (t : ℝ≥0) => f t) MeasurableSpace.pi) id).2 fun t => ?_
    exact (measurable_pi_apply t).comp (comap_measurable _)
  intro s hs
  exact h hs

lemma identDistrib_pathC {X Y : ℝ≥0 → Ω → ℝ × ℝ} (hX : IsPlanarBM σ ρ X P) (hY : IsPlanarBM σ ρ Y P)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hYc : ∀ ω, Continuous fun t => Y t ω) : IdentDistrib (pathC X hXc) (pathC Y hYc) P P := by
  have hΦX := measurable_pathC hXc hXm
  have hΦY := measurable_pathC hYc hYm
  refine ⟨hΦX.aemeasurable, hΦY.aemeasurable, Measure.ext fun A hA => ?_⟩
  obtain ⟨B, hB, rfl⟩ := measurableSpace_le_comap_coe _ hA
  rw [Measure.map_apply hΦX hA, Measure.map_apply hΦY hA]
  exact (identDistrib_process hX hY hXm hYm).measure_mem_eq hB

/-- The next points of `F`, together with the path, have a law that does not depend on the choice of the motion. -/
lemma identDistrib_next (hσ : 0 < σ) {X Y : ℝ≥0 → Ω → ℝ × ℝ} (hX : IsPlanarBM σ ρ X P) (hY : IsPlanarBM σ ρ Y P)
    (hXm : ∀ t, Measurable (X t)) (hYm : ∀ t, Measurable (Y t)) (hXc : ∀ ω, Continuous fun t => X t ω)
    (hYc : ∀ ω, Continuous fun t => Y t ω) :
    ∃ G : C(ℝ≥0, ℝ × ℝ) → ℝ≥0 → ℝ≥0, Measurable G ∧
      (∀ᵐ ω ∂P, next (ancFree (path X ω)) = G (pathC X hXc ω)) ∧
      (∀ᵐ ω ∂P, next (ancFree (path Y ω)) = G (pathC Y hYc ω)) ∧
      IdentDistrib (fun ω => (next (ancFree (path X ω)), fun t => X t ω))
        (fun ω => (next (ancFree (path Y ω)), fun t => Y t ω)) P P := by
  have hΦ := identDistrib_pathC hX hY hXm hYm hXc hYc
  obtain ⟨G, hG, hae⟩ := exists_measurable_next (P.map (pathC X hXc))
  have hX' : ∀ᵐ ω ∂P, next (ancFree (path X ω)) = G (pathC X hXc ω) := by
    filter_upwards [ae_of_ae_map hΦ.aemeasurable_fst hae, ae_unbounded_ancFree hσ hX] with ω h hu
    exact h hu
  have hY' : ∀ᵐ ω ∂P, next (ancFree (path Y ω)) = G (pathC Y hYc ω) := by
    rw [hΦ.map_eq] at hae
    filter_upwards [ae_of_ae_map hΦ.aemeasurable_snd hae, ae_unbounded_ancFree hσ hY] with ω h hu
    exact h hu
  refine ⟨G, hG, hX', hY', ?_⟩
  have hpair : Measurable fun f : C(ℝ≥0, ℝ × ℝ) => (G f, fun t => f t) :=
    hG.prodMk (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable)
  have h := hΦ.comp hpair
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans (h.trans (IdentDistrib.of_ae_eq
    h.aemeasurable_snd ?_))
  · filter_upwards [hX'] with ω hω
    show (G (pathC X hXc ω), fun t => pathC X hXc ω t) = _
    rw [← hω]; rfl
  · filter_upwards [hY'] with ω hω
    show (G (pathC Y hYc ω), fun t => pathC Y hYc ω t) = _
    rw [← hω]; rfl

/-! ## The regenerative set -/

variable {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure P] in
/-- A version of `Z` with all paths continuous, adapted to the same filtration, has the same properties. -/
lemma exists_good_version (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    ∃ W : ℝ≥0 → Ω → ℝ × ℝ, IsPlanarBM σ ρ W P ∧ IsIncrFilt 𝓕 W P ∧ (∀ ω, Continuous fun t => W t ω) ∧
      ∀ᵐ ω ∂P, path Z ω = path W ω := by
  obtain ⟨W, hWm, hWc, hae⟩ := exists_adapted_cont hZ h𝓕
  have hae' : ∀ᵐ ω ∂P, ∀ t, W t ω = Z t ω := by
    filter_upwards [hae] with ω hω t
    exact (congrFun hω t).symm
  refine ⟨W, isPlanarBM_congr hZ hae', ⟨hWm, fun t => ?_, h𝓕.null⟩, hWc, hae⟩
  refine (indep_comap_ae (P := P) (m := 𝓕 t) ?_ (h𝓕.indep t).symm).symm
  filter_upwards [hae'] with ω hω
  funext u
  rw [hω, hω]

theorem lemma_2_3 (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) :
    IsRegen 𝓕 (fun ω => ancFree (path Z ω)) Z P := by
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := exists_good_version hZ h𝓕
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  refine
    { null := h𝓕.null
      closed := ?_
      zero_mem := ae_of_all _ fun ω => zero_mem_ancFree
      unbdd := ae_unbounded_ancFree hσ hZ
      dilation := fun c hc => ?_
      observed := fun s t hst => observed_ancFree hZ h𝓕 s t hst
      adapted := h𝓕.adapted
      cadlag := ?_
      zero := ae_eval_zero hZ
      restart := fun S hS hSF => ?_ }
  · filter_upwards [hZ.cont] with ω hω
    exact isClosed_ancFree hω
  · -- scaling
    have hc' : c⁻¹ ≠ 0 := inv_ne_zero hc.ne'
    set k : ℝ := (Real.sqrt (c⁻¹ : ℝ≥0))⁻¹ with hk
    have hk0 : 0 < k := by
      rw [hk]
      refine inv_pos.2 (Real.sqrt_pos.2 ?_)
      exact_mod_cast pos_iff_ne_zero.2 hc'
    set Y : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => k • W (c⁻¹ * t) ω with hYdef
    have hY : IsPlanarBM σ ρ Y P := isPlanarBM_scale hW hc'
    have hYm : ∀ t, Measurable (Y t) := fun t => (hWm _).const_smul k
    have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
      ((hWc ω).comp (continuous_const.mul continuous_id)).const_smul k
    obtain ⟨-, -, -, -, h⟩ := identDistrib_next hσ hY hW hYm hWm hYc hWc
    have h1 := h.comp (measurable_fst (α := ℝ≥0 → ℝ≥0) (β := ℝ≥0 → ℝ × ℝ))
    have eY : ∀ᵐ ω ∂P, next (ancFree (path Y ω)) = next ((fun t => c * t) '' ancFree (path Z ω)) := by
      filter_upwards [hae] with ω hω
      rw [hω, show path Y ω = fun u => k • path W ω (c⁻¹ * u) from rfl, ancFree_scale _ hk0 hc]
    have eW : ∀ᵐ ω ∂P, next (ancFree (path W ω)) = next (ancFree (path Z ω)) := by
      filter_upwards [hae] with ω hω
      rw [hω]
    exact (IdentDistrib.of_ae_eq h1.aemeasurable_fst eY).symm.trans
      (h1.trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd eW))
  · filter_upwards [hZ.cont] with ω hω
    exact hω.isCadlag
  · -- restart
    obtain ⟨hY, hY𝓕, hind⟩ := isPlanarBM_restart hσ hρ hW hW𝓕 hWc S hS
    set Y : ℝ≥0 → Ω → ℝ × ℝ := fun u ω => W (S ω + u) ω - W (S ω) ω with hYdef
    have hYm : ∀ t, Measurable (Y t) := fun t =>
      (hY𝓕.adapted t).mono ((InteractingSLE.Sec2.Restart.restartFiltration 𝓕 S hS).le t) le_rfl
    have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
      ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
    obtain ⟨G, hG, hGY, -, h⟩ := identDistrib_next hσ hY hW hYm hWm hYc hWc
    set V : Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ × ℝ) := fun ω =>
      (next (shiftSet (ancFree (path Z ω)) (S ω)), fun t => Z (S ω + t) ω - Z (S ω) ω) with hV
    have eV : ∀ᵐ ω ∂P, V ω = (next (ancFree (path Y ω)), fun t => Y t ω) := by
      filter_upwards [hae, hSF, ae_oscillates hσ hY] with ω hω hmem hosc
      have e1 : ∀ t, Z t ω = W t ω := fun t => congrFun hω t
      have hmem' : S ω ∈ ancFree (path W ω) := hω ▸ hmem
      have hs := shiftSet_ancFree hmem' (fun ε hε => (hosc ε hε).2.1)
      simp only [hV, hω]
      rw [hs]
      refine Prod.ext rfl (funext fun t => ?_)
      simp only [hYdef, e1]
    have eU : ∀ᵐ ω ∂P, (next (ancFree (path W ω)), fun t => W t ω) =
        (next (ancFree (path Z ω)), path Z ω) := by
      filter_upwards [hae] with ω hω
      rw [hω]; rfl
    refine ⟨(IdentDistrib.of_ae_eq h.aemeasurable_fst (eV.mono fun ω h => h.symm)).symm.trans
      (h.trans (IdentDistrib.of_ae_eq h.aemeasurable_snd eU)), fun G' hG' A hA => ?_⟩
    change P (G' ∩ V ⁻¹' A) = P G' * P (V ⁻¹' A)
    set V' : Ω → (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ × ℝ) := fun ω =>
      (G (pathC Y hYc ω), fun t => pathC Y hYc ω t) with hV'
    have eV' : V =ᵐ[P] V' := by
      filter_upwards [eV, hGY] with ω h1 h2
      rw [h1, h2]; rfl
    have hVA : V ⁻¹' A =ᵐ[P] V' ⁻¹' A := by
      filter_upwards [eV'] with ω hω
      show (V ω ∈ A) = (V' ω ∈ A)
      rw [hω]
    have hGA : (G' ∩ V ⁻¹' A : Set Ω) =ᵐ[P] (G' ∩ V' ⁻¹' A : Set Ω) := by
      filter_upwards [eV'] with ω hω
      show (ω ∈ G' ∧ V ω ∈ A) = (ω ∈ G' ∧ V' ω ∈ A)
      rw [hω]
    rw [measure_congr hVA, measure_congr hGA]
    have hpair : Measurable fun f : C(ℝ≥0, ℝ × ℝ) => (G f, fun t => f t) :=
      hG.prodMk (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable)
    obtain ⟨B, hB, hBA⟩ := measurableSpace_le_comap_coe _ (hpair hA)
    refine (Indep_iff _ _ _).1 hind G' (V' ⁻¹' A) hG' ⟨B, hB, ?_⟩
    show (fun ω (u : ℝ≥0) => W (S ω + u) ω - W (S ω) ω) ⁻¹' B = pathC Y hYc ⁻¹' ((fun f => (G f, fun t => f t)) ⁻¹' A)
    rw [← hBA]
    rfl

/-! ## (e): the two ends of a gap -/

/-- The motion restarted at a fixed time `q` does not hit a nonzero point fixed by the past. -/
lemma ae_ne_past (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {W : ℝ≥0 → Ω → ℝ × ℝ} (hW : IsPlanarBM σ ρ W P)
    (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) (q : ℝ≥0) {p : Ω → ℝ × ℝ}
    (hp : Measurable[𝓕 q] p) : ∀ᵐ ω ∂P, p ω ≠ 0 → ∀ u, W (q + u) ω - W q ω ≠ p ω := by
  have hS : IsStoppingTime 𝓕 fun _ : Ω => ((q : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 q
  obtain ⟨hY, hY𝓕, -⟩ := isPlanarBM_restart hσ hρ hW hW𝓕 hWc (fun _ => q) hS
  set Y : ℝ≥0 → Ω → ℝ × ℝ := fun u ω => W (q + u) ω - W q ω with hYdef
  have hYm : ∀ t, Measurable (Y t) := fun t =>
    (hY𝓕.adapted t).mono ((InteractingSLE.Sec2.Restart.restartFiltration 𝓕 (fun _ => q) hS).le t) le_rfl
  have hYc : ∀ ω, Continuous fun t => Y t ω := fun ω =>
    ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hpm : Measurable p := hp.mono (𝓕.le q) le_rfl
  have hΦ := measurable_pathC hYc hYm
  have hind : IndepFun p (pathC Y hYc) P := by
    rw [IndepFun_iff_Indep]
    have h1 : Indep (MeasurableSpace.comap p inferInstance)
        (MeasurableSpace.comap (fun ω (u : ℝ≥0) => W (q + u) ω - W q ω) MeasurableSpace.pi) P :=
      indep_of_indep_of_le_left (hW𝓕.indep q) hp.comap_le
    refine indep_of_indep_of_le_right h1 ?_
    rintro _ ⟨A, hA, rfl⟩
    obtain ⟨B, hB, rfl⟩ := measurableSpace_le_comap_coe _ hA
    exact ⟨B, hB, rfl⟩
  -- the bad set of (point, path)
  set E : Set ((ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) := {x | x.1 ≠ 0 ∧ ∃ u, x.2 u = x.1} with hE
  have hEm : MeasurableSet E := by
    have e : E = (Prod.fst ⁻¹' {0}ᶜ) ∩
        ⋃ n : ℕ, {x : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) | ∃ u ∈ Icc (0 : ℝ≥0) n, x.2 u = x.1} := by
      ext x
      simp only [hE, Set.mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_compl_iff, mem_singleton_iff, mem_iUnion]
      refine and_congr_right fun _ => ⟨fun ⟨u, hu⟩ => ?_, fun ⟨_, u, _, hu⟩ => ⟨u, hu⟩⟩
      obtain ⟨n, hn⟩ := exists_nat_ge u
      exact ⟨n, u, ⟨bot_le, hn⟩, hu⟩
    rw [e]
    refine (measurable_fst (measurableSet_singleton _).compl).inter (MeasurableSet.iUnion fun n => ?_)
    have : CompactSpace (Icc (0 : ℝ≥0) n) := isCompact_iff_compactSpace.1 isCompact_Icc
    set C : Set (((ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ)) × Icc (0 : ℝ≥0) n) := {y | y.1.2 y.2 = y.1.1} with hC
    have hCc : IsClosed C := isClosed_eq (by fun_prop) (by fun_prop)
    have e2 : {x : (ℝ × ℝ) × C(ℝ≥0, ℝ × ℝ) | ∃ u ∈ Icc (0 : ℝ≥0) n, x.2 u = x.1} = Prod.fst '' C := by
      ext x
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨(x, ⟨u, hu⟩), h, rfl⟩
      · rintro ⟨⟨x', u⟩, h, rfl⟩
        exact ⟨u, u.2, h⟩
    rw [e2]
    exact (isClosedMap_fst_of_compactSpace _ hCc).measurableSet
  have hzero : P ((fun ω => (p ω, pathC Y hYc ω)) ⁻¹' E) = 0 := by
    rw [← Measure.map_apply (hpm.prodMk hΦ) hEm,
      (indepFun_iff_map_prod_eq_prod_map_map hpm.aemeasurable hΦ.aemeasurable).1 hind,
      Measure.prod_apply hEm]
    refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
    show P.map (pathC Y hYc) (Prod.mk x ⁻¹' E) = 0
    rw [Measure.map_apply hΦ (measurable_prodMk_left hEm)]
    by_cases hx : x = 0
    · have : pathC Y hYc ⁻¹' (Prod.mk x ⁻¹' E) = ∅ :=
        eq_empty_of_forall_notMem fun ω h => h.1 hx
      rw [this, measure_empty]
    · obtain ⟨B, hB, hB0, hBY⟩ := isPlanarBrownian_whiten hσ hρ hY hY𝓕
      have hwx : (0 : ℂ) ≠ whiten σ ρ x := by
        intro h
        apply hx
        rw [← unwhiten_whiten hσ hρ x, ← h, ← whiten_zero σ ρ, unwhiten_whiten hσ hρ]
      have hne := MoT.Pf.S02_Hit.ae_ne_of_ne hB hB0 hwx
      refine measure_mono_null (t := {ω | ¬ ((∀ t, B t ω ≠ whiten σ ρ x) ∧ ∀ t, B t ω = whiten σ ρ (Y t ω))})
        (fun ω h hc => ?_) (ae_iff.1 (hne.and hBY))
      obtain ⟨-, u, hu⟩ := h
      exact hc.1 u ((hc.2 u).trans (congrArg _ hu))
  have h := measure_eq_zero_iff_ae_notMem.1 hzero
  filter_upwards [h] with ω hω hp0 u hu
  exact hω ⟨hp0, u, hu⟩

theorem ae_gap_increment (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a b, IsGap (ancFree (path Z ω)) a b →
      ((Z b ω).1 = (Z a ω).1 ∧ (Z a ω).2 < (Z b ω).2) ∨ ((Z b ω).2 = (Z a ω).2 ∧ (Z a ω).1 < (Z b ω).1) := by
  obtain ⟨Z', 𝓖, hZ', h𝓖, hZZ⟩ := exists_isIncrFilt hσ hρ hZ
  obtain ⟨W, hW, hW𝓖, hWc, hae⟩ := exists_good_version hZ' h𝓖
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hq : ∀ n, ∀ᵐ ω ∂P, IsAnc (path W ω) (ancOrigin (path W ω) (d n)) (d n) →
      ∀ u, W (d n + u) ω - W (d n) ω ≠ W (ancOrigin (path W ω) (d n)) ω - W (d n) ω := by
    intro n
    set q := d n
    obtain ⟨g, hg, hge⟩ := observed_ancOrigin hW hW𝓖 q
    have hprog : IsStronglyProgressive 𝓖 W :=
      StronglyAdapted.isStronglyProgressive_of_continuous (fun t => (hW𝓖.adapted t).stronglyMeasurable) hWc
    set p : Ω → ℝ × ℝ := fun ω => W (min (g ω) q) ω - W q ω with hp
    have hpm : Measurable[𝓖 q] p := by
      refine Measurable.sub ?_ (hW𝓖.adapted q)
      let : MeasurableSpace Ω := 𝓖 q
      have h1 : Measurable fun ω => ((⟨min (g ω) q, mem_Iic.2 (min_le_right _ _)⟩ : Iic q), ω) :=
        (hg.min measurable_const).subtype_mk.prodMk measurable_id
      exact ((hprog q).measurable).comp h1
    filter_upwards [ae_ne_past hσ hρ hW hW𝓖 hWc q hpm, hge] with ω h hgω hanc u
    have e : min (g ω) q = ancOrigin (path W ω) q := by
      rw [← hgω]; exact min_eq_left hanc.1.le
    have hp0 : p ω ≠ 0 := by
      intro h0
      have h1 := (hanc.2 q ⟨hanc.1, le_rfl⟩).1
      simp only [hp, e, sub_eq_zero] at h0
      exact h1.ne (congrArg Prod.fst h0)
    have := h hp0 u
    simpa only [hp, e] using this
  filter_upwards [hZZ, hae, ae_all_iff.2 hq, ae_unbounded_ancFree hσ hW, ae_no_gap_zero hσ hW]
    with ω h1 h2 h3 hF h0 a b hgap
  have eZ : path Z ω = path W ω := by
    rw [← h2]; funext t; exact (h1 t).symm
  have e : ∀ t, Z t ω = W t ω := fun t => congrFun eZ t
  rw [eZ] at hgap
  have hz : Continuous (path W ω) := hWc ω
  have ha : 0 < a := by
    refine pos_iff_ne_zero.2 fun h => ?_
    subst h
    exact h0 b hgap
  obtain ⟨_, ⟨hy1, hy2⟩, n, rfl⟩ :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hgap.lt)
      |>.imp fun y hy => (show y ∈ Ioo a b ∧ y ∈ range d from hy)
  obtain ⟨horig, -, hanc, hle1, hle2, hor⟩ := gap_facts hz hF hgap ha ⟨hy1, hy2⟩
  have hne : W b ω ≠ W a ω := by
    intro h
    have h4 := h3 n (by rw [horig]; exact hanc) (b - d n)
    rw [horig, add_tsub_cancel_of_le hy2.le, h] at h4
    exact h4 rfl
  change (W a ω).1 ≤ (W b ω).1 at hle1
  change (W a ω).2 ≤ (W b ω).2 at hle2
  change (W b ω).1 = (W a ω).1 ∨ (W b ω).2 = (W a ω).2 at hor
  rw [e a, e b]
  rcases hor with h | h
  · exact Or.inl ⟨h, lt_of_le_of_ne hle2 fun h' => hne (Prod.ext h h'.symm)⟩
  · exact Or.inr ⟨h, lt_of_le_of_ne hle1 fun h' => hne (Prod.ext h'.symm h)⟩

theorem ae_below_after_gap (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ a b, IsGap (ancFree (path Z ω)) a b → ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ∈ Ioo b (b + ε), (Z t ω).1 < (Z b ω).1) ∧ (∃ t ∈ Ioo b (b + ε), (Z t ω).2 < (Z b ω).2) := by
  obtain ⟨Z', 𝓖, hZ', h𝓖, hZZ⟩ := exists_isIncrFilt hσ hρ hZ
  obtain ⟨W, hW, hW𝓖, hWc, hae⟩ := exists_good_version hZ' h𝓖
  set d := TopologicalSpace.denseSeq ℝ≥0 with hd
  have hq : ∀ n, ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε →
      (∃ t ∈ Ioo 0 ε, (W (next (ancFree (path W ω)) (d n) + t) ω - W (next (ancFree (path W ω)) (d n)) ω).1 < 0) ∧
      (∃ t ∈ Ioo 0 ε, (W (next (ancFree (path W ω)) (d n) + t) ω - W (next (ancFree (path W ω)) (d n)) ω).2 < 0) := by
    intro n
    obtain ⟨S, hS, hSe⟩ := exists_isStoppingTime_next hσ hW hW𝓖 (d n)
    obtain ⟨hY, -, -⟩ := isPlanarBM_restart hσ hρ hW hW𝓖 hWc S hS
    filter_upwards [ae_oscillates hσ hY, hSe] with ω h hω ε hε
    have eS : next (ancFree (path W ω)) (d n) = S ω := hω.symm
    rw [eS]
    exact ⟨(h ε hε).2.1, (h ε hε).2.2.2⟩
  filter_upwards [hZZ, hae, ae_all_iff.2 hq, ae_unbounded_ancFree hσ hW, ae_no_gap_zero hσ hW]
    with ω h1 h2 h3 hF h0 a b hgap ε hε
  have eZ : path Z ω = path W ω := by
    rw [← h2]; funext t; exact (h1 t).symm
  have e : ∀ t, Z t ω = W t ω := fun t => congrFun eZ t
  rw [eZ] at hgap
  have ha : 0 < a := by
    refine pos_iff_ne_zero.2 fun h => ?_
    subst h
    exact h0 b hgap
  obtain ⟨_, ⟨hy1, hy2⟩, n, rfl⟩ :=
    (TopologicalSpace.denseRange_denseSeq ℝ≥0).inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hgap.lt)
      |>.imp fun y hy => (show y ∈ Ioo a b ∧ y ∈ range d from hy)
  obtain ⟨-, hnext, -⟩ := gap_facts (hWc ω) hF hgap ha ⟨hy1, hy2⟩
  have h := h3 n ε hε
  have hnext' : next (ancFree (path W ω)) (d n) = b := hnext
  rw [hnext'] at h
  obtain ⟨⟨t, ht, htl⟩, ⟨s, hs, hsl⟩⟩ := h
  refine ⟨⟨b + t, ⟨lt_add_of_pos_right b ht.1, add_lt_add_right ht.2 b⟩, ?_⟩,
    ⟨b + s, ⟨lt_add_of_pos_right b hs.1, add_lt_add_right hs.2 b⟩, ?_⟩⟩
  · rw [e, e]; rw [Prod.fst_sub] at htl; linarith
  · rw [e, e]; rw [Prod.snd_sub] at hsl; linarith

end MoT.Pf.S02_C5
