/-
The shore charts of a curve as a Borel set of parameters.

A parameter is a continuous map `G` of the sphere, a continuous function `u` of the line and two rationals `a < b`. The
relation "`G`, on the open interval `(a, b)`, is a shore chart of the curve from the left, with the times `u`" is Borel in
the curve and the parameter, it gives shore charts, and every shore chart is covered by such parameters.
-/
import MoT.SfcLength
import IGBlueprint.Lib.CurveRepMeasurable

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N7m

local instance : BorelSpace Sph := ⟨rfl⟩
local instance : SecondCountableTopology Sph := IGBlueprint.Lib.CurveBorel.sph_secondCountable

/-- Charts and time changes are taken in the Borel sets of uniform convergence on compacts. -/
local instance : MeasurableSpace C(Sph, Sph) := borel _
local instance : BorelSpace C(Sph, Sph) := ⟨rfl⟩
local instance : MeasurableSpace C(ℝ, ℝ) := borel _
local instance : BorelSpace C(ℝ, ℝ) := ⟨rfl⟩

def PoleFree (G : C(Sph, Sph)) : Prop := ∀ z ∈ H, G (pt z) ≠ pole

/-- `G` is finite, holomorphic and injective on the upper half-plane. -/
def Good (G : C(Sph, Sph)) : Prop :=
  PoleFree G ∧ DifferentiableOn ℂ (localCoord G) H ∧ InjOn (fun z => G (pt z)) H

def Chart (c : RawCurve) (G : C(Sph, Sph)) (u : C(ℝ, ℝ)) (a b : ℚ) : Prop :=
  (a : ℝ) < b ∧ Good G ∧ (∀ z ∈ H, G (pt z) ∉ range c) ∧ (∀ t : ℝ, G (pt t) ∈ range c) ∧ G pole ∈ range c ∧
    StrictMonoOn u (Icc (a : ℝ) b) ∧ 0 ≤ u a ∧ u b ≤ 1 ∧
    ∀ s ∈ Icc (a : ℝ) b, G (pt s) = c (projIcc 0 1 zero_le_one (u s))

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const Complex.continuous_im

/-! ### The set is Borel -/

/-- A compact exhaustion of the upper half-plane. -/
def Kn (n : ℕ) : Set ℂ := Metric.closedBall 0 n ∩ {z | (1 : ℝ) / (n + 1) ≤ z.im}

theorem isCompact_Kn (n : ℕ) : IsCompact (Kn n) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const Complex.continuous_im)

theorem Kn_sub (n : ℕ) : Kn n ⊆ H := fun _ hz => show (0 : ℝ) < _ from
  lt_of_lt_of_le Nat.one_div_pos_of_nat hz.2

theorem Kn_mono : Monotone Kn := fun m n h z hz =>
  ⟨Metric.closedBall_subset_closedBall (by exact_mod_cast h) hz.1,
    show (1 : ℝ) / (n + 1) ≤ z.im from le_trans (Nat.one_div_le_one_div h) hz.2⟩

theorem exists_Kn {z : ℂ} (hz : z ∈ H) : ∃ n, z ∈ Kn n := by
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < z.im from hz)
  refine ⟨max n ⌈‖z‖⌉₊, ?_, ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  · exact le_trans (Nat.one_div_le_one_div (le_max_left _ _)) hn.le

theorem forall_H {p : ℂ → Prop} : (∀ z ∈ H, p z) ↔ ∀ n, ∀ z ∈ Kn n, p z :=
  ⟨fun h n z hz => h z (Kn_sub n hz), fun h z hz => by
    obtain ⟨n, hn⟩ := exists_Kn hz
    exact h n z hn⟩

/-- A projection along a compact set of a closed set is closed. -/
theorem isClosed_exists {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W] {K : Set W} (hK : IsCompact K)
    {S : Set (Z × K)} (hS : IsClosed S) : IsClosed {z | ∃ w : K, (z, w) ∈ S} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have e : {z | ∃ w : K, (z, w) ∈ S} = Prod.fst '' S := by
    ext z
    simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace S hS

theorem continuous_at_pt {Z : Type*} [TopologicalSpace Z] {G : Z → C(Sph, Sph)} {z : Z → ℂ} (hG : Continuous G)
    (hz : Continuous z) : Continuous fun x => G x (pt (z x)) :=
  hG.eval (OnePoint.continuous_coe.comp hz)

theorem measurableSet_poleFree : MeasurableSet {G | PoleFree G} := by
  have e : {G : C(Sph, Sph) | PoleFree G} = ⋂ n, {G | ∀ z ∈ Kn n, G (pt z) ≠ pole} := by
    ext G
    simp only [mem_ofPred_eq, mem_iInter]
    exact forall_H
  rw [e]
  refine MeasurableSet.iInter fun n => IsOpen.measurableSet ?_
  have h : IsClosed {G : C(Sph, Sph) | ∃ z : Kn n, G (pt z) = pole} :=
    isClosed_exists (isCompact_Kn n) (S := {p : C(Sph, Sph) × Kn n | p.1 (pt p.2) = pole})
      (isClosed_eq (continuous_at_pt continuous_fst (continuous_subtype_val.comp continuous_snd)) continuous_const)
  have e2 : {G : C(Sph, Sph) | ∀ z ∈ Kn n, G (pt z) ≠ pole} = {G | ∃ z : Kn n, G (pt z) = pole}ᶜ := by
    ext G
    simp
  rw [e2]
  exact h.isOpen_compl

/-- The holomorphic maps are closed among the maps without pole. -/
theorem isClosed_holo :
    IsClosed {G : {G : C(Sph, Sph) // PoleFree G} | DifferentiableOn ℂ (localCoord G.1) H} := by
  refine IsSeqClosed.isClosed fun Gs G hs ht => ?_
  have hval : ContinuousOn value {p : Sph | p ≠ pole} := by
    intro p hp
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe w =>
      refine ContinuousAt.continuousWithinAt ?_
      refine OnePoint.continuousAt_coe.2 ?_
      exact continuousAt_id
  let Φ : {G : C(Sph, Sph) // PoleFree G} → C(H, ℂ) := fun G =>
    ⟨fun z => value (G.1 (pt z.1)), by
      refine hval.comp_continuous ?_ fun z => G.2 z.1 z.2
      exact G.1.continuous.comp (OnePoint.continuous_coe.comp continuous_subtype_val)⟩
  have hΦ : Continuous Φ := by
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    refine hval.comp_continuous ?_ fun p => p.1.2 p.2.1 p.2.2
    exact continuous_at_pt (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp continuous_snd)
  have h1 := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 ((hΦ.tendsto G).comp ht)
  have h2 : TendstoLocallyUniformlyOn (fun n => localCoord (Gs n).1) (localCoord G.1) atTop H := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_H).2 fun K hK hKc => ?_
    have hK' : IsCompact ((↑) ⁻¹' K : Set H) := by
      rw [IsEmbedding.subtypeVal.isCompact_iff, image_preimage_eq_of_subset (by simpa using hK)]
      exact hKc
    intro V hV
    filter_upwards [h1 _ hK' V hV] with n hn z hz
    exact hn ⟨z, hK hz⟩ hz
  exact h2.differentiableOn (Eventually.of_forall hs) isOpen_H

theorem measurableSet_injOn : MeasurableSet {G : C(Sph, Sph) | InjOn (fun z => G (pt z)) H} := by
  have e : {G : C(Sph, Sph) | InjOn (fun z => G (pt z)) H} =
      ⋂ n : ℕ, ⋂ m : ℕ, {G | ∀ z ∈ Kn n, ∀ w ∈ Kn n, (1 : ℝ) / (m + 1) ≤ dist z w → G (pt z) ≠ G (pt w)} := by
    ext G
    simp only [mem_ofPred_eq, mem_iInter]
    constructor
    · intro h n m z hz w hw hd heq
      have := h (Kn_sub n hz) (Kn_sub n hw) heq
      rw [this, dist_self] at hd
      exact absurd hd (not_le.2 Nat.one_div_pos_of_nat)
    · intro h z hz w hw heq
      by_contra hne
      obtain ⟨n1, h1⟩ := exists_Kn hz
      obtain ⟨n2, h2⟩ := exists_Kn hw
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
      exact h (max n1 n2) m z (Kn_mono (le_max_left _ _) h1) w (Kn_mono (le_max_right _ _) h2) hm.le heq
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun m => IsOpen.measurableSet ?_
  set T : Set (ℂ × ℂ) := (Kn n ×ˢ Kn n) ∩ {p | (1 : ℝ) / (m + 1) ≤ dist p.1 p.2} with hT
  have hTc : IsCompact T :=
    ((isCompact_Kn n).prod (isCompact_Kn n)).inter_right (isClosed_le continuous_const continuous_dist)
  have hv : Continuous fun p : C(Sph, Sph) × T => (p.2 : ℂ × ℂ) := continuous_subtype_val.comp continuous_snd
  have h : IsClosed {G : C(Sph, Sph) | ∃ p : T, G (pt p.1.1) = G (pt p.1.2)} :=
    isClosed_exists hTc (S := {q : C(Sph, Sph) × T | q.1 (pt q.2.1.1) = q.1 (pt q.2.1.2)})
      (isClosed_eq (continuous_at_pt continuous_fst (continuous_fst.comp hv))
        (continuous_at_pt continuous_fst (continuous_snd.comp hv)))
  have e2 : {G : C(Sph, Sph) | ∀ z ∈ Kn n, ∀ w ∈ Kn n, (1 : ℝ) / (m + 1) ≤ dist z w → G (pt z) ≠ G (pt w)} =
      {G | ∃ p : T, G (pt p.1.1) = G (pt p.1.2)}ᶜ := by
    ext G
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists]
    constructor
    · rintro h ⟨⟨z, w⟩, ⟨hz, hw⟩, hd⟩
      exact h z hz w hw hd
    · intro h z hz w hw hd
      exact h ⟨(z, w), ⟨hz, hw⟩, hd⟩
  rw [e2]
  exact h.isOpen_compl

theorem measurableSet_good : MeasurableSet {G | Good G} := by
  have h1 : MeasurableSet {G : C(Sph, Sph) | PoleFree G ∧ DifferentiableOn ℂ (localCoord G) H} := by
    have h := MeasurableSet.subtype_image measurableSet_poleFree isClosed_holo.measurableSet
    have e : {G : C(Sph, Sph) | PoleFree G ∧ DifferentiableOn ℂ (localCoord G) H} =
        Subtype.val '' {G : {G : C(Sph, Sph) // PoleFree G} | DifferentiableOn ℂ (localCoord G.1) H} := by
      ext G
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨⟨G, h1⟩, h2, rfl⟩
      · rintro ⟨⟨G', h1⟩, h2, rfl⟩
        exact ⟨h1, h2⟩
    rw [e]
    exact h
  have e : {G | Good G} = {G : C(Sph, Sph) | PoleFree G ∧ DifferentiableOn ℂ (localCoord G) H} ∩
      {G | InjOn (fun z => G (pt z)) H} := by
    ext G
    simp [Good, and_assoc]
  rw [e]
  exact h1.inter measurableSet_injOn

theorem measurableSet_clear :
    MeasurableSet {p : RawCurve × C(Sph, Sph) | ∀ z ∈ H, p.2 (pt z) ∉ range p.1} := by
  have e : {p : RawCurve × C(Sph, Sph) | ∀ z ∈ H, p.2 (pt z) ∉ range p.1} =
      ⋂ n, {p | ∀ z ∈ Kn n, p.2 (pt z) ∉ range p.1} := by
    ext p
    simp only [mem_ofPred_eq, mem_iInter]
    exact forall_H
  rw [e]
  refine MeasurableSet.iInter fun n => IsOpen.measurableSet ?_
  have hK : IsCompact (Kn n ×ˢ (univ : Set unitInterval)) := (isCompact_Kn n).prod isCompact_univ
  have hv : Continuous fun q : (RawCurve × C(Sph, Sph)) × ↥(Kn n ×ˢ (univ : Set unitInterval)) =>
      (q.2 : ℂ × unitInterval) := continuous_subtype_val.comp continuous_snd
  have h : IsClosed {p : RawCurve × C(Sph, Sph) |
      ∃ w : ↥(Kn n ×ˢ (univ : Set unitInterval)), p.2 (pt w.1.1) = p.1 w.1.2} :=
    isClosed_exists hK
      (S := {q : (RawCurve × C(Sph, Sph)) × ↥(Kn n ×ˢ (univ : Set unitInterval)) |
        q.1.2 (pt q.2.1.1) = q.1.1 q.2.1.2})
      (isClosed_eq (continuous_at_pt (continuous_snd.comp continuous_fst) (continuous_fst.comp hv))
        ((continuous_fst.comp continuous_fst).eval (continuous_snd.comp hv)))
  have e2 : {p : RawCurve × C(Sph, Sph) | ∀ z ∈ Kn n, p.2 (pt z) ∉ range p.1} =
      {p | ∃ w : ↥(Kn n ×ˢ (univ : Set unitInterval)), p.2 (pt w.1.1) = p.1 w.1.2}ᶜ := by
    ext p
    constructor
    · rintro h ⟨w, he⟩
      exact h w.1.1 w.2.1 ⟨w.1.2, he.symm⟩
    · rintro h z hz ⟨s, he⟩
      exact h ⟨⟨(z, s), hz, trivial⟩, he.symm⟩
  rw [e2]
  exact h.isOpen_compl

theorem isClosed_mem_range {Z : Type*} [TopologicalSpace Z] {f : Z → Sph} {c : Z → RawCurve} (hf : Continuous f)
    (hc : Continuous c) : IsClosed {z | f z ∈ range (c z)} := by
  have h : IsClosed {z : Z | ∃ s : (univ : Set unitInterval), f z = c z s.1} :=
    isClosed_exists isCompact_univ (S := {q : Z × (univ : Set unitInterval) | f q.1 = c q.1 q.2.1})
      (isClosed_eq (hf.comp continuous_fst)
        ((hc.comp continuous_fst).eval (continuous_subtype_val.comp continuous_snd)))
  have e : {z | f z ∈ range (c z)} = {z : Z | ∃ s : (univ : Set unitInterval), f z = c z s.1} := by
    ext z
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨⟨s, trivial⟩, hs.symm⟩
    · rintro ⟨s, hs⟩
      exact ⟨s.1, hs.symm⟩
  rw [e]
  exact h

theorem measurableSet_strictMono (a b : ℝ) : MeasurableSet {u : C(ℝ, ℝ) | StrictMonoOn u (Icc a b)} := by
  have e : {u : C(ℝ, ℝ) | StrictMonoOn u (Icc a b)} = {u : C(ℝ, ℝ) | MonotoneOn u (Icc a b)} ∩
      ⋂ m : ℕ, {u : C(ℝ, ℝ) | ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (1 : ℝ) / (m + 1) ≤ dist s t → u s ≠ u t} := by
    ext u
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · refine fun h => ⟨h.monotoneOn, fun m s hs t ht hd heq => ?_⟩
      have := h.injOn hs ht heq
      rw [this, dist_self] at hd
      exact absurd hd (not_le.2 Nat.one_div_pos_of_nat)
    · rintro ⟨hm, hi⟩ s hs t ht hst
      refine lt_of_le_of_ne (hm hs ht hst.le) fun heq => ?_
      obtain ⟨m, hm'⟩ := exists_nat_one_div_lt (dist_pos.2 hst.ne)
      exact hi m s hs t ht hm'.le heq
  rw [e]
  refine MeasurableSet.inter (IsClosed.measurableSet ?_) (MeasurableSet.iInter fun m => IsOpen.measurableSet ?_)
  · have e2 : {u : C(ℝ, ℝ) | MonotoneOn u (Icc a b)} =
        ⋂ s ∈ Icc a b, ⋂ t ∈ Icc a b, ⋂ _ : s ≤ t, {u : C(ℝ, ℝ) | u s ≤ u t} := by
      ext u
      simp only [mem_ofPred_eq, mem_iInter]
      exact ⟨fun h s hs t ht hst => h hs ht hst, fun h s hs t ht hst => h s hs t ht hst⟩
    rw [e2]
    exact isClosed_biInter fun s _ => isClosed_biInter fun t _ => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const s) (continuous_eval_const t)
  · set T : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc a b) ∩ {p | (1 : ℝ) / (m + 1) ≤ dist p.1 p.2} with hT
    have hTc : IsCompact T := (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_const continuous_dist)
    have hv : Continuous fun q : C(ℝ, ℝ) × T => (q.2 : ℝ × ℝ) := continuous_subtype_val.comp continuous_snd
    have h : IsClosed {u : C(ℝ, ℝ) | ∃ p : T, u p.1.1 = u p.1.2} :=
      isClosed_exists hTc (S := {q : C(ℝ, ℝ) × T | q.1 q.2.1.1 = q.1 q.2.1.2})
        (isClosed_eq (continuous_fst.eval (continuous_fst.comp hv)) (continuous_fst.eval (continuous_snd.comp hv)))
    have e2 : {u : C(ℝ, ℝ) | ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, (1 : ℝ) / (m + 1) ≤ dist s t → u s ≠ u t} =
        {u | ∃ p : T, u p.1.1 = u p.1.2}ᶜ := by
      ext u
      simp only [mem_ofPred_eq, mem_compl_iff, not_exists]
      constructor
      · rintro h ⟨⟨s, t⟩, ⟨hs, ht⟩, hd⟩
        exact h s hs t ht hd
      · intro h s hs t ht hd
        exact h ⟨(s, t), ⟨hs, ht⟩, hd⟩
    rw [e2]
    exact h.isOpen_compl

theorem measurableSet_chart_at (a b : ℚ) :
    MeasurableSet {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | Chart p.1 p.2.1 p.2.2 a b} := by
  have hcg : Measurable fun p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) => (p.1, p.2.1) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hg : Measurable fun p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) => p.2.1 := measurable_fst.comp measurable_snd
  have hu : Measurable fun p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) => p.2.2 := measurable_snd.comp measurable_snd
  have cg : Continuous fun p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) => p.2.1 := continuous_fst.comp continuous_snd
  have cu : Continuous fun p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) => p.2.2 := continuous_snd.comp continuous_snd
  have h6 : MeasurableSet {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | ∀ t : ℝ, p.2.1 (pt t) ∈ range p.1} := by
    refine IsClosed.measurableSet ?_
    rw [show {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | ∀ t : ℝ, p.2.1 (pt t) ∈ range p.1} =
      ⋂ t : ℝ, {p | p.2.1 (pt t) ∈ range p.1} by ext p; simp]
    exact isClosed_iInter fun t => isClosed_mem_range (continuous_at_pt cg continuous_const) continuous_fst
  have h7 : MeasurableSet {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | p.2.1 pole ∈ range p.1} :=
    (isClosed_mem_range (cg.eval continuous_const) continuous_fst).measurableSet
  have h9 : MeasurableSet {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) |
      ∀ s ∈ Icc (a : ℝ) b, p.2.1 (pt s) = p.1 (projIcc 0 1 zero_le_one (p.2.2 s))} := by
    refine IsClosed.measurableSet ?_
    rw [show {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) |
        ∀ s ∈ Icc (a : ℝ) b, p.2.1 (pt s) = p.1 (projIcc 0 1 zero_le_one (p.2.2 s))} =
      ⋂ s ∈ Icc (a : ℝ) b, {p | p.2.1 (pt s) = p.1 (projIcc 0 1 zero_le_one (p.2.2 s))} by ext p; simp]
    refine isClosed_biInter fun s _ => isClosed_eq (continuous_at_pt cg continuous_const) ?_
    exact continuous_fst.eval (continuous_projIcc.comp (cu.eval continuous_const))
  have h8 : MeasurableSet {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | 0 ≤ p.2.2 a ∧ p.2.2 b ≤ 1} :=
    ((isClosed_le continuous_const (cu.eval continuous_const)).inter
      (isClosed_le (cu.eval continuous_const) continuous_const)).measurableSet
  have e : {p : RawCurve × C(Sph, Sph) × C(ℝ, ℝ) | Chart p.1 p.2.1 p.2.2 a b} =
      {p | (a : ℝ) < b} ∩ ((fun p => p.2.1) ⁻¹' {G | Good G} ∩
        ((fun p => (p.1, p.2.1)) ⁻¹' {q : RawCurve × C(Sph, Sph) | ∀ z ∈ H, q.2 (pt z) ∉ range q.1} ∩
        ({p | ∀ t : ℝ, p.2.1 (pt t) ∈ range p.1} ∩ ({p | p.2.1 pole ∈ range p.1} ∩
        ((fun p => p.2.2) ⁻¹' {u : C(ℝ, ℝ) | StrictMonoOn u (Icc (a : ℝ) b)} ∩
        ({p | 0 ≤ p.2.2 a ∧ p.2.2 b ≤ 1} ∩
          {p | ∀ s ∈ Icc (a : ℝ) b, p.2.1 (pt s) = p.1 (projIcc 0 1 zero_le_one (p.2.2 s))})))))) := by
    ext p
    simp only [Chart, mem_ofPred_eq, mem_inter_iff, mem_preimage, and_assoc]
  rw [e]
  exact (MeasurableSet.const _).inter ((hg measurableSet_good).inter ((hcg measurableSet_clear).inter
    (h6.inter (h7.inter ((hu (measurableSet_strictMono _ _)).inter (h8.inter h9))))))

/-! ### A parameter gives a shore chart -/

theorem run_eq (A : Curve) (t : ℝ) : A.run t = A.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  split_ifs with h h0
  · rw [projIcc_of_mem zero_le_one h]
  · rw [projIcc_of_le_left zero_le_one h0.le]
    rfl
  · have h1 : (1 : ℝ) ≤ t := by
      by_contra h2
      exact h ⟨not_lt.1 h0, (not_le.1 h2).le⟩
    rw [projIcc_of_right_le zero_le_one h1]
    rfl

theorem trace_eq (A : Curve) : A.trace = range A.rep := by
  ext p
  constructor
  · rintro ⟨t, -, rfl⟩
    exact ⟨_, (run_eq A t).symm⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s.1, s.2, ?_⟩
    rw [run_eq, projIcc_val]

theorem closure_half_sub : closure (half : Set Sph) ⊆ insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
  refine closure_minimal ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact Or.inr ⟨z, le_of_lt (show (0 : ℝ) < z.im from hz), rfl⟩
  · have e : (insert pole (pt '' {z : ℂ | 0 ≤ z.im}))ᶜ = pt '' {z : ℂ | z.im < 0} := by
      ext p
      induction p using OnePoint.rec with
      | infty =>
        constructor
        · exact fun h => absurd (Or.inl rfl) h
        · rintro ⟨z, -, h⟩
          exact absurd h (OnePoint.coe_ne_infty z)
      | coe w =>
        constructor
        · intro h
          refine ⟨w, ?_, rfl⟩
          by_contra h0
          exact h (Or.inr ⟨w, show (0 : ℝ) ≤ w.im from not_lt.1 h0, rfl⟩)
        · rintro ⟨z, hz, h⟩ (h' | ⟨z', hz', h'⟩)
          · exact OnePoint.coe_ne_infty w h'
          · have h1 : z = w := OnePoint.coe_injective h
            have h2 : z' = w := OnePoint.coe_injective h'
            subst h1 h2
            exact absurd (show z'.im < 0 from hz) (not_lt.2 hz')
    rw [← isOpen_compl_iff, e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)

theorem isRegion_half : IsRegion (half : Set Sph) := by
  refine ⟨OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_H, ?_⟩
  refine IsConnected.image ?_ _ OnePoint.continuous_coe.continuousOn
  refine ⟨⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp⟩, ?_⟩
  exact (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected

theorem isOpen_image_half {G : C(Sph, Sph)} (hG : Good G) : IsOpen ((fun z => G (pt z)) '' H) := by
  obtain ⟨hp, hd, hi⟩ := hG
  have he : ∀ z ∈ H, G (pt z) = pt (localCoord G z) := by
    intro z hz
    have := hp z hz
    change G (pt z) = pt (value (G (pt z)))
    induction h : G (pt z) using OnePoint.rec with
    | infty => exact absurd h this
    | coe w => rfl
  have hH : IsPreconnected H := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
  have ho : IsOpen (localCoord G '' H) := by
    rcases (hd.analyticOnNhd isOpen_H).is_constant_or_isOpen hH with ⟨w, hw⟩ | h
    · exfalso
      have h1 : (Complex.I : ℂ) ∈ H := show (0 : ℝ) < Complex.I.im by simp
      have h2 : (2 * Complex.I : ℂ) ∈ H := show (0 : ℝ) < (2 * Complex.I).im by simp
      have : Complex.I = 2 * Complex.I := hi h1 h2 (by
        change G (pt Complex.I) = G (pt (2 * Complex.I))
        rw [he _ h1, he _ h2, hw _ h1, hw _ h2])
      have := congrArg Complex.im this
      simp at this
    · exact h H subset_rfl isOpen_H
  have e : (fun z => G (pt z)) '' H = pt '' (localCoord G '' H) := by
    rw [image_image]
    exact image_congr he
  rw [e]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ ho

theorem sound {A : Curve} {G : C(Sph, Sph)} {u : C(ℝ, ℝ)} {a b : ℚ} (h : Chart A.rep G u a b) :
    ShoreChart A .left G (Ioo (a : ℝ) b) u := by
  obtain ⟨-, hg, hcl, hedge, htop, hmono, hlo, hhi, hval⟩ := h
  have hg' := hg
  obtain ⟨hp, hd, hi⟩ := hg'
  have hmono' : StrictMonoOn u (Ioo (a : ℝ) b) := hmono.mono Ioo_subset_Icc_self
  have hmaps : MapsTo u (Ioo (a : ℝ) b) (Ioo 0 1) := by
    intro s hs
    have hab : (a : ℝ) ≤ b := (hs.1.trans hs.2).le
    have hs' := Ioo_subset_Icc_self hs
    exact ⟨hlo.trans_lt (hmono (left_mem_Icc.2 hab) hs' hs.1),
      (hmono hs' (right_mem_Icc.2 hab) hs.2).trans_le hhi⟩
  refine ⟨?_, isOpen_Ioo, ordConnected_Ioo, u.continuous.continuousOn, hmono', hmaps, fun s hs => ?_⟩
  swap
  · change G (pt s) = A.run (u s)
    rw [run_eq]
    exact hval s (Ioo_subset_Icc_self hs)
  set U : Set Sph := (fun z => G (pt z)) '' H with hU
  have hUG : G '' (half : Set Sph) = U := by
    change G '' (pt '' H) = U
    rw [image_image]
  have hUo : IsOpen U := isOpen_image_half hg
  have hUc : IsConnected U := by
    rw [← hUG]
    exact isRegion_half.2.image _ G.continuous.continuousOn
  have hUs : U ⊆ A.traceᶜ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [trace_eq]
    exact hcl z hz
  refine ⟨U, ?_, ?_⟩
  · have hI : (Complex.I : ℂ) ∈ H := show (0 : ℝ) < Complex.I.im by simp
    have hIU : G (pt Complex.I) ∈ U := ⟨_, hI, rfl⟩
    refine ⟨G (pt Complex.I), hUs hIU, ?_⟩
    refine Subset.antisymm (hUc.isPreconnected.subset_connectedComponentIn hIU hUs) ?_
    refine isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUo
      ⟨G (pt Complex.I), mem_connectedComponentIn (hUs hIU), hIU⟩ ?_
    rintro p ⟨hp1, hp2⟩
    have hp3 : p ∉ A.trace := connectedComponentIn_subset _ _ hp2
    have hcpt : closure U ⊆ G '' closure (half : Set Sph) := by
      refine closure_minimal ?_ ((isClosed_closure.isCompact).image G.continuous).isClosed
      rw [← hUG]
      exact image_mono subset_closure
    obtain ⟨q, hq, rfl⟩ := hcpt hp1
    rcases closure_half_sub hq with rfl | ⟨z, hz, rfl⟩
    · exact absurd (trace_eq A ▸ htop) hp3
    · rcases (show (0 : ℝ) ≤ z.im from hz).eq_or_lt with h0 | h0
      · have e : z = (z.re : ℂ) := Complex.ext rfl (by simp [← h0])
        refine absurd ?_ hp3
        rw [e, trace_eq]
        exact hedge z.re
      · exact ⟨z, h0, rfl⟩
  · refine ⟨⟨isRegion_half, ⟨hUo, hUc⟩, ⟨?_, ?_, ?_⟩, G.continuous.continuousOn, ?_⟩, G.continuous.continuousOn⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
    · rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ he
      exact congrArg pt (hi hz hw he)
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨pt z, ⟨z, hz, rfl⟩, rfl⟩
    · rintro z ⟨w, hw, he⟩ -
      have : w = z := OnePoint.coe_injective he
      subst this
      exact hd.differentiableAt (isOpen_H.mem_nhds hw)

/-! ### Every shore chart is covered by parameters -/

/-- The reflection of the lower half-plane onto the upper one. -/
def foldC : C(ℂ, ℂ) :=
  ⟨fun z => (z.re : ℂ) + (|z.im| : ℝ) * Complex.I,
    (Complex.continuous_ofReal.comp Complex.continuous_re).add
      ((Complex.continuous_ofReal.comp Complex.continuous_im.abs).mul continuous_const)⟩

theorem foldC_of_nonneg {z : ℂ} (hz : 0 ≤ z.im) : foldC z = z := by
  change (z.re : ℂ) + (|z.im| : ℝ) * Complex.I = z
  rw [abs_of_nonneg hz, Complex.re_add_im]

theorem norm_foldC (z : ℂ) : ‖foldC z‖ = ‖z‖ := by
  change ‖(z.re : ℂ) + (|z.im| : ℝ) * Complex.I‖ = ‖z‖
  rw [Complex.norm_add_mul_I, sq_abs, Complex.norm_eq_sqrt_sq_add_sq]

theorem exists_fold : ∃ f : C(Sph, Sph), (∀ p, f p ∈ closure (half : Set Sph)) ∧
    (∀ z : ℂ, 0 ≤ z.im → f (pt z) = pt z) ∧ f pole = pole := by
  have ht : Tendsto (fun z => pt (foldC z)) (coclosedCompact ℂ) (𝓝 pole) := by
    rw [coclosedCompact_eq_cocompact]
    have h1 : Tendsto foldC (cocompact ℂ) (cocompact ℂ) := by
      rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, tendsto_comap_iff]
      have : norm ∘ foldC = norm := funext norm_foldC
      rw [this]
      exact tendsto_comap
    have h2 : Tendsto pt (cocompact ℂ) (𝓝 pole) := by
      rw [← coclosedCompact_eq_cocompact]
      exact OnePoint.tendsto_coe_infty
    exact h2.comp h1
  set f : C(Sph, Sph) := OnePoint.continuousMapMk ⟨fun z => pt (foldC z), OnePoint.continuous_coe.comp foldC.continuous⟩
    pole ht
  have hf : ∀ z : ℂ, f (pt z) = pt (foldC z) := fun z => rfl
  have hfi : f pole = pole := rfl
  refine ⟨f, fun p => ?_, fun z hz => by rw [hf, foldC_of_nonneg hz], hfi⟩
  have hsub : pt '' {z : ℂ | 0 ≤ z.im} ⊆ closure (half : Set Sph) := by
    have e : {z : ℂ | 0 ≤ z.im} = closure H := by
      have := Complex.closure_setOf_lt_im 0
      exact this.symm
    rw [e]
    exact image_closure_subset_closure_image OnePoint.continuous_coe
  have hfin : ∀ z : ℂ, f (pt z) ∈ closure (half : Set Sph) := fun z => by
    rw [hf]
    refine hsub ⟨foldC z, ?_, rfl⟩
    change 0 ≤ ((z.re : ℂ) + (|z.im| : ℝ) * Complex.I).im
    simp
  induction p using OnePoint.rec with
  | infty =>
    have hcl : IsClosed (f ⁻¹' closure (half : Set Sph)) := isClosed_closure.preimage f.continuous
    have hd : closure (range pt) = univ := OnePoint.denseRange_coe.closure_range
    have : closure (range pt) ⊆ f ⁻¹' closure (half : Set Sph) :=
      closure_minimal (by rintro _ ⟨z, rfl⟩; exact hfin z) hcl
    exact this (hd ▸ mem_univ _)
  | coe z => exact hfin z

/-- A boundary point of a uniformization does not go inside. -/
theorem boundary_not_mem {F : SphereMap} {U : Set Sph} (hF : Extended F half U)
    (hopen : ∀ s : Set Sph, IsOpen s → s ⊆ half → IsOpen (F '' s)) {p : Sph} (hp : p ∈ closure (half : Set Sph))
    (hp' : p ∉ (half : Set Sph)) : F p ∉ U := by
  intro h
  obtain ⟨⟨-, -, hbij, -, -⟩, hc⟩ := hF
  obtain ⟨q, hq, he⟩ := hbij.surjOn h
  have hpq : p ≠ q := fun h' => hp' (h' ▸ hq)
  obtain ⟨Np, Nq, hNp, hNq, hpN, hqN, hdis⟩ := t2_separation hpq
  have hN : IsOpen (F '' (Nq ∩ half)) := hopen _ (hNq.inter isRegion_half.1) inter_subset_right
  have hFp : F p ∈ F '' (Nq ∩ half) := ⟨q, ⟨hqN, hq⟩, he⟩
  have h1 : ∀ᶠ r in 𝓝[half] p, F r ∈ F '' (Nq ∩ half) :=
    ((hc p hp).mono subset_closure).tendsto.eventually (hN.mem_nhds hFp)
  have h2 : ∀ᶠ r in 𝓝[half] p, r ∈ Np ∩ half :=
    inter_mem (mem_nhdsWithin_of_mem_nhds (hNp.mem_nhds hpN)) self_mem_nhdsWithin
  have : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  obtain ⟨r, ⟨r', hr', hre⟩, hrN, hrh⟩ := (h1.and h2).exists
  have : r' = r := hbij.injOn hr'.2 hrh hre
  exact disjoint_left.1 hdis hrN (this ▸ hr'.1)

theorem complete {A : Curve} (hA : A.finish = pole) {F : SphereMap} {J : Set ℝ} {v : ℝ → ℝ}
    (h : ShoreChart A .left F J v) {t : ℝ} (ht : t ∈ v '' J) :
    ∃ (G : C(Sph, Sph)) (u : C(ℝ, ℝ)) (a b : ℚ), Chart A.rep G u a b ∧ t ∈ Ioo (u a) (u b) := by
  obtain ⟨⟨U, ⟨z0, hz0, hUz⟩, hF⟩, hJo, -, hvc, hmono, hmaps, hval⟩ := h
  replace hmono : StrictMonoOn v J := hmono
  obtain ⟨s, hs, rfl⟩ := ht
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hJo s hs
  obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s - ε < s by linarith)
  obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show s < s + ε by linarith)
  have hab : (a : ℝ) < b := ha2.trans hb1
  have hJ : Icc (a : ℝ) b ⊆ J := fun r hr => hball (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hr.1, hr.2])
  set u : C(ℝ, ℝ) := ⟨fun r => v (projIcc (a : ℝ) b hab.le r),
    (hvc.mono hJ).comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun r => (projIcc _ _ _ r).2⟩
    with hu
  have huv : ∀ r ∈ Icc (a : ℝ) b, u r = v r := fun r hr => by
    change v (projIcc (a : ℝ) b hab.le r) = v r
    rw [projIcc_of_mem hab.le hr]
  obtain ⟨fd, hfd, hfdz, hfdp⟩ := exists_fold
  have hFc : ContinuousOn F (closure (half : Set Sph)) := hF.2
  set G : C(Sph, Sph) := ⟨fun p => F (fd p), hFc.comp_continuous fd.continuous hfd⟩ with hG
  have hGz : ∀ z : ℂ, 0 ≤ z.im → G (pt z) = F (pt z) := fun z hz => by
    change F (fd (pt z)) = F (pt z)
    rw [hfdz z hz]
  have hGH : ∀ z ∈ H, G (pt z) = F (pt z) := fun z hz => hGz z (le_of_lt (show (0 : ℝ) < z.im from hz))
  have hFU := hF.1.2.2.1
  have hmemU : ∀ z ∈ H, F (pt z) ∈ U := fun z hz => hFU.mapsTo ⟨z, hz, rfl⟩
  have hUs : U ⊆ A.traceᶜ := hUz ▸ connectedComponentIn_subset _ _
  have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hA⟩
  have hpf : PoleFree G := fun z hz h => by
    rw [hGH z hz] at h
    exact hUs (h ▸ hmemU z hz) hpole
  have hd : DifferentiableOn ℂ (localCoord G) H := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    have h1 : DifferentiableAt ℂ (localCoord F) z :=
      hF.1.2.2.2.2 z ⟨z, hz, rfl⟩ (by rw [← hGH z hz]; exact hpf z hz)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_H.mem_nhds hz] with w hw
    exact congrArg value (hGH w hw)
  have hi : InjOn (fun z => G (pt z)) H := by
    intro z hz w hw he
    change G (pt z) = G (pt w) at he
    rw [hGH z hz, hGH w hw] at he
    exact OnePoint.coe_injective (hFU.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ he)
  have hg : Good G := ⟨hpf, hd, hi⟩
  -- the boundary goes to the trace
  have hopen : ∀ s : Set Sph, IsOpen s → s ⊆ half → IsOpen (F '' s) := by
    intro s hs hsh
    have hH : IsPreconnected H := (convex_halfSpace_im_gt (0 : ℝ)).isPreconnected
    have he : ∀ z ∈ H, F (pt z) = pt (localCoord G z) := by
      intro z hz
      have h1 := hpf z hz
      rw [hGH z hz] at h1
      have h2 : localCoord G z = value (F (pt z)) := congrArg value (hGH z hz)
      rw [h2]
      induction h : F (pt z) using OnePoint.rec with
      | infty => exact absurd h h1
      | coe w => rfl
    set V : Set ℂ := pt ⁻¹' s with hV
    have hVo : IsOpen V := hs.preimage OnePoint.continuous_coe
    have hVH : V ⊆ H := fun z hz => by
      obtain ⟨w, hw, h⟩ := hsh hz
      exact (OnePoint.coe_injective h) ▸ hw
    have hsV : s = pt '' V := by
      refine (image_preimage_eq_of_subset fun p hp => ?_).symm
      obtain ⟨w, -, h⟩ := hsh hp
      exact ⟨w, h⟩
    have ho : IsOpen (localCoord G '' V) := by
      rcases (hd.analyticOnNhd isOpen_H).is_constant_or_isOpen hH with ⟨w, hw⟩ | h
      · exfalso
        have h1 : (Complex.I : ℂ) ∈ H := show (0 : ℝ) < Complex.I.im by simp
        have h2 : (2 * Complex.I : ℂ) ∈ H := show (0 : ℝ) < (2 * Complex.I).im by simp
        have : Complex.I = 2 * Complex.I := hi h1 h2 (by
          change G (pt Complex.I) = G (pt (2 * Complex.I))
          rw [hGH _ h1, hGH _ h2, he _ h1, he _ h2, hw _ h1, hw _ h2])
        have := congrArg Complex.im this
        simp at this
      · exact h V hVH hVo
    have e : F '' s = pt '' (localCoord G '' V) := by
      rw [hsV, image_image, image_image]
      exact image_congr fun z hz => he z (hVH hz)
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ ho
  have hbd : ∀ p ∈ closure (half : Set Sph), p ∉ (half : Set Sph) → F p ∈ A.trace := by
    intro p hp hp'
    have hFp : F p ∈ closure U := by
      have h1 : F p ∈ closure (F '' half) := (hFc p hp).mono subset_closure |>.mem_closure_image hp
      rwa [hFU.image_eq] at h1
    have hnU : F p ∉ U := boundary_not_mem hF hopen hp hp'
    by_contra hcon
    apply hnU
    have hC : IsPreconnected (insert (F p) U) := by
      refine IsPreconnected.subset_closure (hF.1.2.1.2.isPreconnected) (subset_insert _ _) ?_
      exact insert_subset hFp subset_closure
    have hsub : insert (F p) U ⊆ connectedComponentIn A.traceᶜ z0 := by
      obtain ⟨w, hw⟩ := hF.1.2.1.2.nonempty
      have hw' : w ∈ connectedComponentIn A.traceᶜ z0 := hUz ▸ hw
      rw [connectedComponentIn_eq hw']
      exact hC.subset_connectedComponentIn (mem_insert_of_mem _ hw) (insert_subset hcon hUs)
    rw [hUz]
    exact hsub (mem_insert _ _)
  have hbdG : ∀ p : Sph, p ∈ closure (half : Set Sph) → p ∉ (half : Set Sph) → fd p = p → G p ∈ range A.rep := by
    intro p hp hp' he
    change F (fd p) ∈ range A.rep
    rw [he, ← trace_eq]
    exact hbd p hp hp'
  have hreal : ∀ r : ℝ, pt (r : ℂ) ∈ closure (half : Set Sph) ∧ pt (r : ℂ) ∉ (half : Set Sph) := by
    intro r
    refine ⟨?_, ?_⟩
    · have := hfd (pt (r : ℂ))
      rwa [hfdz _ (by simp)] at this
    · rintro ⟨w, hw, h⟩
      have : w = (r : ℂ) := OnePoint.coe_injective h
      subst this
      exact absurd (show (0 : ℝ) < (r : ℂ).im from hw) (by simp)
  have hpolecl : pole ∈ closure (half : Set Sph) := by
    have := hfd pole
    rwa [hfdp] at this
  have hpoleh : pole ∉ (half : Set Sph) := by
    rintro ⟨w, -, h⟩
    exact OnePoint.coe_ne_infty w h
  refine ⟨G, u, a, b, ⟨hab, hg, fun z hz => ?_, fun r => ?_, ?_, ?_, ?_, ?_, fun r hr => ?_⟩, ?_⟩
  · rw [← trace_eq, hGH z hz]
    exact hUs (hmemU z hz)
  · exact hbdG _ (hreal r).1 (hreal r).2 (hfdz _ (by simp))
  · exact hbdG _ hpolecl hpoleh hfdp
  · intro x hx y hy hxy
    rw [huv x hx, huv y hy]
    exact hmono (hJ hx) (hJ hy) hxy
  · rw [huv _ (left_mem_Icc.2 hab.le)]
    exact (hmaps (hJ (left_mem_Icc.2 hab.le))).1.le
  · rw [huv _ (right_mem_Icc.2 hab.le)]
    exact (hmaps (hJ (right_mem_Icc.2 hab.le))).2.le
  · rw [hGz _ (by simp), huv r hr, ← run_eq]
    exact hval r (hJ hr)
  · rw [huv _ (left_mem_Icc.2 hab.le), huv _ (right_mem_Icc.2 hab.le)]
    exact ⟨hmono (hJ (left_mem_Icc.2 hab.le)) hs ha2, hmono hs (hJ (right_mem_Icc.2 hab.le)) hb1⟩

end MoT.Pf.S18_N7m
