import MoT.S33P5AB
import MoT.S32L6CE
import MoT.S35J1A
import MoT.S27FOA

/-!
# Piece 35.Z2a, part C: rational times are enough to read the lower forest of a code

`ext y`: the right continuous path with the rational values `y`. `rd s`: the rational values of the path of the lower forest of a code `s`.
`Fits s`: the list of `s` at negative times has the times and sizes of the jumps of `ext (rd s)`; a Borel event. Then the jumps of `ext (rd s)`
are the negative times of the list of `s` (`fits_falls`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2A

open MoT.Pf.S27_F1 (Psi Psi_eq measurable_Psi)

variable {γ : ℝ} {x : ℝ≥0 → ℝ}

/-- The values at rational times. -/
def restr (x : ℝ≥0 → ℝ) : ℚ≥0 → ℝ := fun q => x (q : ℝ≥0)

def upQ (t : ℝ≥0) (m : ℕ) : ℚ≥0 := (⌈t * 2 ^ m⌉₊ : ℚ≥0) / 2 ^ m

theorem upQ_coe (t : ℝ≥0) (m : ℕ) : ((upQ t m : ℚ≥0) : ℝ≥0) = S33P5A.up t m := by
  unfold upQ S33P5A.up; push_cast; rfl

/-- The path from its rational values. -/
def ext (y : ℚ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop fun m : ℕ => y (upQ t m)

theorem ext_restr (hx : IsCadlag x) : ext (restr x) = x := by
  funext t
  have h := S33P5A.atT_eq hx t
  unfold S33P5A.atT at h
  unfold ext restr
  simp only [upQ_coe]
  exact h

theorem measurable_ext : Measurable ext :=
  measurable_pi_iff.2 fun t => (StronglyMeasurable.limUnder (l := atTop) (f := fun (m : ℕ) (y : ℚ≥0 → ℝ) => y (upQ t m))
    fun _ => (measurable_pi_apply _).stronglyMeasurable).measurable

/-- The rational values of the path of the lower forest. -/
def rd (y : ℝ → ℝ) (q : ℚ≥0) : ℝ := limUnder atTop fun n : ℕ => y (-(((q : ℝ≥0) + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ))

theorem measurable_rd : Measurable rd :=
  measurable_pi_iff.2 fun q => (StronglyMeasurable.limUnder (l := atTop)
    (f := fun (n : ℕ) (y : ℝ → ℝ) => y (-(((q : ℝ≥0) + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ)))
    fun _ => (measurable_pi_apply _).stronglyMeasurable).measurable

theorem rd_two (hx : IsCadlag x) (y : ℝ≥0 → ℝ) : rd (Sk35.twoPath y x) = restr x := by
  funext q
  have h1 : Tendsto (fun n : ℕ => (q : ℝ≥0) + 1 / ((n : ℝ≥0) + 1)) atTop (𝓝[>] (q : ℝ≥0)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n =>
      show (q : ℝ≥0) < (q : ℝ≥0) + 1 / ((n : ℝ≥0) + 1) from lt_add_of_pos_right _ (by positivity)⟩
    simpa using (tendsto_const_nhds (x := (q : ℝ≥0))).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  refine Tendsto.limUnder_eq (((S32L6C.leftLim_right hx q).comp h1).congr fun n => ?_)
  have h2 : -(((q : ℝ≥0) + 1 / ((n : ℝ≥0) + 1) : ℝ≥0) : ℝ) < 0 := neg_lt_zero.2 (NNReal.coe_pos.2 (by positivity))
  rw [S35J1.two_neg y x h2, neg_neg, Real.toNNReal_coe]; rfl

/-! ## A Borel set of paths -/

theorem exists_paths (hγ : γ ∈ Ioo (√2) 2) (e : Side) : ∃ A : Set (ℚ≥0 → ℝ), MeasurableSet A ∧ (∀ y ∈ A, IsCadlag (ext y)) ∧
    ∀ᵐ F ∂For.forestLaw γ e, IsCadlag F.path ∧ restr F.path ∈ A := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace (Option (ℝ × ℝ × HField)) := Lib.N79_1Std.option_standard
  have hstd : StandardBorelSpace For.RawForest := inferInstanceAs (StandardBorelSpace (ℕ → Option (ℝ × ℝ × HField)))
  obtain ⟨hm, hs⟩ := MoT.S27FO.l1_path hγ
  let f : For.RawForest → ℚ≥0 → ℝ := fun r => restr (For.rawPath (4 / γ ^ 2) r)
  have mf : Measurable f := measurable_pi_iff.2 fun q => hm q
  obtain ⟨B, hB, mB, hBc⟩ : ∃ B : Set For.RawForest, (∀ r ∈ B, IsCadlag (For.rawPath (4 / γ ^ 2) r)) ∧ MeasurableSet B ∧
      ∀ᵐ r ∂For.rawForest γ, r ∈ B := by
    obtain ⟨N, h4, h5, h6⟩ := exists_measurable_superset_of_null (ae_iff.1 hs.cadlag)
    refine ⟨Nᶜ, fun r hr => by_contra fun h => hr (h4 h), h5.compl, ?_⟩
    rw [ae_iff]; simpa using h6
  have hU : LQGMetric.UMeasurableSet (f '' B) := LQGMetric.UMeasurableSet.image mf mB
  have : IsProbabilityMeasure ((For.rawForest γ).map f) :=
    (Measure.isProbabilityMeasure_map_iff mf.aemeasurable).2 inferInstance
  obtain ⟨A, h1, h2, h3⟩ := (hU ((For.rawForest γ).map f) inferInstance).exists_measurable_subset_ae_eq
  have h4 : ∀ᵐ r ∂For.rawForest γ, f r ∈ A := by
    filter_upwards [ae_of_ae_map mf.aemeasurable h3.mem_iff, hBc] with r hr hr'
    exact hr.2 ⟨r, hr', rfl⟩
  have mr : Measurable fun F : For.Forest γ e => restr F.path := measurable_pi_iff.2 fun q => S33P3A.measurable_path _
  refine ⟨A, h2, fun y hy => ?_, ?_⟩
  · obtain ⟨r, hr, rfl⟩ := h1 hy
    show IsCadlag (ext (restr _))
    rw [ext_restr (hB r hr)]; exact hB r hr
  · unfold For.forestLaw
    have hS : MeasurableSet {F : For.Forest γ e | IsCadlag F.path ∧ restr F.path ∈ A} := S33P3A.measurableSet_cad.inter (mr h2)
    refine (ae_map_iff (MoT.Pf.S27_L1.aemeasurable_toForest hγ) hS).2 ?_
    filter_upwards [h4, hBc] with r hr hr'
    exact ⟨hB r hr', hr⟩

/-! ## The times of the list -/

/-- The entries of a code at times `[-n,0)`, not before `-q`, of size above `b`. -/
def cellL (γ : ℝ) (b : ℝ) (n : ℕ) (q : ℝ) : Set (ℝ × ℝ × For.RDisk γ) := {p | (-(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ b < p.2.1) ∧ -p.1 ≤ q}

/-- The jumps at times up to `n` and `q`, of size above `b`. -/
def cellX (b : ℝ) (n : ℕ) (q : ℝ) : Set (ℝ≥0 × ℝ) := {p | ((p.1 : ℝ) ≤ n ∧ b < p.2) ∧ (p.1 : ℝ) ≤ q}

theorem measurable_cellL (b : ℝ) (n : ℕ) (q : ℝ) : MeasurableSet (cellL γ b n q) :=
  ((measurableSet_le measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))).inter (measurableSet_le measurable_fst.neg measurable_const)

theorem measurable_cellX (b : ℝ) (n : ℕ) (q : ℝ) : MeasurableSet (cellX b n q) :=
  ((measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter (measurableSet_lt measurable_const measurable_snd)).inter
    (measurableSet_le measurable_fst.coe_nnreal_real measurable_const)

/-- The list at negative times has the times and sizes of the jumps of the path read at rational times. -/
def Fits (s : Zip.SideCode γ) : Prop :=
  ∀ (b : ℚ) (n : ℕ) (q : ℚ), 0 < b → s.list (cellL γ b n q) = Psi (ext (rd s.path)) (cellX b n q)

theorem measurable_code : Measurable fun s : Zip.SideCode γ => (s.path, s.list) := comap_measurable _

theorem measurable_low : Measurable fun s : Zip.SideCode γ => ext (rd s.path) :=
  measurable_ext.comp (measurable_rd.comp (measurable_fst.comp measurable_code))

theorem measurable_fits : MeasurableSet {s : Zip.SideCode γ | Fits s} := by
  unfold Fits
  simp only [ofPred_forall]
  refine MeasurableSet.iInter fun b => .iInter fun n => .iInter fun q => .iInter fun _ => measurableSet_eq_fun ?_ ?_
  · exact (Measure.measurable_coe (measurable_cellL b n q)).comp (measurable_snd.comp measurable_code)
  · exact (Measure.measurable_coe (measurable_cellX b n q)).comp (measurable_Psi.comp measurable_low)

/-- Two measures on times with the same masses of the rational rays. -/
theorem same_atoms {μ ν : Measure ℝ} [IsFiniteMeasure ν] {n : ℕ} (h : ∀ q : ℚ, μ (Iic (q : ℝ)) = ν (Iic (q : ℝ)))
    (h1 : μ (Ioi (n : ℝ)) = 0) (h2 : ν (Ioi (n : ℝ)) = 0) : μ = ν := by
  have hu : μ univ = ν univ := by
    have e : (univ : Set ℝ) = Iic (((n : ℚ) : ℝ)) ∪ Ioi (n : ℝ) := by rw [Rat.cast_natCast, Iic_union_Ioi]
    have hd : ∀ m : Measure ℝ, m (Ioi (n : ℝ)) = 0 → m (Iic ((n : ℚ) : ℝ) ∪ Ioi (n : ℝ)) = m (Iic ((n : ℚ) : ℝ)) := fun m hm =>
      le_antisymm ((measure_union_le _ _).trans (by rw [hm, add_zero])) (measure_mono subset_union_left)
    rw [e, hd μ h1, hd ν h2, h]
  have : IsFiniteMeasure μ := ⟨by rw [hu]; exact measure_lt_top _ _⟩
  refine ext_of_generate_finite _ (Real.borelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat) Real.isPiSystem_Iic_rat ?_ hu
  intro s hs
  obtain ⟨q, hq⟩ := mem_iUnion.1 hs
  rw [mem_singleton_iff.1 hq]; exact h q

theorem list_zero (s : Zip.SideCode γ) {B : Set (ℝ × ℝ × For.RDisk γ)} (hB : MeasurableSet B) :
    s.list B = 0 ↔ ∀ r ∈ Zip.falls s.path, (r, -Lev.jump s.path r, s.mark r) ∉ B := by
  rw [Zip.SideCode.list, Measure.sum_apply _ hB, ENNReal.tsum_eq_zero, Subtype.forall]
  refine forall₂_congr fun v hv => ?_
  rw [Measure.dirac_apply' _ hB]
  by_cases h : (v, -Lev.jump s.path v, s.mark v) ∈ B <;> simp [h]

/-- The same masses of all cells give the same masses of single times. -/
theorem fits_atom {s : Zip.SideCode γ} (h : Fits s) (hx : IsCadlag (ext (rd s.path))) {b : ℚ} (hb : 0 < b) (n : ℕ) (v : ℝ≥0) :
    s.list {p | (-(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ (b : ℝ) < p.2.1) ∧ -p.1 = v} =
      Lev.markMeasure (Lev.jumps (ext (rd s.path))) (Lev.jump (ext (rd s.path))) {p | ((p.1 : ℝ) ≤ n ∧ (b : ℝ) < p.2) ∧ (p.1 : ℝ) = v} := by
  set x := ext (rd s.path) with hxd
  have hb' : (0 : ℝ) < b := Rat.cast_pos.2 hb
  have mL : MeasurableSet {p : ℝ × ℝ × For.RDisk γ | -(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ (b : ℝ) < p.2.1} :=
    (measurableSet_le measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))
  have mX : MeasurableSet {p : ℝ≥0 × ℝ | (p.1 : ℝ) ≤ n ∧ (b : ℝ) < p.2} :=
    (measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter (measurableSet_lt measurable_const measurable_snd)
  have mf : Measurable fun p : ℝ × ℝ × For.RDisk γ => -p.1 := measurable_fst.neg
  have mg : Measurable fun p : ℝ≥0 × ℝ => (p.1 : ℝ) := measurable_fst.coe_nnreal_real
  let μ : Measure ℝ := (s.list.restrict {p | -(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ (b : ℝ) < p.2.1}).map fun p => -p.1
  let ν : Measure ℝ := ((Lev.markMeasure (Lev.jumps x) (Lev.jump x)).restrict {p | (p.1 : ℝ) ≤ n ∧ (b : ℝ) < p.2}).map fun p => (p.1 : ℝ)
  have eμ : ∀ S : Set ℝ, MeasurableSet S → μ S = s.list {p | (-(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ (b : ℝ) < p.2.1) ∧ -p.1 ∈ S} := fun S hS => by
    show Measure.map _ _ S = _
    rw [Measure.map_apply mf hS, Measure.restrict_apply (mf hS), inter_comm]; rfl
  have eν : ∀ S : Set ℝ, MeasurableSet S →
      ν S = Lev.markMeasure (Lev.jumps x) (Lev.jump x) {p | ((p.1 : ℝ) ≤ n ∧ (b : ℝ) < p.2) ∧ (p.1 : ℝ) ∈ S} := fun S hS => by
    show Measure.map _ _ S = _
    rw [Measure.map_apply mg hS, Measure.restrict_apply (mg hS), inter_comm]; rfl
  have : IsFiniteMeasure ν := by
    refine ⟨?_⟩
    rw [eν _ MeasurableSet.univ]
    refine S33P3A.marks_fin (mX.inter (mg MeasurableSet.univ)) ((Pf.S27_F1.finite_jumps hx hb' (n : ℝ≥0)).subset ?_)
    rintro v ⟨-, h1, -⟩
    exact ⟨NNReal.coe_le_coe.1 (by simpa using h1.1), h1.2.trans_le (le_abs_self _)⟩
  have e : μ = ν := by
    refine same_atoms (n := n) (fun q => ?_) ?_ ?_
    · rw [eμ _ measurableSet_Iic, eν _ measurableSet_Iic, ← Psi_eq hx]
      exact h b n q hb
    · rw [eμ _ measurableSet_Ioi]
      refine measure_mono_null (t := ∅) (fun p hp => ?_) measure_empty
      have h1 := hp.1.1; have h2 : (n : ℝ) < -p.1 := hp.2
      linarith
    · rw [eν _ measurableSet_Ioi]
      refine measure_mono_null (t := ∅) (fun p hp => ?_) measure_empty
      exact absurd hp.1.1 (not_le.2 hp.2)
  have h1 := eμ {(v : ℝ)} (measurableSet_singleton _)
  rw [e, eν _ (measurableSet_singleton _)] at h1
  exact h1.symm

/-- The negative times of the list are the jumps of the path read at rational times. -/
theorem fits_falls {s : Zip.SideCode γ} (h : Fits s) (hx : IsCadlag (ext (rd s.path))) {v : ℝ≥0} (hv : 0 < v) :
    -(v : ℝ) ∈ Zip.falls s.path ↔ v ∈ Lev.jumps (ext (rd s.path)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (v : ℝ)
  have hv' : (0 : ℝ) < v := NNReal.coe_pos.2 hv
  have mL : ∀ b : ℚ, MeasurableSet {p : ℝ × ℝ × For.RDisk γ | (-(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ (b : ℝ) < p.2.1) ∧ -p.1 = v} := fun b =>
    ((measurableSet_le measurable_const measurable_fst).inter ((measurableSet_lt measurable_fst measurable_const).inter
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_snd)))).inter (measurableSet_eq_fun measurable_fst.neg measurable_const)
  have mX : ∀ b : ℚ, MeasurableSet {p : ℝ≥0 × ℝ | ((p.1 : ℝ) ≤ n ∧ (b : ℝ) < p.2) ∧ (p.1 : ℝ) = v} := fun b =>
    ((measurableSet_le measurable_fst.coe_nnreal_real measurable_const).inter (measurableSet_lt measurable_const measurable_snd)).inter
      (measurableSet_eq_fun measurable_fst.coe_nnreal_real measurable_const)
  constructor
  · intro hf
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (neg_pos.2 (show Lev.jump s.path (-(v : ℝ)) < 0 from hf))
    have h1 : ¬ s.list {p | (-(n : ℝ) ≤ p.1 ∧ p.1 < 0 ∧ (b : ℝ) < p.2.1) ∧ -p.1 = v} = 0 := fun h0 =>
      (list_zero s (mL b)).1 h0 _ hf ⟨⟨neg_le_neg hn, neg_lt_zero.2 hv', hb'⟩, neg_neg _⟩
    rw [fits_atom h hx (Rat.cast_pos.1 hb) n v, S33P3A.marks_zero (mX b)] at h1
    push Not at h1
    obtain ⟨w, hw, -, h2⟩ := h1
    rwa [← NNReal.coe_injective h2]
  · intro hf
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show 0 < Lev.jump (ext (rd s.path)) v from hf)
    have h1 : ¬ Lev.markMeasure (Lev.jumps (ext (rd s.path))) (Lev.jump (ext (rd s.path))) {p | ((p.1 : ℝ) ≤ n ∧ (b : ℝ) < p.2) ∧ (p.1 : ℝ) = v} = 0 :=
      fun h0 => (S33P3A.marks_zero (mX b)).1 h0 v hf ⟨⟨hn, hb'⟩, rfl⟩
    rw [← fits_atom h hx (Rat.cast_pos.1 hb) n v, list_zero s (mL b)] at h1
    push Not at h1
    obtain ⟨w, hw, -, h2⟩ := h1
    rwa [← h2, neg_neg]

end MoT.S35Z2A
