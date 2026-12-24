import MoT.S35Z2AC

/-!
# Piece 35.Z2a, part D: the lower forest is a Borel function of one side of the code

`exists_low`: a Borel map from the codes of one side to the forests, which gives back the forest `F` from the code of any upper surface with `F`
below, for almost every `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2A

open MoT.Pf.S27_F1 (Psi Psi_eq measurable_Psi)

variable {γ : ℝ} {x : ℝ≥0 → ℝ}

theorem measurable_restr {T : Type} [MeasurableSpace T] {S : Set T} (hS : MeasurableSet S) : Measurable fun μ : Measure T => μ.restrict S :=
  Measure.measurable_of_measurable_coe _ fun B hB => by
    simp only [Measure.restrict_apply hB]
    exact Measure.measurable_coe (hB.inter hS)

theorem jumps_pos {v : ℝ≥0} (hv : v ∈ Lev.jumps x) : 0 < v := pos_iff_ne_zero.2 fun h => by
  have h1 : 0 < Lev.jump x v := hv
  rw [h, S35J1.jump_at_zero] at h1; exact lt_irrefl _ h1

/-- The part of a list at negative times, as a sum over the jumps of `x`. -/
theorem neg_list {T : Type} [MeasurableSpace T] {s : Zip.SideCode γ} (hf : ∀ v : ℝ≥0, 0 < v → (-(v : ℝ) ∈ Zip.falls s.path ↔ v ∈ Lev.jumps x))
    {φ : ℝ × ℝ × For.RDisk γ → T} (mφ : Measurable φ) {m : ℝ≥0 → T}
    (hm : ∀ v ∈ Lev.jumps x, φ (-(v : ℝ), -Lev.jump s.path (-(v : ℝ)), s.mark (-(v : ℝ))) = m v) :
    (s.list.restrict {p | p.1 < 0}).map φ = Measure.sum fun v : Lev.jumps x => Measure.dirac (m v) := by
  ext B hB
  have hN : MeasurableSet {p : ℝ × ℝ × For.RDisk γ | p.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have hS := (mφ hB).inter hN
  rw [Measure.map_apply mφ hB, Measure.restrict_apply (mφ hB), Zip.SideCode.list, Measure.sum_apply _ hS, Measure.sum_apply _ hB]
  let j : Lev.jumps x → Zip.falls s.path := fun v => ⟨-((v : ℝ≥0) : ℝ), (hf v (jumps_pos v.2)).2 v.2⟩
  have hj : Function.Injective j := fun v w h => Subtype.ext (NNReal.coe_injective (neg_injective (congrArg Subtype.val h)))
  rw [← hj.tsum_eq]
  · refine tsum_congr fun v => ?_
    have h0 : -((v : ℝ≥0) : ℝ) < 0 := neg_lt_zero.2 (NNReal.coe_pos.2 (jumps_pos v.2))
    rw [Measure.dirac_apply' _ hS, Measure.dirac_apply' _ hB, ← hm v v.2]
    by_cases h : φ (-((v : ℝ≥0) : ℝ), -Lev.jump s.path (-((v : ℝ≥0) : ℝ)), s.mark (-((v : ℝ≥0) : ℝ))) ∈ B
    · rw [indicator_of_mem h, indicator_of_mem]
      · rfl
      · exact ⟨h, h0⟩
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h h'.1]
  · intro r hr
    rw [Function.mem_support, Measure.dirac_apply' _ hS] at hr
    have h1 : (r : ℝ) < 0 := (mem_of_indicator_ne_zero hr).2
    have h2 : (((-(r : ℝ)).toNNReal : ℝ≥0) : ℝ) = -r := Real.coe_toNNReal _ (by linarith)
    have h3 : -((((-(r : ℝ)).toNNReal : ℝ≥0)) : ℝ) = r := by rw [h2, neg_neg]
    exact ⟨⟨(-(r : ℝ)).toNNReal, (hf _ (Real.toNNReal_pos.2 (by linarith))).1 (by rw [h3]; exact r.2)⟩, Subtype.ext h3⟩

theorem falls_two (hx : IsCadlag x) (y : ℝ≥0 → ℝ) {v : ℝ≥0} (hv : 0 < v) : -(v : ℝ) ∈ Zip.falls (Sk35.twoPath y x) ↔ v ∈ Lev.jumps x := by
  show Lev.jump (Sk35.twoPath y x) (-(v : ℝ)) < 0 ↔ 0 < Lev.jump x v
  rw [S35J1.jump_neg hx hv, neg_lt_zero]

theorem measurable_size : Measurable fun p : ℝ × ℝ × For.RDisk γ => ((-p.1).toNNReal, p.2.1) :=
  measurable_fst.neg.real_toNNReal.prodMk (measurable_fst.comp measurable_snd)

theorem measurable_disk : Measurable fun p : ℝ × ℝ × For.RDisk γ => ((-p.1).toNNReal, p.2.2) :=
  measurable_fst.neg.real_toNNReal.prodMk (measurable_snd.comp measurable_snd)

/-- The code of a figure fits. -/
theorem fits_code (z : HField × Curve) (e : Side) {F : For.Forest γ e.opp} (hF : IsCadlag F.path) : Fits (Zip.sideCode γ z e F) := by
  intro b n q _
  have h1 : rd (Zip.sideCode γ z e F).path = restr F.path := rd_two hF _
  rw [h1, ext_restr hF, Psi_eq hF]
  have h2 := neg_list (s := Zip.sideCode γ z e F) (x := F.path) (fun v hv => falls_two hF _ hv) measurable_size
    (m := fun v => (v, Lev.jump F.path v)) fun v hv => by
      show ((- -(v : ℝ)).toNNReal, -Lev.jump (Sk35.twoPath (Zip.netPath γ z e) F.path) (-(v : ℝ))) = _
      rw [neg_neg, Real.toNNReal_coe, S35J1.jump_neg hF (jumps_pos hv), neg_neg]
  show _ = Measure.sum (fun v : Lev.jumps F.path => Measure.dirac ((v : ℝ≥0), Lev.jump F.path v)) _
  rw [← h2, Measure.map_apply measurable_size (measurable_cellX b n q), Measure.restrict_apply (measurable_size (measurable_cellX b n q))]
  congr 1
  ext p
  constructor
  · rintro ⟨⟨h3, h4, h5⟩, h6⟩
    have h7 : (((-p.1).toNNReal : ℝ≥0) : ℝ) = -p.1 := Real.coe_toNNReal _ (by linarith)
    refine ⟨⟨⟨?_, h5⟩, ?_⟩, h4⟩
    · show (((-p.1).toNNReal : ℝ≥0) : ℝ) ≤ n
      rw [h7]; linarith
    · show (((-p.1).toNNReal : ℝ≥0) : ℝ) ≤ q
      rw [h7]; exact h6
  · rintro ⟨⟨⟨h3, h5⟩, h6⟩, h4⟩
    have h4 : p.1 < 0 := h4
    have h7 : (((-p.1).toNNReal : ℝ≥0) : ℝ) = -p.1 := Real.coe_toNNReal _ (by linarith)
    have h3 : (((-p.1).toNNReal : ℝ≥0) : ℝ) ≤ n := h3
    have h6 : (((-p.1).toNNReal : ℝ≥0) : ℝ) ≤ q := h6
    rw [h7] at h3 h6
    exact ⟨⟨by linarith, h4, h5⟩, h6⟩

/-- The forest which is read from one side of a code. -/
def low (A : Set (ℚ≥0 → ℝ)) (s' : Side) (s : Zip.SideCode γ) : For.Forest γ s' :=
  if rd s.path ∈ A ∧ Fits s then
    ⟨ext (rd s.path), fun v => if v ∈ Lev.jumps (ext (rd s.path)) then s.mark (-(v : ℝ)) else default, fun _ hv => ite_eq_right hv⟩
  else default

theorem forest_ext {s' : Side} {F G : For.Forest γ s'} (h1 : F.path = G.path) (h2 : F.disk = G.disk) : F = G := by
  cases F; cases G; cases h1; cases h2; rfl

theorem low_code {A : Set (ℚ≥0 → ℝ)} (z : HField × Curve) (e : Side) {F : For.Forest γ e.opp} (hF : IsCadlag F.path) (hA : restr F.path ∈ A) :
    low A e.opp (Zip.sideCode γ z e F) = F := by
  have h1 : rd (Zip.sideCode γ z e F).path = restr F.path := rd_two hF _
  unfold low
  rw [ite_eq_left ⟨by rw [h1]; exact hA, fits_code z e hF⟩]
  have h2 : ext (rd (Zip.sideCode γ z e F).path) = F.path := by rw [h1, ext_restr hF]
  refine forest_ext h2 (funext fun v => ?_)
  show (if v ∈ Lev.jumps (ext (rd (Zip.sideCode γ z e F).path)) then _ else _) = _
  rw [h2]
  by_cases hv : v ∈ Lev.jumps F.path
  · rw [ite_eq_left hv]
    show (if 0 ≤ -(v : ℝ) then _ else F.disk (- -(v : ℝ)).toNNReal) = _
    rw [ite_eq_right (not_le.2 (neg_lt_zero.2 (NNReal.coe_pos.2 (jumps_pos hv)))), neg_neg, Real.toNNReal_coe]
  · rw [ite_eq_right hv, F.off v hv]

theorem low_pos {A : Set (ℚ≥0 → ℝ)} {s' : Side} {s : Zip.SideCode γ} (h : rd s.path ∈ A ∧ Fits s) :
    (low A s' s).path = ext (rd s.path) ∧
      (low A s' s).disk = fun v => if v ∈ Lev.jumps (ext (rd s.path)) then s.mark (-(v : ℝ)) else default := by
  unfold low; rw [ite_eq_left h]; exact ⟨rfl, rfl⟩

theorem low_neg {A : Set (ℚ≥0 → ℝ)} {s' : Side} {s : Zip.SideCode γ} (h : ¬ (rd s.path ∈ A ∧ Fits s)) : low A s' s = default := by
  unfold low; exact ite_eq_right h

/-- The marks of a forest at its jumps. -/
def marks {s' : Side} (F : For.Forest γ s') : Measure (ℝ≥0 × For.RDisk γ) := Lev.markMeasure (Lev.jumps F.path) F.disk

/-- The marks of a list at negative times. -/
def negMarks (s : Zip.SideCode γ) : Measure (ℝ≥0 × For.RDisk γ) := (s.list.restrict {p | p.1 < 0}).map fun p => ((-p.1).toNNReal, p.2.2)

theorem measurable_negMarks : Measurable (negMarks (γ := γ)) := by
  have mneg : MeasurableSet {p : ℝ × ℝ × For.RDisk γ | p.1 < 0} := measurableSet_lt measurable_fst measurable_const
  have h1 := measurable_restr mneg
  have h2 : Measurable fun s : Zip.SideCode γ => s.list := measurable_snd.comp measurable_code
  exact (Measure.measurable_map _ measurable_disk).comp (h1.comp h2)

theorem low_marks {A : Set (ℚ≥0 → ℝ)} (hA : ∀ y ∈ A, IsCadlag (ext y)) {s' : Side} {s : Zip.SideCode γ} (h : rd s.path ∈ A ∧ Fits s) :
    marks (low A s' s) = negMarks s := by
  have h1 : marks (low A s' s) = Measure.sum fun v : Lev.jumps (ext (rd s.path)) =>
      Measure.dirac ((v : ℝ≥0), if (v : ℝ≥0) ∈ Lev.jumps (ext (rd s.path)) then s.mark (-((v : ℝ≥0) : ℝ)) else default) := by
    unfold marks; rw [(low_pos h).1, (low_pos h).2]; rfl
  have hf : ∀ v : ℝ≥0, 0 < v → (-(v : ℝ) ∈ Zip.falls s.path ↔ v ∈ Lev.jumps (ext (rd s.path))) := fun v hv => fits_falls h.2 (hA _ h.1) hv
  generalize ext (rd s.path) = x at h1 hf
  have h2 := neg_list hf measurable_disk (m := fun v => (v, if v ∈ Lev.jumps x then s.mark (-(v : ℝ)) else default)) fun v hv => by
    simp only [neg_neg, Real.toNNReal_coe, ite_eq_left hv]
  rw [h1]; exact h2.symm

theorem measurable_low_map {A : Set (ℚ≥0 → ℝ)} (mA : MeasurableSet A) (hA : ∀ y ∈ A, IsCadlag (ext y)) (s' : Side) :
    Measurable (low (γ := γ) A s') := by
  have mG : MeasurableSet {s : Zip.SideCode γ | rd s.path ∈ A ∧ Fits s} :=
    ((measurable_rd.comp (measurable_fst.comp measurable_code)) mA).inter measurable_fits
  have m1 : Measurable fun s : Zip.SideCode γ => (low A s' s).path := by
    have e : (fun s : Zip.SideCode γ => (low A s' s).path) =
        fun s => if s ∈ {s : Zip.SideCode γ | rd s.path ∈ A ∧ Fits s} then ext (rd s.path) else (default : For.Forest γ s').path := by
      funext s
      split_ifs with h
      · exact (low_pos h).1
      · rw [low_neg h]
    rw [e]; exact Measurable.ite mG measurable_low measurable_const
  have m2 : Measurable fun s : Zip.SideCode γ => marks (low A s' s) := by
    have e : (fun s : Zip.SideCode γ => marks (low A s' s)) =
        fun s => if s ∈ {s : Zip.SideCode γ | rd s.path ∈ A ∧ Fits s} then negMarks s else marks (default : For.Forest γ s') := by
      funext s
      split_ifs with h
      · exact low_marks hA h
      · rw [low_neg h]
    rw [e]; exact Measurable.ite mG measurable_negMarks measurable_const
  have m3 : Measurable fun s : Zip.SideCode γ => IsCadlag (low A s' s).path := by
    have e : (fun s : Zip.SideCode γ => IsCadlag (low A s' s).path) =
        fun s => if s ∈ {s : Zip.SideCode γ | rd s.path ∈ A ∧ Fits s} then True else IsCadlag (default : For.Forest γ s').path := by
      funext s
      split_ifs with h
      · rw [(low_pos h).1]; exact eq_true (hA _ h.1)
      · rw [low_neg h]
    rw [e]; exact Measurable.ite mG measurable_const measurable_const
  exact measurable_comap_iff.2 ((m1.prodMk m2).prodMk m3)

/-- **The lower forest is read from the code of its side.** -/
theorem exists_low (hγ : γ ∈ Ioo (√2) 2) (e : Side) : ∃ L : Zip.SideCode γ → For.Forest γ e.opp, Measurable L ∧
    ∀ᵐ F ∂For.forestLaw γ e.opp, ∀ z, L (Zip.sideCode γ z e F) = F := by
  obtain ⟨A, h1, h2, h3⟩ := exists_paths hγ e.opp
  exact ⟨low A e.opp, measurable_low_map h1 h2 _, h3.mono fun F hF z => low_code z e hF.1 hF.2⟩

end MoT.S35Z2A
