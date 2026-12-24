import MoT.Pf.S19_N19_2c
import IGBlueprint.Lib.N36_2FinFieOrd
import IGBlueprint.Lib.N36_2FinFieLaw
import IGBlueprint.Lib.N34_5FinAsm
import IGBlueprint.Lib.N34_5FinGro
import IGBlueprint.S32Walls
import IGBlueprint.S36Jordan
import MoT.SfcSides

/-!
# Node 19.N19.2, helpers: the disks cut off by the future at the start, and the filling of one disk

The mark is the origin and the targets are the points with dyadic coordinates. The disk of the future containing a target is read
from the walls of the origin, and its filling is independent of the walls, the past and the field off the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld

namespace MoT.Pf.S19_N19_2

/-- The disks of the future: the points, the samples of the walls from them, and the targets. -/
structure Setting (k : ℝ) where
  q : ℕ → ℂ
  j0 : ℕ
  q0 : q j0 = 0
  d : ℕ → ℂ
  d_inj : Function.Injective d
  d_range : range d = dyadicSeeds ⊤
  F : WPField (sd k).r → PlaneRay
  version : PlaneVersion (sd k) F
  L : ℕ → PlaneField → Ray
  R : ℕ → PlaneField → Ray
  base : ∀ n, Base k (d n) q L R

theorem exists_setting {k : ℝ} (hk : flowing k) : Nonempty (Setting k) := by
  obtain ⟨F, hF⟩ := N36_2Fin.exists_version hk
  obtain ⟨q, hq, hm⟩ := exists_sites (fun _ => 0) 0
  obtain ⟨j0, hj0⟩ := hm 0
  obtain ⟨d, hdi, hdr⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨L, R, B, -, -⟩ := exists_base IGBlueprint.Lib.N32_3Fin.n32_3 IGBlueprint.n34_3 IGBlueprint.n34_4 hk hF hq
  have hd : ∀ n, d n ∈ dyadicSeeds ⊤ := fun n => by
    have : d n ∈ N31_2Fin.dy := hdr ▸ mem_range_self n
    exact this
  have hdr' : range d = dyadicSeeds ⊤ := hdr
  refine ⟨⟨q, j0, hj0, d, hdi, hdr', F, hF, L, R, fun n => ?_⟩⟩
  have hq' : Sites q (d n) := ⟨hq.dense, hq.dy, hq.dy (hd n)⟩
  exact ⟨B.flow, hq', B.left, B.right, B.geo, B.cells, B.bdry, B.past, B.walls⟩

namespace Setting

variable {k : ℝ} (s : Setting k)

theorem flow (s : Setting k) : flowing k := (s.base 0).flow

theorem d_mem (n : ℕ) : s.d n ∈ dyadicSeeds ⊤ := s.d_range ▸ mem_range_self n

theorem zero_mem : (0 : ℂ) ∈ dyadicSeeds ⊤ := N32_2Fin.zero_mem_dy

/-- The walls from the origin. -/
def Wa (g : PlaneField) : Walls := wal s.L s.R s.j0 g

/-- The section from the origin. -/
def sc (g : PlaneField) : PlaneField := sec k s.L s.j0 g

/-- The lens of the disk of the future containing the target `n`, a function of the walls. -/
def lw (n : ℕ) (w : Walls) : Lens := diskAt k w .right (s.d n - s.q s.j0)

/-- The disk. -/
def win (n : ℕ) (w : Walls) : Window := (s.lw n w).window (s.q s.j0)

/-- The target `n` is visited after the origin. -/
def fut (n : ℕ) : Set PlaneField := act k (s.d n) s.q s.j0

/-- The target `n` is the first of the list in its disk of the future. -/
def occ (n : ℕ) (g : PlaneField) : Prop := g ∈ s.fut n ∧ ∀ i < n, s.d i ∉ points (s.win n (s.Wa g))

/-- The unsigned field of the disk. -/
def raw (n : ℕ) (g : PlaneField) : HField := (s.lw n (s.Wa g)).unsigned k (s.q s.j0) (s.sc g)

/-- The filling of the disk. -/
def fil (n : ℕ) (g : PlaneField) : Curve := plainFill (dual k) (-s.raw n g)

/-- The walls, the past and the field off the disk. -/
def bas (n : ℕ) (g : PlaneField) : Walls × Curve × Patch := N36_2Fin.Fie.bas k (s.d n) s.q s.L s.R s.j0 g

theorem raw_eq (n : ℕ) : s.raw n = N36_2Fin.Fie.rw' k (s.d n) s.q s.L s.R s.j0 := rfl

/-! ### The filling of one disk -/

theorem dual_wide (hk : flowing k) : 4 < dual k := by
  unfold dual
  rw [lt_div_iff₀ hk.1]
  linarith [hk.2]

theorem dual_dual (hk : flowing k) : dual (dual k) = k := by
  have : k ≠ 0 := hk.1.ne'
  unfold dual
  field_simp

theorem filling (hk : flowing k) : intrinsicPlain (dual k) (plainFill (dual k)) :=
  (IGBlueprint.n36_2 (dual k) (dual_wide hk)).1

theorem meas_fill (hk : flowing k) : Measurable (plainFill (dual k)) := (filling hk).1.1

theorem meas_fill_neg (hk : flowing k) : Measurable fun T : HField => plainFill (dual k) (-T) :=
  (meas_fill hk).comp N34_5FinDsk.meas_neg

/-- The law of the filling of a disk. -/
def mu (k : ℝ) : Measure Curve := (Word.bare.field (dual k)).map (plainFill (dual k))

theorem mu_eq (hk : flowing k) : mu k = (plainHeights (dual k)).law.map fun T : HField => plainFill (dual k) (-T) := by
  unfold mu
  rw [show Word.bare.field (dual k) = (plainHeights (dual k)).law.map (fun T : HField => -T) from
    (N36_2Fin.Fie.law_neg (dual k)).symm, Measure.map_map (meas_fill hk) N34_5FinDsk.meas_neg]
  rfl

theorem prob_mu (hk : flowing k) : IsProbabilityMeasure (mu k) := by
  have := N34_5FinDsk.prob_plain k
  rw [mu_eq hk]
  refine ⟨?_⟩
  rw [Measure.map_apply (meas_fill_neg hk) MeasurableSet.univ, preimage_univ, measure_univ]

/-- **The filling of one disk is independent of the walls, the past and the field off the disk.** -/
theorem cell_fil (n : ℕ) {A : Set (Walls × Curve × Patch)} (hA : MeasurableSet A) {B : Set Curve} (hB : MeasurableSet B) :
    plaw (sd k) {g | g ∈ s.fut n ∧ s.bas n g ∈ A ∧ s.fil n g ∈ B} =
      plaw (sd k) {g | g ∈ s.fut n ∧ s.bas n g ∈ A} * mu k B := by
  have hk := s.flow
  have h := N36_2Fin.Fie.cell (s.base n) s.j0
  obtain ⟨hF, hG, -, -, hr⟩ := h
  set B' : Set HField := (fun T : HField => plainFill (dual k) (-T)) ⁻¹' B with hB'
  have hB'm : MeasurableSet B' := ((meas_fill hk).comp N34_5FinDsk.meas_neg) hB
  have h1 := hr A B' hA hB'm
  rw [lintegral_const, Measure.restrict_apply_univ] at h1
  have e2 : mu k B = (plainHeights (dual k)).law B' := by
    rw [mu_eq hk, Measure.map_apply (meas_fill_neg hk) hB]
  have hfut : NullMeasurableSet (s.fut n) (plaw (sd k)) := by
    exact IGBlueprint.Lib.N34_5Fin.null_act (s.base n) s.j0
  have res : ∀ T : Set PlaneField, lawAt k (s.d n) s.q s.j0 T = plaw (sd k) (s.fut n ∩ T) := fun T => by
    show (plaw (sd k)).restrict (s.fut n) T = _
    rw [Measure.restrict_apply₀' hfut, inter_comm]
  rw [res, res] at h1
  rw [e2, mul_comm]
  exact h1

end Setting

end MoT.Pf.S19_N19_2
