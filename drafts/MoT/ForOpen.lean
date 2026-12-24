import MoT.ForItems
import MoT.SrfOpen

/-!
# Open obligations about the words of the forested lines

These are not numbered statements of the text. They say that the words of `ForBase`, `ForSurf`, `ForCut` are neither empty nor
arbitrary. Bodies are `sorry`, except where a proof is given.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.For

variable {γ : ℝ} {s : Side}

/-! ## 1. The record (docs/reading/sections-27-28.md, nodes F1, F4, F8, L1) -/

theorem isProb_diskSeed (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (diskSeed γ) := by sorry

theorem aemeasurable_toForest (hγ : γ ∈ Ioo (√2) 2) : AEMeasurable (toForest γ s) (rawForest γ) := by sorry

/-- The path is the stable process with `E e^{-λX_t} = e^{tλ^p}`, `p = 4/k`. -/
theorem path_isPosStable (hγ : γ ∈ Ioo (√2) 2) :
    Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (F : Forest γ s) => F.path t) (forestLaw γ s) := by sorry

/-- Given the path, the disks at the jumps are independent, of the laws of the rooted disks with the sizes of the jumps as perimeters. -/
theorem disk_condIndep (hγ : γ ∈ Ioo (√2) 2) :
    Lev.CondIndepMarks (forestLaw γ s) (MeasurableSpace.comap Forest.path MeasurableSpace.pi) (fun F => Lev.jumps F.path)
      (fun r F => F.disk r) (fun r F => rootedAt γ (Lev.jump F.path r)) := by sorry

theorem index_range (hγ : γ ∈ Ioo (√2) 2) : 1 < 4 / γ ^ 2 ∧ 4 / γ ^ 2 < 2 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h1 : 2 < γ ^ 2 := by have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num); nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h2 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  constructor
  · rw [lt_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith

/-- Almost every forested line is good, in particular its time is its generalized boundary length. It follows from `path_isPosStable`
and the statements of LEV. -/
theorem ae_good (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F ∂forestLaw γ s, F.Good := by
  have hp := index_range hγ
  filter_upwards [Lev.ae_isGoodPath hp one_pos (path_isPosStable (s := s) hγ), Lev.jumpClock hp (path_isPosStable (s := s) hγ)]
    with F h1 h2
  exact ⟨h1, fun t => (tendstoLocallyUniformlyOn_univ.2 h2).tendsto_at (mem_univ t)⟩

/-! ## 2. The length of a rooted disk -/

/-- The length of the disk of perimeter `l` exists on the whole line, also at the forgotten mark `0`; it has mass `l`, is diffuse with
full support, and follows the affine charts. So `bdryPt` runs once around the boundary. (Range `√2 < γ < 2`, that of the text and of every use; before 24
December the range was `0 < γ < 2`.) -/
theorem ae_rootLen (hγ : γ ∈ Ioo (√2) 2) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂diskAt γ 2 l, QuantumZipper.IsVagueLimitOnR univ (lenSeq γ h) (rootLen γ h) ∧ rootLen γ h univ = ENNReal.ofReal l ∧
      diffuseSupport univ (rootLen γ h) ∧ rootLen γ h = qLen γ h := by sorry

theorem rootLen_chart (hγ : γ ∈ Ioo (√2) 2) {l : ℝ} (hl : 0 < l) :
    ∀ᵐ h ∂diskAt γ 2 l, ∀ a b : ℝ, 0 < a → ∀ v,
      bdryPt γ h v = atInfinity (affChart a b) (bdryPt γ (chg γ hWin (affChart a b) h) v) := by sorry

/-! ## 3. The surface -/

/-- Reordering and rescaling the beads does not change the glued surface. Almost surely: the lengths of the beads must exist. -/
theorem glued_congr {W : ℝ} (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (F : Forests γ) :
    ∀ᵐ r ∂rawWedge γ W, ∀ r', plainBeads γ r' = plainBeads γ r → SameBeaded γ (glued γ r' F) (glued γ r F) := by sorry

/-- The filled forest is a proper space on which distinct disks shrink on compact stages: `{b ≤ n}` is compact, and the contour is
continuous and proper. (Text, "Here is an explicit realization".) -/
theorem ae_filled (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F ∂forestLaw γ s,
    (∀ n : ℝ, IsCompact {x | x ∈ filled F ∧ x.1 ≤ n}) ∧ Continuous (contourPt γ bare F) ∧
      (∀ t t', contourPt γ bare F t = contourPt γ bare F t' ↔ Lev.contour F.path t = Lev.contour F.path t') := by sorry

/-! ## 4. Cutting -/

/-- The walls of the counterflow line exist and are unique (docs/reading/sections-27-28.md C1, C3). -/
theorem ae_wall {ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, ∃! w, IsWall c s w := by sorry

/-- Pieces, middle and forests exist, and the sectors do not depend on the list. -/
theorem ae_counter_cut {ρ₁ ρ₂ : ℝ} (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, (∃ m, IsMiddle γ half midWalls r m) ∧ ∀ s, (∃ d : CutData, d.Of γ half (extWalls s) r) ∧
      ∀ d : CutData, d.Of γ half (extWalls s) r → exterior γ s r = plainBeads γ d.out := by sorry

/-- The same for the cone (docs/reading/sections-27-28.md K1). -/
theorem ae_cone_cut {W : ℝ} (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) :
    ∀ᵐ q ∂counterCone γ W, (∀ s, ∃! w, IsConeWall (q.2 0) s w) ∧ (∃ m, IsMiddle γ planeRegion coneMid (RawChain.single q) m) ∧
      ∃ d : CutData, d.Of γ (planeRegion \ (q.2 0).trace) coneRestWalls (RawChain.single q) := by sorry

end MoT.For
