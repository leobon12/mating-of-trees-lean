import MoT.S27GCG
import MoT.S27GCD

/-!
# Piece 27.G4, part H: almost every pair is as in `Typ`

The disks are full (27.F6, as in `S27F6.ae_disks`), the visits are those of 27.G4v (`S27GE.g4_visits`) and 29.N2 (`S29N2.single_visits`), and no
time is followed by an interval on which both paths stay above their left limits (`bubble`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S27F6 MoT.S34J1 MoT.Sk28 MoT.Pf.S27_F1

variable {γ : ℝ} {s : Side}

/-- Almost surely all disks of a forested line are full. -/
theorem ae_full (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ F : Forest γ s ∂forestLaw γ s, ∀ v ∈ jumps F.path, Full2 γ (F.disk v).rep := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hP := MoT.GEN.isProb_diskSeed hγ'
  obtain ⟨A, hA, h1, h4, h2, h3⟩ := exists_full (μ := diskSeed γ) hγ' (seed_full2 hγ)
  have k1 : ∀ᵐ F : Forest γ s ∂forestLaw γ s, ∀ j n : ℕ, ∀ a b : ℚ,
      sz (lev j) n F.path ∈ Ioo (a : ℝ) b → F.disk (Pf.S27_F1.tm (lev j) n F.path) ∈ dset γ A (win a b) :=
    ae_all_iff.2 fun j => ae_all_iff.2 fun n => ae_all_iff.2 fun a => ae_all_iff.2 fun b => one_label hγ hA h1 h2 h3 h4 j n a b
  filter_upwards [k1, ae_good (s := s) hγ] with F hF hg v hv
  obtain ⟨j, n, e1, e2⟩ := exists_label hg.1.cadlag hv
  obtain ⟨a, ha⟩ := exists_rat_lt (jump F.path v)
  obtain ⟨b, hb⟩ := exists_rat_gt (jump F.path v)
  have h5 := hF j n a b (by rw [e2]; exact ⟨ha, hb⟩)
  rw [e1] at h5
  obtain ⟨g, hg, he, -⟩ := h5
  exact h1 _ (same_disk hγ' h1 h2 (he.trans (RDisk.mk_rep _).symm) hg).1

theorem ae_pair {R : (s : Side) → Forest γ s → Prop} (h : ∀ s, ∀ᵐ F ∂forestLaw γ s, R s F) :
    ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ s, R s (pairOf q s) := by
  have hP1 : IsProbabilityMeasure (forestLaw γ .left) := inferInstance
  have hP2 : IsProbabilityMeasure (forestLaw γ .right) := inferInstance
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (h .left), Measure.quasiMeasurePreserving_snd.ae (h .right)] with q h1 h2 s
  cases s
  · exact h1
  · exact h2

/-- **Almost every pair is as in `Typ`, for every welding of it.** -/
theorem ae_typ (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right),
    ∀ (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos), Welding γ m (pairOf q) φ → Typ (pairOf q) φ := by
  filter_upwards [ae_pair fun s => ae_reg (s := s) hγ, ae_pair fun s => ae_good (s := s) hγ, ae_pair fun s => ae_full (s := s) hγ,
    S27GE.g4_visits γ hγ, (S29N2.single_visits hγ).2.2.1, bubble hγ] with q h1 h2 h3 h4 h5 h6 m φ W
  have h7 : ∀ s, ∀ v ∈ jumps (pairOf q s).path, (v < circleTime (pairOf q s).path v 0 ∧
      {t | cc (pairOf q) φ t = φ s (contourPt γ bare (pairOf q s) v)} = {v, circleTime (pairOf q s).path v 0}) ∧
      ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) (jump (pairOf q s).path v)),
        {t | cc (pairOf q) φ t = φ s (contourPt γ bare (pairOf q s) (circleTime (pairOf q s).path v u))} = {circleTime (pairOf q s).path v u} := by
    have h := h4 m φ (Eq.mpr (congrArg (fun F => Welding γ m F φ) (by funext s; cases s <;> rfl)) W)
    intro s
    cases s
    · exact h .left
    · exact h .right
  refine ⟨h1, h3, fun s => (h2 s).2, fun s v hv t ht => ?_, fun s v hv => ?_, fun s => ?_, h6⟩
  · have h8 : t ∈ ({v, circleTime (pairOf q s).path v 0} : Set ℝ≥0) := by
      rw [← (h7 s v hv).1.2]
      show cc (pairOf q) φ t = _
      rw [cc_side W, ht]
    simpa using h8
  · filter_upwards [(h7 s v hv).2] with u hu t ht
    have h8 : t ∈ ({circleTime (pairOf q s).path v u} : Set ℝ≥0) := by
      rw [← hu]
      show cc (pairOf q) φ t = _
      rw [cc_side W, ht]
    simpa using h8
  · filter_upwards [h5 s] with y hy t ht
    refine hy.1 t ((S27GE.eta_eq_iff W _ _ .left).1 ?_)
    exact ht.symm

end MoT.S27GC
