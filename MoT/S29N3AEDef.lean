import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S33J1FDef
import MoT.S34J1D

/-! # Definitions and lemmas for `S29N3AE` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.S33J1

variable {γ : ℝ}

/-- The whole length of a nice disk is the same in every affine chart. -/
theorem total_aff {g : HField} (hg : S34J1.Nice γ g) (a b : ℝ) (ha : 0 < a) :
    rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ := by
  have h1 := hg.rule a b 0 1 (by simpa using ha)
  rw [← S34J1.aff_eq] at h1
  rw [h1, Measure.map_apply (S34J1.lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]

/-- A constant field has length zero in every affine chart. -/
theorem total_const (hγ : 0 < γ) {g : HField} (hg : g ∈ S34J1.consts) : rootLen γ g univ = 0 := by
  obtain ⟨c, rfl⟩ := hg
  show rootLen γ (IGBlueprint.shift 0 c) univ = 0
  rw [S34J1.rootLen_const hγ]; rfl

theorem ae_perim (hγ : Range γ) (e : Side) : ∀ᵐ F ∂forestLaw γ e, ∀ v ∈ Lev.jumps F.path,
    S34J1.Nice γ (F.disk v).rep ∧ perim γ (F.disk v).rep = Lev.jump F.path v := by
  have hγ' := range_mem hγ
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := S34J1.exists_full hγ' (S34J1.seed_full2 hγ)
  obtain ⟨R, hR, hR'⟩ := S33P3A.exists_perim γ
  obtain ⟨hfit, -⟩ := S33P3A.exists_circles (γ := γ) (e := e) hR
  have h1 : ∀ᵐ F ∂forestLaw γ e, S33P3A.Fit R F := (ae_map_iff (MoT.Pf.S27_L1.aemeasurable_toForest hγ) hfit).2 (S33P3A.ae_fit hγ e hR')
  filter_upwards [h1, S34J1.forest_ae hγ e a1 a4 a5 a3] with F h2 h3 v hv
  have hj : 0 < Lev.jump F.path v := hv
  have h4 := h2.2 v hv
  have hrep : RDisk.mk γ (F.disk v).rep = F.disk v := Quot.out_eq _
  rcases h3 v with h5 | h5
  · rw [← hrep] at h5
    have h6 : S34J1.Nice γ (F.disk v).rep := (a2 _ h5).nice hγ'
    refine ⟨h6, ?_⟩
    rw [h4, perim, ← hR' _ fun a b ha => total_aff h6 a b ha, hrep]
  · exfalso
    have h6 : R (F.disk v) = 0 := by
      have h0 : (0 : HField) ∈ S34J1.consts := ⟨0, S34J1.shift_zero' 0⟩
      rw [h5]
      show R (RDisk.mk γ 0) = 0
      rw [hR' 0 fun a b ha => by rw [total_const hγ'.1 h0, total_const hγ'.1 (S34J1.consts_aff b ha h0)], total_const hγ'.1 h0]
    rw [h4, h6] at hj
    simp at hj

end MoT.S29N3A
