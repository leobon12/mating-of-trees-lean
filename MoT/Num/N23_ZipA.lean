import MoT.Num.N23_ZipBase
import MoT.Num.N23_ZipAProof

/-! # `n23_zip`, Lemma A: on test functions, the unzipped field has no difference between its raw value and
its regularized value

`u_t` is the field unzipped to capacity time `t`. Its raw value at a measure `ρ(z) dz` is computed from
the field before unzipping, its regularized value from the circle averages of `u_t`. They agree, for all
times at once. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open QuantumZipper (FieldSample evalReg coordChange fwdMapInv Qc TestFun drive)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

theorem zip_lemmaA (κ : ℝ) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → FieldSample) (B : ℝ≥0 → Ω → ℝ) (hY : QuantumZipper.Thm13Asm.IsPStarSample κ P Y B) :
    ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → ∀ ρ : TestFun QuantumZipper.H, (∀ z, 0 ≤ ρ.1 z) →
      evalReg (coordChange (Y ω) (fwdMapInv (drive κ B ω) t) (Qc (Real.sqrt κ))) (dens ρ.1) =
        coordChange (Y ω) (fwdMapInv (drive κ B ω) t) (Qc (Real.sqrt κ)) (dens ρ.1) :=
  ZipPiece.zip_lemmaA κ P Y B hY


end MoT.N23.Zip
