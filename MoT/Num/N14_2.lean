import MoT.Num.N14_1
import MoT.Num.N14_2e
import MoT.Num.N14_2f

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **14.2.** `E m_{G_R}(I) < ∞` for a compact interval `I` in `(0,R)`. -/
theorem n14_2 {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {R x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < R) :
    AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y)) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∫⁻ p, mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y) ∂(fwdLaw γ w).prod (fieldR R) < ⊤ := by
  have hR : 0 < R := hx.trans_le (hxy.trans hy.le)
  have h := (n14_1 hγ hw hw').2.1 R hR
  exact n14_2_of hγ hw hw' hx hxy hy h.1 (h.2.mono fun _ hp => hp.1) (gap_law hγ.1 hR)

end MoT.N14
