import MoT.S27GCH
import MoT.S27GCF

/-!
# Piece 27.G4: uniqueness of the pair which welds

Almost every pair is as in `Typ` (`ae_typ`); for such a pair the uniqueness is deterministic
(`Two.eq`).
-/

set_option autoImplicit false

open MeasureTheory Set MoT.For

namespace MoT.S27GC

open scoped ProbabilityTheory Filter Topology NNReal ENNReal Real Classical in
/-- **27.G4, uniqueness of the pair.** -/
theorem n27_G4 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2),
    ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ (m : RawChain (Dec IGBlueprint.hWin 1)) (φ : IGBlueprint.Side → Pos → Pos), Welding γ m (MoT.Sk28.pairOf q) φ →
      ∀ F', IsWelded γ m F' → F' = MoT.Sk28.pairOf q := by
  intro γ hγ
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [ae_typ hγ] with q hq m φ W F' hF'
  obtain ⟨hg, φ', W'⟩ := hF'
  exact Two.eq ⟨hγ', W, W', hq m φ W, hg⟩

end MoT.S27GC
