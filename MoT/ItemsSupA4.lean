import IGBlueprint.Lib.N72_9FinTch
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N8_2ArcCloseSet
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import MoT.GEN
import MoT.Pf.S01_T2

/-!
# Supplement to items 1.1 to 1.8: disks and spheres of a given size (Section 1.1.4 and Section 4 of the paper); the classes of 1.7

* `item_1_1_disk`: the quantum disk of weight `W` and of any boundary length exists; scaling.
* `item_1_1_sphere`: the quantum sphere of weight `W` and of any area exists; scaling.
* `item_1_7_classes`: what is proved of the remark on the types of the classes after Proposition 1.7.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

/-- **Quantum disks of every boundary length** (Section 1.1.4, page 16, and Definition 4.21 with the text after it, page 86). "One may obtain a
unit boundary length quantum disk by sampling from `M` conditioned to have total boundary length `1`. ... One can therefore define a quantum disk
with arbitrary boundary length `ℓ > 0` by taking the unit boundary length quantum disk and then scaling it by adding the constant `(2/γ) log ℓ` to
the field to obtain a quantum surface with boundary length `ℓ`." And: "`M(·) = c ∫ M(· | ν_h(∂S) = l) l^{-4/γ²} dl`."

*In Lean:* `diskField γ W` is the infinite measure `M_W` on fields on `(ℍ; 0, ∞)`; `perimeter γ h` is the total boundary length; `diskAt γ W l`
is the disk of weight `W` and boundary length `l`. Let `γ²/2 < W < 2 + γ²/2`; the ordinary disk has `W = 2`. For every `l > 0`:
1. `diskAt γ W l` is a probability measure.
2. Almost surely under it the boundary length is `l`.
3. It is the law of `h + (2/γ) log l`, where `h` is the disk of boundary length `1`.
4. `M_W` is the mixture of these laws over `l > 0` with the density `C l^{-1-2d/γ}`, `d = (W - γ²/2)/γ`, for one constant `C > 0`. So
   `diskAt γ W l` is `M_W` conditioned on the boundary length `l`.
5. For `W = 2` the exponent is `-4/γ²`, as in the paper.

*Difference from the paper.* The paper conditions for `W = 2` only. For `W ≥ 2 + γ²/2` the moment by which one
normalizes is infinite, and `diskAt γ W l` is the zero measure by definition. -/
theorem item_1_1_disk (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 < W) (hW' : W < 2 + γ ^ 2 / 2) :
    (∀ l : ℝ, 0 < l → IsProbabilityMeasure (diskAt γ W l) ∧ (∀ᵐ h ∂diskAt γ W l, perimeter γ h = l) ∧
      diskAt γ W l = (diskAt γ W 1).map fun h => shift h (2 / γ * Real.log l)) ∧
    (∃ C : ℝ, 0 < C ∧ AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧ diskField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun l => ENNReal.ofReal (C * l ^ (-1 - 2 * wedgeDrift γ W / γ))).bind (diskAt γ W)) ∧
    -1 - 2 * wedgeDrift γ 2 / γ = -(4 / γ ^ 2) :=
  ⟨fun l hl => ⟨(MoT.GEN.diskAt_spec hγ hW hW' hl).1, (MoT.GEN.diskAt_spec hγ hW hW' hl).2, (MoT.Sk04.disk hγ hW).2.2 l hl⟩,
    MoT.GEN.diskField_disintegration hγ hW hW', by have := hγ.1.ne'; unfold wedgeDrift; field_simp; ring⟩

/-- **Quantum spheres of every area** (Section 1.1.4, page 16, and Definition 4.21, page 86). "Similarly, a unit area quantum sphere can be defined
from `N`. ... One can similarly define a quantum disk or sphere, respectively, with area `a > 0` by taking the unit area sphere, respectively, and
then adding `(1/γ) log a` to the field."

*In Lean:* `sphereField γ W` is the infinite measure `N_W` on fields on `(ℂ; 0, ∞)`; `sphereArea γ h` is the total area; `sphereAt γ W a` is the
sphere of weight `W` and area `a`. Let `0 < W < 4`; the ordinary sphere has `W = 4 - γ²`. For every `a > 0`:
1. `sphereAt γ W a` is a probability measure.
2. Almost surely under it the area is `a`.
3. It is the law of `h + (1/γ) log a`, where `h` is the sphere of area `1`.
4. `N_W` is the mixture of these laws over `a > 0` with the density `C a^{-1-2d/γ}`, `d = W/(2γ)`, for one constant `C > 0`. So
   `sphereAt γ W a` is `N_W` conditioned on the area `a`.
5. The ordinary sphere is in the range.

*Difference from the paper.* The paper conditions for `W = 4 - γ²` only. -/
theorem item_1_1_sphere (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) (hW' : W < 4) :
    (∀ a : ℝ, 0 < a → IsProbabilityMeasure (sphereAt γ W a) ∧ (∀ᵐ h ∂sphereAt γ W a, sphereArea γ h = a) ∧
      sphereAt γ W a = (sphereAt γ W 1).map fun h => shift h (γ⁻¹ * Real.log a)) ∧
    (∃ C : ℝ, 0 < C ∧ AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧ sphereField γ W =
      ((volume.restrict (Ioi 0)).withDensity fun a => ENNReal.ofReal (C * a ^ (-1 - 2 * coneDrift γ W / γ))).bind (sphereAt γ W)) ∧
    4 - γ ^ 2 ∈ Ioo (0 : ℝ) 4 :=
  ⟨fun a ha => ⟨(MoT.GEN.sphereAt_spec hγ hW hW' ha).1, (MoT.GEN.sphereAt_spec hγ hW hW' ha).2, (MoT.Sk04.sphere hγ hW).2.2.2 a ha⟩,
    MoT.GEN.sphereField_disintegration hγ hW hW', by nlinarith [hγ.1, hγ.2], by nlinarith [hγ.1, hγ.2]⟩

/-! ## The classes of the gluing relation -/

section Mating

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- **The remark on the types of the classes** (Section 1.3, page 22, between the construction and Proposition 1.6). "(Aside from the `t = 0` and
`t = T` segments) there a.s. exists no vertical line segment that shares both an upper and a lower endpoint with a horizontal line segment." "A.s.
each of the maximal horizontal segments of Figure 1.6 intersects the graph of `X_t` or `C - Y_t` in two or three places (the two endpoints plus at
most one additional point)."

*In Lean:* `X`, `Y`, `T`, `C` are as in Propositions 1.6 and 1.7. `Top.vert X Y C t` is the vertical segment from `(t, X_t)` to `(t, C - Y_t)`;
`Top.hseg a b h` is the horizontal segment `[a,b] × {h}`; `Top.LowerHoriz` says that it does not go above the graph of `X`, `Top.UpperHoriz` that
it does not go below the graph of `C - Y`. Almost surely, for every admissible height `C`:
1. for `0 < t < T` the vertical segment at `t` does not have its lower end on a nondegenerate horizontal segment below `X` and at the same time
   its upper end on one above `C - Y`;
2. a nondegenerate horizontal segment at a height `h` with `0 < h < C` meets the vertical segments of at most three times `t`.

*Difference from the paper.* This is the part of the remark which is proved in this project. Not stated here: the list of the four types that
the paper draws from it, and the later sentences of Section 1.3 on continuum random trees and on the measure of the double and the triple
points. They are remarks without a number. -/
theorem item_1_7_classes (hT : 0 < T) (hX : Top.IsBrownianExcursion T X P) (hY : Top.IsBrownianExcursion T Y P) (hXY : Top.IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      (∀ t ∈ Ioo 0 T, ¬((∃ a b h, a < b ∧ Top.LowerHoriz T (X · ω) a b h ∧ (t, X t ω) ∈ Top.hseg a b h) ∧
        ∃ a b h, a < b ∧ Top.UpperHoriz T (Y · ω) C a b h ∧ (t, C - Y t ω) ∈ Top.hseg a b h)) ∧
      ∀ a b h, a < b → 0 < h → h < C → (Top.LowerHoriz T (X · ω) a b h ∨ Top.UpperHoriz T (Y · ω) C a b h) →
        {t ∈ Icc 0 T | (Top.vert (X · ω) (Y · ω) C t ∩ Top.hseg a b h).Nonempty}.encard ≤ 3 :=
  MoT.Pf.S01_T2.lemma_1_2 hT hX hY hXY

end Mating

end MoT.Items
