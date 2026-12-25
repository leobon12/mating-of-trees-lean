import MoT.Num.N23_6

/-! # The last sentence of Remark 1.12: the Euclidean analogue of the pair of lengths

The remark says that if a space-filling SLE is drawn on a Euclidean domain, instead of a quantum surface, one can define a Euclidean analogue of
`(L, R)`, and that the path can be recovered from it; this is a theorem of N. Holden and X. Sun. Their curve is the whole-plane one from `∞`
to `∞`, `κ' > 4`, with Lebesgue area as time. The existence of the pair and the recovery are Proposition 23.6 of the text (`n23_6`). That
there is only one such pair (`content_pair_unique`) gives the recovery from every pair of this kind.

`N1_12_area.lean` has the analogue of the sentences before it, on the values at the multiples of `1/n`; `area_of_last` shows that it follows
from the statement here. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal
open IGBlueprint

namespace MoT.N23

/-- Two pairs of Minkowski lengths are almost surely equal, at all times at once. -/
theorem content_pair_unique {γ : ℝ} {H H' : Contour → ℝ → ℝ × ℝ} (h : IsContentPair γ H) (h' : IsContentPair γ H') :
    ∀ᵐ c ∂Sfc.curveLaw γ, H c = H' c := by
  have hq : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ q : ℚ, H c q = H' c q := ae_all_iff.2 fun q => by
    filter_upwards [h.value q, h'.value q] with c h1 h2
    exact Prod.ext (net_content_unique (h1 .left) (h2 .left)) (net_content_unique (h1 .right) (h2 .right))
  filter_upwards [hq, h.cont, h'.cont] with c h1 h2 h3
  exact Rat.denseRange_cast.equalizer h2 h3 (funext h1)

/-- **Remark 1.12, last sentence.** Let `c` be the whole-plane space-filling `SLE_{κ'}` from `∞` to `∞`, `κ' = 16/γ² > 4`, with Lebesgue area as
time and `0` at time `0`. There is a Euclidean analogue `H` of the pair `(L, R)`, and the curve can be recovered from it, up to a rotation
about `0`.

*In Lean:* 1. There is a pair `H` of Minkowski lengths (`IsContentPair`): a Borel function of the curve, almost surely continuous in the time,
whose two values at each fixed time are almost surely the net Minkowski contents, of dimension `1 + 2/κ'`, of the left and of the right
frontier ray. 2. For every such pair one Borel function `G` of the pair gives almost surely the curve, up to a rotation.

*Differences from the paper.* The remark speaks of a Euclidean domain; here it is the whole plane, the case of the theorem of Holden and
Sun. The rotation is not mentioned in the remark. It cannot be left out: contents, and the law of the curve, do not change
under a rotation. -/
theorem item_1_12_last (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∃ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H) ∧
      ∀ H : Contour → ℝ → ℝ × ℝ, IsContentPair γ H →
        ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (H c)) := by
  obtain ⟨H', h', G, hG, h⟩ := n23_6 γ hγ
  refine ⟨⟨H', h'⟩, fun H hH => ⟨G, hG, ?_⟩⟩
  filter_upwards [h, content_pair_unique hH h'] with c hc e
  exact e ▸ hc

/-- The statement `n1_12_area` follows from `item_1_12_last`: observe the pair only at the multiples of `1/n`; the mean conditional variance of a
bounded Borel function of the curve modulo rotation tends to `0`. -/
theorem area_of_last {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h : type_of% (item_1_12_last γ hγ)) : type_of% (n1_12_area_root γ hγ) := by
  intro H hH f hf hb hr
  have := isFinite_curveLaw γ hγ
  obtain ⟨G, hG, hrec⟩ := h.2 H hH
  obtain ⟨M, hM⟩ := hb
  obtain ⟨g, hg, hlim⟩ := n23_mesh (Sfc.curveLaw γ) H hH.meas hH.cont (f ∘ G) (hf.comp hG) ⟨M, fun y => hM _⟩
  refine ⟨g, hg, hlim.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [hrec] with c ⟨θ, hθ⟩
  have e : f c = f (G (H c)) := by
    conv_lhs => rw [hθ]
    exact hr _ _
  simp only [Function.comp_apply, e]

end MoT.N23
