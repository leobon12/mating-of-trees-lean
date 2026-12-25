import MoT.Num.N23_piece_ident
import MoT.Num.N23_piece_edge
import MoT.Num.N23_chaos_loc
import MoT.Num.N23_5_energy

/-! # 23.6: on a chord, chaos over the content is a constant times length, for every field near the piece

The inputs of `piece_ident_of` are put in: the chord is open, its content has finite energy, the free field has the rule of the length
in its shore charts, and the chaos over a fixed base exists. `piece_ident_of_lenC` keeps the coupling step 23.5, lenC, as a
hypothesis; `piece_ident` uses the theorem of that name. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23

/-- `piece_ident` with the coupling step of 23.5 as a hypothesis. -/
theorem piece_ident_of_lenC (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (h5 : type_of% (n23_5 γ hγ)) (hC : type_of% (n23_5_lenC γ hγ)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, ∀ (B : Window) (x y : ℝ), 0 < x → x < y → y < 1 →
      (∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points B) → InjOn (point C) (Icc x y) →
      ∀ μ : Measure (Fld B), LocGFF B μ → ∀ᵐ k ∂μ, ∃ (M : Measure ℂ) (ν : Measure ℝ),
        ChaosGood γ k (((m C).restrict (Ioo x y)).map (point C)) M ∧ IsPieceLen γ k C (Ioo x y) ν ∧
          M = c • ν.map (point C) :=
  piece_ident_of γ hγ m hm h5 (ae_openChord γ hγ) (n23_5_energy γ hγ m hm) (edge_ae_of γ hγ hC)
    fun _ ρ _ hρ he μ hμ => MoT.N23.ChaosLoc.chaos_good_loc γ hγ ρ hρ he μ hμ

/-- **23.6, the local comparison.** On a chord, the chaos over the content of a piece is a constant times the length of the piece, for
every field which is near the piece a free field plus a continuous function. -/
theorem piece_ident (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (h5 : type_of% (n23_5 γ hγ)) :
    ∃ c : ℝ≥0, 0 < c ∧ ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, ∀ (B : Window) (x y : ℝ), 0 < x → x < y → y < 1 →
      (∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points B) → InjOn (point C) (Icc x y) →
      ∀ μ : Measure (Fld B), LocGFF B μ → ∀ᵐ k ∂μ, ∃ (M : Measure ℂ) (ν : Measure ℝ),
        ChaosGood γ k (((m C).restrict (Ioo x y)).map (point C)) M ∧ IsPieceLen γ k C (Ioo x y) ν ∧
          M = c • ν.map (point C) :=
  piece_ident_of_lenC γ hγ m hm h5 (n23_5_lenC γ hγ)

end MoT.N23.Piece
