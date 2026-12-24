import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N72_7FinAcs
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N79_1Transfer
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.S13R1G
import MoT.S22G6AB

/-!
# 27.U3a, part J: another list of the same chain is, up to its labels, a list of the half (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Sfc MoT.S13R1

variable {γ : ℝ}

/-- The list `r` with other labels. -/
theorem half_of_beads {h : PlaneField} {c : Contour} {t : ℝ} {e : Side} {r₀ r₁ : RawChain (Dec hWin 1)} (hb : beads γ r₀ = beads γ r₁)
    (hr : IsHalf γ h c t e r₀) : ∃ lb : ℕ → ℝ, IsHalf γ h c t e fun n => (r₁ n).map fun q => (lb n, q.2) := by
  obtain ⟨V, h1, h2⟩ := hr
  obtain ⟨E⟩ := exists_lk hb
  let W : ℕ → Region := fun n => if hn : (r₁ n).isSome then V (E.e.symm ⟨n, hn⟩).1 else ∅
  have hW : ∀ m : Oc r₀, W (E.e m).1 = V m.1 := fun m => by
    show (if hn : (r₁ (E.e m).1).isSome then V (E.e.symm ⟨(E.e m).1, hn⟩).1 else ∅) = _
    rw [dite_eq_left (E.e m).2, Subtype.coe_eta, E.e.symm_apply_apply]
  refine ⟨fun n => (outward c t e).firstIn (W n), W, fun n l p hn => ?_, fun U hU => ?_⟩
  · obtain ⟨⟨l', p'⟩, hn', he⟩ := Option.map_eq_some_iff.1 hn
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    have hs : (r₁ n).isSome := by rw [hn']; rfl
    obtain ⟨m, hm⟩ := E.e.surjective ⟨n, hs⟩
    have hmn : (E.e m).1 = n := by rw [hm]
    obtain ⟨⟨l₀, x⟩, hx⟩ := Option.isSome_iff_exists.1 m.2
    obtain ⟨l₁, hl₁⟩ := E.obj m l₀ x hx
    rw [hmn, hn'] at hl₁
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hl₁)
    obtain ⟨g1, -, g3⟩ := h1 m.1 l₀ x hx
    have e1 : W n = V m.1 := by rw [← hmn]; exact hW m
    have hpole : pole ∉ V m.1 := by
      obtain ⟨z, -, hz⟩ := g1
      intro hmem
      rw [hz] at hmem
      obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
      exact OnePoint.coe_ne_infty w hw
    refine ⟨e1 ▸ g1, rfl, ?_⟩
    rw [e1]
    exact S22G6A.block_mul g3 hpole (E.pos m)
  · obtain ⟨m, ⟨hm, rfl⟩, hu⟩ := h2 U hU
    refine ⟨(E.e ⟨m, hm⟩).1, ⟨by rw [Option.isSome_map]; exact (E.e ⟨m, hm⟩).2, hW ⟨m, hm⟩⟩, fun n ⟨hn, hVn⟩ => ?_⟩
    rw [Option.isSome_map] at hn
    obtain ⟨m', hm'⟩ := E.e.surjective ⟨n, hn⟩
    have e2 : (E.e m').1 = n := by rw [hm']
    have e3 : V m'.1 = V m := by rw [← hW m', e2, hVn]
    have e4 : m' = ⟨m, hm⟩ := Subtype.ext (hu m'.1 ⟨m'.2, e3⟩)
    rw [← e4, e2]

end MoT.S27UC
