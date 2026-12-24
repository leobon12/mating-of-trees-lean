import MoT.S27F6C
import MoT.S27F6E

/-!
# Piece 27.O1, part A: homeomorphisms of looptrees which carry circles to circles (deterministic)

`Retr K ρ`: `ρ` is a continuous retraction onto `K`, locally constant off `K`, and every point `z` is joined to `K` by a connected set which meets `K`
only at `ρ z`. Then `ρ z` is in every connected set which contains `z` and meets `K`, so `ρ` is intrinsic (`Retr.equi`). The projections of a
looptree to its circles and to its line are such retractions (`prC_retr`, `prL_retr`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.S27F6

/-! ## Retractions -/

section Retract
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {K C : Set M} {K' : Set M'} {ρ : M → M} {ρ' : M' → M'}

structure Retr (K : Set M) (ρ : M → M) : Prop where
  cont : Continuous ρ
  fix : ∀ z ∈ K, ρ z = z
  loc : ∀ z, z ∉ K → ∀ᶠ z' in 𝓝 z, ρ z' = ρ z
  join : ∀ z, ∃ C, IsPreconnected C ∧ z ∈ C ∧ C ∩ K = {ρ z}

theorem Retr.mem [T1Space M] (H : Retr K ρ) {z : M} (hC : IsPreconnected C) (hz : z ∈ C) (hK : (C ∩ K).Nonempty) : ρ z ∈ C := by
  by_contra hn
  have hA : ∀ y ∈ C, ρ y = ρ z → y ∈ interior (ρ ⁻¹' {ρ z}) := fun y hy h => by
    have hyK : y ∉ K := fun h1 => hn (by rw [← h, H.fix y h1]; exact hy)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [H.loc y hyK] with w hw using hw.trans h
  obtain ⟨k, hkC, hkK⟩ := hK
  obtain ⟨w, -, h1, h2⟩ := hC (interior (ρ ⁻¹' {ρ z})) (ρ ⁻¹' {ρ z})ᶜ isOpen_interior
    (isClosed_singleton.preimage H.cont).isOpen_compl
    (fun y hy => by
      by_cases h : ρ y = ρ z
      · exact Or.inl (hA y hy h)
      · exact Or.inr h)
    ⟨z, hz, hA z hz rfl⟩ ⟨k, hkC, fun h => hn (by rw [← show ρ k = ρ z from h, H.fix k hkK]; exact hkC)⟩
  exact h2 (interior_subset h1)

theorem Retr.equi [T1Space M'] (H : Retr K ρ) (H' : Retr K' ρ') (Θ : M ≃ₜ M') (h : Θ '' K = K') (z : M) : ρ' (Θ z) = Θ (ρ z) := by
  obtain ⟨C, hC, hz, hCK⟩ := H.join z
  have h1 : Θ '' C ∩ K' = {Θ (ρ z)} := by rw [← h, ← image_inter Θ.injective, hCK, image_singleton]
  have h2 := H'.mem (hC.image Θ Θ.continuous.continuousOn) (mem_image_of_mem Θ hz) (by rw [h1]; exact singleton_nonempty _)
  obtain ⟨C', -, -, hC'⟩ := H'.join (Θ z)
  have h3 : ρ' (Θ z) ∈ K' := (hC'.symm ▸ mem_singleton _ : ρ' (Θ z) ∈ C' ∩ K').2
  exact (h1 ▸ (⟨h2, h3⟩ : ρ' (Θ z) ∈ Θ '' C ∩ K') : ρ' (Θ z) ∈ ({Θ (ρ z)} : Set M'))

end Retract

/-! ## The projections of a looptree -/

variable {x x' : ℝ≥0 → ℝ} {r t a : ℝ≥0} {u u' : ℝ}

theorem circlePt_eq (hx : IsGoodPath x) (hr : r ∈ jumps x) (hu : u ∈ Icc 0 (jump x r)) (hu' : u' ∈ Icc 0 (jump x r)) :
    circlePt x r u = circlePt x r u' ↔ circDist (jump x r) u u' = 0 := by
  rw [← dist_eq_zero, (core hx).circle_isom r hr u hu u' hu']

/-- The contour point of a jump is the root of its circle. -/
theorem root_eq (hx : IsGoodPath x) (hr : r ∈ jumps x) : contour x r = circlePt x r 0 := by
  have h1 : circlePt x r (jump x r) = contour x r := by
    have := descent_top hx r
    rwa [self_eq (x := x) r] at this
  rw [← h1, circlePt_eq hx hr ⟨hx.up r, le_rfl⟩ ⟨le_rfl, hx.up r⟩, cd_zero ⟨hx.up r, le_rfl⟩ ⟨le_rfl, hx.up r⟩]
  exact Or.inr (Or.inr ⟨rfl, rfl⟩)

end MoT.S27OA
