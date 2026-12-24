import MoT.S27F6H

/-!
# Piece 27.O1, part E: an equivalence of the surfaces as a map of the filled forests (deterministic)

`Iso F F' φ φ' E`: `φ` maps the filled forest of `F` homeomorphically onto that of `F'` (inverse `φ'`), and the open disk of `v` conformally onto that
of `E v`. `iso_of_same`: this is what `SameBeaded` says. `Iso.disk`: closed disks go to closed disks. `Iso.contour`: the contour goes to the contour.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.For MoT.S27F6

variable {γ : ℝ} {s : Side} {F F' : Forest γ s} {φ φ' : Pos → Pos} {E : ℝ≥0 → ℝ≥0} {v t : ℝ≥0}

/-! ## The parts of a filled forest -/

theorem disk_sub (H : Reg F) (hv : v ∈ jumps F.path) : closedDisk F v ⊆ filled F := by
  rw [filled_eq H]
  exact fun p hp => Or.inr (mem_iUnion₂.2 ⟨v, hv, hp⟩)

theorem contour_sub (H : Reg F) (t : ℝ≥0) : contourPt γ bare F t ∈ filled F := by
  rw [filled_eq H]; exact Or.inl (mem_range_self t)

theorem open_mem (F : Forest γ s) (v : ℝ≥0) {z : ℂ} (hz : z ∈ points hWin) : diskPt γ bare F v (pt z) ∈ closedDisk F v :=
  mem_image_of_mem _ (subset_closure (mem_image_of_mem pt hz))

theorem diskPt_inj {w w' : Sph} (h : diskPt γ bare F v w = diskPt γ bare F v w') : w = w' := by
  rw [diskPt_eq, diskPt_eq, pos_ext] at h
  simpa using h.2 v

theorem filled_cases (H : Reg F) {p : Pos} (hp : p ∈ filled F) :
    (∃ t, p = contourPt γ bare F t) ∨ ∃ v ∈ jumps F.path, ∃ z ∈ points hWin, p = diskPt γ bare F v (pt z) := by
  rw [filled_eq H] at hp
  rcases hp with ⟨t, rfl⟩ | hp
  · exact Or.inl ⟨t, rfl⟩
  obtain ⟨v, hv, w, hw, rfl⟩ := mem_iUnion₂.1 hp
  rcases closure_cases hw with h | ⟨z, hz, rfl⟩
  · rw [← onCircle_image H hv] at h
    obtain ⟨u, hu, rfl⟩ := h
    exact Or.inl ⟨_, diskPt_circle H hv hu⟩
  · exact Or.inr ⟨v, hv, z, hz, rfl⟩

/-! ## From the equivalence of beaded surfaces -/

theorem bare_of {r : RawChain HField} (h : plainBeads γ r = default) : r = bare := by
  obtain ⟨e, -, -⟩ : SameChain (r.map (Bead.of γ)) (fun _ => none) := Quotient.exact h
  funext n
  by_contra hn
  have h1 : (r.map (Bead.of γ) n).isSome := by
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hn
    simp [RawChain.map, hq]
  have := (e ⟨n, h1⟩).2
  simp at this

end MoT.S27OA
