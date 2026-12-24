import MoT.S27O3J
import MoT.S27O3S

/-!
# 27.O3, part M: equal codes give the same surface

`twin_of`: a forest of the left side and a forest of the right side; the code of the first with the matrix `rootNeg` is the code of the second
with the matrix `rootPos`. Then the jumps with equal numbers correspond, and the roots have equal places on all circles.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27O3

open MoT.Lev MoT.For MoT.S27F6

variable {γ : ℝ}

/-- A point of the circle is read modulo the length. -/
theorem bdry_mod {h : HField} {l u : ℝ} (H : Loop (rootLen γ h) l) (hu : u ≤ l) : bdryPt γ h u = bdryPt γ h (modLen l u) := by
  unfold modLen
  split_ifs with h1
  · rfl
  · rw [le_antisymm hu (not_lt.1 h1), bdryPt_eq, H.bp_end, bp_zero]

variable {F : Forest γ .left} {F' : Forest γ .right}

theorem vec_left (H : Reg F) {r t : ℝ≥0} (hr : r ∈ jumps F.path) :
    F.vec t r = bdryPt γ (F.disk r).rep (modLen (jump F.path r) (jump F.path r - modLen (jump F.path r) (height F.path r t))) := by
  have h1 := height_mem H.path r t
  rw [modLen_neg hr h1.2, ← bdry_mod (H.disk r hr) (sub_le_self _ h1.1)]
  exact ite_eq_left hr

theorem vec_right (H : Reg F') {r t : ℝ≥0} (hr : r ∈ jumps F'.path) :
    F'.vec t r = bdryPt γ (F'.disk r).rep (modLen (jump F'.path r) (height F'.path r t)) := by
  rw [← bdry_mod (H.disk r hr) (height_mem H.path r t).2]
  exact ite_eq_left hr

/-- The jump of the second path with the same number. -/
def Em (x x' : ℝ≥0 → ℝ) (v : ℝ≥0) : ℝ≥0 := bandJump x' (Function.invFun (bandJump x) v)

theorem Em_eq {x x' : ℝ≥0 → ℝ} (B : Bands x) (i : ℕ × ℕ) : Em x x' (bandJump x i) = bandJump x' i :=
  congrArg (bandJump x') (Function.leftInverse_invFun (injOn_univ.1 B.bij.injOn) i)

theorem twin_of {d d' : ℝ≥0 → HField} (H : Reg F) (H' : Reg F') (B : Bands F.path) (B' : Bands F'.path)
    (hd : ∀ v ∈ jumps F.path, F.disk v = RDisk.mk γ (d v)) (hd' : ∀ v ∈ jumps F'.path, F'.disk v = RDisk.mk γ (d' v))
    (h : Dat F.path d (rootNeg F.path) = Dat F'.path d' (rootPos F'.path)) : Twin F F' (Em F.path F'.path) (Em F'.path F.path) := by
  have h1 : ∀ i, lineCoord F.path (bandJump F.path i) = lineCoord F'.path (bandJump F'.path i) := fun i => congrFun (congrArg Prod.fst h) i
  have h2 : ∀ i, (jump F.path (bandJump F.path i), d (bandJump F.path i)) = (jump F'.path (bandJump F'.path i), d' (bandJump F'.path i)) :=
    fun i => congrFun (congrArg (fun c => c.2.1) h) i
  have h3 : ∀ i j, rootNeg F.path i j = rootPos F'.path i j := fun i j => congrFun (congrFun (congrArg (fun c => c.2.2) h) i) j
  have hs : ∀ v ∈ jumps F.path, ∃ i, bandJump F.path i = v := fun v hv => by
    obtain ⟨i, -, hi⟩ := B.bij.surjOn hv; exact ⟨i, hi⟩
  have hs' : ∀ v ∈ jumps F'.path, ∃ i, bandJump F'.path i = v := fun v hv => by
    obtain ⟨i, -, hi⟩ := B'.bij.surjOn hv; exact ⟨i, hi⟩
  have hm : ∀ i, bandJump F.path i ∈ jumps F.path := fun i => (B.spec i).1.1
  have hm' : ∀ i, bandJump F'.path i ∈ jumps F'.path := fun i => (B'.spec i).1.1
  have hdisk : ∀ i, F'.disk (bandJump F'.path i) = F.disk (bandJump F.path i) := fun i => by
    rw [hd _ (hm i), hd' _ (hm' i)]
    exact congrArg (RDisk.mk γ) (congrArg Prod.snd (h2 i)).symm
  refine ⟨fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, fun v hv r hr => ?_⟩
  · obtain ⟨i, rfl⟩ := hs v hv
    rw [Em_eq B, Em_eq B']; exact ⟨hm' i, rfl⟩
  · obtain ⟨i, rfl⟩ := hs' v hv
    rw [Em_eq B', Em_eq B]; exact ⟨hm i, rfl⟩
  · obtain ⟨i, rfl⟩ := hs v hv
    rw [Em_eq B, h1]
  · obtain ⟨i, rfl⟩ := hs v hv
    rw [Em_eq B, hdisk]
  · obtain ⟨j, rfl⟩ := hs v hv
    obtain ⟨i, rfl⟩ := hs r hr
    rw [Em_eq B, Em_eq B, vec_left H (hm i), vec_right H' (hm' i), hdisk]
    exact congrArg _ (h3 i j).symm

end MoT.S27O3
