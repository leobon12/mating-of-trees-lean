import MoT.SfcCone

/-!
# 19.N19.4, a step: the walks from a later block do not come back to an earlier one

In a half at the time `t` the time on the side `e` is `s > 0`, at the point `η (t + e.sign * s)`. A walk from that point
lies on the cut at that time, so every point of it is visited at some side time `≥ s`. A block all of whose side times are
`< s` is therefore never entered by the walk: the walk may touch the pinch point where the chain goes on, but it does not
go back into the earlier block. The order of the blocks in time is a hypothesis here (a clause of 19.N19.3); nothing else
is assumed of the chain.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S19_N19_4

/-- The cut at the side time `s` is visited only from the side time `s` on. -/
theorem cut_subset_from (c : Contour) (t : ℝ) (e : Side) (s : ℝ) :
    cut c (t + e.sign * s) ⊆ (fun q => c.η (t + e.sign * q)) '' Ici s := by
  intro w hw
  cases e with
  | left =>
    obtain ⟨u, hu, rfl⟩ := hw.1
    simp only [Side.sign, mem_Iic] at hu
    refine ⟨t - u, by simp only [mem_Ici]; linarith, ?_⟩
    exact congrArg c.η (by simp only [Side.sign]; ring)
  | right =>
    obtain ⟨u, hu, rfl⟩ := hw.2
    simp only [Side.sign, mem_Ici] at hu
    refine ⟨u - t, by simp only [mem_Ici]; linarith, ?_⟩
    exact congrArg c.η (by simp only [Side.sign]; ring)

/-- A block whose side times are all before `s` contains no point of the cut at the side time `s`. -/
theorem cut_disjoint_earlier (c : Contour) (t : ℝ) (e : Side) {s : ℝ} (hs : 0 < s) {U : Set Sph}
    (hU : ∀ q, 0 < q → pt (c.η (t + e.sign * q)) ∈ U → q < s) :
    Disjoint (cut c (t + e.sign * s)) (pt ⁻¹' U) := by
  refine disjoint_left.2 fun w hw hwU => ?_
  obtain ⟨q, hq, rfl⟩ := cut_subset_from c t e s hw
  exact absurd (hU q (hs.trans_le hq) hwU) (not_lt.2 hq)

/-- **The walks do not come back.** If the two walks at the side time `s` make up the cut (`GoodWalks.frontier`) and all
side times of the block `U` of the half are before `s`, then neither walk enters `U`. -/
theorem walk_disjoint_earlier (k : ℝ) (c : Contour) (t : ℝ) (e : Side) {s : ℝ} (hs : 0 < s)
    (hfr : cut c (t + e.sign * s) =
      (walk k c (t + e.sign * s) .left).finiteTrace ∪ (walk k c (t + e.sign * s) .right).finiteTrace)
    {U : Set Sph} (hUW : U ⊆ onSphere (win (halfImage c t e)))
    (hU : ∀ q, 0 < q → pt (c.η (t + e.sign * q)) ∈ U → q < s) (i : Side) :
    Disjoint (walk k c (t + e.sign * s) i).trace U := by
  refine disjoint_left.2 fun x hx hxU => ?_
  obtain ⟨w, -, rfl⟩ := hUW hxU
  have hw : w ∈ (walk k c (t + e.sign * s) i).finiteTrace := hx
  have hcut : w ∈ cut c (t + e.sign * s) := by
    rw [hfr]
    cases i
    · exact Or.inl hw
    · exact Or.inr hw
  exact disjoint_left.1 (cut_disjoint_earlier c t e hs hU) hcut hxU

/-- The same in the words of 19.N19.3: `hord` is its clause on the order of the blocks, `V` the block of the starting point
and `U` a block which the outward curve opens before `V`. -/
theorem walk_disjoint_earlier_block (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (e : Side) {S : Set ℝ}
    (hG : GoodWalks γ h c S)
    (hord : ∀ U U', IsComp (onSphere (win (halfImage c t e))) U → IsComp (onSphere (win (halfImage c t e))) U' →
      (outward c t e).firstIn U < (outward c t e).firstIn U' →
      ∀ q, 0 < q → pt (c.η (t + e.sign * q)) ∈ U → ∀ q', 0 < q' → pt (c.η (t + e.sign * q')) ∈ U' → q < q')
    {U V : Set Sph} (hU : IsComp (onSphere (win (halfImage c t e))) U)
    (hV : IsComp (onSphere (win (halfImage c t e))) V)
    (hlt : (outward c t e).firstIn U < (outward c t e).firstIn V)
    {s : ℝ} (hs : 0 < s) (hsV : pt (c.η (t + e.sign * s)) ∈ V) (hS : t + e.sign * s ∈ S) (i : Side) :
    Disjoint (walk (γ ^ 2) c (t + e.sign * s) i).trace U := by
  have hUW : U ⊆ onSphere (win (halfImage c t e)) := by
    obtain ⟨z, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  exact walk_disjoint_earlier (γ ^ 2) c t e hs (hG.frontier _ hS) hUW
    (fun q hq hqU => hord U V hU hV hlt q hq hqU s hs hsV) i

/-- With a surjective contour the earlier block lies wholly in what is filled before the side time `s`. -/
theorem earlier_subset_before (c : Contour) (hc : Function.Surjective c.η) (t : ℝ) (e : Side) {s : ℝ} (hs : 0 < s)
    {U : Set Sph} (hU : ∀ q, 0 < q → pt (c.η (t + e.sign * q)) ∈ U → q < s) :
    pt ⁻¹' U ⊆ halfImage c (t + e.sign * s) e.opp := by
  intro w hw
  obtain ⟨u, rfl⟩ := hc w
  cases e with
  | left =>
    refine ⟨u, ?_, rfl⟩
    by_contra hu
    simp only [Side.sign, mem_Ici, not_le] at hu
    have hq : (-1 : ℝ) * (t - u) + t = u := by ring
    have h1 := hU (t - u) (by linarith) (by
      rw [show t + Side.left.sign * (t - u) = u by simp only [Side.sign]; ring]; exact hw)
    linarith
  | right =>
    refine ⟨u, ?_, rfl⟩
    by_contra hu
    simp only [Side.sign, mem_Iic, not_le] at hu
    have h1 := hU (u - t) (by linarith) (by
      rw [show t + Side.right.sign * (u - t) = u by simp only [Side.sign]; ring]; exact hw)
    linarith

end MoT.Pf.S19_N19_4
