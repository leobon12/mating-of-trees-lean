import MoT.S27OCD

/-!
# Piece 27.O2, part E: connected sets in the glued space (deterministic)

`conn_key`: a preconnected set which avoids one point of the closed bead `i` has a constant coordinate `i`. `Ray`: a closed connected set which is not compact
and contains the initial point. The banks are rays (`bank_ray`). Every ray contains the opening of each bead (`Ray.opening`) and the closing point of
each bead which is not the last one (`Ray.closing`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B

variable {γ : ℝ} {s t : Side} {r : RawChain HField} {F : Forests γ} {i j : ℕ} {w : Sph}

/-- The glued space. -/
abbrev Gl (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Type := ↥(pts γ r F)

/-- The initial point. -/
def org (γ : ℝ) (r : RawChain HField) (F : Forests γ) : Gl γ r F := ⟨origin, mem_insert _ _⟩

theorem conn_key (H : Good γ r) (hF : Regs F) (hi : (r i).isSome) {A : Set (Gl γ r F)} (hA : IsPreconnected A) {x : Gl γ r F} (hx : x ∈ A)
    (h : ∀ y ∈ A, y.1 ≠ beadPt r i (x.1.2.1 i)) : ∀ y ∈ A, y.1.2.1 i = x.1.2.1 i := by
  have hc : Continuous fun y : Gl γ r F => y.1.2.1 i := (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  have h1 : ∀ y ∈ A, y.1.2.1 i = x.1.2.1 i → y ∈ interior {y : Gl γ r F | y.1.2.1 i = x.1.2.1 i} := fun y hy he => by
    rw [mem_interior_iff_mem_nhds]
    have h2 := key_local H hF y.2 hi (by rw [he]; exact h y hy)
    have h3 : ∀ᶠ z : Gl γ r F in 𝓝 y, z.1.2.1 i = y.1.2.1 i := (eventually_nhds_subtype_iff _ y (fun z : Pos => z.2.1 i = y.1.2.1 i)).2 h2
    rw [he] at h3
    exact h3
  have h2 := hA.subset_left_of_subset_union isOpen_interior (isOpen_ne.preimage hc) (v := {y : Gl γ r F | y.1.2.1 i ≠ x.1.2.1 i})
    (disjoint_left.2 fun y a b => b (interior_subset (s := {y : Gl γ r F | y.1.2.1 i = x.1.2.1 i}) a)) (fun y hy => by
      by_cases he : y.1.2.1 i = x.1.2.1 i
      · exact .inl (h1 y hy he)
      · exact .inr he) ⟨x, hx, h1 x hx rfl⟩
  exact fun y hy => interior_subset (s := {y : Gl γ r F | y.1.2.1 i = x.1.2.1 i}) (h2 hy)

/-! ## The banks -/

/-- The place `y` of the bank `t` in the glued space. -/
def bk (H : Good γ r) (F : Forests γ) (t : Side) (y : ℝ) : Gl γ r F := ⟨back (bankVec γ r t y), (mem_pts H).2 (.inl ⟨_, vec_mem H t y, rfl⟩)⟩

theorem bk_continuous (H : Good γ r) (t : Side) : Continuous (bk H F t) := (back_continuous.comp (vec_continuous H t)).subtype_mk _

theorem bk_zero (H : Good γ r) (t : Side) : bk H F t 0 = org γ r F := Subtype.ext (by
  show back (bankVec γ r t 0) = origin
  rw [vec_start]; rfl)

theorem escape (H : Good γ r) (t : Side) (x : Gl γ r F) : ∃ U ∈ 𝓝 x, ∃ Y : ℝ, ∀ z ∈ U, ∀ y ≥ Y, bk H F t y ≠ z := by
  obtain ⟨i, hi, hne⟩ := (pts_vec H x.2).2.2.2
  obtain ⟨V, W, hV, hW, hxV, hW0, hd⟩ := t2_separation hne
  obtain ⟨Y, hY⟩ := eventually_atTop.1 ((vec_end H hi t).eventually (hW.mem_nhds hW0))
  have hc : Continuous fun y : Gl γ r F => y.1.2.1 i := (continuous_apply i).comp (continuous_fst.comp (continuous_snd.comp continuous_subtype_val))
  refine ⟨_, (hV.preimage hc).mem_nhds hxV, Y, fun z hz y hy he => ?_⟩
  subst he
  exact disjoint_left.1 hd hz (hY y hy)

theorem escape_compact (H : Good γ r) (t : Side) {K : Set (Gl γ r F)} (hK : IsCompact K) : ∃ Y : ℝ, ∀ y ≥ Y, bk H F t y ∉ K := by
  have h1 : ∃ Y : ℝ, ∀ z ∈ K, ∀ y ≥ Y, bk H F t y ≠ z := by
    refine hK.induction_on (p := fun K => ∃ Y : ℝ, ∀ z ∈ K, ∀ y ≥ Y, bk H F t y ≠ z) ⟨0, fun z hz => absurd hz (notMem_empty z)⟩ ?_ ?_ ?_
    · rintro A B hAB ⟨Y, hY⟩; exact ⟨Y, fun z hz => hY z (hAB hz)⟩
    · rintro A B ⟨Y, hY⟩ ⟨Y', hY'⟩
      refine ⟨max Y Y', fun z hz y hy => ?_⟩
      rcases hz with hz | hz
      · exact hY z hz y ((le_max_left _ _).trans hy)
      · exact hY' z hz y ((le_max_right _ _).trans hy)
    · intro x _
      obtain ⟨U, hU, Y, hY⟩ := escape H t x
      exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, Y, hY⟩
  obtain ⟨Y, hY⟩ := h1
  exact ⟨Y, fun y hy h => hY _ h y hy rfl⟩

/-- A closed connected set which goes from the initial point to the end. -/
structure Ray {X : Type} [TopologicalSpace X] (m : X) (A : Set X) : Prop where
  closed : IsClosed A
  conn : IsPreconnected A
  ncpt : ¬ IsCompact A
  start : m ∈ A

theorem Ray.map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m : X} {A : Set X} (h : Ray m A) (Φ : X ≃ₜ Y) : Ray (Φ m) (Φ '' A) where
  closed := Φ.isClosed_image.2 h.closed
  conn := h.conn.image _ Φ.continuous.continuousOn
  ncpt := fun hc => h.ncpt (Φ.isCompact_image.1 hc)
  start := mem_image_of_mem _ h.start

theorem bank_ray (H : Good γ r) (t : Side) : Ray (org γ r F) (bk H F t '' Ici 0) where
  closed := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨U, hU, Y, hY⟩ := escape H t x
    have h1 : bk H F t '' Ici 0 ⊆ bk H F t '' Icc 0 Y ∪ bk H F t '' Ici Y := by
      rintro _ ⟨y, hy, rfl⟩
      rcases le_total y Y with h | h
      · exact .inl ⟨y, ⟨hy, h⟩, rfl⟩
      · exact .inr ⟨y, h, rfl⟩
    have h2 := closure_mono h1 hx
    rw [closure_union] at h2
    rcases h2 with h2 | h2
    · rw [(isCompact_Icc.image (bk_continuous H t)).isClosed.closure_eq] at h2
      exact image_mono Icc_subset_Ici_self h2
    · obtain ⟨_, hz, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h2 U hU
      exact absurd rfl (hY _ hz y hy)
  conn := isPreconnected_Ici.image _ (bk_continuous H t).continuousOn
  ncpt := fun hc => by
    obtain ⟨Y, hY⟩ := escape_compact H t hc
    exact hY (max Y 0) (le_max_left _ _) ⟨_, mem_Ici.2 (le_max_right _ _), rfl⟩
  start := ⟨0, self_mem_Ici, bk_zero H t⟩

/-- **A ray goes through the opening of each bead.** -/
theorem Ray.opening (H : Good γ r) (hF : Regs F) (hi : (r i).isSome) {A : Set (Gl γ r F)} (hA : Ray (org γ r F) A) : ∃ x ∈ A, x.1 = beadPt r i (pt 0) := by
  by_contra hne
  push Not at hne
  have h1 := conn_key H hF hi hA.conn hA.start hne
  refine hA.ncpt ?_
  rw [Subtype.isCompact_iff]
  have h2 : (Subtype.val '' A : Set Pos) = {x | x ∈ pts γ r F ∧ x.2.1 i = pt 0} ∩ Subtype.val '' A := by
    refine (inter_eq_right.2 ?_).symm
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, h1 x hx⟩
  have h3 : IsCompact (Subtype.val ⁻¹' {x | x ∈ pts γ r F ∧ x.2.1 i = pt 0} : Set (Gl γ r F)) := by
    rw [Subtype.isCompact_iff]
    convert before_compact H hF hi using 1
    ext x
    exact ⟨by rintro ⟨y, hy, rfl⟩; exact hy, fun hx => ⟨⟨x, hx.1⟩, hx, rfl⟩⟩
  exact Subtype.isCompact_iff.1 (h3.of_isClosed_subset hA.closed fun x hx => ⟨x.2, h1 x hx⟩)

/-- **A ray goes through the closing point of each bead** which is not the last one. -/
theorem Ray.closing (H : Good γ r) (hF : Regs F) (hi : (r i).isSome) (hp : beadPt r i pole ∈ pts γ r F) {A : Set (Gl γ r F)} (hA : Ray (org γ r F) A) :
    ∃ x ∈ A, x.1 = beadPt r i pole := by
  obtain ⟨j, hj, hne⟩ := (pts_vec H hp).2.2.2
  have hji : j ≠ i := fun e => hne (by rw [e]; exact ite_eq_left rfl)
  have hl : lab r i < lab r j := by
    by_contra h
    have h2 : lab r j < lab r i := lt_of_le_of_ne (not_lt.1 h) fun e => hji (H.labels j i hj hi e)
    exact hne ((bv_other hji).trans (ite_eq_left ⟨hj, h2⟩))
  obtain ⟨x, hx, hxj⟩ := hA.opening H hF hj
  have h1 : x.1.2.1 i = pole := by rw [hxj]; exact (bv_other hji.symm).trans (ite_eq_left ⟨hi, hl⟩)
  by_contra hno
  push Not at hno
  have h2 := conn_key H hF hi hA.conn hx (by rwa [h1]) _ hA.start
  rw [h1] at h2
  exact zero_ne_pole h2

end MoT.S27OC
