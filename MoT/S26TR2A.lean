import MoT.Sec23Words

/-!
# 26.Tr2, first part: interval records through a map of the open disk (`39-transfer` 94-109)

General and deterministic. `φ` is univalent on the open unit disk and `α = φ ∘ β` at the times at which `β` is in the open disk; at the other
times `α` is outside `φ (𝔻)`. If the interior of `α [s,t]` is contained in `φ (𝔻)`, the records of `α` and `β` on `[s,t]` are equal
(`intervalRec_of_univalent`). `intervalRec_shift`: labels and times may be counted from any origin.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open MoT.Sec23
open QuantumZipper.CA (univalentOPH differentiableOn_univalentOPH_symm univalentOPH_symm_apply_apply univalentOPH_apply_symm_apply isOpen_image_of_injOn)

namespace MoT.S26TR2

variable {φ : ℂ → ℂ}

/-- Charts of `W` become charts of `φ (W)`. -/
theorem chart_push (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1)) {W : Set ℂ} (hW : W ⊆ ball 0 1) {x y : ℂ} {ψ : ℂ → ℂ}
    (h : IsChart W x y ψ) : IsChart (φ '' W) (φ x) (φ y) (φ ∘ ψ) := by
  obtain ⟨h1, h2, h3, h4, s, h5, h6, h7⟩ := h
  have hm : MapsTo ψ (ball 0 1) (ball 0 1) := fun w hw => hW (h3 ▸ mem_image_of_mem ψ hw)
  exact ⟨hd.comp h1 hm, hi.comp h2 hm, by rw [image_comp, h3], congrArg φ h4, s, h5, h6, congrArg φ h7⟩

/-- Charts of `φ (W)` come from charts of `W`. -/
theorem chart_pull (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1)) {W : Set ℂ} (hW : W ⊆ ball 0 1) {x y : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) {ψ : ℂ → ℂ} (h : IsChart (φ '' W) (φ x) (φ y) ψ) : ∃ ψ', IsChart W x y ψ' := by
  obtain ⟨h1, h2, h3, h4, s, h5, h6, h7⟩ := h
  set e := univalentOPH isOpen_ball hd hi with he
  have hl : ∀ z ∈ ball (0 : ℂ) 1, e.symm (φ z) = z := fun z hz => univalentOPH_symm_apply_apply isOpen_ball hd hi hz
  have hm : MapsTo ψ (ball 0 1) (φ '' ball 0 1) := fun w hw => image_mono hW (h3 ▸ mem_image_of_mem ψ hw)
  refine ⟨e.symm ∘ ψ, (differentiableOn_univalentOPH_symm isOpen_ball hd hi).comp h1 hm, fun a ha b hb hab => h2 ha hb ?_, ?_, ?_, s, h5, h6, ?_⟩
  · have := congrArg φ hab
    rwa [Function.comp_apply, Function.comp_apply, univalentOPH_apply_symm_apply isOpen_ball hd hi (hm ha),
      univalentOPH_apply_symm_apply isOpen_ball hd hi (hm hb)] at this
  · rw [image_comp, h3, image_image]
    exact (image_congr fun z hz => hl z (hW hz)).trans (image_id' W)
  · rw [Function.comp_apply, h4, hl x hx]
  · rw [Function.comp_apply, h7, hl y hy]

/-- The place of a point in a component does not change under `φ`. -/
theorem recValue_image (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1)) {W : Set ℂ} (hW : W ⊆ ball 0 1) {x y z : ℂ}
    (hx : x ∈ ball (0 : ℂ) 1) (hy : y ∈ ball (0 : ℂ) 1) (hz : z ∈ ball (0 : ℂ) 1) :
    recValue (φ '' W) (φ x) (φ y) (φ z) = recValue W x y z := by
  by_cases h : z ∈ W ∧ ∃ ψ, IsChart W x y ψ
  · obtain ⟨hzW, ψ, hψ⟩ := h
    have hψ' := chart_push hd hi hW hψ
    rw [recValue_of_chart hψ hzW, recValue_of_chart hψ' (mem_image_of_mem φ hzW)]
    have hex : ∃ w ∈ ball (0 : ℂ) 1, ψ w = z := by rw [← hψ.2.2.1] at hzW; exact hzW
    have hex' : ∃ w ∈ ball (0 : ℂ) 1, (φ ∘ ψ) w = φ z := by
      obtain ⟨w, hw, h⟩ := hex
      exact ⟨w, hw, congrArg φ h⟩
    refine congrArg _ (hψ'.2.1 (Function.invFunOn_mem hex') (Function.invFunOn_mem hex) ?_)
    rw [Function.invFunOn_eq hex', Function.comp_apply, Function.invFunOn_eq hex]
  · have h' : ¬(φ z ∈ φ '' W ∧ ∃ ψ, IsChart (φ '' W) (φ x) (φ y) ψ) := by
      rintro ⟨hz', ψ, hψ⟩
      exact h ⟨(hi.mem_image_iff hW hz).1 hz', chart_pull hd hi hW hx hy hψ⟩
    rw [recValue, recValue, dite_eq_right h, dite_eq_right h']

/-- There is no value if one of the three points is outside `U`. -/
theorem recValue_infty {U : Set ℂ} {x y z : ℂ} (h : x ∉ U ∨ y ∉ U ∨ z ∉ U) : recValue U x y z = OnePoint.infty := by
  rw [recValue, dite_eq_right]
  rintro ⟨hz, ψ, -, -, h3, h4, s, h5, h6, h7⟩
  have hs : (s : ℂ) ∈ ball (0 : ℂ) 1 := by rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h5.le]
  rcases h with h | h | h
  · exact h (h3 ▸ h4 ▸ mem_image_of_mem ψ (mem_ball_self one_pos))
  · exact h (h3 ▸ h7 ▸ mem_image_of_mem ψ hs)
  · exact h hz

/-- **Records through a univalent map of the disk.** -/
theorem intervalRec_of_univalent (hd : DifferentiableOn ℂ φ (ball 0 1)) (hi : InjOn φ (ball 0 1)) {α β : ℝ → ℂ} {s t : ℝ}
    (hcl : ∀ u ∈ Icc s t, β u ∈ closedBall (0 : ℂ) 1) (hin : ∀ u ∈ Icc s t, β u ∈ ball (0 : ℂ) 1 → α u = φ (β u))
    (hout : ∀ u ∈ Icc s t, β u ∉ ball (0 : ℂ) 1 → α u ∉ φ '' ball 0 1) (hsub : interior (α '' Icc s t) ⊆ φ '' ball 0 1)
    {ι : Type*} (lab : ι → ℝ) : intervalRec lab s t α = intervalRec lab s t β := by
  set W := interior (β '' Icc s t) with hWdef
  have hW : W ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    exact interior_mono (image_subset_iff.2 hcl)
  -- the interior of the image is the image of the interior
  have hint : interior (α '' Icc s t) = φ '' W := by
    refine Subset.antisymm (fun z hz => ?_) (interior_maximal ?_ (isOpen_image_of_injOn isOpen_ball hd hi isOpen_interior hW))
    · have ho : IsOpen (ball 0 1 ∩ φ ⁻¹' interior (α '' Icc s t)) := hd.continuousOn.isOpen_inter_preimage isOpen_ball isOpen_interior
      have hs : ball 0 1 ∩ φ ⁻¹' interior (α '' Icc s t) ⊆ β '' Icc s t := by
        rintro w ⟨hw, hw'⟩
        obtain ⟨u, hu, h⟩ := interior_subset hw'
        have hb : β u ∈ ball (0 : ℂ) 1 := by
          by_contra hb
          exact hout u hu hb (h ▸ mem_image_of_mem φ hw)
        exact ⟨u, hu, hi hb hw ((hin u hu hb).symm.trans h)⟩
      obtain ⟨w, hw, rfl⟩ := hsub hz
      exact mem_image_of_mem φ (interior_maximal hs ho ⟨hw, hz⟩)
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, hu, rfl⟩ := interior_subset hw
      exact ⟨u, hu, hin u hu (hW hw)⟩
  funext p
  unfold intervalRec
  split_ifs with hp
  swap
  · rfl
  obtain ⟨h1, h2, h3⟩ := hp
  replace h1 := Ioo_subset_Icc_self h1
  replace h2 := Ioo_subset_Icc_self h2
  replace h3 := Ioo_subset_Icc_self h3
  rw [hint, ← hWdef]
  set x := β (lab p.1) with hx
  by_cases hxW : x ∈ W
  swap
  · -- the first point is not in the interior
    have : α (lab p.1) ∉ φ '' W := fun h => by
      by_cases hb : x ∈ ball (0 : ℂ) 1
      · rw [hin _ h1 hb] at h
        exact hxW ((hi.mem_image_iff hW hb).1 h)
      · exact hout _ h1 hb (image_mono hW h)
    rw [connectedComponentIn_eq_empty this, connectedComponentIn_eq_empty hxW, recValue_infty (Or.inl (notMem_empty _)),
      recValue_infty (Or.inl (notMem_empty _))]
  have hcomp : connectedComponentIn (φ '' W) (φ x) = φ '' connectedComponentIn W x :=
    (InteractingSLE.Sec5.CrossRestart.image_connectedComponentIn hd.continuousOn
      (differentiableOn_univalentOPH_symm isOpen_ball hd hi).continuousOn (mapsTo_image φ _)
      (fun z hz => univalentOPH_symm_apply_apply isOpen_ball hd hi hz)
      (fun w hw => univalentOPH_apply_symm_apply isOpen_ball hd hi hw) hW hxW).symm
  have hC : connectedComponentIn W x ⊆ ball 0 1 := (connectedComponentIn_subset _ _).trans hW
  rw [hin _ h1 (hW hxW), hcomp]
  by_cases hy : β (lab p.2.1) ∈ ball (0 : ℂ) 1
  swap
  · rw [recValue_infty (Or.inr (Or.inl fun h => hout _ h2 hy (image_mono hC h))), recValue_infty (Or.inr (Or.inl fun h => hy (hC h)))]
  by_cases hz : β (lab p.2.2) ∈ ball (0 : ℂ) 1
  swap
  · rw [recValue_infty (Or.inr (Or.inr fun h => hout _ h3 hz (image_mono hC h))), recValue_infty (Or.inr (Or.inr fun h => hz (hC h)))]
  rw [hin _ h2 hy, hin _ h3 hz]
  exact recValue_image hd hi hC (hW hxW) hy hz

/-- Labels and times counted from `a`. -/
theorem intervalRec_shift {ι : Type*} (lab : ι → ℝ) (a s t : ℝ) (β : ℝ → ℂ) :
    intervalRec lab s t (fun u => β (u - a)) = intervalRec (fun i => lab i - a) (s - a) (t - a) β := by
  have h : (fun u => β (u - a)) '' Icc s t = β '' Icc (s - a) (t - a) := by
    rw [← image_sub_const_Icc, image_image]
  funext p
  simp only [intervalRec, h, mem_Ioo, sub_lt_sub_iff_right]

end MoT.S26TR2
