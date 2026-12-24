import MoT.S29N0A

/-!
# Piece 31.B4, part A: topology of the plane

* `compl_comp`: the complement of a component of an open set with connected complement is connected.
* `no_island`: the set of the points of `ℍ` which a conformal map `q` does not send into `D` has no compact part which is separated from
  the rest, if `D ⊆ ℍ` is open with connected complement.
* `continuum`: so each of its points lies in a small connected part with more than one point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint Metric
open scoped NNReal

namespace MoT.S31B4

theorem isOpen_H : IsOpen IGBlueprint.H := QuantumZipper.isOpen_H

/-- The complement of a component of an open set with connected complement is connected. -/
theorem compl_comp {A U : Set ℂ} (hAo : IsOpen A) (hA : IsPreconnected Aᶜ) (hAn : Aᶜ.Nonempty) (hU : IsComp A U) :
    IsPreconnected Uᶜ := by
  obtain ⟨z, hz, rfl⟩ := hU
  obtain ⟨a, ha⟩ := hAn
  have hUo : IsOpen (connectedComponentIn A z) := hAo.connectedComponentIn
  have hsub : Aᶜ ⊆ (connectedComponentIn A z)ᶜ := compl_subset_compl.2 (connectedComponentIn_subset A z)
  refine isPreconnected_of_forall a fun y hy => ?_
  by_cases hyA : y ∈ A
  · set W := connectedComponentIn A y with hW
    have hWc : IsPreconnected (closure W) := isPreconnected_connectedComponentIn.closure
    have hdis : Disjoint (connectedComponentIn A z) W := by
      rw [disjoint_left]
      intro w hw hw'
      exact hy (by rw [connectedComponentIn_eq hw, ← connectedComponentIn_eq hw']; exact mem_connectedComponentIn hyA)
    have hcl : Disjoint (connectedComponentIn A z) (closure W) := hdis.closure_right hUo
    have hmeet : (Aᶜ ∩ closure W).Nonempty := by
      by_contra hn
      have h1 : closure W ⊆ A := fun w hw => by
        by_contra hwA; exact hn ⟨w, hwA, hw⟩
      have h2 : closure W ⊆ W := hWc.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hyA)) h1
      have h3 : IsClopen W := ⟨isClosed_of_closure_subset h2, hAo.connectedComponentIn⟩
      have h4 := h3.eq_univ ⟨y, mem_connectedComponentIn hyA⟩
      exact ha (connectedComponentIn_subset A y (show a ∈ W by rw [h4]; trivial))
    exact ⟨Aᶜ ∪ closure W, union_subset hsub fun w hw hw' => disjoint_left.1 hcl hw' hw, Or.inl ha,
      Or.inr (subset_closure (mem_connectedComponentIn hyA)), hA.union' hmeet hWc⟩
  · exact ⟨Aᶜ, hsub, ha, hyA, hA⟩

/-- The complement of the remaining domain is connected. -/
theorem rest_compl {a : Stage} {c : Curve} (h : Zip.Drives a c) (t : ℝ≥0) : IsPreconnected (S29N0.rest a t)ᶜ := by
  have e : (IGBlueprint.H \ a.track t)ᶜ = {z : ℂ | z.im ≤ 0} ∪ a.track t := by
    ext z
    show ¬ (0 < z.im ∧ z ∉ a.track t) ↔ z.im ≤ 0 ∨ z ∈ a.track t
    rw [not_and_or, not_lt, not_not]
  have h0 : (0 : ℂ) ∈ a.track t := ⟨0, ⟨le_rfl, zero_le⟩, S29N0.eta_zero h⟩
  have h1 : IsPreconnected ({z : ℂ | z.im ≤ 0} ∪ a.track t) := by
    refine IsPreconnected.union' ⟨0, by simp, h0⟩ (convex_halfSpace_im_le 0).isPreconnected ?_
    exact isPreconnected_Icc.image _ (S29N0.eta_cont h).continuousOn
  refine compl_comp (isOpen_H.sdiff (S29N0.track_compact h t).isClosed) (e ▸ h1) ?_ (S29N0.rest_isComp h t)
  rw [e]; exact ⟨0, Or.inr h0⟩

variable {q : ℂ → ℂ} {D : Set ℂ}

/-- No compact part of `{z ∈ ℍ | q z ∉ D}` is separated from the rest. -/
theorem no_island (hq : DifferentiableOn ℂ q IGBlueprint.H) (hi : InjOn q IGBlueprint.H) (hD : IsPreconnected Dᶜ)
    (hDH : D ⊆ IGBlueprint.H) {E O : Set ℂ} (hE : IsCompact E) (hEH : E ⊆ IGBlueprint.H) (hn : E.Nonempty) (hZ : ∀ z ∈ E, q z ∉ D)
    (hO : IsOpen O) (hEO : E ⊆ O) (hsep : ∀ z ∈ O ∩ IGBlueprint.H, q z ∉ D → z ∈ E) : False := by
  have hqE : IsCompact (q '' E) := hE.image_of_continuousOn (hq.continuousOn.mono hEH)
  have ho : IsOpen (q '' (O ∩ IGBlueprint.H)) := QuantumZipper.CA.Koebe.isOpen_image_of_injOn (hO.inter isOpen_H)
    (hq.mono inter_subset_right) (hi.mono inter_subset_right) Subset.rfl (hO.inter isOpen_H)
  obtain ⟨e, he⟩ := hn
  have hbig : (Dᶜ ∩ (q '' E)ᶜ).Nonempty := by
    by_contra hne
    obtain ⟨R, hR⟩ := hqE.isBounded.subset_closedBall 0
    have h1 : (-(((|R| + 1 : ℝ) : ℂ) * Complex.I)) ∈ Dᶜ := fun hd => by
      have : 0 < (-(((|R| + 1 : ℝ) : ℂ) * Complex.I)).im := hDH hd
      simp at this
      linarith [abs_nonneg R]
    have h2 : (-(((|R| + 1 : ℝ) : ℂ) * Complex.I)) ∈ q '' E := by
      by_contra h3; exact hne ⟨_, h1, h3⟩
    have h3 := hR h2
    rw [mem_closedBall_zero_iff, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity)] at h3
    linarith [le_abs_self R]
  obtain ⟨w, hw, ⟨z, hz, rfl⟩, hw'⟩ := hD _ _ ho hqE.isClosed.isOpen_compl
    (fun w hw => by
      by_cases h : w ∈ q '' E
      · exact Or.inl (image_mono (show E ⊆ O ∩ IGBlueprint.H from fun z hz => ⟨hEO hz, hEH hz⟩) h)
      · exact Or.inr h)
    ⟨q e, hZ e he, mem_image_of_mem q (show e ∈ O ∩ IGBlueprint.H from ⟨hEO he, hEH he⟩)⟩ hbig
  exact hw' ⟨z, hsep z hz hw, rfl⟩

/-- **Each point of `{z ∈ ℍ | q z ∉ D}` lies in a small connected part of it with more than one point.** -/
theorem continuum (hq : DifferentiableOn ℂ q IGBlueprint.H) (hi : InjOn q IGBlueprint.H) (hDo : IsOpen D) (hD : IsPreconnected Dᶜ)
    (hDH : D ⊆ IGBlueprint.H) {p : ℂ} {r : ℝ} (hr : 0 < r) (hb : closedBall p r ⊆ IGBlueprint.H) (hp : q p ∉ D) :
    ∃ C ⊆ closedBall p r, IsPreconnected C ∧ C.Nontrivial ∧ ∀ z ∈ C, q z ∉ D := by
  set K : Set ℂ := closedBall p r ∩ {z | q z ∉ D} with hK
  have hKc : IsCompact K := by
    have : IsClosed (closedBall p r ∩ q ⁻¹' Dᶜ) :=
      (hq.continuousOn.mono hb).preimage_isClosed_of_isClosed isClosed_closedBall hDo.isClosed_compl
    exact (isCompact_closedBall p r).of_isClosed_subset this inter_subset_left
  have hpK : p ∈ K := ⟨mem_closedBall_self hr.le, hp⟩
  refine ⟨connectedComponentIn K p, (connectedComponentIn_subset _ _).trans inter_subset_left, isPreconnected_connectedComponentIn, ?_,
    fun z hz => (connectedComponentIn_subset _ _ hz).2⟩
  by_contra hnt
  have hnt := not_nontrivial_iff.1 hnt
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  set p' : K := ⟨p, hpK⟩
  have hsing : connectedComponent p' = {p'} := by
    refine Subset.antisymm (fun x hx => ?_) (singleton_subset_iff.2 mem_connectedComponent)
    have h1 : (x : ℂ) ∈ connectedComponentIn K p := by rw [connectedComponentIn_eq_image hpK]; exact ⟨x, hx, rfl⟩
    exact Subtype.ext (hnt h1 (mem_connectedComponentIn hpK))
  -- a clopen part near `p`
  set S : Set K := {x | (x : ℂ) ∈ sphere p r} with hS
  have hSc : IsCompact S := (isClosed_sphere.preimage continuous_subtype_val).isCompact
  have hSC : S ∩ ⋂ s : {s : Set K // IsClopen s ∧ p' ∈ s}, s.1 = ∅ := by
    rw [← connectedComponent_eq_iInter_isClopen, hsing]
    refine eq_empty_iff_forall_notMem.2 fun x ⟨hx, hx'⟩ => ?_
    rw [mem_singleton_iff.1 hx'] at hx
    have : dist p p = r := hx
    rw [dist_self] at this; exact hr.ne this
  obtain ⟨t, ht⟩ : ∃ t : Finset {s : Set K // IsClopen s ∧ p' ∈ s}, ¬ (S ∩ ⋂ i ∈ t, i.1).Nonempty := by
    by_contra h
    push Not at h
    have := hSc.inter_iInter_nonempty (fun s : {s : Set K // IsClopen s ∧ p' ∈ s} => s.1) (fun s => s.2.1.1) h
    rw [hSC] at this
    exact this.ne_empty rfl
  set W : Set K := ⋂ i ∈ t, i.1 with hW
  have hWcl : IsClopen W := isClopen_biInter_finset fun s _ => s.2.1
  have hpW : p' ∈ W := mem_iInter₂.2 fun s _ => s.2.2
  obtain ⟨O, hO, hOW⟩ := isOpen_induced_iff.1 hWcl.2
  have hWb : ∀ x ∈ W, (x : ℂ) ∈ ball p r := fun x hx => by
    have h1 : dist (x : ℂ) p ≤ r := x.2.1
    exact lt_of_le_of_ne h1 fun h2 => ht ⟨x, h2, hx⟩
  refine no_island hq hi hD hDH (E := ((↑) : K → ℂ) '' W) (O := O ∩ ball p r) (hWcl.1.isCompact.image continuous_subtype_val) ?_ ⟨p, p', hpW, rfl⟩ ?_
    (hO.inter isOpen_ball) ?_ ?_
  · rintro _ ⟨x, -, rfl⟩; exact hb x.2.1
  · rintro _ ⟨x, -, rfl⟩; exact x.2.2
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨by rw [← hOW] at hx; exact hx, hWb x hx⟩
  · rintro z ⟨⟨hzO, hzb⟩, -⟩ hz
    refine ⟨⟨z, ball_subset_closedBall hzb, hz⟩, ?_, rfl⟩
    rw [← hOW]; exact hzO

end MoT.S31B4
