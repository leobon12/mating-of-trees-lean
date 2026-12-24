/- The unbounded component of the complement of `f [-T, T]`: lying in it is an open condition on the
curve and the point, and a set with at most one point has no exterior map of the disk. -/
import MoT.Sec23Words
import MoT.Pf.S23_T1a
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Module.Connected

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open MoT.Sec23
open MoT.Pf.S23_C1 (out exterior_exists)

namespace MoT.Pf.S23_T1

/-- The outside of a disk is connected. -/
theorem isPreconnected_norm_gt {r : ℝ} (hr : 0 ≤ r) : IsPreconnected {w : ℂ | r < ‖w‖} := by
  have : {w : ℂ | r < ‖w‖} =
      (fun p : ℝ × ℝ => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)) '' (Ioi r ×ˢ univ) := by
    ext w
    constructor
    · intro hw
      exact ⟨(‖w‖, w.arg), ⟨hw, mem_univ _⟩, Complex.norm_mul_exp_arg_mul_I w⟩
    · rintro ⟨⟨ρ, θ⟩, ⟨hρ, -⟩, rfl⟩
      show r < ‖(ρ : ℂ) * Complex.exp (θ * Complex.I)‖
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (hr.trans (le_of_lt hρ))]
      exact hρ
  rw [this]
  refine (isPreconnected_Ioi.prod isPreconnected_univ).image _ (Continuous.continuousOn ?_)
  fun_prop

/-- A set which contains the outside of a disk is not bounded. -/
theorem not_isBounded_of_norm_gt {S : Set ℂ} {r : ℝ} (h : {w : ℂ | r < ‖w‖} ⊆ S) :
    ¬ Bornology.IsBounded S := by
  intro hS
  obtain ⟨M, hM⟩ := (hS.subset h).subset_closedBall 0
  have h1 : (((max r M) ⊔ 0 + 1 : ℝ) : ℂ) ∈ {w : ℂ | r < ‖w‖} := by
    show r < ‖(((max r M) ⊔ 0 + 1 : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact lt_of_le_of_lt ((le_max_left r M).trans le_sup_left) (lt_add_one _)
  have h2 := hM h1
  rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2
  exact absurd ((le_max_right r M).trans (le_sup_left (b := (0 : ℝ))))
    (not_le.2 (lt_of_lt_of_le (lt_add_one _) h2))

/-- Lying in the unbounded component of the complement of `f [a, b]` is open in `(f, z)`. -/
theorem isOpen_mem_out (a b : ℝ) :
    IsOpen {p : C(ℝ, ℂ) × ℂ | p.2 ∈ out (p.1 '' Icc a b)} := by
  refine isOpen_iff_mem_nhds.2 fun ⟨f, z⟩ hz => ?_
  obtain ⟨hzA, hzu⟩ := hz
  dsimp only at hzA hzu
  set A := f '' Icc a b with hA
  have hAc : IsCompact A := isCompact_Icc.image f.continuous
  obtain ⟨R, hR⟩ := hAc.isBounded.subset_closedBall 0
  set R' := max R 0 with hR'
  have hUo : IsOpen (connectedComponentIn Aᶜ z) := hAc.isClosed.isOpen_compl.connectedComponentIn
  have hUc : IsConnected (connectedComponentIn Aᶜ z) := isConnected_connectedComponentIn_iff.2 hzA
  obtain ⟨w, hwU, hw⟩ : ∃ w ∈ connectedComponentIn Aᶜ z, R' + 1 < ‖w‖ := by
    by_contra h
    push Not at h
    exact hzu ((isBounded_closedBall (x := (0 : ℂ)) (r := R' + 1)).subset
      fun w hw => mem_closedBall_zero_iff.2 (h w hw))
  have hpc := (hUo.isConnected_iff_isPathConnected).1 hUc
  obtain ⟨γ, hγ⟩ := hpc.joinedIn z (mem_connectedComponentIn hzA) w hwU
  have hγc : IsCompact (range γ) := isCompact_range γ.continuous
  have hγA : range γ ⊆ Aᶜ := by
    rintro _ ⟨t, rfl⟩; exact connectedComponentIn_subset _ _ (hγ t)
  obtain ⟨δ, hδ, hsub⟩ := hγc.exists_thickening_subset_open hAc.isClosed.isOpen_compl hγA
  have hε : 0 < min (δ / 2) 1 := lt_min (by positivity) one_pos
  have hf : ∀ᶠ g : C(ℝ, ℂ) in 𝓝 f, ∀ t ∈ Icc a b, dist (f t) (g t) < min (δ / 2) 1 :=
    Metric.tendstoUniformlyOn_iff.1
      (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 tendsto_id _ isCompact_Icc)
      _ hε
  rw [nhds_prod_eq]
  refine mem_of_superset (prod_mem_prod hf (ball_mem_nhds z (half_pos hδ))) ?_
  rintro ⟨g, z'⟩ ⟨hg, hz'⟩
  set V := range γ ∪ ball z (δ / 2) with hV
  set E := {v : ℂ | R' + 1 < ‖v‖} with hE
  have hzγ : z ∈ range γ := ⟨0, γ.source⟩
  have hwγ : w ∈ range γ := ⟨1, γ.target⟩
  have hVpc : IsPreconnected V :=
    IsPreconnected.union z hzγ (mem_ball_self (half_pos hδ))
      (isPreconnected_range γ.continuous) (convex_ball _ _).isPreconnected
  have hVth : V ⊆ thickening (δ / 2) (range γ) :=
    union_subset (self_subset_thickening (half_pos hδ) _) (ball_subset_thickening hzγ _)
  have hVg : V ⊆ (g '' Icc a b)ᶜ := by
    rintro v hv ⟨t, ht, rfl⟩
    obtain ⟨y, hy, hdy⟩ := mem_thickening_iff.1 (hVth hv)
    refine hsub (mem_thickening_iff.2 ⟨y, hy, ?_⟩) (mem_image_of_mem f ht)
    calc dist (f t) y ≤ dist (f t) (g t) + dist (g t) y := dist_triangle _ _ _
      _ < δ / 2 + δ / 2 := add_lt_add (lt_of_lt_of_le (hg t ht) (min_le_left _ _)) hdy
      _ = δ := add_halves δ
  have hEg : E ⊆ (g '' Icc a b)ᶜ := by
    rintro v hv ⟨t, ht, rfl⟩
    have h1 : ‖f t‖ ≤ R' :=
      (mem_closedBall_zero_iff.1 (hR (mem_image_of_mem f ht))).trans (le_max_left _ _)
    have h2 : dist (f t) (g t) < 1 := lt_of_lt_of_le (hg t ht) (min_le_right _ _)
    have h3 : ‖g t‖ ≤ ‖f t‖ + dist (f t) (g t) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_le_norm_add_norm_sub' _ _
    exact absurd (show R' + 1 < ‖g t‖ from hv) (not_lt.2 (h3.trans (add_le_add h1 h2.le)))
  have hz'V : z' ∈ V := Or.inr hz'
  have hVE : IsPreconnected (V ∪ E) :=
    IsPreconnected.union w (Or.inl hwγ) hw hVpc
      (isPreconnected_norm_gt (add_nonneg (le_max_right _ _) zero_le_one))
  refine ⟨hVg hz'V, fun hb => ?_⟩
  refine not_isBounded_of_norm_gt (r := R' + 1) (S := connectedComponentIn (g '' Icc a b)ᶜ z')
    ?_ hb
  exact (subset_union_right).trans
    (hVE.subset_connectedComponentIn (Or.inl hz'V) (union_subset hVg hEg))

/-- A set with at most one point has no exterior map of the disk. -/
theorem not_isExtMap_of_subsingleton {A : Set ℂ} (hA : A.Subsingleton) (F : ℂ → ℂ) (a b : ℂ) :
    ¬ IsExtMap A F a b := by
  rintro ⟨-, hd, hi, him, -⟩
  obtain ⟨p, hp⟩ : ∃ p : ℂ, A ⊆ {p} := by
    rcases hA.eq_empty_or_singleton with h | ⟨p, h⟩
    · exact ⟨0, h ▸ empty_subset _⟩
    · exact ⟨p, h.le⟩
  have hAcl : IsClosed A := hA.finite.isClosed
  have hpre : IsPreconnected Aᶜ := by
    rcases hA.eq_empty_or_singleton with h | ⟨q, h⟩
    · rw [h, compl_empty]; exact isPreconnected_univ
    · rw [h]
      refine (isConnected_compl_singleton_of_one_lt_rank ?_ q).isPreconnected
      rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat
  have hAunb : ¬ Bornology.IsBounded Aᶜ := by
    refine not_isBounded_of_norm_gt (r := ‖p‖) fun w hw hwA => ?_
    have : w = p := hp hwA
    exact absurd hw (by rw [this]; exact lt_irrefl ‖p‖)
  have hout : out A = Aᶜ := by
    refine Subset.antisymm (fun w hw => hw.1) fun w hw => ⟨hw, fun hb => hAunb ?_⟩
    exact hb.subset (hpre.subset_connectedComponentIn hw Subset.rfl)
  rw [hout] at him
  have hΩo : IsOpen {w : ℂ | 1 < ‖w‖} := isOpen_lt continuous_const continuous_norm
  set e := QuantumZipper.CA.univalentOPH hΩo hd hi with he
  have hed : DifferentiableOn ℂ e.symm Aᶜ := by
    rw [← him]; exact QuantumZipper.CA.differentiableOn_univalentOPH_symm hΩo hd hi
  have hleft : ∀ w : ℂ, 1 < ‖w‖ → e.symm (F w) = w := fun w hw =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply hΩo hd hi hw
  have hmem : ∀ z ∈ Aᶜ, 1 < ‖e.symm z‖ ∧ F (e.symm z) = z := by
    intro z hz
    rw [← him] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hleft w hw]; exact ⟨hw, rfl⟩
  set h : ℂ → ℂ := fun z => (e.symm z)⁻¹ with hh
  have hpA : ({p}ᶜ : Set ℂ) ⊆ Aᶜ := compl_subset_compl.2 hp
  have hhd : DifferentiableOn ℂ h (univ \ {p}) := by
    rw [← compl_eq_univ_sdiff]
    exact (hed.mono hpA).inv fun z hz =>
      norm_ne_zero_iff.1 (zero_lt_one.trans (hmem z (hpA hz)).1).ne'
  have hhb : ∀ z ∈ ({p}ᶜ : Set ℂ), ‖h z‖ ≤ 1 := fun z hz => by
    rw [hh, norm_inv]; exact inv_le_one_of_one_le₀ (hmem z (hpA hz)).1.le
  have hbdd : BddAbove (norm ∘ h '' (univ \ {p})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hhb z hz.2
  set H := Function.update h p (limUnder (𝓝[≠] p) h) with hH
  have hHd : Differentiable ℂ H := differentiableOn_univ.1
    (Complex.differentiableOn_update_limUnder_of_bddAbove (s := univ) (c := p) univ_mem hhd hbdd)
  have hHh : ∀ z ∈ ({p}ᶜ : Set ℂ), H z = h z := fun z hz => Function.update_of_ne hz _ _
  have hHb : Bornology.IsBounded (range H) := by
    have h1 : ({p}ᶜ : Set ℂ) ⊆ H ⁻¹' closedBall 0 1 := fun z hz => by
      rw [mem_preimage, mem_closedBall_zero_iff, hHh z hz]; exact hhb z hz
    have h2 : (univ : Set ℂ) ⊆ H ⁻¹' closedBall 0 1 := by
      rw [← (dense_compl_singleton p).closure_eq]
      exact closure_minimal h1 (isClosed_closedBall.preimage hHd.continuous)
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨z, rfl⟩
    exact h2 (mem_univ z)
  have hconst : ∀ z w : ℂ, H z = H w := fun z w => hHd.apply_eq_apply_of_bounded hHb z w
  -- two points of the disk exterior whose images avoid `p`
  obtain ⟨u, hu, v, hv, huv, hup, hvp⟩ :
      ∃ u : ℂ, 1 < ‖u‖ ∧ ∃ v : ℂ, 1 < ‖v‖ ∧ u ≠ v ∧ F u ≠ p ∧ F v ≠ p := by
    have h2 : (1 : ℝ) < ‖(2 : ℂ)‖ := by norm_num
    have h3 : (1 : ℝ) < ‖(3 : ℂ)‖ := by norm_num
    have h4 : (1 : ℝ) < ‖(4 : ℂ)‖ := by norm_num
    have n23 : (2 : ℂ) ≠ 3 := by norm_num
    have n24 : (2 : ℂ) ≠ 4 := by norm_num
    have n34 : (3 : ℂ) ≠ 4 := by norm_num
    by_cases hF2 : F 2 = p
    · exact ⟨3, h3, 4, h4, n34, fun h' => n23 (hi h2 h3 (hF2.trans h'.symm)),
        fun h' => n24 (hi h2 h4 (hF2.trans h'.symm))⟩
    by_cases hF3 : F 3 = p
    · exact ⟨2, h2, 4, h4, n24, hF2, fun h' => n34 (hi h3 h4 (hF3.trans h'.symm))⟩
    exact ⟨2, h2, 3, h3, n23, hF2, hF3⟩
  have := hconst (F u) (F v)
  rw [hHh _ hup, hHh _ hvp, hh] at this
  simp only [hleft u hu, hleft v hv] at this
  exact huv (inv_injective this)

end MoT.Pf.S23_T1
