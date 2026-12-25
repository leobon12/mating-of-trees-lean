import MoT.Num.N30_TipWeyl

/-!
# The counts after a cut and after a change of the field

`good_cut`, `good_add`: a good pair stays good. `dsel_cut`: the disks of the pair cut at `s`, in the window `(u, v]`, are the disks of the pair in the window
`(s+u, s+v]`, with the same areas.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ : ℝ} {x : HField × Curve}

theorem good_add (hγ : Zip.Range γ) (G : Good γ x) {φ : ℂ → ℝ} (hφ : ContinuousOn φ IGBlueprint.H) : Good γ (addF x φ) := by
  obtain ⟨h0, h2, -⟩ := rng hγ
  obtain ⟨h3, h4⟩ := S03A2M.area_add ⟨h0, h2⟩ G.area (u := φ) hφ
  refine ⟨h3, ⟨fun z => ?_, fun B hB ho hne => ?_⟩, G.chd, G.cls⟩
  · show qArea γ (x.1 + regular hWin φ) {z} = 0
    rw [h4]; exact withDensity_absolutelyContinuous _ _ (G.diff.1 z)
  · show 0 < qArea γ (x.1 + regular hWin φ) B
    refine pos_iff_ne_zero.2 fun h5 => (G.diff.2 B hB ho hne).ne' ?_
    rw [h4, withDensity_apply _ ho.measurableSet] at h5
    have hm : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (γ * φ z))) ((qArea γ x.1).restrict B) :=
      (ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn
        (continuousOn_const.mul (hφ.mono hB)))).aemeasurable ho.measurableSet
    have h6 := (lintegral_eq_zero_iff' hm).1 h5
    have h7 : ∀ᵐ z ∂(qArea γ x.1).restrict B, False := h6.mono fun z hz => (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' hz
    have h8 := ae_iff.1 h7
    simpa using h8

theorem closeCap_congr {a b : Stage} (h : a.η = b.η) (U : Set ℂ) : Zip.closeCap a U = Zip.closeCap b U := by
  unfold Zip.closeCap Stage.track; rw [h]

/-- The chord after the cut. -/
theorem cut_eta (hx : x.2 ∈ Chords) (s : ℝ≥0) : (Zip.capOf (Zip.cutAt γ x s).2).η = (tail (Zip.capOf x.2) s).η := (cut_cut γ hx s 0).2.1.1

theorem cut_comps (G : Good γ x) (s : ℝ≥0) {U : Set ℂ} (hU : U ∈ comps (Zip.cutAt γ x s).2) :
    U ⊆ IGBlueprint.H ∧ (Zip.capOf x.2).unzip s '' U ∈ comps x.2 ∧ (∃ t, IsComp (IGBlueprint.H \ (tail (Zip.capOf x.2) s).track t) U) ∧
      dcl x.2 ((Zip.capOf x.2).unzip s '' U) = s + dcl (Zip.cutAt γ x s).2 U := by
  have h := G.drv
  unfold comps at hU
  rw [mem_ofPred_eq, cut_eta G.chd] at hU
  have hUH : U ⊆ IGBlueprint.H := (comp_sub hU).trans sdiff_subset
  have h1 := (comp_range h s hUH).1 hU
  obtain ⟨k1, k2⟩ := G.cls _ h1
  have h2 : (Zip.capOf x.2).unzip s '' U ⊆ rest (Zip.capOf x.2) s := by
    rw [← (conf h s).2.image_eq]; exact image_mono hUH
  obtain ⟨U', hU', c1, c2, c3⟩ := (closing_all h h1).2.2 s h2
  have he : U' = U := ((conf h s).2.injOn.image_eq_image_iff hU' hUH).1 c2
  subst he
  obtain ⟨c4, c5⟩ := c3 k2
  refine ⟨hUH, h1, c4, ?_⟩
  unfold dcl
  rw [c5, closeCap_congr (cut_eta G.chd s)]

/-- Every disk which is closed after `s` is a disk of the cut. -/
theorem cut_onto (G : Good γ x) (s : ℝ≥0) {V : Set ℂ} (hV : V ∈ comps x.2) (hs : s < dcl x.2 V) :
    ∃ U ∈ comps (Zip.cutAt γ x s).2, (Zip.capOf x.2).unzip s '' U = V := by
  have h := G.drv
  obtain ⟨k1, k2⟩ := G.cls _ hV
  obtain ⟨U, hU, c1, c2, -⟩ := (closing_all h hV).2.2 s ((lt_closeCap h hV k2 s).2 hs)
  refine ⟨U, ?_, c2⟩
  unfold comps
  rw [mem_ofPred_eq, cut_eta G.chd]; exact c1

theorem cut_open (G : Good γ x) (s : ℝ≥0) {U : Set ℂ} (hU : U ∈ comps (Zip.cutAt γ x s).2) : IsOpen U := by
  obtain ⟨-, -, ⟨t, ht⟩, -⟩ := cut_comps G s hU
  exact open_comp (drives_tail G.drv s) t ht

theorem cut_area (hγ : Zip.Range γ) (G : Good γ x) (s : ℝ≥0) {U : Set ℂ} (hUH : U ⊆ IGBlueprint.H) (hUo : MeasurableSet U) :
    qArea γ (Zip.cutAt γ x s).1 U = qArea γ x.1 ((Zip.capOf x.2).unzip s '' U) := by
  obtain ⟨h0, h2, -⟩ := rng hγ
  exact (S03A4.area_chart ⟨h0, h2⟩ G.area (unzip_conf G.drv s)).2 U hUH hUo

/-- **The cut of a good sample is good.** -/
theorem good_cut (hγ : Zip.Range γ) (G : Good γ x) (s : ℝ≥0) : Good γ (Zip.cutAt γ x s) := by
  obtain ⟨h0, h2, -⟩ := rng hγ
  have hc := unzip_conf G.drv s
  refine ⟨(S03A4.area_chart ⟨h0, h2⟩ G.area hc).1, ?_, (cut_cut γ G.chd s 0).1, fun U hU => ?_⟩
  · refine ⟨fun z => ?_, fun B hB ho hne => ?_⟩
    · by_cases hz : z ∈ IGBlueprint.H
      · rw [cut_area hγ G s (singleton_subset_iff.2 hz) (measurableSet_singleton z), image_singleton]; exact G.diff.1 _
      · exact measure_mono_null (singleton_subset_iff.2 hz) (S03A4.area_chart ⟨h0, h2⟩ G.area hc).1.lim.1
    · rw [cut_area hγ G s hB ho.measurableSet]
      exact G.diff.2 _ ((image_mono hB).trans (mapsTo_iff_image_subset.1 hc.maps)) (S09B2A.conf_open hc hB ho) (hne.image _)
  · obtain ⟨hUH, h1, ⟨t, ht⟩, h3⟩ := cut_comps G s hU
    have hη := cut_eta (γ := γ) G.chd s
    have ht' : IsComp (IGBlueprint.H \ (Zip.capOf (Zip.cutAt γ x s).2).track t) U := by unfold Stage.track; rw [hη]; exact ht
    refine ⟨?_, t, ht'⟩
    have hV : (Zip.capOf x.2).unzip s '' U ⊆ rest (Zip.capOf x.2) s := by
      rw [← (conf G.drv s).2.image_eq]; exact image_mono hUH
    have h4 := (lt_closeCap G.drv h1 (G.cls _ h1).2 s).1 hV
    have h5 : s < s + dcl (Zip.cutAt γ x s).2 U := h3 ▸ h4
    exact pos_of_lt_add_right h5

/-- **The disks of the cut.** -/
theorem dsel_cut (hγ : Zip.Range γ) (G : Good γ x) (s u v : ℝ≥0) (ε : ℝ) :
    (fun U => (Zip.capOf x.2).unzip s '' U) '' dsel γ (Zip.cutAt γ x s) u v ε = dsel γ x (s + u) (s + v) ε ∧
      InjOn (fun U => (Zip.capOf x.2).unzip s '' U) (dsel γ (Zip.cutAt γ x s) u v ε) := by
  constructor
  · ext V
    constructor
    · rintro ⟨U, ⟨h1, h2, h3, h4⟩, rfl⟩
      obtain ⟨c1, c2, -, c4⟩ := cut_comps G s h1
      refine ⟨c2, ?_, ?_, ?_⟩
      · dsimp only; rw [c4]; gcongr
      · dsimp only; rw [c4]; gcongr
      · dsimp only at h4 ⊢
        rwa [← cut_area hγ G s c1 (cut_open G s h1).measurableSet]
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨U, hU, rfl⟩ := cut_onto G s h1 (le_self_add.trans_lt h2)
      obtain ⟨c1, c2, -, c4⟩ := cut_comps G s hU
      rw [c4] at h2 h3
      refine ⟨U, ⟨hU, lt_of_add_lt_add_left h2, le_of_add_le_add_left h3, ?_⟩, rfl⟩
      dsimp only at h4 ⊢
      rwa [cut_area hγ G s c1 (cut_open G s hU).measurableSet]
  · intro U hU U' hU' he
    exact ((conf G.drv s).2.injOn.image_eq_image_iff (cut_comps G s hU.1).1 (cut_comps G s hU'.1).1).1 he

theorem dcnt_cut (hγ : Zip.Range γ) (G : Good γ x) (CA : ℝ) (s u v : ℝ≥0) :
    dcnt γ CA (Zip.cutAt γ x s) u v = dcnt γ CA x (s + u) (s + v) := by
  funext ε
  obtain ⟨h1, h2⟩ := dsel_cut hγ G s u v ε
  have h3 := h2.ncard_image
  rw [h1] at h3
  unfold dcnt ncnt
  exact congrArg (fun n : ℕ => ε ^ qN γ / (2 * CA) * (n : ℝ)) h3.symm

theorem dfin_cut (hγ : Zip.Range γ) (G : Good γ x) (s u v : ℝ≥0) (ε : ℝ) :
    (dsel γ (Zip.cutAt γ x s) u v ε).Finite ↔ (dsel γ x (s + u) (s + v) ε).Finite := by
  obtain ⟨h1, h2⟩ := dsel_cut hγ G s u v ε
  rw [← h1, finite_image_iff h2]

/-- `θ_s x` is the cut with a constant added. -/
theorem theta_eq (ρ : ℂ → ℝ) (s : ℝ≥0) : theta γ ρ s x = addF (Zip.cutAt γ x s) fun _ => -capC γ ρ x s := rfl

theorem good_theta (hγ : Zip.Range γ) (G : Good γ x) (ρ : ℂ → ℝ) (s : ℝ≥0) : Good γ (theta γ ρ s x) :=
  good_add hγ (good_cut hγ G s) continuousOn_const

end MoT.N30
