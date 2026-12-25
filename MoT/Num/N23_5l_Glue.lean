import MoT.Num.N23_5l_Length

/-! # Lemma 23.5, local form: the length is glued over a cover

Nothing random. If the windows `W i` cover `V` and the chord has a length in each of them, then it has a length in `V`, and this length
restricts to the given ones (`IsLengthIn.glue`). On the overlaps the given lengths agree by uniqueness; an arc in `V` is covered by countably
many smaller arcs, each in one window, and the limits on these give the limit on the arc. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

theorem timesIn_inf (A : Curve) (V W : Window) : timesIn A (V ⊓ W) = timesIn A V ∩ timesIn A W := by
  ext t
  constructor
  · rintro ⟨h, z, hz, e⟩; exact ⟨⟨h, z, hz.1, e⟩, h, z, hz.2, e⟩
  · rintro ⟨⟨h, z, hz, e⟩, -, w, hw, e'⟩
    have : z = w := OnePoint.coe_injective (e.trans e'.symm)
    exact ⟨h, z, ⟨hz, this ▸ hw⟩, e⟩

/-- Measures which agree on the overlaps are the restrictions of the glued measure. -/
theorem sum_restrict {T : ℕ → Set ℝ} {ν : ℕ → Measure ℝ} (hT : ∀ i, MeasurableSet (T i)) (h0 : ∀ i, ν i (T i)ᶜ = 0)
    (h : ∀ i j, (ν i).restrict (T i ∩ T j) = (ν j).restrict (T i ∩ T j)) (i : ℕ) :
    (S03A2.glued T ν).restrict (T i) = ν i := by
  have hD : ∀ k, MeasurableSet (disjointed T k) := fun k => MeasurableSet.disjointed hT k
  ext B hB
  have hBV := hB.inter (hT i)
  rw [Measure.restrict_apply hB, S03A2.glued, Measure.sum_apply _ hBV]
  have e : ∀ k, (ν k).restrict (disjointed T k) (B ∩ T i) = ν i (B ∩ T i ∩ disjointed T k) := fun k => by
    rw [Measure.restrict_apply hBV]
    have h2 := congrArg (fun ρ : Measure ℝ => ρ (B ∩ T i ∩ disjointed T k)) (h k i)
    have h3 : B ∩ T i ∩ disjointed T k ⊆ T k ∩ T i := fun x hx => ⟨disjointed_subset T k hx.2, hx.1.2⟩
    simp only [Measure.restrict_apply (hBV.inter (hD k)), inter_eq_left.2 h3] at h2
    exact h2
  simp only [e]
  rw [← measure_iUnion (fun a b hab => ((disjoint_disjointed T) hab).mono inter_subset_right inter_subset_right)
    (fun k => hBV.inter (hD k)), ← inter_iUnion, iUnion_disjointed,
    inter_eq_left.2 (inter_subset_right.trans (subset_iUnion T i))]
  exact Measure.measure_inter_eq_of_ae (h0 i) |> fun h => by rw [inter_comm]; exact h

/-- The image of a measure on an arc, on a smaller arc. -/
theorem map_arc {κ : Measure ℝ} {I J : Set ℝ} {u : ℝ → ℝ} (hJ : MeasurableSet J) (hu : ContinuousOn u J) (hi : InjOn u J) (hIJ : I ⊆ J)
    (hm : MeasurableSet (u '' I)) : ((κ.restrict J).map u).restrict (u '' I) = (κ.restrict I).map u := by
  rw [Measure.restrict_map_of_aemeasurable (hu.aemeasurable hJ) hm, Measure.restrict_restrict' hJ]
  congr 2
  ext x
  exact ⟨fun ⟨⟨y, hy, e⟩, hx⟩ => hi (hIJ hy) hx e ▸ hy, fun hx => ⟨⟨x, hx, rfl⟩, hIJ hx⟩⟩

/-- **Lengths in countably many windows which cover `V` are glued** to the length in `V`. -/
theorem IsLengthIn.glue {γ : ℝ} {A : Curve} (hA : OpenChord A) {V : Window} {k : Fld V} {W : ℕ → Window} (hW : ∀ i, W i ≤ V)
    (hc : points V ⊆ ⋃ i, points (W i)) {ν : ℕ → Measure ℝ} (H : ∀ i, IsLengthIn γ (restrictField (W i) k) A (ν i)) :
    ∃ N, IsLengthIn γ k A N ∧ ∀ i, N.restrict (timesIn A (W i)) = ν i := by
  set T : ℕ → Set ℝ := fun i => timesIn A (W i) with hT
  have hTo : ∀ i, IsOpen (T i) := fun i => isOpen_timesIn A (W i)
  have hcomp : ∀ i j, (ν i).restrict (T i ∩ T j) = (ν j).restrict (T i ∩ T j) := fun i j => by
    have h1 := (H i).restrict hA (inf_le_left : W i ⊓ W j ≤ W i)
    have h2 := (H j).restrict hA (inf_le_right : W i ⊓ W j ≤ W j)
    rw [S03S2.rest_rest inf_le_left (hW i)] at h1
    rw [S03S2.rest_rest inf_le_right (hW j)] at h2
    rw [timesIn_inf] at h1 h2
    exact h1.unique h2
  have hr := sum_restrict (fun i => (hTo i).measurableSet) (fun i => (H i).supp) hcomp
  have hz : ∀ S : Set ℝ, MeasurableSet S → (∀ i, ν i S = 0) → S03A2.glued T ν S = 0 := fun S hS h => by
    rw [S03A2.glued, Measure.sum_apply _ hS, ENNReal.tsum_eq_zero]
    exact fun i => le_antisymm ((Measure.restrict_apply_le _ _).trans (h i).le) zero_le
  have hTV : ∀ i, T i ⊆ timesIn A V := fun i t ht => ⟨ht.1, image_mono (hW i) ht.2⟩
  refine ⟨S03A2.glued T ν, ⟨hz _ (isOpen_timesIn A V).measurableSet.compl fun i =>
    measure_mono_null (compl_subset_compl.2 (hTV i)) (H i).supp, fun i => ?_, fun i F J u hF hJ => ?_⟩, hr⟩
  · refine hz _ (IsOpen.measurableSet ?_).compl fun j => (H j).seen i
    have : Sfc.seen A i = ⋃ p : {p : SphereMap × Set ℝ × (ℝ → ℝ) // Sfc.ShoreChart A i p.1 p.2.1 p.2.2}, p.1.2.2 '' p.1.2.1 := by
      ext t
      simp only [Sfc.seen, mem_iUnion]
      exact ⟨fun ⟨F, J, u, h1, h2⟩ => ⟨⟨(F, J, u), h1⟩, h2⟩, fun ⟨p, hp⟩ => ⟨_, _, _, p.2, hp⟩⟩
    rw [this]; exact isOpen_iUnion fun p => p.2.isOpen_image
  have hflat := (chartWin_flat hA hF hJ).1
  have hJm := hF.isOpen.measurableSet
  set K := chg γ (chartWin F V) (localCoord F) k with hK
  -- each point of the arc has a smaller arc whose times are in one of the windows
  have loc : ∀ x : J, ∃ (n : ℕ) (I : Set ℝ), (x : ℝ) ∈ I ∧ I ⊆ J ∧ u '' I ⊆ T n ∧ Sfc.ShoreChart A i F I u := fun x => by
    obtain ⟨h1, z, hz, e⟩ := hJ (mem_image_of_mem u x.2)
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hc hz)
    exact ⟨n, small_arc hF (hTo n) x.2 ⟨h1, z, hn, e⟩⟩
  choose n I hxI hIJ hIT hFI using loc
  rcases J.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have h1 : QuantumZipper.IsVagueLimitOnR ∅ (edgeSeq γ K) 0 := by
      refine ⟨rfl, fun _ _ _ => by simp, fun f _ _ hf => ?_⟩
      have : f = fun _ => 0 := funext fun x => by
        by_contra h; exact hf (subset_tsupport f h)
      simp [this]
    exact ⟨edge_unique hflat h1 ▸ h1, by simp⟩
  obtain ⟨S, hSc, hSu⟩ := TopologicalSpace.isOpen_iUnion_countable I fun x => (hFI x).isOpen
  have hcov : ∀ x ∈ J, ∃ t ∈ S, x ∈ I t := fun x hx => by
    have : x ∈ ⋃ t ∈ S, I t := hSu ▸ mem_iUnion.2 ⟨⟨x, hx⟩, hxI _⟩
    obtain ⟨t, ht, h⟩ := mem_iUnion₂.1 this; exact ⟨t, ht, h⟩
  obtain ⟨e, he⟩ := hSc.exists_eq_range (by obtain ⟨t, ht, -⟩ := hcov x₀ hx₀; exact ⟨t, ht⟩)
  have hJe : J ⊆ ⋃ j, I (e j) := fun x hx => by
    obtain ⟨t, ht, h⟩ := hcov x hx
    rw [he] at ht; obtain ⟨j, rfl⟩ := ht; exact mem_iUnion.2 ⟨j, h⟩
  have hfj : ∀ j, FlatEdge (chartWin F (W (n (e j)))) (I (e j)) := fun j => (chartWin_flat hA (hFI _) (hIT _)).1
  have hlim := fun j => (H (n (e j))).chart i F (I (e j)) u (hFI _) (hIT _)
  have hfield := fun j => chart_field (γ := γ) hA hF (hW (n (e j))) k
  obtain ⟨κ, hκ⟩ := S03A2.Rep.glue (S03A2.edgeS_fits γ hflat) (S03A2.edge_rep γ K J) (fun j => chartWin_mono F (hW (n (e j))))
    (fun j => S03A2.edgeS_fits γ (hfj j)) hJe (fun j => S03A2.edge_rep γ _ (I (e j))) fun j => (hfield j ▸ (hlim j).1 :)
  have hκ' : QuantumZipper.IsVagueLimitOnR J (edgeSeq γ K) κ := hκ
  have hlen := edge_unique hflat hκ'
  refine ⟨hlen ▸ hκ', ?_⟩
  rw [hlen]
  have hIm : ∀ j, MeasurableSet (u '' I (e j)) := fun j => (hFI _).isOpen_image.measurableSet
  have hU : u '' J = ⋃ j, u '' I (e j) := by
    rw [← image_iUnion]; exact congrArg _ (subset_antisymm hJe (iUnion_subset fun j => hIJ _))
  have h1 := map_arc (κ := κ) hJm hF.cont hF.injOn subset_rfl hF.isOpen_image.measurableSet
  rw [← h1, hU, Measure.restrict_iUnion_congr]
  intro j
  rw [map_arc hJm hF.cont hF.injOn (hIJ _) (hIm j), ← Measure.restrict_restrict_of_subset (hIT (e j)), hr, (hlim j).2]
  have h2 := edge_down (chartWin_mono F (hW (n (e j)))) (hfj j) (hIJ (e j)) hκ'
  rw [← hfield j] at h2
  rw [edge_unique (hfj j) h2, Measure.restrict_restrict (hFI _).isOpen.measurableSet, inter_self]

end MoT.N23.Local
