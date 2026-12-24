import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N72_7FinAcs
import MoT.S26DAJ
import MoT.S25FL10A
import MoT.S25JC
import MoT.S25FL4A

/-!
# 26.D, part D: composition of charts, and the plane component of a block
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sfc MoT.Sec25Comp MoT.Sk25 IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe medianChart IsHalfArea IsBalanced)

/-- A point which is not the pole is the point of its value. -/
theorem pt_val {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

/-- Two closed charts, one after the other. -/
theorem ext_comp {f g : SphereMap} {U V : Region} (hf : Extended f half U) (hU : pole ∉ U) (hg : Extended g half V) (hV : V ⊆ half) :
    Extended (f ∘ g) half (f '' V) := by
  have ho : IsOpen (f '' V) := (S25FL4.plane_open hf hU hV hg.1.2.1.1).2
  have hfc : ContinuousOn f V := hf.1.2.2.2.1.mono hV
  have hm : MapsTo g half V := hg.1.2.2.1.mapsTo
  have hnp : ∀ x ∈ half, x ≠ pole := fun x hx h => N17_2Comp.pole_not_mem_half (h ▸ hx)
  refine ⟨⟨hg.1.1, ⟨ho, hg.1.2.1.2.image f hfc⟩, ((hf.1.2.2.1.injOn.mono hV).bijOn_image).comp hg.1.2.2.1,
    hfc.comp hg.1.2.2.2.1 hm, fun z hz hne => ?_⟩, ?_⟩
  · have hgz : g (pt z) ∈ half := hV (hm hz)
    have e : ∀ w, pt w ∈ half → pt (localCoord g w) = g (pt w) := fun w hw => pt_val (hnp _ (hV (hm hw)))
    have h1 : DifferentiableAt ℂ (localCoord g) z := hg.1.2.2.2.2 z hz (hnp _ hgz)
    have h2 : DifferentiableAt ℂ (localCoord f) (localCoord g z) :=
      hf.1.2.2.2.2 _ (by rw [e z hz]; exact hgz) (by rw [e z hz]; exact hne)
    refine (h2.comp z h1).congr_of_eventuallyEq ?_
    have hop : IsOpen (pt ⁻¹' half) := hg.1.1.1.preimage OnePoint.continuous_coe
    filter_upwards [hop.mem_nhds hz] with w hw
    show value (f (g (pt w))) = value (f (pt (localCoord g w)))
    rw [e w hw]
  · refine hf.2.comp hg.2 fun x hx => closure_mono hV ?_
    have h := (hg.2 x hx |>.mono subset_closure).mem_closure_image hx
    rwa [hg.1.2.2.1.image_eq] at h

/-- The closed chart is onto the closure. -/
theorem image_closure {g : SphereMap} {V : Region} (hg : Extended g half V) : g '' closure half = closure V := by
  refine Subset.antisymm ?_ (closure_minimal ?_ (isClosed_closure.isCompact.image_of_continuousOn hg.2).isClosed)
  · rintro _ ⟨x, hx, rfl⟩
    have h := (hg.2 x hx |>.mono subset_closure).mem_closure_image hx
    rwa [hg.1.2.2.1.image_eq] at h
  · rw [← hg.1.2.2.1.image_eq]; exact image_mono subset_closure

/-- The affine map `z ↦ a z + t` as a closed chart of the half-plane. -/
theorem aff_ext {a : ℝ} (t : ℝ) (ha : 0 < a) (hh : IsRegion half) :
    Extended (atInfinity (chart a t)) half half ∧ Function.Injective (atInfinity (chart a t)) := by
  have hi : Function.Injective (atInfinity (chart a t)) := by
    refine Function.LeftInverse.injective (g := atInfinity (chart a⁻¹ (-t / a))) fun x => ?_
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => exact congrArg pt (chart_inv t ha z).2
  have hc : Continuous (atInfinity (chart a t)) := by
    have e : atInfinity (chart a t) = IGBlueprint.translate (t : ℂ) ∘ dilation a := by
      funext x; induction x using OnePoint.rec <;> rfl
    rw [e]; exact (N5_2.continuous_translate _).comp (N17_2Rev.continuous_dilation ha)
  refine ⟨⟨⟨hh, hh, ⟨?_, hi.injOn, ?_⟩, hc.continuousOn, fun z _ _ => ?_⟩, hc.continuousOn⟩, hi⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, (conf_chart t ha).maps hz, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨pt (chart a⁻¹ (-t / a) z), ⟨_, (conf_chart _ (inv_pos.2 ha)).maps hz, rfl⟩, congrArg pt (chart_inv t ha z).1⟩
  · show DifferentiableAt ℂ (chart a t) z
    unfold chart; fun_prop

variable {γ : ℝ} {h : PlaneField} {η : Contour} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph} {V : Region}

/-- **The component is the interior of the image of its block.** -/
theorem region_eq (hη : ContourFacts η) (hb : BeadPath γ h η 0 D p F o e β) (hV : V ∈ (inChord p).faces) (hB : Sec25Comp.IsBlock β V)
    (hO : IsOpen (F '' V)) (hfr : ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (0 + u)) = y) :
    onSphere (win (η.interval (fillStart β V) (fillEnd β V))) = F '' V := by
  have hs : V ⊆ half := by obtain ⟨z, -, rfl⟩ := hV; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hi := S25FL10.fill_inside hb hV hB.lt
  have hlift : ∀ u ∈ Icc (fillStart β V) (fillEnd β V), F (β u) = pt (η.η u) := fun u hu => by
    have := hb.lift u ⟨hi.1.trans hu.1, hu.2.trans hi.2⟩
    rwa [zero_add] at this
  have hsub : ∀ w, pt w ∈ F '' V → w ∈ η.interval (fillStart β V) (fillEnd β V) := by
    rintro w ⟨y, hy, e⟩
    obtain ⟨u, hu, rfl⟩ : y ∈ β '' Icc _ _ := hB.image ▸ subset_closure hy
    exact ⟨u, hu, OnePoint.coe_injective ((hlift u hu).symm.trans e)⟩
  have hD := S25J.pole_notMem hb
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    by_contra hn
    have hwI : w ∈ η.interval (fillStart β V) (fillEnd β V) := interior_subset hw
    obtain ⟨u, hu, rfl⟩ := hwI
    have h1 : pt (η.η u) ∈ closure (F '' V) := by
      have h2 : β u ∈ closure V := hB.image ▸ mem_image_of_mem β hu
      have h3 := ((hb.chart.1.2.mono (closure_mono hs)) (β u) h2 |>.mono subset_closure).mem_closure_image h2
      rwa [hlift u hu] at h3
    obtain ⟨v, hv, hvw⟩ := hfr (pt (η.η u)) (by rw [hO.frontier_eq]; exact ⟨h1, hn⟩)
    rw [zero_add] at hvw
    have h4 : η.η u ∈ future η (fillEnd β V) := ⟨v, hv, OnePoint.coe_injective hvw⟩
    rw [hη.future_regular] at h4
    have h5 : η.η u ∈ interior (past η (fillEnd β V)) := interior_mono (image_mono fun s hs => hs.2) hw
    obtain ⟨y, hy1, hy2⟩ := mem_closure_iff.1 h4 _ isOpen_interior h5
    exact disjoint_left.1 (hη.disjoint _) hy1 hy2
  · rintro y ⟨x, hx, rfl⟩
    have hne : F x ≠ pole := fun hp => hD (hp ▸ hb.chart.1.1.2.2.1.mapsTo (hs hx))
    refine ⟨value (F x), ?_, pt_val hne⟩
    refine mem_interior.2 ⟨pt ⁻¹' (F '' V), fun w hw => hsub w hw, hO.preimage OnePoint.continuous_coe, ?_⟩
    show pt (value (F x)) ∈ F '' V
    rw [pt_val hne]; exact mem_image_of_mem F hx

/-- Lebesgue measure of a set of times after `a`. -/
theorem leb_eq (a b : ℝ≥0) {T : Set ℝ} (hT : MeasurableSet T) {S : Set ℝ≥0}
    (hS : ∀ u : ℝ≥0, u ∈ S ↔ (u : ℝ) ≤ b - a ∧ (a + u : ℝ) ∈ T) : Lev.leb S = volume (Icc (a : ℝ) b ∩ T) := by
  have hSm : MeasurableSet S := by
    have e : S = {u : ℝ≥0 | (u : ℝ) ≤ b - a} ∩ (fun u : ℝ≥0 => (a + u : ℝ)) ⁻¹' T := by ext u; exact hS u
    rw [e]
    exact (measurableSet_le measurable_coe_nnreal_real measurable_const).inter
      ((measurable_const.add measurable_coe_nnreal_real) hT)
  unfold Lev.leb
  rw [Measure.map_apply measurable_real_toNNReal hSm, Measure.restrict_apply (measurable_real_toNNReal hSm),
    ← measure_preimage_add (volume : Measure ℝ) (a : ℝ) (Icc (a : ℝ) b ∩ T)]
  congr 1
  ext s
  simp only [mem_inter_iff, mem_preimage, hS, mem_Ici, mem_Icc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [Real.coe_toNNReal s h3] at h1 h2
    exact ⟨⟨by linarith, by linarith⟩, h2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    have h4 : 0 ≤ s := by linarith
    rw [Real.coe_toNNReal s h4]
    exact ⟨⟨by linarith, h3⟩, h4⟩

end MoT.S26DA
