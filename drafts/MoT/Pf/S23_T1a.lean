/- Borel sets of holomorphic maps of an open set of the plane, taken in `C(Ω, ℂ)`: the holomorphic
maps are closed, the injective ones Borel, and for injective holomorphic maps "the image is the
component of the point `Φ w₀` in the interior of `K y`" is Borel in `(y, Φ)`. -/
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import QuantumZipper.Proofs.Complex.BasicsUnivalent

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace

namespace MoT.Pf.S23_T1

/-- The set of the pairs `(z, x)` of a closed set, `z` in a compact set, projects to a closed
set. -/
theorem isClosed_exists_mem {Z X : Type*} [TopologicalSpace Z] [TopologicalSpace X] {L : Set Z}
    (hL : IsCompact L) {S : Set (Z × X)} (hS : IsClosed S) : IsClosed {x | ∃ z ∈ L, (z, x) ∈ S} := by
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL
  have : {x | ∃ z ∈ L, (z, x) ∈ S} = Prod.snd '' ((Prod.map (Subtype.val : L → Z) id) ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨z, hz, h⟩; exact ⟨(⟨z, hz⟩, x), h, rfl⟩
    · rintro ⟨⟨z, x'⟩, h, rfl⟩; exact ⟨z, z.2, h⟩
  rw [this]
  exact isClosedMap_snd_of_compactSpace _ (hS.preimage (continuous_subtype_val.prodMap continuous_id))

variable {Ω : Set ℂ}

/-- A map of `Ω`, read on the plane. -/
def ext (Φ : C(Ω, ℂ)) : ℂ → ℂ :=
  open Classical in fun w => if h : w ∈ Ω then Φ ⟨w, h⟩ else 0

theorem ext_coe (Φ : C(Ω, ℂ)) (w : Ω) : ext Φ w = Φ w := by
  simp only [ext, dite_eq_left w.2, Subtype.coe_eta]

theorem image_ext (Φ : C(Ω, ℂ)) : ext Φ '' Ω = range Φ := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩; exact ⟨⟨w, hw⟩, (ext_coe Φ ⟨w, hw⟩).symm⟩
  · rintro ⟨w, rfl⟩; exact ⟨w, w.2, ext_coe Φ w⟩

theorem injOn_ext_iff (Φ : C(Ω, ℂ)) : InjOn (ext Φ) Ω ↔ Function.Injective Φ := by
  constructor
  · intro h v w hvw
    exact Subtype.ext (h v.2 w.2 (by rwa [ext_coe, ext_coe]))
  · intro h v hv w hw hvw
    rw [ext_coe Φ ⟨v, hv⟩, ext_coe Φ ⟨w, hw⟩] at hvw
    exact congrArg Subtype.val (h hvw)

/-- The map of `Ω` given by a map of the plane which is continuous on `Ω`. -/
def res (φ : ℂ → ℂ) (h : ContinuousOn φ Ω) : C(Ω, ℂ) := ⟨Ω.domRestrict φ, h.domRestrict⟩

theorem eqOn_ext_res {φ : ℂ → ℂ} (h : ContinuousOn φ Ω) : EqOn (ext (res φ h)) φ Ω :=
  fun w hw => ext_coe (res φ h) ⟨w, hw⟩

/-- The holomorphic maps are closed. -/
theorem isClosed_differentiable (hΩ : IsOpen Ω) :
    IsClosed {Φ : C(Ω, ℂ) | DifferentiableOn ℂ (ext Φ) Ω} := by
  have := hΩ.locallyCompactSpace
  refine IsSeqClosed.isClosed fun Φ Ψ hΦ hlim => ?_
  have hu : TendstoLocallyUniformlyOn (fun n => ext (Φ n)) (ext Ψ) atTop Ω := by
    refine (tendstoLocallyUniformlyOn_iff_forall_isCompact hΩ).2 fun L hLΩ hL => ?_
    have hL' : IsCompact (Subtype.val ⁻¹' L : Set Ω) := by
      rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 hLΩ]; exact hL
    have h := ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hlim _ hL'
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    refine fun ε hε => (h ε hε).mono fun n hn w hw => ?_
    rw [ext_coe (Ψ) ⟨w, hLΩ hw⟩, ext_coe (Φ n) ⟨w, hLΩ hw⟩]
    exact hn ⟨w, hLΩ hw⟩ hw
  exact hu.differentiableOn (Eventually.of_forall hΦ) hΩ

/-- Injective holomorphic maps are open. -/
theorem isOpenMap_of_differentiable (hΩ : IsOpen Ω) {Φ : C(Ω, ℂ)}
    (hd : DifferentiableOn ℂ (ext Φ) Ω) (hi : Function.Injective Φ) : IsOpenMap Φ := by
  intro s hs
  have hs' : IsOpen (Subtype.val '' s) := hΩ.isOpenMap_subtype_val s hs
  have hsub : Subtype.val '' s ⊆ Ω := Subtype.coe_image_subset Ω s
  have heq : ext Φ '' (Subtype.val '' s) = Φ '' s := by
    rw [image_image]; exact image_congr fun w _ => ext_coe Φ w
  rw [← heq]
  exact (QuantumZipper.CA.univalentOPH hs' (hd.mono hsub)
    (((injOn_ext_iff Φ).2 hi).mono hsub)).open_target

/-- The image of an open set is the component of `x` in the interior of `K`, told by disks. -/
theorem eq_component_iff {V K : Set ℂ} (hVo : IsOpen V) (hVc : IsPreconnected V) {x : ℂ}
    (hx : x ∈ V) :
    V = connectedComponentIn (interior K) x ↔ V ⊆ K ∧ ∀ (n : ℕ) (r : ℚ), 0 < r →
      closedBall (denseSeq ℂ n) (2 * r) ⊆ K → (ball (denseSeq ℂ n) r ∩ V).Nonempty →
        closedBall (denseSeq ℂ n) r ⊆ V := by
  have hball : ∀ (c : ℂ) (r : ℝ), 0 < r → closedBall c (2 * r) ⊆ K →
      closedBall c r ⊆ interior K := fun c r hr h =>
    (closedBall_subset_ball (by linarith)).trans
      (interior_maximal (ball_subset_closedBall.trans h) isOpen_ball)
  constructor
  · intro h
    refine ⟨h ▸ (connectedComponentIn_subset _ _).trans interior_subset, fun n r hr hK hne => ?_⟩
    have hr' : (0 : ℝ) < r := Rat.cast_pos.2 hr
    have hsub := hball _ _ hr' hK
    obtain ⟨z, hz, hzV⟩ := hne
    have hxK : x ∈ interior K := connectedComponentIn_subset _ _ (h ▸ hx)
    have h1 : closedBall (denseSeq ℂ n) (r : ℝ) ⊆ connectedComponentIn (interior K) z :=
      (convex_closedBall _ _).isPreconnected.subset_connectedComponentIn
        (ball_subset_closedBall hz) hsub
    rw [h] at hzV ⊢
    rwa [connectedComponentIn_eq hzV]
  · rintro ⟨hVK, h⟩
    have hVW : V ⊆ interior K := interior_maximal hVK hVo
    have hxW := hVW hx
    have h1 : V ⊆ connectedComponentIn (interior K) x := hVc.subset_connectedComponentIn hx hVW
    refine Subset.antisymm h1
      (isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hVo
        ⟨x, mem_connectedComponentIn hxW, hx⟩ ?_)
    rintro z ⟨hzcl, hzU⟩
    have hzW := connectedComponentIn_subset _ _ hzU
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 isOpen_interior z hzW
    obtain ⟨r, hr, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by positivity)
    have hr0 : 0 < r := Rat.cast_pos.1 hr
    obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_dist_lt z hr
    have hzb : z ∈ ball (denseSeq ℂ n) (r : ℝ) := hn
    have hK : closedBall (denseSeq ℂ n) (2 * r) ⊆ K := by
      refine (Subset.trans (fun w hw => ?_) hεW).trans interior_subset
      rw [mem_ball]
      calc dist w z ≤ dist w (denseSeq ℂ n) + dist (denseSeq ℂ n) z := dist_triangle _ _ _
        _ < ε := by rw [dist_comm (denseSeq ℂ n)]; rw [mem_closedBall] at hw; linarith
    have hne : (ball (denseSeq ℂ n) (r : ℝ) ∩ V).Nonempty :=
      mem_closure_iff.1 hzcl _ isOpen_ball hzb
    exact h n r hr0 hK hne (ball_subset_closedBall hzb)

/-- A closed disk lies in the image of an open map if it lies in the image of one of the compact
sets of an exhaustion. -/
theorem subset_range_iff [LocallyCompactSpace Ω] (E : CompactExhaustion Ω) {Φ : C(Ω, ℂ)}
    (hΦ : IsOpenMap Φ) {L : Set ℂ} (hL : IsCompact L) :
    L ⊆ range Φ ↔ ∃ m, L ⊆ Φ '' E m := by
  refine ⟨fun h => ?_, fun ⟨m, hm⟩ => hm.trans (image_subset_range _ _)⟩
  have hcov : L ⊆ ⋃ m, Φ '' interior (E m) := fun z hz => by
    obtain ⟨w, rfl⟩ := h hz
    obtain ⟨m, hm⟩ := E.exists_mem w
    exact mem_iUnion.2 ⟨m + 1, mem_image_of_mem _ (E.subset_interior_succ m hm)⟩
  have hdir : Directed (· ⊆ ·) fun m => Φ '' interior (E m) :=
    Monotone.directed_le fun m n hmn => image_mono (interior_mono (E.subset hmn))
  obtain ⟨m, hm⟩ := hL.elim_directed_cover _ (fun m => hΦ _ isOpen_interior) hcov hdir
  exact ⟨m, hm.trans (image_mono interior_subset)⟩

/-- The set of `(y, Φ)` with `Φ` holomorphic, injective, with image the component of `Φ w₀` in the
interior of `K y`, is Borel. -/
theorem measurableSet_component {Y : Type*} [MeasurableSpace Y] (hΩ : IsOpen Ω)
    (hΩc : IsPreconnected Ω) (w₀ : Ω) [MeasurableSpace C(Ω, ℂ)] [BorelSpace C(Ω, ℂ)]
    (K : Y → Set ℂ) (h1 : MeasurableSet {p : Y × C(Ω, ℂ) | range p.2 ⊆ K p.1})
    (h2 : ∀ (c : ℂ) (r : ℝ), MeasurableSet {y | closedBall c r ⊆ K y}) :
    MeasurableSet {p : Y × C(Ω, ℂ) | DifferentiableOn ℂ (ext p.2) Ω ∧ Function.Injective p.2 ∧
      range p.2 = connectedComponentIn (interior (K p.1)) (p.2 w₀)} := by
  have := hΩ.locallyCompactSpace
  let E : CompactExhaustion Ω := CompactExhaustion.choice Ω
  have hD : MeasurableSet {Φ : C(Ω, ℂ) | DifferentiableOn ℂ (ext Φ) Ω} :=
    (isClosed_differentiable hΩ).measurableSet
  -- injective maps
  have hI : MeasurableSet {Φ : C(Ω, ℂ) | Function.Injective Φ} := by
    have hcl : ∀ n : ℕ, IsClosed {Φ : C(Ω, ℂ) | ∃ q ∈ (E n ×ˢ E n) ∩
        {q : Ω × Ω | 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2}, Φ q.1 = Φ q.2} := fun n => by
      refine isClosed_exists_mem (S := {p : (Ω × Ω) × C(Ω, ℂ) | p.2 p.1.1 = p.2 p.1.2})
        (((E.isCompact n).prod (E.isCompact n)).inter_right
          (isClosed_le continuous_const continuous_dist)) (isClosed_eq ?_ ?_)
      · exact continuous_eval.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))
      · exact continuous_eval.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
    have : {Φ : C(Ω, ℂ) | Function.Injective Φ} = (⋃ n : ℕ, {Φ : C(Ω, ℂ) | ∃ q ∈ (E n ×ˢ E n) ∩
        {q : Ω × Ω | 1 / ((n : ℝ) + 1) ≤ dist q.1 q.2}, Φ q.1 = Φ q.2})ᶜ := by
      ext Φ
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      constructor
      · rintro h n ⟨⟨v, w⟩, ⟨-, hd⟩, hvw⟩
        have h0 : dist v w = 0 := by
          have e : v = w := h hvw
          rw [e, dist_self]
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        exact absurd (lt_of_lt_of_le this hd) (by simp only [h0, lt_irrefl, not_false_eq_true])
      · intro h v w hvw
        by_contra hne
        obtain ⟨n₁, hn₁⟩ := E.exists_mem v
        obtain ⟨n₂, hn₂⟩ := E.exists_mem w
        obtain ⟨n₃, hn₃⟩ := exists_nat_one_div_lt (dist_pos.2 hne)
        set n := max (max n₁ n₂) n₃ with hn
        refine h n ⟨(v, w), ⟨⟨E.subset (le_trans (le_max_left _ _) (le_max_left _ _)) hn₁,
          E.subset (le_trans (le_max_right _ _) (le_max_left _ _)) hn₂⟩, ?_⟩, hvw⟩
        refine le_trans ?_ hn₃.le
        exact Nat.one_div_le_one_div (le_max_right _ _)
    rw [this]
    exact (MeasurableSet.iUnion fun n => (hcl n).measurableSet).compl
  -- the disks
  have hmeet : ∀ (c : ℂ) (r : ℝ), MeasurableSet {Φ : C(Ω, ℂ) | (ball c r ∩ range Φ).Nonempty} := by
    intro c r
    have : {Φ : C(Ω, ℂ) | (ball c r ∩ range Φ).Nonempty} = ⋃ w : Ω, {Φ | Φ w ∈ ball c r} := by
      ext Φ
      simp only [mem_iUnion]
      constructor
      · rintro ⟨z, hz, w, rfl⟩; exact ⟨w, hz⟩
      · rintro ⟨w, hw⟩; exact ⟨Φ w, hw, mem_range_self w⟩
    rw [this]
    exact (isOpen_iUnion fun w =>
      isOpen_ball.preimage (continuous_eval_const w)).measurableSet
  have hcov : ∀ (c : ℂ) (r : ℝ) (m : ℕ),
      MeasurableSet {Φ : C(Ω, ℂ) | closedBall c r ⊆ Φ '' E m} := by
    intro c r m
    have : {Φ : C(Ω, ℂ) | closedBall c r ⊆ Φ '' E m}
        = ⋂ z ∈ closedBall c r, {Φ | ∃ w ∈ E m, Φ w = z} := by
      ext Φ; simp only [mem_iInter]; rfl
    rw [this]
    refine (isClosed_biInter fun z _ => ?_).measurableSet
    exact isClosed_exists_mem (S := {p : Ω × C(Ω, ℂ) | p.2 p.1 = z}) (E.isCompact m)
      (isClosed_eq (continuous_eval.comp (continuous_snd.prodMk continuous_fst)) continuous_const)
  have key : {p : Y × C(Ω, ℂ) | DifferentiableOn ℂ (ext p.2) Ω ∧ Function.Injective p.2 ∧
      range p.2 = connectedComponentIn (interior (K p.1)) (p.2 w₀)} =
      {p | DifferentiableOn ℂ (ext p.2) Ω} ∩ {p | Function.Injective p.2} ∩
      ({p | range p.2 ⊆ K p.1} ∩ ⋂ (n : ℕ) (r : ℚ) (_ : 0 < r),
        ({p : Y × C(Ω, ℂ) | closedBall (denseSeq ℂ n) (2 * r) ⊆ K p.1}ᶜ ∪
          {p | (ball (denseSeq ℂ n) r ∩ range p.2).Nonempty}ᶜ ∪
            ⋃ m, {p | closedBall (denseSeq ℂ n) r ⊆ p.2 '' E m})) := by
    ext ⟨y, Φ⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_union, mem_compl_iff, mem_iUnion,
      and_assoc]
    refine and_congr_right fun hd => and_congr_right fun hi => ?_
    have ho := isOpenMap_of_differentiable hΩ hd hi
    have : PreconnectedSpace Ω := isPreconnected_iff_preconnectedSpace.1 hΩc
    rw [eq_component_iff (K := K y) ho.isOpen_range (isPreconnected_range Φ.continuous)
      (mem_range_self w₀)]
    refine and_congr_right fun _ => forall_congr' fun n => forall_congr' fun r =>
      forall_congr' fun _ => ?_
    rw [subset_range_iff E ho (isCompact_closedBall _ _)]
    tauto
  rw [key]
  refine ((hD.preimage measurable_snd).inter (hI.preimage measurable_snd)).inter
    (h1.inter (MeasurableSet.iInter fun n => MeasurableSet.iInter fun r =>
      MeasurableSet.iInter fun _ => ?_))
  exact (((h2 _ _).preimage measurable_fst).compl.union
    ((hmeet _ _).preimage measurable_snd).compl).union
      (MeasurableSet.iUnion fun m => (hcov _ _ m).preimage measurable_snd)

end MoT.Pf.S23_T1
