import MoT.Sec25Fl2
import MoT.SfcCone
import MoT.SfcCurve
import MoT.Pf.S25_Fl2a

/-! # 25.Fl2: the chord and its insertions in the beads

`K` with `narrow K`, `J = (criticalPair K).field K`, the chord `Γ = graphPath K (criticalPair K) g`.

* A boundary list `e` with `e 0 = pole`: the tree of the branches to `e` is the list of the parts of `Γ` up to the points `e i`,
  and its entry `0` is `Γ`. So conditioning on `Γ` is conditioning on the tree, and `n51_1` gives (iv).
* (i) to (iii) are `25.Fl1` and `25.comp`.
* The statement on the wedge is `19.N19.2` and the change of variables `(pairedFill K g).rev.map exchange`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Pf.S25_Fl2

open MoT MoT.Sfc MoT.Sec25Comp
open MoT.Sec25Fl2 (outwardFill Separated)
open IGBlueprint.Lib.N49_4Fin (Chd chd_ae through_pole)
open IGBlueprint.Lib.N36_2Fin (Past)

local notation "I" => unitInterval

private instance : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = Side.left)) fun a b h => by
    cases a <;> cases b <;> simp_all

/-! ## The boundary list -/

theorem exists_list : ∃ e : BoundaryList, e.good ∧ e 0 = pole := by
  set e : BoundaryList := fun n => Nat.casesOn n pole fun m => pt ((TopologicalSpace.denseSeq ℝ m : ℝ) : ℂ) with he
  have hpole : pole ∈ frontier half := IGBlueprint.Lib.N17_2Far.pole_mem_frontier
  have hreal : ∀ r : ℝ, pt (r : ℂ) ∈ frontier half := fun r => by
    have h := IGBlueprint.Lib.N17_2Far.isOpen_half
    rw [h.frontier_eq]
    refine ⟨?_, ?_⟩
    · have hc : Continuous fun t : ℝ => pt ((r : ℂ) + (t : ℂ) * Complex.I) :=
        OnePoint.continuous_coe.comp (by fun_prop)
      have h0 : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact self_mem_Ici
      have := map_mem_closure hc h0 (t := half) fun t ht => ⟨(r : ℂ) + (t : ℂ) * Complex.I, by
        change 0 < ((r : ℂ) + (t : ℂ) * Complex.I).im
        simpa using ht, rfl⟩
      simpa using this
    · rintro ⟨u, hu, e'⟩
      have e'' : u = (r : ℂ) := OnePoint.coe_injective e'
      rw [e''] at hu
      change 0 < (r : ℂ).im at hu
      simp at hu
  have hsub : range e ⊆ frontier half := by
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => exact hpole
    | succ m => exact hreal _
  refine ⟨e, ⟨hsub, ⟨0, rfl⟩, fun p hp => ?_⟩, rfl⟩
  rcases IGBlueprint.Lib.N17_2Far.frontier_half_cases hp with rfl | ⟨r, rfl⟩
  · exact subset_closure ⟨0, rfl⟩
  · have hc : Continuous fun t : ℝ => pt (t : ℂ) := OnePoint.continuous_coe.comp Complex.continuous_ofReal
    have := map_mem_closure hc (TopologicalSpace.denseRange_denseSeq ℝ r) (t := range e) (by
      rintro _ ⟨m, rfl⟩
      exact ⟨m + 1, rfl⟩)
    exact this

/-! ## The tree of the branches and the chord -/

/-- The branches to the points of `e`, read from the chord. -/
def branches (e : BoundaryList) (c : Curve) : BoundaryTree := fun i => c.through {e i}

theorem measurable_branches (e : BoundaryList) : Measurable (branches e) :=
  measurable_pi_iff.2 fun _ => IGBlueprint.Lib.N2_9.measurable_through isClosed_singleton

theorem isClosed_trace (c : Curve) : IsClosed c.trace :=
  (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run c)).isClosed

theorem trace_through_subset (c : Curve) {v : Sph} (hv : v ∈ c.trace) : (c.through {v}).trace ⊆ c.trace := by
  obtain ⟨t, ht, htv⟩ := hv
  have hs : c.firstTime {v} ∈ I :=
    ⟨IGBlueprint.Lib.N16_1Fin.le_firstTime ⟨le_rfl, zero_le_one⟩ fun s hs _ => hs.1,
      (IGBlueprint.Lib.N16_1Fin.firstTime_le ht htv).trans ht.2⟩
  unfold Curve.through
  rw [IGBlueprint.Lib.N51_1Fin.Tre.trace_past c hs]
  exact image_mono (Icc_subset_Icc le_rfl hs.2)

theorem skeleton_eq {e : BoundaryList} (he : e.good) (h0 : e 0 = pole) {c : Curve} (hc : Chd c) :
    (branches e c).skeleton = c.trace := by
  have h00 : branches e c 0 = c := by
    change c.through {e 0} = c
    rw [h0]; exact through_pole hc.runs.1
  have h : frontier half ∪ ⋃ i, (branches e c i).trace = c.trace := by
    refine Subset.antisymm (union_subset hc.bd (iUnion_subset fun i => ?_)) (Subset.trans ?_ subset_union_right)
    · exact trace_through_subset c (hc.bd (he.1 (mem_range_self i)))
    · refine subset_trans ?_ (subset_iUnion _ 0)
      rw [h00]
  unfold BoundaryTree.skeleton
  rw [h, (isClosed_trace c).closure_eq]

theorem face_eq {e : BoundaryList} (he : e.good) (h0 : e 0 = pole) {c : Curve} (hc : Chd c) {z : ℂ} (hz : pt z ∈ half) :
    (branches e c).face z = connectedComponentIn (half \ c.trace) (pt z) := by
  have ho : IsOpen half := IGBlueprint.Lib.N17_2Far.isOpen_half
  unfold BoundaryTree.face
  rw [skeleton_eq he h0 hc]
  by_cases hp : pt z ∈ c.trace
  · rw [connectedComponentIn_eq_empty (show pt z ∉ c.traceᶜ from fun h => h hp),
      connectedComponentIn_eq_empty (show pt z ∉ half \ c.trace from fun h => h.2 hp), empty_inter]
  have hsub : connectedComponentIn c.traceᶜ (pt z) ⊆ half := by
    refine isPreconnected_connectedComponentIn.subset_left_of_subset_union ho
      (isClosed_closure (s := half)).isOpen_compl (disjoint_compl_right_iff_subset.2 subset_closure) ?_ ⟨pt z, mem_connectedComponentIn hp, hz⟩
    intro x hx
    have hxT : x ∉ c.trace := connectedComponentIn_subset _ _ hx
    by_cases hxh : x ∈ half
    · exact Or.inl hxh
    refine Or.inr fun hcl => hxT (hc.bd ?_)
    rw [ho.frontier_eq]; exact ⟨hcl, hxh⟩
  rw [inter_eq_left.2 hsub]
  refine Subset.antisymm ?_ (connectedComponentIn_mono _ fun x hx => hx.2)
  exact isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn hp)
    fun x hx => ⟨hsub hx, connectedComponentIn_subset _ _ hx⟩

/-! ## Change of the conditioning -/

/-- Null sets of `J` are null for almost every conditional law. -/
theorem null_fibre {Ω X Y : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y] {P : Measure Ω}
    {F : Ω → X} {G : Ω → Y} {κ : X → Measure Y} (h : Given P F G κ) {A : Set X} (hA : MeasurableSet A)
    {B : Set Y} (hB : MeasurableSet B) (h0 : P {ω | F ω ∈ A ∧ G ω ∈ B} = 0) :
    ∀ᵐ x ∂P.map F, x ∈ A → κ x B = 0 := by
  obtain ⟨hF, -, hκ, -, heq⟩ := h
  rw [heq A B hA hB] at h0
  have hm : AEMeasurable (fun x => κ x B) (P.map F) := (Measure.measurable_coe hB).comp_aemeasurable hκ
  have h1 : ∫⁻ x in A, κ x B ∂P.map F = 0 := by
    rw [Measure.restrict_map_of_aemeasurable hF hA, lintegral_map' (by rw [← Measure.restrict_map_of_aemeasurable hF hA]; exact hm.restrict) hF.restrict]; exact h0
  rw [lintegral_eq_zero_iff' hm.restrict] at h1
  exact (ae_restrict_iff' hA).1 h1

/-- A conditional law given `B` is one given `Γ`, when each of `B` and `Γ` is a function of the other. -/
theorem given_change {Ω X X' Y Z : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace X']
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure Ω} {B : Ω → X} {G : Ω → Y} {κ : X → Measure Y}
    (h : Given P B G κ) {Γ : Ω → X'} (hΓ : AEMeasurable Γ P) {ρ : X → X'} {τ : X' → X} (hρ : Measurable ρ)
    (hτ : Measurable τ) (h1 : ∀ᵐ ω ∂P, ρ (B ω) = Γ ω) (h2 : ∀ᵐ ω ∂P, τ (Γ ω) = B ω)
    {T : Y → Z} (hT : Measurable T) {U : Ω → Z} (hU : ∀ᵐ ω ∂P, T (G ω) = U ω) :
    Given P Γ U (fun c => (κ (τ c)).map T) ∧ P.map B = (P.map Γ).map τ := by
  obtain ⟨hB, hG, hκ, hpr, heq⟩ := h
  have hmap : P.map B = (P.map Γ).map τ := by
    rw [AEMeasurable.map_map_of_aemeasurable hτ.aemeasurable hΓ]
    exact Measure.map_congr (h2.mono fun ω e => e.symm)
  rw [hmap] at hκ hpr
  have hκ' : AEMeasurable (fun c => κ (τ c)) (P.map Γ) := hκ.comp_measurable hτ
  refine ⟨⟨hΓ, (hT.comp_aemeasurable hG).congr hU,
    (Measure.measurable_map T hT).comp_aemeasurable hκ', ?_, ?_⟩, hmap⟩
  · filter_upwards [ae_of_ae_map hτ.aemeasurable hpr] with c hc
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 hc
  · intro A S hA hS
    have e1 : P {ω | Γ ω ∈ A ∧ U ω ∈ S} = P {ω | B ω ∈ ρ ⁻¹' A ∧ G ω ∈ T ⁻¹' S} := by
      refine measure_congr (eventuallyEq_set.2 ?_)
      filter_upwards [h1, hU] with ω a b
      simp only [mem_setOf_eq, mem_preimage, a, b]
    have e2 : (B ⁻¹' (ρ ⁻¹' A) : Set Ω) =ᵐ[P] Γ ⁻¹' A := by
      refine eventuallyEq_set.2 ?_
      filter_upwards [h1] with ω a
      simp only [mem_preimage, a]
    rw [e1, heq _ _ (hρ hA) (hT hS), Measure.restrict_congr_set e2]
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h2] with ω a
    rw [a, Measure.map_apply hT hS]

/-! ## The components -/

variable (K : ℝ)

/-- The data of the component with the seed `z i`. -/
def comp (z : SeedList) (g : HField) (i : ℕ) : Fusion := fusedAt K (criticalPair K) g (z i)

theorem chd (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, Chd (graphPath K (criticalPair K) g) :=
  chd_ae hK (MoT.Pf.S25_Fl1.profiles K hK).1

/-- The same for the chordal law itself. -/
theorem chd_law (hK : narrow K) : ∀ᵐ c ∂chordal K (criticalPair K), Chd c := by
  have hK0 : 0 < K := by linarith [hK.1]
  have hw := (MoT.Pf.S25_Fl1.profiles K hK).1
  have hv := fun s : Side => IGBlueprint.Lib.N15_2.filled_of_points (chordal K (criticalPair K)) s fun x hx =>
    IGBlueprint.Lib.N19_1Cor.visit_filling hK.1 hw (show x ≠ 0 by rintro rfl; cases s <;> simp [Side.ray] at hx)
  filter_upwards [hv .left, hv .right, IGBlueprint.Lib.N36_2Fin.chord_end hK0 hw.1,
    IGBlueprint.Lib.N6_3.ae_finish_legal hK0 hw.1, IGBlueprint.Lib.N16_1Fin.ae_nice hK0 hw.1.1] with c h1 h1' h0 hf hn
  obtain ⟨a, ha, rfl⟩ := hn hf
  have hstart : a.path.start = pt 0 := by rw [IGBlueprint.Lib.N4_3Start.path_start ha.1]; simp [realPt]
  have hfin : a.path.finish = pole := hf
  refine ⟨⟨h0, IGBlueprint.Lib.N51_1Fin.Tre.nice_fwd ha⟩, hstart, IGBlueprint.Lib.N4_1.trace_path_subset ha.1, fun v hv => ?_⟩
  rcases IGBlueprint.Lib.N17_2Far.frontier_half_cases hv with rfl | ⟨x, rfl⟩
  · rw [← hfin]; exact ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  · rcases lt_trichotomy x 0 with h | rfl | h
    · exact h1 ⟨x, by show 0 < Side.sign .left * x; simp [Side.sign]; exact h, rfl⟩
    · rw [Complex.ofReal_zero, ← hstart]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
    · exact h1' ⟨x, by show 0 < Side.sign .right * x; simp [Side.sign]; exact h, rfl⟩

theorem hasLaw_chord (hK : narrow K) :
    HasLawOn ((criticalPair K).field K) (graphPath K (criticalPair K)) (chordal K (criticalPair K)) :=
  IGBlueprint.Lib.N15_6.hasLawOn_graphPath (by linarith [hK.1])
    (show (criticalPair K).ordered from IGBlueprint.Lib.N6_3.ordered_adjacent _ _)

/-- **What conditioning on the chord gives.** `σ` is the side as a function of the chord, `κ` is the law of the IG field given
the chord. -/
theorem disint (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∃ (σ : Curve → ℕ → Side) (code : ℕ → Curve → _), (∀ i, Measurable fun c => σ c i) ∧ (∀ i, Measurable (code i)) ∧
      (∀ᵐ g ∂(criticalPair K).field K, ∀ i, code i (graphPath K (criticalPair K) g) = (comp K z g i).code) ∧
      (∀ᵐ g ∂(criticalPair K).field K, ∀ i, (comp K z g i).side = σ (graphPath K (criticalPair K) g) i) ∧
      (∀ i, AEMeasurable (fun g => (comp K z g i).unsigned) ((criticalPair K).field K)) ∧
      ∀ {Z : Type} [MeasurableSpace Z] (T : HField → Z), Measurable T → ∀ U : HField → Z,
        (∀ᵐ g ∂(criticalPair K).field K, T g = U g) →
        ∃ κ : Curve → Measure HField,
          Given ((criticalPair K).field K) (graphPath K (criticalPair K)) U (fun c => (κ c).map T) ∧
          (∀ᵐ c ∂((criticalPair K).field K).map (graphPath K (criticalPair K)),
            IsProbabilityMeasure (κ c) ∧
            (∀ i, HasLawOn (κ c) (fun g => (comp K z g i).unsigned) ((σ c i).rootLaw K)) ∧
            (∀ᵐ g ∂κ c, ∀ i, (comp K z g i).side = σ c i) ∧
            (∀ (n : ℕ) (l : Fin n → ℕ), Separated c z l →
              iIndepFun (fun j g => (comp K z g (l j)).unsigned) (κ c))) ∧
          ∀ N : Set HField, MeasurableSet N → ((criticalPair K).field K) N = 0 →
            ∀ᵐ c ∂((criticalPair K).field K).map (graphPath K (criticalPair K)), κ c N = 0 := by
  have : IsProbabilityMeasure ((criticalPair K).field K) := IGBlueprint.Lib.N15_8Fin.isProb_field _ _
  obtain ⟨e, he, h0⟩ := exists_list
  set J := (criticalPair K).field K with hJ
  set Γ := graphPath K (criticalPair K) with hΓdef
  set B := boundaryTree K (criticalPair K) e with hBdef
  have hbr := (MoT.Pf.S25_Fl1.profiles K hK).2.2.2
  have hbd := (n51_1 K (criticalPair K) e hK hbr he).1
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  obtain ⟨κB, hG, hprod⟩ := (hbd.2.2.1 z hz).1
  have hΓ : AEMeasurable Γ J := (hasLaw_chord K hK).1
  have h2 : ∀ᵐ g ∂J, branches e (Γ g) = B g := by
    have h : ∀ᵐ g ∂J, ∀ i, targetBranch K (criticalPair K) (e i) g = (Γ g).through {e i} :=
      ae_all_iff.2 fun i => MoT.Pf.S25_Fl1.targetBranch_eq_through K hK (e i) (he.1 (mem_range_self i))
    exact h.mono fun g hg => funext fun i => (hg i).symm
  have h1 : ∀ᵐ g ∂J, B g 0 = Γ g := by
    filter_upwards [h2, chd K hK] with g a b
    rw [← a]
    change (Γ g).through {e 0} = Γ g
    rw [h0]; exact through_pole b.runs.1
  choose hcodeAE f hf hfe using fun i => (hbd.2.1 (z i) (hzH i)).1
  set code : ℕ → Curve → _ := fun i c => f i (branches e c) with hcode
  have hcodem : ∀ i, Measurable (code i) := fun i => (hf i).comp (measurable_branches e)
  set σ : Curve → ℕ → Side := fun c i => (code i c).2.2.1 with hσ
  have hσm : ∀ i, Measurable fun c => σ c i := fun i =>
    (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (hcodem i)
  have hcd : ∀ᵐ g ∂J, ∀ i, code i (Γ g) = (comp K z g i).code := by
    have h : ∀ᵐ g ∂J, ∀ i, f i (B g) = (comp K z g i).code := ae_all_iff.2 hfe
    filter_upwards [h, h2] with g a b i
    change f i (branches e (Γ g)) = _
    rw [b]; exact a i
  have hsd : ∀ᵐ g ∂J, ∀ i, (comp K z g i).side = σ (Γ g) i := by
    filter_upwards [hcd] with g a i
    change _ = (code i (Γ g)).2.2.1
    rw [a i]
    rfl
  have hunsig : ∀ i, AEMeasurable (fun g => (comp K z g i).unsigned) J := by
    intro i
    obtain ⟨Z, _, _, ζ, s, D, -, hG', -⟩ := IGBlueprint.Lib.N51_1Fin.lawStep IGBlueprint.n35_3 K (criticalPair K) hK hbr
      (z i) (IGBlueprint.Lib.N51_1Fin.mem_dense hz.1 i)
    exact hG'.2.1
  refine ⟨σ, code, hσm, hcodem, hcd, hsd, hunsig, ?_⟩
  intro Z _ T hT U hU
  have hch := given_change hG hΓ (measurable_pi_apply 0) (measurable_branches e) h1 h2 hT (U := U) hU
  refine ⟨fun c => κB (branches e c), hch.1, ?_⟩
  have hmap : J.map B = (J.map Γ).map (branches e) := hch.2
  have hBae : AEMeasurable B J := hG.1
  -- null sets
  have hnull : ∀ N : Set HField, MeasurableSet N → J N = 0 → ∀ᵐ t ∂J.map B, κB t N = 0 := by
    intro N hN hN0
    refine (null_fibre hG MeasurableSet.univ hN ?_).mono fun t h => h (mem_univ _)
    exact measure_mono_null (fun g hg => hg.2) hN0
  -- the side under the conditional law
  have hside : ∀ i, ∀ᵐ t ∂J.map B, ∀ᵐ g ∂κB t, (comp K z g i).side = (f i t).2.2.1 := by
    intro i
    have hfm : Measurable fun t => (f i t).2.2.1 := (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (hf i)
    have hsm : AEMeasurable (fun g => (comp K z g i).side) J := by
      refine AEMeasurable.congr (f := fun g => (f i (B g)).2.2.1) (hfm.comp_aemeasurable hBae) ?_
      filter_upwards [hfe i] with g a
      rw [a]; rfl
    have ha : ∀ a : Side, ∀ᵐ t ∂J.map B, (f i t).2.2.1 = a → κB t {g | hsm.mk _ g ≠ a} = 0 := by
      intro a
      have hN : MeasurableSet {g : HField | hsm.mk _ g ≠ a} :=
        (hsm.measurable_mk (measurableSet_singleton a)).compl
      refine null_fibre hG (A := {t | (f i t).2.2.1 = a}) (hfm (measurableSet_singleton a)) hN ?_
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hsm.ae_eq_mk, hfe i] with g b c
      rintro ⟨d, d'⟩
      refine d' ?_
      change hsm.mk _ g = a
      rw [← b]
      rw [← (d : (f i (B g)).2.2.1 = a), c]
      rfl
    have hmk : ∀ᵐ t ∂J.map B, κB t (toMeasurable J {g | (comp K z g i).side ≠ hsm.mk _ g}) = 0 :=
      hnull _ (measurableSet_toMeasurable _ _) (by rw [measure_toMeasurable]; exact ae_iff.1 hsm.ae_eq_mk)
    filter_upwards [ae_all_iff.2 ha, hmk] with t a b
    have h3 : ∀ᵐ g ∂κB t, hsm.mk _ g = (f i t).2.2.1 := ae_iff.2 (a _ rfl)
    have h4 : ∀ᵐ g ∂κB t, (comp K z g i).side = hsm.mk _ g :=
      ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) b)
    filter_upwards [h3, h4] with g c d
    rw [d, c]
  have hprob : ∀ᵐ t ∂J.map B, IsProbabilityMeasure (κB t) := hG.2.2.2.1
  have hall : ∀ᵐ t ∂J.map B, IsProbabilityMeasure (κB t) ∧ BoundaryTree.product t K (criticalPair K) z (κB t) ∧
      ∀ i, ∀ᵐ g ∂κB t, (comp K z g i).side = (f i t).2.2.1 :=
    hprob.and (hprod.and (ae_all_iff.2 hside))
  rw [hmap] at hall
  have hnullc : ∀ᵐ c ∂J.map Γ, IsProbabilityMeasure (κB (branches e c)) ∧ BoundaryTree.product (branches e c) K (criticalPair K) z
      (κB (branches e c)) ∧ ∀ i, ∀ᵐ g ∂κB (branches e c), (comp K z g i).side = σ c i :=
    ae_of_ae_map (measurable_branches e).aemeasurable hall
  have hchd : ∀ᵐ c ∂J.map Γ, Chd c := by
    rw [(hasLaw_chord K hK).2]
    exact chd_law K hK
  have hnullN : ∀ N : Set HField, MeasurableSet N → J N = 0 → ∀ᵐ c ∂J.map Γ, κB (branches e c) N = 0 := by
    intro N hN hN0
    have h := hnull N hN hN0
    rw [hmap] at h
    exact ae_of_ae_map (measurable_branches e).aemeasurable h
  refine ⟨?_, hnullN⟩
  filter_upwards [hnullc, hchd] with c hc hcc
  obtain ⟨hp, hpr, hsc⟩ := hc
  obtain ⟨s, hs1, hs2, hs3⟩ := hpr
  have hsσ : ∀ i, s i = σ c i := fun i => by
    obtain ⟨g, a, b⟩ := (hs1.and (hsc i)).exists
    exact (a i).2.symm.trans b
  refine ⟨hp, fun i => hsσ i ▸ hs2 i, ae_all_iff.2 hsc, fun n l hl => ?_⟩
  refine hs3 n l ?_
  have h : (fun j => (branches e c).face (z (l j))) = fun j => connectedComponentIn (half \ c.trace) (pt (z (l j))) :=
    funext fun j => face_eq he h0 hcc ⟨_, hzH _, rfl⟩
  rw [h]; exact hl

/-! ## The statements on the chord -/

theorem chord_law (K : ℝ) (hK : narrow K) :
    HasLawOn ((criticalPair K).field K) (graphPath K (criticalPair K)) (adjLaw K (crit K) (crit K)) :=
  hasLaw_chord K hK

theorem bead (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∀ᵐ g ∂(criticalPair K).field K,
      chordInsertions K (criticalPair K) g z (pairedFill K g) ∧
      (∀ i, IsBeadComp (graphPath K (criticalPair K) g) (pairedFill K g) (fusedAt K (criticalPair K) g (z i))) ∧
      ∀ V ∈ (graphPath K (criticalPair K) g).faces, IsBlock (readOutwards (pairedFill K g)) V := by
  filter_upwards [MoT.Pf.S25_Fl1.chordInsertions_pairedFill K hK z hz, ae_isBeadComp K hK z hz] with g a b
  refine ⟨a, b.2, fun V hV => ?_⟩
  have hp := pole_notMem_of_face hV
  rw [b.1] at hV
  obtain ⟨i, rfl⟩ := hV
  exact isBlock_readOutwards (b.2 i) hp

theorem root_side_chart (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) (i : ℕ) :
    Recovers ((criticalPair K).field K) (graphPath K (criticalPair K))
      (fun g => (fusedAt K (criticalPair K) g (z i)).code) := by
  obtain ⟨σ, code, -, hcodem, hcd, -⟩ := disint K hK z hz
  exact ⟨(hasLaw_chord K hK).1, code i, hcodem i, hcd.mono fun g hg => hg i⟩

/-- Independence of some coordinates of a list is read on the image law. -/
theorem iIndepFun_coord {Ω X ι : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [Fintype ι] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {T : Ω → ℕ → X} (hT : Measurable T) (l : ι → ℕ)
    (h : iIndepFun (fun j ω => T ω (l j)) μ) : iIndepFun (fun j (x : ℕ → X) => x (l j)) (μ.map T) := by
  have : IsProbabilityMeasure (μ.map T) := (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).2 inferInstance
  have h' := (iIndepFun_iff_map_fun_eq_pi_map (μ := μ) (f := fun j ω => T ω (l j))
    (fun j => ((measurable_pi_apply (l j)).comp hT).aemeasurable)).1 h
  refine (iIndepFun_iff_map_fun_eq_pi_map (μ := μ.map T) (f := fun j (x : ℕ → X) => x (l j))
    (fun j => (measurable_pi_apply (l j)).aemeasurable)).2 ?_
  rw [Measure.map_map (measurable_pi_iff.2 fun j => measurable_pi_apply (l j) : Measurable fun (x : ℕ → X) j => x (l j)) hT]
  refine h'.trans (congrArg Measure.pi (funext fun j => ?_))
  exact (Measure.map_map (measurable_pi_apply (l j)) hT).symm

/-- An equality that holds `J`-almost everywhere holds under almost every conditional law. -/
theorem ae_fibre {Y X : Type} [MeasurableSpace Y] [MeasurableSpace X] {J : Measure Y} {ν : Measure X}
    {κ : X → Measure Y} (h : ∀ N : Set Y, MeasurableSet N → J N = 0 → ∀ᵐ c ∂ν, κ c N = 0)
    {p : ℕ → Y → Prop} (hp : ∀ i, ∀ᵐ g ∂J, p i g) : ∀ᵐ c ∂ν, ∀ i, ∀ᵐ g ∂κ c, p i g := by
  refine ae_all_iff.2 fun i => ?_
  have h0 : J (toMeasurable J {g | ¬p i g}) = 0 := by rw [measure_toMeasurable]; exact ae_iff.1 (hp i)
  exact (h _ (measurableSet_toMeasurable _ _) h0).mono fun c hc =>
    ae_iff.2 (measure_mono_null (subset_toMeasurable _ _) hc)

theorem fields_given_chord (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∃ σ : Curve → ℕ → Side, (∀ i, Measurable fun c => σ c i) ∧
      (∀ᵐ g ∂(criticalPair K).field K,
        ∀ i, (fusedAt K (criticalPair K) g (z i)).side = σ (graphPath K (criticalPair K) g) i) ∧
      Conditional ((criticalPair K).field K) (graphPath K (criticalPair K))
        (fun g i => (fusedAt K (criticalPair K) g (z i)).unsigned)
        (fun c μ => (∀ i, μ.map (fun x => x i) = (σ c i).rootLaw K) ∧
          ∀ (n : ℕ) (l : Fin n → ℕ), Separated c z l → iIndepFun (fun j x => x (l j)) μ) := by
  obtain ⟨σ, code, hσm, -, -, hsd, hunsig, h⟩ := disint K hK z hz
  refine ⟨σ, hσm, hsd, ?_⟩
  set T : HField → ℕ → HField := fun g i => (hunsig i).mk _ g with hTdef
  have hT : Measurable T := measurable_pi_iff.2 fun i => (hunsig i).measurable_mk
  have hTU : ∀ᵐ g ∂(criticalPair K).field K, T g = fun i => (comp K z g i).unsigned := by
    filter_upwards [ae_all_iff.2 fun i => (hunsig i).ae_eq_mk] with g hg
    exact funext fun i => (hg i).symm
  obtain ⟨κ, hG, hc, hN⟩ := h T hT (fun g i => (comp K z g i).unsigned) hTU
  refine ⟨_, hG, ?_⟩
  have he := ae_fibre hN (p := fun i g => T g i = (comp K z g i).unsigned)
    fun i => hTU.mono fun g hg => congrFun hg i
  filter_upwards [hc, he] with c hc he
  obtain ⟨hp, hlaw, -, hind⟩ := hc
  refine ⟨fun i => ?_, fun n l hl => ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hT]
    exact (Measure.map_congr (he i)).trans (hlaw i).2
  · exact iIndepFun_coord hT l ((hind n l hl).congr fun j => (he (l j)).mono fun g hg => hg.symm)

theorem measurable_rootFill (K : ℝ) (hK : narrow K) (a : Side) : Measurable (rootFill K a) :=
  (IGBlueprint.n49_2 K a hK).2.1.1

theorem blocks_given_chord (K : ℝ) (hK : narrow K) (z : SeedList) (hz : inHalf z) :
    ∃ σ : Curve → ℕ → Side, (∀ i, Measurable fun c => σ c i) ∧
      (∀ᵐ g ∂(criticalPair K).field K,
        ∀ i, (fusedAt K (criticalPair K) g (z i)).side = σ (graphPath K (criticalPair K) g) i) ∧
      Conditional ((criticalPair K).field K) (graphPath K (criticalPair K))
        (fun g i => rootFill K (fusedAt K (criticalPair K) g (z i)).side (fusedAt K (criticalPair K) g (z i)).unsigned)
        (fun c μ => (∀ i, μ.map (fun x => x i) = ((σ c i).rootLaw K).map (rootFill K (σ c i))) ∧
          ∀ (n : ℕ) (l : Fin n → ℕ), Separated c z l → iIndepFun (fun j x => x (l j)) μ) := by
  obtain ⟨σ, code, hσm, -, -, hsd, hunsig, h⟩ := disint K hK z hz
  refine ⟨σ, hσm, hsd, ?_⟩
  set U := fun g i => rootFill K (comp K z g i).side (comp K z g i).unsigned with hUdef
  have hΓ := (hasLaw_chord K hK).1
  have hF : Measurable fun p : Side × HField => rootFill K p.1 p.2 :=
    measurable_from_prod_countable_right fun a => measurable_rootFill K hK a
  have hU : ∀ i, AEMeasurable (fun g => U g i) ((criticalPair K).field K) := by
    intro i
    refine AEMeasurable.congr
      (f := fun g => rootFill K (σ (graphPath K (criticalPair K) g) i) (comp K z g i).unsigned) ?_
      (hsd.mono fun g hg => by simp only [hUdef, hg i])
    have hp : AEMeasurable (fun g => ((σ (graphPath K (criticalPair K) g) i, (comp K z g i).unsigned) : Side × HField))
        ((criticalPair K).field K) := ((hσm i).comp_aemeasurable hΓ).prodMk (hunsig i)
    exact (hF.comp_aemeasurable hp :)
  set T := fun g i => (hU i).mk _ g with hTdef
  have hT : Measurable T := measurable_pi_iff.2 fun i => (hU i).measurable_mk
  have hTU : ∀ᵐ g ∂(criticalPair K).field K, T g = U g := by
    filter_upwards [ae_all_iff.2 fun i => (hU i).ae_eq_mk] with g hg
    exact funext fun i => (hg i).symm
  obtain ⟨κ, hG, hc, hN⟩ := h T hT U hTU
  refine ⟨_, hG, ?_⟩
  have he := ae_fibre hN (p := fun i g => T g i = U g i) fun i => hTU.mono fun g hg => congrFun hg i
  filter_upwards [hc, he] with c hc he
  obtain ⟨hp, hlaw, hside, hind⟩ := hc
  have hTc : ∀ i, (fun g => T g i) =ᵐ[κ c] fun g => rootFill K (σ c i) (comp K z g i).unsigned := by
    intro i
    filter_upwards [he i, hside] with g a b
    rw [a]; simp only [hUdef, b i]
  refine ⟨fun i => ?_, fun n l hl => ?_⟩
  · rw [Measure.map_map (measurable_pi_apply i) hT, ← (hlaw i).2,
      AEMeasurable.map_map_of_aemeasurable (measurable_rootFill K hK _).aemeasurable (hlaw i).1]
    exact Measure.map_congr (hTc i)
  · refine iIndepFun_coord hT l ?_
    exact ((hind n l hl).comp (fun j => rootFill K (σ c (l j))) fun j => measurable_rootFill K hK _).congr
      fun j => (hTc (l j)).symm

/-! ## The two lists with the fillings as the chords of critical pairs -/

/-- The fillings of the beads have the law of the filling of a critical pair read outwards: a measurable version of it. -/
theorem fill_version (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hK : narrow (dual (γ ^ 2))) :
    ∃ F : HField → Curve, Measurable F ∧
      (∀ᵐ g ∂(criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)), F g = outwardFill (dual (γ ^ 2)) g) ∧
      fillLaw γ = ((criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2))).map fun g (_ : Fin 1) => F g := by
  have hk : flowing (γ ^ 2) := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  set K := dual (γ ^ 2) with hKdef
  have h48 := IGBlueprint.n48_5 K hK
  obtain ⟨-, -, hT, -⟩ := h48.1
  have hm : Measurable (plainFill K) := MoT.Pf.S19_N19_2.Setting.meas_fill hk
  set F : HField → Curve := fun g => plainFill K (hT.1.mk _ g) with hF
  have hFm : Measurable F := hm.comp hT.1.measurable_mk
  have hFT : F =ᵐ[(criticalPair K).field K] fun g => plainFill K (reverseSigned K g) :=
    hT.1.ae_eq_mk.mono fun g hg => congrArg (plainFill K) hg.symm
  refine ⟨F, hFm, ?_, ?_⟩
  · filter_upwards [hFT, h48.2.2.2.2] with g a b
    exact a.trans b.symm
  have h1 : ((criticalPair K).field K).map F = chordFill γ := by
    rw [Measure.map_congr hFT]
    change ((criticalPair K).field K).map (plainFill K ∘ reverseSigned K) = (Word.bare.field K).map (plainFill K)
    rw [← AEMeasurable.map_map_of_aemeasurable hm.aemeasurable hT.1, hT.2]
  have hc : Measurable fun (b : Curve) (_ : Fin 1) => b := measurable_pi_iff.2 fun _ => measurable_id
  unfold fillLaw
  rw [← h1, Measure.map_map hc hFm]
  rfl

/-- In the joint law of the two lists the fillings may be taken as the chords of independent critical pairs. -/
theorem law_change {A : Type} [MeasurableSpace A] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hK : narrow (dual (γ ^ 2)))
    (ν : Measure (A × (Side → RawChain (Fld hWin)))) [SFinite ν] :
    (ν.prod (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        (fun q => (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n))))) =
      (ν.prod (Measure.infinitePi fun _ : Side × ℕ => (criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)))).map
        (fun q => (q.1.1, fun e =>
          beads γ (attach (q.1.2 e, fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n)))))) := by
  obtain ⟨F, hFm, hF, hlaw⟩ := fill_version γ hγ hK
  have : IsProbabilityMeasure ((criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2))) :=
    IGBlueprint.Lib.N15_8Fin.isProb_field _ _
  set J := (criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)) with hJ
  have hE1 : Measurable fun g : HField => fun _ : Fin 1 => F g := measurable_pi_iff.2 fun _ => hFm
  set E : (Side × ℕ → HField) → (Side × ℕ → Fin 1 → Curve) := fun x c _ => F (x c) with hE
  have hEm : Measurable E := measurable_pi_iff.2 fun c => hE1.comp (measurable_pi_apply c)
  have hpi : (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ) = (Measure.infinitePi fun _ : Side × ℕ => J).map E := by
    rw [hlaw]
    exact (Measure.infinitePi_map_pi (μ := fun _ : Side × ℕ => J) (f := fun _ g (_ : Fin 1) => F g) fun _ => hE1).symm
  set Φ : (A × (Side → RawChain (Fld hWin))) × (Side × ℕ → Fin 1 → Curve) → A × (Side → Chain (DBead γ 1)) :=
    fun q => (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n)))) with hΦ
  have hΦm : Measurable Φ := (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun e =>
    (measurable_beads γ 1).comp (MoT.Pf.S19_N19_2.measurable_attach
      ((measurable_pi_apply e).comp (measurable_snd.comp measurable_fst))
      (measurable_pi_iff.2 fun n => (measurable_pi_apply (e, n)).comp measurable_snd)))
  have h1 : ν.prod ((Measure.infinitePi fun _ : Side × ℕ => J).map E) =
      (ν.prod (Measure.infinitePi fun _ : Side × ℕ => J)).map (Prod.map id E) := by
    rw [← Measure.map_prod_map ν _ measurable_id hEm, Measure.map_id]
  rw [hpi, h1, Measure.map_map hΦm (measurable_id.prodMap hEm)]
  refine Measure.map_congr ?_
  have h2 : ∀ᵐ x ∂(Measure.infinitePi fun _ : Side × ℕ => J), ∀ c, F (x c) = outwardFill (dual (γ ^ 2)) (x c) :=
    ae_all_iff.2 fun c => (measurePreserving_eval_infinitePi (fun _ : Side × ℕ => J) c).quasiMeasurePreserving.ae hF
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae h2] with q hq
  refine Prod.ext rfl (funext fun e => ?_)
  show beads γ (attach (q.1.2 e, fun n _ => F (q.2 (e, n)))) =
    beads γ (attach (q.1.2 e, fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n))))
  have h3 : (fun n (_ : Fin 1) => F (q.2 (e, n))) = fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n)) :=
    funext fun n => funext fun _ => hq (e, n)
  rw [h3]

/-! ## The statements on the wedge -/

theorem chain (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hK : narrow (dual (γ ^ 2))) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (C : Coupled γ P h ξ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (ξ x) 0 e (r e x)) ∧
      P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
        ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
            (Measure.infinitePi fun _ : Side × ℕ =>
              (criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)))).map
          fun q => (q.1.1, fun e =>
            beads γ (attach (q.1.2 e, fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n))))) := by
  have := C.prob
  obtain ⟨r, hr, hrae, hlaw⟩ := MoT.Pf.S19_N19_2.fillings γ hγ P h ξ C
  exact ⟨r, hr, hrae, hlaw.trans (law_change γ hγ hK _)⟩

theorem chain_chords (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hK : narrow (dual (γ ^ 2))) (z : SeedList) (hz : inHalf z) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (C : Coupled γ P h ξ) :
    ∃ (r : Side → Ω → RawChain (Dec hWin 1)) (G : Curve → HField), (∀ e, AEMeasurable (r e) P) ∧ Measurable G ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (ξ x) 0 e (r e x)) ∧
      P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
        ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
            (Measure.infinitePi fun _ : Side × ℕ =>
              (criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)))).map
          (fun q => (q.1.1, fun e =>
            beads γ (attach (q.1.2 e, fun n _ => outwardFill (dual (γ ^ 2)) (q.2 (e, n)))))) ∧
      ∀ᵐ x ∂P, ∀ e n l p, r e x n = some (l, p) →
        outwardFill (dual (γ ^ 2)) (G (p.2 0)) = p.2 0 ∧
        chordInsertions (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0)) z (pairedFill (dual (γ ^ 2)) (G (p.2 0))) ∧
        (∀ i, IsBeadComp (graphPath (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0)))
          (pairedFill (dual (γ ^ 2)) (G (p.2 0))) (fusedAt (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0)) (z i))) ∧
        ∀ V ∈ (graphPath (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) (G (p.2 0))).faces,
          IsBlock (readOutwards (pairedFill (dual (γ ^ 2)) (G (p.2 0)))) V := by
  have := C.prob
  have : IsProbabilityMeasure ((criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2))) :=
    IGBlueprint.Lib.N15_8Fin.isProb_field _ _
  obtain ⟨-, -, -, -, -, hrec⟩ := (IGBlueprint.n48_5 (dual (γ ^ 2)) hK).1
  obtain ⟨-, f, hf, hfe⟩ := hrec
  set G : Curve → HField := fun c => f ((c.map exchange).rev) with hGdef
  have hGm : Measurable G := hf.comp
    (IGBlueprint.Lib.N12_1Fin.measurable_rev.comp IGBlueprint.Lib.N64_3Fin.measurable_exchange_map)
  have hG : ∀ᵐ g ∂(criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)), G (outwardFill (dual (γ ^ 2)) g) = g := by
    filter_upwards [hfe] with g a
    change f (((((pairedFill (dual (γ ^ 2)) g).rev.map exchange).map exchange)).rev) = g
    rw [IGBlueprint.Lib.N9_5Fin.exch_exch, IGBlueprint.Lib.N6_5.rev_rev]
    exact a
  obtain ⟨F, hFm, hF, hlawF⟩ := fill_version γ hγ hK
  set good : HField → Prop := fun g =>
    (chordInsertions (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) g z (pairedFill (dual (γ ^ 2)) g) ∧
      (∀ i, IsBeadComp (graphPath (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) g) (pairedFill (dual (γ ^ 2)) g)
        (fusedAt (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) g (z i))) ∧
      ∀ V ∈ (graphPath (dual (γ ^ 2)) (criticalPair (dual (γ ^ 2))) g).faces,
        IsBlock (readOutwards (pairedFill (dual (γ ^ 2)) g)) V) ∧
      F g = outwardFill (dual (γ ^ 2)) g ∧ G (F g) = g with hgood
  have hae : ∀ᵐ g ∂(criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2)), good g := by
    filter_upwards [bead (dual (γ ^ 2)) hK z hz, hF, hG] with g a b c
    exact ⟨a, b, by rw [b]; exact c⟩
  set M := toMeasurable ((criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2))) {g | ¬ good g} with hMdef
  have hM : ((criticalPair (dual (γ ^ 2))).field (dual (γ ^ 2))) M = 0 := by
    rw [hMdef, measure_toMeasurable]; exact ae_iff.1 hae
  have hgM : ∀ g ∉ M, good g := fun g h => by_contra fun h' => h (subset_toMeasurable _ _ h')
  set S : Set (Fin 1 → Curve) := {b | G (b 0) ∈ Mᶜ ∧ F (G (b 0)) = b 0} with hSdef
  have h0 : Measurable fun b : Fin 1 → Curve => b 0 := measurable_pi_apply 0
  have hS : MeasurableSet S :=
    ((measurableSet_toMeasurable _ _).compl.preimage (hGm.comp h0)).inter
      (measurableSet_eq_fun (hFm.comp (hGm.comp h0)) h0)
  have hS0 : fillLaw γ Sᶜ = 0 := by
    have hE1 : Measurable fun g : HField => fun _ : Fin 1 => F g := measurable_pi_iff.2 fun _ => hFm
    rw [hlawF, Measure.map_apply hE1 hS.compl]
    refine measure_mono_null (fun g hg => ?_) hM
    by_contra h
    refine hg ?_
    have h5 : G (F g) = g := (hgM g h).2.2
    exact ⟨show G (F g) ∈ Mᶜ by rw [h5]; exact h, show F (G (F g)) = F g by rw [h5]⟩
  obtain ⟨r, hr, hrae, hlaw, hfill⟩ := fillings_charts γ hγ P h ξ C
  refine ⟨r, G, hr, hGm, hrae, hlaw.trans (law_change γ hγ hK _), ?_⟩
  filter_upwards [hfill S hS hS0] with x hx e n l p hr'
  obtain ⟨h1, h2⟩ := hx e n l p hr'
  obtain ⟨c1, c2, -⟩ := hgM _ h1
  exact ⟨c2 ▸ h2, c1⟩


end MoT.Pf.S25_Fl2
