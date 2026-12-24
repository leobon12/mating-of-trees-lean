import MoT.Pf.S19_N1c
import MoT.Pf.S19_N1e
import MoT.Pf.S19_N19_2a
import MoT.Pf.S19_N19_2c
import MoT.Pf.S19_N1
import MoT.Pf.S19_N19_2d

/-!
# 19.N19.1, part f: the pieces of the two halves are the components of the halves

The disks of the right half are pieces cut by the two walls (part e), the left half follows by the
exchange of the colors, and a component of the complement lies in exactly one half, where it cannot be
a piece for both orientations of the walls (part a).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1

open MoT MoT.Sfc MoT.S19 IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N34_3
open IGBlueprint.Lib.N32_3Fin (ctr measurable_ctr)
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp)
open MoT.Pf.S19_N19_2

variable {k : ℝ}

/-- A centered curve in area time is at `0` at time zero. -/
lemma eta_zero {c : Contour} (ha : c.atArea) (hc : c.centered) : c.η 0 = 0 := by
  have hne : (c.η ⁻¹' {(0 : ℂ)}).Nonempty := ha.2.1 0
  have hcl : IsClosed (c.η ⁻¹' {(0 : ℂ)}) := isClosed_singleton.preimage ha.1.1
  have hp : (pt 0 : Sph) ≠ pole := OnePoint.coe_ne_infty _
  obtain ⟨a, ha'⟩ := eventually_atBot.1 (ha.1.2.1.eventually (isOpen_ne.mem_nhds hp.symm))
  have hbdd : BddBelow (c.η ⁻¹' {(0 : ℂ)}) := by
    refine ⟨a, fun t ht => le_of_lt (lt_of_not_ge fun hta => ha' t hta ?_)⟩
    exact congrArg pt ht
  have h := hcl.csInf_mem hne hbdd
  rwa [show sInf (c.η ⁻¹' {(0 : ℂ)}) = 0 from hc] at h

/-- For the curve of the standard field the two walks from the origin are the root walks. -/
lemma walk_ctr (hk : flowing k) :
    ∀ᵐ g ∂plaw (sd k), ∀ i : Side,
      walk k (ctr k g) 0 i = i.select (rootWalks k (ctr k g)).1 (rootWalks k (ctr k g)).2 := by
  filter_upwards [ctr_ae hk] with g h2 i
  have h0 : (ctr k g).η 0 = 0 := eta_zero h2.1 h2.2
  have ht : ∀ c : Curve, c.map (translate 0) = c := fun c => by
    rw [translate_zero']
    exact IGBlueprint.Lib.N1_1.map_id c
  simp only [walk, reroot_zero h0, clocked_self (μ := volume) h2.1.2.2, h0, ht]

/-- The components of each half which are components of the complement of the walls are pieces. -/
lemma right_pieces (hk : flowing k) :
    ∀ᵐ g ∂plaw (sd k), ∀ W : Set Sph,
      IsComp (onSphere (win (halfImage (ctr k g) 0 .right))) W →
      IsComp (planeRegion \ ((walk k (ctr k g) 0 .left).trace ∪ (walk k (ctr k g) 0 .right).trace)) W →
      ∃ p, IsPiece planeRegion (walk k (ctr k g) 0) p ∧ p.U = W := by
  obtain ⟨s⟩ := exists_setting hk
  have hl := ((s.base 0).left s.j0).2
  have hr := ((s.base 0).right s.j0).2
  rw [s.q0] at hl hr
  have := isProb_plaw (good hk)
  filter_upwards [(rootWalks_spec hk).2 (plaw (sd k)) id (s.L s.j0) (s.R s.j0) this hl hr,
    walk_ctr hk, ctr_ae hk, (s.base 0).geo, ae_wallRay hk (π / 2) _ hl,
    ae_wallRay hk (-π / 2) _ hr] with g hw hwalk hc hgeo ⟨eL, hL⟩ ⟨eR, hR⟩
  intro W hW hU
  have hopen : (ctr k g).openSide 0 .right = win (halfImage (ctr k g) 0 .right) := by
    unfold Contour.openSide
    rw [halfImage_zero hc.1 hc.2]
  obtain ⟨l, hat, hch⟩ := disks_right hgeo s.q0 (W := W) (hopen ▸ hW)
  refine disk_piece hL hR hat hch _ ?_ ?_ hU
  · rw [hwalk .left]
    exact congrArg Prod.fst hw
  · rw [hwalk .right]
    exact congrArg Prod.snd hw

/-- The same for both halves, with the walls of the half. -/
lemma halves_pieces (hk : flowing k) :
    ∀ᵐ g ∂plaw (sd k), ∀ (e : Side) (W : Set Sph),
      IsComp (onSphere (win (halfImage (ctr k g) 0 e))) W →
      IsComp (planeRegion \ ((walk k (ctr k g) 0 .left).trace ∪ (walk k (ctr k g) 0 .right).trace)) W →
      ∃ p, IsPiece planeRegion (fun s => walk k (ctr k g) 0 (e.select s.opp s)) p ∧ p.U = W := by
  have h1 := right_pieces hk
  have h2 := h1
  rw [← law_swp hk] at h2
  have w1 := walk_ctr hk
  have w2 := w1
  rw [← law_swp hk] at w2
  filter_upwards [h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2, w1,
    ae_of_ae_map (measurable_swp hk).aemeasurable w2, past_eq_future hk, walls_swp hk]
    with g r1 r2 v1 v2 hp hs
  intro e W hW hU
  cases e
  · have e1 : ∀ i : Side, walk k (ctr k (swp k g)) 0 i = walk k (ctr k g) 0 i.opp := by
      intro i
      rw [v2, v1, hs]
      cases i <;> rfl
    have e2 : walk k (ctr k (swp k g)) 0 = fun s => walk k (ctr k g) 0 s.opp := funext e1
    rw [hp.2] at hW
    have hU' : IsComp (planeRegion \ ((walk k (ctr k (swp k g)) 0 .left).trace ∪
        (walk k (ctr k (swp k g)) 0 .right).trace)) W := by
      rw [e1, e1, union_comm]
      exact hU
    obtain ⟨p, hp', hpU⟩ := r2 W hW hU'
    rw [e2] at hp'
    exact ⟨p, hp', hpU⟩
  · exact r1 W hW hU

lemma halfImage_retime (c : Contour) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (e : Side) :
    halfImage (retime c τ) 0 e = halfImage c 0 e := by
  unfold halfImage past future retime
  cases e <;> simp only [Side.select, image_comp, OrderIso.image_Iic, OrderIso.image_Ici, h0]

variable {Ω : Type} [MeasurableSpace Ω]

/-- The curve of a coupled pair is the curve of a standard field. -/
lemma exists_field (hk : flowing k) {P : Measure Ω} {ξ : Ω → Contour}
    (hξ : HasLawOn P ξ (contourLaw k)) :
    ∃ g : Ω → PlaneField, AEMeasurable g P ∧ P.map g = plaw (sd k) ∧
      ∀ᵐ x ∂P, ξ x = ctr k (g x) := by
  obtain ⟨Φ, hΦm, hΦ⟩ := exists_fieldOf hk
  have hξm : AEMeasurable ξ P := hξ.1
  refine ⟨fun x => Φ (ξ x), hΦm.comp_aemeasurable hξm, ?_, ?_⟩
  all_goals have hξlaw : P.map ξ = (plaw (sd k)).map (ctr k) := by rw [law_ctr hk]; exact hξ.2
  all_goals have hctr := measurable_ctr hk
  · have h1 : P.map (fun x => Φ (ξ x)) = (P.map ξ).map Φ :=
      (AEMeasurable.map_map_of_aemeasurable hΦm.aemeasurable hξm).symm
    rw [h1, hξlaw, Measure.map_map hΦm hctr]
    refine (Measure.map_congr ?_).trans Measure.map_id
    exact hΦ
  have he : ∀ t : ℝ, Measurable fun c : Contour => c.η t := fun t => by
    have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
    exact (measurable_pi_apply t).comp (measurable_fst.comp h)
  set S : Set Contour := {c | (∀ q : ℚ, (ctr k (Φ c)).η q = c.η q) ∧ Continuous c.η ∧
    Continuous (ctr k (Φ c)).η} with hS
  have hSm : MeasurableSet S := by
    have hc : MeasurableSet {c : Contour | Continuous c.η} := by
      have hm : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
      have h1 := (measurable_snd.comp hm) (measurableSet_singleton true)
      have e : {c : Contour | Continuous c.η}
          = (Prod.snd ∘ fun c : Contour => (c.η, decide (Continuous c.η))) ⁻¹' {true} := by
        ext c; simp
      rw [e]
      exact h1
    have hcm := hctr.comp hΦm
    have hq : MeasurableSet {c : Contour | ∀ q : ℚ, (ctr k (Φ c)).η q = c.η q} := by
      have e : {c : Contour | ∀ q : ℚ, (ctr k (Φ c)).η q = c.η q}
          = ⋂ q : ℚ, {c : Contour | (ctr k (Φ c)).η q = c.η q} := by
        ext c; simp
      rw [e]
      exact MeasurableSet.iInter fun q => measurableSet_eq_fun ((he q).comp hcm) (he q)
    exact hq.inter (hc.inter (hcm hc))
  have h1 : ∀ᵐ c ∂(plaw (sd k)).map (ctr k), c ∈ S := by
    refine (ae_map_iff hctr.aemeasurable hSm).2 ?_
    filter_upwards [hΦ, ctr_ae hk] with g' h1 h2
    have hc : Continuous (ctr k g').η := h2.1.1.1
    show (∀ q : ℚ, (ctr k (Φ (ctr k g'))).η q = (ctr k g').η q) ∧ Continuous (ctr k g').η ∧
      Continuous (ctr k (Φ (ctr k g'))).η
    rw [h1]
    exact ⟨fun _ => rfl, hc, hc⟩
  rw [← hξlaw] at h1
  filter_upwards [ae_of_ae_map hξm h1] with x hx
  have e : (ctr k (Φ (ξ x))).η = (ξ x).η :=
    Continuous.ext_on Rat.denseRange_cast hx.2.2 hx.2.1 (by rintro _ ⟨q, rfl⟩; exact hx.1 q)
  change ξ x = ctr k (Φ (ξ x))
  generalize ctr k (Φ (ξ x)) = c at e
  cases c
  cases hxi : ξ x
  rw [hxi] at e
  exact congrArg _ e.symm

/-- **19.N19.1, the pieces are the components.** `htau` is the second part of (17.2): the curve in
quantum time is an increasing change of time of the given curve. -/
theorem pieceCharts_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (hgood : RootGood γ P h ξ)
    (hclock : RootClock γ P h ξ)
    (htau : ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime (quantumCurve γ (h x) (ξ x)) τ) :
    PieceCharts γ P h ξ := by
  have hk := flowing_sq hγ
  set k := γ ^ 2 with hkk
  obtain ⟨g, hg, hglaw, hξg⟩ := exists_field hk (P := P) (ξ := ξ) hC.curve
  have hpieces : ∀ᵐ x ∂P, ∀ (e : Side) (W : Set Sph),
      IsComp (onSphere (win (halfImage (ctr k (g x)) 0 e))) W →
      IsComp (planeRegion \ ((walk k (ctr k (g x)) 0 .left).trace ∪
        (walk k (ctr k (g x)) 0 .right).trace)) W →
      ∃ p, IsPiece planeRegion (fun s => walk k (ctr k (g x)) 0 (e.select s.opp s)) p ∧ p.U = W := by
    have h1 := halves_pieces hk
    rw [← hglaw] at h1
    exact ae_of_ae_map hg h1
  have hctr : ∀ᵐ x ∂P, (ctr k (g x)).atArea ∧ (ctr k (g x)).centered := by
    have h1 := ctr_ae hk
    rw [← hglaw] at h1
    exact ae_of_ae_map hg h1
  filter_upwards [hpieces, hξg, hctr, hgood, hclock, htau] with x hp hx hc hG hcl ht
  obtain ⟨S, h0, hG⟩ := hG
  obtain ⟨τ, hτ0, hτ⟩ := ht
  intro η q e U
  have hηξ : η = retime (ξ x) τ.symm := by
    show η = retime (ξ x) τ.symm
    have h1 : ξ x = retime η τ := hτ
    rw [h1]
    cases η with | mk f =>
    exact congrArg Contour.mk (funext fun t => by simp [retime])
  have hsymm : τ.symm 0 = 0 := by rw [← hτ0, τ.symm_apply_apply, hτ0]
  have harea : (ξ x).areaTime := hx ▸ hc.1.2.2
  have hwalk : walk k η 0 = walk k (ctr k (g x)) 0 := by
    funext i
    rw [hηξ, walk_retime k harea τ.symm 0 i, hsymm, ← hx]
  have hhalf : ∀ e, halfImage η 0 e = halfImage (ctr k (g x)) 0 e := fun e => by
    rw [hηξ, halfImage_retime _ _ hsymm, ← hx]
  have hwalls : ∀ e : Side, halfWalls e q.2 = fun s => walk k η 0 (e.select s.opp s) := by
    intro e
    funext s
    cases e <;> cases s <;> rfl
  have htr : ∀ e : Side,
      (walk k η 0 (e.select Side.left.opp .left)).trace ∪
          (walk k η 0 (e.select Side.right.opp .right)).trace
        = (walk k η 0 .left).trace ∪ (walk k η 0 .right).trace := by
    intro e
    cases e
    · exact union_comm _ _
    · rfl
  have hsep : Separated (halfWalls e q.2) := by
    rw [hwalls]
    exact separated_walks hG h0 (fun s => e.select s.opp s) fun s => by cases e <;> cases s <;> rfl
  have hdiff := diff_walks hG h0
  rw [← hkk] at hdiff
  -- a component of a half is a component of the complement of the walls
  have hcomp : ∀ (e : Side) (U : Set Sph), IsComp (onSphere (win (halfImage η 0 e))) U →
      IsComp (planeRegion \ ((walk k η 0 .left).trace ∪ (walk k η 0 .right).trace)) U := by
    intro e U hU
    rw [hdiff]
    have hint : ∀ e : Side, interior (halfImage η 0 e) ⊆ (MoT.Sfc.cut η 0)ᶜ := by
      intro e z hz hcut
      refine disjoint_left.1 (disjoint_interior_past hcl.1 hcl.2.1.1 e) hz ?_
      cases e
      exacts [hcut.2, hcut.1]
    obtain ⟨z, hz, hUz⟩ := hU
    have hzU : z ∈ U := hUz ▸ mem_connectedComponentIn hz
    have hUsub : U ⊆ pt '' (MoT.Sfc.cut η 0)ᶜ :=
      hUz ▸ (connectedComponentIn_subset _ _).trans (image_mono (hint e))
    have hUc : IsPreconnected U := hUz ▸ isPreconnected_connectedComponentIn
    set C := connectedComponentIn (pt '' (MoT.Sfc.cut η 0)ᶜ) z with hC'
    have hUC : U ⊆ C := hUc.subset_connectedComponentIn hzU hUsub
    have hCc : IsComp (pt '' (MoT.Sfc.cut η 0)ᶜ) C := ⟨z, hUsub hzU, rfl⟩
    obtain ⟨e', he', -⟩ := existsUnique_half hcl.1 hcl.2.1 hcl.2.2 hCc
    obtain ⟨z', hz', hCz'⟩ := he'
    have hCsub : C ⊆ onSphere (win (halfImage η 0 e')) := hCz' ▸ connectedComponentIn_subset _ _
    have hee : e' = e := by
      by_contra hne
      have hop : e' = e.opp := by cases e <;> cases e' <;> first | rfl | exact absurd rfl hne
      obtain ⟨a, ha, haz⟩ := hz
      obtain ⟨b, hb, hbz⟩ := hCsub (hUC hzU)
      have hab : b = a := OnePoint.coe_injective (hbz.trans haz.symm)
      subst hab
      refine disjoint_left.1 (disjoint_interior_past hcl.1 hcl.2.1.1 e) ha ?_
      rw [← hop]
      exact interior_subset hb
    subst hee
    have hCU : C ⊆ U := by
      have h1 : C ⊆ connectedComponentIn (onSphere (win (halfImage η 0 e'))) z :=
        isPreconnected_connectedComponentIn.subset_connectedComponentIn
          (mem_connectedComponentIn (hUsub hzU)) hCsub
      rw [← hUz] at h1
      exact h1
    exact ⟨z, hUsub hzU, (Subset.antisymm hUC hCU).trans hC'⟩
  have forward : ∀ (e : Side) (U : Set Sph), IsComp (onSphere (win (halfImage η 0 e))) U →
      ∃ p, IsPiece planeRegion (halfWalls e q.2) p ∧ p.U = U := by
    intro e U hU
    have h2 := hcomp e U hU
    rw [hwalk] at h2
    rw [hhalf] at hU
    rw [hwalls, hwalk]
    exact hp e U hU h2
  refine ⟨forward e U, ?_⟩
  rintro ⟨p, hpP, rfl⟩
  have h1 : IsComp (pt '' (MoT.Sfc.cut η 0)ᶜ) p.U := by
    have h2 := hpP.1
    rw [hwalls] at h2
    have h3 : IsComp (planeRegion \ ((walk k η 0 (e.select Side.left.opp .left)).trace ∪
        (walk k η 0 (e.select Side.right.opp .right)).trace)) p.U := h2
    rw [htr, hdiff] at h3
    exact h3
  obtain ⟨e', he', -⟩ := existsUnique_half hcl.1 hcl.2.1 hcl.2.2 h1
  by_cases hee : e' = e
  · exact hee ▸ he'
  · exfalso
    have hop : e' = e.opp := by cases e <;> cases e' <;> first | rfl | exact absurd rfl hee
    obtain ⟨p', hp', hpU⟩ := forward e' p.U he'
    have hflip : halfWalls e' q.2 = fun s => halfWalls e q.2 s.opp := by
      rw [hop]
      funext s
      cases e <;> cases s <;> rfl
    rw [hflip] at hp'
    exact no_flip hsep hpP hp' hpU.symm

end MoT.Pf.S19_N1
