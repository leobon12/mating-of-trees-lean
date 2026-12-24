import MoT.S31B1U
import MoT.S31B1Q
import MoT.S31B1S
import MoT.S31B3C
import MoT.S31B3D

/-!
# Piece 31.B1, part V: the map on the chord (deterministic)

`Both`: two good samples, where the forests of the second one are those of the first one after `u`, and its beads lie in beads of the first
(`Inside`). `onChord` is the map which carries the chord of `x'` to the chord of `x` after `u`, at equal times: it is well defined and continuous.
`exists_shut`: the identification of two disks on their closures, if the charts of the first one glue no more boundary points than those of the second.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31 MoT.S28C1 MoT.S33J1 MoT.S31B3 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {d d' : CutData} {φ φ' : Side → Pos → Pos} {v w : ℝ≥0}

/-- Two good samples; the second one has the forests of the first one after `u`, and its beads lie in the beads of the first one. -/
structure Both (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (d d' : CutData) (φ φ' : Side → Pos → Pos) : Prop where
  smp : Smp γ x (Zip.qnt γ x) (natClock γ x) d φ
  smp' : Smp γ x' (Zip.qnt γ x') (natClock γ x') d' φ'
  fine : S29N1.Fine γ x
  fine' : S29N1.Fine γ x'
  ready : Ready γ x u
  ready' : Ready γ x' u
  shift : ∀ e, forestOf γ x' e = shiftForest u (forestOf γ x e)
  inside : ∀ k, (mid γ (one x') k).isSome → Inside γ u (mid γ (one x)) (mid γ (one x')) φ φ' k

/-- The map on the chord: from the point of time `v` to the one of time `u + v`. -/
def onChord (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (z : ℂ) : ℂ :=
  if h : ∃ v, (capOf x'.2).η (Zip.qnt γ x' v) = z then (capOf x.2).η (Zip.qnt γ x (u + h.choose)) else 0

namespace Both

variable (B : Both γ x x' u d d' φ φ')
include B

theorem at_time (v : ℝ≥0) : onChord γ x x' u ((capOf x'.2).η (Zip.qnt γ x' v)) = (capOf x.2).η (Zip.qnt γ x (u + v)) := by
  have h : ∃ w, (capOf x'.2).η (Zip.qnt γ x' w) = (capOf x'.2).η (Zip.qnt γ x' v) := ⟨v, rfl⟩
  unfold onChord
  rw [dite_eq_left h]
  exact (same_iff B.smp.glue B.fine).2 (shift_visit (fun s => (B.fine.good s).1) B.shift ((same_iff B.smp'.glue B.fine').1 h.choose_spec))

/-- The same in capacity time. -/
theorem at_cap (t : ℝ≥0) : onChord γ x x' u ((capOf x'.2).η t) = (capOf x.2).η (Zip.qnt γ x (u + natClock γ x' t)) := by
  have h := B.at_time (natClock γ x' t)
  rwa [B.ready'.clock.2.2.2] at h

theorem chord_cont : ContinuousOn (onChord γ x x' u) (range (capOf x'.2).η) := by
  have hc : Continuous (capOf x'.2).η := S29N0.eta_cont B.ready'.drives
  have hp : IsProperMap (capOf x'.2).η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hc, ?_⟩
    have hD := B.ready'.drives
    rw [cocompact_eq_atTop]
    exact (S29N0.tendsto_pole _).1 (hD.gen.2.2.2 hD.life)
  have hN : Continuous (natClock γ x') := by
    have h1 := B.smp'.glue.time
    let e : ℝ≥0 ≃o ℝ≥0 := StrictMono.orderIsoOfRightInverse _ B.ready'.clock.1 _ B.ready'.clock.2.2.1
    exact e.continuous
  have hf : Continuous fun t => onChord γ x x' u ((capOf x'.2).η t) := by
    simp only [B.at_cap]
    exact (S29N0.eta_cont B.ready.drives).comp (B.smp.glue.time.cont.comp (continuous_const.add hN))
  refine continuousOn_iff_isClosed.2 fun C hC => ⟨(capOf x'.2).η '' ((fun t => onChord γ x x' u ((capOf x'.2).η t)) ⁻¹' C),
    hp.isClosedMap _ (hC.preimage hf), ?_⟩
  ext z
  constructor
  · rintro ⟨h1, t, rfl⟩; exact ⟨⟨t, h1, rfl⟩, t, rfl⟩
  · rintro ⟨⟨t, h1, rfl⟩, h2⟩; exact ⟨h1, h2⟩

end Both

/-! ## Two disks -/

variable {U U' : Set ℂ} {F F' : SphereMap} {α β : ℝ}

/-- The identification of two disks, on the closure (`S31B3.exists_bead`, where the first chart need not be injective on the boundary). -/
theorem exists_shut (hF' : Extended F' half (pt '' U')) (hF : Extended F half (pt '' U))
    (hi : ∀ p ∈ closure half, ∀ q ∈ closure half, F' p = F' q → F (atInfinity (affChart α β) p) = F (atInfinity (affChart α β) q))
    (hU : Bornology.IsBounded U) (hα : 0 < α) :
    ∃ ψ : ℂ → ℂ, ContinuousOn ψ (closure U') ∧
      (∀ p ∈ closure half, ∀ z, pt z = F' p → pt (ψ z) = F (atInfinity (affChart α β) p)) ∧
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g U' ∧ BijOn g U' IGBlueprint.H ∧ (∀ z ∈ U', localCoord F' (g z) = z) ∧
        ∀ z ∈ U', ψ z = localCoord F (affChart α β (g z)) := by
  have hA := S35S4B.affSph_closed β hα
  have hAc := S35S4B.continuous_affSph β hα
  obtain ⟨⟨hd', hb'⟩, hl'⟩ := chart_local hF'
  obtain ⟨⟨hd, hb⟩, hl⟩ := chart_local hF
  have hfin : ∀ p ∈ closure half, F p ≠ pole := fun p hp h => by
    have h1 : F p ∈ closure (pt '' U) := by rw [N77_3Fin.closure_eq hF]; exact mem_image_of_mem _ hp
    rw [shut_no_pole hU, h] at h1
    obtain ⟨w, -, hw⟩ := h1
    exact OnePoint.coe_ne_infty w hw
  let I : SphereMap := InverseOn F' (closure half)
  have hI : ∀ {y}, y ∈ closure (pt '' U') → I y ∈ closure half ∧ F' (I y) = y := fun hy =>
    N14_1.inverseOn_spec (by rw [← N77_3Fin.closure_eq hF']; exact hy)
  let G : ℂ → Sph := fun z => F (atInfinity (affChart α β) (I (pt z)))
  have hG : ∀ p ∈ closure half, ∀ z, pt z = F' p → z ∈ closure U' ∧ G z = F (atInfinity (affChart α β) p) := fun p hp z hz => by
    have h1 : pt z ∈ closure (pt '' U') := by rw [N77_3Fin.closure_eq hF', hz]; exact mem_image_of_mem _ hp
    exact ⟨S33P4.closure_plane h1, hi _ (hI h1).1 p hp ((hI h1).2.trans hz)⟩
  have hGc : ContinuousOn G (closure U') := by
    have hc : ContinuousOn (fun p => F (atInfinity (affChart α β) p)) (closure half) := hF.2.comp hAc.continuousOn hA
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    obtain ⟨D, hD, e⟩ := continuousOn_iff_isClosed.1 hc C hC
    have hK : IsCompact (F' '' (D ∩ closure half)) :=
      ((isClosed_closure.isCompact).inter_left hD).image_of_continuousOn (hF'.2.mono inter_subset_right)
    refine ⟨pt ⁻¹' (F' '' (D ∩ closure half)), hK.isClosed.preimage OnePoint.continuous_coe, ?_⟩
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := hI (mem_shut h2)
      have h4 : I (pt z) ∈ D ∩ closure half := by rw [← e]; exact ⟨h1, h3.1⟩
      exact ⟨⟨_, h4, h3.2⟩, h2⟩
    · rintro ⟨⟨p, hp, h1⟩, h2⟩
      refine ⟨?_, h2⟩
      show G z ∈ C
      rw [(hG p hp.2 z h1.symm).2]
      rw [← e] at hp; exact hp.1
  have hGv : ∀ z ∈ closure U', pt (value (G z)) = G z := fun z hz => N4_5.pt_value' (hfin _ (hA (hI (mem_shut hz)).1))
  have hspec : ∀ p ∈ closure half, ∀ z, pt z = F' p → pt (value (G z)) = F (atInfinity (affChart α β) p) := fun p hp z hz => by
    rw [hGv z (hG p hp z hz).1, (hG p hp z hz).2]
  refine ⟨fun z => value (G z), ?_, hspec, Function.invFunOn (localCoord F') IGBlueprint.H, ?_, ?_, ?_, ?_⟩
  · have hop : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
    exact hop.isInducing.continuousOn_iff.2 (hGc.congr fun z hz => hGv z hz)
  · intro z hz
    have hinv := hb'.invOn_invFunOn
    have hB : BijOn (Function.invFunOn (localCoord F') IGBlueprint.H) U' IGBlueprint.H := (bijOn_comm hinv).2 hb'
    have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWin.isOpen hd' hb'.injOn (hB.mapsTo hz)
    rw [hinv.2 hz] at h1
    exact h1.differentiableAt.differentiableWithinAt
  · exact (bijOn_comm hb'.invOn_invFunOn).2 hb'
  · exact fun z hz => hb'.invOn_invFunOn.2 hz
  · intro z hz
    have h1 : Function.invFunOn (localCoord F') IGBlueprint.H z ∈ IGBlueprint.H := ((bijOn_comm hb'.invOn_invFunOn).2 hb').mapsTo hz
    have h2 := hspec (pt (Function.invFunOn (localCoord F') IGBlueprint.H z)) (subset_closure (mem_image_of_mem _ h1)) z
      (by rw [hl' _ h1, hb'.invOn_invFunOn.2 hz])
    refine S33P4.pt_inj (h2.trans ?_)
    exact hl _ (S35S4B.aff_mem hα h1)

end MoT.S31B1
