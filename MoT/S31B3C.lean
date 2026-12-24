import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S03S2A
import MoT.S34J1G
import MoT.S35S4BB

/-!
# Piece 31.B3, part C: the conformal identification of one exterior bead, on its closure

`exists_bead`: two charts `F'` of `U'` and `F` of `U`, which are continuous on the closed half-plane, `F'` injective there, `U` bounded, and an affine map
between them, give a map `ψ` which is continuous on the closure of `U'` and conformal from `U'` onto `U`. `bead_field`: it carries the field, if the
fields in the two charts agree. `outer_inj`: the chart of an exterior bead is injective.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.For MoT.Zip MoT.S28C1 MoT.S34J1

variable {γ : ℝ} {U U' : Set ℂ} {F F' : SphereMap} {α β : ℝ}

/-- The chart of a component outside a wall is injective on the closed half-plane. -/
theorem outer_inj {c : Curve} (h : WallShape c) {s : Side} {V : Region} (hV : Outer c s V) (hF : Extended F half V) : InjOn F (closure half) := by
  obtain ⟨q, hq, rfl⟩ := S28C3.comp_pocket (S28C3.wall_good h s) (((h.isWall s).2.2.2 V).2 hV).1
  refine chart_inj hF hq.2.2.2.2.1 ?_
  obtain ⟨z, -, e⟩ := hV.1
  rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem mem_shut {z : ℂ} {V : Set ℂ} (h : z ∈ closure V) : pt z ∈ closure (pt '' V) :=
  image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h)

theorem shut_no_pole {V : Set ℂ} (hV : Bornology.IsBounded V) : closure (pt '' V) = pt '' closure V := by
  refine Subset.antisymm (closure_minimal (image_mono subset_closure) ?_) (image_closure_subset_closure_image OnePoint.continuous_coe)
  exact (hV.isCompact_closure.image OnePoint.continuous_coe).isClosed

/-- **The identification of two disks, on the closure.** -/
theorem exists_bead (hF' : Extended F' half (pt '' U')) (hF : Extended F half (pt '' U)) (hi : InjOn F' (closure half))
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
  have hIc : ContinuousOn I (closure (pt '' U')) := by
    rw [N77_3Fin.closure_eq hF']; exact N14_1.continuousOn_inverseOn isClosed_closure.isCompact hF'.2 hi
  let G : ℂ → Sph := fun z => F (atInfinity (affChart α β) (I (pt z)))
  have hGc : ContinuousOn G (closure U') :=
    hF.2.comp (hAc.comp_continuousOn (hIc.comp OnePoint.continuous_coe.continuousOn fun z hz => mem_shut hz)) fun z hz => hA (hI (mem_shut hz)).1
  have hGv : ∀ z ∈ closure U', pt (value (G z)) = G z := fun z hz => N4_5.pt_value' (hfin _ (hA (hI (mem_shut hz)).1))
  have hspec : ∀ p ∈ closure half, ∀ z, pt z = F' p → pt (value (G z)) = F (atInfinity (affChart α β) p) := fun p hp z hz => by
    have h1 : pt z ∈ closure (pt '' U') := by rw [N77_3Fin.closure_eq hF', hz]; exact mem_image_of_mem _ hp
    have h2 : I (pt z) = p := hi (hI h1).1 hp ((hI h1).2.trans hz)
    show pt (value (F (atInfinity (affChart α β) (I (pt z))))) = _
    rw [h2]; exact N4_5.pt_value' (hfin _ (hA hp))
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

/-- What the identification does on the open bead. -/
theorem bead_conf (hF' : Extended F' half (pt '' U')) (hF : Extended F half (pt '' U)) (hUH' : U' ⊆ IGBlueprint.H) (hUH : U ⊆ IGBlueprint.H) (hα : 0 < α)
    {ψ g : ℂ → ℂ} (hg : DifferentiableOn ℂ g U') (hgb : BijOn g U' IGBlueprint.H) (hgi : ∀ z ∈ U', localCoord F' (g z) = z)
    (hψ : ∀ z ∈ U', ψ z = localCoord F (affChart α β (g z))) {h h' : HField}
    (hh : chg γ hWin (localCoord F') h' = chg γ hWin (affChart α β) (chg γ hWin (localCoord F) h)) :
    DifferentiableOn ℂ ψ U' ∧ BijOn ψ U' U ∧ restrictField (win U') h' = chg γ (win U') ψ h := by
  obtain ⟨⟨hd', hb'⟩, hl'⟩ := chart_local hF'
  obtain ⟨⟨hd, hb⟩, hl⟩ := chart_local hF
  have ha := S35S4B.confOnto_aff β hα
  have hc : Conf (localCoord F) hWin hWin := ⟨hd, hb.injOn, fun z hz => hUH (hb.mapsTo hz)⟩
  have hc' : Conf (localCoord F') hWin hWin := ⟨hd', hb'.injOn, fun z hz => hUH' (hb'.mapsTo hz)⟩
  have hsub : points (win U') ⊆ U' := fun z hz => interior_subset hz
  have hgc : Conf g (win U') hWin := ⟨hg.mono hsub, hgb.injOn.mono hsub, fun z hz => hgb.mapsTo (hsub hz)⟩
  have hle : win U' ≤ hWin := fun z hz => hUH' (hsub hz)
  refine ⟨?_, ?_, ?_⟩
  · exact (hd.comp (ha.1.comp hg hgb.mapsTo) fun z hz => ha.2.mapsTo (hgb.mapsTo hz)).congr hψ
  · exact (hb.comp (ha.2.comp hgb)).congr fun z hz => (hψ z hz).symm
  · have h1 := congrArg (chg γ (win U') g) hh
    rw [chg_comp γ hc ha.conf, chg_comp γ hc' hgc, chg_comp γ (hc.comp ha.conf) hgc] at h1
    rw [← S03S2.chg_incl γ hle]
    have e1 : EqOn (localCoord F' ∘ g) id (points (win U')) := fun z hz => hgi z (hsub hz)
    have e2 : EqOn ((localCoord F ∘ affChart α β) ∘ g) ψ (points (win U')) := fun z hz => (hψ z (hsub hz)).symm
    rw [← S03S2.chg_congr' γ e1, ← S03S2.chg_congr' γ e2]
    exact h1

end MoT.S31B3
