/-
The contacts of the walks of two points, in one shore chart. The walk of a point is the curve of a flow line of the plane
field, and its contacts are contacts of the two lines: at a contact the lines neither go on together nor arrived together.
The null statement for the contacts of two lines then applies to every shore chart of the walk.
-/
import MoT.Pf.S18_N5sh
import MoT.Pf.S18_N5e
import MoT.Pf.S18_N5b
import IGBlueprint.Lib.N29_11FinContact

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin
  IGBlueprint.Lib.N28_4Fin MoT.Pf.S18_N5
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

/-- Two lines which meet, and which obey the rule of their colours at all common points, make there a contact of lines. -/
lemma contact_of {x y : ℝ → ℂ} {z w : ℂ} (hx : Ridge x z) (hy : Ridge y w) {s t : ℝ} (h : x s = y t) (same : Prop)
    (hne : same → ¬ Mat x y s t) (hCR : same → ∀ s t, x s = y t → CR x y s t)
    (hout : ¬ same → ∀ s t, x s = y t → ¬ Co x y s t) : Contact x y s t := by
  by_cases hs : same
  · have h1 : ¬ Co x y s t := fun hco => hne hs (mat_of_rule hx hy (hCR hs) hco)
    exact ⟨h, h1, fun hco => h1 ((hCR hs s t h).keep hco)⟩
  · refine ⟨h, hout hs s t h, ?_⟩
    rintro ⟨u, hu, σ, h0, hσ⟩
    obtain ⟨v, hv1, hv2⟩ := exists_between hu
    have hm : ∀ r ∈ Icc (-v) s, -r ∈ Icc (-s) u := fun r hr => ⟨by linarith [hr.2], by linarith [hr.1]⟩
    have hF : Fol x y (-v) s (fun r => -σ (-r)) := by
      refine ⟨(hσ.cont.comp continuousOn_neg hm).neg, fun a ha b hb hab => ?_, fun r hr => ?_⟩
      · exact neg_lt_neg (hσ.mono (hm b hb) (hm a ha) (neg_lt_neg hab))
      · have := hσ.pos (-r) (hm r hr)
        simpa [neg] using this
    have hv : -v ∈ Icc (-v) s := ⟨le_rfl, by linarith⟩
    exact hout hs (-v) (-σ (-(-v))) (hF.pos _ hv).symm ⟨s, by linarith, _, rfl, hF⟩

/-- The contacts of two walks are contacts of their lines, read on the clock of the first. -/
lemma contacts_crv {x y : ℝ → ℂ} {z w : ℂ} (hx : Ridge x z) (hy : Ridge y w) (same : Prop)
    (hCR : same → ∀ s t, x s = y t → CR x y s t) (hout : ¬ same → ∀ s t, x s = y t → ¬ Co x y s t) :
    contacts (crv x z) (crv y w) same ⊆ ck hx '' {s | ∃ t, Contact x y s t} := by
  rintro a ⟨ha, b, hb, hab, hne⟩
  obtain ⟨s, rfl⟩ := exists_ck hx ha
  obtain ⟨t, rfl⟩ := exists_ck hy hb
  rw [run_ck, run_ck] at hab
  have e : x s = y t := OnePoint.coe_injective hab
  refine ⟨s, ⟨t, contact_of hx hy e same (fun hs hm => hne hs ?_) hCR hout⟩, rfl⟩
  exact ((mem_tailPairs hx hy).2 ⟨s, t, hm, rfl⟩).2.2

/-- The null statement for the contacts of the lines `x` and `y`, in every chart of the half-plane along `x`. -/
def LineNull (γ : ℝ) (x y : ℝ → ℂ) : Prop :=
  ∀ (R : Set ℝ), IsOpen R → ∀ (G : ℂ → ℂ) (J : Set ℝ) (ρ : ℝ → ℝ),
    DifferentiableOn ℂ G IGBlueprint.H → InjOn G IGBlueprint.H →
    ContinuousOn G (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' J) →
    IsOpen J → ContinuousOn ρ J → InjOn ρ J → (∀ a ∈ J, ρ a ∈ R → G a = x (ρ a)) →
    (∀ a ∈ IGBlueprint.H, ∀ r ∈ R, G a ≠ x r) →
    ∀ J₀ : Set ℝ, IsOpen J₀ → J ⊆ J₀ →
    ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J₀ (chg γ hWin G h') →
      qLenOn γ J (chg γ hWin G h') (J ∩ {a | ρ a ∈ R ∧ ∃ q, Contact x y (ρ a) q}) = 0

lemma contacts_chart {γ : ℝ} {x y : ℝ → ℂ} {z w : ℂ} (hx : Ridge x z) (hy : Ridge y w) (same : Prop)
    (hCR : same → ∀ s t, x s = y t → CR x y s t) (hout : ¬ same → ∀ s t, x s = y t → ¬ Co x y s t)
    (hL : LineNull γ x y) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart (crv x z) i F J u) :
    ∀ᵐ h' ∂coneField γ (4 - γ ^ 2), MoT.Anc.EdgeRule γ hWin J (chg γ hWin (localCoord F) h') →
      qLenOn γ J (chg γ hWin (localCoord F) h') (J ∩ u ⁻¹' contacts (crv x z) (crv y w) same) = 0 := by
  let e : ℝ ≃o Ioo (0 : ℝ) 1 := StrictMono.orderIsoOfSurjective (fun s => (⟨ck hx s, ck_mem hx s⟩ : Ioo (0 : ℝ) 1))
    (fun a b hab => ck_strictMono hx hab)
    (fun q => by
      obtain ⟨s, hs⟩ := exists_ck hx q.2
      exact ⟨s, Subtype.ext hs⟩)
  set ρ : ℝ → ℝ := fun a => if ha : u a ∈ Ioo (0 : ℝ) 1 then e.symm ⟨u a, ha⟩ else 0 with hρ
  have hρe : ∀ a (ha : a ∈ J), ρ a = e.symm ⟨u a, h.maps ha⟩ := fun a ha => dite_eq_left (h.maps ha)
  have hck : ∀ a ∈ J, ck hx (ρ a) = u a := fun a ha => by
    have h1 : e (ρ a) = ⟨u a, h.maps ha⟩ := by rw [hρe a ha]; exact e.apply_symm_apply _
    exact congrArg Subtype.val h1
  have hρc : ContinuousOn ρ J := by
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : J.domRestrict ρ = fun a : J => e.symm ⟨u a, h.maps a.2⟩ := funext fun a => hρe a a.2
    rw [h1]
    exact e.symm.toHomeomorph.continuous.comp
      ((continuousOn_iff_continuous_domRestrict.1 h.cont).subtype_mk _)
  have hρi : InjOn ρ J := fun a ha b hb hab => h.injOn ha hb (by rw [← hck a ha, ← hck b hb, hab])
  -- the chart
  obtain ⟨U, hU, ⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩⟩ := h.comp
  have hUsub : U ⊆ (crv x z).traceᶜ := by
    obtain ⟨z₀, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have htr : ∀ t ∈ unitInterval, (crv x z).run t ∈ (crv x z).trace := fun t ht => mem_image_of_mem _ ht
  have hpole : pole ∈ (crv x z).trace := run_one hx ▸ htr 1 ⟨zero_le_one, le_rfl⟩
  have hline : ∀ r, pt (x r) ∈ (crv x z).trace := fun r =>
    run_ck hx r ▸ htr _ (Ioo_subset_Icc_self (ck_mem hx r))
  have hm : ∀ {a : ℂ}, a ∈ IGBlueprint.H → pt a ∈ half := fun ha => ⟨_, ha, rfl⟩
  have hfin : ∀ p : Sph, p ≠ pole → p = pt (value p) := fun p hp => by
    induction p using OnePoint.rec with
    | infty => exact absurd rfl hp
    | coe q => rfl
  have hin : ∀ a ∈ IGBlueprint.H, F (pt a) = pt (localCoord F a) ∧ pt (localCoord F a) ∈ U := fun a ha => by
    have h1 : F (pt a) ∈ U := hbij.mapsTo (hm ha)
    have h2 : F (pt a) = pt (localCoord F a) := hfin _ fun hc => hUsub h1 (by rw [hc]; exact hpole)
    exact ⟨h2, h2 ▸ h1⟩
  have hreal : ∀ a ∈ J, F (pt (a : ℂ)) = pt (x (ρ a)) := fun a ha => by
    have h1 := h.value a ha
    rw [show realPt a = pt (a : ℂ) from rfl] at h1
    rw [h1, ← hck a ha, run_ck]
  have hGJ : ∀ a ∈ J, localCoord F a = x (ρ a) := fun a ha => by
    show value (F (pt (a : ℂ))) = _
    rw [hreal a ha]
    rfl
  have hd : DifferentiableOn ℂ (localCoord F) IGBlueprint.H := fun a ha =>
    (hdiff a (hm ha) (by rw [(hin a ha).1]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hi : InjOn (localCoord F) IGBlueprint.H := fun a ha b hb hab =>
    OnePoint.coe_injective (hbij.injOn (hm ha) (hm hb)
      (((hin a ha).1.trans (congrArg pt hab)).trans (hin b hb).1.symm))
  have hpt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe
  have hc : ContinuousOn (localCoord F) (IGBlueprint.H ∪ (fun r : ℝ => (r : ℂ)) '' J) := by
    have hsub : MapsTo pt (IGBlueprint.H ∪ (fun r : ℝ => (r : ℂ)) '' J) (closure half) := by
      rintro a (ha | ⟨r, -, rfl⟩)
      · exact subset_closure (hm ha)
      · refine map_mem_closure hpt (s := IGBlueprint.H) ?_ fun b hb => hm hb
        rw [show IGBlueprint.H = {b : ℂ | 0 < b.im} from rfl, Complex.closure_setOfPred_lt_im]
        exact (Complex.ofReal_im r).ge
    have h1 : ContinuousOn (F ∘ pt) (IGBlueprint.H ∪ (fun r : ℝ => (r : ℂ)) '' J) :=
      hcont.comp hpt.continuousOn hsub
    intro a ha
    have h2 : F (pt a) ≠ pole := by
      rcases ha with ha | ⟨r, hr, rfl⟩
      · rw [(hin a ha).1]; exact OnePoint.coe_ne_infty _
      · rw [hreal r hr]; exact OnePoint.coe_ne_infty _
    have h3 : ContinuousAt value (F (pt a)) := by
      rw [hfin _ h2]
      exact OnePoint.isOpenEmbedding_coe.continuousAt_iff.1 continuousAt_id
    exact h3.comp_continuousWithinAt (f := F ∘ pt) (h1 a ha)
  have hav : ∀ a ∈ IGBlueprint.H, ∀ r ∈ (univ : Set ℝ), localCoord F a ≠ x r := fun a ha r _ heq =>
    hUsub (hin a ha).2 (heq ▸ hline r)
  have key := hL univ isOpen_univ (localCoord F) J ρ hd hi hc h.isOpen hρc hρi (fun a ha _ => hGJ a ha) hav J h.isOpen
    subset_rfl
  filter_upwards [key] with h' hh' hr
  refine measure_mono_null (fun a ha => ?_) (hh' hr)
  obtain ⟨s, ⟨t, hst⟩, hs⟩ := contacts_crv hx hy same hCR hout ha.2
  have h1 : ρ a = s := (ck_strictMono hx).injective (by rw [hck a ha.1, hs])
  exact ⟨ha.1, mem_univ _, t, h1 ▸ hst⟩

end MoT.Pf.S18_N5s
