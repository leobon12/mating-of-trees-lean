/-
19.N19.5: the length of a walk `B` up to a time `M` is the length `Lam` of the arc `α` which is that part of `B` seen in
the chart `f`, read in the field of the chart.  What is used of the field is the rule of the length in every chart of a
shore of `B`; what is used of `B` is that its length has no atoms and gives no mass to the times before `M` at which `B`
is outside the domain of the chart.
-/
import MoT.Anc3Test
import MoT.Pf.S19_N5lb
import MoT.Pf.S19_N5lc
import IGBlueprint.Lib.N23_1PrefixCharts
import IGBlueprint.Lib.HydroBdry

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.Pf.S19_N5ld

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5la MoT.Pf.S19_N5lb
open IGBlueprint.Lib.HydroBdry (T mulH mulH_pt T_pt T_image_half mem_H_ne isRegion_half' extended_comp)

local notation "I₀" => unitInterval

/-! ### Small facts on maps of the half plane -/

theorem contvalueb (w : ℂ) : ContinuousAt value (pt w) :=
  (OnePoint.isOpenEmbedding_coe.continuousAt_iff).1 continuousAt_id

theorem pt_clb {z : ℂ} (hz : 0 ≤ z.im) : pt z ∈ closure half := by
  have h1 : z ∈ closure {w : ℂ | 0 < w.im} := by
    rw [Complex.closure_setOf_lt_im]; exact hz
  exact image_closure_subset_closure_image (f := pt) (s := {w : ℂ | 0 < w.im}) OnePoint.continuous_coe
    (mem_image_of_mem _ h1)

theorem tendsto_bdryb {G : SphereMap} (hG : ContinuousOn G (closure half)) {s : Set ℂ} (hs : ∀ z ∈ s, 0 < z.im)
    {z : ℂ} (hz : 0 ≤ z.im) : Tendsto (fun w => G (pt w)) (𝓝[s] z) (𝓝 (G (pt z))) := by
  refine (hG (pt z) (pt_clb hz)).tendsto.comp (tendsto_nhdsWithin_iff.2
    ⟨OnePoint.continuous_coe.continuousAt.continuousWithinAt, ?_⟩)
  filter_upwards [self_mem_nhdsWithin] with w hw
  exact pt_clb (hs w hw).le

theorem pt_coordb {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V) {z : ℂ} (hz : 0 < z.im) :
    pt (localCoord f z) = f (pt z) ∧ f (pt z) ∈ V := by
  have h1 : f (pt z) ∈ V := hf.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
  exact ⟨IGBlueprint.Lib.N14_2Fin.pt_value_eq (fun h => hpole (h ▸ h1)), h1⟩

theorem coord_injb {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V) :
    InjOn (localCoord f) {z : ℂ | 0 < z.im} := by
  intro a ha b hb h
  have h1 : f (pt a) = f (pt b) := by
    rw [← (pt_coordb hf hpole ha).1, ← (pt_coordb hf hpole hb).1, h]
  exact OnePoint.coe_injective (hf.1.2.2.1.injOn ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h1)

theorem coord_diffb {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V) :
    DifferentiableOn ℂ (localCoord f) {z : ℂ | 0 < z.im} := fun z hz =>
  (hf.1.2.2.2.2 z ⟨z, hz, rfl⟩ fun h => hpole (h ▸ (pt_coordb hf hpole hz).2)).differentiableWithinAt

theorem coord_confb {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V) :
    Conf (localCoord f) hWin (⊤ : Window) :=
  ⟨coord_diffb hf hpole, coord_injb hf hpole, fun _ _ => trivial⟩

/-- The field in a chart, read through two maps of the plane which agree. -/
theorem chg_eqb (γ : ℝ) (V : Window) {U : Window} {φ φ' : ℂ → ℂ} (h : Fld U) (he : EqOn φ φ' (points V)) :
    chg γ V φ h = chg γ V φ' h := by
  refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h he fun z hz => ?_
  have hev : φ =ᶠ[𝓝 z] φ' := he.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)
  show Q γ * Real.log ‖deriv φ z‖ = Q γ * Real.log ‖deriv φ' z‖
  rw [hev.deriv_eq]

theorem isOpen_seenCb (α : Curve) (i : Side) : IsOpen (seenC α i) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro t ⟨y, r, F, u, hch, ht⟩
  refine mem_of_superset ((isOpen_imageb i isOpen_Ioo hch.cont hch.mono).mem_nhds ht) ?_
  exact fun s hs => ⟨y, r, F, u, hch, hs⟩

/-! ### The charts of the arc seen from the charts of the walk -/

section Key

variable {γ : ℝ} {h : PlaneField} {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V)
  {B α : Curve} {M : ℝ} (hM : M ∈ Ioo (0 : ℝ) 1) (hα : α.trace ⊆ closure half) {Ψ σ : ℝ → ℝ} (hΨc : Continuous Ψ)
  (hΨm : Monotone Ψ) (hΨr : ∀ t, Ψ t ∈ Icc 0 M) (hσs : StrictMonoOn σ (Ioo 0 M)) (hσm1 : MapsTo σ (Ioo 0 M) (Ioo 0 1))
  (hfα : ∀ t ∈ I₀, f (α.run t) = B.run (Ψ t)) (hσΨ : ∀ t ∈ I₀, B.run (Ψ t) ∈ V → σ (Ψ t) = t)
  (hΨσ : ∀ s ∈ Icc 0 M, Ψ (σ s) = s) (hσc : ∀ s ∈ Ioo 0 M, B.run s ∈ V → ContinuousAt σ s)
  (hσI : ∀ s, σ s ∈ I₀)

include hf hpole hM hα hσs hσm1 hfα hΨσ hσc hΨr in
/-- A time of `B` which a shore of `B` sees, and at which `B` is in `V`, is seen by a chart of the arc. -/
theorem seen_arcb (i : Side) {s : ℝ} (hs : s ∈ Ioo 0 M) (hsV : B.run s ∈ V) (hseen : s ∈ seen B i) :
    σ s ∈ seenC α i := by
  obtain ⟨G, K, v, hc, x0, hx0, rfl⟩ := hseen
  obtain ⟨W, hW, hG⟩ := hc.comp
  have hWB : W ⊆ B.traceᶜ := by
    obtain ⟨z, -, rfl⟩ := hW
    exact connectedComponentIn_subset _ _
  have hGx : G (pt x0) ∈ V := by
    have := hc.value x0 hx0
    change G (pt x0) = _ at this
    rw [this]; exact hsV
  -- a small half disk at `x0`
  have h1 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (x0 : ℂ), G (pt z) ∈ V := by
    have hcont : Tendsto (fun z => G (pt z)) (𝓝[{z : ℂ | 0 ≤ z.im}] (x0 : ℂ)) (𝓝 (G (pt x0))) := by
      refine (hG.2 (pt x0) (pt_clb (by simp))).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨OnePoint.continuous_coe.continuousAt.continuousWithinAt, ?_⟩)
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact pt_clb hw
    exact hcont (hf.1.2.1.1.mem_nhds hGx)
  obtain ⟨ρ1, hρ1, H1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  have h2 : ∀ᶠ x in 𝓝 x0, x ∈ K ∧ v x ∈ Ioo 0 M :=
    (hc.isOpen.eventually_mem hx0).and ((hc.cont.continuousAt (hc.isOpen.mem_nhds hx0)).eventually_mem
      (Ioo_mem_nhds hs.1 hs.2))
  obtain ⟨ρ2, hρ2, H2⟩ := Metric.eventually_nhds_iff.1 h2
  set ρ := min ρ1 ρ2 with hρ
  have hρ0 : 0 < ρ := lt_min hρ1 hρ2
  have hJ : ∀ x ∈ Ioo (x0 - ρ) (x0 + ρ), x ∈ K ∧ v x ∈ Ioo 0 M := fun x hx => by
    refine H2 ?_
    rw [Real.dist_eq, abs_lt]
    have := min_le_right ρ1 ρ2
    constructor <;> linarith [hx.1, hx.2]
  have hVx : ∀ x ∈ Ioo (x0 - ρ) (x0 + ρ), G (pt x) = B.run (v x) := fun x hx => hc.value x (hJ x hx).1
  have hGV : ∀ z : ℂ, z ∈ ball (x0 : ℂ) ρ → 0 ≤ z.im → G (pt z) ∈ V := fun z hz hzi =>
    H1 ⟨ball_subset_ball (min_le_left _ _) hz, hzi⟩
  have hxV : ∀ x ∈ Ioo (x0 - ρ) (x0 + ρ), B.run (v x) ∈ V := fun x hx => by
    rw [← hVx x hx]
    refine hGV _ ?_ (by simp)
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  set F : ℂ → ℂ := fun z => value (Function.invFunOn f half (G (pt z))) with hF
  have hFp : ∀ z ∈ hda x0 ρ, 0 < (F z).im ∧ f (pt (F z)) = G (pt z) := by
    intro z hz
    have hv : G (pt z) ∈ f '' half := by
      rw [hf.1.2.2.1.image_eq]; exact hGV z hz.1 (le_of_lt hz.2)
    obtain ⟨w, hw, hwe⟩ := Function.invFunOn_mem hv
    have he := Function.invFunOn_eq hv
    have : F z = w := by simp only [hF]; rw [← hwe]; rfl
    rw [this]
    exact ⟨hw, by rw [hwe]; exact he⟩
  have hGW : ∀ z ∈ hda x0 ρ, G (pt z) ∈ W := fun z hz => hG.1.2.2.1.mapsTo ⟨z, hz.2, rfl⟩
  have hGi : ∀ z ∈ hda x0 ρ, G (pt z) ≠ pole := fun z hz he =>
    hpole (he ▸ hGV z hz.1 (le_of_lt hz.2))
  have hGd : DifferentiableOn ℂ (localCoord G) (hda x0 ρ) := fun z hz =>
    (hG.1.2.2.2.2 z ⟨z, hz.2, rfl⟩ (hGi z hz)).differentiableWithinAt
  have hkey : ∀ z ∈ hda x0 ρ, F z ∈ {w : ℂ | 0 < w.im} ∧ localCoord f (F z) = localCoord G z := by
    intro z hz
    refine ⟨(hFp z hz).1, ?_⟩
    show value (f (pt (F z))) = value (G (pt z))
    rw [(hFp z hz).2]
  have hUo : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hch : Chart α i x0 ρ F (σ ∘ v) := by
    refine ⟨⟨?_, ?_, fun z hz => (hFp z hz).1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · exact invholob hUo (coord_diffb hf hpole) (coord_injb hf hpole) (isOpen_hda x0 ρ) hGd hkey
    · intro a ha b hb he
      have he' : F a = F b := he
      have h1 : G (pt a) = G (pt b) := by rw [← (hFp a ha).2, ← (hFp b hb).2, he']
      exact OnePoint.coe_injective (hG.1.2.2.1.injOn ⟨a, ha.2, rfl⟩ ⟨b, hb.2, rfl⟩ h1)
    · intro x hx
      exact ((hσc _ (hJ x hx).2 (hxV x hx)).comp (f := v)
        (hc.cont.continuousAt (hc.isOpen.mem_nhds (hJ x hx).1))).continuousWithinAt
    · have hm := side_monob i hc.mono (t := Ioo (x0 - ρ) (x0 + ρ)) (fun x hx => (hJ x hx).1)
      cases i
      · have hm : StrictMonoOn v (Ioo (x0 - ρ) (x0 + ρ)) := by simpa [Side.select] using hm
        simpa [Side.select] using hσs.comp hm fun x hx => (hJ x hx).2
      · have hm : StrictAntiOn v (Ioo (x0 - ρ) (x0 + ρ)) := by simpa [Side.select] using hm
        simpa [Side.select] using hσs.comp_strictAntiOn hm fun x hx => (hJ x hx).2
    · exact fun x hx => hσm1 (hJ x hx).2
    · rintro z hz ⟨t, ht, hte⟩
      have h1 : G (pt z) = B.run (Ψ t) := by
        rw [← (hFp z hz).2, ← hte]; exact hfα t ht
      refine hWB (hGW z hz) ⟨Ψ t, ⟨(hΨr t).1, (hΨr t).2.trans hM.2.le⟩, h1.symm⟩
    · intro x hx
      have hsx := (hJ x hx).2
      set t := σ (v x) with ht
      have htI : t ∈ I₀ := Ioo_subset_Icc_self (hσm1 hsx)
      have h1 : f (α.run t) = B.run (v x) := by
        rw [hfα t htI, hΨσ _ (Ioo_subset_Icc_self hsx)]
      have h2 : α.run t ∈ half := MoT.Pf.S19_N5rb.mem_half_of_mem hpole hf (hα ⟨t, htI, rfl⟩)
        (h1 ▸ hxV x hx)
      obtain ⟨w, hw, hwe⟩ := h2
      refine ⟨w, hw, hwe, ?_⟩
      refine invlimb hUo (coord_diffb hf hpole) (coord_injb hf hpole) hkey hw ?_
      have e1 : localCoord f w = value (B.run (v x)) := by
        show value (f (pt w)) = _
        rw [hwe, h1]
      have e2 : G (pt x) = pt (localCoord f w) := by
        rw [hVx x hx, e1]
        exact (IGBlueprint.Lib.N14_2Fin.pt_value_eq (fun he => hpole (he ▸ hxV x hx))).symm
      have h3 := tendsto_bdryb (G := G) hG.2 (s := hda x0 ρ) (fun z hz => hz.2) (z := (x : ℂ)) (by simp)
      rw [e2] at h3
      exact (contvalueb _).tendsto.comp h3
  exact ⟨x0, ρ, F, σ ∘ v, hch, x0, ⟨by linarith, by linarith⟩, rfl⟩

end Key

end MoT.Pf.S19_N5ld
