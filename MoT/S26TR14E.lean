import IGBlueprint.S64Turn
import MoT.S26DU
import MoT.S26FA
import MoT.S25FL4A

/-!
# 26.Tr14, part E: the component as the interior of its interval, and two charts of it (deterministic)

`two_charts`: two closed charts of one domain with the same point at the root differ by an affine map. It is used twice: for the timed disk of a gap and
the chart `F ∘ φ` of the component in the plane, and for two charts `φ`, `φ'` of the component in the bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real

namespace MoT.S26TR14

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sec25Comp MoT.S26DU

/-! ## The component is the interior of the image of its interval -/

theorem component_eq {η : Contour} (hη : Continuous η.η) (hs : Function.Surjective η.η) {μ : Measure ℂ} (hμ : MeasureTime μ η) {a b : ℝ} (hab : a < b)
    {O K : Set Sph} (hO : IsOpen O) (hp : pole ∉ O) (hin : ∀ t, pt (η.η t) ∈ O → t ∈ Icc a b) (hK : (fun t => pt (η.η t)) '' Icc a b = K)
    (hKO : K ⊆ closure O) (hfr : ∀ y ∈ frontier O, ∃ u, b ≤ u ∧ pt (η.η u) = y) : onSphere (win (η.interval a b)) = O := by
  have hvis : ∀ u, η.η u ∈ interior (η.interval a b) → u ∈ Icc a b := fun u hu =>
    S26F.visit_inside one_pos hη (fun s t hst => by rw [one_mul]; exact hμ s t hst) hab hu
  apply Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hz : z ∈ interior (η.interval a b) := hz
    by_contra hn
    obtain ⟨t, ht, rfl⟩ := interior_subset hz
    have h1 : pt (η.η t) ∈ frontier O := by
      rw [hO.frontier_eq]
      exact ⟨hKO (hK ▸ ⟨t, ht, rfl⟩), hn⟩
    obtain ⟨u, hu, hu'⟩ := hfr _ h1
    have hu' : η.η u = η.η t := OnePoint.coe_injective hu'
    rw [← hu'] at hz
    have h2 : ∀ᶠ w in 𝓝 u, w ≤ b := by
      filter_upwards [(isOpen_interior.preimage hη).mem_nhds hz] with w hw using (hvis w hw).2
    obtain ⟨w, hw, hw'⟩ := (h2.filter_mono nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : Ioi u ∈ 𝓝[>] u)).exists
    exact (hu.trans_lt hw').not_ge hw
  · intro p hp'
    induction p using OnePoint.rec with
    | infty => exact absurd hp' hp
    | coe z =>
      refine ⟨z, ?_, rfl⟩
      show z ∈ interior (η.interval a b)
      refine mem_interior.2 ⟨pt ⁻¹' O, fun w hw => ?_, hO.preimage OnePoint.continuous_coe, hp'⟩
      obtain ⟨t, rfl⟩ := hs w
      exact ⟨t, hin t hw, rfl⟩

/-! ## Two charts -/

/-- Two closed charts of a domain in the plane. -/
theorem two_charts {G G' : SphereMap} {U : Set ℂ} (hG : Extended G half (pt '' U)) (hG' : Extended G' half (pt '' U)) :
    ∃ S : Sph ≃ₜ Sph, MapsTo S half half ∧ (∀ p ∈ half, G p = G' (S p)) ∧
      (S pole = pole → ∃ c t : ℝ, 0 < c ∧ ∀ x : ℝ, S (realPt x) = realPt (c * x + t)) := by
  obtain ⟨k, l⟩ := S34J1.chart_local hG
  obtain ⟨k', l'⟩ := S34J1.chart_local hG'
  obtain ⟨p, m, r, s, hdet, hE⟩ := S34J1.mob_between k' k
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hM : ∀ z ∈ IGBlueprint.H, QuantumZipper.CA.realMobius p m r s z ∈ IGBlueprint.H := fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz
  refine ⟨S, ?_, ?_, fun h0 => ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, hM z hz, (hS z hz).symm⟩
  · rintro _ ⟨z, hz, rfl⟩
    rw [hS z hz, l z hz, l' _ (hM z hz), hE hz]; rfl
  · obtain ⟨c, t, hc, hA⟩ := affine_of_pole hdet hS h0
    refine ⟨c, t, hc, fun x => ?_⟩
    have h1 : IsClosed {z : ℂ | S (pt z) = pt (MoT.Pf.S24_N10.chart c t z)} := isClosed_eq (S.continuous.comp OnePoint.continuous_coe)
      (OnePoint.continuous_coe.comp (by unfold MoT.Pf.S24_N10.chart; fun_prop))
    have h2 : (x : ℂ) ∈ closure IGBlueprint.H := N47_2FinLaw.cl_iff.2 (by simp)
    have h3 : S (pt (x : ℂ)) = pt (MoT.Pf.S24_N10.chart c t x) := closure_minimal (fun z hz => hA z hz) h1 h2
    rw [realPt, h3, realPt]; congr 1; simp [MoT.Pf.S24_N10.chart]

/-- Two closed charts of a domain in the closed half-plane with the same root differ by an affine map, up to the boundary. -/
theorem same_root {φ φ' : SphereMap} {V : Region} (hV : V ⊆ half) (h : Extended φ half V) (h' : Extended φ' half V) (hi : InjOn φ (closure half))
    (hp : pole ∈ closure half) (h0 : φ' pole = φ pole) : ∃ c t : ℝ, 0 < c ∧ ∀ x : ℝ, φ' (realPt x) = φ (realPt (c * x + t)) := by
  obtain ⟨U, rfl⟩ : ∃ U : Set ℂ, V = pt '' U := ⟨pt ⁻¹' V, by
    rw [image_preimage_eq_of_subset]; exact hV.trans (image_subset_range _ _)⟩
  obtain ⟨S, hS, hE, hA⟩ := two_charts h' h
  have hSc : MapsTo S (closure half) (closure half) := hS.closure S.continuous
  have hEc : EqOn φ' (φ ∘ S) (closure half) :=
    EqOn.of_subset_closure (s := half) hE h'.2 (h.2.comp S.continuous.continuousOn hSc) subset_closure subset_rfl
  obtain ⟨c, t, hc, hx⟩ := hA (hi (hSc hp) hp ((hEc hp).symm.trans h0))
  exact ⟨c, t, hc, fun x => by rw [hEc (N9_8.realPt_mem_closure_half x)]; show φ (S _) = _; rw [hx]⟩

theorem goes_same {φ φ' : SphereMap} {c t : ℝ} (hc : 0 < c) (H : ∀ x : ℝ, φ' (realPt x) = φ (realPt (c * x + t))) {s : Side} {Γ : Curve}
    (h : s.select (GoesCw Γ φ') (GoesCcw Γ φ')) : s.select (GoesCw Γ φ) (GoesCcw Γ φ) := by
  have e : ∀ x : ℝ, φ (realPt x) = φ' (realPt ((x - t) / c)) := fun x => by
    rw [H, mul_div_cancel₀ _ hc.ne', sub_add_cancel]
  have l : ∀ x y : ℝ, x < y → (x - t) / c < (y - t) / c := fun x y hxy => (div_lt_div_iff_of_pos_right hc).2 (by linarith)
  cases s
  · intro x y hxy hx hy
    rw [e] at hx hy ⊢; rw [e x]
    exact h _ _ (l x y hxy) hx hy
  · intro x y hxy hx hy
    rw [e] at hx hy ⊢; rw [e y]
    exact h _ _ (l x y hxy) hx hy

/-! ## The timed disk in the chart of the component -/

/-- **The curve of the bead in terms of the timed disk of the gap**: `β (a + u) = φ (S (q u))` with `S` affine. `F ∘ φ` is a chart of the image. -/
theorem disk_in_bead {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk} (H : IsTimedDisk γ h η a b q) {F φ : SphereMap} {D V : Region}
    {β : ℝ → Sph} (hβ : Continuous β) (hF : Extended F half D) (hD : pole ∉ D) (hV : V ⊆ half) (hφ : Extended φ half V)
    (hi : InjOn φ (closure half)) (hp : pole ∈ closure half) (hEq : onSphere (win (η.interval a b)) = F '' V)
    (hin : ∀ u, β u ∈ closure half) (hl : ∀ u ∈ Icc a b, F (β u) = pt (η.η u)) (h0 : β a = φ pole) :
    ∃ c t : ℝ, 0 < c ∧ ∀ (u : ℝ≥0) (x : ℝ), (u : ℝ) ≤ b - a → q.2 u = realPt x → β (a + u) = φ (realPt (c * x + t)) := by
  obtain ⟨G, hG, -, hc⟩ := H.chart
  have hVo : IsOpen V := hφ.1.2.1.1
  obtain ⟨hFi, hFo⟩ := S25FL4.plane_open hF hD hV hVo
  -- the composed chart
  have hG' : Extended (F ∘ φ) half (F '' V) := by
    obtain ⟨E, rfl⟩ : ∃ U : Set ℂ, V = pt '' U := ⟨pt ⁻¹' V, by
      rw [image_preimage_eq_of_subset]; exact hV.trans (image_subset_range _ _)⟩
    have hE : E ⊆ IGBlueprint.H := fun z hz => by
      obtain ⟨w, hw, e⟩ := hV (mem_image_of_mem pt hz)
      rwa [← OnePoint.coe_injective e]
    exact N50_2Fin.ext_comp hE hφ hF.2 (fun z hz hne => hF.1.2.2.2.2 z ⟨z, hz, rfl⟩ hne) hFi.bijOn_image hFo
  have hU : onSphere (win (η.interval a b)) = pt '' points (win (η.interval a b)) := rfl
  rw [← hEq] at hG'
  obtain ⟨S, hS, hE, hA⟩ := two_charts (U := points (win (η.interval a b))) hG hG'
  have hSc : MapsTo S (closure half) (closure half) := hS.closure S.continuous
  have hq : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u ∈ closure half := fun u hu => H.onto ▸ mem_image_of_mem _ hu
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a ↔ u ≤ (b - a).toNNReal := fun u =>
    (Real.le_toNNReal_iff_coe_le (sub_pos.2 H.lt).le).symm
  -- at the times inside
  have hvis : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u ∈ half → β (a + u) = φ (S (q.2 u)) := by
    intro u hu hu'
    have h1 : F (β (a + u)) = F (φ (S (q.2 u))) := by
      rw [hl _ ⟨by linarith [u.2], by linarith⟩, ← hc u hu, hE _ hu']; rfl
    have h2 : φ (S (q.2 u)) ∈ V := hφ.1.2.2.1.mapsTo (hS hu')
    exact hFi (S25FL4.plane_visits hF hV (hin _) (h1 ▸ mem_image_of_mem F h2)) h2 h1
  have hall : EqOn (fun u : ℝ≥0 => β (a + u)) (fun u => φ (S (q.2 u))) (Iic (b - a).toNNReal) := by
    have h1 : leb {u : ℝ≥0 | u ≤ (b - a).toNNReal ∧ u ∉ {u | q.2 u ∈ half}} = 0 := by
      have h2 := H.bdry
      simp only [hle] at h2
      exact h2
    refine EqOn.of_subset_closure (s := {u | q.2 u ∈ half} ∩ Iic (b - a).toNNReal) (fun u hu => hvis u ((hle u).2 hu.2) hu.1)
      (hβ.comp (continuous_const.add NNReal.continuous_coe)).continuousOn ?_ inter_subset_right
      (dense_times (Real.toNNReal_pos.2 (sub_pos.2 H.lt)) h1)
    exact hφ.2.comp (S.continuous.comp q.2.continuous).continuousOn fun u hu => hSc (hq u ((hle u).2 hu))
  have hroot : S pole = pole := by
    have h1 : β (a + (0 : ℝ≥0)) = φ (S (q.2 0)) := hall (show (0 : ℝ≥0) ≤ _ from zero_le)
    rw [H.start, NNReal.coe_zero, add_zero, h0] at h1
    exact hi (hSc hp) hp h1.symm
  obtain ⟨c, t, hc0, hx⟩ := hA hroot
  refine ⟨c, t, hc0, fun u x hu e => ?_⟩
  have h1 : β (a + u) = φ (S (q.2 u)) := hall ((hle u).1 hu)
  rw [h1, e, hx]

/-! ## The order of the boundary points -/

/-- The points at the lengths `0 < v < v' < l` are on the line, in this order. -/
theorem bdryPt_mono {γ : ℝ} {g : HField} {l : ℝ} (hl : For.rootLen γ g univ = ENNReal.ofReal l) {v v' : ℝ} (hv : 0 < v) (hvv : v < v')
    (hv' : v' < l) : ∃ x x' : ℝ, x ≤ x' ∧ For.bdryPt γ g v = realPt x ∧ For.bdryPt γ g v' = realPt x' := by
  have hl0 : 0 < l := hv.trans (hvv.trans hv')
  have hlt : ∀ w, w < l → ENNReal.ofReal w < For.rootLen γ g univ := fun w hw => by rw [hl]; exact (ENNReal.ofReal_lt_ofReal_iff hl0).2 hw
  have : IsFiniteMeasure (For.rootLen γ g) := ⟨by rw [hl]; exact ENNReal.ofReal_lt_top⟩
  refine ⟨_, _, ?_, ite_eq_left ⟨hv, hlt v (hvv.trans hv')⟩, ite_eq_left ⟨hv.trans hvv, hlt v' hv'⟩⟩
  refine csInf_le_csInf ?_ ?_ fun x hx => (ENNReal.ofReal_le_ofReal hvv.le).trans hx
  · have h0 : Tendsto (fun x : ℝ => For.rootLen γ g (Iic x)) atBot (𝓝 0) := by
      have := tendsto_measure_iInter_atBot (μ := For.rootLen γ g) (s := fun x : ℝ => Iic x) (fun x => measurableSet_Iic.nullMeasurableSet)
        monotone_Iic ⟨0, measure_ne_top _ _⟩
      rwa [iInter_Iic_eq_empty_iff.2 (by simp), measure_empty] at this
    obtain ⟨m, hm⟩ := (h0.eventually_lt_const (ENNReal.ofReal_pos.2 hv)).exists
    refine ⟨m, fun x hx => ?_⟩
    by_contra h
    exact (lt_of_le_of_lt hx (lt_of_le_of_lt (measure_mono (Iic_subset_Iic.2 (not_le.1 h).le)) hm)).false
  · obtain ⟨m, hm⟩ := ((tendsto_measure_Iic_atTop (For.rootLen γ g)).eventually_const_lt (hlt v' hv')).exists
    exact ⟨m, hm.le⟩

end MoT.S26TR14
