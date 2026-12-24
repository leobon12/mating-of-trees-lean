import MoT.Pf.S18_N5f

/-!
# 18.N18.5: the contacts of two lines carry no length, for the reference boundary data

The contacts of the two lines of a gate pair, both reached before a return to the real line, lie on a third line from the
root of either of them, with an angle strictly between. Given the first line, the third one misses every point of it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N5_2 IGBlueprint.Lib.N5_2Fin
  IGBlueprint.Lib.N5_3Fin IGBlueprint.Lib.N27_4Fin InteractingSLE
open scoped NNReal ENNReal

namespace MoT.Pf.S18_N5

/-- The contacts of `Γ` with `Δ`, both before a return to the real line, seen from the root `x` of `Γ`. -/
def meet (x : ℝ) (Γ Δ : ℝ≥0 → ℂ) (ζ ξ : ℝ≥0∞) : Set Sph :=
  {p | ∃ s t : ℝ≥0, (s : ℝ≥0∞) < ζ ∧ (t : ℝ≥0∞) < ξ ∧ 0 < s ∧ 0 < t ∧ (∀ u ∈ Ioc 0 s, 0 < (Γ u).im) ∧
    (∀ u ∈ Ioc 0 t, 0 < (Δ u).im) ∧ Γ s = Δ t ∧ p = pt (Γ s - x)}

/-- The curve of a line, seen from its root. -/
abbrev curveOf (x : ℝ) (Γ : ℝ≥0 → ℂ) (ζ : ℝ≥0∞) : Curve := completedTrace (fun t => Γ t - x) ζ

theorem mem_firstArc {x : ℝ} {Γ : ℝ≥0 → ℂ} {ζ : ℝ≥0∞} (hN : Nice x Γ ζ) (hg : Good (curveOf x Γ ζ)) {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < ζ) (h0 : 0 < s) (him : ∀ u ∈ Ioc 0 s, 0 < (Γ u).im) :
    pt (Γ s - x) ∈ firstArc (curveOf x Γ ζ) := by
  obtain ⟨τ, hτ, -⟩ := nice_rides hN 0 0
  set A := curveOf x Γ ζ with hA
  obtain ⟨t, ht, hts⟩ := hτ.surj s hs
  have ht0 : 0 < t := by
    rcases ht.1.eq_or_lt with h | h
    · rw [← h, hτ.zero] at hts
      exact absurd hts h0.ne
    · exact h
  have hrun : ∀ u ∈ Ico (0 : ℝ) 1, A.run u = pt (Γ (τ u) - x) := by
    intro u hu
    have h5 : value (A.run u) = Γ (τ u) - x := hτ.pos u hu
    have h6 : A.run u ≠ pole := by
      intro h
      have h7 : A.run 1 = pole := hg.2.2.1
      exact hu.2.ne (hg.1 ⟨hu.1, hu.2.le⟩ ⟨zero_le_one, le_rfl⟩ (h.trans h7.symm))
    rw [← h5]
    revert h6
    generalize A.run u = z
    intro h6
    induction z using OnePoint.rec with
    | infty => exact absurd rfl h6
    | coe z => rfl
  refine ⟨t, ⟨ht0, ht.2⟩, fun u hu => ?_, by rw [hrun t ht, hts]⟩
  have hu1 : u ∈ Ico (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans_lt ht.2⟩
  have h1 : 0 < τ u := by
    have := hτ.mono ⟨le_rfl, zero_lt_one⟩ hu1 hu.1
    rwa [hτ.zero] at this
  have h2 : τ u ≤ s := by
    rw [← hts]
    exact hτ.mono.monotoneOn hu1 ht hu.2
  rw [hrun u hu1]
  refine ⟨_, ?_, rfl⟩
  show 0 < (Γ (τ u) - x).im
  rw [Complex.sub_im, Complex.ofReal_im, sub_zero]
  exact him _ ⟨h1, h2⟩

/-- A contact which lies on a third line from the same root is a point of the first arc and of the third line. -/
theorem meet_sub {x : ℝ} {Γ Δ Λ : ℝ≥0 → ℂ} {ζ ξ : ℝ≥0∞} (hN : Nice x Γ ζ) (hg : Good (curveOf x Γ ζ))
    (hΛ : Nice x Λ ⊤)
    (hc : ∀ s t : ℝ≥0, (s : ℝ≥0∞) < ζ → (t : ℝ≥0∞) < ξ → Γ s = Δ t → ∃ r, Γ s = Λ r) :
    meet x Γ Δ ζ ξ ⊆ firstArc (curveOf x Γ ζ) ∩ (curveOf x Λ ⊤).trace := by
  rintro p ⟨s, t, hs, ht, hs0, -, his, -, he, rfl⟩
  obtain ⟨r, hr⟩ := hc s t hs ht he
  refine ⟨mem_firstArc hN hg hs hs0 his, ?_⟩
  obtain ⟨-, -, hreg⟩ := nice_rides hΛ 0 0
  rw [hr]
  exact mem_trace_ct hreg le_top

variable {b : Steps} {k θ₁ θ₂ x₂ x₁ : ℝ}

/-- **No length on the contacts, for the reference data**: from the side of either line. -/
theorem ref_null (hk : flowing k) (hx : x₂ < x₁) (hθ : θ₁ < θ₂) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {h : Ω → HField}
    (hh : IsGFFWithBoundaryData P h (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes)
    {Γ₂ Γ₁ : Ω → ℝ≥0 → ℂ} {ζ₂ ζ₁ : Ω → ℝ≥0∞}
    (hF₂ : IsFlowLine k (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes x₂ θ₂ P h Γ₂ ζ₂)
    (hF₁ : IsFlowLine k (refSteps b k θ₁ θ₂ x₂ x₁).value (refSteps b k θ₁ θ₂ x₂ x₁).changes x₁ θ₁ P h Γ₁ ζ₁)
    {α : Type} [MeasurableSpace α] (μ : Measure α) [SFinite μ] (ν : Kernel (Curve × α) Sph) [IsSFiniteKernel ν] :
    ∀ᵐ ω ∂P, ∀ᵐ a ∂μ,
      ν (curveOf x₂ (Γ₂ ω) (ζ₂ ω), a) (meet x₂ (Γ₂ ω) (Γ₁ ω) (ζ₂ ω) (ζ₁ ω)) = 0 ∧
      ν (curveOf x₁ (Γ₁ ω) (ζ₁ ω), a) (meet x₁ (Γ₁ ω) (Γ₂ ω) (ζ₁ ω) (ζ₂ ω)) = 0 := by
  have hv : (refSteps b k θ₁ θ₂ x₂ x₁).valid := ref_valid
  have hχ : 0 < chi k := Sec4.chiC_pos hk.1 hk.2
  have hl : 0 < lam k := N4_3.lam_pos hk.1
  have hko : ordinary k := ⟨hk.1, hk.2.le⟩
  set δ : ℝ := min ((θ₂ - θ₁) / 2) (lam k / chi k) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith) (div_pos hl hχ)
  have hδ1 : δ ≤ (θ₂ - θ₁) / 2 := min_le_left _ _
  have hδ2 : δ * chi k ≤ lam k := by
    calc δ * chi k ≤ lam k / chi k * chi k := mul_le_mul_of_nonneg_right (min_le_right _ _) hχ.le
      _ = lam k := div_mul_cancel₀ _ hχ.ne'
  have wl2 := ref_left_legal (b := b) hx hk (θ := θ₂) hθ le_rfl (by rw [sub_self, zero_mul]; linarith)
  have wlm := ref_left_legal (b := b) hx hk (θ₁ := θ₁) (θ₂ := θ₂) (θ := θ₂ - δ) (by linarith) (by linarith)
    (by rw [sub_sub_cancel]; linarith)
  have wr1 := ref_right_legal (b := b) hx hk (θ := θ₁) le_rfl hθ (by rw [sub_self, zero_mul]; linarith)
  have wrm := ref_right_legal (b := b) hx hk (θ₁ := θ₁) (θ₂ := θ₂) (θ := θ₁ + δ) (by linarith) (by linarith)
    (by rw [add_sub_cancel_left]; linarith)
  obtain ⟨Δ, ξ, hG⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₂) (θ := θ₂ - δ) hh
  obtain ⟨Δ', ξ', hG'⟩ := N7_1L.exists_isFlowLine_pos hk.1 hv (x := x₁) (θ := θ₁ + δ) hh
  have n2 := ae_nice hk hv hh (N5_2.ready_of_legal wl2) hF₂
  have n1 := ae_nice hk hv hh (N5_2.ready_of_legal wr1) hF₁
  have nm := ae_nice hk hv hh (N5_2.ready_of_legal wlm) hG
  have nm' := ae_nice hk hv hh (N5_2.ready_of_legal wrm) hG'
  have f2 := ae_full hk hv hh wl2 hF₂
  have f1 := ae_full hk hv hh wr1 hF₁
  have fm := ae_full hk hv hh wlm hG
  have fm' := ae_full hk hv hh wrm hG'
  have c1 := contact_on_left hk hv hh hx.le (show θ₁ < θ₂ - δ by linarith) (show θ₂ - δ < θ₂ by linarith)
    hF₁ hF₂ hG n1 n2 (by filter_upwards [nm, fm] with ω a b using ⟨b.1, b.2.1, a.zero⟩)
  have c2 := contact_on_right hk hv hh hx.le (show θ₁ < θ₁ + δ by linarith) (show θ₁ + δ < θ₂ by linarith)
    hF₁ hF₂ hG' n1 n2 (by filter_upwards [nm', fm'] with ω a b using ⟨b.1, b.2.1, a.zero⟩)
  obtain ⟨d1, p1, -⟩ := pair_law hk hv (show θ₂ - δ < θ₂ by linarith) wl2 wlm hF₂ hG
  obtain ⟨d2, -, p2⟩ := pair_law hk hv (show θ₁ < θ₁ + δ by linarith) wrm wr1 hG' hF₁
  have m1 := two_lines_null hko wlm (by have := div_pos d1 hl; linarith) (by filter_upwards [f2] with ω a using a.2.2)
    (fun _ _ h => h.1) p1 μ ν
  have m2 := two_lines_null hko wrm (by have := div_pos d2 hl; linarith) (by filter_upwards [f1] with ω a using a.2.2)
    (fun _ _ h => h.1) p2 μ ν
  filter_upwards [m1, m2, c1, c2, n2, n1, nm, nm', f2, f1, fm, fm']
    with ω m1 m2 c1 c2 n2 n1 nm nm' f2 f1 fm fm'
  have s1 := meet_sub (Δ := Γ₁ ω) (Λ := Δ ω) (ξ := ζ₁ ω) n2 f2.2.2 (fm.1 ▸ nm) c1
  have s2 := meet_sub (Δ := Γ₂ ω) (Λ := Δ' ω) (ξ := ζ₂ ω) n1 f1.2.2 (fm'.1 ▸ nm')
    (fun s t hs ht he => by
      obtain ⟨r, hr⟩ := c2 t s ht hs he.symm
      exact ⟨r, hr⟩)
  rw [fm.1] at m1
  rw [fm'.1] at m2
  filter_upwards [m1, m2] with a h1 h2
  exact ⟨measure_mono_null s1 h1, measure_mono_null s2 h2⟩

end MoT.Pf.S18_N5
