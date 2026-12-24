import MoT.S29N4

/-!
# Section 29, the join: Lemma 29.1 and the perimeter half of Lemma 29.2, from 29.N1, 29.N3a to 29.N3c, 29.N4

`natClock_eq`, `qnt_eq`: quantum natural time is the contour time; use them to read 29.N1 to 29.N3 in `natClock`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk28

open MoT.For MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem ContourTime.surjective {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} (h : ContourTime γ x t) : Function.Surjective t := fun y => by
  obtain ⟨b, hb⟩ := (h.top.eventually_ge_atTop y).exists
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) h.cont.continuousOn ⟨by rw [h.zero]; exact zero_le, hb⟩
  exact ⟨z, hz⟩

/-- The clock is the inverse homeomorphism. -/
theorem clock_facts {x : HField × Curve} (h : ContourTime γ x (cTime γ x)) :
    (∀ u, cClock γ x (cTime γ x u) = u) ∧ (∀ t, cTime γ x (cClock γ x t) = t) ∧ Continuous (cClock γ x) ∧ StrictMono (cClock γ x) ∧
      cClock γ x 0 = 0 ∧ Tendsto (cClock γ x) atTop atTop := by
  have h1 : ∀ u, cClock γ x (cTime γ x u) = u := Function.leftInverse_invFun h.mono.injective
  have h2 : ∀ t, cTime γ x (cClock γ x t) = t := Function.rightInverse_invFun h.surjective
  let e : ℝ≥0 ≃o ℝ≥0 := h.mono.orderIsoOfSurjective _ h.surjective
  have he : cClock γ x = e.symm := by
    funext t; apply h.mono.injective
    rw [h2]; exact (e.apply_symm_apply t).symm
  exact ⟨h1, h2, he ▸ e.symm.continuous, he ▸ e.symm.strictMono, by conv_lhs => rw [← h.zero, h1],
    he ▸ e.symm.tendsto_atTop⟩

/-- **Quantum natural time is the contour time.** -/
theorem natClock_eq (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, natClock γ (h ω, c ω) = cClock γ (h ω, c ω) := by
  filter_upwards [MoT.S29N4.count hγ H] with ω hω
  funext t
  have : Tendsto (clockApp γ (h ω, c ω) t) (𝓝[>] 0) (𝓝 (cClock γ (h ω, c ω) t : ℝ)) :=
    (tendstoLocallyUniformlyOn_univ.2 hω).tendsto_at (mem_univ t)
  unfold natClock
  rw [this.limUnder_eq, Real.toNNReal_coe]

theorem ae_contourTime (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ContourTime γ (h ω, c ω) (cTime γ (h ω, c ω)) := by
  filter_upwards [(MoT.S29N1.contour_time hγ H).1] with ω hω using Classical.epsilon_spec hω.exists

theorem invR_eq {N T : ℝ≥0 → ℝ≥0} (hN : StrictMono N) (h : ∀ u, N (T u) = u) (u : ℝ≥0) : Lev.invR N u = T u := by
  have hs : {t | u < N t} = Ioi (T u) := by
    ext t
    show u < N t ↔ T u < t
    conv_lhs => rw [← h u]
    exact hN.lt_iff_lt
  unfold Lev.invR
  rw [hs]
  exact csInf_Ioi

/-- `t(u)` is the capacity time at contour time `u`. -/
theorem qnt_eq (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, qnt γ (h ω, c ω) = cTime γ (h ω, c ω) := by
  filter_upwards [natClock_eq hγ H, ae_contourTime hγ H] with ω h1 h2
  obtain ⟨f1, -, -, f4, -⟩ := clock_facts h2
  funext u
  unfold qnt
  rw [h1]
  exact invR_eq f4 f1 u

/-- **29.1**, the statement `Zip.lemma29_1`. -/
theorem join29_1 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P, (∀ e, CircleSweep γ (h ω, c ω) e ∧ ExteriorSweep γ (h ω, c ω) e) ∧
      ∀ U, IsComp (IGBlueprint.H \ range (capOf (c ω)).η) U → ∃! e, ∃ b, IsBubble (capOf (c ω)) e U b := by
  intro γ Ω _ P h c hγ H
  filter_upwards [MoT.S29N3A.ae_sweeps hγ H, MoT.S29N3B.exterior_beads hγ H, MoT.S33J1.disk_side hγ H, natClock_eq hγ H] with ω h1 h2 h3 hN
  refine ⟨fun e => ⟨?_, ?_⟩, fun U hU => ?_⟩
  · rw [← circleSweepBy_natClock, hN]; exact h1.1 e
  · rw [← exteriorSweepBy_natClock, hN]; exact h2.1 e
  · have hex : ∃ e b, IsBubble (capOf (c ω)) e U b := by
      by_cases ho : ∃ s, Outer (c ω) s (pt '' U)
      · obtain ⟨s, hs⟩ := ho
        obtain ⟨b, hb, -⟩ := h2.2 U hU s hs
        exact ⟨s, b, hb⟩
      · obtain ⟨e, b, hb, -⟩ := h1.2 U hU (not_exists.1 ho)
        exact ⟨e, b, hb⟩
    obtain ⟨e, b, hb⟩ := hex
    exact ⟨e, ⟨b, hb⟩, fun e' ⟨b', hb'⟩ => h3 U e' e b' b hb' hb⟩

/-- **29.2**, perimeters, the statement `Zip.lemma29_2_perimeter`. -/
theorem join29_2 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Range γ) (H : Setting γ P h c),
    ∀ᵐ ω ∂P,
      TendstoLocallyUniformly (fun ε t => clockApp γ (h ω, c ω) t ε) (fun t => (natClock γ (h ω, c ω) t : ℝ)) (𝓝[>] 0) ∧
      Continuous (natClock γ (h ω, c ω)) ∧ StrictMono (natClock γ (h ω, c ω)) ∧ natClock γ (h ω, c ω) 0 = 0 ∧
      Tendsto (natClock γ (h ω, c ω)) atTop atTop ∧
      (∀ u, natClock γ (h ω, c ω) (qnt γ (h ω, c ω) u) = u) ∧ ∀ t, qnt γ (h ω, c ω) (natClock γ (h ω, c ω) t) = t := by
  intro γ Ω _ P h c hγ H
  filter_upwards [MoT.S29N4.count hγ H, natClock_eq hγ H, qnt_eq hγ H, ae_contourTime hγ H] with ω h1 hN hq ht
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := clock_facts ht
  rw [hN, hq]
  exact ⟨h1, f3, f4, f5, f6, f1, f2⟩

end MoT.Sk28
