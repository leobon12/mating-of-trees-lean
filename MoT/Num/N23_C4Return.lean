import MoT.Num.N23_C4Drift

/-! # The return of the curve

One inequality with two stopping times `σ ≤ ρ`: if between them the conformal radius of `z` falls by a definite factor, then the
weighted probability of `ρ < ∞` is at most of the order of `sine` of `z` at `σ`, plus the size of `pairR`. The weight is the radius
of the second point `w` to the power `-(1 - κ/8 - η)`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal ComplexConjugate

namespace MoT.N23

open QuantumZipper QuantumZipper.FrozenMart

/-- **The return inequality.** The event `A` belongs to the past of `σ`, and `σ` is finite on it. From `σ` to `ρ` the number
`pairR` of the two points is at most `r₀` (at the times at which neither point is swallowed). Where `ρ` is finite, `fwdLogCR` of
`z` has fallen by at least `y` from `σ` to `ρ`. The constant depends on `κ` and `η` only. -/
theorem c4_return {κ η : ℝ} (h : FarRange κ η) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {B : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}, Thm18Asm.LWFar.SMSetup P B 𝓕 → ∀ {z w : ℂ}, 0 < z.im → 0 < w.im → z ≠ w →
      ∀ {r₀ y : ℝ}, 0 ≤ r₀ → r₀ ≤ 1 / (32 * farN κ η ^ 3) → 0 < y →
      ∀ {σ ρ : Ω → WithTop ℝ≥0} (hσ : IsStoppingTime 𝓕 σ), IsStoppingTime 𝓕 ρ → (∀ ω, σ ω ≤ ρ ω) →
      ∀ {A : Set Ω}, MeasurableSet[hσ.measurableSpace] A → (∀ ω ∈ A, σ ω ≠ ⊤) →
      (∀ ω ∈ A, ∀ t : ℝ≥0, σ ω ≤ t → (t : WithTop ℝ≥0) ≤ ρ ω → z ∉ fwdHull (drive κ B ω) t →
        w ∉ fwdHull (drive κ B ω) t → pairR (fwdMap (drive κ B ω) t z) (fwdMap (drive κ B ω) t w) ≤ r₀) →
      (∀ ω ∈ A, ρ ω ≠ ⊤ → FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal z ≤
        FwdClock.fwdLogCR (drive κ B ω) ((σ ω).untopD 0).toReal z - y) →
      ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤},
          ENNReal.ofReal (Real.exp (-(1 - κ / 8 - η) * FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal w)) ∂P ≤
        ENNReal.ofReal (C / y) * ∫⁻ ω in A,
          ENNReal.ofReal ((sine (fwdMap (drive κ B ω) ((σ ω).untopD 0).toReal z) + r₀) *
            Real.exp (-(1 - κ / 8 - η) * FwdClock.fwdLogCR (drive κ B ω) ((σ ω).untopD 0).toReal w)) ∂P := by
  obtain ⟨h0, h4, hη, hηl, _⟩ := id h
  set μ : ℝ := 1 - κ / 8 - η with hμ
  have hμ0 : 0 < μ := by simp only [hμ]; linarith
  have hm0 := c4m_pos h0 h4
  have hp := c4_one_le_farP h
  have hC1 : 0 < farC1 κ := div_pos (by norm_num) (by linarith)
  have hC2 : 0 < farC2 κ η := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 12) (c4_twelve_le_farC2 h)
  have hQ : 0 ≤ c4Q κ η := by
    have : 0 ≤ farP κ η := by linarith
    unfold c4Q c4Cp
    positivity
  have hN1 : 0 ≤ c4N1 κ η := hQ.trans (le_max_left _ _)
  set E1 : ℝ := 2 * c4Q κ η * c4N1 κ η * (8 * c4N1 κ η * c4Q κ η ^ 2 / c4m κ) with hE1
  have hE10 : 0 ≤ E1 :=
    mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hQ) hN1)
      (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hN1) (sq_nonneg (c4Q κ η))) hm0.le)
  set Φ : ℝ := 1 + farC1 κ + farC2 κ η with hΦ
  have hΦ0 : 0 < Φ := by simp only [hΦ]; linarith
  set M : ℝ := max Φ (E1 * Φ ^ 2) with hM
  have hM0 : 0 < M := lt_of_lt_of_le hΦ0 (le_max_left _ _)
  refine ⟨8 * M / c4m κ, div_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hM0) hm0, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS z w hz hw hzw r₀ y hr0 hr hy σ ρ hσ hρ hσρ A hA hAσ hAR hAfall
  have hU : ∀ ω, Continuous (drive κ B ω) := fun ω => continuous_drive_path hS.cont ω
  have hU0 : ∀ ω, drive κ B ω 0 = 0 := fun ω => by simp [drive, hS.zero ω]
  have hphi : ∀ S : ℝ, 0 ≤ S → S ≤ 1 → 1 ≤ farPhi κ η S ∧ farPhi κ η S ≤ Φ := by
    intro S hS0 hS1
    have h1 : 0 ≤ S ^ farP κ η := Real.rpow_nonneg hS0 _
    have h2 : S ^ farP κ η ≤ 1 := Real.rpow_le_one hS0 hS1 (by linarith)
    have h3 := mul_nonneg hC1.le hS0
    have h4' := mul_nonneg hC2.le h1
    have h5 := mul_le_mul_of_nonneg_left hS1 hC1.le
    have h6 := mul_le_mul_of_nonneg_left h2 hC2.le
    unfold farPhi
    constructor
    · linarith
    · simp only [hΦ]; linarith
  have hsine : ∀ u : ℂ, 0 ≤ u.im → 0 ≤ sine u ∧ sine u ≤ 1 := fun u hu =>
    ⟨div_nonneg hu (norm_nonneg _),
      div_le_one_of_le₀ ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)⟩
  have hE : c4E κ η r₀ = E1 * r₀ := rfl
  have hEr : 0 ≤ c4E κ η r₀ := hE ▸ mul_nonneg hE10 hr0
  set G : ℝ → Set E2 := fun c =>
    {x | x.1.1.im * x.2.1.im ≤ r₀ * (‖x.1.1 - x.2.1‖ * ‖x.1.1 - conj x.2.1‖) ∧ x.1.2 ≤ c} with hG
  have hGc : ∀ c, IsClosed (G c) := by
    intro c
    have c1 : Continuous fun x : E2 => x.1.1 := continuous_fst.comp continuous_fst
    have c2 : Continuous fun x : E2 => x.2.1 := continuous_fst.comp continuous_snd
    refine (isClosed_le ((Complex.continuous_im.comp c1).mul (Complex.continuous_im.comp c2)) ?_).inter
      (isClosed_le (continuous_snd.comp continuous_fst) continuous_const)
    exact continuous_const.mul ((c1.sub c2).norm.mul (c1.sub (Complex.continuous_conj.comp c2)).norm)
  have hO : ∀ x ∈ fzO2, (0 < x.1.1.im ∧ 0 < x.2.1.im) ∧ 0 < ‖x.1.1 - x.2.1‖ * ‖x.1.1 - conj x.2.1‖ := by
    intro x hx
    unfold fzO2 at hx
    obtain ⟨h1, h2, h3⟩ := hx
    refine ⟨⟨h1, h2⟩, mul_pos (norm_pos_iff.2 (sub_ne_zero.2 h3)) (norm_pos_iff.2 fun e => ?_)⟩
    have := congrArg Complex.im e
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
    exact (add_pos h1 h2).ne' this
  have hFd : ∀ c : ℝ, ContDiffOn ℝ 3 (c4K κ η r₀ c) fzO2 := by
    intro c x hx
    obtain ⟨⟨h1, h2⟩, -⟩ := hO x hx
    have s1 : ContDiffAt ℝ 3 (fun y : E2 => c4One κ c y.1) x := by
      have : ContDiffAt ℝ 3 (c4One κ c) x.1 := by
        unfold c4One
        exact (c4_sine_contDiffAt h1).add (contDiffAt_const.mul (contDiffAt_const.sub contDiffAt_snd))
      exact this.comp x contDiffAt_fst
    have p1 : ContDiffAt ℝ 3 (fun y : E2 => farPhi κ η (sine y.1.1)) x :=
      ContDiffAt.comp (g := fun a : ℂ × ℝ => farPhi κ η (sine a.1)) (f := fun y : E2 => y.1) x
        (c4_phi_contDiffAt κ η h1) contDiffAt_fst
    have p2 : ContDiffAt ℝ 3 (fun y : E2 => farPhi κ η (sine y.2.1)) x :=
      ContDiffAt.comp (g := fun a : ℂ × ℝ => farPhi κ η (sine a.1)) (f := fun y : E2 => y.2) x
        (c4_phi_contDiffAt κ η h2) contDiffAt_snd
    have e : ContDiffAt ℝ 3 (fun y : E2 => Real.exp (-(1 - κ / 8 - η) * y.2.2)) x :=
      (contDiffAt_const.mul (contDiffAt_snd.comp x contDiffAt_snd)).exp
    unfold c4K
    exact (e.mul ((p2.mul s1).add ((contDiffAt_const.mul p1).mul p2))).contDiffWithinAt
  have hLF : ∀ c : ℝ, ∀ x ∈ fzO2, x ∈ G c → dynkinGen farDrift (fzNoise2 κ) (c4K κ η r₀ c) x ≤ 0 := by
    intro c x hx hxG
    refine gen_c4K_nonpos h hr c hx ?_ hxG.2
    unfold pairR
    exact (div_le_iff₀ (hO x hx).2).2 hxG.1
  -- the two bounds of the function
  have hlow : ∀ c y' : ℝ, ∀ x ∈ fzO2, 0 ≤ y' → y' ≤ c - x.1.2 →
      c4m κ / 8 * y' * Real.exp (-μ * x.2.2) ≤ c4K κ η r₀ c x := by
    intro c y' x hx hy' hyc
    obtain ⟨⟨h1, h2⟩, -⟩ := hO x hx
    obtain ⟨a0, a1⟩ := hsine _ h1.le
    obtain ⟨b0, b1⟩ := hsine _ h2.le
    have pa := (hphi _ a0 a1).1
    have pb := (hphi _ b0 b1).1
    have h3 : c4m κ / 8 * y' ≤ c4One κ c x.1 := by
      have := mul_le_mul_of_nonneg_left hyc (by linarith : 0 ≤ c4m κ / 8)
      unfold c4One
      linarith
    have h5 : c4One κ c x.1 ≤ farPhi κ η (sine x.2.1) * c4One κ c x.1 :=
      le_mul_of_one_le_left (le_trans (mul_nonneg (by linarith : (0 : ℝ) ≤ c4m κ / 8) hy') h3) pb
    have h6 : 0 ≤ c4E κ η r₀ * farPhi κ η (sine x.1.1) * farPhi κ η (sine x.2.1) :=
      mul_nonneg (mul_nonneg hEr (by linarith)) (by linarith)
    unfold c4K
    rw [← hμ, mul_comm (c4m κ / 8 * y')]
    exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hup : ∀ c d : ℝ, ∀ x ∈ fzO2, 0 ≤ c - x.1.2 → c - x.1.2 ≤ d →
      c4K κ η r₀ c x ≤ M * ((sine x.1.1 + r₀) * Real.exp (-μ * x.2.2)) + Φ * (c4m κ / 8 * d) * Real.exp (-μ * x.2.2) := by
    intro c d x hx hc0 hcd
    obtain ⟨⟨h1, h2⟩, -⟩ := hO x hx
    obtain ⟨a0, a1⟩ := hsine _ h1.le
    obtain ⟨b0, b1⟩ := hsine _ h2.le
    obtain ⟨pa1, pa⟩ := hphi _ a0 a1
    obtain ⟨pb1, pb⟩ := hphi _ b0 b1
    have h3 : 0 ≤ c4One κ c x.1 := by
      have := mul_nonneg (by linarith : 0 ≤ c4m κ / 8) hc0
      unfold c4One
      linarith
    have h5 : c4One κ c x.1 ≤ sine x.1.1 + c4m κ / 8 * d := by
      have := mul_le_mul_of_nonneg_left hcd (by linarith : 0 ≤ c4m κ / 8)
      unfold c4One
      linarith
    have h6 : farPhi κ η (sine x.2.1) * c4One κ c x.1 ≤ Φ * (sine x.1.1 + c4m κ / 8 * d) :=
      mul_le_mul pb h5 h3 hΦ0.le
    have h7 : c4E κ η r₀ * farPhi κ η (sine x.1.1) * farPhi κ η (sine x.2.1) ≤ E1 * Φ ^ 2 * r₀ := by
      have := mul_le_mul pa pb (by linarith : 0 ≤ farPhi κ η (sine x.2.1)) hΦ0.le
      have := mul_le_mul_of_nonneg_left this hEr
      rw [hE] at this ⊢
      nlinarith only [this]
    have h8 : Φ * sine x.1.1 ≤ M * sine x.1.1 := mul_le_mul_of_nonneg_right (le_max_left _ _) a0
    have h9 : E1 * Φ ^ 2 * r₀ ≤ M * r₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hr0
    have h10 : farPhi κ η (sine x.2.1) * c4One κ c x.1 +
        c4E κ η r₀ * farPhi κ η (sine x.1.1) * farPhi κ η (sine x.2.1) ≤
        M * (sine x.1.1 + r₀) + Φ * (c4m κ / 8 * d) := by linarith
    unfold c4K
    rw [← hμ]
    refine (mul_le_mul_of_nonneg_left h10 (Real.exp_pos _).le).trans_eq ?_
    ring
  -- stopping times
  have hlev1 : ∀ a : ℝ, IsClosed {x : E2 | x.1.2 ≤ a} := fun a =>
    isClosed_le (continuous_snd.comp continuous_fst) continuous_const
  have hlev2 : ∀ a : ℝ, IsClosed {x : E2 | x.2.2 ≤ a} := fun a =>
    isClosed_le (continuous_snd.comp continuous_snd) continuous_const
  choose τ hτS hτI hτA using fun a : ℝ => exists_first_time hS κ hz hw (hlev1 a)
  choose T hTS hTI hTA using fun a : ℝ => exists_first_time hS κ hz hw (hlev2 a)
  set s : Ω → ℝ≥0 := fun ω => (σ ω).untopD 0 with hsd
  have hsσ : ∀ ω ∈ A, (s ω : WithTop ℝ≥0) = σ ω := by
    intro ω hω
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hAσ ω hω)
    simp only [hsd, ← ha]
    rfl
  set Lw : Ω → ℝ := fun ω => FwdClock.fwdLogCR (drive κ B ω) (s ω).toReal w with hLw
  set Lz : Ω → ℝ := fun ω => FwdClock.fwdLogCR (drive κ B ω) (s ω).toReal z with hLz
  set f : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal w)) with hf
  set g : Ω → ℝ≥0∞ := fun ω =>
    ENNReal.ofReal ((sine (fwdMap (drive κ B ω) (s ω).toReal z) + r₀) * Real.exp (-μ * Lw ω)) with hg
  change ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P ≤ ENNReal.ofReal (8 * M / c4m κ / y) * ∫⁻ ω in A, g ω ∂P
  set Aj : ℕ → Set Ω := fun j => A ∩ {ω | T (-j) ω ≤ σ ω}ᶜ with hAj
  have hAjσ : ∀ j, MeasurableSet[hσ.measurableSpace] (Aj j) := fun j =>
    hA.inter (IsStoppingTime.measurableSet_stopping_time_le (hTS _) hσ).compl
  have hρm : MeasurableSet {ω | ρ ω ≠ ⊤} := (measurableSet_singleton ⊤).compl.preimage hρ.measurable'
  have hae := c4_ae_alive (κ := κ) h0 h4.le hS hz hw
  -- one piece: `ℓ_w` bounded below at `σ`, `ℓ_z` at `σ` known up to `δ`
  have main : ∀ (j : ℕ) (δ : ℝ), 0 < δ →
      ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in Aj j ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P ≤
        ENNReal.ofReal M * ∫⁻ ω in A, g ω ∂P + ENNReal.ofReal (Φ * (c4m κ / 8 * δ) * Real.exp (μ * j)) := by
    intro j δ hδ
    set Ak : ℤ → Set Ω := fun k => Aj j ∩ ({ω | τ (k * δ) ω ≤ σ ω} ∩ {ω | τ ((k - 1) * δ) ω ≤ σ ω}ᶜ) with hAk
    have hAkσ : ∀ k, MeasurableSet[hσ.measurableSpace] (Ak k) := fun k =>
      (hAjσ j).inter ((IsStoppingTime.measurableSet_stopping_time_le (hτS _) hσ).inter
        (IsStoppingTime.measurableSet_stopping_time_le (hτS _) hσ).compl)
    have hAkm : ∀ k, MeasurableSet (Ak k) := fun k => hσ.measurableSpace_le _ (hAkσ k)
    have hτmono : ∀ (a b : ℝ) (ω : Ω), a ≤ b → τ a ω ≤ σ ω → τ b ω ≤ σ ω := by
      intro a b ω hab h'
      have hne : σ ω ≠ ⊤ → τ b ω ≤ σ ω := by
        intro hσt
        obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hσt
        rw [← hv] at h' ⊢
        obtain ⟨t, ht0, htv, hal, htC⟩ := (hτI a ω v).1 h'
        exact (hτI b ω v).2 ⟨t, ht0, htv, hal, le_trans (show (farState (drive κ B ω) z w t).1.2 ≤ a from htC) hab⟩
      rcases eq_or_ne (σ ω) ⊤ with hσt | hσt
      · rw [hσt]; exact le_top
      · exact hne hσt
    have hdisj : Pairwise (Function.onFun Disjoint Ak) := by
      have key : ∀ k i : ℤ, k < i → Disjoint (Ak k) (Ak i) := by
        intro k i hki
        refine Set.disjoint_left.2 fun ω h1 h2 => h2.2.2 ?_
        have h3 : (k : ℝ) ≤ (i : ℝ) - 1 := by
          have : k ≤ i - 1 := by omega
          exact_mod_cast this
        exact hτmono _ _ ω (mul_le_mul_of_nonneg_right h3 hδ.le) h1.2.1
      intro k i hki
      rcases lt_or_gt_of_ne hki with h' | h'
      · exact key k i h'
      · exact (key i k h').symm
    have hk : ∀ k : ℤ, ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P ≤
        ∫⁻ ω in Ak k, (ENNReal.ofReal M * g ω + ENNReal.ofReal (Φ * (c4m κ / 8 * δ) * Real.exp (μ * j))) ∂P := by
      intro k
      -- at `σ`, on the piece
      have hat : ∀ ω ∈ Ak k, (∀ t : ℝ, Alive (drive κ B ω) z w t) →
          (k - 1) * δ < Lz ω ∧ Lz ω ≤ k * δ ∧ -(j : ℝ) < Lw ω := by
        intro ω hω hal
        have hs' := hsσ ω hω.1.1
        refine ⟨lt_of_not_ge fun h' => hω.2.2 ?_, ?_, lt_of_not_ge fun h' => hω.1.2 ?_⟩
        · show τ _ ω ≤ σ ω
          rw [← hs']
          exact (hτI _ ω (s ω)).2 ⟨(s ω : ℝ), (s ω).coe_nonneg, le_rfl, hal _, h'⟩
        · have h1 : τ (k * δ) ω ≤ (s ω : WithTop ℝ≥0) :=
            le_of_le_of_eq (show τ (k * δ) ω ≤ σ ω from hω.2.1) hs'.symm
          obtain ⟨t, ht0, hts, -, htC⟩ := (hτI _ ω (s ω)).1 h1
          exact le_trans (fwdLogCR_anti (hU ω) (hU0 ω) ht0 hts hz (hal _).1) htC
        · show T _ ω ≤ σ ω
          rw [← hs']
          exact (hTI _ ω (s ω)).2 ⟨(s ω : ℝ), (s ω).coe_nonneg, le_rfl, hal _, h'⟩
      have hstop := c4_stop h0 h4.le hS hz hw hzw (hFd (k * δ)) (hGc (k * δ)) (hLF (k * δ))
        (fun x hx hxG => le_trans (mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ c4m κ / 8) le_rfl) (Real.exp_pos _).le)
          (hlow (k * δ) 0 x hx le_rfl (sub_nonneg.2 hxG.2)))
        hσ hρ hσρ (hAkσ k) (fun ω hω t ht htρ hal => by
          have hR := hAR ω hω.1.1 t ht htρ hal.1 hal.2
          have h1 : (s ω : ℝ) ≤ t := by
            rw [NNReal.coe_le_coe, ← WithTop.coe_le_coe, hsσ ω hω.1.1]; exact ht
          have h2 : τ (k * δ) ω ≤ (s ω : WithTop ℝ≥0) :=
            le_of_le_of_eq (show τ (k * δ) ω ≤ σ ω from hω.2.1) (hsσ ω hω.1.1).symm
          obtain ⟨u, hu0, hus, -, huC⟩ := (hτI _ ω (s ω)).1 h2
          have h3 : farState (drive κ B ω) z w t ∈ fzO2 := by
            have a1 : 0 < (fwdMap (drive κ B ω) t z).im := FwdHolo.mapsTo_fwdMap (hU ω) t.coe_nonneg ⟨hz, hal.1⟩
            have a2 : 0 < (fwdMap (drive κ B ω) t w).im := FwdHolo.mapsTo_fwdMap (hU ω) t.coe_nonneg ⟨hw, hal.2⟩
            have a3 : fwdMap (drive κ B ω) t z ≠ fwdMap (drive κ B ω) t w := fun e1 =>
              hzw (FwdHolo.injOn_fwdMap (hU ω) t.coe_nonneg ⟨hz, hal.1⟩ ⟨hw, hal.2⟩ e1)
            unfold fzO2
            exact ⟨a1, a2, a3⟩
          refine ⟨(div_le_iff₀ (hO _ h3).2).1 hR, ?_⟩
          exact le_trans (fwdLogCR_anti (hU ω) (hU0 ω) hu0 (hus.trans h1) hz hal.1) huC)
      have hb : ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P ≤
          ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤},
            ENNReal.ofReal (c4K κ η r₀ (k * δ) (farState (drive κ B ω) z w ((ρ ω).untopD 0).toReal)) ∂P := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_mono_ae ((ae_restrict_iff' ((hAkm k).inter hρm)).2 ?_)
        filter_upwards [hae] with ω hal hω
        rw [hf]
        dsimp only
        rw [← ENNReal.ofReal_mul (mul_nonneg (by linarith : (0 : ℝ) ≤ c4m κ / 8) hy.le)]
        refine ENNReal.ofReal_le_ofReal ?_
        set t : ℝ≥0 := (ρ ω).untopD 0 with ht
        have h3 : farState (drive κ B ω) z w t ∈ fzO2 := by
          have a1 : 0 < (fwdMap (drive κ B ω) t z).im := FwdHolo.mapsTo_fwdMap (hU ω) t.coe_nonneg ⟨hz, (hal t).1⟩
          have a2 : 0 < (fwdMap (drive κ B ω) t w).im := FwdHolo.mapsTo_fwdMap (hU ω) t.coe_nonneg ⟨hw, (hal t).2⟩
          have a3 : fwdMap (drive κ B ω) t z ≠ fwdMap (drive κ B ω) t w := fun e1 =>
            hzw (FwdHolo.injOn_fwdMap (hU ω) t.coe_nonneg ⟨hz, (hal t).1⟩ ⟨hw, (hal t).2⟩ e1)
          unfold fzO2
          exact ⟨a1, a2, a3⟩
        refine hlow (k * δ) y _ h3 hy.le ?_
        have h5 := hAfall ω hω.1.1.1 hω.2
        have h6 := (hat ω hω.1 hal).2.1
        show y ≤ k * δ - FwdClock.fwdLogCR (drive κ B ω) t z
        simp only [hLz, hsd] at h6
        linarith
      refine hb.trans (hstop.trans (lintegral_mono_ae ((ae_restrict_iff' (hAkm k)).2 ?_)))
      filter_upwards [hae] with ω hal hω
      obtain ⟨b1, b2, b3⟩ := hat ω hω hal
      set t : ℝ≥0 := s ω with ht
      have h3 : farState (drive κ B ω) z w t ∈ fzO2 := by
        have a1 : 0 < (fwdMap (drive κ B ω) t z).im := FwdHolo.mapsTo_fwdMap (hU ω) t.coe_nonneg ⟨hz, (hal t).1⟩
        have a2 : 0 < (fwdMap (drive κ B ω) t w).im := FwdHolo.mapsTo_fwdMap (hU ω) t.coe_nonneg ⟨hw, (hal t).2⟩
        have a3 : fwdMap (drive κ B ω) t z ≠ fwdMap (drive κ B ω) t w := fun e1 =>
          hzw (FwdHolo.injOn_fwdMap (hU ω) t.coe_nonneg ⟨hz, (hal t).1⟩ ⟨hw, (hal t).2⟩ e1)
        unfold fzO2
        exact ⟨a1, a2, a3⟩
      have h4' := hup (k * δ) δ _ h3 (sub_nonneg.2 b2)
        (show k * δ - Lz ω ≤ δ by linarith)
      refine (ENNReal.ofReal_le_ofReal h4').trans (ENNReal.ofReal_add_le.trans ?_)
      rw [ENNReal.ofReal_mul hM0.le]
      refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have : 0 ≤ Φ * (c4m κ / 8 * δ) := mul_nonneg hΦ0.le (mul_nonneg (by linarith) hδ.le)
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) this
      have := mul_le_mul_of_nonneg_left b3.le hμ0.le
      show -μ * Lw ω ≤ μ * j
      linarith
    have hcov : (Aj j ∩ {ω | ρ ω ≠ ⊤} : Set Ω) ≤ᵐ[P] (⋃ k, Ak k ∩ {ω | ρ ω ≠ ⊤} : Set Ω) := by
      filter_upwards [hae] with ω hal hω
      set k : ℤ := ⌈Lz ω / δ⌉ with hk'
      have h1 : Lz ω ≤ k * δ := (div_le_iff₀ hδ).1 (Int.le_ceil _)
      have h2 : (k - 1) * δ < Lz ω := by
        have := Int.ceil_lt_add_one (Lz ω / δ)
        rw [← hk'] at this
        exact (lt_div_iff₀ hδ).1 (by linarith)
      have hs' := hsσ ω hω.1.1
      refine mem_iUnion.2 ⟨k, ⟨hω.1, ?_, ?_⟩, hω.2⟩
      · show τ _ ω ≤ σ ω
        rw [← hs']
        exact (hτI _ ω (s ω)).2 ⟨(s ω : ℝ), (s ω).coe_nonneg, le_rfl, hal _, h1⟩
      · intro h'
        have h3 : τ ((k - 1) * δ) ω ≤ (s ω : WithTop ℝ≥0) :=
          le_of_le_of_eq (show τ ((k - 1) * δ) ω ≤ σ ω from h') hs'.symm
        obtain ⟨t, ht0, hts, -, htC⟩ := (hτI _ ω (s ω)).1 h3
        have h4' := fwdLogCR_anti (hU ω) (hU0 ω) ht0 hts hz (hal _).1
        exact absurd (h2.trans_le (h4'.trans htC)) (lt_irrefl _)
    calc ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in Aj j ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P
        ≤ ENNReal.ofReal (c4m κ / 8 * y) * ∑' k, ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P :=
          mul_le_mul_right ((lintegral_mono_set' hcov).trans (lintegral_iUnion_le _ _)) _
      _ = ∑' k, ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P := ENNReal.tsum_mul_left.symm
      _ ≤ ∑' k, ∫⁻ ω in Ak k,
            (ENNReal.ofReal M * g ω + ENNReal.ofReal (Φ * (c4m κ / 8 * δ) * Real.exp (μ * j))) ∂P :=
          ENNReal.tsum_le_tsum hk
      _ = ∫⁻ ω in ⋃ k, Ak k,
            (ENNReal.ofReal M * g ω + ENNReal.ofReal (Φ * (c4m κ / 8 * δ) * Real.exp (μ * j))) ∂P :=
          (lintegral_iUnion hAkm hdisj _).symm
      _ ≤ ∫⁻ ω in A, (ENNReal.ofReal M * g ω + ENNReal.ofReal (Φ * (c4m κ / 8 * δ) * Real.exp (μ * j))) ∂P :=
          lintegral_mono_set (iUnion_subset fun k ω hω => hω.1.1)
      _ = ENNReal.ofReal M * ∫⁻ ω in A, g ω ∂P + ENNReal.ofReal (Φ * (c4m κ / 8 * δ) * Real.exp (μ * j)) * P A := by
          rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, setLIntegral_const]
      _ ≤ _ := by
          gcongr
          exact (mul_le_mul_right prob_le_one _).trans_eq (mul_one _)
  have hlim : ∀ j : ℕ, ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in Aj j ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P ≤
      ENNReal.ofReal M * ∫⁻ ω in A, g ω ∂P := by
    intro j
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε' : (0 : ℝ) < ε := hε
    set d : ℝ := Φ * (c4m κ / 8) * Real.exp (μ * j) with hd
    have hd0 : 0 < d := mul_pos (mul_pos hΦ0 (by linarith)) (Real.exp_pos _)
    have h1 := main j (ε / d) (div_pos hε' hd0)
    have h2 : Φ * (c4m κ / 8 * (ε / d)) * Real.exp (μ * j) = ε := by
      have : Φ * (c4m κ / 8 * (ε / d)) * Real.exp (μ * j) = d * (ε / d) := by
        rw [hd]; ring
      rw [this, mul_div_cancel₀ _ hd0.ne']
    rwa [h2, ENNReal.ofReal_coe_nnreal] at h1
  have hmono : Monotone fun j => Aj j ∩ {ω | ρ ω ≠ ⊤} := by
    intro i j hij ω hω
    refine ⟨⟨hω.1.1, fun h' => hω.1.2 ?_⟩, hω.2⟩
    obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.1 (hAσ ω hω.1.1)
    show T _ ω ≤ σ ω
    have h1 : T (-j) ω ≤ (a : WithTop ℝ≥0) := le_of_le_of_eq (show T (-j) ω ≤ σ ω from h') ha.symm
    obtain ⟨t, ht0, hta, hal, htC⟩ := (hTI _ ω a).1 h1
    rw [← ha]
    refine (hTI _ ω a).2 ⟨t, ht0, hta, hal, le_trans (show (farState (drive κ B ω) z w t).2.2 ≤ -(j : ℝ) from htC) ?_⟩
    exact neg_le_neg (by exact_mod_cast hij)
  have hcov : (A ∩ {ω | ρ ω ≠ ⊤} : Set Ω) ≤ᵐ[P] (⋃ j, Aj j ∩ {ω | ρ ω ≠ ⊤} : Set Ω) := by
    filter_upwards [hae] with ω hal hω
    obtain ⟨j, hj⟩ := exists_nat_gt (-Lw ω)
    refine mem_iUnion.2 ⟨j, ⟨hω.1, fun h' => ?_⟩, hω.2⟩
    have hs' := hsσ ω hω.1
    have h1 : T (-j) ω ≤ (s ω : WithTop ℝ≥0) := le_of_le_of_eq (show T (-j) ω ≤ σ ω from h') hs'.symm
    obtain ⟨t, ht0, hts, -, htC⟩ := (hTI _ ω (s ω)).1 h1
    have h2 := fwdLogCR_anti (hU ω) (hU0 ω) ht0 hts hw (hal _).2
    have h3 : Lw ω ≤ -(j : ℝ) := le_trans h2 htC
    linarith
  have hall : ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P ≤
      ENNReal.ofReal M * ∫⁻ ω in A, g ω ∂P := by
    refine (mul_le_mul_right (lintegral_mono_set' hcov) _).trans ?_
    rw [setLIntegral_iUnion_of_directed _ hmono.directed_le, ENNReal.mul_iSup]
    exact iSup_le hlim
  have h1 : ENNReal.ofReal (8 / (c4m κ * y)) * ENNReal.ofReal (c4m κ / 8 * y) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    congr 1
    field_simp
  have h2 : ENNReal.ofReal (8 * M / c4m κ / y) = ENNReal.ofReal (8 / (c4m κ * y)) * ENNReal.ofReal M := by
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [div_div, div_mul_eq_mul_div]
  calc ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P
      = ENNReal.ofReal (8 / (c4m κ * y)) *
          (ENNReal.ofReal (c4m κ / 8 * y) * ∫⁻ ω in A ∩ {ω | ρ ω ≠ ⊤}, f ω ∂P) := by
        rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (8 / (c4m κ * y)) * (ENNReal.ofReal M * ∫⁻ ω in A, g ω ∂P) := mul_le_mul_right hall _
    _ = _ := by rw [h2, mul_assoc]

end MoT.N23
