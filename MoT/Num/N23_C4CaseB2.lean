import MoT.Num.N23_C4CaseB2Geo
import MoT.Num.N23_C4Stop
import MoT.Num.N23_C4Return
import MoT.Num.N23_C4OneAfter
import QuantumZipper.Proofs.Thm18.LWRenew2HitAdapt
import QuantumZipper.Proofs.Thm18.G1ZB2CLaw
import QuantumZipper.Proofs.Zipper.FieldLawlerMeas

/-! # Case B, the error

The curve meets `B(z,e)`, but only after the radius of `w` has fallen to `c₁/8`. Before that time and after the first
approach to `z` there is a time at which the sine of one of the points is at most `C (c/|z-w|)^{1/8}`. From there: `w`
has a small sine and the curve must come closer to `w`; or `z` has a small sine and its distance falls by the factor
`1 - x` or more; or the distance of `z` was already within the factor `1 - x` of `e`, which by the one-point estimate
with a rate has a probability of order `x e^λ`.

The one-point estimate from a stopping time on is `one_after_le`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal Topology

namespace MoT.N23

open QuantumZipper QuantumZipper.Thm18Asm QuantumZipper.FrozenMart C4Sine

theorem b2_pairR_comm (z w : ℂ) : pairR z w = pairR w z := by
  have h : ‖w - (starRingEnd ℂ) z‖ = ‖z - (starRingEnd ℂ) w‖ := by
    rw [← Complex.norm_conj, map_sub, Complex.conj_conj, norm_sub_rev]
  simp only [pairR]
  rw [h, norm_sub_rev w z, mul_comm w.im]

theorem b2_farN_pos {κ η : ℝ} (h : FarRange κ η) : 0 < farN κ η := by
  obtain ⟨h0, h4, hη, -, hη2⟩ := h
  have h1 : 0 < farC1 κ := div_pos (by norm_num) (by linarith)
  have h2 : 0 < farC2 κ η := div_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos two_pos _)) hη
  have h3 : 0 ≤ farP κ η := by
    have e : farP κ η = (8 - κ - 4 * η) / κ := by
      unfold farP
      field_simp
    rw [e]
    exact div_nonneg (by linarith) h0.le
  have h4' : 0 < farC1 κ + farP κ η * farC2 κ η := add_pos_of_pos_of_nonneg h1 (mul_nonneg h3 h2.le)
  exact mul_pos h0 (pow_pos h4' 2)

/-- The product of the two radii to the power `-μ`, in the logarithms. -/
theorem b2_weight (a b μ : ℝ) {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    (Real.exp a / p * (Real.exp b / q)) ^ (-μ) = Real.exp (-μ * a) * Real.exp (-μ * b) * (p * q) ^ μ := by
  have h1 : 0 < Real.exp a / p * (Real.exp b / q) := by positivity
  have h2 : Real.log (Real.exp a / p * (Real.exp b / q)) = a + b - Real.log (p * q) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_div (Real.exp_pos _).ne' hp.ne',
      Real.log_div (Real.exp_pos _).ne' hq.ne', Real.log_exp, Real.log_exp, Real.log_mul hp.ne' hq.ne']
    ring
  rw [Real.rpow_def_of_pos h1, h2, Real.rpow_def_of_pos (mul_pos hp hq), ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- **From a time with a small sine to a fall of the conformal radius of one point**, and then both discs are met. -/
theorem b2_chain {κ η : ℝ} (hη : FarRange κ η) : ∃ K : ℝ, 0 < K ∧
    ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ) (𝓕 :
        Filtration ℝ≥0 mΩ),
    Thm18Asm.LWFar.SMSetup P B 𝓕 → (∀ ω, Continuous (drive κ B ω)) → (∀ ω, drive κ B ω 0 = 0) →
    ∀ (D : Set ℂ) (f : ℂ → ℂ) (u v : ℂ), TwoPoints D f u v → ∀ c ε y e e' : ℝ, 0 < c → 10000 * c ≤ ‖u - v‖ →
    12 * (c / ‖u - v‖) ^ (1 / 2 : ℝ) ≤ 1 / (32 * farN κ η ^ 3) → 0 ≤ ε → 0 < y → y ≤ 1 / 2 → 0 < e → 0 < e' →
    ∀ (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime 𝓕 τ),
    (∀ ω, ∀ t : ℝ≥0, τ ω = t → Alive (drive κ B ω) (f u) (f v) t) →
    ∀ A : Set Ω, MeasurableSet[hτ.measurableSpace] A →
    (∀ ω ∈ A, ∃ T : ℝ≥0, τ ω = T ∧ sine (fwdMap (drive κ B ω) T (f u)) ≤ ε ∧
      min (slitRad f (drive κ B ω) u T) (slitRad f (drive κ B ω) v T) ≤ 16 * c) →
      P (A ∩ {ω | ∃ T t : ℝ≥0, τ ω = T ∧ T ≤ t ∧ Alive (drive κ B ω) (f u) (f v) t ∧
            FwdClock.fwdLogCR (drive κ B ω) t (f u) ≤ FwdClock.fwdLogCR (drive κ B ω) T (f u) - y} ∩
          {ω | Hits D f (drive κ B ω) u e ∧ Hits D f (drive κ B ω) v e'}) ≤
        ENNReal.ofReal (K / y * (ε + 12 * (c / ‖u - v‖) ^ (1 / 2 : ℝ)) * (e * e') ^ (1 - κ / 8 - η)) *
          ∫⁻ ω in A, ENNReal.ofReal ((slitRad f (drive κ B ω) u ((τ ω).untopD 0).toReal *
            slitRad f (drive κ B ω) v ((τ ω).untopD 0).toReal) ^ (-(1 - κ / 8 - η))) ∂P := by
  obtain ⟨Cr, hCr, hret⟩ := c4_return hη
  obtain ⟨Cd, hCd, hfar⟩ := far_dist_top hη
  refine ⟨4 * Real.exp 1 * Cr * Cd, by positivity, ?_⟩
  intro Ω mΩ P _ B 𝓕 hS hUc hU0 D f u v h c ε y e e' hc hcd hr hε hy hy2 he he' τ hτ hal A hA hAp
  set μ : ℝ := 1 - κ / 8 - η with hμ
  have hμ0 : 0 < μ := by rw [hμ]; linarith [hη.2.2.2.1]
  have hμ1 : μ ≤ 1 := by rw [hμ]; linarith [hη.1, hη.2.2.1]
  have hlam : (0 : ℝ) ≤ 1 - κ / 8 := by linarith [hη.2.1]
  have hd0 : 0 < ‖u - v‖ := by linarith
  have huD : u ∈ D := h.left (mem_ball_self one_pos)
  have hvD : v ∈ D := h.right (mem_ball_self one_pos)
  have hfu : 0 < (f u).im := h.bij.mapsTo huD
  have hfv : 0 < (f v).im := h.bij.mapsTo hvD
  have hfuv : f u ≠ f v := fun e => h.ne (h.bij.injOn huD hvD e)
  have hpu : 0 < ‖deriv f u‖ := h.facts.2.1
  have hpv : 0 < ‖deriv f v‖ := h.symm.facts.2.1
  set r : ℝ := 12 * (c / ‖u - v‖) ^ (1 / 2 : ℝ) with hrdef
  have hr0 : 0 ≤ r := by rw [hrdef]; positivity
  set δ : ℝ := y / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; positivity
  set g : Ω → ℝ≥0∞ := fun ω => ENNReal.ofReal ((slitRad f (drive κ B ω) u ((τ ω).untopD 0).toReal *
    slitRad f (drive κ B ω) v ((τ ω).untopD 0).toReal) ^ (-μ)) with hg
  set F : Set Ω := {ω | ∃ T t : ℝ≥0, τ ω = T ∧ T ≤ t ∧ Alive (drive κ B ω) (f u) (f v) t ∧
    FwdClock.fwdLogCR (drive κ B ω) t (f u) ≤ FwdClock.fwdLogCR (drive κ B ω) T (f u) - y} with hF
  set H' : Set Ω := {ω | Hits D f (drive κ B ω) u e ∧ Hits D f (drive κ B ω) v e'} with hH
  set M : ℝ := 4 * Real.exp 1 * Cr * Cd / y * (ε + r) * (e * e') ^ μ with hM
  set Ak : ℤ → Set Ω := fun k => A ∩ {ω | τ ω ≠ ⊤ ∧ farState (drive κ B ω) (f u) (f v) ((τ ω).untopD 0).toReal ∈
    {x : E2 | x.1.2 ∈ Ioc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ)}} with hAkdef
  have hAk : ∀ k, MeasurableSet[hτ.measurableSpace] (Ak k) := fun k => hA.inter
    (measurableSet_state_stop hS κ hfu hfv hτ hal (measurableSet_Ioc.preimage (measurable_snd.comp measurable_fst)))
  have hAkm : ∀ k, MeasurableSet (Ak k) := fun k => hτ.measurableSpace_le _ (hAk k)
  have hdisj : Pairwise (Function.onFun Disjoint Ak) := by
    intro i j hij
    refine Set.disjoint_left.2 fun ω hi hj => hij ?_
    have h1 : FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f u) ∈ Ioc (((i : ℝ) - 1) * δ) ((i : ℝ) * δ)
        := hi.2.2
    have h2 : FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f u) ∈ Ioc (((j : ℝ) - 1) * δ) ((j : ℝ) * δ)
        := hj.2.2
    have h3 : (i : ℝ) - 1 < j := lt_of_mul_lt_mul_right (h1.1.trans_le h2.2) hδ.le
    have h4 : (j : ℝ) - 1 < i := lt_of_mul_lt_mul_right (h2.1.trans_le h1.2) hδ.le
    have h5 : i - 1 < j := by exact_mod_cast h3
    have h6 : j - 1 < i := by exact_mod_cast h4
    omega
  have hUn : ⋃ k, Ak k = A := by
    refine Subset.antisymm (iUnion_subset fun k => inter_subset_left) fun ω hω => ?_
    obtain ⟨T, hT, -⟩ := hAp ω hω
    set l := FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f u) with hl
    refine mem_iUnion.2 ⟨⌈l / δ⌉, hω, by rw [hT]; exact WithTop.coe_ne_top, ?_⟩
    show l ∈ Ioc (((⌈l / δ⌉ : ℝ) - 1) * δ) ((⌈l / δ⌉ : ℝ) * δ)
    have h1 := Int.ceil_lt_add_one (l / δ)
    have h2 := Int.le_ceil (l / δ)
    refine ⟨?_, (div_le_iff₀ hδ).1 h2⟩
    exact (lt_div_iff₀ hδ).1 (by linarith)
  have hk : ∀ k, P (Ak k ∩ F ∩ H') ≤ ENNReal.ofReal M * ∫⁻ ω in Ak k, g ω ∂P := by
    intro k
    set lv : ℝ := ((k : ℝ) - 2) * δ with hlv
    have hCcl : IsClosed {x : E2 | x.1.2 ≤ lv} := isClosed_le (continuous_snd.comp continuous_fst) continuous_const
    obtain ⟨π, hπ, hπiff, hπat⟩ := _root_.MoT.N23.exists_first_time hS κ hfu hfv hCcl
    set ρ : Ω → WithTop ℝ≥0 := fun ω => max (τ ω) (π ω) with hρdef
    have hρ : IsStoppingTime 𝓕 ρ := hτ.max hπ
    -- the state at the time `τ` on the piece
    have hτk : ∀ ω ∈ Ak k, ∀ T : ℝ≥0, τ ω = T →
        ((k : ℝ) - 1) * δ < FwdClock.fwdLogCR (drive κ B ω) T (f u) ∧ FwdClock.fwdLogCR (drive κ B ω) T (f u) ≤ (k
            : ℝ) * δ := by
      intro ω hω T hT
      have h1 : FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f u) ∈ Ioc (((k : ℝ) - 1) * δ) ((k : ℝ) * δ) :=
        hω.2.2
      rw [hT, WithTop.untopD_coe] at h1
      exact h1
    have hfacts : ∀ ω ∈ Ak k, ∀ T R : ℝ≥0, τ ω = T → π ω = R →
        T ≤ R ∧ lv ≤ FwdClock.fwdLogCR (drive κ B ω) R (f u) ∧ FwdClock.fwdLogCR (drive κ B ω) R (f u) ≤ lv ∧
          Alive (drive κ B ω) (f u) (f v) R := by
      intro ω hω T R hT hR
      obtain ⟨hRal, hRle⟩ := hπat ω R hR
      have hRle' : FwdClock.fwdLogCR (drive κ B ω) R (f u) ≤ lv := hRle
      have h1 := (hτk ω hω T hT).1
      have h2 : lv < FwdClock.fwdLogCR (drive κ B ω) T (f u) := by
        have : lv < ((k : ℝ) - 1) * δ := by rw [hlv]; nlinarith
        linarith
      have hTal := hal ω T hT
      have hTR : T ≤ R := by
        by_contra hn
        have hRT : (R : ℝ) ≤ T := by exact_mod_cast (not_le.1 hn).le
        have h3 := b2_logCR_anti (hUc ω) hfu R.coe_nonneg hRT hTal.1
        linarith
      have hTR' : (T : ℝ) ≤ R := by exact_mod_cast hTR
      refine ⟨hTR, ?_, hRle', hRal⟩
      refine b2_logCR_level (hUc ω) hfu T.coe_nonneg hTR' hRal.1 h2 fun s hs hsl => ?_
      have hs0 : 0 ≤ s := T.coe_nonneg.trans hs.1
      have h3 : π ω ≤ (s.toNNReal : WithTop ℝ≥0) :=
        (hπiff ω s.toNNReal).2 ⟨s, hs0, (Real.coe_toNNReal s hs0).ge, hRal.mono hs.2, hsl⟩
      rw [hR] at h3
      have h4 : R ≤ s.toNNReal := WithTop.coe_le_coe.1 h3
      have h5 : (R : ℝ) ≤ (s.toNNReal : ℝ) := by exact_mod_cast h4
      rwa [Real.coe_toNNReal s hs0] at h5
    have hρR : ∀ ω ∈ Ak k, ρ ω ≠ ⊤ → ∃ T R : ℝ≥0, τ ω = T ∧ π ω = R ∧ ρ ω = R := by
      intro ω hω hne
      obtain ⟨T, hT, -⟩ := hAp ω hω.1
      have hπne : π ω ≠ ⊤ := ne_top_of_le_ne_top hne (le_max_right _ _)
      obtain ⟨R, hR⟩ := WithTop.ne_top_iff_exists.1 hπne
      have hTR := (hfacts ω hω T R hT hR.symm).1
      refine ⟨T, R, hT, hR.symm, ?_⟩
      show max (τ ω) (π ω) = R
      rw [hT, ← hR]
      exact max_eq_right (WithTop.coe_le_coe.2 hTR)
    -- the return of the curve
    have hpair : ∀ ω ∈ Ak k, ∀ t : ℝ≥0, τ ω ≤ t → (t : WithTop ℝ≥0) ≤ ρ ω → f u ∉ fwdHull (drive κ B ω) t →
        f v ∉ fwdHull (drive κ B ω) t → pairR (fwdMap (drive κ B ω) t (f u)) (fwdMap (drive κ B ω) t (f v)) ≤ r := by
      intro ω hω t hτt _ hu hv
      obtain ⟨T, hT, -, hmin⟩ := hAp ω hω.1
      rw [hT] at hτt
      have hTt : (T : ℝ) ≤ t := by exact_mod_cast WithTop.coe_le_coe.1 hτt
      have hTal := hal ω T hT
      have hut : u ∈ slitDom D f (drive κ B ω) t := ⟨huD, hfu, hu⟩
      have hvt : v ∈ slitDom D f (drive κ B ω) t := ⟨hvD, hfv, hv⟩
      have hclose : ∀ p : ℂ, p ∈ slitDom D f (drive κ B ω) T → slitRad f (drive κ B ω) p T ≤ 16 * c →
          slitDist D f (drive κ B ω) p t ≤ 32 * c := by
        intro p hp hpr
        have h1 := slitDist_anti (D := D) (f := f) (W := drive κ B ω) (z := p) hTt (b2_compl h.holo h.bij T)
        have h2 := b2_dist_le h.isOpen h.holo h.bij (hUc ω) (hU0 ω) T.coe_nonneg hp
        linarith
      have h4 : 4 * (32 * c) ≤ ‖u - v‖ := by linarith
      have hfin : 2 * (32 * c / ‖u - v‖) ^ (1 / 2 : ℝ) ≤ r := by
        have h32 : (32 : ℝ) ^ (1 / 2 : ℝ) ≤ 6 := by
          rw [← Real.sqrt_eq_rpow]
          exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        have e1 : (32 * c / ‖u - v‖) ^ (1 / 2 : ℝ) = (32 : ℝ) ^ (1 / 2 : ℝ) * (c / ‖u - v‖) ^ (1 / 2 : ℝ) := by
          rw [mul_div_assoc, Real.mul_rpow (by norm_num) (by positivity)]
        have h5 := mul_le_mul_of_nonneg_right h32 (show 0 ≤ (c / ‖u - v‖) ^ (1 / 2 : ℝ) by positivity)
        rw [e1, hrdef]
        linarith
      rcases min_le_iff.1 hmin with hm | hm
      · have hp : u ∈ slitDom D f (drive κ B ω) T := ⟨huD, hfu, hTal.1⟩
        exact (b2_pairR h.isOpen h.holo h.bij (hUc ω) (hU0 ω) t.coe_nonneg hut hvt (by positivity)
          (hclose u hp hm) h4).trans hfin
      · have hp : v ∈ slitDom D f (drive κ B ω) T := ⟨hvD, hfv, hTal.2⟩
        have h5 := b2_pairR h.isOpen h.holo h.bij (hUc ω) (hU0 ω) t.coe_nonneg hvt hut (show 0 < 32 * c by positivity)
          (hclose v hp hm) (by rwa [norm_sub_rev])
        rw [norm_sub_rev v u, b2_pairR_comm] at h5
        exact h5.trans hfin
    have hfall : ∀ ω ∈ Ak k, ρ ω ≠ ⊤ → FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal (f u) ≤
        FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f u) - δ := by
      intro ω hω hne
      obtain ⟨T, R, hT, hR, hρe⟩ := hρR ω hω hne
      rw [hρe, hT, WithTop.untopD_coe, WithTop.untopD_coe]
      have h1 := (hfacts ω hω T R hT hR).2.2.1
      have h2 := (hτk ω hω T hT).1
      have h3 : lv = ((k : ℝ) - 1) * δ - δ := by rw [hlv]; ring
      linarith
    have h1 := hret hS hfu hfv hfuv (r₀ := r) (y := δ) hr0 hr hδ (σ := τ) (ρ := ρ) hτ hρ (fun ω => le_max_left _ _)
      (A := Ak k) (hAk k) (fun ω hω => hω.2.1) hpair hfall
    have h2 := hfar P B 𝓕 hS D f h.isOpen h.holo h.bij u huD v hvD h.ne ρ hρ (Ak k)
      (IsStoppingTime.measurableSpace_mono hτ hρ (fun ω => le_max_left _ _) _ (hAk k)) e e' he he'
    have hsub : Ak k ∩ F ∩ H' ⊆ Ak k ∩ {ω | ρ ω ≠ ⊤} ∩ H' := by
      rintro ω ⟨⟨hω, T, t, hT, hTt, htal, htf⟩, hH'⟩
      refine ⟨⟨hω, ?_⟩, hH'⟩
      have h3 := (hτk ω hω T hT).2
      have h4 : FwdClock.fwdLogCR (drive κ B ω) t (f u) ≤ lv := by
        have h5 : lv = (k : ℝ) * δ - y := by rw [hlv, hδdef]; ring
        linarith
      have h6 : π ω ≤ t := (hπiff ω t).2 ⟨t, t.coe_nonneg, le_rfl, htal, h4⟩
      have h7 : ρ ω ≤ t := max_le (by rw [hT]; exact WithTop.coe_le_coe.2 hTt) h6
      exact ne_top_of_le_ne_top WithTop.coe_ne_top h7
    set M1 : ℝ := 2 * Cd * (e * e') ^ μ * (‖deriv f u‖ * ‖deriv f v‖) ^ μ * Real.exp (-μ * lv) with hM1
    have hM10 : 0 ≤ M1 := by rw [hM1]; positivity
    have hpt : ∀ ω ∈ Ak k ∩ {ω | ρ ω ≠ ⊤},
        ENNReal.ofReal (Cd * farBound κ η (slitRad f (drive κ B ω) u ((ρ ω).untopD 0).toReal)
          (slitRad f (drive κ B ω) v ((ρ ω).untopD 0).toReal) e e' ‖u - v‖) ≤
        ENNReal.ofReal M1 *
          ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal (f v))) := by
      rintro ω ⟨hω, hne⟩
      obtain ⟨T, R, hT, hR, hρe⟩ := hρR ω hω hne
      obtain ⟨hTR, hlow, -, hRal⟩ := hfacts ω hω T R hT hR
      have hTR' : (T : ℝ) ≤ R := by exact_mod_cast hTR
      rw [← ENNReal.ofReal_mul hM10, hρe, WithTop.untopD_coe]
      refine ENNReal.ofReal_le_ofReal ?_
      set Lu := slitRad f (drive κ B ω) u R with hLu
      set Lv := slitRad f (drive κ B ω) v R with hLv
      have hLu0 : 0 < Lu := div_pos (Real.exp_pos _) hpu
      have hLv0 : 0 < Lv := div_pos (Real.exp_pos _) hpv
      have hmin : min Lu Lv ≤ 16 * c := by
        obtain ⟨T', hT', -, hm⟩ := hAp ω hω.1
        have e1 : T' = T := WithTop.coe_injective (hT'.symm.trans hT)
        rw [e1] at hm
        have au : Lu ≤ slitRad f (drive κ B ω) u T := div_le_div_of_nonneg_right
          (Real.exp_le_exp.2 (b2_logCR_anti (hUc ω) hfu T.coe_nonneg hTR' hRal.1)) hpu.le
        have av : Lv ≤ slitRad f (drive κ B ω) v T := div_le_div_of_nonneg_right
          (Real.exp_le_exp.2 (b2_logCR_anti (hUc ω) hfv T.coe_nonneg hTR' hRal.2)) hpv.le
        exact (min_le_min au av).trans hm
      have h16 : min Lu Lv / ‖u - v‖ ≤ 1 := (div_le_one hd0).2 (by linarith)
      have h17 : (min Lu Lv / ‖u - v‖) ^ (1 - κ / 8) ≤ 1 :=
        Real.rpow_le_one (div_nonneg (le_min hLu0.le hLv0.le) hd0.le) h16 hlam
      have h18 : (e * e' / (Lu * Lv)) ^ μ = (e * e') ^ μ * (Lu * Lv) ^ (-μ) := by
        rw [Real.div_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), div_eq_mul_inv]
      have h19 : (Lu * Lv) ^ (-μ) = Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) R (f u)) *
          Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) R (f v)) * (‖deriv f u‖ * ‖deriv f v‖) ^ μ :=
        b2_weight _ _ _ hpu hpv
      have h20 : Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) R (f u)) ≤ Real.exp (-μ * lv) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left hlow (by linarith))
      have h21 : (e * e' / (Lu * Lv)) ^ μ ≤ (e * e') ^ μ * (Real.exp (-μ * lv) *
          Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) R (f v)) * (‖deriv f u‖ * ‖deriv f v‖) ^ μ) := by
        rw [h18, h19]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h20 (Real.exp_pos _).le) (by positivity)
      have h22 : farBound κ η Lu Lv e e' ‖u - v‖ ≤ (e * e') ^ μ * (Real.exp (-μ * lv) *
          Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) R (f v)) * (‖deriv f u‖ * ‖deriv f v‖) ^ μ) * 2 := by
        rw [farBound, ← hμ]
        refine mul_le_mul h21 (by linarith) ?_ (by positivity)
        have := Real.rpow_nonneg (div_nonneg (le_min hLu0.le hLv0.le) hd0.le) (1 - κ / 8)
        linarith
      refine (mul_le_mul_of_nonneg_left h22 hCd.le).trans_eq ?_
      rw [hM1]; ring
    have hmeas : MeasurableSet (Ak k ∩ {ω | ρ ω ≠ ⊤}) := by
      refine (hAkm k).inter ?_
      have e1 : {ω | ρ ω ≠ ⊤} = ⋃ n : ℕ, {ω | ρ ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} := by
        have := iUnion_le_nat ρ univ
        simpa only [univ_inter] using this
      rw [e1]
      exact MeasurableSet.iUnion fun n => 𝓕.le _ _ (hρ _)
    have h3 : ∫⁻ ω in Ak k, ENNReal.ofReal ((sine (fwdMap (drive κ B ω) ((τ ω).untopD 0).toReal (f u)) + r) *
          Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f v))) ∂P ≤
        ENNReal.ofReal (ε + r) * ∫⁻ ω in Ak k,
          ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f v))) ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (hAkm k) fun ω hω => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
      obtain ⟨T, hT, hsin, -⟩ := hAp ω hω.1
      rw [hT, WithTop.untopD_coe]
      linarith
    have h4 : ENNReal.ofReal M1 * ∫⁻ ω in Ak k,
          ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f v))) ∂P ≤
        ENNReal.ofReal (2 * Cd * Real.exp 1 * (e * e') ^ μ) * ∫⁻ ω in Ak k, g ω ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (hAkm k) fun ω hω => ?_
      obtain ⟨T, hT, -⟩ := hAp ω hω.1
      simp only [hg]
      rw [← ENNReal.ofReal_mul hM10, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hT, WithTop.untopD_coe]
      have h5 : (slitRad f (drive κ B ω) u T * slitRad f (drive κ B ω) v T) ^ (-μ) =
          Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) T (f u)) *
            Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) T (f v)) * (‖deriv f u‖ * ‖deriv f v‖) ^ μ :=
        b2_weight _ _ _ hpu hpv
      have h6 : Real.exp (-μ * lv) ≤ Real.exp 1 * Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) T (f u)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have h7 := (hτk ω hω T hT).2
        have h8 : lv = (k : ℝ) * δ - y := by rw [hlv, hδdef]; ring
        have h9 : μ * (FwdClock.fwdLogCR (drive κ B ω) T (f u) - lv) ≤ μ * y :=
          mul_le_mul_of_nonneg_left (by linarith) hμ0.le
        have h10 : μ * y ≤ 1 * 1 := mul_le_mul hμ1 (by linarith) hy.le zero_le_one
        linarith
      rw [h5, hM1]
      have h11 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 2 * Cd * (e * e') ^ μ * (‖deriv f u‖ * ‖deriv f v‖) ^ μ *
        Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) T (f v)) by positivity)
      linear_combination h11
    calc P (Ak k ∩ F ∩ H') ≤ P (Ak k ∩ {ω | ρ ω ≠ ⊤} ∩ H') := measure_mono hsub
      _ ≤ ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤}, ENNReal.ofReal (Cd * farBound κ η
            (slitRad f (drive κ B ω) u ((ρ ω).untopD 0).toReal)
            (slitRad f (drive κ B ω) v ((ρ ω).untopD 0).toReal) e e' ‖u - v‖) ∂P := h2
      _ ≤ ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤}, ENNReal.ofReal M1 *
            ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal (f v))) ∂P :=
          setLIntegral_mono' hmeas hpt
      _ = ENNReal.ofReal M1 * ∫⁻ ω in Ak k ∩ {ω | ρ ω ≠ ⊤},
            ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((ρ ω).untopD 0).toReal (f v))) ∂P :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M1 * (ENNReal.ofReal (Cr / δ) * (ENNReal.ofReal (ε + r) * ∫⁻ ω in Ak k,
            ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f v))) ∂P)) :=
          mul_le_mul_right (h1.trans (mul_le_mul_right h3 _)) _
      _ = ENNReal.ofReal (Cr / δ) * ENNReal.ofReal (ε + r) * (ENNReal.ofReal M1 * ∫⁻ ω in Ak k,
            ENNReal.ofReal (Real.exp (-μ * FwdClock.fwdLogCR (drive κ B ω) ((τ ω).untopD 0).toReal (f v))) ∂P) := by
          ring
      _ ≤ ENNReal.ofReal (Cr / δ) * ENNReal.ofReal (ε + r) *
            (ENNReal.ofReal (2 * Cd * Real.exp 1 * (e * e') ^ μ) * ∫⁻ ω in Ak k, g ω ∂P) := mul_le_mul_right h4 _
      _ = ENNReal.ofReal M * ∫⁻ ω in Ak k, g ω ∂P := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [hM, hδdef]
          field_simp
          ring
  calc P (A ∩ F ∩ H') ≤ P (⋃ k, Ak k ∩ F ∩ H') := measure_mono (by rw [← iUnion_inter, ← iUnion_inter, hUn])
    _ ≤ ∑' k, P (Ak k ∩ F ∩ H') := measure_iUnion_le _
    _ ≤ ∑' k, ENNReal.ofReal M * ∫⁻ ω in Ak k, g ω ∂P := ENNReal.tsum_le_tsum hk
    _ = ENNReal.ofReal M * ∫⁻ ω in A, g ω ∂P := by
        rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hAkm hdisj, hUn]

set_option maxHeartbeats 1000000 in
-- One long assembly of the estimates around the same stopping times.
/-- **Case B, error**, for a Brownian motion all of whose paths are continuous and start at zero. -/
theorem b2_core {κ η c₀ C₀ α : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : ℝ≥0 → Ω → ℝ),
      IsBrownianReal G P → (∀ t, Measurable (G t)) → (∀ ω, Continuous (G · ω)) → (∀ ω, G 0 ω = 0) →
      ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w →
      (∀ᵐ ω ∂P, G1zDrvGood (drive κ G ω) ∧ GoodPath f (drive κ G ω) z w) → ∀ c c₁ e e' x : ℝ, 0 < e → 10000 * e ≤ c →
      100 * c ≤ c₁ → 100 * c₁ ≤ 1 → 100 * c₁ ≤ ‖z - w‖ → 0 < e' → 10000 * e' ≤ c₁ → 0 < x → x ≤ 1 / 2 →
      P.real {ω | CaseB f (drive κ G ω) z w c c₁ ∧ ¬MainB D f (drive κ G ω) z w c c₁ e ∧ Hits D f (drive κ G ω) z e ∧
          Hits D f (drive κ G ω) w e'} ≤
        C * ((c / ‖z - w‖) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e') ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8))) +
          (e' / c₁) ^ (1 - κ / 8) * e ^ (1 - κ / 8) * (x + e ^ α + (c / ‖z - w‖) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ))) := by
  obtain ⟨K, hK, hchain⟩ := b2_chain hη
  obtain ⟨Cf, hCf, hfar⟩ := far_start hη hη2
  obtain ⟨Cs, hCs, hss⟩ := C4Sine.small_sine
  obtain ⟨C₁, hC₁, hOne⟩ := one_after_le ⟨hη.1, hη.2.1⟩ h1
  obtain ⟨hc₀, hC₀, hα, hop⟩ := h1
  have hκ0 : 0 < κ := hη.1
  have hκ4 : κ < 4 := hη.2.1
  have hN := b2_farN_pos hη
  have hm : 0 < c4m κ := lt_min (by linarith) (by linarith)
  set b₀ : ℝ := (1 / (384 * farN κ η ^ 3)) ^ 2 with hb₀
  have hb₀0 : 0 < b₀ := by rw [hb₀]; positivity
  set W0 : ℝ := 8 * farC κ η with hW0
  have hW00 : 0 < W0 := by rw [hW0]; exact mul_pos (by norm_num) (farC_pos hη)
  set K1 : ℝ := 6 * c₀ + C₀ * (4 * (2 : ℝ) ^ α + 2) with hK1
  set K2 : ℝ := 4 * (c₀ + C₀) with hK2
  set K3 : ℝ := K1 + 64 * Cs * K2 / c4m κ with hK3
  have hK10 : 0 < K1 := by rw [hK1]; positivity
  have hK20 : 0 < K2 := by rw [hK2]; positivity
  have hK30 : 0 < K3 := by rw [hK3]; positivity
  set CA : ℝ := Cf / b₀ ^ (1 / 8 : ℝ) with hCA
  set CB : ℝ := 5 * K * (2 * Cs + 12) * W0 with hCB
  set CD : ℝ := 8 * C₁ * K3 with hCD
  have hCA0 : 0 < CA := by rw [hCA]; exact div_pos hCf (Real.rpow_pos_of_pos hb₀0 _)
  have hCB0 : 0 < CB := by rw [hCB]; positivity
  have hCD0 : 0 < CD := by rw [hCD]; positivity
  refine ⟨CA + CB + CD, by positivity, ?_⟩
  intro Ω mΩ P _ G hGB hGm hGc hG0 D f z w h hgood c c₁ e e' x he hec hcc hc1 hcd he' he'c hx hx2
  set μ : ℝ := 1 - κ / 8 - η with hμ
  set lam : ℝ := 1 - κ / 8 with hlamdef
  have hlam0 : 0 < lam := by rw [hlamdef]; linarith
  have hlam1 : lam ≤ 1 := by rw [hlamdef]; linarith
  have hc : 0 < c := by linarith
  have hc10 : 0 < c₁ := by linarith
  have hd0 : 0 < ‖z - w‖ := by linarith
  set b : ℝ := c / ‖z - w‖ with hb
  have hbpos : 0 < b := div_pos hc hd0
  have hb4 : b ≤ 1 / 10000 := by
    rw [hb, div_le_iff₀ hd0]; linarith
  set X : ℝ := x ^ (-2 : ℝ) with hX
  have hX4 : 4 ≤ X := by
    rw [hX, Real.rpow_neg hx.le, Real.rpow_two]
    have h5 : x ^ 2 ≤ 1 / 4 := by nlinarith
    calc (4 : ℝ) = (1 / 4)⁻¹ := by norm_num
      _ ≤ (x ^ 2)⁻¹ := inv_anti₀ (by positivity) h5
  set W : ℝ := 1 + ‖z - w‖ ^ (-lam) with hW
  have hW1 : 0 < W := by rw [hW]; positivity
  set T1 : ℝ := b ^ (1 / 8 : ℝ) * X * (e * e') ^ μ * W with hT1
  set T2 : ℝ := (e' / c₁) ^ lam * e ^ lam * (x + e ^ α + b ^ (1 / 8 : ℝ) * X) with hT2
  have hX0 : 0 < X := by linarith
  have hT10 : 0 ≤ T1 := by rw [hT1]; positivity
  have hT20 : 0 ≤ T2 := by rw [hT2]; positivity
  set E : Set Ω := {ω | CaseB f (drive κ G ω) z w c c₁ ∧ ¬MainB D f (drive κ G ω) z w c c₁ e ∧
    Hits D f (drive κ G ω) z e ∧ Hits D f (drive κ G ω) w e'} with hE
  show P.real E ≤ (CA + CB + CD) * (T1 + T2)
  by_cases hfarcase : b₀ < b
  · have h2 := hfar P G hGB D f z w h e e' he he'
    have h3 : P.real E ≤ P.real {ω | Hits D f (drive κ G ω) z e ∧ Hits D f (drive κ G ω) w e'} :=
      measureReal_mono (fun ω hω => ⟨hω.2.2.1, hω.2.2.2⟩)
    have h4 : b₀ ^ (1 / 8 : ℝ) ≤ b ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hb₀0.le hfarcase.le (by norm_num)
    have h5 : Cf * ((e * e') ^ μ * W) ≤ CA * T1 := by
      have h6 : b₀ ^ (1 / 8 : ℝ) * 1 ≤ b ^ (1 / 8 : ℝ) * X :=
        mul_le_mul h4 (by linarith) zero_le_one (by positivity)
      have e1 : Cf * ((e * e') ^ μ * W) = CA * (b₀ ^ (1 / 8 : ℝ) * 1 * ((e * e') ^ μ * W)) := by
        have := (Real.rpow_pos_of_pos hb₀0 (1 / 8)).ne'
        rw [hCA]; field_simp
      have e2 : T1 = b ^ (1 / 8 : ℝ) * X * ((e * e') ^ μ * W) := by rw [hT1]; ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h6 (by positivity)) hCA0.le
    have h7 : CA * T1 ≤ (CA + CB + CD) * (T1 + T2) :=
      mul_le_mul (by linarith) (by linarith) hT10 (by positivity)
    exact h3.trans (h2.trans (h5.trans h7))
  rw [not_lt] at hfarcase
  have hS := FieldLawler.smSetup_natFilt hGB hGm hGc hG0
  set 𝓕 := FieldLawler.natFilt G hGm with h𝓕
  have hUc : ∀ ω, Continuous (drive κ G ω) := fun ω =>
    continuous_const.mul ((hGc ω).comp continuous_real_toNNReal)
  have hU0 : ∀ ω, drive κ G ω 0 = 0 := fun ω => by simp [drive, hG0 ω]
  have hzD : z ∈ D := h.left (mem_ball_self one_pos)
  have hwD : w ∈ D := h.right (mem_ball_self one_pos)
  have hfz : 0 < (f z).im := h.bij.mapsTo hzD
  have hfw : 0 < (f w).im := h.bij.mapsTo hwD
  set p : ℝ := ‖deriv f z‖ with hp
  set q : ℝ := ‖deriv f w‖ with hq
  have hp0 : 0 < p := h.facts.2.1
  have hq0 : 0 < q := h.symm.facts.2.1
  set ε : ℝ := Cs * (4 * b) ^ (1 / 8 : ℝ) with hε
  have hε0 : 0 ≤ ε := by rw [hε]; positivity
  set r : ℝ := 12 * b ^ (1 / 2 : ℝ) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have hrN : r ≤ 1 / (32 * farN κ η ^ 3) := by
    have h5 : b ^ (1 / 2 : ℝ) ≤ 1 / (384 * farN κ η ^ 3) := by
      rw [← Real.sqrt_eq_rpow]
      have h6 := Real.sqrt_le_sqrt hfarcase
      rwa [hb₀, Real.sqrt_sq (by positivity)] at h6
    have e1 : (1 : ℝ) / (32 * farN κ η ^ 3) = 12 * (1 / (384 * farN κ η ^ 3)) := by
      field_simp
      ring
    rw [hr, e1]
    exact mul_le_mul_of_nonneg_left h5 (by norm_num)
  have hb18 : b ^ (1 / 2 : ℝ) ≤ b ^ (1 / 8 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hbpos (by linarith) (by norm_num)
  have h4b : (4 * b) ^ (1 / 8 : ℝ) ≤ 2 * b ^ (1 / 8 : ℝ) := by
    have h6 : (4 : ℝ) ^ (1 / 8 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h7 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [Real.mul_rpow (by norm_num) hbpos.le]
    exact mul_le_mul_of_nonneg_right (h6.trans h7.le) (by positivity)
  have hε2 : ε ≤ 2 * Cs * b ^ (1 / 8 : ℝ) := by
    rw [hε]
    have := mul_le_mul_of_nonneg_left h4b hCs.le
    linarith
  -- the two stopping times
  set Cz : Set E2 := {y | y.1.2 ≤ Real.log (16 * c * p) ∧ y.1.1.im ≤ ε * ‖y.1.1‖} with hCz
  set Cw : Set E2 := {y | y.1.2 ≤ Real.log (16 * c * p) ∧ y.2.1.im ≤ ε * ‖y.2.1‖} with hCw
  have hcl1 : IsClosed {y : E2 | y.1.2 ≤ Real.log (16 * c * p)} :=
    isClosed_le (continuous_snd.comp continuous_fst) continuous_const
  have hCzc : IsClosed Cz := hcl1.inter (isClosed_le (Complex.continuous_im.comp (continuous_fst.comp continuous_fst))
    (continuous_const.mul (continuous_fst.comp continuous_fst).norm))
  have hCwc : IsClosed Cw := hcl1.inter (isClosed_le (Complex.continuous_im.comp (continuous_fst.comp continuous_snd))
    (continuous_const.mul (continuous_fst.comp continuous_snd).norm))
  obtain ⟨τz, hτz, hzi, hza⟩ := _root_.MoT.N23.exists_first_time hS κ hfz hfw hCzc
  obtain ⟨τw, hτw, hwi, hwa⟩ := _root_.MoT.N23.exists_first_time hS κ hfz hfw hCwc
  set O : Set E2 := {y | Real.log (c₁ / 8 * q) ≤ y.2.2} with hO
  have hOm : MeasurableSet O := measurableSet_le measurable_const (measurable_snd.comp measurable_snd)
  set Az : Set Ω := {ω | τz ω ≠ ⊤ ∧ farState (drive κ G ω) (f z) (f w) ((τz ω).untopD 0).toReal ∈ O} with hAz
  set Aw : Set Ω := {ω | τw ω ≠ ⊤ ∧ farState (drive κ G ω) (f z) (f w) ((τw ω).untopD 0).toReal ∈ O} with hAw
  have hAzm : MeasurableSet[hτz.measurableSpace] Az :=
    measurableSet_state_stop hS κ hfz hfw hτz (fun ω t ht => (hza ω t ht).1) hOm
  have hAwm : MeasurableSet[hτw.measurableSpace] Aw :=
    measurableSet_state_stop hS κ hfz hfw hτw (fun ω t ht => (hwa ω t ht).1) hOm
  have hrad : ∀ (U : ℝ → ℝ) (y : ℂ) (t a : ℝ), 0 < ‖deriv f y‖ → 0 < a →
      (slitRad f U y t ≤ a ↔ FwdClock.fwdLogCR U t (f y) ≤ Real.log (a * ‖deriv f y‖)) := by
    intro U y t a hy ha
    rw [slitRad, div_le_iff₀ hy, ← Real.le_log_iff_exp_le (mul_pos ha hy)]
  have hrad' : ∀ (U : ℝ → ℝ) (y : ℂ) (t a : ℝ), 0 < ‖deriv f y‖ → 0 < a →
      (a ≤ slitRad f U y t ↔ Real.log (a * ‖deriv f y‖) ≤ FwdClock.fwdLogCR U t (f y)) := by
    intro U y t a hy ha
    rw [slitRad, le_div_iff₀ hy, Real.log_le_iff_le_exp (mul_pos ha hy)]
  -- what holds at the two times
  have hz_at : ∀ ω, ∀ T : ℝ≥0, τz ω = T → slitRad f (drive κ G ω) z T ≤ 16 * c ∧
      sine (fwdMap (drive κ G ω) T (f z)) ≤ ε := by
    intro ω T hT
    obtain ⟨hal, h5, h6⟩ := hza ω T hT
    refine ⟨(hrad _ z _ _ hp0 (by positivity)).2 h5, ?_⟩
    have him : 0 < (fwdMap (drive κ G ω) T (f z)).im := FwdHolo.mapsTo_fwdMap (hUc ω) T.coe_nonneg ⟨hfz, hal.1⟩
    have hn : 0 < ‖fwdMap (drive κ G ω) T (f z)‖ := him.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    exact (div_le_iff₀ hn).2 h6
  have hw_at : ∀ ω, ∀ T : ℝ≥0, τw ω = T → slitRad f (drive κ G ω) z T ≤ 16 * c ∧
      sine (fwdMap (drive κ G ω) T (f w)) ≤ ε := by
    intro ω T hT
    obtain ⟨hal, h5, h6⟩ := hwa ω T hT
    refine ⟨(hrad _ z _ _ hp0 (by positivity)).2 h5, ?_⟩
    have him : 0 < (fwdMap (drive κ G ω) T (f w)).im := FwdHolo.mapsTo_fwdMap (hUc ω) T.coe_nonneg ⟨hfw, hal.2⟩
    have hn : 0 < ‖fwdMap (drive κ G ω) T (f w)‖ := him.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    exact (div_le_iff₀ hn).2 h6
  have hOrad : ∀ ω, ∀ T : ℝ≥0, farState (drive κ G ω) (f z) (f w) T ∈ O → c₁ / 8 ≤ slitRad f (drive κ G ω) w T :=
    fun ω T hT => (hrad' _ w _ _ hq0 (by positivity)).2 hT
  -- meeting a disc before the time `τz`
  set R : ℝ := e * (1 + 2 * x) with hR
  set V : ℝ → Set ℂ := fun s => f '' (ball z s ∩ D) with hV
  set Gs : ℝ → Set Ω := fun s => ⋃ m : {m : ℚ // 0 ≤ m},
    ({ω | trace (drive κ G ω) ((m : ℚ) : ℝ) ∈ V s} ∩ {ω | ((((m : ℚ) : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τz ω})
        with hGs
  have hGsm : ∀ s, MeasurableSet[hτz.measurableSpace] (Gs s) := by
    intro s
    refine @MeasurableSet.iUnion Ω _ hτz.measurableSpace _ _ fun m => ?_
    set n : ℝ≥0 := ((m : ℚ) : ℝ).toNNReal with hn
    have hmn : (n : ℝ) = ((m : ℚ) : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast m.2)
    have hMm : MeasurableSet[𝓕 n] {ω | trace (drive κ G ω) ((m : ℚ) : ℝ) ∈ V s} := by
      rw [← hmn]
      exact (Thm18Asm.LWFar.measurable_sleTrace_adapt hS κ n)
        (isOpen_disc_image h.isOpen h.holo h.bij z s).measurableSet
    have h5 : MeasurableSet[(isStoppingTime_const 𝓕 n).measurableSpace]
        {ω | trace (drive κ G ω) ((m : ℚ) : ℝ) ∈ V s} := by
      rw [IsStoppingTime.measurableSpace_const]; exact hMm
    have h6 := (isStoppingTime_const 𝓕 n).measurableSet_inter_le hτz _ h5
    exact IsStoppingTime.measurableSpace_mono ((isStoppingTime_const 𝓕 n).min hτz) hτz (fun ω => min_le_right _ _) _ h6
  have hGsiff : ∀ ω, G1zDrvGood (drive κ G ω) → GoodPath f (drive κ G ω) z w → ∀ s : ℝ, ∀ T : ℝ≥0, τz ω = T →
      (ω ∈ Gs s ↔ HitsBy D f (drive κ G ω) z s T) := by
    intro ω hG hP s T hT
    constructor
    · intro hω
      obtain ⟨m, hm1, hm2⟩ := mem_iUnion.1 hω
      have hm0 : (0 : ℝ) ≤ ((m : ℚ) : ℝ) := by exact_mod_cast m.2
      have h5 : (((m : ℚ) : ℝ).toNNReal : WithTop ℝ≥0) ≤ T := le_of_le_of_eq hm2 hT
      have h6 : ((m : ℚ) : ℝ) ≤ T := by
        have h7 : (((m : ℚ) : ℝ).toNNReal : ℝ) ≤ T := by exact_mod_cast WithTop.coe_le_coe.1 h5
        rwa [Real.coe_toNNReal _ hm0] at h7
      exact ⟨_, hm1, _, ⟨hm0, h6⟩, rfl⟩
    · rintro ⟨y, hy, t, ht, rfl⟩
      have ht0 : 0 < t := by
        refine ht.1.lt_of_ne fun h0 => ?_
        rw [← h0, hP.tr0] at hy
        obtain ⟨a, ha, ha0⟩ := hy
        have h5 : 0 < (f a).im := h.bij.mapsTo ha.2
        rw [ha0, Complex.zero_im] at h5
        exact lt_irrefl _ h5
      obtain ⟨m, hm0, hmt, hmV⟩ := exists_rat_lt_of_open hP.tr (isOpen_disc_image h.isOpen h.holo h.bij z s) ht0 hy
      refine mem_iUnion.2 ⟨⟨m, hm0⟩, hmV, ?_⟩
      show ((((m : ℚ) : ℝ).toNNReal : ℝ≥0) : WithTop ℝ≥0) ≤ τz ω
      rw [hT]
      refine WithTop.coe_le_coe.2 (Real.toNNReal_le_iff_le_coe.2 ?_)
      exact hmt.le.trans ht.2
  set AI : Set Ω := Az ∩ (Gs R \ Gs e) with hAI
  have hAIm : MeasurableSet[hτz.measurableSpace] AI := hAzm.inter ((hGsm R).diff (hGsm e))
  set S1 : Set Ω := Aw ∩ {ω | ∃ T t : ℝ≥0, τw ω = T ∧ T ≤ t ∧ Alive (drive κ G ω) (f w) (f z) t ∧
      FwdClock.fwdLogCR (drive κ G ω) t (f w) ≤ FwdClock.fwdLogCR (drive κ G ω) T (f w) - 1 / 2} ∩
    {ω | Hits D f (drive κ G ω) w e' ∧ Hits D f (drive κ G ω) z e} with hS1
  set S2 : Set Ω := Az ∩ {ω | ∃ T t : ℝ≥0, τz ω = T ∧ T ≤ t ∧ Alive (drive κ G ω) (f z) (f w) t ∧
      FwdClock.fwdLogCR (drive κ G ω) t (f z) ≤ FwdClock.fwdLogCR (drive κ G ω) T (f z) - x ^ 2 / 4} ∩
    {ω | Hits D f (drive κ G ω) z e ∧ Hits D f (drive κ G ω) w e'} with hS2
  set S3 : Set Ω := AI ∩ {ω | Hits D f (drive κ G ω) w e'} with hS3
  have he1 : e ≤ 1 / 4 := by linarith
  have hR1 : R ≤ 2 * e := by
    rw [hR]
    have := mul_le_mul_of_nonneg_left (show 1 + 2 * x ≤ 2 by linarith) he.le
    linarith
  have heR : e ≤ R := by
    rw [hR]
    have := mul_le_mul_of_nonneg_left (show 1 ≤ 1 + 2 * x by linarith) he.le
    linarith
  -- **The event is covered by three.**
  have hcover : ∀ᵐ ω ∂P, ω ∈ E → ω ∈ S1 ∪ S2 ∪ S3 := by
    filter_upwards [hgood] with ω hω hmem
    obtain ⟨hG, hP⟩ := hω
    obtain ⟨⟨s0, hs0, hzs0, hws0⟩, hnM, hHz, hHw⟩ := hmem
    set U := drive κ G ω with hU
    have hzmem : ∀ t : ℝ, 0 ≤ t → z ∈ slitDom D f U t := fun t ht => ⟨hzD, hfz, hP.left t ht⟩
    have hwmem : ∀ t : ℝ, 0 ≤ t → w ∈ slitDom D f U t := fun t ht => ⟨hwD, hfw, hP.right t ht⟩
    have hle : ∀ y, y ∈ D → ∀ t : ℝ, 0 ≤ t → y ∈ slitDom D f U t → slitDist D f U y t ≤ 2 * slitRad f U y t :=
      fun y _ t ht hy => b2_dist_le h.isOpen h.holo h.bij (hUc ω) (hU0 ω) ht hy
    have hge : ∀ y, ∀ t : ℝ, 0 ≤ t → y ∈ slitDom D f U t → slitRad f U y t ≤ 2 * slitDist D f U y t :=
      fun y t ht hy => b2_rad_le h.isOpen h.holo h.bij (hUc ω) (hU0 ω) ht hy
    have hz1 : 1 ≤ slitDist D f U z 0 := b2_one_le_dist hG h.holo h.bij h.left
    have hw1 : 1 ≤ slitDist D f U w 0 := b2_one_le_dist hG h.holo h.bij h.right
    have hanti : ∀ y, ∀ s t : ℝ, s ≤ t → slitDist D f U y t ≤ slitDist D f U y s :=
      fun y s t hst => slitDist_anti hst (b2_compl h.holo h.bij s)
    obtain ⟨⟨_, hza'⟩, ⟨hwc, hwa'⟩⟩ := hP.radii h
    have hzs : slitDist D f U z s0 ≤ 4 * c := by
      have := hle z hzD s0 hs0 (hzmem s0 hs0); linarith
    obtain ⟨a, ha, haz, hfa⟩ := C4Sine.exists_first_time hG h.isOpen h.holo h.bij (z := z) (s := 4 * c) (T := s0)
      (by positivity) hs0 (by linarith) hzs
    -- the time at which the radius of `w` is `c₁/8`
    obtain ⟨u, hu0, hHu⟩ := (b2_hits_iff w e').1 hHw
    have hwu : slitDist D f U w u < e' := (b2_dist_lt_iff hG h.holo h.bij h.right (by linarith) hu0).2 hHu
    have hwur : slitRad f U w u < c₁ / 8 := by
      have := hge w u hu0 (hwmem u hu0); linarith
    have hs0u : s0 < u := by
      by_contra hn
      have h5 := hwa'.antitoneOn (show u ∈ Ici 0 from hu0) (show s0 ∈ Ici 0 from hs0) (not_lt.1 hn)
      linarith
    obtain ⟨t1, ht1, ht1w⟩ : ∃ t ∈ Icc s0 u, slitRad f U w t = c₁ / 8 := by
      have hcont : ContinuousOn (slitRad f U w) (Icc s0 u) := hwc.mono fun y hy => hs0.trans hy.1
      exact intermediate_value_Icc' hs0u.le hcont ⟨hwur.le, by linarith⟩
    have ht10 : 0 ≤ t1 := hs0.trans ht1.1
    have hnH : ¬HitsBy D f U z e t1 := fun hh => hnM ⟨s0, t1, hs0, ht1.1, hzs0, hws0, ht1w, hh⟩
    have hzt1 : e ≤ slitDist D f U z t1 :=
      not_lt.1 fun hh => hnH ((b2_dist_lt_iff hG h.holo h.bij h.left (by linarith) ht10).1 hh)
    have hwt1 : slitDist D f U w t1 ≤ c₁ / 2 := by
      have := hle w hwD t1 ht10 (hwmem t1 ht10); linarith
    have hws : c₁ / 2 < slitDist D f U w s0 := by
      have := hge w s0 hs0 (hwmem s0 hs0); linarith
    obtain ⟨bb, hbb, hbw, hfb⟩ := C4Sine.exists_first_time hG h.isOpen h.holo h.bij (z := w) (s := c₁ / 2) (T := t1)
      (by positivity) ht10 (by linarith) hwt1
    have hs0bb : s0 < bb := by
      by_contra hn
      have h5 := hanti w bb s0 (not_lt.1 hn)
      linarith
    have habb : a ≤ bb := ha.2.trans hs0bb.le
    obtain ⟨t, ht, hsin⟩ := hss U hG D f h.isOpen h.holo h.bij z w (4 * c) (c₁ / 2) a bb
      (hzmem bb (ha.1.trans habb)) hwD (by positivity) (by positivity) (by linarith) (by linarith) ha.1 habb
      (by linarith) (by linarith) haz hfa hbw hfb
    have ht0 : 0 ≤ t := ha.1.trans ht.1
    have htt1 : t ≤ t1 := ht.2.trans hbb.2
    have hzt : slitRad f U z t ≤ 16 * c := by
      have h5 := hge z t ht0 (hzmem t ht0)
      have h6 := hanti z a t ht.1
      linarith
    have hwt : c₁ / 8 ≤ slitRad f U w t := by
      rw [← ht1w]
      exact hwa'.antitoneOn (show t ∈ Ici 0 from ht0) (show t1 ∈ Ici 0 from ht10) htt1
    have hzdt : e ≤ slitDist D f U z t := hzt1.trans (hanti z t t1 htt1)
    have hsin' : min (sine (fwdMap U t (f z))) (sine (fwdMap U t (f w))) ≤ ε := by
      have e1 : 4 * c / ‖z - w‖ = 4 * b := by rw [hb]; ring
      rw [e1] at hsin
      rw [hε]
      exact hsin
    have htn : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht0
    have hstate : ∀ (y : ℂ), y = z ∨ y = w → sine (fwdMap U t (f y)) ≤ ε → (fwdMap U t (f y)).im ≤ ε * ‖fwdMap U t
        (f y)‖ := by
      intro y hy hs
      have hfy : 0 < (f y).im ∧ f y ∉ fwdHull U t := by
        rcases hy with rfl | rfl
        · exact ⟨hfz, hP.left t ht0⟩
        · exact ⟨hfw, hP.right t ht0⟩
      have him : 0 < (fwdMap U t (f y)).im := FwdHolo.mapsTo_fwdMap (hUc ω) ht0 hfy
      have hn : 0 < ‖fwdMap U t (f y)‖ := him.trans_le ((le_abs_self _).trans (Complex.abs_im_le_norm _))
      exact (div_le_iff₀ hn).1 hs
    have halive : Alive U (f z) (f w) t := ⟨hP.left t ht0, hP.right t ht0⟩
    have hlz : FwdClock.fwdLogCR U t (f z) ≤ Real.log (16 * c * p) := (hrad _ z _ _ hp0 (by positivity)).1 hzt
    rcases min_le_iff.1 hsin' with hs | hs
    · -- the sine of `z` is small
      have hmemC : farState U (f z) (f w) t ∈ Cz := ⟨hlz, hstate z (Or.inl rfl) hs⟩
      have h5 : τz ω ≤ t.toNNReal := (hzi ω t.toNNReal).2 ⟨t, ht0, htn.ge, halive, hmemC⟩
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h5)
      have hT' : τz ω = T := hT.symm
      have hTt : (T : ℝ) ≤ t := by
        rw [hT'] at h5
        have h6 : (T : ℝ) ≤ (t.toNNReal : ℝ) := by exact_mod_cast WithTop.coe_le_coe.1 h5
        rwa [htn] at h6
      have hwT : c₁ / 8 ≤ slitRad f U w T :=
        hwt.trans (hwa'.antitoneOn (show (T : ℝ) ∈ Ici 0 from T.coe_nonneg) (show t ∈ Ici 0 from ht0) hTt)
      have hzdT : e ≤ slitDist D f U z T := hzdt.trans (hanti z T t hTt)
      have hAzω : ω ∈ Az := by
        refine ⟨by rw [hT']; exact WithTop.coe_ne_top, ?_⟩
        rw [hT', WithTop.untopD_coe]
        exact (hrad' _ w _ _ hq0 (by positivity)).1 hwT
      by_cases hfallz : ∃ s : ℝ, (T : ℝ) ≤ s ∧ slitDist D f U z s ≤ (1 - x) * slitDist D f U z T
      · obtain ⟨s, hTs, hsle⟩ := hfallz
        have hs0' : 0 ≤ s := T.coe_nonneg.trans hTs
        have hsn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs0'
        have h6 := b2_fall h.isOpen h.holo h.bij (hUc ω) (hU0 ω) (z := z) T.coe_nonneg hTs hx (hP.left s hs0')
          (he.trans_le hzdT) hsle
        refine Or.inl (Or.inr ⟨⟨hAzω, T, s.toNNReal, hT', ?_, ?_, ?_⟩, hHz, hHw⟩)
        · have h7 : (T : ℝ) ≤ (s.toNNReal : ℝ) := by rw [hsn]; exact hTs
          exact_mod_cast h7
        · rw [hsn]; exact ⟨hP.left s hs0', hP.right s hs0'⟩
        · rw [hsn]; exact h6
      · refine Or.inr ⟨⟨hAzω, ?_, ?_⟩, hHw⟩
        · refine (hGsiff ω hG hP R T hT').2 ?_
          obtain ⟨s, hs0', hHs⟩ := (b2_hits_iff z e).1 hHz
          have h6 : slitDist D f U z s < e := (b2_dist_lt_iff hG h.holo h.bij h.left (by linarith) hs0').2 hHs
          have h7 : (T : ℝ) ≤ s := by
            by_contra hn
            have := hanti z s T (not_le.1 hn).le
            linarith
          have h8 : (1 - x) * slitDist D f U z T < slitDist D f U z s :=
            not_le.1 fun hh => hfallz ⟨s, h7, hh⟩
          have h9 : (1 - x) * slitDist D f U z T < e := h8.trans h6
          have h10 : slitDist D f U z T < R := by
            have h11 : e ≤ (1 - x) * R := by
              rw [hR]
              have h12 : 0 ≤ x * (1 - 2 * x) := mul_nonneg hx.le (by linarith)
              have h13 := mul_le_mul_of_nonneg_left (show 1 ≤ (1 - x) * (1 + 2 * x) by linarith) he.le
              linarith
            exact lt_of_mul_lt_mul_left (h9.trans_le h11) (by linarith)
          exact (b2_dist_lt_iff hG h.holo h.bij h.left (by linarith) T.coe_nonneg).1 h10
        · intro hh
          have h6 := (hGsiff ω hG hP e T hT').1 hh
          exact absurd ((b2_dist_lt_iff hG h.holo h.bij h.left (by linarith) T.coe_nonneg).2 h6) (not_lt.2 hzdT)
    · -- the sine of `w` is small
      have hmemC : farState U (f z) (f w) t ∈ Cw := ⟨hlz, hstate w (Or.inr rfl) hs⟩
      have h5 : τw ω ≤ t.toNNReal := (hwi ω t.toNNReal).2 ⟨t, ht0, htn.ge, halive, hmemC⟩
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h5)
      have hT' : τw ω = T := hT.symm
      have hTt : (T : ℝ) ≤ t := by
        rw [hT'] at h5
        have h6 : (T : ℝ) ≤ (t.toNNReal : ℝ) := by exact_mod_cast WithTop.coe_le_coe.1 h5
        rwa [htn] at h6
      have hwT : c₁ / 8 ≤ slitRad f U w T :=
        hwt.trans (hwa'.antitoneOn (show (T : ℝ) ∈ Ici 0 from T.coe_nonneg) (show t ∈ Ici 0 from ht0) hTt)
      have hAwω : ω ∈ Aw := by
        refine ⟨by rw [hT']; exact WithTop.coe_ne_top, ?_⟩
        rw [hT', WithTop.untopD_coe]
        exact (hrad' _ w _ _ hq0 (by positivity)).1 hwT
      have hur : slitRad f U w u ≤ 2 * e' := by
        have := hge w u hu0 (hwmem u hu0); linarith
      have hTu : (T : ℝ) ≤ u := by
        by_contra hn
        have h6 := hwa'.antitoneOn (show u ∈ Ici 0 from hu0) (show (T : ℝ) ∈ Ici 0 from T.coe_nonneg) (not_le.1 hn).le
        linarith
      have hun : (u.toNNReal : ℝ) = u := Real.coe_toNNReal u hu0
      refine Or.inl (Or.inl ⟨⟨hAwω, T, u.toNNReal, hT', ?_, ?_, ?_⟩, hHw, hHz⟩)
      · have h7 : (T : ℝ) ≤ (u.toNNReal : ℝ) := by rw [hun]; exact hTu
        exact_mod_cast h7
      · rw [hun]; exact ⟨hP.right u hu0, hP.left u hu0⟩
      · rw [hun]
        have h6 : slitRad f U w u * Real.exp (1 / 2) ≤ slitRad f U w T := by
          have h7 : Real.exp (1 / 2) ≤ 2 := by
            have h8 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by rw [← Real.exp_add]; norm_num
            exact le_of_sq_le_sq (by rw [sq, h8]; linarith [Real.exp_one_lt_three]) zero_le_two
          have h9 := mul_le_mul hur h7 (Real.exp_pos _).le (by positivity)
          linarith
        rw [slitRad, slitRad, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h.symm.facts.2.1, ← Real.exp_add,
          Real.exp_le_exp] at h6
        linarith
  -- **The first two parts.**
  have hr' : 12 * (c / ‖z - w‖) ^ (1 / 2 : ℝ) ≤ 1 / (32 * farN κ η ^ 3) := by rw [← hb, ← hr]; exact hrN
  have h10c : 10000 * c ≤ ‖z - w‖ := by linarith
  have hεr : ε + r ≤ (2 * Cs + 12) * b ^ (1 / 8 : ℝ) := by
    rw [hr]
    have := mul_le_mul_of_nonneg_left hb18 (show (0 : ℝ) ≤ 12 by norm_num)
    linarith
  have hwz : ‖w - z‖ = ‖z - w‖ := norm_sub_rev w z
  have hwtz : ∫⁻ ω in Az, ENNReal.ofReal ((slitRad f (drive κ G ω) z ((τz ω).untopD 0).toReal *
      slitRad f (drive κ G ω) w ((τz ω).untopD 0).toReal) ^ (-μ)) ∂P ≤ ENNReal.ofReal (W0 * W) :=
    (lintegral_mono_set (show Az ⊆ {ω | τz ω ≠ ⊤} from fun ω hω => hω.1)).trans (weight_top hη hη2 hS h hτz)
  have hwtw : ∫⁻ ω in Aw, ENNReal.ofReal ((slitRad f (drive κ G ω) w ((τw ω).untopD 0).toReal *
      slitRad f (drive κ G ω) z ((τw ω).untopD 0).toReal) ^ (-μ)) ∂P ≤ ENNReal.ofReal (W0 * W) := by
    refine le_of_eq_of_le (lintegral_congr fun ω =>
      congrArg (fun a : ℝ => ENNReal.ofReal (a ^ (-μ))) (mul_comm _ _))
      ((lintegral_mono_set (show Aw ⊆ {ω | τw ω ≠ ⊤} from fun ω hω => hω.1)).trans (weight_top hη hη2 hS h hτw))
  have hP1 : P S1 ≤ ENNReal.ofReal (K / (1 / 2) * (ε + r) * (e' * e) ^ μ * (W0 * W)) := by
    have h5 := hchain P G 𝓕 hS hUc hU0 D f w z h.symm c ε (1 / 2) e' e hc (by rwa [hwz]) (by rwa [hwz]) hε0
      (by norm_num) le_rfl he' he τw hτw (fun ω t ht => ⟨(hwa ω t ht).1.2, (hwa ω t ht).1.1⟩) Aw hAwm (fun ω hω => by
        obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hω.1
        refine ⟨T, hT.symm, (hw_at ω T hT.symm).2, ?_⟩
        exact (min_le_right _ _).trans (hw_at ω T hT.symm).1)
    rw [hwz, ← hb, ← hr] at h5
    refine h5.trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ K / (1 / 2) * (ε + r) * (e' * e) ^ μ by positivity)]
    exact mul_le_mul_right hwtw _
  have hP2 : P S2 ≤ ENNReal.ofReal (K / (x ^ 2 / 4) * (ε + r) * (e * e') ^ μ * (W0 * W)) := by
    have h5 := hchain P G 𝓕 hS hUc hU0 D f z w h c ε (x ^ 2 / 4) e e' hc h10c hr' hε0 (by positivity)
      (by have := mul_le_mul hx2 hx2 hx.le (by norm_num : (0:ℝ) ≤ 1/2); linarith) he he' τz hτz (fun ω t ht => (hza ω t ht).1) Az hAzm (fun ω hω => by
        obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hω.1
        refine ⟨T, hT.symm, (hz_at ω T hT.symm).2, ?_⟩
        exact (min_le_left _ _).trans (hz_at ω T hT.symm).1)
    rw [← hb, ← hr] at h5
    refine h5.trans ?_
    rw [ENNReal.ofReal_mul (show 0 ≤ K / (x ^ 2 / 4) * (ε + r) * (e * e') ^ μ by positivity)]
    exact mul_le_mul_right hwtz _
  have hB12 : K / (1 / 2) * (ε + r) * (e' * e) ^ μ * (W0 * W) + K / (x ^ 2 / 4) * (ε + r) * (e * e') ^ μ * (W0 * W) ≤
      CB * T1 := by
    have e1 : K / (x ^ 2 / 4) = 4 * K * X := by
      rw [hX, Real.rpow_neg hx.le, Real.rpow_two]
      ring
    have e2 : K / (1 / 2) = 2 * K := by ring
    have h5 : 2 * K + 4 * K * X ≤ 5 * K * X := by
      have := mul_le_mul_of_nonneg_left hX4 hK.le
      have := mul_nonneg hK.le (show 0 ≤ X - 4 by linarith)
      linarith
    have h6 : (2 * K + 4 * K * X) * (ε + r) ≤ 5 * K * X * ((2 * Cs + 12) * b ^ (1 / 8 : ℝ)) :=
      mul_le_mul h5 hεr (by positivity) (by positivity)
    have h7 := mul_le_mul_of_nonneg_right h6 (show 0 ≤ (e * e') ^ μ * (W0 * W) by positivity)
    rw [e1, e2, mul_comm e' e, hCB, hT1]
    linear_combination h7
  -- **The third part.**
  have hgoodR : ∀ᵐ ω ∂P, ω ∈ AI → ω ∈ {ω | Hits D f (drive κ G ω) z R} := by
    filter_upwards [hgood] with ω hω hmem
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hmem.1.1
    have h5 := (hGsiff ω hω.1 hω.2 R T hT.symm).1 hmem.2.1
    exact (b2_hits_iff z R).2 ⟨T, T.coe_nonneg, h5⟩
  -- the one-point estimate
  set ra : ℝ := (p / (f z).im) ^ lam * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1) with hra
  have hsin0 : 0 ≤ Real.sin (Complex.arg (f z)) := by
    rw [Complex.sin_arg]; exact div_nonneg hfz.le (norm_nonneg _)
  have hsin1 : Real.sin (Complex.arg (f z)) ≤ 1 := Real.sin_le_one _
  have hk8 : 0 ≤ 8 / κ - 1 := by
    rw [sub_nonneg, one_le_div hκ0]; linarith
  have hpm : p / (f z).im ≤ 2 := by
    have h5 : 1 / 2 ≤ (f z).im / p := h.facts.2.2
    rw [le_div_iff₀ hp0] at h5
    rw [div_le_iff₀ hfz]; linarith
  have hra0 : 0 ≤ ra := by
    rw [hra]; exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hfz.le) _) (Real.rpow_nonneg hsin0 _)
  have hra2 : ra ≤ 2 := by
    have h5 : (p / (f z).im) ^ lam ≤ 2 := by
      refine (Real.rpow_le_rpow (by positivity) hpm hlam0.le).trans ?_
      exact (Real.rpow_le_rpow_of_exponent_le one_le_two hlam1).trans (Real.rpow_one _).le
    have h6 : Real.sin (Complex.arg (f z)) ^ (8 / κ - 1) ≤ 1 := Real.rpow_le_one hsin0 hsin1 hk8
    have h7 := mul_le_mul h5 h6 (Real.rpow_nonneg hsin0 _) zero_le_two
    linarith
  have hHits : ∀ s : ℝ, 0 < s → s ≤ 1 / 2 →
      |P.real {ω | Hits D f (drive κ G ω) z s} - c₀ * (s ^ lam * ra)| ≤ C₀ * (s ^ lam * ra) * s ^ α := by
    intro s hs hs2
    have h5 := hop P G hGB D f h.isOpen h.holo h.bij z 1 s h.left hs (by linarith)
    have hsub : ball z s ⊆ D := (ball_subset_ball (by linarith)).trans h.left
    have e1 : {ω | (f '' ball z s ∩ QuantumZipper.sleTrace κ G ω '' Ici 0).Nonempty} =
        {ω | Hits D f (drive κ G ω) z s} := by
      ext ω
      show _ ↔ (f '' (ball z s ∩ D) ∩ trace (drive κ G ω) '' Ici 0).Nonempty
      rw [inter_eq_left.2 hsub]
      rfl
    have e2 : (s * ‖deriv f z‖ / (f z).im) ^ (1 - κ / 8) * Real.sin (Complex.arg (f z)) ^ (8 / κ - 1) = s ^ lam *
        ra := by
      rw [← hp, ← hlamdef, mul_div_assoc, Real.mul_rpow hs.le (by positivity), hra, mul_assoc]
    rw [e1, e2, div_one] at h5
    exact h5
  have hHR : P.real {ω | Hits D f (drive κ G ω) z R} ≤ K2 * e ^ lam := by
    have hR0 : 0 < R := he.trans_le heR
    have h5 := (abs_le.1 (hHits R hR0 (by linarith))).2
    have h6 : R ^ α ≤ 1 := Real.rpow_le_one hR0.le (by linarith) hα.le
    have h7 : R ^ lam ≤ 2 * e ^ lam := by
      refine (Real.rpow_le_rpow hR0.le hR1 hlam0.le).trans ?_
      rw [Real.mul_rpow zero_le_two he.le]
      exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le one_le_two hlam1).trans
        (Real.rpow_one _).le) (by positivity)
    have h8 : R ^ lam * ra ≤ 4 * e ^ lam := by
      have := mul_le_mul h7 hra2 hra0 (by positivity)
      linarith
    have h9 : C₀ * (R ^ lam * ra) * R ^ α ≤ C₀ * (4 * e ^ lam) * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h8 hC₀.le) h6 (by positivity) (by positivity)
    have h10 := mul_le_mul_of_nonneg_left h8 hc₀.le
    rw [hK2]; linarith
  have hdiff : P.real {ω | Hits D f (drive κ G ω) z R} - P.real {ω | Hits D f (drive κ G ω) z ((1 - x) * e)} ≤
      K1 * e ^ lam * (x + e ^ α) := by
    set r' : ℝ := (1 - x) * e with hr'def
    have hR0 : 0 < R := he.trans_le heR
    have hr0' : 0 < r' := mul_pos (by linarith) he
    have hre : r' ≤ e := by
      rw [hr'def]; exact mul_le_of_le_one_left he.le (by linarith)
    have h5 := (abs_le.1 (hHits R hR0 (by linarith))).2
    have h6 := (abs_le.1 (hHits r' hr0' (by linarith))).1
    have hel : 0 ≤ e ^ lam := by positivity
    have h7 : R ^ lam ≤ (1 + 2 * x) * e ^ lam := by
      rw [hR, Real.mul_rpow he.le (by linarith), mul_comm]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by linarith) hlam1) hel
    have h8 : (1 - x) * e ^ lam ≤ r' ^ lam := by
      rw [hr'def, Real.mul_rpow (by linarith) he.le]
      exact mul_le_mul_of_nonneg_right (Real.self_le_rpow_of_le_one (by linarith) (by linarith) hlam1) hel
    have h9 : R ^ lam ≤ 2 * e ^ lam := h7.trans (mul_le_mul_of_nonneg_right (by linarith) hel)
    have h10 : r' ^ lam ≤ e ^ lam := Real.rpow_le_rpow hr0'.le hre hlam0.le
    have h11 : R ^ α ≤ (2 : ℝ) ^ α * e ^ α := by
      rw [← Real.mul_rpow zero_le_two he.le]
      exact Real.rpow_le_rpow hR0.le hR1 hα.le
    have h12 : r' ^ α ≤ e ^ α := Real.rpow_le_rpow hr0'.le hre hα.le
    have h13 : c₀ * ra * (R ^ lam - r' ^ lam) ≤ c₀ * 2 * (3 * x * e ^ lam) := by
      have h14 : R ^ lam - r' ^ lam ≤ 3 * x * e ^ lam := by linarith
      have h15 : 0 ≤ 3 * x * e ^ lam := by positivity
      exact (mul_le_mul_of_nonneg_left h14 (mul_nonneg hc₀.le hra0)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hra2 hc₀.le) h15)
    have h16 : C₀ * (R ^ lam * ra) * R ^ α ≤ C₀ * (2 * e ^ lam * 2) * ((2 : ℝ) ^ α * e ^ α) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h9 hra2 hra0 (by positivity)) hC₀.le) h11
        (by positivity) (by positivity)
    have h17 : C₀ * (r' ^ lam * ra) * r' ^ α ≤ C₀ * (e ^ lam * 2) * e ^ α :=
      mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul h10 hra2 hra0 hel) hC₀.le) h12
        (by positivity) (by positivity)
    have h18 : 0 ≤ C₀ * (4 * (2 : ℝ) ^ α + 2) * e ^ lam * x := by positivity
    have h19 : 0 ≤ 6 * c₀ * e ^ lam * e ^ α := by positivity
    rw [hK1]
    linear_combination h5 + h6 + h13 + h16 + h17 + h18 + h19
  -- the fall after the time `τz`
  set F' : Set Ω := {ω | ∃ T : ℝ≥0, τz ω = T ∧ ∃ t : ℝ, (T : ℝ) ≤ t ∧ f z ∉ fwdHull (drive κ G ω) t ∧
    FwdClock.fwdLogCR (drive κ G ω) t (f z) ≤ FwdClock.fwdLogCR (drive κ G ω) T (f z) - x ^ 2 / 4} with hF'
  have hUnion : ∀ Y : Set Ω, AI ∩ Y = ⋃ n : ℕ, (AI ∩ {ω | τz ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ∩ Y := by
    intro Y
    rw [← iUnion_inter, ← iUnion_le_nat τz AI]
    congr 1
    exact (inter_eq_left.2 fun ω hω => hω.1.1).symm
  have hmono : ∀ Y : Set Ω, Monotone fun n : ℕ => (AI ∩ {ω | τz ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)}) ∩ Y :=
    fun Y n m hnm => inter_subset_inter_left _ (monotone_le_nat τz AI hnm)
  have hfallP : P (AI ∩ F') ≤ ENNReal.ofReal (8 / (c4m κ * (x ^ 2 / 4))) * (ENNReal.ofReal ε * P AI) := by
    rw [hUnion F', (hmono F').measure_iUnion]
    refine iSup_le fun n => ?_
    set S := AI ∩ {ω | τz ω ≤ ((n : ℝ≥0) : WithTop ℝ≥0)} with hSdef
    set σ := cutT τz n with hσdef
    have hσ := isStoppingTime_cutT hτz (n : ℝ≥0)
    have hSm := measurableSet_cutT hτz (n : ℝ≥0) hAIm
    have hSM : MeasurableSet S := hσ.measurableSpace_le _ hSm
    have hστ : ∀ ω ∈ S, τz ω = (σ ω : WithTop ℝ≥0) := by
      intro ω hω
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hω.1.1.1
      have h5 : σ ω = T := by
        rw [hσdef, cutT_eq hω.2, ← hT, WithTop.untopD_coe]
      rw [h5, hT]
    have h5 := c4_hit ⟨hκ0, hκ4⟩ hS hfz hσ hSm (show (0 : ℝ) < x ^ 2 / 4 by positivity)
    have hsub : S ∩ F' ⊆ S ∩ {ω | ∃ t : ℝ, σ ω ≤ t ∧ f z ∉ fwdHull (drive κ G ω) t ∧
        FwdClock.fwdLogCR (drive κ G ω) t (f z) ≤ FwdClock.fwdLogCR (drive κ G ω) (σ ω) (f z) - x ^ 2 / 4} := by
      rintro ω ⟨hω, T, hT, t, ht⟩
      have h6 : σ ω = T := WithTop.coe_injective ((hστ ω hω).symm.trans hT)
      refine ⟨hω, t, ?_⟩
      rw [h6]; exact ht
    refine (measure_mono hsub).trans (h5.trans (mul_le_mul_right ?_ _))
    calc ∫⁻ ω in S, ENNReal.ofReal (sine (fwdMap (drive κ G ω) (σ ω) (f z))) ∂P
        ≤ ∫⁻ _ in S, ENNReal.ofReal ε ∂P := by
          refine setLIntegral_mono' hSM fun ω hω => ENNReal.ofReal_le_ofReal ?_
          exact (hz_at ω (σ ω) (hστ ω hω)).2
      _ = ENNReal.ofReal ε * P S := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ε * P AI := mul_le_mul_right (measure_mono inter_subset_left) _
  have hAIR : P AI ≤ P {ω | Hits D f (drive κ G ω) z R} := measure_mono_ae (by
    filter_upwards [hgoodR] with ω hω hmem using hω hmem)
  have hnofall : P (AI \ F') ≤ ENNReal.ofReal (K1 * e ^ lam * (x + e ^ α)) := by
    have hsubae : P (AI \ F') ≤
        P ({ω | Hits D f (drive κ G ω) z R} \ {ω | Hits D f (drive κ G ω) z ((1 - x) * e)}) := by
      refine measure_mono_ae ?_
      filter_upwards [hgood, hgoodR] with ω hω hωR hmem
      refine ⟨hωR hmem.1, fun hH : Hits D f (drive κ G ω) z ((1 - x) * e) => hmem.2 ?_⟩
      obtain ⟨hG, hP⟩ := hω
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hmem.1.1.1
      have hT' : τz ω = T := hT.symm
      have hzdT : e ≤ slitDist D f (drive κ G ω) z T := not_lt.1 fun hh =>
        hmem.1.2.2 ((hGsiff ω hG hP e T hT').2 ((b2_dist_lt_iff hG h.holo h.bij h.left (by linarith)
            T.coe_nonneg).1 hh))
      have hre : (1 - x) * e ≤ e := mul_le_of_le_one_left he.le (by linarith)
      obtain ⟨s, hs0, hHs⟩ := (b2_hits_iff z _).1 hH
      have h6 : slitDist D f (drive κ G ω) z s < (1 - x) * e :=
        (b2_dist_lt_iff hG h.holo h.bij h.left (by linarith) hs0).2 hHs
      have h7 : (T : ℝ) ≤ s := by
        by_contra hn
        have := slitDist_anti (D := D) (f := f) (W := drive κ G ω) (z := z) (not_le.1 hn).le (b2_compl h.holo h.bij s)
        linarith
      have h8 : slitDist D f (drive κ G ω) z s ≤ (1 - x) * slitDist D f (drive κ G ω) z T :=
        h6.le.trans (mul_le_mul_of_nonneg_left hzdT (by linarith))
      exact ⟨T, hT', s, h7, hP.left s hs0, b2_fall h.isOpen h.holo h.bij (hUc ω) (hU0 ω) (z := z) T.coe_nonneg h7 hx
        (hP.left s hs0) (he.trans_le hzdT) h8⟩
    have hsubr : {ω | Hits D f (drive κ G ω) z ((1 - x) * e)} ⊆ {ω | Hits D f (drive κ G ω) z R} := by
      intro ω hω
      have h5 : (1 - x) * e ≤ R := (mul_le_of_le_one_left he.le (by linarith)).trans heR
      exact Set.Nonempty.mono (inter_subset_inter_left _
        (image_mono (inter_subset_inter_left _ (ball_subset_ball h5)))) hω
    have hnm := nullMeasurable_hits (P := P) (z := z) ⟨hκ0, hκ4⟩ hGB h.isOpen h.holo h.bij ((1 - x) * e)
    have hsum : P.real {ω | Hits D f (drive κ G ω) z R} =
        P.real ({ω | Hits D f (drive κ G ω) z R} \ {ω | Hits D f (drive κ G ω) z ((1 - x) * e)}) +
          P.real {ω | Hits D f (drive κ G ω) z ((1 - x) * e)} := by
      rw [← measureReal_union₀ hnm disjoint_sdiff_left.aedisjoint, sdiff_union_of_subset hsubr]
    refine hsubae.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_)
    rw [← measureReal_def]
    linarith
  have hAIb : P AI ≤ ENNReal.ofReal (K3 * e ^ lam * (x + e ^ α + b ^ (1 / 8 : ℝ) * X)) := by
    have hAIle : P AI ≤ ENNReal.ofReal (K2 * e ^ lam) := by
      refine hAIR.trans ((ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 ?_)
      rw [← measureReal_def]; exact hHR
    have h5 : P (AI ∩ F') ≤ ENNReal.ofReal (8 / (c4m κ * (x ^ 2 / 4)) * (ε * (K2 * e ^ lam))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hε0]
      exact hfallP.trans (mul_le_mul_right (mul_le_mul_right hAIle _) _)
    have h6 : P AI ≤ P (AI ∩ F') + P (AI \ F') := by
      calc P AI ≤ P ((AI ∩ F') ∪ (AI \ F')) := measure_mono (inter_union_sdiff _ _).symm.subset
        _ ≤ _ := measure_union_le _ _
    refine h6.trans ((add_le_add h5 hnofall).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : 8 / (c4m κ * (x ^ 2 / 4)) = 32 / c4m κ * X := by
      rw [hX, Real.rpow_neg hx.le, Real.rpow_two]
      ring
    have h7 : 32 / c4m κ * X * (ε * (K2 * e ^ lam)) ≤ 64 * Cs * K2 / c4m κ * (e ^ lam * (b ^ (1 / 8 : ℝ) * X)) := by
      have h8 := mul_le_mul_of_nonneg_left hε2 (show 0 ≤ 32 / c4m κ * X * (K2 * e ^ lam) by positivity)
      linear_combination h8
    have h9 : 0 ≤ K1 * e ^ lam * (b ^ (1 / 8 : ℝ) * X) := by positivity
    have h10 : 0 ≤ 64 * Cs * K2 / c4m κ * (e ^ lam * (x + e ^ α)) := by positivity
    rw [e1, hK3]
    linear_combination h7 + h9 + h10
  have hP3 : P S3 ≤ ENNReal.ofReal (CD * T2) := by
    have hone : P S3 ≤ ENNReal.ofReal (8 * C₁ * (e' / c₁) ^ lam) * P AI := by
      have h5 := hOne hS h.isOpen h.holo h.bij hwD he' hτz hAIm (ae_of_all _ fun ω hω => hω.1.1)
      refine h5.trans (le_trans (setLIntegral_mono' (hτz.measurableSpace_le _ hAIm)
        (g := fun _ => ENNReal.ofReal (8 * C₁ * (e' / c₁) ^ lam)) fun ω hω => ENNReal.ofReal_le_ofReal ?_)
        (le_of_eq (setLIntegral_const _ _)))
      obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hω.1.1
      have h6 : c₁ / 8 ≤ slitRad f (drive κ G ω) w ((τz ω).untopD 0).toReal := hOrad ω _ hω.1.2
      set L := slitRad f (drive κ G ω) w ((τz ω).untopD 0).toReal with hL
      have h8 : e' / L ≤ 8 * (e' / c₁) := by
        refine (div_le_div_of_nonneg_left he'.le (by positivity) h6).trans (le_of_eq ?_)
        ring
      have h9 : (e' / L) ^ lam ≤ 8 * (e' / c₁) ^ lam := by
        have h10 : 0 ≤ e' / L := div_nonneg he'.le ((show (0 : ℝ) ≤ c₁ / 8 by positivity).trans h6)
        refine (Real.rpow_le_rpow h10 h8 hlam0.le).trans ?_
        rw [Real.mul_rpow (by norm_num) (by positivity)]
        exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam1).trans
          (Real.rpow_one _).le) (by positivity)
      have := mul_le_mul_of_nonneg_left h9 hC₁.le
      linarith
    refine hone.trans ((mul_le_mul_right hAIb _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hCD, hT2]
    ring
  -- **The sum.**
  have hPE : P E ≤ ENNReal.ofReal (CB * T1 + CD * T2) := by
    have h5 : P E ≤ P S1 + P S2 + P S3 := by
      refine (measure_mono_ae (t := S1 ∪ S2 ∪ S3) ?_).trans ((measure_union_le _ _).trans
        (add_le_add (measure_union_le _ _) le_rfl))
      filter_upwards [hcover] with ω hω hmem using hω hmem
    refine h5.trans ((add_le_add (add_le_add hP1 hP2) hP3).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h5 : P.real E ≤ CB * T1 + CD * T2 := by
    rw [measureReal_def]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).1 hPE
  have h6 : CB * T1 ≤ (CA + CB + CD) * T1 := mul_le_mul_of_nonneg_right (by linarith) hT10
  have h7 : CD * T2 ≤ (CA + CB + CD) * T2 := mul_le_mul_of_nonneg_right (by linarith) hT20
  linarith

/-- **Case B, the error.** For every `x ∈ (0, 1/2]`. -/
theorem caseB_error {κ η c₀ C₀ α : ℝ} (hη : FarRange κ η) (hη2 : 2 * η ≤ 1 - κ / 8) (h1 : OnePointWith κ c₀ C₀ α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (B : ℝ≥0 → Ω → ℝ),
      IsBrownianReal B P → ∀ (D : Set ℂ) (f : ℂ → ℂ) (z w : ℂ), TwoPoints D f z w → ∀ c c₁ e e' x : ℝ, 0 < e →
          10000 * e ≤ c →
      100 * c ≤ c₁ → 100 * c₁ ≤ 1 → 100 * c₁ ≤ ‖z - w‖ → 0 < e' → 10000 * e' ≤ c₁ → 0 < x → x ≤ 1 / 2 →
      P.real {ω | CaseB f (drive κ B ω) z w c c₁ ∧ ¬MainB D f (drive κ B ω) z w c c₁ e ∧ Hits D f (drive κ B ω) z e ∧
          Hits D f (drive κ B ω) w e'} ≤
        C * ((c / ‖z - w‖) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ) * (e * e') ^ (1 - κ / 8 - η) * (1 + ‖z - w‖ ^ (-(1 - κ / 8))) +
          (e' / c₁) ^ (1 - κ / 8) * e ^ (1 - κ / 8) * (x + e ^ α + (c / ‖z - w‖) ^ (1 / 8 : ℝ) * x ^ (-2 : ℝ))) := by
  obtain ⟨C, hC, hcore⟩ := b2_core hη hη2 h1
  refine ⟨C, hC, ?_⟩
  intro Ω _ P _ B hB D f z w h c c₁ e e' x he hec hcc hc1 hcd he' he'c hx hx2
  have hκ : κ ∈ Ioo 0 4 := ⟨hη.1, hη.2.1⟩
  obtain ⟨G, hGm, hGc, hG0, hGB, hae, hgood⟩ := exists_good hκ hB (f := f) (z := z) (w := w) h.facts.1 h.symm.facts.1
  have hγ0 : 0 < √κ := Real.sqrt_pos.2 hκ.1
  have hγ2 : √κ < 2 := by
    rw [Real.sqrt_lt' two_pos]; linarith [hκ.2]
  have hzz := ae_g1zDrvGood_of_brownian hγ0 hγ2 hGB
  rw [Real.sq_sqrt hκ.1.le] at hzz
  have h2 := hcore P G hGB hGm hGc hG0 D f z w h (hzz.and hgood) c c₁ e e' x he hec hcc hc1 hcd he' he'c hx hx2
  refine le_of_eq_of_le (measureReal_congr ?_) h2
  filter_upwards [hae] with ω hω
  show (CaseB f (drive κ B ω) z w c c₁ ∧ _) = (CaseB f (drive κ G ω) z w c c₁ ∧ _)
  rw [hω]

end MoT.N23
