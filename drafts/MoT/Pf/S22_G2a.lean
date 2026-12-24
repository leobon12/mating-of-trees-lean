import InteractingSLE.Foundations.SLE.SpaceFilling.SwallowBessel
import QuantumZipper.Proofs.RS.LocalDynkinSuper
import QuantumZipper.Proofs.RS.BasePointPath
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Two real gaps: the test functions and the stopped flow

With `X = g_t x - U_t`, `Z = U_t - g_t (-x)`, `D = X + Z` and `p = X Z / D²`, the functions
`D^β (p^b + ε)` and `D^q p^a`, `D^(q+λ) p^a (p - m)` are respectively a supermartingale and two
local martingales of the two-point flow. Stopping them on leaving `{δ < X, δ < Z, D < c}` gives
the two bounds.
-/

namespace MoT.Pf.S22_G2a

open QuantumZipper QuantumZipper.RS InteractingSLE
open scoped NNReal ENNReal
open MeasureTheory ProbabilityTheory Set Filter Topology Complex

/-- The region where both gaps are positive. -/
def dom : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}

theorem isOpen_dom : IsOpen dom :=
  (isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_const continuous_snd)

/-- `p = X Z / (X + Z)²`. -/
noncomputable def pp (q : ℝ × ℝ) : ℝ := q.1 * q.2 / (q.1 + q.2) ^ 2

theorem pp_pos {q : ℝ × ℝ} (hq : q ∈ dom) : 0 < pp q := by
  have h1 := hq.1
  have h2 := hq.2
  unfold pp; positivity

theorem pp_le (q : ℝ × ℝ) : pp q ≤ 1 / 4 := by
  unfold pp
  rcases eq_or_ne (q.1 + q.2) 0 with h | h
  · rw [h]; norm_num
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (q.1 - q.2)]

/-- The test functions `D^β p^b`. -/
noncomputable def mono (β b : ℝ) (q : ℝ × ℝ) : ℝ := (q.1 + q.2) ^ β * pp q ^ b

theorem contDiffOn_mono (β b : ℝ) : ContDiffOn ℝ 3 (mono β b) dom := by
  have hD : ContDiffOn ℝ 3 (fun q : ℝ × ℝ => q.1 + q.2) dom :=
    (contDiff_fst.add contDiff_snd).contDiffOn
  have hDne : ∀ q ∈ dom, q.1 + q.2 ≠ 0 := fun q hq => (add_pos hq.1 hq.2).ne'
  have hp : ContDiffOn ℝ 3 pp dom := by
    unfold pp
    exact ((contDiff_fst.mul contDiff_snd).contDiffOn).div (hD.pow 2)
      fun q hq => pow_ne_zero 2 (hDne q hq)
  unfold mono
  exact (hD.rpow_const_of_ne hDne).mul (hp.rpow_const_of_ne fun q hq => (pp_pos hq).ne')

/-- The generator on `D^β p^b`, written with `p^(b-1)` factored out. -/
theorem dynkinGen_mono {κ c₀ s : ℝ} (hs : s * s = κ) (β b : ℝ) {q : ℝ × ℝ}
    (hq : q ∈ dom) (h1 : c₀ ≤ q.1) (h2 : c₀ ≤ q.2) :
    dynkinGen (twoPointDrift c₀) (-s, s) (mono β b) q =
      (q.1 + q.2) ^ β * pp q ^ (b - 1) * (2 / (q.1 * q.2)) *
        (β * pp q + b * ((κ / 4) * (b - 1) + 1) * (1 - 4 * pp q) - (κ / 2) * b * pp q) := by
  obtain ⟨X, Z⟩ := q
  obtain ⟨hX, hZ⟩ := hq
  simp only at hX hZ h1 h2 ⊢
  have hD : 0 < X + Z := add_pos hX hZ
  have hd : ContDiffAt ℝ 3 (mono β b) (X, Z) :=
    (contDiffOn_mono β b).contDiffAt (isOpen_dom.mem_nhds ⟨hX, hZ⟩)
  have hdrift : twoPointDrift c₀ (X, Z) = (2 / X, 2 / Z) := by
    simp only [twoPointDrift]
    rw [realDrift_of_le h1, realDrift_of_le h2]
  rw [dynkinGen, hdrift, FrozenMart.fderiv_apply_eq_deriv_line (hd.differentiableAt (by simp)),
    FrozenMart.iteratedFDeriv_two_eq_deriv_deriv_line (hd.of_le (by norm_num))]
  have hp0 : 0 < X * Z / (X + Z) ^ 2 := by positivity
  -- first order term
  have h_first : deriv (fun r : ℝ => mono β b ((X, Z) + r • (2 / X, 2 / Z))) 0 =
      (β * (X + Z) ^ (β - 1) * (2 / X + 2 / Z)) * (X * Z / (X + Z) ^ 2) ^ b +
      (X + Z) ^ β * (b * (X * Z / (X + Z) ^ 2) ^ (b - 1) *
        (((2 / X) * Z + X * (2 / Z)) / (X + Z) ^ 2 -
          2 * (X * Z) * (2 / X + 2 / Z) / (X + Z) ^ 3)) := by
    have hl1 : HasDerivAt (fun r : ℝ => X + r * (2 / X)) (2 / X) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (2 / X)).const_add X
    have hl2 : HasDerivAt (fun r : ℝ => Z + r * (2 / Z)) (2 / Z) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (2 / Z)).const_add Z
    have hsum := hl1.fun_add hl2
    have hprod := hl1.fun_mul hl2
    have hpow := hsum.fun_pow 2
    have hquot := hprod.fun_div hpow (by simpa using pow_ne_zero 2 hD.ne')
    have hA := hsum.rpow_const (p := β) (Or.inl (by simpa using hD.ne'))
    have hB := hquot.rpow_const (p := b) (Or.inl (by simpa using hp0.ne'))
    have h := hA.fun_mul hB
    have hfun : (fun r : ℝ => mono β b ((X, Z) + r • (2 / X, 2 / Z))) =
        fun r => ((X + r * (2 / X)) + (Z + r * (2 / Z))) ^ β *
          ((X + r * (2 / X)) * (Z + r * (2 / Z)) /
            ((X + r * (2 / X)) + (Z + r * (2 / Z))) ^ 2) ^ b := by
      funext r; simp [mono, pp]
    rw [hfun, h.deriv]
    simp only [zero_mul, add_zero]
    push_cast
    field_simp

  -- second order term: `D` does not move
  have h_second : deriv (deriv (fun r : ℝ => mono β b ((X, Z) + r • (-s, s)))) 0 =
      (X + Z) ^ β * (b * (b - 1) * (X * Z / (X + Z) ^ 2) ^ (b - 2) *
          (s * (X - Z) / (X + Z) ^ 2) ^ 2 +
        b * (X * Z / (X + Z) ^ 2) ^ (b - 1) * (-(2 * s ^ 2) / (X + Z) ^ 2)) := by
    set P : ℝ → ℝ := fun r => (X - r * s) * (Z + r * s) / (X + Z) ^ 2 with hP
    set P' : ℝ → ℝ := fun r => (s * (X - Z) - 2 * s ^ 2 * r) / (X + Z) ^ 2 with hP'
    have hfun : (fun r : ℝ => mono β b ((X, Z) + r • (-s, s))) =
        fun r => (X + Z) ^ β * P r ^ b := by
      funext r
      have e : X + r * -s + (Z + r * s) = X + Z := by ring
      simp only [mono, pp, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, e, hP]
      ring_nf
    have hPd : ∀ r, HasDerivAt P (P' r) r := by
      intro r
      have a1 : HasDerivAt (fun r : ℝ => X - r * s) (-s) r := by
        simpa using ((hasDerivAt_id' r).mul_const s).const_sub X
      have a2 : HasDerivAt (fun r : ℝ => Z + r * s) s r := by
        simpa using ((hasDerivAt_id' r).mul_const s).const_add Z
      have := (a1.fun_mul a2).div_const ((X + Z) ^ 2)
      refine this.congr_deriv ?_
      simp only [hP']; ring
    have hP'd : HasDerivAt P' (-(2 * s ^ 2) / (X + Z) ^ 2) 0 := by
      have := (((hasDerivAt_id' (0 : ℝ)).const_mul (2 * s ^ 2)).const_sub (s * (X - Z))).div_const
        ((X + Z) ^ 2)
      simpa using this
    have hP0 : P 0 = X * Z / (X + Z) ^ 2 := by simp [hP]
    have hP'0 : P' 0 = s * (X - Z) / (X + Z) ^ 2 := by simp [hP']
    have hPne : ∀ᶠ r in 𝓝 (0 : ℝ), P r ≠ 0 :=
      (hPd 0).continuousAt.eventually_ne (by rw [hP0]; exact hp0.ne')
    have hd1 : deriv (fun r : ℝ => (X + Z) ^ β * P r ^ b) =ᶠ[𝓝 0]
        fun r => (X + Z) ^ β * (P' r * b * P r ^ (b - 1)) := by
      filter_upwards [hPne] with r hr
      exact (((hPd r).rpow_const (Or.inl hr)).const_mul _).deriv
    have h2d := (((hP'd.mul_const b).fun_mul ((hPd 0).rpow_const (p := b - 1)
      (Or.inl (by rw [hP0]; exact hp0.ne')))).const_mul ((X + Z) ^ β))
    rw [hfun, hd1.deriv_eq, h2d.deriv, hP0, hP'0]
    have e : b - 1 - 1 = b - 2 := by ring
    rw [e]
    ring
  rw [h_first, h_second]
  have hpp : pp (X, Z) = X * Z / (X + Z) ^ 2 := rfl
  rw [hpp]
  have e1 : (X * Z / (X + Z) ^ 2) ^ b =
      (X * Z / (X + Z) ^ 2) ^ (b - 1) * (X * Z / (X + Z) ^ 2) := by
    rw [← Real.rpow_add_one hp0.ne']; ring_nf
  have e2 : (X * Z / (X + Z) ^ 2) ^ (b - 1) =
      (X * Z / (X + Z) ^ 2) ^ (b - 2) * (X * Z / (X + Z) ^ 2) := by
    rw [← Real.rpow_add_one hp0.ne']; ring_nf
  have e3 : (X + Z) ^ β = (X + Z) ^ (β - 1) * (X + Z) := by
    rw [← Real.rpow_add_one hD.ne']; ring_nf
  rw [e1, e2, e3, ← hs]
  generalize (X * Z / (X + Z) ^ 2) ^ (b - 2) = A
  generalize (X + Z) ^ (β - 1) = E
  field_simp
  ring

theorem measurable_mono (β b : ℝ) : Measurable (mono β b) := by
  unfold mono pp; fun_prop

theorem dynkinGen_add_mul {b : ℝ × ℝ → ℝ × ℝ} {e : ℝ × ℝ} {F G : ℝ × ℝ → ℝ} {q : ℝ × ℝ} (k : ℝ)
    (hF : ContDiffAt ℝ 2 F q) (hG : ContDiffAt ℝ 2 G q) :
    dynkinGen b e (fun y => F y + k * G y) q = dynkinGen b e F q + k * dynkinGen b e G q := by
  have hF1 := hF.differentiableAt (by norm_num)
  have hG1 := hG.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun y => F y + k * G y) q = fderiv ℝ F q + k • fderiv ℝ G q := by
    rw [fderiv_fun_add hF1 (hG1.const_mul k), fderiv_const_mul hG1]
  have h2 : iteratedFDeriv ℝ 2 (fun y => F y + k * G y) q =
      iteratedFDeriv ℝ 2 F q + k • iteratedFDeriv ℝ 2 G q := by
    have hk : ContDiffAt ℝ 2 (k • G) q := hG.const_smul k
    rw [show (fun y => F y + k * G y) = F + k • G from rfl, iteratedFDeriv_add_apply hF hk,
      iteratedFDeriv_const_smul_apply hG]
  simp only [dynkinGen, h1, h2, add_apply,
    smul_apply, smul_eq_mul]
  ring

/-! ### The flow of the two gaps, stopped -/

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The two gaps `(X, Z)` from `(x, x)`, with the drift tamed at level `c₀`. -/
noncomputable def flow (B : ℝ≥0 → Ω → ℝ) (s c₀ x : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ × ℝ :=
  (realTamed (sDrive s B ω) c₀ x t, realTamed (sDrive (-s) B ω) c₀ x t)

theorem continuous_drift_flow (hBc : ∀ ω, Continuous (B · ω)) (s : ℝ) {c₀ : ℝ} (hc : 0 < c₀)
    (x : ℝ) (ω : Ω) :
    Continuous fun r : ℝ => realDrift c₀ (realTamed (sDrive s B ω) c₀ x (r.toNNReal : ℝ)) :=
  (lipschitz_realDrift hc).continuous.comp
    (continuous_realTamed_toNNReal (continuous_sDrive hBc s ω) hc x)

theorem flow_eq (hBc : ∀ ω, Continuous (B · ω)) (s : ℝ) {c₀ : ℝ} (hc : 0 < c₀) (x : ℝ) (ω : Ω)
    (t : ℝ≥0) :
    flow B s c₀ x t ω = (x, x) + (∫ r in (0 : ℝ)..t, twoPointDrift c₀ (flow B s c₀ x r.toNNReal ω))
      + B t ω • ((-s, s) : ℝ × ℝ) := by
  have hI := intervalIntegral_prodMk (continuous_drift_flow hBc s hc x ω)
    (continuous_drift_flow hBc (-s) hc x ω) 0 t
  simp only [flow, twoPointDrift]
  rw [hI, realTamed_sDrive_eq hBc s hc x ω t, realTamed_sDrive_eq hBc (-s) hc x ω t]
  simp only [Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, neg_neg]

theorem continuous_flow (hBc : ∀ ω, Continuous (B · ω)) (s : ℝ) {c₀ : ℝ} (hc : 0 < c₀) (x : ℝ)
    (ω : Ω) : Continuous fun t => flow B s c₀ x t ω :=
  Dynkin.continuous_of_integralEq hBc (lipschitzWith_twoPointDrift hc).continuous
    (norm_twoPointDrift_le hc) (flow_eq hBc s hc x) ω

/-- Where the flow is stopped. -/
def stopSet (δ c : ℝ) : Set (ℝ × ℝ) := {q | q.1 ≤ δ ∨ q.2 ≤ δ ∨ c ≤ q.1 + q.2}

/-- The region where the flow runs. -/
def box (δ c : ℝ) : Set (ℝ × ℝ) := {q | δ ≤ q.1 ∧ δ ≤ q.2 ∧ q.1 + q.2 ≤ c}

theorem isClosed_stopSet (δ c : ℝ) : IsClosed (stopSet δ c) :=
  (isClosed_le continuous_fst continuous_const).union
    ((isClosed_le continuous_snd continuous_const).union
      (isClosed_le continuous_const (continuous_fst.add continuous_snd)))

theorem isClosed_box (δ c : ℝ) : IsClosed (box δ c) :=
  (isClosed_le continuous_const continuous_fst).inter
    ((isClosed_le continuous_const continuous_snd).inter
      (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem box_subset_dom {δ c : ℝ} (hδ : 0 < δ) : box δ c ⊆ dom :=
  fun _ hq => ⟨hδ.trans_le hq.1, hδ.trans_le hq.2.1⟩

theorem compl_stopSet_subset (δ c : ℝ) : (stopSet δ c)ᶜ ⊆ box δ c := by
  intro q hq
  simp only [stopSet, mem_compl_iff, mem_ofPred_eq, not_or, not_le] at hq
  exact ⟨hq.1.le, hq.2.1.le, hq.2.2.le⟩

/-- The time at which the flow is stopped. -/
noncomputable def stopTime (B : ℝ≥0 → Ω → ℝ) (s x δ c : ℝ) (ω : Ω) : ℝ≥0 :=
  hittingBtwn (flow B s (δ / 2) x) (stopSet δ c) 0 (c ^ 2).toNNReal ω

/-- The stopped flow. -/
noncomputable def stopped (B : ℝ≥0 → Ω → ℝ) (s x δ c : ℝ) (ω : Ω) : ℝ × ℝ :=
  flow B s (δ / 2) x (stopTime B s x δ c ω) ω

structure Setup (B : ℝ≥0 → Ω → ℝ) (x δ c : ℝ) : Prop where
  cont : ∀ ω, Continuous (B · ω)
  meas : ∀ t, Measurable (B t)
  zero : ∀ ω, B 0 ω = 0
  δpos : 0 < δ
  δx : δ ≤ x
  xc : 2 * x < c

namespace Setup

variable {s x δ c : ℝ}

theorem flow_zero (h : Setup B x δ c) (s : ℝ) (ω : Ω) : flow B s (δ / 2) x 0 ω = (x, x) := by
  rw [flow_eq h.cont s (half_pos h.δpos) x ω 0]; simp [h.zero ω]

theorem start_mem (h : Setup B x δ c) : (x, x) ∈ box δ c :=
  ⟨h.δx, h.δx, by simpa [two_mul] using h.xc.le⟩

theorem mem_box (h : Setup B x δ c) (s : ℝ) (ω : Ω) {t : ℝ≥0}
    (ht : ∀ r < t, flow B s (δ / 2) x r ω ∉ stopSet δ c) : flow B s (δ / 2) x t ω ∈ box δ c :=
  mem_of_forall_lt_of_isClosed (isClosed_box _ _)
    (continuous_flow h.cont s (half_pos h.δpos) x ω)
    (by rw [h.flow_zero]; exact h.start_mem) fun r hr => compl_stopSet_subset _ _ (ht r hr)

theorem stopped_mem_box (h : Setup B x δ c) (s : ℝ) (ω : Ω) : stopped B s x δ c ω ∈ box δ c :=
  h.mem_box s ω fun _ hr => notMem_of_lt_hittingBtwn hr zero_le

/-- The sum of the two gaps reaches `c` before the time `c²` if neither gap drops to `δ`. -/
theorem exists_mem_stopSet (h : Setup B x δ c) (s : ℝ) (ω : Ω) :
    ∃ j ∈ Icc (0 : ℝ≥0) (c ^ 2).toNNReal, flow B s (δ / 2) x j ω ∈ stopSet δ c := by
  by_contra hcon
  push Not at hcon
  have hc₀ : 0 < δ / 2 := half_pos h.δpos
  have hx : 0 < x := h.δpos.trans_le h.δx
  have hc : 0 < c := by linarith [h.xc]
  have hT : ((c ^ 2).toNNReal : ℝ) = c ^ 2 := Real.coe_toNNReal _ (sq_nonneg c)
  have hlt : ∀ j ≤ (c ^ 2).toNNReal, δ < (flow B s (δ / 2) x j ω).1 ∧
      δ < (flow B s (δ / 2) x j ω).2 ∧
      (flow B s (δ / 2) x j ω).1 + (flow B s (δ / 2) x j ω).2 < c := fun j hj => by
    have := hcon j ⟨zero_le, hj⟩
    simpa only [stopSet, mem_ofPred_eq, not_or, not_le] using this
  set f : ℝ → ℝ := fun r =>
    realDrift (δ / 2) (realTamed (sDrive s B ω) (δ / 2) x (r.toNNReal : ℝ)) with hf
  set g : ℝ → ℝ := fun r =>
    realDrift (δ / 2) (realTamed (sDrive (-s) B ω) (δ / 2) x (r.toNNReal : ℝ)) with hg
  have hfc : Continuous f := continuous_drift_flow h.cont s hc₀ x ω
  have hgc : Continuous g := continuous_drift_flow h.cont (-s) hc₀ x ω
  have hsum : (flow B s (δ / 2) x (c ^ 2).toNNReal ω).1 +
      (flow B s (δ / 2) x (c ^ 2).toNNReal ω).2 =
      2 * x + ∫ r in (0 : ℝ)..(c ^ 2).toNNReal, (f r + g r) := by
    rw [intervalIntegral.integral_add (hfc.intervalIntegrable _ _) (hgc.intervalIntegrable _ _)]
    simp only [flow, hf, hg]
    rw [realTamed_sDrive_eq h.cont s hc₀ x ω _, realTamed_sDrive_eq h.cont (-s) hc₀ x ω _]
    simp only [smul_eq_mul]; ring
  have hge : ∀ r ∈ Icc (0 : ℝ) (c ^ 2).toNNReal, 4 / c ≤ f r + g r := by
    intro r hr
    have hj : r.toNNReal ≤ (c ^ 2).toNNReal := (Real.toNNReal_le_iff_le_coe).2 hr.2
    obtain ⟨h1, h2, h3⟩ := hlt _ hj
    simp only [flow] at h1 h2 h3
    have e : ∀ z : ℝ, δ < z → z ≤ c → 2 / c ≤ realDrift (δ / 2) z := fun z hz hzc => by
      rw [realDrift_of_le (by linarith [h.δpos])]
      exact div_le_div_of_nonneg_left (by norm_num) (h.δpos.trans hz) hzc
    have e1 := e _ h1 (by linarith [h.δpos])
    have e2 := e _ h2 (by linarith [h.δpos])
    have : 4 / c = 2 / c + 2 / c := by ring
    simp only [hf, hg]
    linarith
  have hint := intervalIntegral.integral_mono_on (μ := volume) (a := 0) (b := ((c ^ 2).toNNReal : ℝ))
    (NNReal.coe_nonneg _) intervalIntegrable_const ((hfc.add hgc).intervalIntegrable _ _) hge
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hT] at hint
  simp only [Pi.add_apply] at hint
  have e : c ^ 2 * (4 / c) = 4 * c := by field_simp
  obtain ⟨-, -, h3⟩ := hlt _ le_rfl
  rw [hsum, hT] at h3
  linarith

theorem stopped_mem_stopSet (h : Setup B x δ c) (s : ℝ) (ω : Ω) :
    stopped B s x δ c ω ∈ stopSet δ c := by
  have hex := h.exists_mem_stopSet s ω
  have hcl : IsClosed (Icc (0 : ℝ≥0) (c ^ 2).toNNReal ∩
      {j | flow B s (δ / 2) x j ω ∈ stopSet δ c}) :=
    isClosed_Icc.inter ((isClosed_stopSet δ c).preimage
      (continuous_flow h.cont s (half_pos h.δpos) x ω))
  have := (hcl.csInf_mem hex (OrderBot.bddBelow _)).2
  rw [stopped, stopTime, hittingBtwn_def]
  simp only [if_pos hex]
  exact this

theorem measurable_stopped (h : Setup B x δ c) (s : ℝ) : Measurable (stopped B s x δ c) := by
  have hc₀ : 0 < δ / 2 := half_pos h.δpos
  have hUm : ∀ t, Measurable[NonSwallow.bmFilt h.meas t] (flow B s (δ / 2) x t) :=
    Dynkin.measurable_of_integralEq (NonSwallow.bmFilt h.meas) (NonSwallow.bmFilt_adapted h.meas)
      h.cont (lipschitzWith_twoPointDrift hc₀) (norm_twoPointDrift_le hc₀) (flow_eq h.cont s hc₀ x)
      (continuous_flow h.cont s hc₀ x)
  have hst := ItoLite.isStoppingTime_hittingBtwn_of_isClosed (𝓕 := NonSwallow.bmFilt h.meas)
    (U := flow B s (δ / 2) x) hUm (continuous_flow h.cont s hc₀ x) (isClosed_stopSet δ c)
    (c ^ 2).toNNReal
  have hτ : Measurable (stopTime B s x δ c) := by
    refine measurable_of_Iic fun u => (NonSwallow.bmFilt h.meas).le u _ ?_
    have := hst u
    simp only [WithTop.coe_le_coe] at this
    exact this
  have hV : Measurable (Function.uncurry (flow B s (δ / 2) x)) :=
    measurable_uncurry_of_continuous_of_measurable
      (continuous_flow h.cont s hc₀ x) fun t =>
        (hUm t).mono ((NonSwallow.bmFilt h.meas).le t) le_rfl
  exact hV.comp (hτ.prodMk measurable_id)

theorem integrable_stopped (h : Setup B x δ c) [IsFiniteMeasure P] (s : ℝ) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (hFc : ContinuousOn F dom) :
    Integrable (fun ω => F (stopped B s x δ c ω)) P := by
  have hK : IsCompact (box δ c) := by
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc δ c ×ˢ Icc δ c)).of_isClosed_subset (isClosed_box δ c) fun q hq => ?_
    have h0 := h.δpos
    exact ⟨⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩, ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hFc.mono (box_subset_dom h.δpos))
  exact Integrable.of_bound (hF.comp (h.measurable_stopped s)).aestronglyMeasurable M
    (ae_of_all _ fun ω => hM _ (h.stopped_mem_box s ω))

theorem integral_stopped_le (h : Setup B x δ c) (hB : IsPreBrownianReal B P) (s : ℝ)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 3 F dom)
    (hLF : ∀ q ∈ box δ c, dynkinGen (twoPointDrift (δ / 2)) (-s, s) F q ≤ 0) :
    ∫ ω, F (stopped B s x δ c ω) ∂P ≤ F (x, x) := by
  have hc₀ : 0 < δ / 2 := half_pos h.δpos
  have hK : IsCompact (box δ c) := by
    refine (isCompact_Icc.prod isCompact_Icc :
      IsCompact (Icc δ c ×ˢ Icc δ c)).of_isClosed_subset (isClosed_box δ c) fun q hq => ?_
    have h0 := h.δpos
    exact ⟨⟨hq.1, by linarith [hq.2.1, hq.2.2]⟩, ⟨hq.2.1, by linarith [hq.1, hq.2.2]⟩⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hF.continuousOn.mono (box_subset_dom h.δpos))
  have := integral_localDynkin_stopped_le hB h.cont (NonSwallow.bmFilt h.meas)
    (NonSwallow.bmFilt_adapted h.meas) (NonSwallow.bmFilt_le_past h.meas)
    (lipschitzWith_twoPointDrift hc₀) (norm_twoPointDrift_le hc₀) (flow_eq h.cont s hc₀ x)
    isOpen_dom (isClosed_stopSet δ c) (isClosed_box δ c) (box_subset_dom h.δpos) hF
    (fun q hq _ => hLF q hq) (c ^ 2).toNNReal (fun ω t _ ht => h.mem_box s ω ht)
    (fun q hq => (Real.norm_eq_abs (F q)) ▸ hM q hq)
  refine le_of_eq_of_le (integral_congr_ae (ae_of_all _ fun ω => ?_)) this
  simp only [stopped, stopTime]
  rw [min_eq_right (hittingBtwn_le ω)]

theorem integral_stopped_eq (h : Setup B x δ c) (hB : IsPreBrownianReal B P) (s : ℝ)
    {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ 3 F dom)
    (hLF : ∀ q ∈ box δ c, dynkinGen (twoPointDrift (δ / 2)) (-s, s) F q = 0) :
    ∫ ω, F (stopped B s x δ c ω) ∂P = F (x, x) := by
  have hP : IsProbabilityMeasure P := hB.isGaussianProcess.isProbabilityMeasure
  refine le_antisymm (h.integral_stopped_le hB s hF fun q hq => (hLF q hq).le) ?_
  have hneg := h.integral_stopped_le hB s (F := fun q => -F q) hF.neg fun q hq => by
    have h2 : ContDiffAt ℝ 2 F q :=
      (hF.contDiffAt (isOpen_dom.mem_nhds (box_subset_dom h.δpos hq))).of_le (by norm_num)
    have e : (fun y => -F y) = fun y => 0 + (-1) * F y := by funext y; ring
    rw [e, dynkinGen_add_mul (-1) contDiffAt_const h2, hLF q hq]
    simp [dynkinGen]
  rw [integral_neg] at hneg
  exact neg_le_neg_iff.1 hneg

end Setup

/-! ### The test functions -/

theorem pp_diag {x : ℝ} (hx : 0 < x) : pp (x, x) = 1 / 4 := by
  unfold pp; field_simp; ring

theorem mono_diag {x : ℝ} (hx : 0 < x) (β b : ℝ) :
    mono β b (x, x) = (2 * x) ^ β * (1 / 4) ^ b := by
  simp only [mono, pp_diag hx]; rw [two_mul]

theorem dynkinGen_local {κ c₀ s : ℝ} (hκ : 4 < κ) (hs : s * s = κ) {q : ℝ × ℝ} (hq : q ∈ dom)
    (h1 : c₀ ≤ q.1) (h2 : c₀ ≤ q.2) :
    dynkinGen (twoPointDrift c₀) (-s, s) (mono (κ / 2 - 2) (1 - 4 / κ)) q = 0 := by
  have hκ0 : κ ≠ 0 := by positivity
  have e : (κ / 2 - 2) * pp q + (1 - 4 / κ) * ((κ / 4) * (1 - 4 / κ - 1) + 1) * (1 - 4 * pp q)
      - (κ / 2) * (1 - 4 / κ) * pp q = 0 := by
    field_simp; ring
  rw [dynkinGen_mono hs _ _ hq h1 h2, e, mul_zero]

theorem dynkinGen_moment {κ c₀ s : ℝ} (hκ : 4 < κ) (hs : s * s = κ) {q : ℝ × ℝ} (hq : q ∈ dom)
    (h1 : c₀ ≤ q.1) (h2 : c₀ ≤ q.2) :
    dynkinGen (twoPointDrift c₀) (-s, s)
      (fun y => mono (κ / 2 - 2 + (5 * κ / 2 - 4)) (1 - 4 / κ + 1) y +
        (-((κ / 2 - 1) / (5 * κ / 2 - 4))) *
          mono (κ / 2 - 2 + (5 * κ / 2 - 4)) (1 - 4 / κ) y) q = 0 := by
  have hκ0 : κ ≠ 0 := by positivity
  have hl : (5 * κ / 2 - 4) ≠ 0 := by
    have : (0 : ℝ) < 5 * κ / 2 - 4 := by linarith
    exact this.ne'
  have hd : ∀ β b : ℝ, ContDiffAt ℝ 2 (mono β b) q := fun β b =>
    ((contDiffOn_mono β b).contDiffAt (isOpen_dom.mem_nhds hq)).of_le (by norm_num)
  rw [dynkinGen_add_mul _ (hd _ _) (hd _ _), dynkinGen_mono hs _ _ hq h1 h2,
    dynkinGen_mono hs _ _ hq h1 h2]
  have e1 : (κ / 2 - 2 + (5 * κ / 2 - 4)) * pp q +
      (1 - 4 / κ + 1) * ((κ / 4) * (1 - 4 / κ + 1 - 1) + 1) * (1 - 4 * pp q)
      - (κ / 2) * (1 - 4 / κ + 1) * pp q = κ / 2 - 1 := by
    field_simp; ring
  have e2 : (κ / 2 - 2 + (5 * κ / 2 - 4)) * pp q +
      (1 - 4 / κ) * ((κ / 4) * (1 - 4 / κ - 1) + 1) * (1 - 4 * pp q)
      - (κ / 2) * (1 - 4 / κ) * pp q = (5 * κ / 2 - 4) * pp q := by
    field_simp; ring
  have e3 : pp q ^ (1 - 4 / κ + 1 - 1) = pp q ^ (1 - 4 / κ - 1) * pp q := by
    rw [← Real.rpow_add_one (pp_pos hq).ne']; ring_nf
  rw [e1, e2, e3]
  generalize pp q ^ (1 - 4 / κ - 1) = A
  generalize (q.1 + q.2) ^ (κ / 2 - 2 + (5 * κ / 2 - 4)) = E
  generalize pp q = p
  generalize 2 / (q.1 * q.2) = R
  have e4 : (κ / 2 - 1) / (5 * κ / 2 - 4) * (5 * κ / 2 - 4) = κ / 2 - 1 := div_mul_cancel₀ _ hl
  linear_combination (-(E * A * R * p)) * e4

/-- The constant which makes `D^β (p^b + ε)` a supermartingale. -/
theorem exists_super {κ α : ℝ} (hκ : 4 < κ) (hα : 0 < α) (hα1 : α < 1) :
    ∃ b ε : ℝ, 0 < b ∧ 0 < ε ∧ ∀ c₀ s : ℝ, s * s = κ → ∀ q ∈ dom, c₀ ≤ q.1 → c₀ ≤ q.2 →
      dynkinGen (twoPointDrift c₀) (-s, s)
        (fun y => mono (α * (κ / 2 - 2)) b y + ε * mono (α * (κ / 2 - 2)) 0 y) q ≤ 0 := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  set a := 1 - 4 / κ with ha
  set α₂ := (1 + α) / 2 with hα₂
  set q' := κ / 2 - 2 with hq'
  set b := a * α₂ with hb
  set β := α * q' with hβ
  set μ := (κ / 4 - 1) * (1 - α₂) with hμ
  set g := (α₂ - α) * q' with hg
  have ha0 : 0 < a := by
    have : 4 / κ < 1 := (div_lt_one hκ0).2 hκ
    linarith
  have ha1 : a ≤ 1 := by
    have : 0 ≤ 4 / κ := by positivity
    linarith
  have hα₂0 : 0 < α₂ := by positivity
  have hb0 : 0 < b := mul_pos ha0 hα₂0
  have hb1 : b ≤ 1 := by
    have : α₂ ≤ 1 := by rw [hα₂]; linarith
    exact mul_le_one₀ ha1 hα₂0.le this
  have hq0 : 0 < q' := by rw [hq']; linarith
  have hβ0 : 0 < β := mul_pos hα hq0
  have hμ0 : 0 < μ := mul_pos (by linarith) (by rw [hα₂]; linarith)
  have hg0 : 0 < g := mul_pos (by rw [hα₂]; linarith) hq0
  set K := min (g / 8) (b * μ / 2) with hK
  have hK0 : 0 < K := lt_min (by positivity) (by positivity)
  refine ⟨b, K / β, hb0, div_pos hK0 hβ0, fun c₀ s hs q hq h1 h2 => ?_⟩
  have hd : ∀ β b : ℝ, ContDiffAt ℝ 2 (mono β b) q := fun β b =>
    ((contDiffOn_mono β b).contDiffAt (isOpen_dom.mem_nhds hq)).of_le (by norm_num)
  have hp := pp_pos hq
  have hp4 := pp_le q
  rw [dynkinGen_add_mul _ (hd _ _) (hd _ _), dynkinGen_mono hs _ _ hq h1 h2,
    dynkinGen_mono hs _ _ hq h1 h2]
  have e1 : β * pp q + b * ((κ / 4) * (b - 1) + 1) * (1 - 4 * pp q) - (κ / 2) * b * pp q =
      -(g * pp q + b * μ * (1 - 4 * pp q)) := by
    have h4 : (κ / 4) * (b - 1) + 1 = -μ := by
      rw [hb, ha, hμ]; field_simp; ring
    have h5 : (κ / 2) * b = α₂ * q' := by
      rw [hb, ha, hq']; field_simp; ring
    rw [h4, h5, hβ, hg]; ring
  have e2 : β * pp q + 0 * ((κ / 4) * (0 - 1) + 1) * (1 - 4 * pp q) - (κ / 2) * 0 * pp q =
      β * pp q := by ring
  have e3 : pp q ^ ((0 : ℝ) - 1) = (pp q)⁻¹ := by
    rw [zero_sub, Real.rpow_neg_one]
  rw [e1, e2, e3]
  have hE : 0 ≤ (q.1 + q.2) ^ β := Real.rpow_nonneg (add_pos hq.1 hq.2).le _
  have hR : 0 ≤ 2 / (q.1 * q.2) := by
    have := mul_pos hq.1 hq.2
    positivity
  have key : K ≤ pp q ^ (b - 1) * (g * pp q + b * μ * (1 - 4 * pp q)) := by
    have hA0 : 0 ≤ pp q ^ (b - 1) := Real.rpow_nonneg hp.le _
    have hAp : pp q ^ (b - 1) * pp q = pp q ^ b := by
      rw [← Real.rpow_add_one hp.ne']; ring_nf
    have h14 : 0 ≤ 1 - 4 * pp q := by linarith
    rcases le_or_gt (1 / 8) (pp q) with h | h
    · have hpb : 1 / 8 ≤ pp q ^ b :=
        h.trans (Real.self_le_rpow_of_le_one hp.le (by linarith) hb1)
      calc K ≤ g / 8 := min_le_left _ _
        _ ≤ g * pp q ^ b := by
          rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left hpb hg0.le
        _ = pp q ^ (b - 1) * (g * pp q) := by rw [← hAp]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (mul_nonneg (mul_pos hb0 hμ0).le h14)) hA0
    · have hA1 : 1 ≤ pp q ^ (b - 1) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp (by linarith) (by linarith)
      have h12 : 1 / 2 ≤ 1 - 4 * pp q := by linarith
      calc K ≤ b * μ / 2 := min_le_right _ _
        _ = 1 * (b * μ * (1 / 2)) := by ring
        _ ≤ pp q ^ (b - 1) * (b * μ * (1 - 4 * pp q)) :=
          mul_le_mul hA1 (mul_le_mul_of_nonneg_left h12 (mul_pos hb0 hμ0).le)
            (mul_nonneg (mul_pos hb0 hμ0).le (by norm_num)) hA0
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (mul_nonneg hg0.le hp.le)) hA0
  have hfin : (q.1 + q.2) ^ β * pp q ^ (b - 1) * (2 / (q.1 * q.2)) *
        -(g * pp q + b * μ * (1 - 4 * pp q)) +
      K / β * ((q.1 + q.2) ^ β * (pp q)⁻¹ * (2 / (q.1 * q.2)) * (β * pp q)) =
      (q.1 + q.2) ^ β * (2 / (q.1 * q.2)) *
        (K - pp q ^ (b - 1) * (g * pp q + b * μ * (1 - 4 * pp q))) := by
    have h6 : K / β * ((q.1 + q.2) ^ β * (pp q)⁻¹ * (2 / (q.1 * q.2)) * (β * pp q)) =
        K * (q.1 + q.2) ^ β * (2 / (q.1 * q.2)) := by
      have hp' := hp.ne'
      have hβ' := hβ0.ne'
      generalize (q.1 + q.2) ^ β = E
      generalize 2 / (q.1 * q.2) = R
      generalize pp q = p at hp' ⊢
      field_simp
    rw [h6]; ring
  rw [hfin]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hE hR) (by linarith)

/-! ### From the stopped flow to the gaps of the Loewner flow -/

/-- A solution from `z` for the driver `W`, reflected, solves from `-z` for `-W`. -/
theorem isForwardSol_neg_real {W : ℝ → ℝ} {x T : ℝ} {u : ℝ → ℂ}
    (hu : IsForwardSol W (x : ℂ) T u) :
    IsForwardSol (fun t => -W t) ((-x : ℝ) : ℂ) T (fun t => -u t) := by
  refine ⟨hu.1.neg, fun t ht => ⟨neg_ne_zero.2 (hu.2 t ht).1, ?_⟩⟩
  have e : (∫ s in (0 : ℝ)..t, (2 : ℂ) / -u s) = -∫ s in (0 : ℝ)..t, 2 / u s := by
    simp only [div_neg]
    exact intervalIntegral.integral_neg
  simp only []
  rw [e, (hu.2 t ht).2]
  push_cast
  ring

theorem sDrive_neg (s : ℝ) (B : ℝ≥0 → Ω → ℝ) (ω : Ω) :
    sDrive (-s) B ω = fun t => -sDrive s B ω t := by
  funext t; simp [sDrive]

theorem ofReal_lt_swallowTime' {W : ℝ → ℝ} {z : ℂ} {t T : ℝ} (ht : 0 ≤ t) (htT : t < T)
    {u : ℝ → ℂ} (hu : IsForwardSol W z T u) : ENNReal.ofReal t < swallowTime W z :=
  lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff (ht.trans_lt htT)).2 htT)
    (le_sSup ⟨T, ⟨ht.trans htT.le, u, hu⟩, rfl⟩)

theorem exists_sol_of_lt_swallow {W : ℝ → ℝ} {z : ℂ} {t : ℝ}
    (h : ENNReal.ofReal t < swallowTime W z) : ∃ T, t < T ∧ ∃ u, IsForwardSol W z T u := by
  obtain ⟨_, ⟨T, ⟨-, u, hu⟩, rfl⟩, hlt⟩ := lt_sSup_iff.1 h
  exact ⟨T, (ENNReal.ofReal_lt_ofReal_iff'.1 hlt).1, u, hu⟩

/-- The real gaps at time `t`, as the event of the statements. -/
def reach (W : ℝ → ℝ) (x c : ℝ) (t : ℝ) : Prop :=
  0 ≤ t ∧ ENNReal.ofReal t < swallowTime W (x : ℂ) ∧
    ENNReal.ofReal t < swallowTime W ((-x : ℝ) : ℂ)

/-- While both gaps are bigger than `δ`, the tamed flow gives the images of `±x`. -/
theorem tamed_eventually {s x t : ℝ} (hBc : ∀ ω, Continuous (B · ω)) {ω : Ω}
    (hB0 : B 0 ω = 0) (hx : 0 < x) (h : reach (sDrive s B ω) x 0 t) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ Icc (0 : ℝ) t,
      δ < realTamed (sDrive s B ω) (δ / 2) x r ∧ δ < realTamed (sDrive (-s) B ω) (δ / 2) x r ∧
      (fwdMap (sDrive s B ω) r (x : ℂ)).re = realTamed (sDrive s B ω) (δ / 2) x r ∧
      (fwdMap (sDrive s B ω) r ((-x : ℝ) : ℂ)).re =
        -realTamed (sDrive (-s) B ω) (δ / 2) x r := by
  obtain ⟨ht, h1, h2⟩ := h
  set W := sDrive s B ω with hW
  have hWc : Continuous W := continuous_sDrive hBc s ω
  have hW0 : W 0 = 0 := by simp [hW, sDrive, hB0]
  have hW' : sDrive (-s) B ω = fun r => -W r := sDrive_neg s B ω
  have hW'c : Continuous (fun r => -W r) := hWc.neg
  have hW'0 : -W 0 = 0 := by rw [hW0, neg_zero]
  obtain ⟨T1, hT1, u1, hu1⟩ := exists_sol_of_lt_swallow h1
  obtain ⟨T2, hT2, u2, hu2⟩ := exists_sol_of_lt_swallow h2
  have hv1 := isForwardSol_restrict hu1 ht hT1.le
  have hv2 := isForwardSol_restrict hu2 ht hT2.le
  have hv2' : IsForwardSol (fun r => -W r) (x : ℂ) t (fun r => -u2 r) := by
    have := isForwardSol_neg_real hv2
    rwa [neg_neg] at this
  obtain ⟨m1, hm1, hm1le⟩ := exists_pos_le_re_of_isForwardSol hWc hW0 hx ht hv1
  obtain ⟨m2, hm2, hm2le⟩ := exists_pos_le_re_of_isForwardSol hW'c hW'0 hx ht hv2'
  have hmin : 0 < min m1 m2 := lt_min hm1 hm2
  filter_upwards [Ioo_mem_nhdsGT hmin] with δ hδ
  intro r hr
  have hδ0 : 0 < δ := hδ.1
  have hδ1 : δ < m1 := hδ.2.trans_le (min_le_left _ _)
  have hδ2 : δ < m2 := hδ.2.trans_le (min_le_right _ _)
  have e1 := realTamed_eq_re_of_isForwardSol hWc hW0 (half_pos hδ0) hv1
    (fun r hr => by linarith [hm1le r hr]) r hr
  have e2 := realTamed_eq_re_of_isForwardSol hW'c hW'0 (half_pos hδ0) hv2'
    (fun r hr => by linarith [hm2le r hr]) r hr
  rw [hW']
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [e1]; exact hδ1.trans_le (hm1le r hr)
  · rw [e2]; exact hδ2.trans_le (hm2le r hr)
  · rw [fwdMap_eq_of_isForwardSol hWc hv1 hr, e1]
  · rw [fwdMap_eq_of_isForwardSol hWc hv2 hr, e2]
    simp

/-- The stopped flow, with the two gaps above `δ`, gives the images of `±x`. -/
theorem gaps_of_stopped {x δ c s : ℝ} (h : Setup B x δ c) (ω : Ω) :
    ∃ t : ℝ, reach (sDrive s B ω) x c t ∧
      (fwdMap (sDrive s B ω) t (x : ℂ)).re = (stopped B s x δ c ω).1 ∧
      (fwdMap (sDrive s B ω) t ((-x : ℝ) : ℂ)).re = -(stopped B s x δ c ω).2 := by
  set τ := stopTime B s x δ c ω with hτ
  have hc₀ : 0 < δ / 2 := half_pos h.δpos
  set W := sDrive s B ω with hW
  have hWc : Continuous W := continuous_sDrive h.cont s ω
  have hW' : sDrive (-s) B ω = fun r => -W r := sDrive_neg s B ω
  have hbox := h.stopped_mem_box s ω
  have ext : ∀ s' : ℝ, δ ≤ realTamed (sDrive s' B ω) (δ / 2) x τ →
      (∀ r : ℝ≥0, r ≤ τ → δ ≤ realTamed (sDrive s' B ω) (δ / 2) x r) →
      ∃ η > 0, ∀ r ∈ Icc (0 : ℝ) (τ + η), δ / 2 ≤ realTamed (sDrive s' B ω) (δ / 2) x r := by
    intro s' hτge hle
    have hcont := continuous_realTamed_toNNReal (continuous_sDrive h.cont s' ω) hc₀ x
    have hev : ∀ᶠ r in 𝓝 (τ : ℝ),
        δ / 2 < realTamed (sDrive s' B ω) (δ / 2) x (r.toNNReal : ℝ) := by
      refine hcont.continuousAt.eventually (lt_mem_nhds ?_)
      simp only [Real.toNNReal_coe]; linarith
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 hev
    refine ⟨η / 2, half_pos hη, fun r hr => ?_⟩
    rcases le_or_gt r (τ : ℝ) with h' | h'
    · have := hle r.toNNReal ((Real.toNNReal_le_iff_le_coe).2 h')
      rw [Real.coe_toNNReal _ hr.1] at this
      linarith
    · have hd : dist r (τ : ℝ) < η := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith [hr.2]
      have := hball hd
      rw [Real.coe_toNNReal _ hr.1] at this
      exact this.le
  have hmem : ∀ r : ℝ≥0, r ≤ τ → flow B s (δ / 2) x r ω ∈ box δ c := fun r hr =>
    h.mem_box s ω fun q hq => notMem_of_lt_hittingBtwn (hq.trans_le hr) zero_le
  obtain ⟨η1, hη1, h1⟩ := ext s (hmem τ le_rfl).1 fun r hr => (hmem r hr).1
  obtain ⟨η2, hη2, h2⟩ := ext (-s) (hmem τ le_rfl).2.1 fun r hr => (hmem r hr).2.1
  have hτ0 : (0 : ℝ) ≤ τ := τ.coe_nonneg
  have hsol1 := isForwardSol_realTamed hWc hc₀ (by positivity : (0 : ℝ) ≤ τ + η1) h1
  have hsol2 := isForwardSol_realTamed (continuous_sDrive h.cont (-s) ω) hc₀
    (by positivity : (0 : ℝ) ≤ τ + η2) h2
  have hsol2' : IsForwardSol W ((-x : ℝ) : ℂ) (τ + η2)
      (fun r => -(realTamed (sDrive (-s) B ω) (δ / 2) x r : ℂ)) := by
    have := isForwardSol_neg_real hsol2
    have e : (fun r => -sDrive (-s) B ω r) = W := by
      funext r; rw [hW']; simp
    rwa [e] at this
  refine ⟨τ, ⟨hτ0, ofReal_lt_swallowTime' hτ0 (by linarith) hsol1,
    ofReal_lt_swallowTime' hτ0 (by linarith) hsol2'⟩, ?_, ?_⟩
  · rw [fwdMap_eq_of_isForwardSol hWc hsol1 ⟨hτ0, by linarith⟩]
    simp [stopped, flow, ← hτ, hW]
  · rw [fwdMap_eq_of_isForwardSol hWc hsol2' ⟨hτ0, by linarith⟩]
    simp [stopped, flow, ← hτ]

end MoT.Pf.S22_G2a
