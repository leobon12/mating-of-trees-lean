import MoT.S26J2A
import MoT.S26TR2
import MoT.S26TR6
import MoT.Sk26b
import MoT.S26TRA

/-!
# 26.J2: equal records in the coupling (`39-transfer.tex` 370-383)

**Change against `S26J2.n26_J2`: the hypothesis `0 < M` is added.** For `M = 0` there is almost surely no selected jump, so `selInt = 0`; the clauses of
`IsSelected` then allow a law `N` which is carried by a null set of `P`, where field and curve are arbitrary, and nothing can be said about the records.
The only user, 26.TrH (`S26TRH.n26_TrH`), has `0 < v₀` as a hypothesis, and so has 26.Tr9.

Proved pieces used: `S26TR2.n26_Tr2`
(records in the disk) and `S26TR6.n26_Tr6` (only `selInt ≠ 0`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26J2

open MoT.Sfc MoT.Lev MoT.Sk26

/-! ## One sample -/

/-- The record of the curve of a timed disk which begins at the time `S + c`, in the time counted from `S`. -/
theorem disk_record {γ : ℝ} {h : PlaneField} {η : Contour} {a b S c Δ : ℝ} {q : TDisk} (H : IsTimedDisk γ h η a b q) (ha : S + c = a) (i i' : ℚ)
    (hi : c ≤ Δ + i) (hi' : S + Δ + i' ≤ b) :
    Sec23.intervalRec (fun k : ℚ => Δ + (k : ℝ)) (Δ + i) (Δ + i') (q.late c) =
      fun p => SkB.recAt (S + Δ + i) ((i' - i : ℚ) : ℝ) η.η (p.1 - i, p.2.1 - i, p.2.2 - i) := by
  have h1 := S26TR2.n26_Tr2 γ h η a b q H (fun k : ℚ => S + Δ + (k : ℝ)) (S + Δ + i) (S + Δ + i') (by linarith) hi'
  have h2 : Sec23.intervalRec (fun k : ℚ => Δ + (k : ℝ)) (Δ + i) (Δ + i') (q.late c) =
      Sec23.intervalRec (fun k : ℚ => S + Δ + (k : ℝ)) (S + Δ + i) (S + Δ + i') η.η := by
    rw [h1]
    refine (intervalRec_shift _ _ _ c q.curve).trans ?_
    congr 1
    · funext k; linarith
    · linarith
    · linarith
  rw [h2]
  funext p
  exact intervalRec_eq_recAt (S + Δ) i i' η.η p

theorem incAt_congr {s s' d : ℝ} (hd : 0 ≤ d) {z z' : C(ℝ, ℝ × ℝ)} (h : ∀ u ∈ Icc 0 d, z (s + u) - z s = z' (s' + u) - z' s') :
    SkB.incAt s d z = SkB.incAt s' d z' := by
  ext1 t
  have := h (max 0 (min t d)) ⟨le_max_left _ _, max_le hd (min_le_right _ _)⟩
  simpa [SkB.incAt, Sec23.incr] using this

theorem turnC_one (η : Contour) : (turnC .right 1 η).η = η.η := by
  funext t
  simp [turnC, retime, Side.sign]

theorem turnZ_one (z : ℝ → ℝ × ℝ) (t : ℝ) : turnZ .right 1 z t = z t := by
  simp [turnZ, Side.select]

theorem continuous_turnZ {e : Side} {c : ℝ} {z : ℝ → ℝ × ℝ} (hz : Continuous z) : Continuous (turnZ e c z) := by
  cases e
  · exact ((continuous_swap.comp (hz.comp (by fun_prop : Continuous fun t : ℝ => -(t / c ^ 2)))).const_smul c)
  · exact ((hz.comp (by fun_prop : Continuous fun t : ℝ => t / c ^ 2)).const_smul c)

/-- The path of an experiment is the path of the turned and scaled sample, seen from the start `-T/R²` (as in `Sk26Test`). -/
theorem expPath_eq {Ω : Type} {Z : ℝ≥0 → Ω → ℝ × ℝ} {q : Exper Ω} {z : ℝ → ℝ × ℝ} (hz : ∀ t : ℝ≥0, Z t q.1.1 = z t) {R : ℝ≥0} (hR : 0 < R)
    (u : ℝ≥0) (hu : u ≤ q.1.2 / R ^ 2) :
    expPath Z R q u = turnZ .left (R : ℝ)⁻¹ z (-(q.1.2 / R ^ 2 : ℝ) + u) - turnZ .left (R : ℝ)⁻¹ z (-(q.1.2 / R ^ 2 : ℝ)) := by
  have hR' : (R : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hle : R ^ 2 * u ≤ q.1.2 := by
    have := mul_le_mul_of_nonneg_left hu (zero_le : (0 : ℝ≥0) ≤ R ^ 2)
    rwa [mul_div_cancel₀ _ (pow_pos hR 2).ne'] at this
  have e1 : -((-(q.1.2 / R ^ 2 : ℝ) + u) / (R : ℝ)⁻¹ ^ 2) = q.1.2 - R ^ 2 * u := by field_simp; ring
  have e2 : -(-(q.1.2 / R ^ 2 : ℝ) / (R : ℝ)⁻¹ ^ 2) = q.1.2 := by field_simp
  unfold expPath turnZ
  simp only [hz, Side.select, e1, e2, NNReal.coe_sub hle, NNReal.coe_mul, NNReal.coe_pow]
  rw [← smul_sub]
  rfl

/-- The path of a gap mark. -/
theorem gapExc_apply {z : ℝ → ℝ × ℝ} (hz : Continuous z) {y : ℝ≥0 → ℝ × ℝ} (hy : ∀ t : ℝ≥0, y t = z t) (a b u : ℝ≥0) (hu : u ≤ b - a) :
    (gapExc y a b).1 u = z (a + u) - z a := by
  have hy' : y = fun t : ℝ≥0 => z t := funext hy
  have hc : Continuous (piece y a b) := by subst hy'; unfold piece; fun_prop
  show toC (piece y a b) u = _
  rw [toC, dite_eq_left hc]
  show piece y a b u = _
  rw [piece, min_eq_left hu, hy, hy, NNReal.coe_add]

/-- **Equal records in one sample**: `a`, `ζ` are the opening time and the lifetime of the selected gap in the pair `z`; the experiment has the pair
`z'` and the scale `R`; the paths agree on `[u₀, ζ - u₀]`, and the grid interval lies in this window and in the tagged bead. -/
theorem sample_eq {γ : ℝ} {h h' : PlaneField} {η η' : Contour} {z z' : ℝ → ℝ × ℝ} (hz : Continuous z) (hz' : Continuous z')
    {Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)} {a b ζ T R u₀ : ℝ≥0} {Δ σ b' : ℝ} {i i' : ℚ}
    (H : ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = turnZ .right 1 z t) →
      SkB.recAt (a + Δ + i) d (turnC .right 1 η).η = Φ d (SkB.incAt (a + Δ + i) d Z))
    (H' : ∀ d : ℚ, 0 < d → ∀ Z : C(ℝ, ℝ × ℝ), (∀ t, Z t = turnZ .left (R : ℝ)⁻¹ z' t) →
      SkB.recAt (-(T / R ^ 2 : ℝ) + Δ + i) d (turnC .left (R : ℝ)⁻¹ η').η = Φ d (SkB.incAt (-(T / R ^ 2 : ℝ) + Δ + i) d Z))
    {e e' : ℝ≥0 → ℝ × ℝ} (he : ∀ u ≤ ζ, e u = z (a + u) - z a)
    (he' : ∀ u ≤ ζ, e' u = turnZ .left (R : ℝ)⁻¹ z' (-(T / R ^ 2 : ℝ) + u) - turnZ .left (R : ℝ)⁻¹ z' (-(T / R ^ 2 : ℝ)))
    (hag : EqOn e' e (Icc u₀ (ζ - u₀))) (hii : i < i') (h1 : u₀ < Δ + i) (h2 : Δ + i' < ζ - u₀) (h3 : σ ≤ Δ + i)
    (h4 : -(T / R ^ 2 : ℝ) + Δ + i' ≤ b') (hb : (b : ℝ) - a = ζ) {α q' : TDisk} (hα : IsTimedDisk γ h η a b α)
    (hq : IsTimedDisk γ h' (turnC .left (R : ℝ)⁻¹ η') (-(T / R ^ 2 : ℝ) + σ) b' q') :
    Sec23.intervalRec (fun k : ℚ => Δ + (k : ℝ)) (Δ + i) (Δ + i') α.curve =
      Sec23.intervalRec (fun k : ℚ => Δ + (k : ℝ)) (Δ + i) (Δ + i') (q'.late σ) := by
  have hu0 : (0 : ℝ) ≤ u₀ := u₀.2
  have e0 : α.curve = α.late 0 := by funext u; simp [TDisk.late]
  have hii' : (i : ℝ) < i' := by exact_mod_cast hii
  have hd : 0 < i' - i := sub_pos.2 hii
  rw [e0, disk_record hα (S := a) (c := 0) (by simp) i i' (by linarith) (by linarith), disk_record hq rfl i i' h3 h4]
  have key : SkB.recAt (a + Δ + i) ((i' - i : ℚ) : ℝ) η.η = SkB.recAt (-(T / R ^ 2 : ℝ) + Δ + i) ((i' - i : ℚ) : ℝ) (turnC .left (R : ℝ)⁻¹ η').η := by
    rw [← turnC_one η, H _ hd ⟨_, continuous_turnZ hz⟩ fun _ => rfl, H' _ hd ⟨_, continuous_turnZ hz'⟩ fun _ => rfl]
    congr 1
    refine incAt_congr (by exact_mod_cast hd.le) fun u hu => ?_
    have hu2 : u ≤ i' - i := by have := hu.2; push_cast at this; exact this
    simp only [ContinuousMap.coe_mk, turnZ_one]
    -- both paths at a time `t` of the grid interval
    have hP : ∀ t : ℝ, Δ + i ≤ t → t ≤ Δ + i' → z (a + t) - z a =
        turnZ .left (R : ℝ)⁻¹ z' (-(T / R ^ 2 : ℝ) + t) - turnZ .left (R : ℝ)⁻¹ z' (-(T / R ^ 2 : ℝ)) := by
      intro t ht ht'
      lift t to ℝ≥0 using by linarith
      have hle : t ≤ ζ := by rw [← NNReal.coe_le_coe]; linarith
      have hmem : t ∈ Icc u₀ (ζ - u₀) := by
        refine ⟨by rw [← NNReal.coe_le_coe]; linarith, ?_⟩
        rw [← NNReal.coe_le_coe, NNReal.coe_sub (by rw [← NNReal.coe_le_coe]; linarith)]
        linarith
      rw [← he t hle, ← he' t hle, hag hmem]
    have k1 := hP (Δ + i + u) (by linarith [hu.1]) (by linarith)
    have k2 := hP (Δ + i) le_rfl (by linarith)
    have k3 := congrArg₂ (· - ·) k1 k2
    simp only [sub_sub_sub_cancel_right] at k3
    convert k3 using 3 <;> ring_nf
  rw [key]

/-! ## The piece -/

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- There are jumps of colour `L` above `1` with label at most `M > 0`, with positive weight. -/
theorem selInt_ne_zero (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) {M : ℝ≥0} (hM : 0 < M) : selInt P ℓ (futZ γ h ξ) .left 1 M 1 ≠ 0 := by
  have := hS.coupled.prob
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h2 : 2 < γ ^ 2 := by have := Real.lt_sq_of_sqrt_lt hγ.1; exact this
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have hpi := Real.pi_pos
  have hρ : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
    constructor
    · exact neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))
    · have h5 := Real.strictAntiOn_cos (a := π * γ ^ 2 / 4) (b := π) ⟨by positivity, by nlinarith⟩ ⟨hpi.le, le_rfl⟩ (by nlinarith)
      rw [Real.cos_pi] at h5
      linarith
  have he : expo (-Real.cos (π * γ ^ 2 / 4)) / 2 = 2 / γ ^ 2 := by
    rw [expo_eq ⟨by positivity, h4.le⟩]; ring
  exact (S26TR6.n26_Tr6 hS.pos hρ hS.bm hS.meas hS.clock (by rw [he]; exact hS.count) .left one_pos hM).2.1.ne'

/-- **26.J2, equal records in the coupling. -/
theorem n26_J2 (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {M : ℝ≥0} (hM : 0 < M) {N : Measure (Ω × ℝ≥0)}
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 M N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) :
    ∀ᵐ p ∂Q.prod (volume.restrict (Icc (0 : ℝ) 1)), ∀ i i' : ℚ, 0 < p.2 + (i : ℝ) → i < i' → p.2 + (i' : ℝ) < (selMark ℓ (futZ γ h ξ) p.1).2 →
      ∀ᶠ n in atTop, ∀ α : TDisk, IsTimedDisk γ (h p.1.1.1) (quantumCurve γ (h p.1.1.1) (ξ p.1.1.1))
          (invL (path ℓ p.1.1.1) p.1.1.2) (invR (path ℓ p.1.1.1) p.1.1.2) α →
        ∀ q', IsTagDisk γ h (fun x => quantumCurve γ (h x) (ξ x)) m (futZ γ h ξ) (R n) (p.1.2 n) q' →
          Sec23.intervalRec (fun k : ℚ => p.2 + (k : ℝ)) (p.2 + i) (p.2 + i') α.curve =
            Sec23.intervalRec (fun k : ℚ => p.2 + (k : ℝ)) (p.2 + i) (p.2 + i') (q'.late (expStart m (futZ γ h ξ) (R n) (p.1.2 n))) := by
  have := hS.coupled.prob
  have := hQ.prob
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨Φ, -, hΦ⟩ := MoT.S26TRA.n26_Tr1 γ hγ
  -- the pair is continuous
  have hcont : ∀ᵐ x ∂P, Continuous (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    obtain ⟨_, _, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ0
    exact (H P h ξ hS.coupled).2.1.mono fun x hx => hx.1
  -- the laws of the samples
  have hNac := selected_map_ac hN (selInt_ne_zero hγ hS hM)
  have hfA : Measurable fun w : Joint Ω => w.1.1 := measurable_fst.comp measurable_fst
  have hacA : Q.map (fun w => w.1.1) ≪ P := by
    have e : Q.map (fun w => w.1.1) = N.map Prod.fst := by rw [← hQ.actual, Measure.map_map measurable_fst measurable_fst]; rfl
    rw [e]; exact hNac
  have hfn : ∀ n, Measurable fun w : Joint Ω => w.2 n := fun n => (measurable_pi_apply n).comp measurable_snd
  have hfE : ∀ n, Measurable fun w : Joint Ω => (w.2 n).1.1 := fun n => measurable_fst.comp (measurable_fst.comp (hfn n))
  have hacE : ∀ n, Q.map (fun w => (w.2 n).1.1) ≪ P := fun n => by
    have e : Q.map (fun w => (w.2 n).1.1) = (expLaw P m (futZ γ h ξ) (R n)).map fun q => q.1.1 := by
      have hf : Measurable fun q : Exper Ω => q.1.1 := measurable_fst.comp measurable_fst
      rw [← hQ.exper n, Measure.map_map hf (hfn n)]; rfl
    rw [e]; exact exper_map_ac hm.meas hm.clock _
  -- the starts
  have hSA : AEMeasurable (fun w : Joint Ω => ((invL (path ℓ w.1.1) w.1.2 : ℝ≥0) : ℝ)) Q := by
    have h1 : AEMeasurable (fun q : Ω × ℝ≥0 => invL (path ℓ q.1) q.2) (Q.map Prod.fst) := by
      rw [hQ.actual]; exact aem_invL hS.meas hS.clock hNac
    exact (h1.comp_measurable measurable_fst).coe_nnreal_real
  have hSE : ∀ n, AEMeasurable (fun w : Joint Ω => -(((w.2 n).1.2 : ℝ) / (R n : ℝ) ^ 2)) Q := fun n =>
    (((measurable_snd.comp (measurable_fst.comp (hfn n))).coe_nnreal_real.div_const _).neg).aemeasurable
  -- the decoder on both sides
  have dA := ae_offset hfA.aemeasurable hacA hSA (hΦ P h ξ hS.coupled .right 1 one_pos)
  have dE := ae_all_iff.2 fun n => ae_offset (hfE n).aemeasurable (hacE n) (hSE n)
    (hΦ P h ξ hS.coupled .left (R n : ℝ)⁻¹ (inv_pos.2 (by exact_mod_cast hQ.scale.1 n)))
  have cA : ∀ᵐ w ∂Q, Continuous (lengthPair γ (h w.1.1) (quantumCurve γ (h w.1.1) (ξ w.1.1))) :=
    ae_of_ae_map hfA.aemeasurable (hacA.ae_le hcont)
  have cE : ∀ᵐ w ∂Q, ∀ n, Continuous (lengthPair γ (h (w.2 n).1.1) (quantumCurve γ (h (w.2 n).1.1) (ξ (w.2 n).1.1))) :=
    ae_all_iff.2 fun n => ae_of_ae_map (hfE n).aemeasurable ((hacE n).ae_le hcont)
  have qf : Measure.QuasiMeasurePreserving Prod.fst (Q.prod (volume.restrict (Icc (0 : ℝ) 1))) Q := Measure.quasiMeasurePreserving_fst
  filter_upwards [dA, dE, qf.ae cA, qf.ae cE, qf.ae hQ.life, qf.ae hQ.agree, qf.ae hQ.bead, qf.ae hQ.start, qf.ae hQ.stop]
    with ⟨w, Δ⟩ dA dE cA cE hlife hagree hbead hstart hstop i i' hi hii hi'
  dsimp only at dA dE cA cE hlife hagree hbead hstart hstop hi hi' ⊢
  set Z := futZ γ h ξ with hZ
  have hun : Tendsto (fun n => (un n : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.2 hQ.scale.2.2.2
  have hst : Tendsto (fun n => (expStart m Z (R n) (w.2 n) : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.2 hstart
  have hsp : Tendsto (fun n => (expStop m Z (R n) (w.2 n) : ℝ)) atTop (𝓝 ((selMark ℓ Z w).2 : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hstop
  filter_upwards [hlife, hagree, hun.eventually_lt_const hi, hun.eventually_lt_const (sub_pos.2 hi'), hst.eventually_lt_const hi,
    hsp.eventually_const_lt hi'] with n g1 g2 g3 g4 g5 g6 α hα q' hq'
  have hRn : 0 < R n := hQ.scale.1 n
  have hcl : Sk24.tagClose m Z (w.2 n) ≤ (w.2 n).1.2 := (hbead n).2
  have hop : Sk24.tagOpen m Z (w.2 n) ≤ (w.2 n).1.2 := (hbead n).1.1.le.trans hcl
  have eσ : -(((w.2 n).1.2 : ℝ) / (R n : ℝ) ^ 2) + (expStart m Z (R n) (w.2 n) : ℝ) = -(Sk24.tagClose m Z (w.2 n) / R n ^ 2 : ℝ) := by
    rw [expStart, NNReal.coe_div, NNReal.coe_sub hcl, NNReal.coe_pow]; ring
  have eτ : (expStop m Z (R n) (w.2 n) : ℝ) = ((w.2 n).1.2 : ℝ) / (R n : ℝ) ^ 2 - Sk24.tagOpen m Z (w.2 n) / R n ^ 2 := by
    rw [expStop, NNReal.coe_div, NNReal.coe_sub hop, NNReal.coe_pow]; ring
  have hab : invL (path ℓ w.1.1) w.1.2 ≤ invR (path ℓ w.1.1) w.1.2 := by exact_mod_cast hα.lt.le
  refine sample_eq (a := invL (path ℓ w.1.1) w.1.2) (b := invR (path ℓ w.1.1) w.1.2) (ζ := (selMark ℓ Z w).2) (T := (w.2 n).1.2) (u₀ := un n)
    (e := (selMark ℓ Z w).1) (e' := expPath Z (R n) (w.2 n)) (Φ := Φ) (h := h w.1.1)
    (η' := quantumCurve γ (h (w.2 n).1.1) (ξ (w.2 n).1.1)) cA (cE n) (dA i) (dE n i) ?_ ?_ g2 hii g3 (by linarith) g5.le ?_ ?_ hα
    (by rw [eσ]; exact hq')
  · exact fun u hu => gapExc_apply cA (y := path Z w.1.1) (fun _ => rfl) _ _ u hu
  · exact fun u hu => expPath_eq (fun _ => rfl) hRn u (by rw [g1]; exact hu)
  · rw [eτ] at g6; linarith
  · exact (NNReal.coe_sub hab).symm

end MoT.S26J2
