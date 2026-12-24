import MoT.Anc_3_text2
import MoT.Anc11Def
import MoT.Anc4Def
import MoT.Pf.S17_N17_5e
import MoT.Pf.S17_N17_5g
import IGBlueprint.Lib.N25_2FieldBasics
import LQGMetric.Field.StandardBorelRange

/-!
# N17.5: the Lebesgue start

For the path `W = B + d x + c` with `c` Lebesgue, the first zero is Lebesgue with density `d` and the path seen from it is the first-hit
chart. For the field: the pinned whole-plane field plus a Lebesgue constant is a radial drifted path plus the lateral field. The pair of
the path and the lateral field is a Borel function of the field, on a Borel set of full measure, and in the frame of the first zero the
lateral field keeps its law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N17_5

open MoT.Anc MoT.Lev
open MoT.Pf.S17_N17_5d (W)
open MoT.Pf.S17_N17_5e (proj)
open MoT.Pf.S17_N17_5f (Radial Decomp decomp_unique act act_apply measurable_act pushT sim)

/-- `W_x = B_x + d x + c`, at the sample `(c, B)`. -/
def startPath (d : ℝ) (p : ℝ × TwoSided) (x : ℝ) : ℝ := twoBM 1 p.2 x + d * x + p.1

/-- The radial part of a plane field, as a function of `x = log|z|`, with `Q x` added: the continuous `f` with
`h φ = ∫ (f(log|z|) - Q log|z|) φ(z) dz` for every radial test `φ`; junk if there is none. -/
def radialPart (γ : ℝ) (h : PlaneField) : C(ℝ, ℝ) :=
  Classical.epsilon fun f : C(ℝ, ℝ) => ∀ φ : PlaneTest, (∀ z, φ z = φ (‖z‖ : ℂ)) →
    h φ = ∫ z, (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z

/-- `S`: the first zero of the radial part. -/
def frameTime (γ : ℝ) (h : PlaneField) : ℝ := firstTime (radialPart γ h) 0

/-- The field in the frame `e^S`: `h(e^S ·) + Q S`. -/
def frameField (γ : ℝ) (h : PlaneField) : PlaneField := chg γ ⊤ (fun z => (Real.exp (frameTime γ h) : ℂ) * z) h

/-- `∫ dc law(G - γ log|·| + c)`, `G` the whole-plane field pinned on the unit circle. -/
def lebesgueStart (γ : ℝ) : Measure PlaneField := (volume.prod (modelC γ)).map fun p => shift p.2 p.1

/-- N17.5 for the path. -/
theorem n17_5_path {d : ℝ} (hd : 0 < d) :
    (∀ᵐ p ∂(volume : Measure ℝ).prod twoSided, {x | startPath d p x = 0}.Nonempty ∧ BddBelow {x | startPath d p x = 0}) ∧
      ((volume : Measure ℝ).prod twoSided).map
          (fun p => (firstTime (startPath d p) 0, toR fun x => startPath d p (firstTime (startPath d p) 0 + x))) =
        (ENNReal.ofReal d • (volume : Measure ℝ)).prod (twoSided.map fun b => toR (firstHit 1 d b)) :=
  MoT.Pf.S17_N17_5e.path_law hd

/-! ## Fields with a radial part of linear growth -/

/-- Linear growth. -/
def Lin (f : C(ℝ, ℝ)) : Prop := ∃ n : ℕ, ∀ x, |f x| ≤ n * (1 + |x|)

/-- The radial function of the plane with radial process `f`. -/
def fz (γ : ℝ) (f : C(ℝ, ℝ)) (z : ℂ) : ℝ := f (Real.log ‖z‖) - Q γ * Real.log ‖z‖

/-- Linear growth, below `-1` far to the left and above `1` far to the right. -/
def Good (f : C(ℝ, ℝ)) : Prop :=
  Lin f ∧ (∃ n : ℕ, ∀ x : ℝ, x ≤ -n → f x ≤ -1) ∧ ∃ m : ℕ, ∀ x : ℝ, m ≤ x → 1 ≤ f x

lemma measurableSet_Lin : MeasurableSet {f : C(ℝ, ℝ) | Lin f} := by
  have : {f : C(ℝ, ℝ) | Lin f} = ⋃ n : ℕ, ⋂ x : ℝ, {f : C(ℝ, ℝ) | |f x| ≤ n * (1 + |x|)} := by
    ext f; simp [Lin]
  rw [this]
  exact MeasurableSet.iUnion fun n => (isClosed_iInter fun x =>
    isClosed_le (continuous_abs.comp (continuous_eval_const x)) continuous_const).measurableSet

lemma measurableSet_Good : MeasurableSet {f : C(ℝ, ℝ) | Good f} := by
  have h1 : MeasurableSet {f : C(ℝ, ℝ) | ∃ n : ℕ, ∀ x : ℝ, x ≤ -n → f x ≤ -1} := by
    have : {f : C(ℝ, ℝ) | ∃ n : ℕ, ∀ x : ℝ, x ≤ -n → f x ≤ -1} =
        ⋃ n : ℕ, ⋂ x : ℝ, ⋂ _ : x ≤ -(n : ℝ), {f : C(ℝ, ℝ) | f x ≤ -1} := by
      ext f; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le (continuous_eval_const x) continuous_const).measurableSet
  have h2 : MeasurableSet {f : C(ℝ, ℝ) | ∃ m : ℕ, ∀ x : ℝ, m ≤ x → 1 ≤ f x} := by
    have : {f : C(ℝ, ℝ) | ∃ m : ℕ, ∀ x : ℝ, m ≤ x → 1 ≤ f x} =
        ⋃ m : ℕ, ⋂ x : ℝ, ⋂ _ : (m : ℝ) ≤ x, {f : C(ℝ, ℝ) | 1 ≤ f x} := by
      ext f; simp
    rw [this]
    exact MeasurableSet.iUnion fun n => (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_le continuous_const (continuous_eval_const x)).measurableSet
  exact measurableSet_Lin.inter (h1.inter h2)

lemma Good.zeros {f : C(ℝ, ℝ)} (h : Good f) : {x | f x = 0}.Nonempty ∧ BddBelow {x | f x = 0} := by
  obtain ⟨-, ⟨n, hn⟩, m, hm⟩ := h
  have h1 := hn (-n) le_rfl
  have h2 := hm m le_rfl
  have hle : -(n : ℝ) ≤ m := (neg_nonpos.2 n.cast_nonneg).trans m.cast_nonneg
  have h0 : (0 : ℝ) ∈ Icc (f (-n)) (f m) := ⟨h1.trans (by norm_num), zero_le_one.trans h2⟩
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hle f.continuous.continuousOn h0
  refine ⟨⟨x, hx⟩, -(n : ℝ), fun y hy => ?_⟩
  by_contra hlt
  have := hn y (not_le.1 hlt).le
  rw [show f y = 0 from hy] at this
  linarith

lemma measurable_fz (γ : ℝ) (f : C(ℝ, ℝ)) : Measurable (fz γ f) := by
  have hl : Measurable fun z : ℂ => Real.log ‖z‖ := Real.measurable_log.comp measurable_norm
  exact (f.continuous.measurable.comp hl).sub (hl.const_mul _)

lemma li_fz {γ : ℝ} {f : C(ℝ, ℝ)} (hf : Lin f) : LocallyIntegrable (fz γ f) := by
  obtain ⟨n, hn⟩ := hf
  have hlog : LocallyIntegrable (fun z : ℂ => |Real.log ‖z‖|) := by
    have h0 : LocallyIntegrable (fun z : ℂ => Real.log ‖z‖) := QuantumZipper.K3.locallyIntegrable_log_norm
    have : LocallyIntegrable (fun z : ℂ => ‖Real.log ‖z‖‖) :=
      locallyIntegrableOn_univ.1 ((h0.locallyIntegrableOn univ).norm)
    simpa only [Real.norm_eq_abs] using this
  have hg : LocallyIntegrable (fun z : ℂ => (n : ℝ) + ((n : ℝ) + |Q γ|) * |Real.log ‖z‖|) := by
    have h2 := hlog.smul ((n : ℝ) + |Q γ|)
    exact (locallyIntegrable_const (n : ℝ)).add h2
  refine hg.mono (measurable_fz γ f).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  have h0 : (0 : ℝ) ≤ (n : ℝ) + ((n : ℝ) + |Q γ|) * |Real.log ‖z‖| := by positivity
  rw [Real.norm_of_nonneg h0, Real.norm_eq_abs, fz]
  refine (abs_sub _ _).trans ?_
  have := hn (Real.log ‖z‖)
  rw [abs_mul]
  nlinarith

lemma reg_apply {γ : ℝ} {f : C(ℝ, ℝ)} (hf : Lin f) (φ : PlaneTest) :
    regular ⊤ (fz γ f) φ = ∫ z, fz γ f z * φ z :=
  IGBlueprint.Lib.N25_2.regular_apply ((li_fz hf).locallyIntegrableOn _) φ

/-- The field with radial process `f` and lateral part `Y`, as a Borel function. -/
def Psi (γ : ℝ) (p : C(ℝ, ℝ) × PlaneField) : PlaneField := p.2 + if Lin p.1 then regular ⊤ (fz γ p.1) else 0

lemma Psi_apply {γ : ℝ} {f : C(ℝ, ℝ)} (hf : Lin f) (Y : PlaneField) (φ : PlaneTest) :
    Psi γ (f, Y) φ = Y φ + ∫ z, fz γ f z * φ z := by
  unfold Psi
  rw [if_pos hf]
  show Y φ + regular ⊤ (fz γ f) φ = _
  rw [reg_apply hf]

lemma Psi_eq {γ : ℝ} {f : C(ℝ, ℝ)} (hf : Lin f) (Y : PlaneField) : Psi γ (f, Y) = radField γ f Y := by
  unfold Psi
  rw [if_pos hf]
  rfl

lemma measurable_Psi (γ : ℝ) : Measurable (Psi γ) := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  have h : ∀ p : C(ℝ, ℝ) × PlaneField, Psi γ p φ = p.2 φ + if Lin p.1 then ∫ z, fz γ p.1 z * φ z else 0 := by
    intro p
    by_cases hp : Lin p.1
    · rw [if_pos hp]; exact Psi_apply hp p.2 φ
    · unfold Psi
      rw [if_neg hp, if_neg hp]
      rfl
  simp_rw [h]
  refine ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add ?_
  refine Measurable.ite (measurableSet_Lin.preimage measurable_fst) ?_ measurable_const
  have hj : Measurable fun q : C(ℝ, ℝ) × ℂ => fz γ q.1 q.2 * φ q.2 := by
    have hl : Measurable fun q : C(ℝ, ℝ) × ℂ => Real.log ‖q.2‖ :=
      Real.measurable_log.comp (measurable_norm.comp measurable_snd)
    have he : Measurable fun q : C(ℝ, ℝ) × ℂ => q.1 (Real.log ‖q.2‖) :=
      (continuous_eval (F := C(ℝ, ℝ))).measurable.comp (measurable_fst.prodMk hl)
    exact (he.sub (hl.const_mul _)).mul (φ.contDiff.continuous.measurable.comp measurable_snd)
  have := (hj.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  exact this.comp measurable_fst

/-- The fields which vanish on radial tests. -/
def Lat0 : Set PlaneField := {Y | ∀ φ : PlaneTest, Radial φ → Y φ = 0}

lemma measurableSet_Lat0 : MeasurableSet Lat0 := by
  obtain ⟨D, hDc, hDr, hD⟩ := MoT.Pf.S17_N17_5g.exists_radial_family
  have : Lat0 = ⋂ φ ∈ D, {Y : PlaneField | Y φ = 0} := by
    ext Y
    simp only [mem_iInter]
    exact ⟨fun h φ hφ => h φ (hDr φ hφ), fun h => hD Y h⟩
  rw [this]
  exact MeasurableSet.biInter hDc fun φ _ => LQGMetric.measurable_distOn_apply φ (measurableSet_singleton 0)

/-- The good pairs of a radial process and a lateral field. -/
def B : Set (C(ℝ, ℝ) × PlaneField) := {p | Good p.1 ∧ p.2 ∈ Lat0}

lemma measurableSet_B : MeasurableSet B :=
  (measurableSet_Good.preimage measurable_fst).inter (measurableSet_Lat0.preimage measurable_snd)

lemma Psi_radial {γ : ℝ} {p : C(ℝ, ℝ) × PlaneField} (hp : p ∈ B) (φ : PlaneTest) (hφ : Radial φ) :
    Psi γ p φ = ∫ z, (p.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z := by
  have := Psi_apply (γ := γ) hp.1.1 p.2 φ
  rw [hp.2 φ hφ, zero_add] at this
  exact this

lemma radialPart_Psi {γ : ℝ} {p : C(ℝ, ℝ) × PlaneField} (hp : p ∈ B) : radialPart γ (Psi γ p) = p.1 := by
  have hex : ∃ f : C(ℝ, ℝ), ∀ φ : PlaneTest, (∀ z, φ z = φ (‖z‖ : ℂ)) →
      Psi γ p φ = ∫ z, (f (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z :=
    ⟨p.1, fun φ hφ => Psi_radial hp φ hφ⟩
  have h1 := Classical.epsilon_spec hex
  have d1 : Decomp γ (Psi γ p) (radialPart γ (Psi γ p)) := fun φ hφ _ => h1 φ hφ
  have d2 : Decomp γ (Psi γ p) p.1 := fun φ hφ _ => Psi_radial hp φ hφ
  exact decomp_unique d1 d2

lemma injOn_Psi (γ : ℝ) : InjOn (Psi γ) B := by
  intro p hp q hq h
  have h1 : p.1 = q.1 := by
    rw [← radialPart_Psi (γ := γ) hp, ← radialPart_Psi (γ := γ) hq, h]
  have h2 : p.2 = q.2 := by
    unfold Psi at h
    rw [h1] at h
    exact add_right_cancel h
  exact Prod.ext h1 h2

/-! ## The frame of the first zero -/

/-- The zero time as a Borel function. -/
def S' (γ : ℝ) (p : C(ℝ, ℝ) × PlaneField) : ℝ := MoT.Pf.S17_N17_5f.T γ (Psi γ p)

/-- The path seen from `s`. -/
def sh (f : C(ℝ, ℝ)) (s : ℝ) : C(ℝ, ℝ) := f.comp ⟨fun x => s + x, by fun_prop⟩

lemma measurable_sh : Measurable fun p : C(ℝ, ℝ) × ℝ => sh p.1 p.2 := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  exact (continuous_eval (F := C(ℝ, ℝ))).measurable.comp (measurable_fst.prodMk (measurable_snd.add_const x))

lemma Lin_sh {f : C(ℝ, ℝ)} (hf : Lin f) (s : ℝ) : Lin (sh f s) := by
  obtain ⟨n, hn⟩ := hf
  obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) * (1 + |s|))
  refine ⟨m, fun x => ?_⟩
  refine (hn (s + x)).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity)))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ n.cast_nonneg
  have h1 := abs_add_le s x
  nlinarith [abs_nonneg s, abs_nonneg x, mul_nonneg (abs_nonneg s) (abs_nonneg x)]

lemma Good_sh {f : C(ℝ, ℝ)} (hf : Good f) (s : ℝ) : Good (sh f s) := by
  obtain ⟨hl, ⟨n, hn⟩, m, hm⟩ := hf
  refine ⟨Lin_sh hl s, ?_, ?_⟩
  · obtain ⟨k, hk⟩ := exists_nat_ge ((n : ℝ) + s)
    refine ⟨k, fun x hx => ?_⟩
    show f (s + x) ≤ -1
    exact hn _ (by linarith)
  · obtain ⟨k, hk⟩ := exists_nat_ge ((m : ℝ) - s)
    refine ⟨k, fun x hx => ?_⟩
    show 1 ≤ f (s + x)
    exact hm _ (by linarith)

/-- The map to the frame, as a Borel function. -/
def G (γ : ℝ) (p : C(ℝ, ℝ) × PlaneField) : ℝ × PlaneField :=
  (S' γ p, Psi γ (sh p.1 (S' γ p), act 0 (S' γ p) 0 p.2))

lemma measurable_S' (γ : ℝ) : Measurable (S' γ) :=
  Measurable.comp (g := MoT.Pf.S17_N17_5f.T γ) (f := Psi γ) (MoT.Pf.S17_N17_5f.measurable_T γ) (measurable_Psi γ)

attribute [local irreducible] Psi MoT.Pf.S17_N17_5f.act MoT.Pf.S17_N17_5f.T sh in
lemma measurable_G (γ : ℝ) : Measurable (G γ) := by
  have hs := measurable_S' γ
  have h1 : Measurable fun p : C(ℝ, ℝ) × PlaneField => sh p.1 (S' γ p) :=
    Measurable.comp (g := fun q : C(ℝ, ℝ) × ℝ => sh q.1 q.2) measurable_sh (measurable_fst.prodMk hs)
  have h2 : Measurable fun p : C(ℝ, ℝ) × PlaneField => act 0 (S' γ p) 0 p.2 :=
    Measurable.comp (g := fun q : (ℝ × ℂ) × PlaneField => act 0 q.1.1 q.1.2 q.2) (measurable_act 0)
      ((hs.prodMk measurable_const).prodMk measurable_snd)
  exact hs.prodMk ((measurable_Psi γ).comp (h1.prodMk h2))

lemma Q_zero : Q 0 = 0 := by simp [Q, QuantumZipper.Qc]

lemma act_Psi {γ : ℝ} {f : C(ℝ, ℝ)} (hf : Lin f) (Y : PlaneField) (s : ℝ) :
    act γ s 0 (Psi γ (f, Y)) = Psi γ (sh f s, act 0 s 0 Y) := by
  refine DFunLike.ext _ _ fun φ => ?_
  rw [act_apply, Psi_apply hf, Psi_apply (Lin_sh hf s), act_apply, Q_zero, zero_mul, zero_mul, add_zero]
  have hR : (0 : ℝ) < Real.exp s := Real.exp_pos s
  set g : ℂ → ℝ := fun z => fz γ f z * pushT s 0 φ z with hg
  have hcv := Measure.integral_comp_smul_of_nonneg (volume : Measure ℂ) g (Real.exp s) (hR := hR.le)
  rw [Complex.finrank_real_complex] at hcv
  have hpt : ∀ v : ℂ, g (Real.exp s • v) = (Real.exp s ^ 2)⁻¹ * (fz γ f (Real.exp s • v) * φ v) := by
    intro v
    have h1 : sim (-s) (-((Real.exp (-s) : ℂ) * 0)) (Real.exp s • v) = v := by
      unfold sim
      rw [mul_zero, neg_zero, add_zero, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]
    have h2 : pushT s 0 φ (Real.exp s • v) = (Real.exp s ^ 2)⁻¹ * φ v := by
      show (Real.exp s ^ 2)⁻¹ * φ (sim (-s) (-((Real.exp (-s) : ℂ) * 0)) (Real.exp s • v)) = _
      rw [h1]
    simp only [hg, h2]
    ring
  simp_rw [hpt] at hcv
  rw [integral_const_mul, smul_eq_mul] at hcv
  have hcv' : ∫ z, g z = ∫ v, fz γ f (Real.exp s • v) * φ v :=
    (mul_left_cancel₀ (inv_ne_zero (pow_ne_zero 2 hR.ne')) hcv).symm
  have hae : ∀ᵐ v : ℂ, fz γ f (Real.exp s • v) * φ v = fz γ (sh f s) v * φ v - Q γ * s * φ v := by
    filter_upwards [Measure.ae_ne (volume : Measure ℂ) 0] with v hv
    have hlog : Real.log ‖Real.exp s • v‖ = s + Real.log ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg hR.le, Real.log_mul hR.ne' (norm_ne_zero_iff.2 hv), Real.log_exp]
    unfold fz
    rw [hlog]
    show (f (s + Real.log ‖v‖) - _) * _ = (f (s + Real.log ‖v‖) - _) * _ - _
    ring
  have hi : Integrable fun v => fz γ (sh f s) v * φ v := by
    have := (li_fz (γ := γ) (Lin_sh hf s)).integrable_smul_right_of_hasCompactSupport
      φ.contDiff.continuous φ.hasCompactSupport
    simpa only [smul_eq_mul] using this
  have hφi : Integrable (φ : ℂ → ℝ) := φ.contDiff.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  rw [hcv', integral_congr_ae hae, integral_sub hi (hφi.const_mul _), integral_const_mul]
  ring

lemma frame_Psi {γ : ℝ} {p : C(ℝ, ℝ) × PlaneField} (hp : p ∈ B) :
    (frameTime γ (Psi γ p), frameField γ (Psi γ p)) = G γ p := by
  have hr := radialPart_Psi (γ := γ) hp
  have hT : S' γ p = firstTime p.1 0 := by
    have hg : MoT.Pf.S17_N17_5f.Good γ (Psi γ p) p.1 :=
      ⟨fun φ hφ _ => Psi_radial hp φ hφ, hp.1.zeros.1, hp.1.zeros.2⟩
    exact MoT.Pf.S17_N17_5f.T_eq hg
  have hF : frameTime γ (Psi γ p) = S' γ p := by
    unfold frameTime
    rw [hr, hT]
  refine Prod.ext hF ?_
  show chg γ ⊤ (fun z => (Real.exp (frameTime γ (Psi γ p)) : ℂ) * z) (Psi γ p) = _
  have hsim : (fun z => (Real.exp (frameTime γ (Psi γ p)) : ℂ) * z) = sim (S' γ p) 0 := by
    funext z; rw [hF]; simp [sim]
  rw [hsim]
  exact act_Psi (γ := γ) hp.1.1 p.2 (S' γ p)

/-! ## The sample -/

/-- The radial process at `(c, B)`. -/
def Xm (d : ℝ) (p : ℝ × TwoSided) : C(ℝ, ℝ) := ⟨W d (proj p), MoT.Pf.S17_N17_5d.continuous_W d (proj p)⟩

lemma measurable_proj : Measurable proj := MoT.Pf.S17_N17_5e.measurePreserving_proj.measurable

lemma measurable_Xm (d : ℝ) : Measurable (Xm d) := by
  refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
  exact (MoT.Pf.S17_N17_5d.measurable_W d x).comp measurable_proj

lemma ae_Xm {d : ℝ} (hd : 0 < d) : ∀ᵐ p ∂(volume : Measure ℝ).prod twoSided,
    Good (Xm d p) ∧ startPath d p = Xm d p ∧ (fun x => twoBM 1 p.2 x) = fun x => MoT.Pf.S17_N17_5a.beta (proj p).2 x := by
  have h1 := MoT.Pf.S17_N17_5e.measurePreserving_proj.quasiMeasurePreserving.ae (MoT.Pf.S17_N17_5d.ae_Gd_mu hd)
  have h1' := MoT.Pf.S17_N17_5e.measurePreserving_proj.quasiMeasurePreserving.ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := MoT.Pf.S17_N17_5a.two)).ae
      MoT.Pf.S17_N17_5a.ae_good)
  filter_upwards [h1, h1'] with p hG hG'
  have hb1 : p.2.1 0 = 0 := hG'.1
  have hb2 : p.2.2.1 0 0 = 0 := hG'.2.1
  have hsp : startPath d p = W d (proj p) := MoT.Pf.S17_N17_5e.sp_eq hb1 hb2
  have hbeta : (fun x => twoBM 1 p.2 x) = fun x => MoT.Pf.S17_N17_5a.beta (proj p).2 x := by
    funext x
    have := congrFun hsp x
    unfold startPath W at this
    exact add_right_cancel (add_right_cancel this)
  refine ⟨⟨?_, ?_, ?_⟩, hsp, hbeta⟩
  · have half : ∀ q : HalfPath, Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * q t) atTop (𝓝 0) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ≥0, |q t| ≤ C * (1 + t) := by
      intro q hq
      have h2 : ∀ᶠ t : ℝ≥0 in atTop, |(t : ℝ)⁻¹ * q t| ≤ 1 := by
        filter_upwards [hq (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)] with t ht
        simpa using ht
      obtain ⟨T, hT⟩ := eventually_atTop.1 (h2.and (eventually_gt_atTop 0))
      obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).exists_bound_of_continuousOn
        q.continuous.continuousOn
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le⟩)
      refine ⟨M + 1, by linarith, fun t => ?_⟩
      have ht0 : (0 : ℝ) ≤ t := t.coe_nonneg
      rcases le_total t T with h | h
      · have := hM t ⟨zero_le, h⟩
        rw [Real.norm_eq_abs] at this
        nlinarith
      · obtain ⟨h3, h4⟩ := hT t h
        have h5 : (0 : ℝ) < t := by exact_mod_cast h4
        rw [abs_mul, abs_inv, abs_of_pos h5, inv_mul_le_iff₀ h5, mul_one] at h3
        nlinarith
    obtain ⟨C1, hC1, k1⟩ := half _ hG'.2.2.1
    obtain ⟨C2, hC2, k2⟩ := half _ hG'.2.2.2
    obtain ⟨n, hn⟩ := exists_nat_ge (C1 + C2 + d + |p.1|)
    refine ⟨n, fun x => le_trans ?_ (mul_le_mul_of_nonneg_right hn (by positivity))⟩
    have e : Xm d p x = MoT.Pf.S17_N17_5a.beta (proj p).2 x + d * x + p.1 := rfl
    have a1 : (x.toNNReal : ℝ) ≤ |x| := by
      rw [Real.coe_toNNReal']; exact max_le (le_abs_self x) (abs_nonneg x)
    have a2 : ((-x).toNNReal : ℝ) ≤ |x| := by
      rw [Real.coe_toNNReal']; exact max_le (neg_le_abs x) (abs_nonneg x)
    have b1 := (k1 x.toNNReal).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a1) hC1)
    have b2 := (k2 (-x).toNNReal).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl a2) hC2)
    have b3 : |d * x| = d * |x| := by rw [abs_mul, abs_of_pos hd]
    rw [e]
    unfold MoT.Pf.S17_N17_5a.beta
    have t1 := abs_add_le ((proj p).2.1 x.toNNReal + (proj p).2.2 (-x).toNNReal + d * x) p.1
    have t2 := abs_add_le ((proj p).2.1 x.toNNReal + (proj p).2.2 (-x).toNNReal) (d * x)
    have t3 := abs_add_le ((proj p).2.1 x.toNNReal) ((proj p).2.2 (-x).toNNReal)
    nlinarith [abs_nonneg x, abs_nonneg p.1, mul_nonneg (abs_nonneg p.1) (abs_nonneg x), mul_nonneg hd.le (abs_nonneg x)]
  · have h3 := (MoT.Pf.S17_N17_5d.W_atBot hG).eventually (eventually_le_atBot (-1))
    obtain ⟨a, ha⟩ := eventually_atBot.1 h3
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact ⟨n, fun x hx => ha x (by linarith)⟩
  · have h3 := (MoT.Pf.S17_N17_5d.W_atTop hG).eventually (eventually_ge_atTop 1)
    obtain ⟨a, ha⟩ := eventually_atTop.1 h3
    obtain ⟨n, hn⟩ := exists_nat_ge a
    exact ⟨n, fun x hx => ha x (hn.trans hx)⟩

/-! ## The theorem -/

lemma d_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : coneDrift γ (4 - γ ^ 2) = Q γ - γ ∧ 0 < Q γ - γ := by
  have h0 : γ ≠ 0 := hγ.1.ne'
  have h1 : coneDrift γ (4 - γ ^ 2) = Q γ - γ := by
    unfold coneDrift Q QuantumZipper.Qc
    field_simp
    ring
  refine ⟨h1, h1 ▸ ?_⟩
  unfold coneDrift
  have : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  exact div_pos (by linarith) (by linarith [hγ.1])

/-- The pair of the radial process and the lateral field, at a sample. -/
def Vm (d : ℝ) (w : (ℝ × TwoSided) × PlaneField) : C(ℝ, ℝ) × PlaneField := (Xm d w.1, w.2)

lemma measurable_Vm (d : ℝ) : Measurable (Vm d) := ((measurable_Xm d).comp measurable_fst).prodMk measurable_snd

lemma ae_Vm {d : ℝ} (hd : 0 < d) :
    ∀ᵐ w ∂((volume : Measure ℝ).prod twoSided).prod (gaussField ⊤ latC), Vm d w ∈ B := by
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).prod twoSided)
    (ν := gaussField ⊤ latC)).ae (ae_Xm hd)
  have h2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ).prod twoSided)
    (ν := gaussField ⊤ latC)).ae MoT.Pf.S17_N17_5g.ae_all
  filter_upwards [h1, h2] with w a b
  exact ⟨a.1, b⟩

lemma lebesgueStart_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : lebesgueStart γ =
    ((((volume : Measure ℝ).prod twoSided).prod (gaussField ⊤ latC)).map (Vm (Q γ - γ))).map (Psi γ) := by
  set d := Q γ - γ with hdd
  have hd : 0 < d := (d_eq hγ).2
  set R : TwoSided × PlaneField → PlaneField := fun p => p.2 + regular ⊤ fun z => twoBM 1 p.1 (Real.log ‖z‖) with hR
  set R' : TwoSided × PlaneField → PlaneField := fun p => Psi 0 (Xm 0 (0, p.1), p.2) with hR'
  set A : PlaneField → PlaneField := fun g => g + regular ⊤ fun z => -γ * Real.log ‖z‖ with hA
  have hR'm : Measurable R' := by
    have : Measurable fun p : TwoSided × PlaneField => Xm 0 (0, p.1) :=
      (measurable_Xm 0).comp (measurable_const.prodMk measurable_fst)
    exact (measurable_Psi 0).comp (this.prodMk measurable_snd)
  have hAm : Measurable A := IGBlueprint.Lib.N25_2.measurable_add_fld _
  have hgood : ∀ᵐ b ∂twoSided, Lin (Xm 0 (0, b)) ∧ (fun x => twoBM 1 b x) = Xm 0 (0, b) := by
    have h1 : ∀ᵐ w ∂wiener, w 0 = 0 ∧ Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ * w t) atTop (𝓝 0) :=
      MoT.Pf.S17_N17_5a.lev_wiener_eq ▸ (MoT.Pf.S17_N17_5a.lev_wiener_eq ▸ MoT.Pf.S17_N17_5a.ae_good_half)
    have h2 := ae_Xm (d := 1) one_pos
    have h3 : ∀ᵐ b ∂twoSided, ∀ᵐ c : ℝ, Good (Xm 1 (c, b)) ∧ startPath 1 (c, b) = Xm 1 (c, b) ∧
        (fun x => twoBM 1 b x) = fun x => MoT.Pf.S17_N17_5a.beta (proj (c, b)).2 x :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := twoSided)
        (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h2)
    filter_upwards [h3] with b hb
    obtain ⟨c, hc⟩ := hb.exists
    have e : (Xm 0 (0, b) : ℝ → ℝ) = fun x => MoT.Pf.S17_N17_5a.beta (proj (c, b)).2 x := by
      funext x
      show MoT.Pf.S17_N17_5a.beta (proj (0, b)).2 x + 0 * x + 0 = _
      rw [zero_mul, add_zero, add_zero]
      rfl
    refine ⟨?_, by rw [e]; exact hc.2.2⟩
    obtain ⟨n, hn⟩ := hc.1.1
    obtain ⟨m, hm⟩ := exists_nat_ge ((n : ℝ) + 1 + |c|)
    refine ⟨m, fun x => le_trans ?_ (mul_le_mul_of_nonneg_right hm (by positivity))⟩
    have e1 : Xm 0 (0, b) x = Xm 1 (c, b) x - x - c := by
      rw [congrFun e x]
      show _ = MoT.Pf.S17_N17_5a.beta (proj (c, b)).2 x + 1 * x + c - x - c
      ring
    rw [e1]
    have t1 := abs_sub (Xm 1 (c, b) x - x) c
    have t2 := abs_sub (Xm 1 (c, b) x) x
    have := hn x
    nlinarith [abs_nonneg x, abs_nonneg c, mul_nonneg (abs_nonneg c) (abs_nonneg x)]
  have haeR : R =ᵐ[fieldSample ⊤ latC] R' := by
    have := (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField ⊤ latC)).ae hgood
    filter_upwards [this] with p hp
    simp only [hR, hR', Psi, if_pos hp.1]
    congr 1
    congr 1
    funext z
    rw [fz, Q_zero, zero_mul, sub_zero]
    exact congrFun hp.2 _
  have hmodel : modelC γ = (fieldSample ⊤ latC).map (A ∘ R') := by
    have h1 : (fieldSample ⊤ latC).map R = gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ) :=
      anc_3_text_radial.2.2
    show (gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ)).map A = _
    rw [← h1, Measure.map_congr haeR, Measure.map_map hAm hR'm]
  set sf : ℝ × PlaneField → PlaneField := fun p => shift p.2 p.1 with hsf
  have hsfm : Measurable sf := by
    refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
    have h : ∀ p : ℝ × PlaneField, sf p φ = p.2 φ + p.1 * ∫ z, φ z := by
      intro p
      show p.2 φ + regular ⊤ (fun _ => p.1) φ = _
      rw [IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const _) φ, integral_const_mul]
    simp_rw [h]
    exact ((LQGMetric.measurable_distOn_apply φ).comp measurable_snd).add (measurable_fst.mul_const _)
  set F : TwoSided × PlaneField → PlaneField := A ∘ R' with hF
  have hFm : Measurable F := hAm.comp hR'm
  have h2 : (volume : Measure ℝ).prod (modelC γ) =
      ((volume : Measure ℝ).prod (fieldSample ⊤ latC)).map (Prod.map id F) := by
    have : IsProbabilityMeasure (fieldSample ⊤ latC) := by unfold fieldSample; infer_instance
    rw [hmodel, ← Measure.map_prod_map _ _ measurable_id hFm, Measure.map_id]
  have h3 : (volume : Measure ℝ).prod (fieldSample ⊤ latC) =
      (((volume : Measure ℝ).prod twoSided).prod (gaussField ⊤ latC)).map MeasurableEquiv.prodAssoc :=
    (measurePreserving_prodAssoc (volume : Measure ℝ) twoSided (gaussField ⊤ latC)).map_eq.symm
  have hcm : Measurable (Prod.map id F : ℝ × (TwoSided × PlaneField) → ℝ × PlaneField) := measurable_id.prodMap hFm
  unfold lebesgueStart
  rw [h2, h3, Measure.map_map hsfm hcm, Measure.map_map (hsfm.comp hcm) MeasurableEquiv.prodAssoc.measurable,
    Measure.map_map (measurable_Psi γ) (measurable_Vm d)]
  refine Measure.map_congr ?_
  have k1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).prod twoSided)
    (ν := gaussField ⊤ latC)).ae (ae_Xm hd)
  have k2 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).prod twoSided)
    (ν := gaussField ⊤ latC)).ae
    ((Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := twoSided)).ae hgood)
  filter_upwards [k1, k2] with w a b
  obtain ⟨⟨c, β⟩, Y⟩ := w
  show shift (A (R' (β, Y))) c = Psi γ (Xm d (c, β), Y)
  refine DFunLike.ext _ _ fun φ => ?_
  have hb : Lin (Xm 0 (0, β)) := b.1
  have ha : Lin (Xm d (c, β)) := a.1.1
  have hφc : Continuous (φ : ℂ → ℝ) := φ.contDiff.continuous
  have hlog : LocallyIntegrable (fun z : ℂ => -γ * Real.log ‖z‖) :=
    QuantumZipper.K3.locallyIntegrable_log_norm.smul (-γ)
  show Psi 0 (Xm 0 (0, β), Y) φ + regular ⊤ (fun z => -γ * Real.log ‖z‖) φ + regular ⊤ (fun _ => c) φ =
    Psi γ (Xm d (c, β), Y) φ
  rw [Psi_apply hb, Psi_apply ha, IGBlueprint.Lib.N25_2.regular_apply (hlog.locallyIntegrableOn _) φ,
    IGBlueprint.Lib.N25_2.regular_apply (locallyIntegrableOn_const _) φ]
  have int : ∀ g : ℂ → ℝ, LocallyIntegrable g → Integrable fun z => g z * φ z := by
    intro g hg
    have := hg.integrable_smul_right_of_hasCompactSupport hφc φ.hasCompactSupport
    simpa only [smul_eq_mul] using this
  have i1 := int _ (li_fz (γ := 0) hb)
  have i2 := int _ hlog
  have i3 := int _ (locallyIntegrable_const (μ := (volume : Measure ℂ)) c)
  rw [add_assoc, add_assoc, ← add_assoc (∫ z, fz 0 (Xm 0 (0, β)) z * φ z), ← integral_add i1 i2]
  have i12 : Integrable fun z => fz 0 (Xm 0 (0, β)) z * φ z + -γ * Real.log ‖z‖ * φ z := i1.add i2
  rw [← integral_add i12 i3]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have e : Xm d (c, β) (Real.log ‖z‖) = Xm 0 (0, β) (Real.log ‖z‖) + d * Real.log ‖z‖ + c := by
    show MoT.Pf.S17_N17_5a.beta (proj (c, β)).2 _ + d * _ + c =
      MoT.Pf.S17_N17_5a.beta (proj (0, β)).2 _ + 0 * _ + 0 + d * _ + c
    rw [zero_mul, add_zero, add_zero]
    rfl
  simp only [fz, Q_zero, zero_mul, sub_zero]
  rw [e, hdd]
  ring

attribute [local irreducible] Psi MoT.Pf.S17_N17_5f.act MoT.Pf.S17_N17_5f.T in
/-- N17.5 for the field. -/
theorem n17_5 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    (∀ᵐ h ∂lebesgueStart γ, (∀ φ : PlaneTest, (∀ z, φ z = φ (‖z‖ : ℂ)) →
          h φ = ∫ z, (radialPart γ h (Real.log ‖z‖) - Q γ * Real.log ‖z‖) * φ z) ∧
        {x | radialPart γ h x = 0}.Nonempty ∧ BddBelow {x | radialPart γ h x = 0}) ∧
      (lebesgueStart γ).map (fun h => (frameTime γ h, frameField γ h)) =
        (ENNReal.ofReal (Q γ - γ) • (volume : Measure ℝ)).prod (coneField γ (4 - γ ^ 2)) := by
  obtain ⟨hcd, hd⟩ := d_eq hγ
  set d := Q γ - γ with hdd
  set ρ := (((volume : Measure ℝ).prod twoSided).prod (gaussField ⊤ latC)) with hρ
  set ν := ρ.map (Vm d) with hν
  have hstart : lebesgueStart γ = ν.map (Psi γ) := lebesgueStart_eq hγ
  have hνB : ∀ᵐ p ∂ν, p ∈ B := (ae_map_iff (measurable_Vm d).aemeasurable measurableSet_B).2 (ae_Vm hd)
  have hM : MeasurableSet (Psi γ '' B) :=
    MeasurableSet.image_of_measurable_injOn measurableSet_B (measurable_Psi γ) (injOn_Psi γ)
  set e : B → PlaneField := B.restrict (Psi γ) with he
  have hemb : MeasurableEmbedding e := by
    refine ⟨fun a b h => Subtype.ext (injOn_Psi γ a.2 b.2 h), (measurable_Psi γ).comp measurable_subtype_coe, ?_⟩
    intro s hs
    have : e '' s = Psi γ '' (Subtype.val '' s) := by
      rw [image_image]; rfl
    rw [this]
    refine MeasurableSet.image_of_measurable_injOn (MeasurableSet.subtype_image measurableSet_B hs)
      (measurable_Psi γ) ?_
    refine (injOn_Psi γ).mono ?_
    rintro _ ⟨a, -, rfl⟩
    exact a.2
  set κ : Measure B := ν.comap Subtype.val with hκ
  have hκν : κ.map Subtype.val = ν := by
    rw [hκ, map_comap_subtype_coe measurableSet_B, Measure.restrict_eq_self_of_ae_mem hνB]
  have hstart' : lebesgueStart γ = κ.map e := by
    rw [hstart, ← hκν, Measure.map_map (measurable_Psi γ) measurable_subtype_coe]
    rfl
  constructor
  · have h1 : ∀ᵐ h ∂lebesgueStart γ, h ∈ Psi γ '' B := by
      rw [hstart]
      refine (ae_map_iff (measurable_Psi γ).aemeasurable hM).2 ?_
      filter_upwards [hνB] with p hp
      exact ⟨p, hp, rfl⟩
    filter_upwards [h1] with h hh
    obtain ⟨p, hp, rfl⟩ := hh
    rw [radialPart_Psi hp]
    exact ⟨fun φ hφ => Psi_radial hp φ hφ, hp.1.zeros⟩
  set F : PlaneField → ℝ × PlaneField := fun h => (frameTime γ h, frameField γ h) with hF
  have hFe : F ∘ e = G γ ∘ Subtype.val := by
    funext a
    exact frame_Psi a.2
  have hFm : AEMeasurable F (κ.map e) := by
    rw [hemb.aemeasurable_map_iff, hFe]
    exact ((measurable_G γ).comp measurable_subtype_coe).aemeasurable
  have h2 : (lebesgueStart γ).map F = ν.map (G γ) := by
    rw [hstart', AEMeasurable.map_map_of_aemeasurable hFm hemb.measurable.aemeasurable, hFe,
      ← Measure.map_map (measurable_G γ) measurable_subtype_coe, hκν]
  rw [h2]
  -- the path, seen from its first zero, and the lateral field turned with it
  set Z : ℝ × TwoSided → ℝ × C(ℝ, ℝ) := fun p => (MoT.Pf.S17_N17_5f.T γ (Psi γ (Xm d p, 0)),
    sh (Xm d p) (MoT.Pf.S17_N17_5f.T γ (Psi γ (Xm d p, 0)))) with hZ
  have hZ1 : Measurable fun p : ℝ × TwoSided => MoT.Pf.S17_N17_5f.T γ (Psi γ (Xm d p, 0)) :=
    (MoT.Pf.S17_N17_5f.measurable_T γ).comp ((measurable_Psi γ).comp ((measurable_Xm d).prodMk measurable_const))
  have hZm : Measurable Z := hZ1.prodMk
    (Measurable.comp (g := fun q : C(ℝ, ℝ) × ℝ => sh q.1 q.2) measurable_sh ((measurable_Xm d).prodMk hZ1))
  have h0L : (0 : PlaneField) ∈ Lat0 := fun φ _ => rfl
  have hT : ∀ (p : ℝ × TwoSided) (Y : PlaneField), Good (Xm d p) → Y ∈ Lat0 →
      S' γ (Xm d p, Y) = firstTime (Xm d p) 0 := by
    intro p Y hg hY
    have hp : (Xm d p, Y) ∈ B := ⟨hg, hY⟩
    exact MoT.Pf.S17_N17_5f.T_eq (f := Xm d p)
      ⟨fun φ hφ _ => Psi_radial hp φ hφ, hg.zeros.1, hg.zeros.2⟩
  set μ1 : Measure ℝ := ENNReal.ofReal d • (volume : Measure ℝ) with hμ1
  set ν1 : Measure C(ℝ, ℝ) := twoSided.map fun b => toR (firstHit 1 d b) with hν1
  have hZlaw : ((volume : Measure ℝ).prod twoSided).map Z = μ1.prod ν1 := by
    rw [← (n17_5_path hd).2]
    refine Measure.map_congr ?_
    filter_upwards [ae_Xm hd] with p hp
    have h1 : MoT.Pf.S17_N17_5f.T γ (Psi γ (Xm d p, 0)) = firstTime (startPath d p) 0 := by
      rw [hp.2.1]; exact hT p 0 hp.1 h0L
    refine Prod.ext h1 ?_
    show sh (Xm d p) _ = toR fun x => startPath d p (firstTime (startPath d p) 0 + x)
    rw [h1, hp.2.1]
    exact (MoT.Pf.S17_N17_5e.toR_coe (sh (Xm d p) (firstTime (Xm d p) 0))).symm
  have hZmp : MeasurePreserving Z ((volume : Measure ℝ).prod twoSided) (μ1.prod ν1) := ⟨hZm, hZlaw⟩
  set g : ℝ × TwoSided → PlaneField → PlaneField := fun p Y => act 0 (Z p).1 0 Y with hg
  have hgm : Measurable (Function.uncurry g) := by
    have hm : Measurable fun q : (ℝ × TwoSided) × PlaneField => (((Z q.1).1, (0 : ℂ)), q.2) :=
      ((hZ1.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    exact Measurable.comp (g := fun q : (ℝ × ℂ) × PlaneField => act 0 q.1.1 q.1.2 q.2)
      (f := fun q : (ℝ × TwoSided) × PlaneField => (((Z q.1).1, (0 : ℂ)), q.2)) (measurable_act 0) hm
  have hlat : ∀ s : ℝ, (gaussField ⊤ latC).map (act 0 s 0) = gaussField ⊤ latC := by
    intro s
    have h1 := (anc_3_text_symm.2.2.2.1 (Real.exp s : ℂ) (MoT.Pf.S17_N17_5f.exp_ne s)).2
    have h3 : act 0 s 0 = S03F1.comp ⊤ (mulChart (Real.exp s : ℂ)) := by
      funext Y
      have hs : sim s 0 = mulChart (Real.exp s : ℂ) := by funext z; simp [sim, mulChart]
      have hc : corr 0 (sim s 0) = fun _ => 0 := by funext z; simp [corr, Q_zero]
      unfold act chg S03F1.comp
      rw [hc, hs]
    rw [h3]; exact h1
  have hskew := hZmp.skew_product (μc := gaussField ⊤ latC) (μd := gaussField ⊤ latC) hgm
    (ae_of_all _ fun p => hlat (Z p).1)
  set H : (ℝ × C(ℝ, ℝ)) × PlaneField → ℝ × PlaneField := fun q => (q.1.1, Psi γ (q.1.2, q.2)) with hH
  have hHm : Measurable H := (measurable_fst.comp measurable_fst).prodMk
    ((measurable_Psi γ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have h3 : ν.map (G γ) = ((μ1.prod ν1).prod (gaussField ⊤ latC)).map H := by
    rw [hν, Measure.map_map (measurable_G γ) (measurable_Vm d), ← hskew.map_eq, Measure.map_map hHm hskew.measurable]
    refine Measure.map_congr ?_
    have k1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ).prod twoSided)
      (ν := gaussField ⊤ latC)).ae (ae_Xm hd)
    filter_upwards [k1, ae_Vm hd] with w a b
    have e1 : S' γ (Vm d w) = (Z w.1).1 := by
      show S' γ (Xm d w.1, w.2) = MoT.Pf.S17_N17_5f.T γ (Psi γ (Xm d w.1, 0))
      rw [hT w.1 w.2 a.1 b.2]
      exact (hT w.1 0 a.1 h0L).symm
    show (S' γ (Vm d w), Psi γ (sh (Vm d w).1 (S' γ (Vm d w)), act 0 (S' γ (Vm d w)) 0 (Vm d w).2)) =
      ((Z w.1).1, Psi γ ((Z w.1).2, act 0 (Z w.1).1 0 w.2))
    rw [e1]
    rfl
  rw [h3]
  -- the chart law
  have hfm : AEMeasurable (fun b => toR (firstHit 1 d b)) twoSided :=
    ((MoT.Pf.S17_N17_5e.measurable_glue.comp
      (((MoT.Pf.S17_N17_5b.measurable_driftP d).comp measurable_fst).prodMk
        ((MoT.Pf.S17_N17_5e.measurable_condP d).comp (measurable_fst.comp measurable_snd)))).aemeasurable).congr
      (MoT.Pf.S17_N17_5e.ae_firstHit d).symm
  have hν1ne : IsProbabilityMeasure ν1 := (Measure.isProbabilityMeasure_map_iff hfm).2 inferInstance
  have hgood1 : ∀ᵐ f ∂ν1, Good f := by
    have h1 : ∀ᵐ q ∂μ1.prod ν1, Good q.2 := by
      rw [← hZlaw]
      refine (ae_map_iff hZm.aemeasurable (measurableSet_Good.preimage measurable_snd)).2 ?_
      filter_upwards [ae_Xm hd] with p hp
      exact Good_sh hp.1 _
    have hμ1ne : NeZero μ1 := ⟨by
      intro h
      have : μ1 univ = 0 := by rw [h]; rfl
      rw [hμ1, Measure.smul_apply, Real.volume_univ, smul_eq_mul, ENNReal.mul_top (ENNReal.ofReal_pos.2 hd).ne'] at this
      exact ENNReal.top_ne_zero this⟩
    obtain ⟨s, hs⟩ := (Measure.ae_ae_of_ae_prod h1).exists
    exact hs
  have hcone : (ν1.prod (gaussField ⊤ latC)).map (Psi γ) = coneField γ (4 - γ ^ 2) := by
    set fm := hfm.mk _ with hfmd
    have h1 : ν1 = twoSided.map fm := Measure.map_congr hfm.ae_eq_mk
    have h2 : ν1.prod (gaussField ⊤ latC) = (twoSided.prod (gaussField ⊤ latC)).map (Prod.map fm id) := by
      rw [h1, ← Measure.map_prod_map _ _ hfm.measurable_mk measurable_id, Measure.map_id]
    have hcm : Measurable (Prod.map fm id : TwoSided × PlaneField → C(ℝ, ℝ) × PlaneField) :=
      hfm.measurable_mk.prodMap measurable_id
    rw [h2, Measure.map_map (measurable_Psi γ) hcm]
    unfold coneField fieldSample
    refine Measure.map_congr ?_
    have k1 : ∀ᵐ b ∂twoSided, Good (toR (firstHit 1 d b)) :=
      ae_of_ae_map hfm hgood1
    have k2 := (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := gaussField ⊤ latC)).ae
      (k1.and hfm.ae_eq_mk)
    filter_upwards [k2] with q hq
    show Psi γ (fm q.1, q.2) = radField γ (firstHit 1 (coneDrift γ (4 - γ ^ 2)) q.1) q.2
    have hq2 : toR (firstHit 1 d q.1) = fm q.1 := hq.2
    rw [← hq2, hcd]
    have hcont : Continuous (firstHit 1 d q.1) := by
      by_contra hc
      have h0 : toR (firstHit 1 d q.1) = 0 := dif_neg hc
      obtain ⟨-, ⟨n, hn⟩, -⟩ := hq.1
      have := hn (-n) le_rfl
      rw [h0] at this
      have h4 : (0 : ℝ) ≤ -1 := this
      linarith
    have h5 : (toR (firstHit 1 d q.1) : ℝ → ℝ) = firstHit 1 d q.1 := by
      unfold toR
      rw [dif_pos hcont]
      rfl
    rw [Psi_eq hq.1.1, h5]
  have hassoc := measurePreserving_prodAssoc μ1 ν1 (gaussField ⊤ latC)
  have h4 : H = Prod.map id (Psi γ) ∘ MeasurableEquiv.prodAssoc := rfl
  have h5 : Measurable (Prod.map id (Psi γ) : ℝ × (C(ℝ, ℝ) × PlaneField) → ℝ × PlaneField) :=
    measurable_id.prodMap (measurable_Psi γ)
  rw [h4, ← Measure.map_map h5 MeasurableEquiv.prodAssoc.measurable, hassoc.map_eq,
    ← Measure.map_prod_map _ _ measurable_id (measurable_Psi γ), Measure.map_id, hcone]

end MoT.Pf.S17_N17_5
