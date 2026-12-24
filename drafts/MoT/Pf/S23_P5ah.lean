import MoT.Pf.S23_P5aa
import MoT.Pf.S23_P5ag
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# 23.P5a: the law of a harmonic part against divergences, and the bound for its energies
-/

set_option autoImplicit false

namespace MoT.Pf.S23_P5a

open MeasureTheory ProbabilityTheory Filter Topology Metric Set TopologicalSpace InnerProductSpace
  Complex
open LQGMetric LQGMetric.MarkovGermVer QuantumZipper
open scoped Real NNReal ENNReal RealInnerProductSpace

/-! ## The law of the harmonic part against a divergence -/

lemma law_harm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {g G hz' hz : Ω → DistC} (hg : IsWholePlaneGFF g P) (V : Opens ℂ)
    (hZ : IsZeroBoundaryGFF V (fun ω => restrictTo V (hz ω)) P) (Gm : Measurable G)
    (zae : hz =ᵐ[P] hz') (hsum : ∀ ω (φ : TestC), g ω φ = G ω φ + hz' ω φ)
    (hind : IndepFun G hz' P) {G₁ G₂ : ℂ → ℝ}
    (h1 : ContDiff ℝ (⊤ : ℕ∞) G₁) (c1 : HasCompactSupport G₁)
    (h2 : ContDiff ℝ (⊤ : ℕ∞) G₂) (c2 : HasCompactSupport G₂)
    (supp : tsupport (negDiv G₁ G₂) ⊆ V) (hz'm : Measurable hz') :
    ∃ v : ℝ≥0, HasLaw (fun ω => G ω (divTest h1 c1 h2 c2).1) (gaussianReal 0 v) P ∧
      (v : ℝ) ≤ 2 * π * ∫ x, (G₁ x ^ 2 + G₂ x ^ 2) := by
  set ψ : TestC := (divTest h1 c1 h2 c2).1 with hψ
  have gG := hg.gaussian.hasGaussianLaw_eval (divTest h1 c1 h2 c2)
  have gm0 : AEMeasurable (fun ω => g ω ψ) P := gG.aemeasurable
  have c0 : ∫ ω, g ω ψ ∂P = 0 := hg.centered _
  have var := variance_negDiv_le h1 c1 h2 c2 hg
  rw [← hψ] at var
  have glaw : HasLaw (fun ω => g ω ψ)
      (gaussianReal 0 (Var[fun ω => g ω ψ; P]).toNNReal) P := by
    refine ⟨gm0, ?_⟩
    have G' : IsGaussian (P.map fun ω => g ω ψ) := gG.isGaussian_map
    rw [IsGaussian.eq_gaussianReal _ G', integral_map gm0 aestronglyMeasurable_id,
      variance_map aemeasurable_id gm0]
    simp only [id_eq, Function.id_comp]
    rw [c0]
  let φV : TestOn V := ⟨ψ, ψ.contDiff, ψ.hasCompactSupport, supp⟩
  have e : (TestFunction.monoCLM ℝ φV : TestC) = ψ := by
    refine DFunLike.ext _ _ fun x => ?_
    simp [TestFunction.monoCLM, φV]
    rfl
  have zz : ∀ ω, restrictTo V (hz ω) φV = hz ω ψ := by
    intro ω
    show hz ω (TestFunction.monoCLM ℝ φV) = hz ω ψ
    rw [e]
  have zg := hZ.process.gaussian.hasGaussianLaw_eval φV
  have zc := hZ.process.centered φV
  have zae' : (fun ω => restrictTo V (hz ω) φV) =ᵐ[P] fun ω => hz' ω ψ :=
    zae.mono fun ω h => by
      show restrictTo V (hz ω) φV = hz' ω ψ
      rw [zz, h]
  have zm : AEMeasurable (fun ω => restrictTo V (hz ω) φV) P := zg.aemeasurable
  have zlaw : HasLaw (fun ω => hz' ω ψ)
      (gaussianReal 0 (Var[fun ω => restrictTo V (hz ω) φV; P]).toNNReal) P := by
    refine HasLaw.congr (X := fun ω => restrictTo V (hz ω) φV) ⟨zm, ?_⟩ zae'.symm
    have Z' : IsGaussian (P.map fun ω => restrictTo V (hz ω) φV) := zg.isGaussian_map
    rw [IsGaussian.eq_gaussianReal _ Z', integral_map zm aestronglyMeasurable_id,
      variance_map aemeasurable_id zm]
    simp only [id_eq, Function.id_comp]
    rw [zc]
  have Xm : Measurable fun ω => G ω ψ := (GFFInv.measurable_pair ψ).comp Gm
  have Ym : Measurable fun ω => hz' ω ψ := (GFFInv.measurable_pair ψ).comp hz'm
  have ind : IndepFun (fun ω => G ω ψ) (fun ω => hz' ω ψ) P :=
    hind.comp (GFFInv.measurable_pair ψ) (GFFInv.measurable_pair ψ)
  have sumlaw : HasLaw ((fun ω => G ω ψ) + fun ω => hz' ω ψ)
      (gaussianReal 0 (Var[fun ω => g ω ψ; P]).toNNReal) P :=
    glaw.congr (Eventually.of_forall fun ω => (hsum ω ψ).symm)
  obtain ⟨le, law⟩ := hasLaw_sub_of_indep Xm.aemeasurable Ym.aemeasurable ind sumlaw zlaw
  refine ⟨_, law, ?_⟩
  refine le_trans (NNReal.coe_le_coe.2 (tsub_le_self)) ?_
  rw [Real.coe_toNNReal _ (variance_nonneg _ _)]
  exact var

/-! ## Three facts about functions on the disk -/

lemma lintegral_sq_of_hasLaw' {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {v : ℝ≥0} (h : HasLaw X (gaussianReal 0 v) P) :
    ∫⁻ x, ENNReal.ofReal (X x ^ 2) ∂P = ENNReal.ofReal v := by
  have m2 : MemLp X 2 P := by
    have := (memLp_id_gaussianReal (μ := 0) (v := v) 2)
    rw [← h.map_eq] at this
    exact this.comp_of_map h.aemeasurable
  have e0 : ∫ x, X x ∂P = 0 := by rw [h.integral_eq, integral_id_gaussianReal]
  have var : Var[X; P] = v := by rw [h.variance_eq, variance_id_gaussianReal]
  rw [variance_of_integral_eq_zero h.aemeasurable e0] at var
  rw [← ofReal_integral_eq_lintegral_ofReal m2.integrable_sq
    (Eventually.of_forall fun x => sq_nonneg _), var]

lemma sm_sum {α : Type*} (F : Finset α) (a : α → ℝ) (e : α → ℂ → ℝ)
    (he : ∀ i, Integrable (e i)) (x : ℂ) :
    sm (fun t => ∑ i ∈ F, a i * e i t) x = ∑ i ∈ F, a i * sm (e i) x := by
  obtain ⟨C, hC⟩ := contDiff_eta.continuous.bounded_above_of_compact_support hasCompactSupport_eta
  have int : ∀ i, Integrable fun t => e i t * eta (x - t) := fun i =>
    (he i).mul_bdd (contDiff_eta.continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t => hC _)
  unfold sm
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ fun i _ => (int i).const_mul (a i)]
  simp only [integral_const_mul]

/-- Smooth functions supported in separate disks: the squares add. -/
lemma integral_sq_sum_scl {m : ℕ} (c : Fin m → ℂ) {τ : ℝ} (τ0 : 0 < τ)
    (hdc : Pairwise fun i j => Disjoint (ball (c i) (6 * τ)) (ball (c j) (6 * τ)))
    (H : Fin m → ℂ → ℝ) (hH : ∀ j, Nice (H j)) :
    ∫ x, (∑ j, scl (c j) τ (H j) x) ^ 2 = ∑ j, ∫ y, H j y ^ 2 := by
  have mem : ∀ j x, scl (c j) τ (H j) x ≠ 0 → x ∈ ball (c j) (6 * τ) := by
    intro j x hx
    have := tsupport_scl (hH j) τ0 (subset_tsupport _ hx)
    exact closedBall_subset_ball (by linarith) this
  have dis : ∀ x i j, scl (c i) τ (H i) x ≠ 0 → scl (c j) τ (H j) x ≠ 0 → i = j := by
    intro x i j hi hj
    by_contra h
    exact disjoint_left.1 (hdc h) (mem i x hi) (mem j x hj)
  have int : ∀ j, Integrable fun x => scl (c j) τ (H j) x ^ 2 := by
    intro j
    refine Continuous.integrable_of_hasCompactSupport
      ((contDiff_scl (hH j)).continuous.pow 2) ?_
    exact (hasCompactSupport_scl (hH j) τ0).comp_left (g := fun y : ℝ => y ^ 2) (by simp)
  simp only [sq_sum_of_disjoint Finset.univ _ (dis _)]
  rw [integral_finsetSum _ fun j _ => int j]
  exact Finset.sum_congr rfl fun j _ => integral_scl_sq τ0 _

/-- The square integral of a finite combination of an orthonormal family on the disk. -/
lemma integral_sq_comb {ι : Type*}
    (b : ι → Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 5))) (hb : Orthonormal ℝ b)
    (F : Finset ι) (a : ι → ℝ) :
    ∫ t, (∑ i ∈ F, a i * (ball (0 : ℂ) 5).indicator (b i) t) ^ 2 = ∑ i ∈ F, a i ^ 2 := by
  classical
  have mem : ∀ i, MemLp (b i) 2 (volume.restrict (ball (0 : ℂ) 5)) := fun i => Lp.memLp _
  have ind : (fun t => (∑ i ∈ F, a i * (ball (0 : ℂ) 5).indicator (b i) t) ^ 2) =
      (ball (0 : ℂ) 5).indicator fun t => (∑ i ∈ F, a i * b i t) ^ 2 := by
    funext t
    by_cases ht : t ∈ ball (0 : ℂ) 5
    · simp [indicator_of_mem ht]
    · simp [indicator_of_notMem ht]
  rw [ind, integral_indicator measurableSet_ball]
  have int : ∀ i k, Integrable (fun t => a i * a k * (b i t * b k t))
      (volume.restrict (ball (0 : ℂ) 5)) := fun i k =>
    ((mem i).integrable_mul (mem k)).const_mul _
  have ip : ∀ i k, ∫ t in ball (0 : ℂ) 5, b i t * b k t = if i = k then 1 else 0 := by
    intro i k
    rw [← orthonormal_iff_ite.1 hb i k, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun t => by
      simp [RCLike.inner_apply, mul_comm])
  have ex : ∀ t : ℂ, (∑ i ∈ F, a i * b i t) ^ 2 =
      ∑ i ∈ F, ∑ k ∈ F, a i * a k * (b i t * b k t) := by
    intro t
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp only [ex]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => int i k]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun k _ => int i k]
  simp only [integral_const_mul, ip, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq F i, ite_eq_left hi, sq]

/-! ## The energy bound -/

/-- The energies of the harmonic parts have exponential moments of the order of their number. -/
lemma energy_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m : ℕ} (c : Fin m → ℂ) {τ : ℝ} (τ0 : 0 < τ)
    (hdc : Pairwise fun i j => Disjoint (ball (c i) (6 * τ)) (ball (c j) (6 * τ)))
    (V : Opens ℂ) (ballV : ∀ j, ball (c j) (6 * τ) ⊆ V) (G : Ω → DistC) (Gm : Measurable G)
    (g0 : Ω → ℂ → ℝ) (M : Set Ω) (Mm : MeasurableSet M) (Mae : ∀ᵐ ω ∂P, ω ∈ M)
    (hg0 : ∀ ω ∈ M, HarmonicOnNhd (g0 ω) V)
    (pairV : ∀ ω ∈ M, ∀ ψ : TestC, tsupport (ψ : ℂ → ℝ) ⊆ V → G ω ψ = ∫ x, g0 ω x * ψ x)
    (law : ∀ (G₁ G₂ : ℂ → ℝ) (h1 : ContDiff ℝ (⊤ : ℕ∞) G₁) (c1 : HasCompactSupport G₁)
      (h2 : ContDiff ℝ (⊤ : ℕ∞) G₂) (c2 : HasCompactSupport G₂),
      tsupport (negDiv G₁ G₂) ⊆ V →
      ∃ v : ℝ≥0, HasLaw (fun ω => G ω (divTest h1 c1 h2 c2).1) (gaussianReal 0 v) P ∧
        (v : ℝ) ≤ 2 * π * ∫ x, (G₁ x ^ 2 + G₂ x ^ 2))
    {t : ℝ} (t0 : 0 ≤ t) (t4 : t ≤ 1 / 4) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j, (2 * π)⁻¹ *
        ∫ w in ball (0 : ℂ) 5, ‖fderiv ℝ (fun y => g0 ω (c j + τ * y)) w‖ ^ 2)) ∂P ≤
      ENNReal.ofReal (Real.exp (2 * (50 * π * (∫ y, eta y ^ 2) + 1) * t * m)) := by
  classical
  set C : ℝ := 50 * π * (∫ y, eta y ^ 2) + 1 with hC
  have eta2 : 0 ≤ ∫ y, eta y ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have π0 := Real.pi_pos
  set gj : Fin m → Ω → ℂ → ℝ := fun j ω y => g0 ω (c j + (τ : ℂ) * y) with hgj
  change ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j, (2 * π)⁻¹ *
    ∫ w in ball (0 : ℂ) 5, ‖fderiv ℝ (gj j ω) w‖ ^ 2)) ∂P ≤ _
  have inball : ∀ j (y : ℂ), ‖y‖ < 6 → c j + (τ : ℂ) * y ∈ ball (c j) (6 * τ) := by
    intro j y hy
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos τ0, mul_comm 6]
    exact mul_lt_mul_of_pos_left hy τ0
  have gjh : ∀ j, ∀ ω ∈ M, HarmonicOnNhd (gj j ω) (ball (0 : ℂ) 6) := by
    intro j ω hω y hy
    rw [mem_ball_zero_iff] at hy
    refine harmonicAt_affine (c j) (τ : ℂ) ?_
    filter_upwards [V.isOpen.mem_nhds (ballV j (inball j y hy))] with x hx using hg0 ω hω x hx
  -- the test functions of one disk
  have suppj : ∀ j (H₁ H₂ : ℂ → ℝ), Nice H₁ → Nice H₂ →
      tsupport (negDiv (scl (c j) τ H₁) (scl (c j) τ H₂)) ⊆ V := by
    intro j H₁ H₂ n1 n2
    refine (closure_minimal (fun x hx => ?_) isClosed_closedBall).trans
      ((closedBall_subset_ball (x := c j) (by linarith : 11 / 2 * τ < 6 * τ)).trans (ballV j))
    rw [mem_closedBall, dist_eq_norm]
    by_contra h
    refine hx ?_
    rw [negDiv_scl n1 n2, negDiv_eq_zero n1 n2, mul_zero]
    rw [norm_div_scale τ0, lt_div_iff₀ τ0]
    exact not_le.1 h
  let test : Fin m → (H₁ H₂ : ℂ → ℝ) → Nice H₁ → Nice H₂ → TestC := fun j H₁ H₂ n1 n2 =>
    (divTest (contDiff_scl (c := c j) (t := τ) n1) (hasCompactSupport_scl n1 τ0)
      (contDiff_scl (c := c j) (t := τ) n2) (hasCompactSupport_scl n2 τ0)).1
  have testcoe : ∀ j H₁ H₂ n1 n2, (test j H₁ H₂ n1 n2 : ℂ → ℝ) =
      negDiv (scl (c j) τ H₁) (scl (c j) τ H₂) := fun _ _ _ _ _ => rfl
  have pairj : ∀ ω ∈ M, ∀ j H₁ H₂ n1 n2,
      G ω (test j H₁ H₂ n1 n2) = ∫ y, gj j ω y * negDiv H₁ H₂ y := by
    intro ω hω j H₁ H₂ n1 n2
    rw [pairV ω hω _ (by rw [testcoe j H₁ H₂ n1 n2]; exact suppj j H₁ H₂ n1 n2),
      testcoe j H₁ H₂ n1 n2, integral_mul_negDiv_scl n1 n2 τ0]
  -- the basis of the disk
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℝ (Lp ℝ 2 (volume.restrict (ball (0 : ℂ) 5)))
  have : Countable s := by
    have sep : Pairwise fun i k => Disjoint (ball (b i) (1 / 2)) (ball (b k) (1 / 2)) := by
      intro i k hik
      refine ball_disjoint_ball ?_
      have h2 : dist (b i) (b k) ^ 2 = 2 := by
        rw [dist_eq_norm, norm_sub_sq_real, b.orthonormal.1, b.orthonormal.1,
          b.orthonormal.2 hik]
        norm_num
      nlinarith [dist_nonneg (x := b i) (y := b k)]
    have pd : (univ : Set s).PairwiseDisjoint fun i => ball (b i) (1 / 2) :=
      fun i _ k _ h => sep h
    exact countable_univ_iff.1 (pd.countable_of_isOpen (fun _ _ => isOpen_ball)
      (fun _ _ => nonempty_ball.2 (by norm_num)))
  set e : s → ℂ → ℝ := fun i => (ball (0 : ℂ) 5).indicator (b i) with he
  have out : ∀ i x, 5 ≤ ‖x‖ → e i x = 0 := by
    intro i x hx
    exact indicator_of_notMem (by rw [mem_ball_zero_iff, not_lt]; exact hx) _
  have disk : ∀ i, Disk5 (e i) := fun i =>
    ⟨(memLp_indicator_iff_restrict measurableSet_ball).2 (Lp.memLp _), out i⟩
  have disk0 : Disk5 (0 : ℂ → ℝ) := ⟨MemLp.zero, fun _ _ => rfl⟩
  set v : Fin 2 → Fin 2 → s → ℂ → ℝ := fun k k' i => if k = k' then e i else 0 with hv
  have dv : ∀ k k' i, Disk5 (v k k' i) := by
    intro k k' i
    simp only [hv]
    split
    · exact disk i
    · exact disk0
  set Ψ : Fin m → Fin 2 → s → TestC := fun j k i =>
    test j (sm (v k 0 i)) (sm (v k 1 i)) (nice_sm (dv k 0 i)) (nice_sm (dv k 1 i)) with hΨ
  set y : Fin m → Fin 2 → s → Ω → ℝ := fun j k i ω => (√(2 * π))⁻¹ * G ω (Ψ j k i) with hy
  have ym : ∀ j k i, Measurable (y j k i) := fun j k i =>
    ((GFFInv.measurable_pair _).comp Gm).const_mul _
  set dk : Fin 2 → ℂ := ![1, Complex.I] with hdk
  have dk1 : ∀ k, dk k = 1 ∨ dk k = Complex.I := by
    intro k
    fin_cases k
    · exact .inl rfl
    · exact .inr rfl
  have yval : ∀ ω ∈ M, ∀ j k i,
      y j k i ω = (√(2 * π))⁻¹ * ∫ w, dir (gj j ω) (dk k) w * e i w := by
    intro ω hω j k i
    have hgh := gjh j ω hω
    simp only [hy, hΨ]
    have pj := pairj ω hω j (sm (v k 0 i)) (sm (v k 1 i)) (nice_sm (dv k 0 i))
      (nice_sm (dv k 1 i))
    rw [show G ω (Ψ j k i) = _ from pj, ← pair_grad hgh (dv k 0 i) (dv k 1 i)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    fin_cases k <;> simp [hv, hdk]
  -- Parseval
  have memd : ∀ ω ∈ M, ∀ j k,
      MemLp (dir (gj j ω) (dk k)) 2 (volume.restrict (ball (0 : ℂ) 5)) := by
    intro ω hω j k
    have co : ContinuousOn (dir (gj j ω) (dk k)) (closedBall (0 : ℂ) 5) :=
      (continuousOn_dir (gjh j ω hω) (dk1 k)).mono (closedBall_subset_ball (by norm_num))
    have : IsFiniteMeasure (volume.restrict (ball (0 : ℂ) 5)) :=
      isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 5).exists_bound_of_continuousOn co
    refine MemLp.of_bound ((co.mono ball_subset_closedBall).aestronglyMeasurable
      measurableSet_ball) B ?_
    exact (ae_restrict_iff' measurableSet_ball).2
      (Eventually.of_forall fun w hw => hB w (ball_subset_closedBall hw))
  set E : Fin m → Ω → ℝ := fun j ω => (2 * π)⁻¹ *
    ∫ w in ball (0 : ℂ) 5, ‖fderiv ℝ (gj j ω) w‖ ^ 2 with hE
  have Esum : ∀ ω ∈ M, ∀ j,
      E j ω = ∑ k, (2 * π)⁻¹ * ∫ w in ball (0 : ℂ) 5, dir (gj j ω) (dk k) w ^ 2 := by
    intro ω hω j
    have i2 : ∀ k, Integrable (fun w => dir (gj j ω) (dk k) w ^ 2)
        (volume.restrict (ball (0 : ℂ) 5)) := fun k => (memd ω hω j k).integrable_sq
    rw [Fin.sum_univ_two, ← mul_add, ← integral_add (i2 0) (i2 1)]
    simp only [hE, norm_sq_functional]
    rfl
  have pars : ∀ ω ∈ M, ∀ j k, HasSum (fun i => y j k i ω ^ 2)
      ((2 * π)⁻¹ * ∫ w in ball (0 : ℂ) 5, dir (gj j ω) (dk k) w ^ 2) := by
    intro ω hω j k
    set f := (memd ω hω j k).toLp _ with hf
    have co := (memd ω hω j k).coeFn_toLp
    rw [← hf] at co
    have h1 : ∀ i, ⟪b i, f⟫ = ∫ w, dir (gj j ω) (dk k) w * e i w := by
      intro i
      have : (fun w => dir (gj j ω) (dk k) w * e i w) =
          (ball (0 : ℂ) 5).indicator fun w => dir (gj j ω) (dk k) w * b i w := by
        funext w
        by_cases hw : w ∈ ball (0 : ℂ) 5
        · simp [he, indicator_of_mem hw]
        · simp [he, indicator_of_notMem hw]
      rw [this, integral_indicator measurableSet_ball, L2.inner_def]
      refine integral_congr_ae (co.mono fun w h => ?_)
      simp [RCLike.inner_apply, h]
    have h2 : ⟪f, f⟫ = ∫ w in ball (0 : ℂ) 5, dir (gj j ω) (dk k) w ^ 2 := by
      rw [L2.inner_def]
      refine integral_congr_ae (co.mono fun w h => ?_)
      simp [h, sq]
    have s2 : (√(2 * π))⁻¹ ^ 2 = (2 * π)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
    have := (b.hasSum_inner_mul_inner f f).mul_left (2 * π)⁻¹
    rw [h2] at this
    have fe : (fun i => y j k i ω ^ 2) = fun i => (2 * π)⁻¹ * (⟪f, b i⟫ * ⟪b i, f⟫) := by
      funext i
      rw [yval ω hω, mul_pow, s2, ← h1, real_inner_comm (b i) f, sq (⟪b i, f⟫)]
    rw [fe]
    exact this
  -- finitely many basis functions
  set z : s → Ω → ℝ := fun i ω => ∑ j, ∑ k, y j k i ω ^ 2 with hz
  have z0 : ∀ i ω, 0 ≤ z i ω := fun i ω =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have zsum : ∀ ω ∈ M, HasSum (fun i => z i ω) (∑ j, E j ω) := by
    intro ω hω
    refine hasSum_sum fun j _ => ?_
    rw [Esum ω hω j]
    exact hasSum_sum fun k _ => pars ω hω j k
  -- the mean of one energy
  have mean : ∀ j, ∫⁻ ω, ENNReal.ofReal (E j ω) ∂P ≤
      ENNReal.ofReal (50 * π * ∫ y, eta y ^ 2) := by
    intro j
    have small : ∀ w : ball (0 : ℂ) 5, ‖(w : ℂ)‖ < 5 := fun w => mem_ball_zero_iff.1 w.2
    have ne : ∀ (k k' : Fin 2) (w : ball (0 : ℂ) 5),
        Nice (if k = k' then fun y => eta (y - w) else 0) := by
      intro k k' w
      split
      · exact nice_eta (small w)
      · exact nice_zero
    set Φ : Fin 2 → ball (0 : ℂ) 5 → TestC := fun k w =>
      test j (if k = 0 then fun y => eta (y - w) else 0) (if k = 1 then fun y => eta (y - w) else 0)
        (ne k 0 w) (ne k 1 w) with hΦ
    set X : Fin 2 → ball (0 : ℂ) 5 → Ω → ℝ := fun k w =>
      M.indicator fun ω => G ω (Φ k w) with hX
    have Xval : ∀ ω ∈ M, ∀ k (w : ball (0 : ℂ) 5), X k w ω = dir (gj j ω) (dk k) w := by
      intro ω hω k w
      simp only [hX, indicator_of_mem hω, hΦ]
      have pj := pairj ω hω j (if k = 0 then fun y => eta (y - w) else 0)
        (if k = 1 then fun y => eta (y - w) else 0) (ne k 0 w) (ne k 1 w)
      rw [show G ω (Φ k w) = _ from pj, dir_eq_pair (gjh j ω hω) (dk1 k) (small w), ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      fin_cases k <;> simp [negDiv, hdk]
    have Xm : ∀ k, StronglyMeasurable (Function.uncurry (X k)) := by
      intro k
      refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun ω => ?_)
        (fun w => (((GFFInv.measurable_pair _).comp Gm).indicator Mm).stronglyMeasurable)
      by_cases hω : ω ∈ M
      · have : (fun w : ball (0 : ℂ) 5 => X k w ω) =
            fun w : ball (0 : ℂ) 5 => dir (gj j ω) (dk k) (w : ℂ) :=
          funext fun w => Xval ω hω k w
        rw [this]
        exact ((continuousOn_dir (gjh j ω hω) (dk1 k)).mono
          (ball_subset_ball (by norm_num))).domRestrict
      · have : (fun w : ball (0 : ℂ) 5 => X k w ω) = fun _ => 0 :=
          funext fun w => indicator_of_notMem hω _
        rw [this]
        exact continuous_const
    have mom : ∀ k (w : ball (0 : ℂ) 5), ∫⁻ ω, ENNReal.ofReal (X k w ω ^ 2) ∂P ≤
        ENNReal.ofReal (2 * π * ∫ y, eta y ^ 2) := by
      intro k w
      obtain ⟨u, hu, ule⟩ := law _ _ (contDiff_scl (c := c j) (t := τ) (ne k 0 w))
        (hasCompactSupport_scl (ne k 0 w) τ0) (contDiff_scl (c := c j) (t := τ) (ne k 1 w))
        (hasCompactSupport_scl (ne k 1 w) τ0) (suppj j _ _ (ne k 0 w) (ne k 1 w))
      have : ∫⁻ ω, ENNReal.ofReal (X k w ω ^ 2) ∂P =
          ∫⁻ ω, ENNReal.ofReal (G ω (Φ k w) ^ 2) ∂P :=
        lintegral_congr_ae (Mae.mono fun ω hω => by simp only [hX, indicator_of_mem hω])
      rw [this, lintegral_sq_of_hasLaw' hu]
      refine ENNReal.ofReal_le_ofReal (ule.trans_eq ?_)
      congr 1
      have shift : ∫ y, eta (y - w) ^ 2 = ∫ y, eta y ^ 2 :=
        integral_sub_right_eq_self (fun y => eta y ^ 2) (w : ℂ)
      have int : ∀ k', Integrable fun x =>
          scl (c j) τ (if k = k' then fun y => eta (y - w) else 0) x ^ 2 := fun k' =>
        Continuous.integrable_of_hasCompactSupport
          ((contDiff_scl (ne k k' w)).continuous.pow 2)
          ((hasCompactSupport_scl (ne k k' w) τ0).comp_left (g := fun y : ℝ => y ^ 2) (by simp))
      rw [integral_add (int 0) (int 1), integral_scl_sq τ0, integral_scl_sq τ0, ← shift]
      fin_cases k <;> simp
    have eq : ∀ ω ∈ M, ENNReal.ofReal (E j ω) = ∑ k, ENNReal.ofReal (2 * π)⁻¹ *
        ∫⁻ w : ball (0 : ℂ) 5, ENNReal.ofReal (X k w ω ^ 2)
          ∂volume.comap Subtype.val := by
      intro ω hω
      rw [Esum ω hω j, ENNReal.ofReal_sum_of_nonneg fun k _ =>
        mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [ENNReal.ofReal_mul (by positivity),
        ofReal_integral_eq_lintegral_ofReal (memd ω hω j k).integrable_sq
          (Eventually.of_forall fun _ => sq_nonneg _),
        ← lintegral_subtype_comap measurableSet_ball]
      congr 1
      exact lintegral_congr fun w => by rw [Xval ω hω]
    have meas : ∀ k, Measurable (Function.uncurry fun (ω : Ω) (w : ball (0 : ℂ) 5) =>
        ENNReal.ofReal (X k w ω ^ 2)) := fun k =>
      (((Xm k).measurable.comp measurable_swap).pow_const 2).ennreal_ofReal
    have vol : (volume.comap Subtype.val : Measure (ball (0 : ℂ) 5)) univ =
        ENNReal.ofReal (25 * π) := by
      rw [comap_subtype_coe_apply measurableSet_ball, image_univ, Subtype.range_coe,
        Complex.volume_ball, ← ENNReal.ofReal_pow (by norm_num),
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_real_pi, ← ENNReal.ofReal_mul (by positivity)]
      norm_num
    have fin : IsFiniteMeasure (volume.comap Subtype.val : Measure (ball (0 : ℂ) 5)) :=
      ⟨by rw [vol]; exact ENNReal.ofReal_lt_top⟩
    have mk : ∀ k, Measurable fun ω => ENNReal.ofReal (2 * π)⁻¹ *
        ∫⁻ w : ball (0 : ℂ) 5, ENNReal.ofReal (X k w ω ^ 2) ∂volume.comap Subtype.val :=
      fun k => ((meas k).lintegral_prod_right').const_mul _
    rw [lintegral_congr_ae (Mae.mono eq), lintegral_finsetSum _ fun k _ => mk k]
    have one : ∀ k, ∫⁻ ω, ENNReal.ofReal (2 * π)⁻¹ *
        ∫⁻ w : ball (0 : ℂ) 5, ENNReal.ofReal (X k w ω ^ 2) ∂volume.comap Subtype.val ∂P ≤
        ENNReal.ofReal (25 * π * ∫ y, eta y ^ 2) := by
      intro k
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_lintegral_swap (meas k).aemeasurable]
      refine le_trans (mul_le_mul_right (lintegral_mono fun w => mom k w) _) (le_of_eq ?_)
      rw [lintegral_const, vol, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    refine (Finset.sum_le_sum fun k _ => one k).trans_eq ?_
    rw [Fin.sum_univ_two, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  -- the bound for finitely many basis functions
  have finb : ∀ F : Finset s,
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ i ∈ F, z i ω)) ∂P ≤
        ENNReal.ofReal (Real.exp (2 * C * t * m)) := by
    intro F
    classical
    set Y : Ω → EuclideanSpace ℝ (Fin m × Fin 2 × F) := fun ω =>
      WithLp.toLp 2 fun p => y p.1 p.2.1 p.2.2 ω with hY
    have Ym : Measurable Y :=
      (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun p => ym _ _ _)
    have normY : ∀ ω, ‖Y ω‖ ^ 2 = ∑ i ∈ F, z i ω := by
      intro ω
      have : ∑ i ∈ F, z i ω = ∑ i : F, z i ω := (Finset.sum_coe_sort F fun i => z i ω).symm
      rw [EuclideanSpace.real_norm_sq_eq, this]
      simp only [hY, hz, Fintype.sum_prod_type]
      rw [Finset.sum_comm (s := (Finset.univ : Finset F))]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
    have func : ∀ a : EuclideanSpace ℝ (Fin m × Fin 2 × F), ∃ u : ℝ≥0,
        HasLaw (fun ω => ⟪a, Y ω⟫) (gaussianReal 0 u) P ∧ (u : ℝ) ≤ ‖a‖ ^ 2 := by
      intro a
      set a' : Fin m × Fin 2 × F → ℝ := fun p => (√(2 * π))⁻¹ * a p with ha'
      set w : Fin m → Fin 2 → ℂ → ℝ := fun j k' x =>
        ∑ k, ∑ i : F, a' (j, k, i) * v k k' i x with hw
      have wsum : ∀ j k', w j k' = fun x => ∑ i : F, a' (j, k', i) * e i x := by
        intro j k'
        funext x
        simp only [hw, hv]
        rw [Finset.sum_eq_single k']
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      have dw : ∀ j k', Disk5 (w j k') := by
        intro j k'
        rw [wsum]
        refine ⟨memLp_finsetSum _ fun (i : F) _ => (disk i).1.const_mul _, fun x hx => ?_⟩
        exact Finset.sum_eq_zero fun (i : F) _ => by rw [out i x hx, mul_zero]
      have smw : ∀ j k' x, sm (w j k') x = ∑ k, ∑ i : F, a' (j, k, i) * sm (v k k' i) x := by
        intro j k' x
        have : w j k' = fun t => ∑ q : Fin 2 × F, a' (j, q.1, q.2) * v q.1 k' q.2 t := by
          funext t
          simp only [hw, Fintype.sum_prod_type]
        rw [this, sm_sum Finset.univ (fun q : Fin 2 × F => a' (j, q.1, q.2))
          (fun q : Fin 2 × F => v q.1 k' q.2) (fun q => (dv _ _ _).integrable),
          Fintype.sum_prod_type]
      set A : Fin 2 → ℂ → ℝ := fun k' x => ∑ j, scl (c j) τ (sm (w j k')) x with hA
      have As : ∀ k', ContDiff ℝ (⊤ : ℕ∞) (A k') := fun k' =>
        ContDiff.sum fun j _ => contDiff_scl (nice_sm (dw j k'))
      have Ac : ∀ k', HasCompactSupport (A k') := by
        intro k'
        have : A k' = ∑ j, scl (c j) τ (sm (w j k')) := by
          funext x
          simp only [hA, Finset.sum_apply]
        rw [this]
        exact Finset.sum_induction _ HasCompactSupport (fun _ _ => HasCompactSupport.add)
          HasCompactSupport.zero fun j _ => hasCompactSupport_scl (nice_sm (dw j k')) τ0
      have Ad : ∀ x, negDiv (A 0) (A 1) x = ∑ p, a' p * (Ψ p.1 p.2.1 p.2.2 : ℂ → ℝ) x := by
        intro x
        have Ae : ∀ k', A k' = fun x => ∑ p : Fin m × Fin 2 × F,
            a' p * scl (c p.1) τ (sm (v p.2.1 k' p.2.2)) x := by
          intro k'
          funext x
          simp only [hA, Fintype.sum_prod_type (α₁ := Fin m)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Fintype.sum_prod_type]
          simp only [scl, smw, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        have diff : ∀ (k' : Fin 2) (p : Fin m × Fin 2 × F),
            DifferentiableAt ℝ (scl (c p.1) τ (sm (v p.2.1 k' p.2.2))) x := fun k' p =>
          (contDiff_scl (nice_sm (dv _ _ _))).differentiable (by simp) x
        have fd : ∀ (k' : Fin 2) (d : ℂ), fderiv ℝ (A k') x d = ∑ p : Fin m × Fin 2 × F,
            a' p * fderiv ℝ (scl (c p.1) τ (sm (v p.2.1 k' p.2.2))) x d := by
          intro k' d
          rw [Ae, fderiv_fun_sum fun p _ => (diff k' p).const_mul _, sum_apply]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [fderiv_const_mul (diff k' p), smul_apply, smul_eq_mul]
        simp only [hΨ, testcoe, negDiv, fd]
        rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun p _ => by ring
      have suppA : tsupport (negDiv (A 0) (A 1)) ⊆ V := by
        have K : IsClosed (⋃ j, closedBall (c j) (11 / 2 * τ)) :=
          isClosed_iUnion_of_finite fun _ => isClosed_closedBall
        refine (closure_minimal (fun x hx => ?_) K).trans (iUnion_subset fun j =>
          (closedBall_subset_ball (by linarith)).trans (ballV j))
        by_contra h
        refine hx ?_
        rw [Ad]
        refine Finset.sum_eq_zero fun p _ => ?_
        have : (Ψ p.1 p.2.1 p.2.2 : ℂ → ℝ) x = 0 := by
          simp only [hΨ, testcoe]
          have n1 := nice_sm (dv p.2.1 0 p.2.2)
          have n2 := nice_sm (dv p.2.1 1 p.2.2)
          rw [negDiv_scl n1 n2, negDiv_eq_zero n1 n2, mul_zero]
          rw [norm_div_scale τ0, lt_div_iff₀ τ0]
          refine not_le.1 fun hle => h (mem_iUnion.2 ⟨p.1, ?_⟩)
          rwa [mem_closedBall, dist_eq_norm]
        rw [this, mul_zero]
      obtain ⟨u, hu, ule⟩ := law (A 0) (A 1) (As 0) (Ac 0) (As 1) (Ac 1) suppA
      have dec : (divTest (As 0) (Ac 0) (As 1) (Ac 1)).1 =
          ∑ p, a' p • Ψ p.1 p.2.1 p.2.2 := by
        refine DFunLike.ext _ _ fun x => ?_
        rw [coe_divTest, Ad]
        have : ((∑ p, a' p • Ψ p.1 p.2.1 p.2.2 : TestC) : ℂ → ℝ) =
            ∑ p, ((a' p • Ψ p.1 p.2.1 p.2.2 : TestC) : ℂ → ℝ) :=
          FunLike.coe_sum _ _
        rw [this, Finset.sum_apply]
        rfl
      have ip : (fun ω => ⟪a, Y ω⟫) = fun ω => G ω (divTest (As 0) (Ac 0) (As 1) (Ac 1)).1 := by
        funext ω
        rw [dec, map_sum, PiLp.inner_apply]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [map_smul, smul_eq_mul]
        simp only [hY, hy, ha', RCLike.inner_apply, conj_trivial]
        ring
      refine ⟨u, by rw [ip]; exact hu, ule.trans ?_⟩
      have int : ∀ k', Integrable fun x => A k' x ^ 2 := fun k' =>
        Continuous.integrable_of_hasCompactSupport ((As k').continuous.pow 2)
          ((Ac k').comp_left (g := fun y : ℝ => y ^ 2) (by simp))
      have one : ∀ k', ∫ x, A k' x ^ 2 ≤ ∑ j, ∑ i : F, a' (j, k', i) ^ 2 := by
        intro k'
        simp only [hA]
        rw [integral_sq_sum_scl c τ0 hdc _ fun j => nice_sm (dw j k')]
        refine Finset.sum_le_sum fun j _ => (integral_sm_sq_le (dw j k')).trans_eq ?_
        rw [wsum]
        classical
        have := integral_sq_comb (fun i => b i) b.orthonormal F
          (fun i => if h : i ∈ F then a' (j, k', ⟨i, h⟩) else 0)
        rw [← Finset.sum_coe_sort F] at this
        simp only [Finset.coe_mem, dite_true, Subtype.coe_eta] at this
        rw [← this]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only
        congr 1
        rw [← Finset.sum_coe_sort F]
        simp only [Finset.coe_mem, dite_true, Subtype.coe_eta, he]
      have s2 : (√(2 * π))⁻¹ ^ 2 = (2 * π)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
      have na : ‖a‖ ^ 2 = 2 * π * ∑ p, a' p ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        simp only [ha', mul_pow, s2]
        rw [← Finset.mul_sum, mul_inv_cancel_left₀ (by positivity)]
      rw [na, integral_add (int 0) (int 1)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (add_le_add (one 0) (one 1)).trans_eq ?_
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
    have gauss : HasGaussianLaw Y P := by
      have : IsProbabilityMeasure (P.map Y) :=
        (Measure.isProbabilityMeasure_map_iff Ym.aemeasurable).2 inferInstance
      refine { aemeasurable := Ym.aemeasurable, isGaussian_map := ⟨fun L => ?_⟩ }
      set a := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin m × Fin 2 × F))).symm L with ha
      have La : (L : _ → ℝ) = fun x => ⟪a, x⟫ := by
        funext x
        rw [ha, toDual_symm_apply]
      obtain ⟨u, hu, -⟩ := func a
      have hl : HasLaw (L : _ → ℝ) (gaussianReal 0 u) (P.map Y) := by
        refine ⟨L.continuous.aemeasurable, ?_⟩
        rw [AEMeasurable.map_map_of_aemeasurable L.continuous.aemeasurable Ym.aemeasurable, La]
        exact hu.map_eq
      rw [hl.map_eq, hl.integral_eq, hl.variance_eq, integral_id_gaussianReal,
        variance_id_gaussianReal, Real.toNNReal_coe]
    have h0 : ∀ a, ∫ ω, ⟪a, Y ω⟫ ∂P = 0 := by
      intro a
      obtain ⟨u, hu, -⟩ := func a
      rw [hu.integral_eq, integral_id_gaussianReal]
    have h1 : ∀ a, Var[fun ω => ⟪a, Y ω⟫; P] ≤ ‖a‖ ^ 2 := by
      intro a
      obtain ⟨u, hu, ule⟩ := func a
      rw [hu.variance_eq, variance_id_gaussianReal]
      exact ule
    have meanY : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ C * m := by
      have int : Integrable (fun ω => ‖Y ω‖ ^ 2) P := gauss.memLp_two.integrable_norm_pow two_ne_zero
      have le : ∫⁻ ω, ENNReal.ofReal (‖Y ω‖ ^ 2) ∂P ≤ ENNReal.ofReal (C * m) := by
        have Em : ∀ j, AEMeasurable (fun ω => ENNReal.ofReal (E j ω)) P := by
          intro j
          have : (fun ω => ENNReal.ofReal (E j ω)) =ᵐ[P] fun ω =>
              ∑' i, ENNReal.ofReal (∑ k, y j k i ω ^ 2) := by
            filter_upwards [Mae] with ω hω
            have hs : HasSum (fun i => ∑ k, y j k i ω ^ 2) (E j ω) := by
              rw [Esum ω hω j]
              exact hasSum_sum fun k _ => pars ω hω j k
            rw [← hs.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
              (fun i => Finset.sum_nonneg fun _ _ => sq_nonneg _) hs.summable]
          refine AEMeasurable.congr ?_ this.symm
          exact (Measurable.tsum fun i => (Finset.measurable_fun_sum _
            fun k _ => (ym j k i).pow_const 2).ennreal_ofReal).aemeasurable
        have pt : ∀ᵐ ω ∂P, ENNReal.ofReal (‖Y ω‖ ^ 2) ≤ ∑ j, ENNReal.ofReal (E j ω) := by
          filter_upwards [Mae] with ω hω
          have E0 : ∀ j, 0 ≤ E j ω := fun j =>
            mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _)
          rw [normY, ← ENNReal.ofReal_sum_of_nonneg fun j _ => E0 j]
          exact ENNReal.ofReal_le_ofReal (sum_le_hasSum F (fun i _ => z0 i ω) (zsum ω hω))
        refine (lintegral_mono_ae pt).trans ?_
        rw [lintegral_finsetSum' _ fun j _ => Em j]
        refine (Finset.sum_le_sum fun j _ => mean j).trans ?_
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_comm C]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (by rw [hC]; linarith)
          (Nat.cast_nonneg _))
      rw [← ofReal_integral_eq_lintegral_ofReal int
        (Eventually.of_forall fun _ => sq_nonneg _)] at le
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 le
    have := lintegral_exp_normSq_le gauss h0 h1 t0 t4
    simp only [normY] at this meanY
    refine this.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    nlinarith [mul_le_mul_of_nonneg_left meanY (by linarith : (0 : ℝ) ≤ 2 * t)]
  -- all basis functions
  set f : Finset s → Ω → ℝ≥0∞ := fun F ω =>
    ENNReal.ofReal (Real.exp (t * ∑ i ∈ F, z i ω)) with hf
  have mono : Monotone f := fun F F' h ω =>
    ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum_of_subset_of_nonneg h fun i _ _ => z0 i ω) t0))
  have fm : ∀ F, Measurable (f F) := fun F =>
    ((Finset.measurable_fun_sum F fun i _ => Finset.measurable_fun_sum _ fun j _ =>
      Finset.measurable_fun_sum _ fun k _ => (ym j k i).pow_const 2).const_mul t).exp.ennreal_ofReal
  have lim : ∀ᵐ ω ∂P, ENNReal.ofReal (Real.exp (t * ∑ j, E j ω)) = ⨆ F, f F ω := by
    filter_upwards [Mae] with ω hω
    refine (iSup_eq_of_tendsto (fun F F' h => mono h ω) ?_).symm
    exact ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto _).comp
      (Tendsto.const_mul t (zsum ω hω)))
  show ∫⁻ ω, ENNReal.ofReal (Real.exp (t * ∑ j, E j ω)) ∂P ≤ _
  rw [lintegral_congr_ae lim, lintegral_iSup_directed (fun F => (fm F).aemeasurable)
    mono.directed_le]
  exact iSup_le finb

end MoT.Pf.S23_P5a
