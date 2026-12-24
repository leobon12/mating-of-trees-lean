import MoT.Pf.S18_N4base
import IGBlueprint.Lib.N4_6FieldCompose
import IGBlueprint.Lib.N25_2FieldBasics

/-!
# 18.N18.4, the common length and the edge rule: changes of the field

Two deterministic facts about `Good2` (the common length with its properties, and the edge rule).

* `good2_far`: the two clauses do not see a change of the field away from the curve. If two fields agree on every test
  supported where `r < ‖w‖`, and the finite points of the curve satisfy `r < ‖w‖`, the clauses pass from one field to
  the other.
The companion lemma, which adds a function to the field, is in `S18_N4wb`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4wa

open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc MoT.Pf.S18_N4

/-! ## Fields which agree on the tests of a set -/

/-- The two fields agree on every test supported in `W`. -/
def AgreeOn {U : Window} (H1 H2 : Fld U) (W : Set ℂ) : Prop :=
  ∀ ψ : Test U, tsupport (ψ : ℂ → ℝ) ⊆ W → H1 ψ = H2 ψ

theorem agree_add {U : Window} {H1 H2 : Fld U} {W : Set ℂ} (h : AgreeOn H1 H2 W) (K : Fld U) :
    AgreeOn (H1 + K) (H2 + K) W := by
  intro ψ hψ
  show H1 ψ + K ψ = H2 ψ + K ψ
  rw [h ψ hψ]

theorem agree_pull {U V : Window} {f : ℂ → ℂ} {b : ℂ → ℝ} (hf : Conf f V U) (hb : ContinuousOn b (points V))
    {H1 H2 : Fld U} {W : Set ℂ} (h : AgreeOn H1 H2 W) {S : Set ℂ} (hS : ∀ z ∈ S, z ∈ points V → f z ∈ W) :
    AgreeOn (pullAdd V f b H1) (pullAdd V f b H2) S := by
  intro φ hφ
  obtain ⟨P, hPs, hPe, -, hPj⟩ := N4_6FieldCompose.pullAdd_rule hf.diff hf.inj hf.maps hb
  rw [hPe, hPe]
  congr 1
  refine h _ ?_
  have hsub : Function.support (P φ : ℂ → ℝ) ⊆ f '' tsupport (φ : ℂ → ℝ) := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := hPs φ (subset_tsupport _ hy)
    refine ⟨z, subset_tsupport _ ?_, rfl⟩
    rw [Function.mem_support, ← hPj φ z hz]
    exact mul_ne_zero hy (pow_ne_zero _ (norm_ne_zero_iff.2 (hf.deriv_ne hz)))
  have hc : IsCompact (f '' tsupport (φ : ℂ → ℝ)) :=
    φ.hasCompactSupport.isCompact.image_of_continuousOn (hf.diff.continuousOn.mono φ.tsupport_subset)
  refine (closure_minimal hsub hc.isClosed).trans ?_
  rintro _ ⟨z, hz, rfl⟩
  exact hS z (hφ hz) (φ.tsupport_subset hz)

/-- Near every point of `I ⊆ ℝ` the two fields agree. -/
def Near {U : Window} (H1 H2 : Fld U) (I : Set ℝ) : Prop :=
  ∀ x ∈ I, ∃ δ > 0, AgreeOn H1 H2 (Metric.ball (x : ℂ) δ)

theorem Near.symm {U : Window} {H1 H2 : Fld U} {I : Set ℝ} (h : Near H1 H2 I) : Near H2 H1 I := by
  intro x hx
  obtain ⟨δ, hδ, hag⟩ := h x hx
  exact ⟨δ, hδ, fun ψ hψ => (hag ψ hψ).symm⟩

theorem near_uniform {U : Window} {H1 H2 : Fld U} {I : Set ℝ} (h : Near H1 H2 I) {K : Set ℝ} (hK : IsCompact K)
    (hKI : K ⊆ I) : ∃ δ > 0, ∀ x ∈ K, AgreeOn H1 H2 (Metric.ball (x : ℂ) δ) := by
  choose δ hδ hag using fun x (hx : x ∈ K) => h x (hKI hx)
  obtain ⟨ε, hε, hc⟩ := lebesgue_number_lemma_of_metric (hK.image Complex.continuous_ofReal)
    (c := fun x : K => Metric.ball ((x.1 : ℝ) : ℂ) (δ x.1 x.2)) (fun _ => Metric.isOpen_ball) (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_iUnion.2 ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ x hx)⟩)
  refine ⟨ε, hε, fun x hx ψ hψ => ?_⟩
  obtain ⟨i, hi⟩ := hc _ (mem_image_of_mem _ hx)
  exact hag i.1 i.2 ψ (hψ.trans hi)

/-! ## The bumps of the edge -/

theorem contDiff_mollifier : ContDiff ℝ (⊤ : ℕ∞) radialMollifier := by
  have : radialMollifier = fun z : ℂ => expNegInvGlue (1 - ‖z‖ ^ 2) := by
    funext z
    unfold radialMollifier expNegInvGlue
    by_cases h : ‖z‖ < 1
    · have : ¬ (1 - ‖z‖ ^ 2 ≤ 0) := by nlinarith [norm_nonneg z]
      rw [if_pos h, if_neg this]
    · have : 1 - ‖z‖ ^ 2 ≤ 0 := by nlinarith [norm_nonneg z]
      rw [if_neg h, if_pos this]
  rw [this]
  exact expNegInvGlue.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem contDiff_bump (x s : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (atScale edgeBump x s) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) edgeBump :=
    (contDiff_mollifier.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).div_const _
  exact contDiff_const.mul (h1.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

theorem tsupport_bump (x s : ℝ) : tsupport (atScale edgeBump x s) ⊆
    Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 4) := by
  refine closure_minimal (fun w hw => ?_) Metric.isClosed_closedBall
  have h1 : radialMollifier (4 * ((Real.exp s : ℂ) * (w - x) - Complex.I / 2)) ≠ 0 := by
    intro h0
    apply hw
    rw [Complex.ofReal_exp] at h0
    simp [atScale, edgeBump, h0]
  have h2 : ‖4 * ((Real.exp s : ℂ) * (w - x) - Complex.I / 2)‖ < 1 := by
    by_contra hc
    exact h1 (if_neg hc)
  have h3 : w - ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)
      = (Real.exp (-s) : ℂ) * ((Real.exp s : ℂ) * (w - x) - Complex.I / 2) := by
    have he : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add]
      simp
    rw [mul_sub, ← mul_assoc, he]
    push_cast
    ring
  rw [norm_mul] at h2
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4] at h2
  rw [Metric.mem_closedBall, dist_eq_norm, h3, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_left (show ‖(Real.exp s : ℂ) * (w - x) - Complex.I / 2‖ ≤ 1 / 4 by linarith)
    (Real.exp_pos (-s)).le
  linarith

theorem edgeDens_agree {U : Window} (γ : ℝ) {H1 H2 : Fld U} {x s δ : ℝ} (hs : Real.exp (-s) < δ)
    (h : AgreeOn H1 H2 (Metric.ball (x : ℂ) δ)) : edgeDens γ H1 s x = edgeDens γ H2 s x := by
  unfold edgeDens
  split_ifs with hsub
  · have hε : 0 < Real.exp (-s) := Real.exp_pos _
    have hsmall : tsupport (atScale edgeBump x s) ⊆
        Metric.closedBall ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (Real.exp (-s) / 3) :=
      (tsupport_bump x s).trans (Metric.closedBall_subset_closedBall (by linarith))
    have hcs : HasCompactSupport (atScale edgeBump x s) :=
      (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hsmall
    have hex : ∃ ψ : Test U, ∀ z, ψ z = atScale edgeBump x s z :=
      ⟨⟨atScale edgeBump x s, contDiff_bump x s, hcs, hsmall.trans hsub⟩, fun _ => rfl⟩
    have has : ((asTest U (atScale edgeBump x s) : Test U) : ℂ → ℝ) = atScale edgeBump x s :=
      funext (Classical.epsilon_spec (p := fun ψ : Test U => ∀ z, ψ z = atScale edgeBump x s z) hex)
    rw [h (asTest U (atScale edgeBump x s))]
    rw [has]
    intro w hw
    have h1 := tsupport_bump x s hw
    rw [Metric.mem_closedBall] at h1
    have h2 : dist ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (x : ℂ) = Real.exp (-s) / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg (by positivity)]
    rw [Metric.mem_ball]
    calc dist w (x : ℂ) ≤ dist w ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I)
          + dist ((x : ℂ) + (Real.exp (-s) / 2 : ℝ) * Complex.I) (x : ℂ) := dist_triangle _ _ _
      _ < δ := by rw [h2]; linarith
  · rfl

/-! ## The length sees only the field near the edge -/

theorem near_restrict {U : Window} (γ : ℝ) {H1 H2 : Fld U} {I : Set ℝ} (h : Near H1 H2 I) {K : Set ℝ}
    (hK : IsCompact K) (hKI : K ⊆ I) :
    ∀ᶠ j in atTop, (edgeSeq γ H1 j).restrict K = (edgeSeq γ H2 j).restrict K := by
  obtain ⟨δ, hδ, hag⟩ := near_uniform h hK hKI
  have : ∀ᶠ j : ℕ in atTop, Real.exp (-((2 ^ j : ℕ) : ℝ)) < δ := by
    have h1 : Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
    exact (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).eventually (gt_mem_nhds hδ)
  filter_upwards [this] with j hj
  unfold edgeSeq edgeApp
  rw [restrict_withDensity hK.measurableSet, restrict_withDensity hK.measurableSet]
  refine withDensity_congr_ae ?_
  filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
  congr 2
  refine intervalIntegral.integral_congr fun s hs => ?_
  refine edgeDens_agree γ ?_ (hag x hx)
  have : ((2 ^ j : ℕ) : ℝ) ≤ s := by
    rw [uIcc_of_le (by linarith [(Nat.cast_nonneg (2 ^ j) : (0 : ℝ) ≤ _)])] at hs
    exact hs.1
  exact (Real.exp_le_exp.2 (neg_le_neg this)).trans_lt hj

theorem near_limit {U : Window} (γ : ℝ) {H1 H2 : Fld U} {I : Set ℝ} (h : Near H1 H2 I) {ν : Measure ℝ}
    (h1 : QuantumZipper.IsVagueLimitOnR I (edgeSeq γ H1) ν) : QuantumZipper.IsVagueLimitOnR I (edgeSeq γ H2) ν := by
  refine ⟨h1.1, h1.2.1, fun f hf hfc hfs => (h1.2.2 f hf hfc hfs).congr' ?_⟩
  filter_upwards [near_restrict γ h hfc hfs] with j hj
  have hz : ∀ x ∉ tsupport f, f x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := edgeSeq γ H1 j) hz,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := edgeSeq γ H2 j) hz, hj]

theorem choose_congr {p q : Measure ℝ → Prop} (e : p = q) :
    (if H : ∃ ν, p ν then H.choose else 0) = (if H : ∃ ν, q ν then H.choose else 0) := by
  subst e; rfl

theorem near_len {U : Window} (γ : ℝ) {H1 H2 : Fld U} {I : Set ℝ} (h : Near H1 H2 I) :
    edgeLen γ I H1 = edgeLen γ I H2 :=
  choose_congr (funext fun _ => propext ⟨near_limit γ h, near_limit γ h.symm⟩)

/-! ## A chart of the curve -/

theorem continuousAt_value {p : Sph} (hp : p ≠ pole) : ContinuousAt value p := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact OnePoint.continuousAt_coe.2 continuousAt_id

theorem chart_facts {A : Curve} (hfin : A.finish = pole) (htp : A.times pole = {1}) {j : Side} {F : SphereMap}
    {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A j F J u) :
    ContinuousOn (fun w : ℂ => F (pt w)) (points hWin ∪ onLine J) ∧
    (∀ w ∈ points hWin, F (pt w) ∉ A.trace) ∧
    (∀ x ∈ J, F (pt (x : ℂ)) = A.run (u x) ∧ u x ∈ Ioo (0 : ℝ) 1) ∧
    (∀ w ∈ points hWin ∪ onLine J, F (pt w) ≠ pole) := by
  have hval : ∀ x ∈ J, F (pt (x : ℂ)) = A.run (u x) ∧ u x ∈ Ioo (0 : ℝ) 1 :=
    fun x hx => ⟨h.value x hx, h.maps hx⟩
  have hne := (conf_chart hfin h).2
  obtain ⟨U, hU, ⟨⟨-, -, hbij, -, -⟩, hcl⟩⟩ := h.comp
  have hsub : U ⊆ A.traceᶜ := by
    obtain ⟨z, hz, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hhalf : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hmaps : MapsTo pt (points hWin ∪ onLine J) (closure half) := by
    have hc : Continuous pt := OnePoint.continuous_coe
    have h1 : points hWin ∪ onLine J ⊆ closure (points hWin) := by
      refine union_subset subset_closure ?_
      rintro _ ⟨x, -, rfl⟩
      have h2 : points hWin = {z : ℂ | (0 : ℝ) < z.im} := rfl
      rw [h2, Complex.closure_setOfPred_lt_im]
      simp
    intro w hw
    have h3 : pt w ∈ closure (pt '' points hWin) := image_closure_subset_closure_image hc (mem_image_of_mem _ (h1 hw))
    refine closure_mono ?_ h3
    rintro _ ⟨z, hz, rfl⟩
    exact hhalf z hz
  refine ⟨hcl.comp OnePoint.continuous_coe.continuousOn hmaps,
    fun w hw => hsub (hbij.mapsTo (hhalf w hw)), hval, ?_⟩
  rintro w (hw | ⟨x, hx, rfl⟩) e
  · exact hne w hw e
  · have h1 := hval x hx
    have h2 : u x ∈ A.times pole := ⟨Ioo_subset_Icc_self h1.2, by rw [← h1.1]; exact e⟩
    rw [htp] at h2
    exact h1.2.2.ne h2

theorem chart_cont {A : Curve} (hfin : A.finish = pole) (htp : A.times pole = {1}) {j : Side} {F : SphereMap}
    {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A j F J u) : ContinuousOn (localCoord F) (points hWin ∪ onLine J) := by
  obtain ⟨hc, -, -, hne⟩ := chart_facts hfin htp h
  exact fun w hw => (continuousAt_value (hne w hw)).comp_continuousWithinAt (f := fun w => F (pt w)) (hc w hw)

/-! ## Changes of the field away from the curve -/

theorem near_chart {γ r : ℝ} {k1 k2 : PlaneField} (hk : AgreeOn k1 k2 {w : ℂ | r < ‖w‖}) {A : Curve}
    (hfin : A.finish = pole) (htp : A.times pole = {1}) (hfar : ∀ y ∈ A.trace, y ≠ pole → r < ‖value y‖)
    {j : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A j F J u) :
    Near (chg γ hWin (localCoord F) k1) (chg γ hWin (localCoord F) k2) J := by
  intro x hx
  obtain ⟨-, -, hval, hne⟩ := chart_facts hfin htp h
  have hxJ : (x : ℂ) ∈ points hWin ∪ onLine J := Or.inr ⟨x, hx, rfl⟩
  have hfx : r < ‖localCoord F x‖ := by
    have h1 := hne _ hxJ
    rw [(hval x hx).1] at h1
    have h2 := hfar _ ⟨u x, Ioo_subset_Icc_self (hval x hx).2, rfl⟩ h1
    have h3 : localCoord F x = value (A.run (u x)) := congrArg value (hval x hx).1
    rwa [h3]
  have hev : ∀ᶠ w in 𝓝[points hWin ∪ onLine J] (x : ℂ), r < ‖localCoord F w‖ :=
    ((chart_cont hfin htp h) _ hxJ).norm.eventually (lt_mem_nhds hfx)
  obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hf := (conf_chart hfin h).1
  exact ⟨δ, hδ, agree_pull hf (hf.corr_cont γ) hk fun z hz hzH => hd ⟨hz, Or.inl hzH⟩⟩

/-- **The two clauses do not see a change of the field away from the curve.** -/
theorem good2_far {γ r : ℝ} {k1 k2 : PlaneField} (hk : AgreeOn k1 k2 {w : ℂ | r < ‖w‖}) {A : Curve} {s : Sph}
    (hfar : ∀ y ∈ A.trace, y ≠ pole → r < ‖value y‖) (hg : Good2 γ k1 A s) : Good2 γ k2 A s := by
  obtain ⟨⟨⟨hs, hfin, htp⟩, ⟨hL, hrest⟩, hmul⟩, hE⟩ := hg
  have hL2 : IsCommonLength γ k2 A (wallLen γ k1 A) := by
    intro i
    refine ⟨(hL i).1, fun F J u h => ?_⟩
    rw [(hL i).2 F J u h, ← edgeLen_half, ← edgeLen_half, near_len γ (near_chart hk hfin htp hfar h)]
  have hw : wallLen γ k2 A = wallLen γ k1 A := wallLen_eq hL2
  refine ⟨?_, fun j F J u h u0 hu0 V ψ I g hC => ?_⟩
  · unfold Good
    simp only [hw]
    exact ⟨⟨hs, hfin, htp⟩, ⟨hL2, hrest⟩, hmul⟩
  have h1 := hE j F J u h u0 hu0 V ψ I g hC
  have hNH := near_chart (γ := γ) hk hfin htp hfar h
  have hN : Near (chg γ V ψ (chg γ hWin (localCoord F) k1 + regular hWin u0))
      (chg γ V ψ (chg γ hWin (localCoord F) k2 + regular hWin u0)) I := by
    intro x hx
    obtain ⟨hgJ, htend⟩ := hC.2.2 x hx
    obtain ⟨δ', hδ', hag⟩ := hNH (g x) hgJ
    obtain ⟨δ, hδ, hd⟩ := Metric.mem_nhdsWithin_iff.1 (htend.eventually (Metric.ball_mem_nhds _ hδ'))
    exact ⟨δ, hδ, agree_pull hC.1 (hC.1.corr_cont γ) (agree_add hag _) fun z hz hzV => hd ⟨hz, hzV⟩⟩
  rw [← near_len γ hN, ← near_len γ hNH]
  exact ⟨near_limit γ hN h1.1, h1.2.1, h1.2.2⟩

end MoT.Pf.S18_N4wa
