import MoT.Pf.S19_N7c
import MoT.Pf.S17_N17W
import MoT.Pf.S17_N17_3

/-!
# 19.N19.7, fourth part: the two colours are not perfectly correlated

If `a D_left + b D_right = 0` then the same holds after a change of the field by a small nonpositive bump, by absolute
continuity (17.N17.W). The bump is placed on a piece of the walk of one colour which no other of the four walks visits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Pf.S19_N7o
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

variable {γ : ℝ}

/-! ### Curves -/

theorem run_eq_proj (c : Curve) (t : ℝ) : c.run t = c.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  split_ifs with h1 h2
  · rw [projIcc_of_mem zero_le_one h1]
  · rw [projIcc_of_le_left zero_le_one h2.le]
    rfl
  · have h3 : (1 : ℝ) ≤ t := by
      by_contra h4
      exact h1 ⟨not_lt.1 h2, (not_le.1 h4).le⟩
    rw [projIcc_of_right_le zero_le_one h3]
    rfl

theorem continuous_run (c : Curve) : Continuous c.run := by
  have e : c.run = fun t => c.rep (projIcc 0 1 zero_le_one t) := funext (run_eq_proj c)
  rw [e]
  exact (map_continuous c.rep).comp continuous_projIcc

theorem run_mem_trace (c : Curve) (t : ℝ) : c.run t ∈ c.trace := by
  refine ⟨(projIcc 0 1 zero_le_one t : ℝ), (projIcc 0 1 zero_le_one t).2, ?_⟩
  rw [run_eq_proj, run_eq_proj, projIcc_val]

theorem isClosed_finiteTrace (c : Curve) : IsClosed c.finiteTrace :=
  ((isCompact_Icc.image (continuous_run c)).isClosed).preimage OnePoint.continuous_coe

/-! ### Null sets under a change of time -/

/-- A change of time whose inverse does not contract too much keeps "almost every time". -/
theorem ae_of_ae_comp (τ : ℝ ≃o ℝ) (m : ℝ) (hm : 0 < m) (hτ : ∀ a b, a ≤ b → m * (b - a) ≤ τ.symm b - τ.symm a)
    (Ψ : ℝ → Prop) (h : ∀ᵐ s : ℝ, Ψ (τ s)) : ∀ᵐ u : ℝ, Ψ u := by
  have hL : LipschitzWith (Real.toNNReal m⁻¹) τ := by
    refine LipschitzWith.of_dist_le_mul fun r s => ?_
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hm.le), Real.dist_eq, Real.dist_eq]
    have key : ∀ r s : ℝ, r ≤ s → |τ r - τ s| ≤ m⁻¹ * |r - s| := by
      intro r s hrs
      have h1 := hτ (τ r) (τ s) (τ.monotone hrs)
      rw [τ.symm_apply_apply, τ.symm_apply_apply] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (τ.monotone hrs)), abs_sub_comm r,
        abs_of_nonneg (sub_nonneg.2 hrs), inv_mul_eq_div, le_div_iff₀ hm, mul_comm]
      exact h1
    rcases le_total r s with hrs | hrs
    · exact key r s hrs
    · rw [abs_sub_comm, abs_sub_comm r]
      exact key s r hrs
  rw [ae_iff] at h ⊢
  have hsub : {u | ¬Ψ u} ⊆ τ '' {s | ¬Ψ (τ s)} := fun u hu =>
    ⟨τ.symm u, by simpa using hu, τ.apply_symm_apply u⟩
  refine measure_mono_null hsub ?_
  have := hL.hausdorffMeasure_image_le (d := 1) zero_le_one {s | ¬Ψ (τ s)}
  rw [hausdorffMeasure_real, h, mul_zero] at this
  exact nonpos_iff_eq_zero.1 this

/-! ### The canonical setting -/

/-- The product of the law of the field and the law of the curve. -/
def P0 (γ : ℝ) : Measure (PlaneField × Contour) := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ)

theorem coupled_canon {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) : Coupled γ (P0 γ) Prod.fst Prod.snd := by
  have := hC.prob
  have h1 : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) :=
    hC.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have h2 : IsProbabilityMeasure (curveLaw γ) :=
    hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  exact
    { prob := by unfold P0; infer_instance
      field := ⟨measurable_fst.aemeasurable, by
        show (P0 γ).map Prod.fst = _
        unfold P0
        rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
      curve := ⟨measurable_snd.aemeasurable, by
        show (P0 γ).map Prod.snd = _
        unfold P0
        rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
      indep := indepFun_prod measurable_id measurable_id }

/-! ### The bumps -/

/-- The relation `a D_left(0, u) + b D_right(0, u) = 0`. -/
def Rel (γ a b : ℝ) (h : PlaneField) (c : Contour) (u : ℝ) : Prop :=
  a * increment γ h c .left 0 u + b * increment γ h c .right 0 u = 0

/-- A dense sequence of centres and the radii `1/(n+1)`. -/
def ctr (j : ℕ × ℕ) : ℂ := TopologicalSpace.denseSeq ℂ j.1
def rad (j : ℕ × ℕ) : ℝ := 1 / (j.2 + 1)

theorem rad_pos (j : ℕ × ℕ) : 0 < rad j := by unfold rad; positivity

/-- The balls which lie in the punctured unit disk. -/
def Inside (j : ℕ × ℕ) : Prop := Metric.closedBall (ctr j) (rad j) ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ < 1}

def cbump (j : ℕ × ℕ) : ContDiffBump (ctr j) := ⟨rad j / 2, rad j, half_pos (rad_pos j), half_lt_self (rad_pos j)⟩

/-- The nonpositive bump on the ball `j`. -/
def fb (j : ℕ × ℕ) : ℂ → ℝ := fun z => -(cbump j z)

theorem smooth_fb (j : ℕ × ℕ) : smooth (fb j) := (cbump j).contDiff.neg

theorem cont_fb (j : ℕ × ℕ) : Continuous (fb j) := (cbump j).continuous.neg

theorem compact_fb (j : ℕ × ℕ) : HasCompactSupport (fb j) := (cbump j).hasCompactSupport.neg

theorem fb_nonpos (j : ℕ × ℕ) (z : ℂ) : fb j z ≤ 0 := neg_nonpos.2 (cbump j).nonneg

theorem neg_one_le_fb (j : ℕ × ℕ) (z : ℂ) : -1 ≤ fb j z := neg_le_neg (cbump j).le_one

theorem fb_neg {j : ℕ × ℕ} {z : ℂ} (hz : z ∈ Metric.ball (ctr j) (rad j)) : fb j z < 0 :=
  neg_neg_iff_pos.2 ((cbump j).pos_of_mem_ball hz)

theorem fb_zero {j : ℕ × ℕ} {z : ℂ} (hz : z ∉ Metric.ball (ctr j) (rad j)) : fb j z = 0 := by
  have : cbump j z = 0 := by
    refine (cbump j).zero_of_le_dist ?_
    rw [Metric.mem_ball, not_lt] at hz
    exact hz
  simp [fb, this]

theorem tsupport_fb (j : ℕ × ℕ) : tsupport (fb j) = Metric.closedBall (ctr j) (rad j) := by
  have : tsupport (fb j) = tsupport (cbump j) := by
    unfold tsupport fb
    rw [Function.support_fun_neg]
  rw [this, (cbump j).tsupport_eq]
  rfl

/-- The field is changed by the bump. -/
def shiftBy (j : ℕ × ℕ) (h : PlaneField) : PlaneField := h + regular ⊤ (fb j)

theorem measurable_shiftBy (j : ℕ × ℕ) : Measurable (shiftBy j) := by
  refine InteractingSLE.Sobolev.measurable_distOn_iff.2 fun φ => ?_
  exact (InteractingSLE.Sobolev.measurable_distOn_apply φ).add_const _

theorem ac_bump (hγ : γ ∈ Ioo 0 2) {j : ℕ × ℕ} (hj : Inside j) :
    (coneField γ (4 - γ ^ 2)).map (shiftBy j) ≪ coneField γ (4 - γ ^ 2) := by
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  let f : PlaneTest := ⟨fb j, smooth_fb j, compact_fb j, fun _ _ => trivial⟩
  have hf : tsupport f ⊆ {z : ℂ | z ≠ 0 ∧ ‖z‖ ≠ 1} := by
    show tsupport (fb j) ⊆ _
    rw [tsupport_fb]
    exact fun z hz => ⟨(hj hz).1, (hj hz).2.ne⟩
  refine MoT.Pf.S17_N17W.ac_shift γ _ hγ hW f hf fun r _ => ?_
  have h0 : 0 ≤ ∫ θ in (0 : ℝ)..2 * π, -(fb j (circleMap 0 r θ)) :=
    intervalIntegral.integral_nonneg Real.two_pi_pos.le fun θ _ => neg_nonneg.2 (fb_nonpos j _)
  rw [intervalIntegral.integral_neg] at h0
  exact neg_nonneg.1 h0

/-- The relation holds for the changed field at the walks of the unchanged curve. -/
theorem rel_shift {a b : ℝ} {j : ℕ × ℕ} {h : PlaneField} {ξ : Contour} (hξ : ξ.atArea)
    (hA : AreaReadings γ (restrictField deletedPlane h))
    (hq : MeasureTime (planeArea γ h) (quantumCurve γ h ξ) ∧ (quantumCurve γ h ξ).proper ∧
      ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ = retime (quantumCurve γ h ξ) τ) (hγ : 0 ≤ γ)
    (H : ∀ᵐ s : ℝ, Rel γ a b (shiftBy j h) (quantumCurve γ (shiftBy j h) ξ) s) :
    ∀ᵐ u : ℝ, Rel γ a b (shiftBy j h) (quantumCurve γ h ξ) u := by
  obtain ⟨hmt, hpr, τ, hτ0, hτ⟩ := hq
  set η := quantumCurve γ h ξ with hη
  obtain ⟨τ', h0, hsymm, hclock⟩ := MoT.Pf.S17_N17W.clock_withDensity γ (planeArea γ h) η τ hτ0 hpr.1 hmt (fb j) (cont_fb j)
    (compact_fb j)
  have hη' : quantumCurve γ (shiftBy j h) ξ = retime η τ' := by
    show clocked (planeArea γ (h + regular ⊤ (fb j))) ξ = _
    rw [MoT.Pf.S17_N17W.planeArea_add γ h hA (fb j) (cont_fb j) (compact_fb j)]
    rw [← hclock, ← hτ]
  have e1 : η = retime ξ τ.symm := by
    conv_rhs => rw [hτ]
    show η = ⟨(η.η ∘ τ) ∘ τ.symm⟩
    have : (η.η ∘ τ) ∘ τ.symm = η.η := funext fun s => congrArg η.η (τ.apply_symm_apply s)
    rw [this]
  have hwalk : ∀ (s : ℝ) (i : Side), walk (γ ^ 2) (retime η τ') s i = walk (γ ^ 2) η (τ' s) i := by
    intro s i
    have e2 : retime η τ' = retime ξ (τ'.trans τ.symm) := by
      conv_lhs => rw [e1]
      rfl
    have r1 := walk_retime (γ ^ 2) hξ.2.2 (τ'.trans τ.symm) s i
    have r2 := walk_retime (γ ^ 2) hξ.2.2 τ.symm (τ' s) i
    rw [← e2] at r1
    rw [← e1] at r2
    rw [r1, r2]
    rfl
  have hinc : ∀ (s : ℝ) (i : Side), increment γ (shiftBy j h) (retime η τ') i 0 s
      = increment γ (shiftBy j h) η i 0 (τ' s) := by
    intro s i
    unfold increment
    rw [hwalk s i, hwalk 0 i, h0]
  rw [hη'] at H
  refine ae_of_ae_comp τ' (Real.exp (-γ)) (Real.exp_pos _) (fun x y hxy => ?_) _ ?_
  · have hcont : Continuous fun v => Real.exp (γ * fb j (η.η v)) :=
      Real.continuous_exp.comp (continuous_const.mul ((cont_fb j).comp hpr.1))
    have hint : ∀ p q : ℝ, IntervalIntegrable (fun v => Real.exp (γ * fb j (η.η v))) volume p q :=
      fun p q => hcont.intervalIntegrable p q
    rw [hsymm, hsymm, intervalIntegral.integral_interval_sub_left (hint _ _) (hint _ _)]
    have hle : ∫ _ in x..y, Real.exp (-γ) ≤ ∫ v in x..y, Real.exp (γ * fb j (η.η v)) := by
      refine intervalIntegral.integral_mono_on hxy intervalIntegrable_const (hint _ _) fun v _ => ?_
      refine Real.exp_le_exp.2 ?_
      nlinarith [neg_one_le_fb j (η.η v)]
    rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hle
  · filter_upwards [H] with s hs
    unfold Rel at hs ⊢
    rwa [hinc, hinc] at hs

/-! ### The contradiction for one good setting -/

/-- At one good time the two relations cannot both hold for every bump. -/
theorem no_rel (hγ : 0 < γ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) {h : PlaneField} {c : Contour} {u : ℝ} (hu0 : u ≠ 0)
    (hG : GoodWalks γ h c {0, u}) (hz : c.η u ≠ 0) (hz1 : ‖c.η u‖ < 1) (hR : Rel γ a b h c u)
    (hR' : ∀ j, Inside j → Rel γ a b (shiftBy j h) c u) : False := by
  have h0S : (0 : ℝ) ∈ ({0, u} : Set ℝ) := Or.inl rfl
  have huS : u ∈ ({0, u} : Set ℝ) := Or.inr rfl
  obtain ⟨i, hi⟩ : ∃ i : Side, i.select a b ≠ 0 := by
    rcases hab with ha | hb
    · exact ⟨.left, ha⟩
    · exact ⟨.right, hb⟩
  set A := walk (γ ^ 2) c u i with hAdef
  set B := walk (γ ^ 2) c 0 i with hBdef
  set A' := walk (γ ^ 2) c u i.opp with hA'def
  set B' := walk (γ ^ 2) c 0 i.opp with hB'def
  obtain ⟨hne, hm1, hm2⟩ := merger_mem hG h0S huS hu0 i
  rw [← hAdef, ← hBdef] at hne hm1 hm2
  set ν := wallLen γ h A with hν
  -- the ball around the tip
  set z := c.η u with hzdef
  set r := min ‖z‖ (1 - ‖z‖) / 2 with hr
  have hr0 : 0 < r := by
    have : 0 < min ‖z‖ (1 - ‖z‖) := lt_min (norm_pos_iff.2 hz) (by linarith)
    positivity
  have hballin : ∀ w ∈ Metric.ball z r, w ≠ 0 ∧ ‖w‖ < 1 := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have h1 : r < ‖z‖ := by
      have := min_le_left ‖z‖ (1 - ‖z‖)
      have := norm_pos_iff.2 hz
      linarith
    have h2 : r < 1 - ‖z‖ := by
      have := min_le_right ‖z‖ (1 - ‖z‖)
      linarith
    constructor
    · rintro rfl
      rw [zero_sub, norm_neg] at hw
      linarith
    · have := norm_sub_norm_le w z
      linarith
  have hstart : A.run 0 = pt z := (hG.ends u huS i).1
  have hopen : IsOpen (A.run ⁻¹' (pt '' Metric.ball z r)) :=
    (OnePoint.isOpenMap_coe _ Metric.isOpen_ball).preimage (continuous_run A)
  have h0mem : (0 : ℝ) ∈ A.run ⁻¹' (pt '' Metric.ball z r) :=
    ⟨z, Metric.mem_ball_self hr0, hstart.symm⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 hopen 0 h0mem
  -- a point of the walk which the three other walks miss
  have hfull := (hG.common u huS i).2.2.1
  have hpos : 0 < ν (Ioo 0 (min δ (A.merger B).1)) :=
    hfull 0 _ le_rfl (lt_min hδ hm1.1) ((min_le_right _ _).trans hm1.2.le)
  have n1 : ν {s ∈ Ioo 0 (A.merger B).1 | A.run s ∈ B.trace} = 0 := hG.same u huS 0 h0S hu0 i
  have n2 : ν {s ∈ Ioo (0 : ℝ) 1 | A.run s ∈ A'.trace} = 0 := hG.other u huS u huS i
  have n3 : ν {s ∈ Ioo (0 : ℝ) 1 | A.run s ∈ B'.trace} = 0 := hG.other u huS 0 h0S i
  obtain ⟨s0, hs0, hs0n⟩ : ∃ s ∈ Ioo 0 (min δ (A.merger B).1),
      A.run s ∉ B.trace ∧ A.run s ∉ A'.trace ∧ A.run s ∉ B'.trace := by
    by_contra hcon
    refine hpos.ne' (measure_mono_null (fun s hs => ?_) (measure_union_null (measure_union_null n1 n2) n3))
    have h1 : s ∈ Ioo 0 (A.merger B).1 := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
    have h2 : s ∈ Ioo (0 : ℝ) 1 := ⟨hs.1, h1.2.trans hm1.2⟩
    by_cases c1 : A.run s ∈ B.trace
    · exact Or.inl (Or.inl ⟨h1, c1⟩)
    by_cases c2 : A.run s ∈ A'.trace
    · exact Or.inl (Or.inr ⟨h2, c2⟩)
    by_cases c3 : A.run s ∈ B'.trace
    · exact Or.inr ⟨h2, c3⟩
    exact absurd ⟨s, hs, c1, c2, c3⟩ hcon
  obtain ⟨w, hw, hws⟩ : A.run s0 ∈ pt '' Metric.ball z r := by
    refine hδsub ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs0.1]
    exact hs0.2.trans_le (min_le_left _ _)
  set K : Set ℂ := B.finiteTrace ∪ A'.finiteTrace ∪ B'.finiteTrace with hK
  have hKc : IsClosed K := ((isClosed_finiteTrace B).union (isClosed_finiteTrace A')).union (isClosed_finiteTrace B')
  have hwK : w ∉ K := by
    have hw' : pt w = A.run s0 := hws
    rintro ((h1 | h1) | h1)
    · exact hs0n.1 (hw' ▸ h1)
    · exact hs0n.2.1 (hw' ▸ h1)
    · exact hs0n.2.2 (hw' ▸ h1)
  -- the bump
  obtain ⟨ρ0, hρ0, hρ0sub⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.inter Metric.isOpen_ball) w ⟨hwK, hw⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hρ0)
  have hn0 : (0 : ℝ) < 1 / (n + 1) := by positivity
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt w hn0
  set j : ℕ × ℕ := (k, n) with hj
  have hwj : w ∈ Metric.ball (ctr j) (rad j) := hk
  have hsubj : Metric.closedBall (ctr j) (rad j) ⊆ Metric.ball w ρ0 := by
    intro y hy
    rw [Metric.mem_closedBall] at hy
    rw [Metric.mem_ball]
    have h1 : dist (ctr j) w < rad j := by rw [dist_comm]; exact hk
    have h2 : rad j < ρ0 / 2 := hn
    have := dist_triangle y (ctr j) w
    linarith
  have hIn : Inside j := fun y hy => hballin y (hρ0sub (hsubj hy)).2
  have hballK : ∀ y ∈ Metric.ball (ctr j) (rad j), y ∉ K := fun y hy =>
    (hρ0sub (hsubj (Metric.ball_subset_closedBall hy))).1
  have h0ball : (0 : ℂ) ∉ Metric.ball (ctr j) (rad j) := fun h0 =>
    (hIn (Metric.ball_subset_closedBall h0)).1 rfl
  -- the lengths for the changed field
  set φ : Curve → ℝ → ℝ≥0∞ := fun D s => ENNReal.ofReal (Real.exp (γ / 2 * fb j (value (D.run s)))) with hφ
  have hweyl : ∀ t ∈ ({0, u} : Set ℝ), ∀ l : Side, wallLen γ (shiftBy j h) (walk (γ ^ 2) c t l)
      = (wallLen γ h (walk (γ ^ 2) c t l)).withDensity (φ (walk (γ ^ 2) c t l)) :=
    fun t ht l => wallLen_eq (hG.weyl (fb j) (smooth_fb j) t ht l)
  have hone : ∀ D : Curve, D.finiteTrace ⊆ K → φ D = 1 := by
    intro D hD
    funext s
    have h0 : fb j (value (D.run s)) = 0 := by
      refine fb_zero fun hmem => ?_
      have ht := run_mem_trace D s
      cases hrun : D.run s using OnePoint.rec with
      | infty =>
        rw [hrun] at hmem
        exact h0ball hmem
      | coe y =>
        rw [hrun] at hmem ht
        exact hballK y hmem (hD ht)
    simp only [hφ, h0, mul_zero, Real.exp_zero, ENNReal.ofReal_one, Pi.one_apply]
  have hφB : φ B = 1 := hone B (subset_union_left.trans subset_union_left)
  have hφA' : φ A' = 1 := hone A' (subset_union_right.trans subset_union_left)
  have hφB' : φ B' = 1 := hone B' subset_union_right
  -- the other colour does not change
  have hother : increment γ (shiftBy j h) c i.opp 0 u = increment γ h c i.opp 0 u := by
    unfold increment netLen
    rw [← hA'def, ← hB'def, hweyl u huS i.opp, hweyl 0 h0S i.opp, ← hA'def, ← hB'def, hφA', hφB',
      withDensity_one, withDensity_one]
  -- this colour becomes strictly smaller
  have hfin : ν (Icc 0 (A.merger B).1) < ⊤ :=
    (measure_mono Icc_subset_Iic_self).trans_lt ((hG.common u huS i).2.2.2.1 _ hm1.2)
  have hle1 : ∀ s, φ A s ≤ 1 := by
    intro s
    exact ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (fb_nonpos j _)))
  have hcg : Continuous fun s => fb j (value (A.run s)) := by
    have hp : Continuous fun p : OnePoint ℂ => fb j (value p) := by
      refine (OnePoint.continuous_iff _).2 ⟨?_, cont_fb j⟩
      have h0 : fb j (value (OnePoint.infty : OnePoint ℂ)) = 0 := fb_zero h0ball
      rw [h0, coclosedCompact_eq_cocompact]
      exact (compact_fb j).is_zero_at_infty
    exact hp.comp (continuous_run A)
  have hmeas : Measurable (φ A) :=
    (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul hcg))).measurable
  have hlt : ν.withDensity (φ A) (Icc 0 (A.merger B).1) < ν (Icc 0 (A.merger B).1) := by
    set m := (A.merger B).1 with hm
    have hs0neg : fb j (value (A.run s0)) < 0 := by
      rw [← hws]
      exact fb_neg hwj
    obtain ⟨ε, hε, hεsub⟩ := Metric.isOpen_iff.1 (isOpen_Iio.preimage hcg) s0 hs0neg
    have hs0m : s0 < m := hs0.2.trans_le (min_le_right _ _)
    have hsmall : 0 < ν (Ioo s0 (min (s0 + ε) m)) :=
      hfull _ _ hs0.1.le (lt_min (by linarith) hs0m) ((min_le_right _ _).trans hm1.2.le)
    have hsub : Ioo s0 (min (s0 + ε) m) ⊆ Icc 0 m :=
      fun s hs => ⟨hs0.1.le.trans hs.1.le, hs.2.le.trans (min_le_right _ _)⟩
    have hne0 : (ν.restrict (Icc 0 m)) (Ioo s0 (min (s0 + ε) m)) ≠ 0 := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub]
      exact hsmall.ne'
    have hfin1 : ∫⁻ s in Icc 0 m, φ A s ∂ν ≠ ⊤ := by
      refine ne_top_of_le_ne_top hfin.ne ?_
      exact (lintegral_mono hle1).trans_eq (setLIntegral_one _)
    have hstrict := lintegral_strict_mono_of_ae_le_of_ae_lt_on (μ := ν.restrict (Icc 0 m)) (f := φ A)
      (g := fun _ => 1) aemeasurable_const hfin1 (Eventually.of_forall hle1) hne0
      (Eventually.of_forall fun s hs => by
        have hneg : fb j (value (A.run s)) < 0 := by
          refine hεsub ?_
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]
          have := hs.2.trans_le (min_le_left _ _)
          linarith
        refine ENNReal.ofReal_lt_one.2 (Real.exp_lt_one_iff.2 ?_)
        exact mul_neg_of_pos_of_neg (by linarith) hneg)
    rw [withDensity_apply _ measurableSet_Icc]
    exact hstrict.trans_eq (setLIntegral_one _)
  have hthis : increment γ (shiftBy j h) c i 0 u ≠ increment γ h c i 0 u := by
    unfold increment netLen
    rw [← hAdef, ← hBdef, if_neg hne, if_neg hne, hweyl u huS i, hweyl 0 h0S i, ← hAdef, ← hBdef, hφB,
      withDensity_one, ← hν]
    intro e
    have := (ENNReal.toReal_lt_toReal (hlt.trans hfin).ne hfin.ne).2 hlt
    linarith
  have hR1 := hR' j hIn
  unfold Rel at hR1 hR
  refine hthis ?_
  cases i with
  | left =>
    simp only [Side.opp] at hother
    rw [hother] at hR1
    have ha : a ≠ 0 := by simpa [Side.select] using hi
    exact mul_left_cancel₀ ha (by linarith)
  | right =>
    simp only [Side.opp] at hother
    rw [hother] at hR1
    have hb : b ≠ 0 := by simpa [Side.select] using hi
    exact mul_left_cancel₀ hb (by linarith)

/-- The two colours are not proportional. -/
theorem degenerate_false (hγ : γ ∈ Ioo 0 2) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hC : Coupled γ (P0 γ) Prod.fst Prod.snd)
    (H : ∀ᵐ y ∂P0 γ, ∀ᵐ u : ℝ, Rel γ a b y.1 (quantumCurve γ y.1 y.2) u) : False := by
  have := hC.prob
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) :=
    hC.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have hcurve : IsProbabilityMeasure (curveLaw γ) :=
    hC.curve.2 ▸ (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  have hH : ∀ᵐ y ∂P0 γ, ∀ j, Inside j → ∀ᵐ s : ℝ,
      Rel γ a b (shiftBy j y.1) (quantumCurve γ (shiftBy j y.1) y.2) s := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : Inside j
    swap
    · exact Eventually.of_forall fun _ h => absurd h hj
    have hac : (P0 γ).map (Prod.map (shiftBy j) id) ≪ P0 γ := by
      unfold P0
      rw [← Measure.map_prod_map _ _ (measurable_shiftBy j) measurable_id, Measure.map_id]
      exact (ac_bump hγ hj).prod Measure.AbsolutelyContinuous.rfl
    have h1 := ae_of_ae_map ((measurable_shiftBy j).prodMap measurable_id).aemeasurable (hac.ae_le H)
    filter_upwards [h1] with y hy _
    exact hy
  have hatArea : ∀ᵐ y ∂P0 γ, y.2.atArea := by
    have h1 : ∀ᵐ c ∂(P0 γ).map Prod.snd, c.atArea := by
      rw [hC.curve.2]
      exact (curveLaw_good hγ).mono fun c hc => hc.1
    exact ae_of_ae_map hC.curve.1 h1
  have harea : ∀ᵐ y ∂P0 γ, AreaReadings γ (restrictField deletedPlane y.1) := by
    have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
    have h1 : ∀ᵐ h ∂(P0 γ).map Prod.fst, AreaReadings γ (restrictField deletedPlane h) := by
      rw [hC.field.2]
      exact (ae_cone_area hγ hW).mono fun c hc => hc.1
    exact ae_of_ae_map hC.field.1 h1
  obtain ⟨y, h1, h2, h3, h4, h5, h6⟩ := (hH.and (hatArea.and (harea.and
    ((MoT.Pf.S17_N17_3.quantum_clock γ hγ (P0 γ) Prod.fst Prod.snd hC).and ((ae_good_ae hγ hC).and H))))).exists
  obtain ⟨hmt, hpr, -, -, h00, τ, -, hτ0, hτ⟩ := h4
  simp only [eta] at h5
  set c := quantumCurve γ y.1 y.2 with hc
  have hshift : ∀ᵐ u : ℝ, ∀ j, Inside j → Rel γ a b (shiftBy j y.1) c u := by
    refine ae_all_iff.2 fun j => ?_
    by_cases hj : Inside j
    swap
    · exact Eventually.of_forall fun _ h => absurd h hj
    have := rel_shift (a := a) (b := b) h2 h3 ⟨hmt, hpr, τ, hτ0, hτ⟩ hγ.1.le (h1 j hj)
    exact this.mono fun u hu _ => hu
  have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), ‖c.η u‖ < 1 := by
    have : Tendsto (fun u => ‖c.η u‖) (𝓝 0) (𝓝 ‖c.η 0‖) := (hpr.1.norm).tendsto 0
    rw [h00, norm_zero] at this
    exact this.eventually_lt_const one_pos
  obtain ⟨δ, hδ, hδ1⟩ := Metric.eventually_nhds_iff.1 hnear
  have hall : ∀ᵐ u : ℝ, u ≠ 0 ∧ GoodWalks γ y.1 c {0, u} ∧ Rel γ a b y.1 c u ∧
      ∀ j, Inside j → Rel γ a b (shiftBy j y.1) c u := by
    filter_upwards [Measure.ae_ne volume (0 : ℝ), h5, h6, hshift] with u q1 q2 q3 q4
    exact ⟨q1, q2, q3, q4⟩
  have hne : NeBot (ae (volume.restrict (Ioo 0 δ))) := by
    refine ae_neBot.2 (Measure.restrict_eq_zero.not.2 ?_)
    rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.2 hδ).ne'
  obtain ⟨u, ⟨hu0, hG, hR, hR'⟩, huI⟩ :=
    ((ae_restrict_of_ae (s := Ioo 0 δ) hall).and (ae_restrict_mem measurableSet_Ioo)).exists
  have hz : c.η u ≠ 0 := by
    intro e
    have : u ∈ c.η ⁻¹' {c.η 0} := by rw [mem_preimage, mem_singleton_iff, e, h00]
    rw [hG.single 0 (Or.inl rfl)] at this
    exact hu0 this
  have hz1 : ‖c.η u‖ < 1 := by
    refine hδ1 ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos huI.1]
    exact huI.2
  exact no_rel hγ.1 hab hu0 hG hz hz1 hR hR'

end MoT.Pf.S19_N7
