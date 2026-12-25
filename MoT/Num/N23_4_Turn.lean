import IGBlueprint.Lib.N28_4PolarRotate
import IGBlueprint.Lib.N43_3FinMirPre
import IGBlueprint.Lib.N24_3FinSrc
import IGBlueprint.Lib.N24_4Stationary
import IGBlueprint.Lib.KoebeReciprocal
import IGBlueprint.Lib.N28_4FinJoint

/-! # 23.4 (b): the entrance law is invariant under rotations of the plane

Turning the ray by `α` and pulling the field back by `e^{-iα}`, plus the constant `α r / 2π` from the argument in the chart term,
keeps the whole-plane prescription. By 21.3 the joint law of ray and field is therefore invariant. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal Real Classical

namespace MoT.N23.Turn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N43_3Fin IGBlueprint.Lib.N24_5Scale IGBlueprint.Lib.N21_3 IGBlueprint.Lib.N29_2
open IGBlueprint.Lib.N28_4.PolarPieces
open InnerProductSpace (HarmonicAt HarmonicOnNhd)

variable {p : Seed} {e : PlaneRay} {α : ℝ}

/-! ## The turned ray -/

theorem turn_U (α : ℝ) (e : PlaneRay) : ∃ m : ℤ, ∀ t, (turn α e).U t = e.U t + α + 2 * π * m := by
  obtain ⟨m, hm⟩ := N24_4.integer_angle (e.U 0 + α)
  refine ⟨m, fun t => ?_⟩
  show fracTurn (e.U 0 + α) + (e.U t - e.U 0) = _
  rw [hm]; ring

theorem turn_outside {t : ℝ} {z : ℂ} : cis α * z ∈ (turn α e).outside t ↔ z ∈ e.outside t := by
  unfold PlaneRay.outside
  rw [trace_turn, mem_compl_iff, mem_compl_iff, (mul_right_injective₀ (rot_ne α)).mem_set_image]

theorem turn_exterior {t : ℝ} {z : ℂ} : cis α * z ∈ (turn α e).exterior t ↔ z ∈ e.exterior t := by
  show pt (cis α * z) ∈ (turn α e).domain t ↔ pt z ∈ e.domain t
  have h : (turn α e).domain t = rotHomeo α '' e.domain t := by
    unfold PlaneRay.domain; rw [trace_turn, unboundedComp_rotate]
  rw [h, ← rotHomeo_pt]
  exact (rotHomeo α).injective.mem_set_image

theorem turn_loss (z : ℂ) : (turn α e).loss (cis α * z) = e.loss z := by
  unfold PlaneRay.loss; simp only [turn_exterior]

theorem mD (α : ℝ) {w : ℂ} (hw : w ∈ D) : cis α * w ∈ D := by
  have h : w ∈ ball (0 : ℂ) 1 := hw
  show cis α * w ∈ ball (0 : ℂ) 1
  rwa [mem_ball_zero_iff, norm_mul, ArcNonconstancy.norm_cis, one_mul, ← mem_ball_zero_iff]

theorem turn_cancel (z : ℂ) : cis α * (cis (-α) * z) = z := by
  rw [← mul_assoc, rot_mul_neg, one_mul]

theorem turn_pd {w : ℂ} (α : ℝ) (hw : w ∈ (puncDisc : Set ℂ)) : cis α * w ∈ (puncDisc : Set ℂ) :=
  ⟨mD α hw.1, mul_ne_zero (rot_ne α) hw.2⟩

theorem turn_chart (hg : e.generated) (s : ℝ) (w : ℂ) :
    chart ((turn α e).inv s) w = cis α * chart (e.inv s) (cis α * w) := by
  rw [inv_turn hg]
  show value (rotHomeo α (e.inv s (rotHomeo α (pt w)))) = _
  rw [rotHomeo_pt, value_rot]; rfl

theorem inv_value (y : Sph) : value (invert y) = (value y)⁻¹ := by
  induction y using OnePoint.rec with
  | infty => show (0 : ℂ) = (0 : ℂ)⁻¹; rw [inv_zero]
  | coe z =>
    show value (if z = 0 then pole else pt z⁻¹) = z⁻¹
    split
    · rename_i h; subst h; rw [inv_zero]; rfl
    · rfl

theorem turn_recip (hg : e.generated) (s : ℝ) (w : ℂ) :
    recipChart ((turn α e).inv s) w = cis (-α) * recipChart (e.inv s) (cis α * w) := by
  have h : ∀ (f : SphereMap) (x : ℂ), recipChart f x = (chart f x)⁻¹ := fun f x => inv_value _
  rw [h, h, turn_chart hg, mul_inv, rot_of_neg]

theorem rec_of (hg : e.generated) (s : ℝ) : reciprocalDisk (e.trace s) s (e.inv s) := (N74_1Ray.atTip_of_generated hg s).1

/-! ### The logarithms -/

theorem turn_denQ (hg : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ D) : denQ (turn α e) s w = denQ e s (cis α * w) := by
  have h0 := rec_of hg s
  have h1 := rec_of (turn_generated (α := α) hg) s
  by_cases hz : w = 0
  · subst hz; rw [mul_zero, (denQ_props h1).2.2, (denQ_props h0).2.2]
  unfold denQ
  rw [dslope_of_ne _ hz, dslope_of_ne _ (mul_ne_zero (rot_ne α) hz), slope_def_field, slope_def_field, recipChart_zero h1,
    recipChart_zero h0, turn_recip hg]
  simp only [sub_zero]
  have ha := rot_ne α
  rw [rot_of_neg α]; field_simp

theorem turn_denL (hg : e.generated) (s : ℝ) {w : ℂ} (hw : w ∈ D) : denL (turn α e) s w = denL e s (cis α * w) := by
  have hR := differentiableOn_recipChart (rec_of hg s) (N21_3.zero_mem_trace e s)
  have h1 := (hR.differentiableAt (isOpen_ball.mem_nhds (mD α hw))).hasDerivAt
  have h3 : HasDerivAt (fun x => cis α * x) (cis α) w := by simpa using (hasDerivAt_id w).const_mul (cis α)
  have h2 := (h1.comp w h3).const_mul (cis (-α))
  have h4 := h2.congr_of_eventuallyEq (.of_forall fun x => turn_recip (α := α) hg s x)
  have ha := rot_ne α
  unfold denL
  rw [h4.deriv, rot_of_neg]
  field_simp

theorem turn_logs (hg : e.generated) (s : ℝ) :
    (∀ w ∈ D, extQ (turn α e) s w = extQ e s (cis α * w)) ∧ ∀ w ∈ D, extL (turn α e) s w = extL e s (cis α * w) := by
  have h0 := rec_of hg s
  have h1 := rec_of (turn_generated (α := α) hg) s
  have cs : ∀ {f : ℂ → ℂ}, ContinuousOn f D → ContinuousOn (fun w => f (cis α * w)) D := fun hf =>
    hf.comp (continuous_const.mul continuous_id).continuousOn fun w hw => mD α hw
  refine ⟨eq_of_exp_eq_on_D (differentiableOn_extDisc h1 (extLog_Q_spec h1).1 (extLog_Q_spec h1).2.1).continuousOn
    (cs (differentiableOn_extDisc h0 (extLog_Q_spec h0).1 (extLog_Q_spec h0).2.1).continuousOn) (fun w hw => ?_)
    (by simp [extQ, extDisc_zero]), eq_of_exp_eq_on_D (differentiableOn_extDisc h1 (extLog_L_spec h1).1 (extLog_L_spec h1).2.1).continuousOn
    (cs (differentiableOn_extDisc h0 (extLog_L_spec h0).1 (extLog_L_spec h0).2.1).continuousOn) (fun w hw => ?_)
    (by simp [extL, extDisc_zero])⟩
  · refine (N21_2Fin.exp_extQ_eq h1 hw).trans ?_
    rw [turn_denQ hg s hw]
    exact (N21_2Fin.exp_extQ_eq h0 (mD α hw)).symm
  · refine (N21_2Fin.exp_extL_eq h1 hw).trans ?_
    rw [turn_denL hg s hw]
    exact (N21_2Fin.exp_extL_eq h0 (mD α hw)).symm

theorem turn_jCoord (hg : e.generated) {s : ℝ} {z : ℂ} (hz : z ∈ e.exterior s) :
    (turn α e).jCoord s (cis α * z) = cis (-α) * e.jCoord s z := by
  have hf := rec_of hg s
  rw [← exterior_eq hf] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  rw [jCoord_chart hf hw]
  have h2 : chart ((turn α e).inv s) (cis (-α) * w) = cis α * chart (e.inv s) w := by
    rw [turn_chart hg, turn_cancel]
  rw [← h2, jCoord_chart (rec_of (turn_generated hg) s) (turn_pd _ hw)]

theorem turn_chartTerm (hg : e.generated) {s : ℝ} {z : ℂ} (hz : z ∈ e.exterior s) :
    (turn α e).chartTerm p s (cis α * z) = e.chartTerm p s z := by
  have hf := rec_of hg s
  rw [← exterior_eq hf] at hz
  obtain ⟨w, hw, rfl⟩ := hz
  have hw' := turn_pd (-α) hw
  have h2 : chart ((turn α e).inv s) (cis (-α) * w) = cis α * chart (e.inv s) w := by
    rw [turn_chart hg, turn_cancel]
  have hq := (turn_logs (α := α) hg s).1 _ hw'.1
  have hl := (turn_logs (α := α) hg s).2 _ hw'.1
  rw [turn_cancel] at hq hl
  have hq' : ∀ (u : PlaneRay) {x : ℂ}, x ≠ 0 → extQ u s x =
      u.extLog s (fun x => x * u.jCoord s x / Real.exp s) (chart (u.inv s) x) := fun u _ hx => extDisc_of_ne _ hx
  have hl' : ∀ (u : PlaneRay) {x : ℂ}, x ≠ 0 → extL u s x =
      u.extLog s (fun x => -x ^ 2 * deriv (u.jCoord s) x / Real.exp s) (chart (u.inv s) x) := fun u _ hx => extDisc_of_ne _ hx
  rw [← h2]
  simp only [PlaneRay.chartTerm]
  rw [← hq' _ hw'.2, ← hl' _ hw'.2, ← hq' _ hw.2, ← hl' _ hw.2, hq, hl]

/-! ### The harmonic term and the mean -/

theorem cis_turned (u : ℝ) (m : ℤ) : cis (u + α + 2 * π * m) = cis u * cis α := by
  rw [N21_2.cis_add, N21_2.cis_int, mul_one, N21_2.cis_add]

theorem turn_ext (hp : p.good) (hg : e.generated) :
    ∃ n : ℤ, ∀ s, ∀ z ∈ e.exterior s,
      (turn α e).extMean p s (cis α * z) = e.extMean p s z + α * p.r / (2 * π) + n * p.r := by
  obtain ⟨m, hm⟩ := turn_U α e
  refine ⟨m, fun s z hz => ?_⟩
  have hV : (turn α e).V s = e.V s + α + 2 * π * m := by
    show (turn α e).U s + e.X s = e.U s + e.X s + α + 2 * π * m
    rw [hm]; ring
  have h1 : ∀ u : ℝ, cis (-α) * e.jCoord s z * cis (u + α + 2 * π * m) = e.jCoord s z * cis u := fun u => by
    rw [cis_turned]
    linear_combination (e.jCoord s z * cis u) * rot_neg_mul α
  have hs : Real.sqrt p.q ≠ 0 := (Real.sqrt_pos.2 hp.1).ne'
  unfold PlaneRay.extMean PlaneRay.lifted
  rw [turn_jCoord hg hz, turn_chartTerm hg hz, hm, hV, N24_4.turn_harmonic, N24_4.turn_harmonic, h1 (e.U s), h1 (e.V s)]
  unfold Seed.r
  rw [show lam p.q = π / Real.sqrt p.q from rfl]
  have := Real.pi_ne_zero
  field_simp
  ring

theorem harm_rot {m : ℂ → ℝ} {z a : ℂ} (hm : HarmonicAt m (a * z)) : HarmonicAt (fun x => m (a * x)) z := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.1 (InnerProductSpace.isOpen_setOfPred_harmonicAt (f := m)) _ hm
  have hmR : HarmonicOnNhd m (ball (a * z) R) := fun x hx => hball hx
  obtain ⟨F, hF, hFre⟩ := hmR.exists_analyticOnNhd_ball_re_eq
  have hev : ∀ᶠ x in 𝓝 z, a * x ∈ ball (a * z) R :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hR))
  have hG : AnalyticAt ℂ (fun x => F (a * x)) z :=
    (hF (a * z) (mem_ball_self hR)).comp (f := fun x => a * x) (analyticAt_const.mul analyticAt_id)
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hG.harmonicAt_re
  filter_upwards [hev] with x hx
  exact hFre hx

theorem turn_mean (hp : p.good) (hg : e.generated) {s : ℝ} (hB : e.hasBanks p s) :
    ∃ n : ℤ, ∀ z ∈ e.outside s, (turn α e).mean p s (cis α * z) = e.mean p s z + α * p.r / (2 * π) + n * p.r ∧
      (z ∉ e.exterior s → Tendsto (fun t => (turn α e).extMean p t (cis α * z)) (𝓝[<] ((turn α e).loss (cis α * z)))
        (𝓝 ((turn α e).mean p s (cis α * z)))) := by
  obtain ⟨n, h⟩ := turn_ext (α := α) hp hg
  refine ⟨n, fun z hz => ?_⟩
  by_cases hx : z ∈ e.exterior s
  · refine ⟨?_, fun H => (H hx).elim⟩
    simp only [PlaneRay.mean, ite_eq_left hx, ite_eq_left (turn_exterior.2 hx : cis α * z ∈ (turn α e).exterior s)]
    exact h s z hx
  have hz0 : z ≠ 0 := fun h0 => hz (h0.symm ▸ N21_3.zero_mem_trace _ _)
  have ht := hB.2 _ ⟨hz, hx⟩
  have hlim : Tendsto (fun t => (turn α e).extMean p t (cis α * z)) (𝓝[<] ((turn α e).loss (cis α * z)))
      (𝓝 (e.mean p s z + α * p.r / (2 * π) + n * p.r)) := by
    rw [turn_loss]
    refine ((ht.add tendsto_const_nhds).add tendsto_const_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t hlt
    exact (h t z (N24_4.exterior_before hg hlt hz0)).symm
  have heq : (turn α e).mean p s (cis α * z) = e.mean p s z + α * p.r / (2 * π) + n * p.r := by
    rw [PlaneRay.mean, ite_eq_right (mt turn_exterior.1 hx)]
    exact hlim.limUnder_eq
  exact ⟨heq, fun _ => by rw [heq]; exact hlim⟩

theorem turn_banks (hp : p.good) (hg : e.generated) {s : ℝ} (hB : e.hasBanks p s) :
    (turn α e).hasBanks p s ∧ ∃ n : ℤ, ∀ z ∈ (turn α e).outside s,
      (turn α e).mean p s z = e.mean p s (cis (-α) * z) + α * p.r / (2 * π) + n * p.r := by
  obtain ⟨n, h⟩ := turn_mean (α := α) hp hg hB
  have hout : ∀ {z}, z ∈ (turn α e).outside s → cis (-α) * z ∈ e.outside s := fun {z} hz => by
    rw [← turn_outside (α := α), turn_cancel]; exact hz
  have h' : ∀ z ∈ (turn α e).outside s,
      (turn α e).mean p s z = e.mean p s (cis (-α) * z) + α * p.r / (2 * π) + n * p.r := fun z hz => by
    have := (h _ (hout hz)).1
    rwa [turn_cancel] at this
  refine ⟨⟨fun z hz => ?_, fun z hz => ?_⟩, n, h'⟩
  · have hgen := turn_generated (α := α) hg s
    have ho := (isClosed_trace _ s hgen.1 hgen.2.2.1).isOpen_compl
    have hloc : (fun x => e.mean p s (cis (-α) * x) + α * p.r / (2 * π) + n * p.r) =ᶠ[𝓝 z] (turn α e).mean p s :=
      (ho.eventually_mem hz).mono fun w hw => (h' w hw).symm
    refine (InnerProductSpace.harmonicAt_congr_nhds hloc).1 ?_
    exact ((harm_rot (hB.1 _ (hout hz))).add (InnerProductSpace.harmonicAt_const _)).add (InnerProductSpace.harmonicAt_const _)
  · have h1 := (h _ (hout hz.1)).2 fun h2 => hz.2 (by
      have h3 := (turn_exterior (α := α)).2 h2
      rwa [turn_cancel] at h3)
    rwa [turn_cancel] at h1

/-! ### The labels -/

theorem old_shift {a b : PlaneRay} (c : ℝ) (hU : ∀ u, b.U u = a.U u + c) {s t x y : ℝ} (h : b.oldPoint s t x y) :
    a.oldPoint s t x y := by
  obtain ⟨g, hx, hy, hg⟩ := h
  have hG : ∀ u, g u + c + a.U u = g u + b.U u := fun u => by rw [hU]; ring
  refine ⟨fun u => g u + c, (hG s).trans hx, (hG t).trans hy, fun u hu => ?_⟩
  obtain ⟨h1, h2⟩ := hg u hu
  simp only [hG u]
  exact ⟨h1, h2.add_const c⟩

theorem turn_old {s t x y : ℝ} : (turn α e).oldPoint s t x y ↔ e.oldPoint s t x y := by
  obtain ⟨m, hm⟩ := turn_U α e
  refine ⟨old_shift (α + 2 * π * m) fun u => by rw [hm]; ring,
    old_shift (-(α + 2 * π * m)) fun u => by rw [hm]; ring⟩

theorem turn_coherent {T : ℝ} (h : e.coherentTo T) : (turn α e).coherentTo T :=
  fun s t hst ht x y hxy => h s t hst ht x y (turn_old.1 hxy)

theorem turn_passive {T : ℝ} (h : e.passiveTo T) : (turn α e).passiveTo T := by
  refine ⟨turn_coherent h.1, fun s t hst ht => ?_⟩
  have h1 := h.2 s t hst ht
  simp only [turn_old]
  exact h1

theorem turn_admissible (h : e.admissible) : (turn α e).admissible :=
  ⟨turn_zero_fixed α e, fun T => ⟨turn_generated (fun T => (h.2 T).1) T, turn_coherent (h.2 T).2⟩⟩

theorem turn_canonical (h : e.canonical) : (turn α e).canonical :=
  ⟨turn_zero_fixed α e, fun T => ⟨turn_generated (fun T => (h.2 T).1) T, turn_passive (h.2 T).2⟩⟩

/-! ## The turned field -/

/-- The field `H(e^{-iα} ·) + α r / 2π` modulo the period. -/
def fld (p : Seed) (α : ℝ) (h : WPField p.r) : WPField p.r :=
  h.inChart ⊤ (fun z => cis (-α) * z) (fun _ => α * p.r / (2 * π))

/-- The turned pair. -/
def tn (p : Seed) (α : ℝ) (x : PlanePair p) : PlanePair p := (turn α x.1, fld p α x.2)

theorem measurable_fld (hp : p.good) : Measurable (fld p α) :=
  N24_5.measurable_inChart_scale (N21_2.seed_r_pos hp) (rot_ne _) _

theorem measurable_tn (hp : p.good) : Measurable (tn p α) :=
  ((measurable_turn α).comp measurable_fst).prodMk ((measurable_fld hp).comp measurable_snd)

theorem pull_apply (α c : ℝ) (h : PlaneField) (φ : PlaneTest) :
    pullAdd ⊤ (fun z => cis α * z) (fun _ => c) h φ = h (N24_5.push (rot_ne α) φ) + c * mass φ :=
  N24_5.pullAdd_scale_apply (rot_ne α) c h φ

theorem push_cancel {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a * b = 1) (hna : ‖a‖ = 1) (hnb : ‖b‖ = 1) (φ : PlaneTest) :
    N24_5.push ha (N24_5.push hb φ) = φ := by
  ext w
  rw [N24_5.push_apply, N24_5.push_apply, hna, hnb]
  simp only [one_pow, div_one]
  rw [div_div, hab, div_one]

theorem fld_undo (hp : p.good) (h : WPField p.r) : fld p (-α) (fld p α h) = h := by
  have hr := N21_2.seed_r_pos hp
  have key : ∀ (g : PlaneField), pullAdd ⊤ (fun z => cis (- -α) * z) (fun _ => -α * p.r / (2 * π))
      (pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => α * p.r / (2 * π)) g) = g := fun g => by
    refine N21_2Fin.fld_ext fun φ => ?_
    rw [pull_apply, pull_apply, N24_5.mass_push,
      push_cancel (rot_ne (-α)) (rot_ne (- -α)) (by rw [neg_neg, rot_neg_mul]) (ArcNonconstancy.norm_cis _)
        (ArcNonconstancy.norm_cis _)]
    ring
  have comm : ∀ (g : PlaneField) (m : ℝ), pullAdd ⊤ (fun z => cis (- -α) * z) (fun _ => -α * p.r / (2 * π)) (shift g m) =
      shift (pullAdd ⊤ (fun z => cis (- -α) * z) (fun _ => -α * p.r / (2 * π)) g) m := fun g m => by
    refine N21_2Fin.fld_ext fun φ => ?_
    rw [N21_2.shift_apply, pull_apply, pull_apply, N21_2.shift_apply, N24_5.mass_push]
    ring
  obtain ⟨m, hm⟩ := IGBlueprint.Lib.N28_4Fin.rep_reduce_ex hr (pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => α * p.r / (2 * π)) h.rep)
  have e1 : (fld p α h).rep = shift (pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => α * p.r / (2 * π)) h.rep) (m * p.r) := hm
  show reduceField p.r (pullAdd ⊤ (fun z => cis (- -α) * z) (fun _ => -α * p.r / (2 * π)) (fld p α h).rep) = h
  rw [e1, comm, key, IGBlueprint.Lib.N28_4Fin.reduce_shift_int]
  exact N21_2.reduce_rep hr h

theorem tn_tn (hp : p.good) {x : PlanePair p} (h : x.1.normalized) : tn p (-α) (tn p α x) = x :=
  Prod.ext (turn_turn_neg α h) (fld_undo hp x.2)

variable {J : Measure (PlanePair p)}

theorem tn_mp (hp : p.good) (J : Measure (PlanePair p)) : MeasurePreserving (tn p α) J (J.map (tn p α)) :=
  ⟨measurable_tn hp, rfl⟩

theorem tn_back (hp : p.good) (h : ∀ᵐ x ∂J, x.1.normalized) : MeasurePreserving (tn p (-α)) (J.map (tn p α)) J := by
  refine ⟨measurable_tn hp, ?_⟩
  rw [Measure.map_map (measurable_tn hp) (measurable_tn hp)]
  have hi : tn p (-α) ∘ tn p α =ᵐ[J] id := h.mono fun x hx => tn_tn hp hx
  rw [Measure.map_congr hi, Measure.map_id]

theorem tn_undo (hp : p.good) (J : Measure (PlanePair p)) : ∀ᵐ y ∂J.map (tn p α), tn p α (tn p (-α) y) = y := by
  have hn : ∀ᵐ y ∂J.map (tn p α), y.1.normalized :=
    (ae_map_iff (measurable_tn hp).aemeasurable (measurable_fst N24_4.measurableSet_normalized)).2
      (Eventually.of_forall fun x => turn_zero_fixed α x.1)
  refine hn.mono fun y hy => ?_
  have h := tn_tn (α := -α) hp hy
  rwa [neg_neg] at h

/-! ### The record and the clocks -/

def chPast (α : ℝ) (h : ℝ → ℂ × ℝ × ℂ) (s : ℝ) : ℂ × ℝ × ℂ := (cis α * (h s).1, (h s).2.1, cis α * (h s).2.2)

theorem measurable_chPast (α : ℝ) : Measurable (chPast α) := by
  refine Measurable.of_eval fun s => ?_
  have h := measurable_pi_apply (X := fun _ : ℝ => ℂ × ℝ × ℂ) s
  exact (h.fst.const_mul _).prodMk (h.snd.fst.prodMk (h.snd.snd.const_mul _))

theorem past_turned (e : PlaneRay) (s : ℝ) : (turn α e).past s = chPast α (e.past s) := by
  funext t
  unfold PlaneRay.past chPast
  dsimp only
  rw [cis_turnU]
  rfl

theorem fst_tn (hp : p.good) (J : Measure (PlanePair p)) :
    MeasurePreserving (turn α) (J.map Prod.fst) ((J.map (tn p α)).map Prod.fst) := by
  refine ⟨measurable_turn α, ?_⟩
  rw [Measure.map_map (measurable_turn α) measurable_fst, Measure.map_map measurable_fst (measurable_tn hp)]
  rfl

theorem stop_turned (hp : p.good) {τ : PlaneRay → ℝ} (hτ : RecordStop ((J.map (tn p α)).map Prod.fst) PlaneRay.past τ) :
    RecordStop (J.map Prod.fst) PlaneRay.past fun e => τ (turn α e) := by
  refine ⟨hτ.1.comp_quasiMeasurePreserving (fst_tn hp J).quasiMeasurePreserving, fun t => ?_⟩
  exact N24_4.pull_known (fst_tn hp J) (fun e => e.past t) (fun e => e.past t) (chPast α) (measurable_chPast α)
    (.of_forall fun e => past_turned e t) (hτ.2 t)

theorem records_turned (hp : p.good) (hJ : ∀ᵐ x ∂J, x.1.normalized) (τ : PlaneRay → ℝ) :
    let F := fun x : PlanePair p => x.1.record p.ρ (τ (turn α x.1))
    let G := fun x : PlanePair p => x.1.record p.ρ (τ x.1)
    let Q := J.map (tn p α)
    Measurable[readSigma J F, readSigma Q G] (tn p α) ∧ Measurable[readSigma Q G, readSigma J F] (tn p (-α)) := by
  intro F G Q
  refine ⟨N24_4.read_change (tn_mp hp J) F G (rotRec α p.ρ) (measurable_rotRec _ _) (.of_forall fun x => record_turn _ _ _ _),
    N24_4.read_change (tn_back hp hJ) G F (rotRec (-α) p.ρ) (measurable_rotRec _ _) ?_⟩
  filter_upwards [tn_undo hp J] with y hy
  have he : turn α (turn (-α) y.1) = y.1 := congrArg Prod.fst hy
  show (turn (-α) y.1).record p.ρ (τ (turn α (turn (-α) y.1))) = rotRec (-α) p.ρ (y.1.record p.ρ (τ y.1))
  rw [he, record_turn]

/-! ### The Green covariance -/

theorem green_turned (hg : e.generated) (s : ℝ) (φ : PlaneTest) :
    greenCov (e.outside s) (N24_5.push (rot_ne (-α)) φ) (N24_5.push (rot_ne (-α)) φ) =
      greenCov ((turn α e).outside s) φ φ := by
  have hK : IsClosed (e.trace s) := isClosed_trace _ s (hg s).1 (hg s).2.2.1
  have hg' := turn_generated (α := α) hg s
  have hK' : IsClosed ((turn α e).trace s) := isClosed_trace _ s hg'.1 hg'.2.2.1
  have hb := N24_5.bij_scale (rot_ne (-α))
  have hKK : ∀ z ∈ points (⊤ : Window), cis (-α) * z ∈ e.trace s ↔ z ∈ (turn α e).trace s := fun z _ => by
    have h := turn_outside (α := α) (e := e) (t := s) (z := cis (-α) * z)
    rw [turn_cancel] at h
    exact (not_iff_not.1 h).symm
  have h := N24_3Fin.green_push (U := ⊤) (V := ⊤) (g := fun z => cis (-α) * z) hb.1 hb.2 hK hK' hKK
    (N21_2Fin.isPush_confPushTest hb φ) (N21_2Fin.isPush_confPushTest hb φ)
  have hu : points (⊤ : Window) = univ := rfl
  rw [hu, ← compl_eq_univ_diff, ← compl_eq_univ_diff] at h
  exact h

theorem green_tn (hp : p.good) [IsProbabilityMeasure J] (hJ : ∀ᵐ x ∂J, x.1.admissible) (τ : PlaneRay → ℝ)
    {M : PlanePair p → PlaneField}
    (hG : ModGreenGiven J (readSigma J fun x : PlanePair p => x.1.record p.ρ (τ (turn α x.1))) Prod.snd M
      fun x => x.1.outside (τ (turn α x.1))) :
    ModGreenGiven (J.map (tn p α)) (readSigma (J.map (tn p α)) fun x : PlanePair p => x.1.record p.ρ (τ x.1)) Prod.snd
      (fun y => pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => α * p.r / (2 * π)) (M (tn p (-α) y)))
      fun y => y.1.outside (τ y.1) := by
  have hr := N21_2.seed_r_pos hp
  have hn : ∀ᵐ x ∂J, x.1.normalized := hJ.mono fun _ h => h.1
  have hS := tn_back (α := α) hp hn
  obtain ⟨hTm, hSm⟩ := records_turned (α := α) hp hn τ
  have hQ : IsProbabilityMeasure (J.map (tn p α)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_tn hp).aemeasurable).2 inferInstance
  have hmap := N24_5.measurable_pullAdd_scale (rot_ne (-α)) (α * p.r / (2 * π))
  refine ⟨hmap.comp_aemeasurable (hG.1.comp_quasiMeasurePreserving hS.quasiMeasurePreserving),
    fun B hB => N24_4.known_comp hS hSm (hG.2.1 _ (hmap hB)), fun φ hφ => ?_⟩
  set ψ : PlaneTest := N24_5.push (rot_ne (-α)) φ with hψd
  have hψ : resonant p.r ψ := by simpa only [hψd, resonant, N24_5.mass_push] using hφ
  have hf : Integrable (fun x : PlanePair p => x.2.character ψ) J := by
    refine (integrable_const (1 : ℝ)).mono' ((N21_2.measurable_character hr hψ).comp measurable_snd).aestronglyMeasurable ?_
    exact .of_forall fun x => (Lib.norm_cis _).le
  set a : ℂ := cis (α * p.r / (2 * π) * mass φ) with had
  have herr : (fun y : PlanePair p => y.2.character φ) =ᵐ[J.map (tn p α)]
      a • ((fun x : PlanePair p => x.2.character ψ) ∘ tn p (-α)) := by
    filter_upwards [tn_undo hp J] with y hy
    have h1 : fld p α (tn p (-α) y).2 = y.2 := congrArg Prod.snd hy
    calc y.2.character φ = (fld p α (tn p (-α) y).2).character φ := by rw [h1]
      _ = (tn p (-α) y).2.character ψ * a := N24_4.scale_character (rot_ne (-α)) _ hr hφ _
      _ = a * (tn p (-α) y).2.character ψ := mul_comm _ _
  refine (condExp_congr_ae herr).trans ((condExp_smul a _ _).trans ?_)
  have hcc := N24_4.cond_change (N21_3.readSigma_le J _) (N21_3.readSigma_le _ _) (tn_mp hp J) hS hTm hSm
    (hn.mono fun x hx => tn_tn hp hx) hf
  filter_upwards [hcc, tn_undo (α := α) hp J, hS.quasiMeasurePreserving.ae (hG.2.2 _ hψ),
    hS.quasiMeasurePreserving.ae hJ] with y h0 hy h hadm
  have h1 : turn α (tn p (-α) y).1 = y.1 := congrArg Prod.fst hy
  have hgen : (tn p (-α) y).1.generated := fun T => (hadm.2 T).1
  have hgr := green_turned (α := α) hgen (τ y.1) φ
  rw [h1] at hgr h
  rw [Pi.smul_apply, h0]
  show a * _ = _
  rw [Function.comp_apply, h, hψd, hgr, had, N24_4.phase_gaussian, pull_apply]

/-- **The turned prescription.** -/
theorem pre_tn (hp : p.good) (hJ : PlanePrescription p J) : PlanePrescription p (J.map (tn p α)) := by
  have := hJ.1
  have hr := N21_2.seed_r_pos hp
  have hnorm : ∀ᵐ x ∂J, x.1.normalized := hJ.2.2.1.mono fun _ h => h.1
  have hS := tn_back (α := α) hp hnorm
  have hback : ∀ᵐ y ∂J.map (tn p α), y.1 = turn α (tn p (-α) y).1 :=
    (tn_undo hp J).mono fun y hy => (congrArg Prod.fst hy).symm
  refine ⟨(Measure.isProbabilityMeasure_map_iff (measurable_tn hp).aemeasurable).2 hJ.1, ?_, ?_, fun τ hτ => ?_⟩
  · rw [Measure.map_map measurable_snd (measurable_tn hp)]
    have h := N24_4.isWPField_scale (rot_ne (-α)) (α * p.r / (2 * π)) hr hJ.2.1
    rw [Measure.map_map (N24_5.measurable_inChart_scale hr (rot_ne _) _) measurable_snd] at h
    exact h
  · filter_upwards [hback, hS.quasiMeasurePreserving.ae hJ.2.2.1] with y h1 h2
    rw [h1]; exact turn_admissible h2
  intro G
  obtain ⟨M, hM, hG⟩ := hJ.2.2.2 _ (stop_turned hp hτ)
  refine ⟨fun y => pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => α * p.r / (2 * π)) (M (tn p (-α) y)), ?_,
    green_tn hp hJ.2.2.1 τ hG⟩
  filter_upwards [hback, hS.quasiMeasurePreserving.ae hM, hS.quasiMeasurePreserving.ae hJ.2.2.1] with y h1 ⟨h2, n, h3⟩ h4
  set x := tn p (-α) y with hx
  have hgen : x.1.generated := fun T => (h4.2 T).1
  rw [← h1] at h2 h3
  obtain ⟨hb, k, hk⟩ := turn_banks (α := α) hp hgen h2
  rw [← h1] at hb hk
  refine ⟨hb, n - k, fun φ hφ => ?_⟩
  set s := τ y.1 with hs
  have hsupp : tsupport (N24_5.push (rot_ne (-α)) φ : ℂ → ℝ) ⊆ x.1.outside s := by
    intro z hz
    have h5 : (N24_5.push (rot_ne (-α)) φ : ℂ → ℝ) = (φ : ℂ → ℝ) ∘ (Homeomorph.mulLeft₀ (cis α) (rot_ne α)) := by
      funext w
      rw [N24_5.push_apply, ArcNonconstancy.norm_cis, one_pow, div_one, rot_of_neg, div_inv_eq_mul, mul_comm]
      rfl
    rw [h5, tsupport_comp_eq_preimage] at hz
    have h6 := hφ hz
    rw [h1] at h6
    exact turn_outside.1 h6
  rw [pull_apply, h3 _ hsupp]
  have hint : ∫ z, (x.1.mean p s z + n * p.r) * N24_5.push (rot_ne (-α)) φ z =
      ∫ w, (x.1.mean p s (cis (-α) * w) + n * p.r) * φ w := by
    let R : ℂ ≃ₗᵢ[ℝ] ℂ := rotation (Circle.exp (-α))
    have hR : ∀ w, R w = cis (-α) * w := fun w => rfl
    have h7 := R.measurePreserving.integral_comp R.toHomeomorph.measurableEmbedding
      (fun z => (x.1.mean p s z + n * p.r) * N24_5.push (rot_ne (-α)) φ z)
    rw [← h7]
    refine integral_congr_ae (.of_forall fun w => ?_)
    dsimp only
    rw [hR, N24_5.push_apply, ArcNonconstancy.norm_cis, one_pow, div_one, mul_div_cancel_left₀ _ (rot_ne _)]
  rw [hint]
  have hcont : ContinuousOn (fun w => y.1.mean p s w) (y.1.outside s) := fun w hw =>
    (hb.1 w hw).1.continuousAt.continuousWithinAt
  have hopen : IsOpen (y.1.outside s) := by
    have hg2 : y.1.generated := h1 ▸ turn_generated hgen
    exact (isClosed_trace _ s (hg2 s).1 (hg2 s).2.2.1).isOpen_compl
  have hint1 : Integrable fun w => y.1.mean p s w * φ w := by
    have h8 : Continuous fun w => y.1.mean p s w * φ w := by
      refine continuous_of_tsupport fun w hw => ?_
      have h9 : w ∈ tsupport (φ : ℂ → ℝ) := tsupport_mul_subset_right hw
      exact ((hcont.continuousAt (hopen.mem_nhds (hφ h9))).mul φ.continuous.continuousAt)
    exact h8.integrable_of_hasCompactSupport (φ.hasCompactSupport.mul_left)
  have hint2 : Integrable fun w => (φ : ℂ → ℝ) w := φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have h10 : ∀ w, (x.1.mean p s (cis (-α) * w) + n * p.r) * φ w =
      (y.1.mean p s w + (n - k : ℤ) * p.r) * φ w - α * p.r / (2 * π) * φ w := by
    intro w
    by_cases hw : w ∈ tsupport (φ : ℂ → ℝ)
    · rw [hk w (hφ hw)]; push_cast; ring
    · rw [image_eq_zero_of_notMem_tsupport hw]; ring
  have h11 : Integrable fun w => (y.1.mean p s w + (n - k : ℤ) * p.r) * φ w := by
    simp only [add_mul]
    exact hint1.add (hint2.const_mul _)
  rw [integral_congr_ae (.of_forall h10), integral_sub h11 (hint2.const_mul _), integral_const_mul]
  show _ - _ * mass φ + _ * mass φ = _
  ring

/-- **The entrance law is invariant under rotations.** -/
theorem turn_entrance (hp : p.good) (α : ℝ) : MeasurePreserving (tn p α) (entrance p) (entrance p) := by
  have hJ := N24_5.isEntrance hp
  have hc : ∀ᵐ y ∂(entrance p).map (tn p α), y.1.canonical := by
    have h1 := (tn_back (α := α) hp (hJ.2.1.2.2.1.mono fun _ h => h.1)).quasiMeasurePreserving.ae hJ.2.2.1
    filter_upwards [h1, tn_undo hp (entrance p)] with y h2 h3
    have h4 : turn α (tn p (-α) y).1 = y.1 := congrArg Prod.fst h3
    exact h4 ▸ turn_canonical h2
  exact ⟨measurable_tn hp, (n21_3 p hp _ (pre_tn hp hJ.2.1)).2.1 (Or.inr hc)⟩

end MoT.N23.Turn
