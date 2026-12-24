/-
Node 19.N19.4b, assembly, first part: which wall each translate gives, and the arc from the tip.

In the logarithmic chart of a block the two walls which leave the tip are the parts over the block of two boundary lines
of the walk.  The shifts at which the two lifts of the curve of the chart share arcs give these two walls, one of each
colour.  The lift of the walk from the tip, pulled back by the chart, is an arc whose part in the open half-plane is the
shared set of the lifts.
-/
import MoT.Pf.S19_N19_4bF
import MoT.Pf.S19_N19_4b
import MoT.Pf.S19_N19_4b
import MoT.Pf.S19_N19_4e
import IGBlueprint.Lib.N24_5RayCore

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric
open scoped Real ComplexConjugate

namespace MoT.Pf.S19_N19_4bG

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N29_1 (ProperLine)
open IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N34_4
open MoT
open MoT.S19 (chartSide)
open MoT.Pf.S19_N19_4bA MoT.Pf.S19_N19_4bC MoT.Pf.S19_N19_4bD MoT.Pf.S19_N19_4bE MoT.Pf.S19_N19_4bF
open MoT.Pf.S19_N19_4e (Light)

/-! ## The walls of the two colours -/

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S : Set ℂ} {v : ℂ} {d n m : ℤ}
variable {f : SphereMap} {V : Region} {z : ℂ} {F : ℂ → ℂ}

lemma image_turn (hF : LogChart f V z v F) (sub : left ⊆ dom f z) {R : Set ℂ} (hR : R ⊆ left) {a : PlaneRay}
    {n : ℤ} (h : F '' R = range (line a n) ∩ logSet V v) (j : ℤ) :
    F '' ((fun q => q + turn j) '' R) = range (line a (n + j)) ∩ logSet V v := by
  have h1 : F '' ((fun q => q + turn j) '' R) = (fun q => q + turn j) '' (F '' R) := by
    rw [image_image, image_image]
    exact image_congr fun q hq => chart_turn hF sub (hR hq) j
  have h2 : ∀ t, line a (n + j) t = line a n t + turn j := fun t => line_add a n j t
  rw [h1, h]
  ext ω
  constructor
  · rintro ⟨q, ⟨⟨t, rfl⟩, hq⟩, rfl⟩
    exact ⟨⟨t, h2 t⟩, logSet_turn hq j⟩
  · rintro ⟨⟨t, rfl⟩, hω⟩
    refine ⟨line a n t, ⟨⟨t, rfl⟩, ?_⟩, (h2 t).symm⟩
    have := logSet_turn hω (-j)
    rwa [h2, turn_neg', add_neg_cancel_right] at this

/-- The walls, for the sets `A` of the past lift and `B` of the future lift. -/
lemma walls (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (hF : LogChart f V z v F)
    (sub : left ⊆ dom f z) {A B : Set ℂ} (hA : A ⊆ left) (hB : B ⊆ left)
    (PA : F '' A = closure (Bnd e e' d n v) ∩ logSet V v)
    (PB : F '' B = closure (Bnd e' e (1 - d) m v) ∩ logSet V v) (hVo : IsOpen V) (hvV : pt v ∈ V) :
    ∃ j₀ : ℤ, (∀ j, Run A B j ↔ j = j₀ ∨ j = j₀ + 1) ∧
      F '' shiftSet A B j₀ = range (line (e v) n) ∩ logSet V v ∧
      F '' shiftSet A B (j₀ + 1) = range (line (e' v) (n + 1 - d)) ∩ logSet V v ∧
      ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → ∃ a b : ℤ, ∀ q ∈ shiftSet A B j,
        F q ∈ range (line (e' v) a) ∧ F q ∈ range (line (e v) b) := by
  obtain ⟨hr, hw0, hw1⟩ := sheet W hv hd hF sub hA hB PA PB hVo hvV
  have e1 : n + 1 - d - m = n - d - m + 1 := by ring
  rw [e1] at hr
  have hinf : sInf {j | Run A B j} = n - d - m := by
    rw [hr, csInf_pair]; exact min_eq_left (by omega)
  have hsup : sSup {j | Run A B j} = n - d - m + 1 := by
    rw [hr, csSup_pair]; exact max_eq_right (by omega)
  refine ⟨n - d - m, fun j => Set.ext_iff.1 hr j, ?_, ?_, fun j h1 h2 => ?_⟩
  · rw [← hw0]; simp only [wall, cond_false, hinf]
  · rw [← hw1]; simp only [wall, cond_true, hsup]
  · obtain ⟨a, b, h⟩ := far_contact (n := n) (p := m + j) W hv hd (by omega) (by omega)
    refine ⟨a, b, fun q hq => ?_⟩
    have h3 : F q ∈ F '' shiftSet A B j := mem_image_of_mem _ hq
    rw [image_shift W hv hF sub hA hB PA PB j] at h3
    exact h _ h3.1.1 h3.1.2

/-- The walls for the two lifts in the order of the times of the curve of the chart: on the side `right` the first lift
is the past one, on the side `left` the second one. -/
lemma walls_side (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) (hF : LogChart f V z v F)
    (sub : left ⊆ dom f z) {A1 A2 : Set ℂ} (h1 : A1 ⊆ left) (h2 : A2 ⊆ left) (side : Side)
    (PA : F '' side.select A2 A1 = closure (Bnd e e' d n v) ∩ logSet V v)
    (PB : F '' side.select A1 A2 = closure (Bnd e' e (1 - d) m v) ∩ logSet V v) (hVo : IsOpen V) (hvV : pt v ∈ V) :
    ∃ j₀ : ℤ, (∀ j, Run A1 A2 j ↔ j = j₀ ∨ j = j₀ + 1) ∧
      (∀ i : Side, ∃ K : ℤ, F '' shiftSet A1 A2 (j₀ + (chartSide side i).select 0 1) =
        range (line ((i.select e e') v) K) ∩ logSet V v) ∧
      ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → ∃ a b : ℤ, ∀ q ∈ shiftSet A1 A2 j,
        F q ∈ range (line (e' v) a) ∧ F q ∈ range (line (e v) b) := by
  cases side with
  | right =>
    obtain ⟨j₀, hR, h0, h1', hfar⟩ := walls W hv hd hF sub h1 h2 (A := A1) (B := A2) PA PB hVo hvV
    refine ⟨j₀, hR, fun i => ?_, hfar⟩
    cases i with
    | left => exact ⟨n, by simpa [chartSide, Side.select] using h0⟩
    | right => exact ⟨n + 1 - d, by simpa [chartSide, Side.select] using h1'⟩
  | left =>
    obtain ⟨j₀, hR, h0, h1', hfar⟩ := walls W hv hd hF sub h2 h1 (A := A2) (B := A1) PA PB hVo hvV
    have sw : ∀ j, shiftSet A1 A2 j = (fun q => q + turn j) '' shiftSet A2 A1 (-j) :=
      fun j => shiftSet_swap A2 A1 j
    have run : ∀ j, Run A1 A2 j ↔ Run A2 A1 (-j) := fun j =>
      ⟨fun h => run_swap (by rwa [neg_neg]), run_swap⟩
    have sl : ∀ j, shiftSet A2 A1 j ⊆ left := fun j q hq => h2 hq.1
    refine ⟨-j₀ - 1, fun j => ?_, fun i => ?_, fun j hj1 hj2 => ?_⟩
    · rw [run, hR]; omega
    · cases i with
      | left =>
        have e2 : -j₀ - 1 + (chartSide Side.left Side.left).select (0 : ℤ) 1 = -j₀ := by
          simp [chartSide, Side.select, Side.opp]
        refine ⟨n + -j₀, ?_⟩
        rw [e2, sw, neg_neg]
        exact image_turn hF sub (sl _) h0 _
      | right =>
        have e2 : -j₀ - 1 + (chartSide Side.left Side.right).select (0 : ℤ) 1 = -j₀ - 1 := by
          simp [chartSide, Side.select, Side.opp]
        have e3 : -(-j₀ - 1) = j₀ + 1 := by ring
        refine ⟨n + 1 - d + (-j₀ - 1), ?_⟩
        rw [e2, sw, e3]
        exact image_turn hF sub (sl _) h1' _
    · obtain ⟨a, b, h⟩ := hfar (-j) (by omega) (by omega)
      refine ⟨a + j, b + j, fun q hq => ?_⟩
      rw [sw] at hq
      obtain ⟨q', hq', rfl⟩ := hq
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := h q' hq'
      rw [chart_turn hF sub (sl _ hq') j]
      exact ⟨⟨s, (line_add _ a j s).trans (congrArg (· + turn j) hs)⟩,
        ⟨t, (line_add _ b j t).trans (congrArg (· + turn j) ht)⟩⟩

/-- The two shifts with shared arcs are the ones read by `Run'`. -/
lemma run'_iff (W : World k e e' S) (hv : v ∈ S) (hF : LogChart f V z v F) (sub : left ⊆ dom f z)
    {b : Curve} {a c a' c' : ℝ} {dd : Dat} (h1 : IsLift b z a c dd.1) (h2 : IsLift b z a' c' dd.2.1) {j₀ : ℤ}
    (hR : ∀ j, Run (cov dd.1) (cov dd.2.1) j ↔ j = j₀ ∨ j = j₀ + 1)
    (hfar : ∀ j, j ≠ j₀ → j ≠ j₀ + 1 → ∃ a b : ℤ, ∀ q ∈ shiftSet (cov dd.1) (cov dd.2.1) j,
      F q ∈ range (line (e' v) a) ∧ F q ∈ range (line (e v) b)) (j : ℤ) :
    Run' dd j ↔ j = j₀ ∨ j = j₀ + 1 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or] at hc
    obtain ⟨p, q, H⟩ := hfar j hc.1 hc.2
    have cl : IsClosedEmbedding (line (e' v) p) := isClosedEmbedding_line (properLine (W.nR v hv) p)
    obtain ⟨s, t, st, hs⟩ := line_of_run' h (F := F) (hF.cont.mono sub) hF.bij.injOn cl
      (T := range (line (e v) q)) H
    have hm : ∀ u ∈ Icc (0 : ℝ) 1, s + (t - s) * u ∈ Icc s t := fun u hu => by
      constructor
      · nlinarith [hu.1]
      · nlinarith [hu.2]
    refine no_common_path W hv p q (σ := fun u => line (e' v) p (s + (t - s) * u))
      (cl.continuous.comp (by fun_prop)).continuousOn (fun h => ?_) (fun u _ => ⟨_, rfl⟩)
      (fun u hu => hs _ (hm u hu))
    have := cl.injective h
    simp only [mul_zero, add_zero, mul_one] at this
    linarith
  · exact fun h => run'_of_run h1 h2 ((hR j).2 h)

/-! ## The arc from the tip -/

/-- The time of the line at a time of the walk. -/
def lg (τ : ℝ) : ℝ := Real.log (τ / (1 - τ))

lemma continuousOn_lg : ContinuousOn lg (Ioo 0 1) := by
  refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun x hx => ?_) fun x hx => ?_
  · exact (sub_pos.2 hx.2).ne'
  · exact (div_pos hx.1 (sub_pos.2 hx.2)).ne'

lemma lg_inj {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) (h : lg s = lg t) : s = t := by
  have s1 : 0 < 1 - s := sub_pos.2 hs.2
  have t1 : 0 < 1 - t := sub_pos.2 ht.2
  have e := Real.log_injOn_pos (div_pos hs.1 s1) (div_pos ht.1 t1) h
  rw [div_eq_div_iff s1.ne' t1.ne'] at e
  linarith

/-- The walk, in the time of the chart, read from the line: the time change is strictly monotone. -/
lemma walk_time {B : Curve} (lB : Light B) {X : RawCurve} (hX : Curve.ofRaw X = B) {p : ℂ} {lam : ℝ → ℂ}
    (lc : Continuous lam) (li : Function.Injective lam)
    (Xm : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 → X u = pt (Complex.exp (lam (lg u)) + p)) :
    ∃ τ : ℝ → ℝ, Continuous τ ∧ StrictMonoOn τ (Icc 0 1) ∧ τ 0 = 0 ∧ τ 1 = 1 ∧
      ∀ t : unitInterval, B.run t = X (projIcc 0 1 zero_le_one (τ t)) ∧ τ t ∈ Icc (0 : ℝ) 1 := by
  have h0 : matchCost B.rep X = 0 := by
    have e : Curve.ofRaw B.rep = Curve.ofRaw X := by rw [IGBlueprint.Lib.CurveMeas.ofRaw_rep, hX]
    exact IGBlueprint.Lib.CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact e)
  have light : ∀ (s t : unitInterval) (x : Sph), s < t → ¬ ∀ r, s < r → r < t → X r = x := by
    intro s t x hst h
    have hst' : (s : ℝ) < t := hst
    set r₀ : ℝ := ((s : ℝ) + t) / 2 with hr₀
    have r0s : (s : ℝ) < r₀ := by rw [hr₀]; linarith
    have r0t : r₀ < t := by rw [hr₀]; linarith
    have r00 : 0 < r₀ := s.2.1.trans_lt r0s
    have r01 : r₀ < 1 := r0t.trans_le t.2.2
    have cΦ : ContinuousAt (fun r => lam (lg r)) r₀ :=
      lc.continuousAt.comp (continuousOn_lg.continuousAt (Ioo_mem_nhds r00 r01))
    have ev : ∀ᶠ r in 𝓝[>] r₀, r ∈ Ioo r₀ (t : ℝ) ∧ ‖lam (lg r) - lam (lg r₀)‖ < 2 * π := by
      refine Filter.Eventually.and (Ioo_mem_nhdsGT r0t) (nhdsWithin_le_nhds ?_)
      have := (cΦ.sub (continuousAt_const (y := lam (lg r₀)))).norm
      exact this.eventually_lt_const (by simp [Real.pi_pos])
    obtain ⟨r, hr, hn⟩ := ev.exists
    have rr0 : 0 < r := r00.trans hr.1
    have rr1 : r < 1 := hr.2.trans_le t.2.2
    have e1 : X ⟨r, rr0.le, rr1.le⟩ = x := h _ (r0s.trans hr.1) hr.2
    have e2 : X ⟨r₀, r00.le, r01.le⟩ = x := h _ r0s r0t
    rw [Xm _ rr0 rr1] at e1
    rw [Xm _ r00 r01] at e2
    have e3 := add_right_cancel (OnePoint.coe_injective (e1.trans e2.symm))
    have e4 := lg_inj ⟨rr0, rr1⟩ ⟨r00, r01⟩ (li (exp_inj_near e3 hn))
    exact hr.1.ne' e4
  obtain ⟨a, am, a0, a1, ha⟩ := MoT.Pf.S19_N19_4b.exists_time_change h0 light
  set τ : ℝ → ℝ := fun t => (a (projIcc 0 1 zero_le_one t) : ℝ) with hτ
  have τat : ∀ t : unitInterval, τ t = a t := fun t => by simp only [hτ, projIcc_val]
  have run : ∀ t : unitInterval, B.run t = X (a t) := fun t => by
    rw [Curve.run, dif_pos t.2]
    exact ha t
  have τm : Monotone τ := fun s t h => am (monotone_projIcc zero_le_one h)
  refine ⟨τ, continuous_subtype_val.comp (a.continuous.comp continuous_projIcc), ?_, ?_, ?_, fun t => ?_⟩
  · intro s hs t ht hst
    refine lt_of_le_of_ne (τm hst.le) fun h => ?_
    refine lB s t hs.1 hst ht.2 (B.run s) fun r hr => ?_
    have rI : r ∈ unitInterval := ⟨hs.1.trans hr.1.le, hr.2.le.trans ht.2⟩
    have e1 : τ r = τ s := le_antisymm (h ▸ τm hr.2.le) (τm hr.1.le)
    have e2 : a ⟨r, rI⟩ = a ⟨s, hs⟩ := Subtype.ext (by rw [← τat, ← τat]; exact e1)
    rw [run ⟨r, rI⟩, run ⟨s, hs⟩, e2]
  · rw [show (0 : ℝ) = ((0 : unitInterval) : ℝ) from rfl, τat, a0]
  · rw [show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl, τat, a1]
  · rw [τat, projIcc_val]
    exact ⟨run t, (a t).2⟩

lemma translate_neg_inj (p : ℂ) : Function.Injective (IGBlueprint.translate (-p)) :=
  Function.LeftInverse.injective (g := IGBlueprint.translate p) fun q => IGBlueprint.Lib.N27_4.translate_neg_cancel p q

lemma mem_translate_image (p w : ℂ) (V : Region) : pt w ∈ IGBlueprint.translate (-p) '' V ↔ pt (w + p) ∈ V := by
  have h1 : IGBlueprint.translate (-p) (pt (w + p)) = pt w := by
    show pt (w + p + -p) = pt w
    rw [add_neg_cancel_right]
  constructor
  · rintro ⟨q, hq, e⟩
    rwa [← translate_neg_inj p (e.trans h1.symm)]
  · exact fun h => ⟨_, h, h1⟩

/-- The arc from the tip: the lift of the walk which leaves the tip, pulled back by the chart. -/
theorem arc_exists {p : ℂ} (hf : Extended f half V) (hpole : pole ∉ V) (hz : pt z ∈ half) (hfz : f (pt z) = pt p)
    (hF : LogChart (fun q => IGBlueprint.translate (-p) (f q)) (IGBlueprint.translate (-p) '' V) z 0 F)
    {R : Set ℂ} (Rl : R ⊆ left) {lam : ℝ → ℂ} (lc : Continuous lam) (li : Function.Injective lam)
    (FR : F '' R = range lam ∩ logSet (IGBlueprint.translate (-p) '' V) 0)
    {B : Curve} (lB : Light B) {X : RawCurve} (hX : Curve.ofRaw X = B) (X1 : X 1 = pole)
    (Xm : ∀ u : unitInterval, 0 < (u : ℝ) → (u : ℝ) < 1 → X u = pt (Complex.exp (lam (lg u)) + p))
    {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) (hdense : Icc 0 m ⊆ closure {a ∈ Icc 0 m | B.run a ∈ V})
    (hout : ∀ a ∈ Ioc m 1, B.run a ∉ V)
    {G : ℝ → Sph} (Gc : ContinuousOn G (Icc 0 m)) (Gspec : ∀ t ∈ Icc 0 m, G t ∈ closure half ∧ f (G t) = B.run t)
    (G0 : G 0 = pt z) :
    ∃ (α : AS) (G' : RawCurve), (∀ v : unitInterval, G' v = G (m * v)) ∧
      (∀ s, G' (toI s) = unDisc z (Complex.exp (α s))) ∧ (∀ s, (α s).re ≤ 0) ∧ Function.Injective α ∧
      (∀ M : ℕ, ∃ k : ℕ, ∀ s : Ioc (0 : ℝ) 1, s.1 ≤ 1 / ((k : ℝ) + 1) → (α s).re ≤ -(M : ℝ)) ∧
      (∀ p q : ℚ, (0 : ℝ) ≤ p → p < q → (q : ℝ) ≤ 1 →
        ∃ s : Ioc (0 : ℝ) 1, (p : ℝ) < s.1 ∧ s.1 < q ∧ (α s).re < 0) ∧
      range α ∩ left = R := by
  have zim := im_pos_of_half hz
  obtain ⟨τ, τc, τs, τ0, τ1, hτ⟩ := walk_time lB hX lc li Xm
  have hmv : ∀ v : unitInterval, m * v ∈ Icc (0 : ℝ) m := fun v =>
    ⟨mul_nonneg hm.1.le v.2.1, mul_le_of_le_one_right hm.1.le v.2.2⟩
  have hmI : ∀ v : unitInterval, m * v ∈ unitInterval := fun v => ⟨(hmv v).1, (hmv v).2.trans hm.2.le⟩
  let G' : RawCurve := ⟨fun v => G (m * v), Gc.comp_continuous (by fun_prop) hmv⟩
  have G'v : ∀ v : unitInterval, G' v = G (m * v) := fun _ => rfl
  -- the curve in the disc
  have gdemb : IsClosedEmbedding fun x : closedBall (0 : ℂ) 1 => unDisc z x := by
    have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact ((continuous_unDisc zim).comp continuous_subtype_val).isClosedEmbedding
      fun a b h => Subtype.ext (unDisc_injective zim h)
  have sur : closure half ⊆ unDisc z '' closedBall 0 1 := by
    refine closure_minimal (fun q hq => ?_) ((isCompact_closedBall 0 1).image (continuous_unDisc zim)).isClosed
    obtain ⟨x, hx, rfl⟩ := exists_unDisc_half zim hq
    exact ⟨x, ball_subset_closedBall hx, rfl⟩
  have hκ : ∀ v : unitInterval, ∃ x : closedBall (0 : ℂ) 1, unDisc z x = G' v := fun v => by
    obtain ⟨x, hx, h⟩ := sur (Gspec _ (hmv v)).1
    exact ⟨⟨x, hx⟩, h⟩
  choose κ hκ using hκ
  have κc : Continuous fun v => (κ v : ℂ) := by
    refine continuous_subtype_val.comp (gdemb.isEmbedding.continuous_iff.2 ?_)
    exact G'.continuous.congr fun v => (hκ v).symm
  have κle : ∀ v, ‖(κ v : ℂ)‖ ≤ 1 := fun v => mem_closedBall_zero_iff.1 (κ v).2
  -- the walk at the times of the chart
  have vals : ∀ s : Ioc (0 : ℝ) 1, τ (m * s) ∈ Ioo (0 : ℝ) 1 ∧
      B.run (m * s) = pt (Complex.exp (lam (lg (τ (m * s)))) + p) := by
    intro s
    have h1 : 0 < m * (s : ℝ) := mul_pos hm.1 s.2.1
    have h2 : m * (s : ℝ) < 1 := (mul_le_of_le_one_right hm.1.le s.2.2).trans_lt hm.2
    have i1 : m * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨h1.le, h2.le⟩
    have t0 : 0 < τ (m * s) := by
      have := τs ⟨le_rfl, zero_le_one⟩ i1 h1
      rwa [τ0] at this
    have t1 : τ (m * s) < 1 := by
      have := τs i1 ⟨zero_le_one, le_rfl⟩ h2
      rwa [τ1] at this
    refine ⟨⟨t0, t1⟩, ?_⟩
    obtain ⟨hr, hI⟩ := hτ ⟨m * s, i1⟩
    have e1 : ((projIcc 0 1 zero_le_one (τ (m * s))) : ℝ) = τ (m * s) := by
      rw [projIcc_of_mem zero_le_one hI]
    have := Xm (projIcc 0 1 zero_le_one (τ (m * s))) (by rw [e1]; exact t0) (by rw [e1]; exact t1)
    rw [e1] at this
    exact hr.trans this
  have κne : ∀ s : Ioc (0 : ℝ) 1, (κ (toI s) : ℂ) ≠ 0 := by
    intro s h
    have e1 : G (m * s) = pt z := by
      have := hκ (toI s)
      rw [h, unDisc_zero] at this
      exact this.symm
    have e2 := (Gspec _ (hmv (toI s))).2
    change f (G (m * s)) = B.run (m * s) at e2
    rw [e1, hfz, (vals s).2] at e2
    have e3 := OnePoint.coe_injective e2
    exact Complex.exp_ne_zero (lam (lg (τ (m * s)))) (by linear_combination -e3)
  -- the lift by the exponential
  have : ContractibleSpace (Ioc (0 : ℝ) 1) := (convex_Ioc 0 1).contractibleSpace ⟨1, zero_lt_one, le_rfl⟩
  have : LocallyPathConnectedSpace (Ioc (0 : ℝ) 1) := (convex_Ioc (0 : ℝ) 1).locallyPathConnectedSpace
  have κtc : Continuous fun s : Ioc (0 : ℝ) 1 => (κ (toI s) : ℂ) := by
    have : Continuous (toI) := Continuous.subtype_mk continuous_subtype_val _
    exact κc.comp this
  let one : Ioc (0 : ℝ) 1 := ⟨1, zero_lt_one, le_rfl⟩
  obtain ⟨α0, ⟨-, hα0⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
    ⟨fun s : Ioc (0 : ℝ) 1 => (⟨κ (toI s), κne s⟩ : {w : ℂ // w ≠ 0}), κtc.subtype_mk _⟩ one
    (Complex.log (κ (toI one))) (Subtype.ext (Complex.exp_log (κne one)))
  have ex : ∀ s, Complex.exp (α0 s) = κ (toI s) := fun s => congrArg Subtype.val (congrFun hα0 s)
  have nex : ∀ s, Real.exp (α0 s).re = ‖(κ (toI s) : ℂ)‖ := fun s => by rw [← Complex.norm_exp, ex]
  have re0 : ∀ s, (α0 s).re ≤ 0 := fun s => Real.exp_le_one_iff.1 ((nex s).trans_le (κle _))
  have val : ∀ s, unDisc z (Complex.exp (α0 s)) = G (m * s) := fun s => by
    rw [ex]; exact hκ (toI s)
  have fval : ∀ s, IGBlueprint.translate (-p) (f (unDisc z (Complex.exp (α0 s)))) = pt (Complex.exp (lam (lg (τ (m * s))))) := by
    intro s
    have e2 := (Gspec _ (hmv (toI s))).2
    change f (G (m * s)) = B.run (m * s) at e2
    rw [val, e2, (vals s).2]
    show pt (_ + p + -p) = _
    rw [add_neg_cancel_right]
  have α0dom : ∀ s, α0 s ∈ dom (fun q => IGBlueprint.translate (-p) (f q)) z := fun s =>
    ⟨re0 s, by
      show IGBlueprint.translate (-p) (f (unDisc z (Complex.exp (α0 s)))) ≠ pole
      rw [fval]; exact OnePoint.coe_ne_infty _⟩
  have Fex : ∀ s, Complex.exp (F (α0 s)) = Complex.exp (lam (lg (τ (m * s)))) := by
    intro s
    have h1 := hF.eq _ (α0dom s)
    rw [fval, add_zero] at h1
    exact (OnePoint.coe_injective h1).symm
  have Tc : Continuous fun s : Ioc (0 : ℝ) 1 => lam (lg (τ (m * s))) := by
    refine lc.comp (continuousOn_lg.comp_continuous (τc.comp (by fun_prop)) fun s => (vals s).1)
  obtain ⟨K, hK⟩ := Complex.exp_eq_exp_iff_exists_int.1 (Fex one)
  have Feq : ∀ s, F (α0 s) = lam (lg (τ (m * s))) + (K : ℂ) * (2 * π * Complex.I) := by
    have g1 : Continuous fun s => F (α0 s) := hF.cont.comp_continuous α0.continuous α0dom
    have g2 : Continuous fun s : Ioc (0 : ℝ) 1 => lam (lg (τ (m * s))) + (K : ℂ) * (2 * π * Complex.I) :=
      Tc.add continuous_const
    have := Complex.isCoveringMap_exp.eq_of_comp_eq g1 g2
      (funext fun s => Subtype.ext (show Complex.exp (F (α0 s)) = Complex.exp (_ + _) by
        rw [Fex, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one])) one hK
    exact fun s => congrFun this s
  have hturn : (K : ℂ) * (2 * π * Complex.I) = turn K := by
    simp only [turn, fullTurn]; push_cast; ring
  rw [hturn] at Feq
  -- the chosen branch
  let α : AS := ⟨fun s => α0 s + turn (-K), α0.continuous.add continuous_const⟩
  have αv : ∀ s, α s = α0 s + turn (-K) := fun _ => rfl
  have αex : ∀ s, Complex.exp (α s) = Complex.exp (α0 s) := fun s => by rw [αv, exp_add_turn]
  have αre : ∀ s, (α s).re = (α0 s).re := fun s => by rw [αv, Complex.add_re, turn_re, add_zero]
  have α0α : ∀ s, α0 s = α s + turn K := fun s => by rw [αv, turn_neg', neg_add_cancel_right]
  have sub : left ⊆ dom (fun q => IGBlueprint.translate (-p) (f q)) z := by
    intro a ha
    have h1 : unDisc z (Complex.exp a) ∈ half := by
      refine unDisc_mem_half zim (mem_ball_zero_iff.2 ?_)
      rw [Complex.norm_exp]
      exact Real.exp_lt_one_iff.2 ha
    refine ⟨le_of_lt ha, fun h => ?_⟩
    have h2 : f (unDisc z (Complex.exp a)) ∈ V := hf.1.2.2.1.mapsTo h1
    have h3 : IGBlueprint.translate (-p) (f (unDisc z (Complex.exp a))) ∈ IGBlueprint.translate (-p) '' V := mem_image_of_mem _ h2
    have h4 : pole ∈ IGBlueprint.translate (-p) '' V := h ▸ h3
    obtain ⟨q, hq, e⟩ := h4
    have hq' : q = pole := translate_neg_inj p (e.trans rfl)
    exact hpole (hq' ▸ hq)
  have Fleft : ∀ s, α s ∈ left → F (α s) = lam (lg (τ (m * s))) := by
    intro s hs
    have h1 := chart_turn hF sub hs K
    rw [← α0α, Feq] at h1
    exact (add_right_cancel h1).symm
  have inhalf : ∀ s : Ioc (0 : ℝ) 1, α s ∈ left ↔ G (m * s) ∈ half := by
    intro s
    rw [← val]
    constructor
    · intro h
      refine unDisc_mem_half zim (mem_ball_zero_iff.2 ?_)
      rw [Complex.norm_exp, ← αre]
      exact Real.exp_lt_one_iff.2 h
    · intro h
      show (α s).re < 0
      rw [αre]
      refine lt_of_le_of_ne (re0 s) fun h0 => unDisc_not_half ?_ h
      rw [Complex.norm_exp, h0, Real.exp_zero]
  have ofV : ∀ a ∈ Icc (0 : ℝ) m, B.run a ∈ V → G a ∈ half := fun a ha h =>
    MoT.Pf.S19_N19_4b.mem_half_of_mem hf (Gspec a ha).1 (by rw [(Gspec a ha).2]; exact h)
  refine ⟨α, G', G'v, fun s => ?_, fun s => (αre s).trans_le (re0 s), fun s t h => ?_, fun M => ?_,
    fun a b ha hab hb => ?_, ?_⟩
  · rw [αex, val]
    rfl
  · have h1 : α0 s = α0 t := by rw [α0α, α0α, h]
    have h2 := Feq s
    rw [h1, Feq t] at h2
    have h3 := lg_inj (vals t).1 (vals s).1 (li (add_right_cancel h2))
    have i1 : ∀ x : Ioc (0 : ℝ) 1, m * (x : ℝ) ∈ Icc (0 : ℝ) 1 := fun x => hmI (toI x)
    have h4 := τs.injOn (i1 t) (i1 s) h3
    exact Subtype.ext (mul_left_cancel₀ hm.1.ne' h4).symm
  · have κ0 : (κ 0 : ℂ) = 0 := by
      apply unDisc_injective zim
      rw [hκ, unDisc_zero, G'v]
      simpa using G0
    have ev : ∀ᶠ v in 𝓝 (0 : unitInterval), ‖(κ v : ℂ)‖ < Real.exp (-(M : ℝ)) := by
      refine (κc.norm.tendsto 0).eventually_lt_const ?_
      rw [κ0, norm_zero]
      exact Real.exp_pos _
    obtain ⟨δ, δ0, hδ⟩ := Metric.eventually_nhds_iff.1 ev
    obtain ⟨j, hj⟩ := exists_nat_one_div_lt δ0
    refine ⟨j, fun s hs => ?_⟩
    have h1 : ‖(κ (toI s) : ℂ)‖ < Real.exp (-(M : ℝ)) := by
      refine hδ ?_
      rw [Subtype.dist_eq, Real.dist_eq]
      show |(s : ℝ) - 0| < δ
      rw [sub_zero, abs_of_pos s.2.1]
      exact hs.trans_lt hj
    rw [← nex, Real.exp_lt_exp, ← αre] at h1
    exact h1.le
  · have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have h1 : m * (((a : ℝ) + b) / 2) ∈ Icc (0 : ℝ) m := by
      refine ⟨mul_nonneg hm.1.le (by linarith), mul_le_of_le_one_right hm.1.le (by linarith)⟩
    have h2 : Ioo (m * a) (m * b) ∈ 𝓝 (m * (((a : ℝ) + b) / 2)) :=
      Ioo_mem_nhds (mul_lt_mul_of_pos_left (by linarith) hm.1) (mul_lt_mul_of_pos_left (by linarith) hm.1)
    obtain ⟨c, hc, hcm, hcV⟩ := mem_closure_iff_nhds.1 (hdense h1) _ h2
    have s0 : (a : ℝ) < c / m := by
      rw [lt_div_iff₀ hm.1, mul_comm]; exact hc.1
    have s1 : c / m < b := by
      rw [div_lt_iff₀ hm.1, mul_comm]; exact hc.2
    refine ⟨⟨c / m, ha.trans_lt s0, s1.le.trans hb⟩, s0, s1, ?_⟩
    refine (inhalf _).2 ?_
    show G (m * (c / m)) ∈ half
    rw [mul_div_cancel₀ c hm.1.ne']
    exact ofV c hcm hcV
  · ext q
    constructor
    · rintro ⟨⟨s, rfl⟩, hl⟩
      have h1 : G (m * s) ∈ half := (inhalf s).1 hl
      have h2 : B.run (m * s) ∈ V := by
        have e := (Gspec _ (hmv (toI s))).2
        change f (G (m * s)) = B.run (m * s) at e
        rw [← e]
        exact hf.1.2.2.1.mapsTo h1
      rw [(vals s).2] at h2
      have h3 : F (α s) ∈ F '' R := by
        rw [FR]
        refine ⟨⟨_, (Fleft s hl).symm⟩, ?_⟩
        show pt (Complex.exp (F (α s)) + 0) ∈ IGBlueprint.translate (-p) '' V
        rw [add_zero, mem_translate_image, Fleft s hl]
        exact h2
      obtain ⟨q', hq', e⟩ := h3
      rwa [← hF.bij.injOn (Rl hq') hl e]
    · intro hq
      have h3 : F q ∈ range lam ∩ logSet (IGBlueprint.translate (-p) '' V) 0 := FR ▸ mem_image_of_mem _ hq
      obtain ⟨⟨t, ht⟩, h4⟩ := h3
      have h5 : pt (Complex.exp (F q) + 0 + p) ∈ V := (mem_translate_image p _ V).1 h4
      rw [add_zero, ← ht] at h5
      have s0 := IGBlueprint.Lib.N24_5Ray.sig_pos t
      have s1 := IGBlueprint.Lib.N24_5Ray.sig_lt_one t
      obtain ⟨a, ha, haτ⟩ : IGBlueprint.Lib.N24_5Ray.sig t ∈ τ '' Icc 0 1 := by
        refine intermediate_value_Icc zero_le_one τc.continuousOn ?_
        rw [τ0, τ1]
        exact ⟨s0.le, s1.le⟩
      have run : B.run a = pt (Complex.exp (lam t) + p) := by
        obtain ⟨hr, hI⟩ := hτ ⟨a, ha⟩
        change B.run a = X (projIcc 0 1 zero_le_one (τ a)) at hr
        have e1 : ((projIcc 0 1 zero_le_one (τ a)) : ℝ) = IGBlueprint.Lib.N24_5Ray.sig t := by
          rw [projIcc_of_mem zero_le_one hI]
          exact haτ
        have := Xm (projIcc 0 1 zero_le_one (τ a)) (by rw [e1]; exact s0) (by rw [e1]; exact s1)
        rw [e1, lg, IGBlueprint.Lib.N24_5Ray.log_sig] at this
        exact hr.trans this
      have aV : B.run a ∈ V := run ▸ h5
      have a0 : 0 < a := by
        refine lt_of_le_of_ne ha.1 fun h => ?_
        rw [← h, τ0] at haτ
        exact s0.ne haτ
      have am : a ≤ m := le_of_not_gt fun h => hout a ⟨h, ha.2⟩ aV
      let s : Ioc (0 : ℝ) 1 := ⟨a / m, div_pos a0 hm.1, (div_le_one hm.1).2 am⟩
      have ms : m * (s : ℝ) = a := mul_div_cancel₀ a hm.1.ne'
      have sl : α s ∈ left := (inhalf s).2 (by rw [ms]; exact ofV a ⟨a0.le, am⟩ aV)
      have Fs : F (α s) = F q := by
        rw [Fleft s sl, ms, haτ, lg, IGBlueprint.Lib.N24_5Ray.log_sig, ht]
      exact ⟨⟨s, hF.bij.injOn sl (Rl hq) Fs⟩, Rl hq⟩

end MoT.Pf.S19_N19_4bG
