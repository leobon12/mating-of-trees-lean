import MoT.Pf.S19_N19_4b
import MoT.Pf.S19_N19_4b
import MoT.Pf.S19_N19_4bG
import MoT.Pf.S19_N19_4p6
import MoT.Pf.S19_At0
import MoT.Pf.S19_N19_4i
import MoT.Pf.S19_N19_4j
import MoT.Pf.S19_N19_8h
import MoT.Pf.S18_N8b
import MoT.Pf.S18_WalkTime

/-!
# Node 19.N19.4, second half: the arc of the walk in the chart

The typed statement `walk_arc`. The sample theorem gives at almost every time two ray families of the re-rooted contour
whose walls through the root are the walks. The walls, read in the logarithmic coordinate of the chart, give two
consecutive translations of the lifts of the curve of the chart, and the arc from the tip on each of them is a Borel
function of this curve. The end of the arc is read from the arc which the walk itself draws in the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.Pf.S19_N19_4bH

open IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin
open IGBlueprint.Lib.N29_1 (ProperLine)
open MoT MoT.Sfc
open MoT.S19 (BlockChart axisSet axisEnd chartSide)
open MoT.Pf.S19_N19_4bA MoT.Pf.S19_N19_4bC MoT.Pf.S19_N19_4bD MoT.Pf.S19_N19_4bE MoT.Pf.S19_N19_4bF
open MoT.Pf.S19_N19_4bG
open MoT.Pf.S19_N19_4e (Light light_walk tail_change walk_arc_exists_of)

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-! ## The arc at the marked points -/

lemma markedArc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (w : ℕ → ℂ) : MoT.Pf.S19_N19_4e.MarkedArc γ P h ξ w :=
  MoT.Pf.S19_N19_4i.markedArc_of γ P h ξ hγ hC (MoT.Pf.S19_At0.staysInBlocks γ hγ P h ξ hC)
    (MoT.Pf.S19_N19_8.pieces_of_charts (MoT.Pf.S19_At0.pieceCharts γ hγ P h ξ hC))
    (MoT.Pf.S19_At0.marks γ hγ P h ξ hC) (MoT.Pf.S19_At0.banks γ hγ P h ξ hC)
    (MoT.Pf.S19_At0.filling γ hγ P h ξ hC) (MoT.Pf.S19_N19_8h.n19_8_startOnce γ hγ P h ξ hC) w
    (MoT.Pf.S19_N19_4j.rooted hγ hC w)

/-! ## The sample at a typical time -/

/-- At almost every time the point of the curve is visited once, and the contour re-rooted there has two ray families
of its walks which fill it. -/
lemma ae_point (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ᵐ t : ℝ, (ξ x).atMark (η.η t) ∧
        (∃ a a' : ℂ → PlaneRay, World (γ ^ 2) a a' (seeds 0) ∧
          Full a a' (seeds 0) (reroot (ξ x) ((ξ x).through (η.η t))) (reroot (ξ x) ((ξ x).through (η.η t))).through ∧
          rootWalks (γ ^ 2) (reroot (ξ x) ((ξ x).through (η.η t))) = (cv a 0, cv a' 0)) ∧
        η.through (η.η t) = t := by
  have hk := flowing_sq hγ
  set Good : Set Contour := {c | ∃ a a' : ℂ → PlaneRay, World (γ ^ 2) a a' (seeds 0) ∧
    Full a a' (seeds 0) c c.through ∧ rootWalks (γ ^ 2) c = (cv a 0, cv a' 0)} with hGood
  set N := toMeasurable (curveLaw γ) Goodᶜ with hN
  have hN0 : curveLaw γ N = 0 := by
    rw [hN, measure_toMeasurable]
    exact ae_iff.1 (MoT.Pf.S19_N19_4p6.good_law hk)
  set B : Set (Contour × ℂ) := MoT.Pf.S18_N8.rr ⁻¹' N with hB
  have hBm : MeasurableSet B := (measurableSet_toMeasurable _ _).preimage MoT.Pf.S18_N8.meas_rr
  have h0 : ∀ w : ℂ, ∀ᵐ c ∂curveLaw γ, (c, w) ∉ B := by
    intro w
    have mk := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w
    have h2 : ∀ᵐ c ∂(curveLaw γ).map (fun c => reroot c (c.through w)), c ∉ N := by
      rw [mk.2]
      exact measure_eq_zero_iff_ae_notMem.1 hN0
    have h3 : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md hk
    filter_upwards [h3, ae_of_ae_map mk.1 h2] with c hc hn
    rw [hB, mem_preimage, MoT.Pf.S18_N8.rr_eq hc.1.1]
    exact hn
  have hmd : ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md :=
    ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N17_2.ae_md hk)
  filter_upwards [MoT.Pf.S18_WalkTime.ae_typical γ hγ P h ξ hC B hBm h0,
    MoT.Pf.S18_WalkTime.ae_once_time γ hγ P h ξ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hmd]
    with x h1 h2 hq hx
  intro η
  obtain ⟨-, -, -, -, -, ρ, -, -, hρ⟩ := hq
  change ξ x = retime η ρ at hρ
  filter_upwards [h1, h2] with t ht honce
  change (ξ x, η.η t) ∉ B at ht
  change η.η ⁻¹' {η.η t} = {t} at honce
  have hpre : (ξ x).η ⁻¹' {η.η t} = {ρ.symm t} := by
    have e1 : (ξ x).η = η.η ∘ ρ := by rw [hρ]; rfl
    rw [e1, preimage_comp, honce]
    ext s
    simp only [mem_preimage, mem_singleton_iff]
    exact ⟨fun hs => by rw [← hs, ρ.symm_apply_apply], fun hs => by rw [hs, ρ.apply_symm_apply]⟩
  refine ⟨?_, ?_, ?_⟩
  · show (ξ x).η ⁻¹' {η.η t} = {sInf ((ξ x).η ⁻¹' {η.η t})}
    rw [hpre, csInf_singleton]
  · rw [hB, mem_preimage, MoT.Pf.S18_N8.rr_eq hx.1.1] at ht
    by_contra hc
    exact ht (subset_toMeasurable _ _ hc)
  · show sInf (η.η ⁻¹' {η.η t}) = t
    rw [honce, csInf_singleton]

/-! ## The chart about the point -/

lemma translate_eq_pole (p : ℂ) (q : Sph) : IGBlueprint.translate (-p) q = pole ↔ q = pole :=
  ⟨fun h => translate_neg_inj p (h.trans rfl), fun h => by rw [h]; rfl⟩

lemma isOpen_translate_image {V : Region} (hV : IsOpen V) (p : ℂ) : IsOpen (IGBlueprint.translate (-p) '' V) := by
  have e : IGBlueprint.translate (-p) '' V = IGBlueprint.translate p ⁻¹' V := by
    refine congrFun (image_eq_preimage_of_inverse (f := IGBlueprint.translate (-p)) (g := IGBlueprint.translate p) (fun q => ?_)
      fun q => ?_) V
    · exact IGBlueprint.Lib.N27_4.translate_neg_cancel p q
    · have := IGBlueprint.Lib.N27_4.translate_neg_cancel (-p) q
      rwa [neg_neg] at this
  rw [e]
  exact hV.preimage (IGBlueprint.Lib.N5_2.continuous_translate p)

lemma logChart_translate {f : SphereMap} {V : Region} {z p : ℂ} {F : ℂ → ℂ} (hF : LogChart f V z p F) :
    LogChart (fun q => IGBlueprint.translate (-p) (f q)) (IGBlueprint.translate (-p) '' V) z 0 F := by
  have hd : dom (fun q => IGBlueprint.translate (-p) (f q)) z = dom f z := by
    ext ζ
    exact and_congr_right' (not_congr (translate_eq_pole p _))
  have hl : logSet (IGBlueprint.translate (-p) '' V) 0 = logSet V p := by
    ext ω
    show pt (Complex.exp ω + 0) ∈ IGBlueprint.translate (-p) '' V ↔ pt (Complex.exp ω + p) ∈ V
    rw [add_zero, mem_translate_image]
  refine ⟨hd ▸ hF.cont, fun ζ hζ => ?_, fun ζ hζ => hF.per ζ (hd ▸ hζ), hl ▸ hF.bij, hF.isOpen,
    fun ζ hζ h0 => hl ▸ hF.off ζ (hd ▸ hζ) h0, hF.tip⟩
  show IGBlueprint.translate (-p) (f (unDisc z (Complex.exp ζ))) = pt (Complex.exp (F ζ) + 0)
  rw [hF.eq ζ (hd ▸ hζ)]
  show pt (Complex.exp (F ζ) + p + -p) = _
  rw [add_neg_cancel_right, add_zero]

/-! ## The lifts as data -/

lemma turn_im (j : ℤ) : (turn j).im = 2 * π * j := by
  simp [turn, fullTurn]

/-- A lift on the times `a + c t`, `t ∈ [0,1)`, turned so that its argument at `t = 0` is in `[0, 2π)`. -/
lemma mkLift {b : Curve} {z : ℂ} {J : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β) {a c : ℝ}
    (maps : ∀ t : ℝ, t ∈ Ico (0 : ℝ) 1 → a + c * t ∈ J)
    (onto : ∀ s ∈ J, ∃ t : ℝ, t ∈ Ico (0 : ℝ) 1 ∧ a + c * t = s) {l : Filter ℝ}
    (lim : Tendsto (fun s => (β s).re) l atBot)
    (near : ∀ A ∈ l, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, t < 1 → 1 - δ < t → a + c * t ∈ A) :
    ∃ (k : ℤ) (y : YS), IsLift b z a c y ∧ range y = (fun s => β s + turn k) '' J := by
  set k : ℤ := -⌊(β a).im / (2 * π)⌋ with hk
  have cont : Continuous fun t : Ico (0 : ℝ) 1 => β (a + c * t) + turn k :=
    (hβ.cont.comp_continuous (by fun_prop) fun t => maps _ t.2).add continuous_const
  let y : YS := ⟨_, cont⟩
  have yv : ∀ t : Ico (0 : ℝ) 1, y t = β (a + c * t) + turn k := fun _ => rfl
  have re : ∀ t : Ico (0 : ℝ) 1, (y t).re = (β (a + c * t)).re := fun t => by
    rw [yv, Complex.add_re, turn_re, add_zero]
  have y0 : (y zeroY).im = 2 * π * Int.fract ((β a).im / (2 * π)) := by
    have e : a + c * ((zeroY : Ico (0 : ℝ) 1) : ℝ) = a := by
      show a + c * 0 = a
      ring
    rw [yv, e, Complex.add_im, turn_im, hk, Int.fract, Int.cast_neg]
    have := Real.two_pi_pos.ne'
    field_simp
    ring
  refine ⟨k, y, ⟨fun t => ?_, fun t => ?_, fun M => ?_, ?_, ?_⟩, ?_⟩
  · rw [yv, exp_add_turn]
    exact hβ.eq _ (maps _ t.2)
  · rw [re]
    exact hβ.re_le _ (maps _ t.2)
  · obtain ⟨δ, δ0, hδ⟩ := near _ (tendsto_atBot.1 lim (-(M : ℝ)))
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt δ0
    refine ⟨n, fun t ht => ?_⟩
    rw [re]
    exact hδ t t.2.2 (by linarith)
  · rw [y0]
    exact mul_nonneg Real.two_pi_pos.le (Int.fract_nonneg _)
  · rw [y0]
    exact mul_lt_of_lt_one_right Real.two_pi_pos (Int.fract_lt_one _)
  · apply Subset.antisymm
    · rintro _ ⟨t, rfl⟩
      exact ⟨_, maps _ t.2, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      obtain ⟨t, ht, e⟩ := onto s hs
      exact ⟨⟨t, ht⟩, by rw [yv]; exact congrArg (fun r => β r + turn k) e⟩

lemma lift_turn {b : Curve} {z : ℂ} {J J' : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β) (h : J' ⊆ J) (k : ℤ) :
    Lift b z J' fun s => β s + turn k :=
  ⟨(hβ.cont.mono h).add continuousOn_const,
    fun s hs => by rw [Complex.add_re, turn_re, add_zero]; exact hβ.re_le s (h hs),
    fun s hs => by rw [exp_add_turn]; exact hβ.eq s (h hs)⟩

/-! ## The statement -/

/-- **19.N19.4**, the arc of the walk in the chart: one Borel function of the filling and the parameter gives the arc of
the walk up to the merger, in the chart, and it ends at `x_σ(u)`. -/
theorem walk_arc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ a : Side → Curve × ℝ → Curve, (∀ σ, Measurable (a σ)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
            BlockChart (outward η 0 e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
                let B := walk (γ ^ 2) η (e.sign * s) i
                let σ := chartSide e i
                (a σ (b, u)).trace ⊆ closure half ∧ (a σ (b, u)).finish = realPt (σ.sign * axisEnd b u σ) ∧
                  (a σ (b, u)).map f = B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1 := by
  obtain ⟨a, am, ha⟩ := wall_arc
  refine ⟨a, am, fun {Ω} _ P h ξ hC => ?_⟩
  have hw : DenseRange (TopologicalSpace.denseSeq ℂ) := TopologicalSpace.denseRange_denseSeq ℂ
  have h1 := walk_arc_exists_of γ P h ξ hγ hC (MoT.Pf.S19_At0.staysInBlocks γ hγ P h ξ hC)
    (MoT.Pf.S19_N19_8.pieces_of_charts (MoT.Pf.S19_At0.pieceCharts γ hγ P h ξ hC))
    (MoT.Pf.S19_At0.marks γ hγ P h ξ hC) (MoT.Pf.S19_At0.banks γ hγ P h ξ hC)
    (MoT.Pf.S19_At0.filling γ hγ P h ξ hC) _ hw (markedArc γ hγ P h ξ hC _)
  have h2 := MoT.Pf.S19_N19_4b.n19_8_dense γ hγ P h ξ hC
  have h3 := MoT.Pf.S19_N19_4p6.sample γ hγ P h ξ hC
  have h4 := ae_point γ hγ P h ξ hC
  have h5 := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1
  filter_upwards [h1, h2, h3, h4, h5] with x hG hdens hsam hpt hGW
  intro η e V f b hV hb i
  have hgood : ∀ᵐ s : ℝ, GoodWalks γ (h x) η
      (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => e.sign * s)) := by
    have g1 : ∀ᵐ t : ℝ, GoodWalks γ (h x) η
        (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => t)) :=
      (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae hGW
    exact MoT.Pf.S19_N19_4b.ae_side e g1
  filter_upwards [hG e V f b hV hb i, hdens e V hV i, MoT.Pf.S19_N19_4b.ae_side e hpt, hgood]
    with s hGs' hds hps hGs
  intro hs hsV u hu z hz hbu hfz B σ
  obtain ⟨G, Gc, Gspec, G0, Gm⟩ := hGs' hs hsV u hu z hz hbu hfz
  obtain ⟨z0, hz0, rfl⟩ := hz
  have hz : pt z0 ∈ half := ⟨z0, hz0, rfl⟩
  have zim : 0 < z0.im := im_pos_of_half hz
  set p : ℂ := η.η (e.sign * s) with hp
  obtain ⟨hmark, ⟨a0, a1, W, FF, hroot⟩, hthr⟩ := hps
  change η.through p = e.sign * s at hthr
  obtain ⟨-, hwalk, htimes⟩ := hsam p hmark a0 a1 W FF hroot e s hthr.symm hs
  set c := reroot (ξ x) ((ξ x).through p) with hc
  obtain ⟨hopp, u1, u2, τ, u10, u1u, uu2, u21, stay, ne0, ne1, pc0, pc1, tc0, tc1, ev0, ev1, cov0, cov1⟩ :=
    htimes V f b hV hb hsV u hu (pt z0) hz hbu hfz
  set J1 : Set ℝ := {r | r ∈ Ioc u2 1 ∧ f (b.run r) ≠ pole} with hJ1
  -- the chart
  obtain ⟨x1, y1, hchart⟩ := hb.1
  have hf : Extended f half V := hchart.1
  have hVo : IsOpen V := hf.1.2.1.1
  have hbtr : b.trace = closure half := hb.2.2.2.1
  have hpoleV : pole ∉ V := by
    obtain ⟨q0, -, rfl⟩ := hV
    intro h
    obtain ⟨y, -, hy⟩ := connectedComponentIn_subset _ _ h
    exact OnePoint.coe_ne_infty y hy
  obtain ⟨F, hF0⟩ := exists_logChart hchart hpoleV hz hfz
  have hF := logChart_translate hF0
  have hpoleV' : pole ∉ IGBlueprint.translate (-p) '' V := by
    rintro ⟨q, hq, e'⟩
    exact hpoleV ((translate_eq_pole p q).1 e' ▸ hq)
  have hVo' : IsOpen (IGBlueprint.translate (-p) '' V) := isOpen_translate_image hVo p
  have hvV' : pt (0 : ℂ) ∈ IGBlueprint.translate (-p) '' V := (mem_translate_image p 0 V).2 (by rw [zero_add]; exact hsV)
  have maps : MapsTo (fun q => IGBlueprint.translate (-p) (f q)) half (IGBlueprint.translate (-p) '' V) := fun q hq =>
    mem_image_of_mem _ (hf.1.2.2.1.mapsTo hq)
  have inhalf : ∀ ζ : ℂ, ζ ∈ left → unDisc z0 (Complex.exp ζ) ∈ half := fun ζ hζ => by
    refine unDisc_mem_half zim (mem_ball_zero_iff.2 ?_)
    rw [Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 hζ
  have sub : left ⊆ dom (fun q => IGBlueprint.translate (-p) (f q)) z0 := fun ζ hζ =>
    ⟨le_of_lt hζ, fun h => hpoleV' (h ▸ maps (inhalf ζ hζ))⟩
  -- the two lifts
  obtain ⟨β, β', lb, lb', t0, t1⟩ := exists_lift hbtr hz u10 (u1u.trans uu2) u21 stay
  have u20 : 0 < u2 := u10.trans_le (u1u.trans uu2)
  obtain ⟨k1, d1, l1, r1⟩ := mkLift lb (a := 0) (c := u1)
    (fun t ht => ⟨by rw [zero_add]; exact mul_nonneg u10.le ht.1, by
      rw [zero_add]; exact mul_lt_of_lt_one_right u10 ht.2⟩)
    (fun r hr => ⟨r / u1, ⟨div_nonneg hr.1 u10.le, (div_lt_one u10).2 hr.2⟩, by
      rw [zero_add, mul_div_cancel₀ _ u10.ne']⟩) t0
    (fun A hA => by
      obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 hA
      refine ⟨ε / u1, div_pos ε0 u10, fun t ht1 htδ => hε ⟨?_, ?_⟩⟩
      · have h1 : u1 * (1 - t) < ε := by
          have := mul_lt_mul_of_pos_left (show 1 - t < ε / u1 by linarith) u10
          rwa [mul_div_cancel₀ _ u10.ne'] at this
        have h2 : u1 * t < u1 := mul_lt_of_lt_one_right u10 ht1
        rw [mem_ball, Real.dist_eq, zero_add, abs_lt]
        constructor <;> nlinarith
      · show 0 + u1 * t < u1
        rw [zero_add]
        exact mul_lt_of_lt_one_right u10 ht1)
  obtain ⟨k2, d2, l2, r2⟩ := mkLift lb' (a := 1) (c := u2 - 1)
    (fun t ht => ⟨by nlinarith [ht.2], by nlinarith [ht.1]⟩)
    (fun r hr => ⟨(1 - r) / (1 - u2), ⟨div_nonneg (by linarith [hr.2]) (by linarith),
      (div_lt_one (by linarith)).2 (by linarith [hr.1])⟩, by
      have : (1 - u2) ≠ 0 := by linarith
      field_simp
      ring⟩) t1
    (fun A hA => by
      obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhdsWithin_iff.1 hA
      have h12 : 0 < 1 - u2 := by linarith
      refine ⟨ε / (1 - u2), div_pos ε0 h12, fun t ht1 htδ => hε ⟨?_, ?_⟩⟩
      · have h1 : (1 - u2) * (1 - t) < ε := by
          have := mul_lt_mul_of_pos_left (show 1 - t < ε / (1 - u2) by linarith) h12
          rwa [mul_div_cancel₀ _ h12.ne'] at this
        have h2 : 0 < (1 - u2) * (1 - t) := mul_pos h12 (by linarith)
        rw [mem_ball, Real.dist_eq, abs_lt]
        constructor <;> nlinarith
      · show u2 < 1 + (u2 - 1) * t
        nlinarith [mul_pos h12 (show 0 < 1 - t by linarith)])
  set d : Dat := (d1, d2, u1, u2, z0) with hd'
  have hData : Data (b, u) d :=
    ⟨hbu, zim, u10, u1u, uu2, u21, fun r hr => (stay r ⟨u10.le.trans hr.1, hr.2.trans u21.le⟩).2 hr, l1, l2⟩
  have J1sub : J1 ⊆ Ioc u2 1 := fun r hr => hr.1
  set β1 : ℝ → ℂ := fun r => β r + turn k1 with hβ1
  set β2 : ℝ → ℂ := fun r => β' r + turn k2 with hβ2
  have lb1 : Lift b z0 (Ico 0 u1) β1 := lift_turn lb (Subset.refl _) k1
  have lb2 : Lift b z0 J1 β2 := lift_turn lb' J1sub k2
  have c1 : cov d1 = β1 '' Ico 0 u1 ∩ left := by
    show range d1 ∩ left = _
    rw [r1]
  have c2 : cov d2 = β2 '' J1 ∩ left := by
    show range d2 ∩ left = _
    rw [r2]
    apply Subset.antisymm
    · rintro q ⟨⟨r, hr, rfl⟩, hq⟩
      refine ⟨⟨r, ⟨hr, fun hpole => ?_⟩, rfl⟩, hq⟩
      have e1 : unDisc z0 (Complex.exp (β' r + turn k2)) = b.run r := by
        rw [exp_add_turn]; exact lb'.eq r hr
      exact hpoleV (hpole ▸ hf.1.2.2.1.mapsTo (e1 ▸ inhalf _ hq))
    · exact inter_subset_inter_left _ (image_mono J1sub)
  -- the two sides
  have h0S : (0 : ℂ) ∈ seeds 0 := mem_insert _ _
  have hS : Dense (seeds 0) := IGBlueprint.Lib.N32_1Fin.dense_dy.mono (subset_insert _ _)
  obtain ⟨dd0, hdd⟩ := W.alt 0 h0S
  have J0I : Ico 0 u1 ⊆ unitInterval := fun r hr => ⟨hr.1, hr.2.le.trans (u1u.trans hu.2)⟩
  have J1I : J1 ⊆ unitInterval := fun r hr => ⟨u20.le.trans hr.1.1.le, hr.1.2⟩
  have fin0 : ∀ r ∈ Ico 0 u1, (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) ≠ pole := fun r hr h => by
    have := (translate_eq_pole p _).1 h
    rw [(ev0 r hr).2] at this
    exact OnePoint.coe_ne_infty _ this
  have fin1 : ∀ r ∈ J1, (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) ≠ pole := fun r hr h =>
    hr.2 ((translate_eq_pole p _).1 h)
  have ends0 : ∀ r ∈ closure (Ico 0 u1), b.run r ∈ half → b.run r ≠ pt z0 → r ∈ Ico 0 u1 := by
    intro r hr _ hne
    rw [closure_Ico u10.ne] at hr
    refine ⟨hr.1, hr.2.lt_of_ne fun e1 => hne ?_⟩
    exact (stay r ⟨hr.1, hr.2.trans (u1u.trans hu.2)⟩).2 ⟨e1.ge, e1.le.trans (u1u.trans uu2)⟩
  have ends1 : ∀ r ∈ closure J1, b.run r ∈ half → b.run r ≠ pt z0 → r ∈ J1 := by
    intro r hr hh hne
    have h6 : r ∈ Icc u2 1 := by
      have := closure_mono J1sub hr
      rwa [closure_Ioc u21.ne] at this
    refine ⟨⟨h6.1.lt_of_ne fun e1 => hne ?_, h6.2⟩, fun h => hpoleV (h ▸ hf.1.2.2.1.mapsTo hh)⟩
    exact (stay r ⟨u20.le.trans h6.1, h6.2⟩).2 ⟨(u1u.trans uu2).trans h6.1, e1.ge⟩
  have val : ∀ r : ℝ, ∀ w : ℂ, f (b.run r) = pt (w + p) → (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) = pt w := by
    intro r w h
    show IGBlueprint.translate (-p) (f (b.run r)) = pt w
    rw [h]
    show pt (w + p + -p) = pt w
    rw [add_neg_cancel_right]
  have hc0 : ∀ r ∈ Ico 0 u1, (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) = pt (c.η (τ r)) := fun r hr =>
    val r _ (ev0 r hr).2
  have hc1 : ∀ r ∈ J1, (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) = pt (c.η (τ r)) := fun r hr =>
    val r _ (ev1 r hr).2
  have T0 : c.through 0 = 0 := FF.zero
  have cover0 : ∀ t, e.sign * t < 0 → pt (c.η t) ∈ IGBlueprint.translate (-p) '' V →
      ∃ r ∈ Ico 0 u1, (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) = pt (c.η t) := by
    intro t ht htV
    obtain ⟨r, hr, e1⟩ := cov0 t ht ((mem_translate_image p _ V).1 htV)
    exact ⟨r, hr, e1 ▸ hc0 r hr⟩
  have cover1 : ∀ t, 0 < e.sign * t → pt (c.η t) ∈ IGBlueprint.translate (-p) '' V →
      ∃ r ∈ J1, (fun q => IGBlueprint.translate (-p) (f q)) (b.run r) = pt (c.η t) := by
    intro t ht htV
    obtain ⟨r, hr, e1⟩ := cov1 t ht ((mem_translate_image p _ V).1 htV)
    exact ⟨r, hr, e1 ▸ hc1 r hr⟩
  have sides : ∃ n m : ℤ,
      F '' e.select (cov d2) (cov d1) = closure (Bnd a0 a1 dd0 n 0) ∩ logSet (IGBlueprint.translate (-p) '' V) 0 ∧
      F '' e.select (cov d1) (cov d2) = closure (Bnd a1 a0 (1 - dd0) m 0) ∩ logSet (IGBlueprint.translate (-p) '' V) 0 := by
    cases he : e
    · -- the past half is on the left: the first lift is the future one
      have s0 : ∀ r : ℝ, Side.left.sign * r = -r := fun r => by simp [Side.sign, Side.select]
      obtain ⟨n, hn⟩ := past_side (W := W) (hv := h0S) (hd := hdd) hS FF hF hpoleV' hVo' hz maps lb2 J1I pc1 ne1
        fin1 ends1 tc1
        (fun r hr => by
          have := (ev1 r hr).1
          rw [he, s0] at this
          rw [T0]; linarith)
        hc1
        (fun t ht htV => cover1 t (by rw [T0] at ht; rw [he, s0]; linarith) htV)
      obtain ⟨m, hm⟩ := future_side (W := W) (hv := h0S) (hd := hdd) hS FF hF hpoleV' hVo' hz maps lb1 J0I pc0 ne0
        fin0 ends0 tc0
        (fun r hr => by
          have := (ev0 r hr).1
          rw [he, s0] at this
          rw [T0]; linarith)
        hc0
        (fun t ht htV => cover0 t (by rw [T0] at ht; rw [he, s0]; linarith) htV)
      exact ⟨n, m, by simpa only [Side.select, c1, c2, if_true, if_false, reduceCtorEq] using hn,
        by simpa only [Side.select, c1, c2, if_true, if_false, reduceCtorEq] using hm⟩
    · have s1 : ∀ r : ℝ, Side.right.sign * r = r := fun r => by simp [Side.sign, Side.select]
      obtain ⟨n, hn⟩ := past_side (W := W) (hv := h0S) (hd := hdd) hS FF hF hpoleV' hVo' hz maps lb1 J0I pc0 ne0
        fin0 ends0 tc0
        (fun r hr => by
          have := (ev0 r hr).1
          rw [he, s1] at this
          rw [T0]; exact this)
        hc0
        (fun t ht htV => cover0 t (by rw [T0] at ht; rw [he, s1]; exact ht) htV)
      obtain ⟨m, hm⟩ := future_side (W := W) (hv := h0S) (hd := hdd) hS FF hF hpoleV' hVo' hz maps lb2 J1I pc1 ne1
        fin1 ends1 tc1
        (fun r hr => by
          have := (ev1 r hr).1
          rw [he, s1] at this
          rw [T0]; exact this)
        hc1
        (fun t ht htV => cover1 t (by rw [T0] at ht; rw [he, s1]; exact ht) htV)
      exact ⟨n, m, by simpa only [Side.select, c1, c2, if_true, if_false, reduceCtorEq] using hn,
        by simpa only [Side.select, c1, c2, if_true, if_false, reduceCtorEq] using hm⟩
  obtain ⟨n, m, PA, PB⟩ := sides
  obtain ⟨j₀, hR, hKs, hfar⟩ := walls_side W h0S hdd hF sub (A1 := cov d1) (A2 := cov d2) inter_subset_right
    inter_subset_right e PA PB hVo' hvV'
  have hrun := run'_iff (dd := d) W h0S hF sub l1 l2 hR hfar
  -- the arc on the wall of this colour
  obtain ⟨K, hK⟩ := hKs i
  set E : PlaneRay := (i.select a0 a1) 0 with hE
  have hNice : Nice E := by
    show Nice ((i.select a0 a1) 0)
    cases i
    exacts [W.nL 0 h0S, W.nR 0 h0S]
  have cl : IsClosedEmbedding (line E K) := isClosedEmbedding_line (properLine hNice K)
  have hRidge := hNice.ridge 0
  let X : RawCurve := ⟨fun v => IGBlueprint.translate p (rawX hRidge v),
    (IGBlueprint.Lib.N5_2.continuous_translate p).comp (rawX hRidge).continuous⟩
  have hBX : Curve.ofRaw X = B := by
    have e1 : i.select (cv a0 0) (cv a1 0) = crv (pos E 0) 0 := by
      cases hi : i <;> simp only [hE, hi, Side.select] <;> rfl
    show _ = walk (γ ^ 2) η (e.sign * s) i
    rw [hwalk i, e1, crv_eq hRidge,
      IGBlueprint.Lib.N17_2Chart.map_ofRaw (p := rawX hRidge) (g := IGBlueprint.translate p) (K := univ) isCompact_univ
        (fun _ => mem_univ _) (IGBlueprint.Lib.N5_2.continuous_translate p).continuousOn]
    rfl
  have X1 : X 1 = pole := by
    show IGBlueprint.translate p (pathX (pos E 0) 0 ((1 : unitInterval) : ℝ)) = pole
    rw [pathX, if_neg (by norm_num), if_neg (by norm_num)]
    rfl
  have Xm : ∀ v : unitInterval, 0 < (v : ℝ) → (v : ℝ) < 1 → X v = pt (Complex.exp (line E K (lg v)) + p) := by
    intro v v0 v1
    show IGBlueprint.translate p (pathX (pos E 0) 0 (v : ℝ)) = _
    rw [pathX, if_neg (not_le.2 v0), if_pos v1]
    have e1 : Complex.exp (line E K (lg v)) + 0 = pos E 0 (lg v) := exp_line hNice K (lg v)
    rw [add_zero] at e1
    rw [e1]
    rfl
  set S := markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => e.sign * s) with hSS
  have h0T : (0 : ℝ) ∈ S := Or.inl (Or.inr ⟨0, rfl⟩)
  have htS : e.sign * s ∈ S := Or.inr ⟨0, rfl⟩
  have ht0 : e.sign * s ≠ 0 := by
    cases e <;> simp only [Side.sign, Side.select] <;> intro h <;> linarith
  have lB : Light B := light_walk hGs htS i
  set D := walk (γ ^ 2) η 0 i with hD
  have lD : Light D := light_walk hGs h0T i
  have hmB := hGs.merge _ htS 0 h0T ht0 i
  change IsLeast (B.tailPairs D) (B.merger D) at hmB
  set μ := B.merger D with hμ
  have hμ1 : μ.1 ∈ Ioo (0 : ℝ) 1 := hmB.1.1
  have hμ2 : μ.2 ∈ Ioo (0 : ℝ) 1 := hmB.1.2.1
  have hdense : Icc 0 μ.1 ⊆ closure {r ∈ Icc 0 μ.1 | B.run r ∈ V} := hds hs hsV
  have hout : ∀ r ∈ Ioc μ.1 1, B.run r ∉ V := by
    intro r hr hrV
    obtain ⟨φ, -, -, -, φ1, φrun, φpart⟩ :=
      tail_change ⟨hμ1.1.le, hμ1.2⟩ ⟨hμ2.1.le, hμ2.2⟩ lB lD hmB.1.2.2
    have φI : φ r ∈ unitInterval := by
      rcases hr.2.lt_or_eq with h | h
      · have := (φpart r ⟨hr.1.le, h⟩).1
        exact ⟨hμ2.1.le.trans this.1, this.2.le⟩
      · rw [h, φ1]; exact ⟨zero_le_one, le_rfl⟩
    rw [φrun r ⟨hr.1.le, hr.2⟩] at hrV
    have hne : D.run (φ r) ≠ pole := fun h => hpoleV (h ▸ hrV)
    obtain ⟨q, hq⟩ := OnePoint.ne_infty_iff_exists.1 hne
    change pt q = D.run (φ r) at hq
    have hqD : q ∈ D.finiteTrace := ⟨φ r, φI, hq.symm⟩
    have hqc : q ∈ MoT.Sfc.cut η 0 := by
      rw [hGs.frontier 0 h0T]
      cases hi : i
      · exact Or.inl (by simpa only [hD, hi] using hqD)
      · exact Or.inr (by simpa only [hD, hi] using hqD)
    have hqo : q ∈ halfImage η 0 e.opp := by
      cases e
      · exact hqc.2
      · exact hqc.1
    exact hopp q hqo (hq ▸ hrV)
  obtain ⟨α, G', G'v, Gs, re, inj, tip, dense, img⟩ :=
    arc_exists hf hpoleV hz hfz hF (R := shiftSet (cov d1) (cov d2) (j₀ + (chartSide e i).select 0 1))
      (fun q hq => hq.1.2) cl.continuous cl.injective hK lB hBX X1 Xm hμ1 hdense hout Gc Gspec G0
  have G'0 : G' 0 = pt z0 := by
    rw [G'v, show μ.1 * ((0 : unitInterval) : ℝ) = 0 by simp]
    exact G0
  have harc := arc_of hData (j := j₀ + (chartSide e i).select 0 1) G'0 Gs re inj tip dense img
  have haG : a σ (b, u) = Curve.ofRaw G' := ha (b, u) d hData j₀ hrun σ α G' harc
  have hmv : ∀ v : unitInterval, μ.1 * v ∈ Icc (0 : ℝ) μ.1 := fun v =>
    ⟨mul_nonneg hμ1.1.le v.2.1, mul_le_of_le_one_right hμ1.1.le v.2.2⟩
  rw [haG]
  refine ⟨?_, ?_, ?_⟩
  · have e1 : (Curve.ofRaw G').trace = range G' := IGBlueprint.Lib.N19_2.trace_ofRaw G'
    rw [e1]
    rintro _ ⟨v, rfl⟩
    rw [G'v]
    exact (Gspec _ (hmv v)).1
  · rw [IGBlueprint.Lib.N4_3Rep.finish_ofRaw, G'v, show μ.1 * ((1 : unitInterval) : ℝ) = μ.1 by simp]
    exact Gm
  · rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw (p := G') (g := f) (K := closure half) isClosed_closure.isCompact
      (fun v => by rw [G'v]; exact (Gspec _ (hmv v)).1) hf.2]
    let k : RawCurve := ⟨fun v => B.run (μ.1 * v), (IGBlueprint.Lib.N17_2Window.continuous_run B).comp (by fun_prop)⟩
    have e2 : B.part 0 μ.1 = Curve.ofRaw k := IGBlueprint.Lib.N17_2Chart.ofFun_eq fun r => by
      show B.run (μ.1 * r) = B.run (0 + (μ.1 - 0) * r)
      rw [zero_add, sub_zero]
    rw [e2]
    congr 1
    ext v
    show f (G' v) = B.run (μ.1 * v)
    rw [G'v]
    exact (Gspec _ (hmv v)).2

/-- **19.N19.4, second half.** The walk up to the merger, pulled back to the chart, is one Borel function of the filling
and the parameter. -/
theorem n19_4_arc (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ a : Side → Curve × ℝ → Curve, (∀ σ, Measurable (a σ)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
            BlockChart (outward η 0 e) V f b → ∀ i : Side,
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
                let B := walk (γ ^ 2) η (e.sign * s) i
                ∀ α : Curve, α.trace ⊆ closure half → α.map f = B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1 →
                  α = a (chartSide e i) (b, u) := by
  obtain ⟨a, ha, H⟩ := walk_arc γ hγ
  refine ⟨a, ha, fun {Ω} _ P h ξ hC => ?_⟩
  filter_upwards [H P h ξ hC, MoT.Pf.S19_N19_4b.walk_dense γ hγ P h ξ hC] with x hx hD
  intro η e V f b hV hb i
  obtain ⟨x0, y0, hchart⟩ := hb.1
  filter_upwards [hx e V f b hV hb i, hD e V hV i] with s hs hd
  intro hs0 hsV u hu z hz hbu hfz B α hα hαf
  obtain ⟨h1, -, h2⟩ := hs hs0 hsV u hu z hz hbu hfz
  exact MoT.Pf.S19_N19_4b.curve_eq_of_dense hchart.1 hα h1 hαf h2 (hd hs0 hsV)

end MoT.Pf.S19_N19_4bH
