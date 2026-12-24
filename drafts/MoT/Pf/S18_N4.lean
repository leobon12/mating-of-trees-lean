import MoT.Pf.S18_N4o
import MoT.Anc_16_1
import IGBlueprint.Lib.N4_6RandomMap

/-!
# 18.N18.4: each walk from a mark or a typical time has one length common to both banks

This theorem is REDUCED to the following statements, which are stated and **not proved**:

* `MoT.Sfc.quantum_clock`,
* `MoT.Anc.anc_16_1` (used through `anc_16_1_outward`),
* `slit_chart_length`, `slit_chart_edge`, `rerooting`, `reroot_ac`, `walks_at_marks` (file `S18_N4o`).

`n18_4` is the statement for the marks, the fixed times and almost every time. `n18_4_prod` is the product form: almost
every (sample, time) for the product of the law and Lebesgue measure. `n18_4_edge` is the edge rule of the field in every
shore chart of every such walk.

No version of the walks is chosen. The property carried from time `0` to the time `t` is: the walks of the contour, dilated
by `e^s` and dilated back, are one curve for almost every `s`, and this curve has the two clauses. This property is exactly
invariant under the dilation which `rerooting` produces, although that dilation depends on the sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N32_2Fin MoT.Sfc MoT.Anc
  MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b MoT.Pf.S23_P1

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel
attribute [-instance] curveTopology

/-! ### The two clauses together, and a similarity of the plane -/

/-- The edge rule in every shore chart of the curve. -/
def Edge (γ : ℝ) (h : PlaneField) (A : Curve) : Prop :=
  ∀ (j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart A j F J u →
    EdgeRule γ hWin J (chg γ hWin (localCoord F) h)

/-- The common length and the edge rule. -/
def Good2 (γ : ℝ) (h : PlaneField) (A : Curve) (s : Sph) : Prop := Good γ h A s ∧ Edge γ h A

/-- A shore chart of the moved curve is a shore chart of the curve before the move, with the same field in the chart. -/
theorem edge_move {γ : ℝ} {h : PlaneField} {A' : Curve} {a v : ℂ} (ha : a ≠ 0) (hne : A'.start ≠ A'.finish)
    (hA : (A'.map (aff a v ha)).finish = pole) (hg : Edge γ (chg γ ⊤ (fun z => a * z + v) h) A') :
    Edge γ h (A'.map (aff a v ha)) := by
  set Φ := aff a v ha with hΦ
  obtain ⟨e, e0, e1, hrun⟩ := exists_time A' hne Φ
  have hback : ∀ t, A'.run (e.symm t) = Φ.symm ((A'.map Φ).run t) := fun t => by
    have := hrun (e.symm t)
    rw [e.apply_symm_apply] at this
    rw [this, Φ.symm_apply_apply]
  have es0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, e0]
  have es1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, e1]
  have hsymm : ∀ z, Φ.symm (pt z) = pt (a⁻¹ * z + -(a⁻¹ * v)) := fun z => by
    rw [Φ.symm_apply_eq, hΦ, aff_pt]
    congr 1
    field_simp
    ring
  have hsymmpole : Φ.symm pole = pole := by
    rw [Φ.symm_apply_eq, hΦ, aff_pole]
  intro j F J u hc
  have hc' : ShoreChart A' j (Φ.symm ∘ F) J (e.symm ∘ u) := chart_move es0 es1 hback hsymm hsymmpole hc
  have key := hg j _ _ _ hc'
  have hfin' : A'.finish = pole := by
    have := hrun 1
    rw [e1] at this
    have h1 : Φ (A'.run 1) = pole := by rw [← this]; exact hA
    exact Φ.injective (show Φ (A'.run 1) = Φ pole by rw [h1, hΦ, aff_pole])
  have hcf := conf_chart hfin' hc'
  have hcF := conf_chart hA hc
  have heq : EqOn ((fun z => a * z + v) ∘ localCoord (Φ.symm ∘ F)) (localCoord F) (points hWin) := by
    intro z hz
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hcF.2 z hz)
    show a * value (Φ.symm (F (pt z))) + v = value (F (pt z))
    rw [← hw]
    show a * value (Φ.symm (pt w)) + v = value (pt w)
    rw [hsymm]
    show a * (a⁻¹ * w + -(a⁻¹ * v)) + v = w
    field_simp
    ring
  have hchg : chg γ hWin (localCoord (Φ.symm ∘ F)) (chg γ ⊤ (fun z => a * z + v) h) =
      chg γ hWin (localCoord F) h := by
    rw [MoT.chg_comp γ (conf_affine ha v) hcf.1]
    refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
    have hd := heq.deriv hWin.isOpen hz
    simp only [corr, hd]
  rwa [hchg] at key

theorem good2_move {γ : ℝ} {h : PlaneField} {A' : Curve} {a v : ℂ} (ha : a ≠ 0)
    (hg : Good2 γ (chg γ ⊤ (fun z => a * z + v) h) A' (pt 0)) : Good2 γ h (A'.map (aff a v ha)) (pt v) := by
  have h1 := good_move ha hg.1
  refine ⟨h1, edge_move ha ?_ h1.1.2.1 hg.2⟩
  rw [hg.1.1.1, hg.1.1.2.1]
  exact OnePoint.coe_ne_infty 0

/-! ### Dilations -/

/-- The dilation of the sphere by `e^s`. -/
def dil (s : ℝ) : Sph ≃ₜ Sph := aff (Real.exp s : ℂ) 0 (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s))

theorem dil_pt (s : ℝ) (z : ℂ) : dil s (pt z) = pt ((Real.exp s : ℂ) * z) := by
  rw [dil, aff_pt, add_zero]

theorem dil_pole (s : ℝ) : dil s pole = pole := rfl

theorem dil_dil (s u : ℝ) : (dil u : Sph → Sph) ∘ dil s = dil (s + u) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show dil u (dil s (pt z)) = dil (s + u) (pt z)
    rw [dil_pt, dil_pt, dil_pt, Real.exp_add, Complex.ofReal_mul]
    congr 1
    ring

theorem dil_zero : (dil 0 : Sph → Sph) = id := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show dil 0 (pt z) = pt z
    rw [dil_pt, Real.exp_zero, Complex.ofReal_one, one_mul]

theorem map_dil (A : Curve) (s u : ℝ) : (A.map (dil s)).map (dil u) = A.map (dil (s + u)) := by
  rw [IGBlueprint.Lib.N15_8Fin.map_comp (dil s).continuous (dil u).continuous, dil_dil]

theorem map_dil_zero (A : Curve) : A.map (dil 0) = A := by
  rw [dil_zero]
  exact IGBlueprint.Lib.N1_1.map_id A

theorem measurable_map_dil : Measurable fun q : ℝ × Curve => q.2.map (dil q.1) := by
  haveI : CompactSpace (univ : Set Sph) := isCompact_iff_compactSpace.1 isCompact_univ
  let f : ℝ → C((univ : Set Sph), Sph) := fun s =>
    ⟨fun z => dil s z, (dil s).continuous.comp continuous_subtype_val⟩
  have hf : Measurable f := by
    refine ContinuousMap.measurable_iff_eval.2 fun z => ?_
    obtain ⟨z, -⟩ := z
    show Measurable fun s => dil s z
    induction z using OnePoint.rec with
    | infty => exact measurable_const
    | coe y =>
      have e : (fun s => dil s (pt y)) = fun s => pt ((Real.exp s : ℂ) * y) := funext fun s => dil_pt s y
      show Measurable fun s => dil s (pt y)
      rw [e]
      exact (OnePoint.continuous_coe.comp
        ((Complex.continuous_ofReal.comp Real.continuous_exp).mul continuous_const)).measurable
  have h := (N4_6RandomMap.measurable_rawImage (K := univ) isCompact_univ ⟨pole, mem_univ _⟩).comp
    ((hf.comp measurable_fst).prodMk (measurable_snd (α := ℝ) (β := Curve)))
  have h2 := CurveBorel.continuous_ofRaw.measurable.comp h
  have e : (fun q : ℝ × Curve => q.2.map (dil q.1)) =
      Curve.ofRaw ∘ ((fun p : C((univ : Set Sph), Sph) × Curve => N4_6RandomMap.rawImage p.1 p.2) ∘
        fun a : ℝ × Curve => ((f ∘ Prod.fst) a, a.2)) := by
    funext q
    exact (N4_6RandomMap.rawImage_eq (F := dil q.1) (f := f q.1) isCompact_univ (dil q.1).continuous.continuousOn
      (fun _ => rfl) (subset_univ _)).symm
  rw [e]
  exact h2

/-! ### Contours: a measurable reading -/

/-- The value of a continuous contour, and `0` for the other ones. -/
def ev (u : ℝ) (c : Contour) : ℂ := if Continuous c.η then c.η u else 0

theorem ev_eq {c : Contour} (hc : Continuous c.η) (u : ℝ) : ev u c = c.η u := if_pos hc

theorem continuous_ev (c : Contour) : Continuous fun u => ev u c := by
  unfold ev
  by_cases hc : Continuous c.η
  · simpa only [if_pos hc] using hc
  · simpa only [if_neg hc] using continuous_const

theorem measurableSet_cont : MeasurableSet {c : Contour | Continuous c.η} := by
  have h : Measurable fun c : Contour => decide (Continuous c.η) :=
    measurable_snd.comp (comap_measurable fun c : Contour => (c.η, decide (Continuous c.η)))
  have e : {c : Contour | Continuous c.η} = (fun c : Contour => decide (Continuous c.η)) ⁻¹' {true} := by
    ext c
    exact (decide_eq_true_iff).symm
  rw [e]
  exact h (measurableSet_singleton true)

theorem measurable_ev : Measurable fun q : ℝ × Contour => ev q.1 q.2 := by
  have h : ∀ u, Measurable fun c : Contour => ev u c := fun u =>
    Measurable.ite measurableSet_cont (meas_eval u) measurable_const
  exact measurable_uncurry_of_continuous_of_measurable (u := fun u c => ev u c)
    continuous_ev h

theorem measurable_of_cont {X : Type} [MeasurableSpace X] (g : X → Contour) (h1 : ∀ t, Measurable fun x => (g x).η t)
    (h2 : ∀ x, Continuous (g x).η) : Measurable g :=
  meas_contour g h1 (by
    have : (fun x => decide (Continuous (g x).η)) = fun _ => true := funext fun x => decide_eq_true (h2 x)
    rw [this]
    exact measurable_const)

/-- The contour re-rooted at `t`, measurably in the time and the contour. -/
def rr (t : ℝ) (c : Contour) : Contour := ⟨fun s => ev (t + s) c - ev t c⟩

theorem rr_eq {c : Contour} (hc : Continuous c.η) (t : ℝ) : rr t c = reroot c t :=
  congrArg Contour.mk (funext fun s => by simp only [ev_eq hc])

theorem measurable_rr : Measurable fun q : ℝ × Contour => rr q.1 q.2 := by
  refine measurable_of_cont _ (fun s => ?_) fun q =>
    ((continuous_ev q.2).comp (continuous_const.add continuous_id)).sub continuous_const
  exact (measurable_ev.comp (g := fun q : ℝ × Contour => ev q.1 q.2)
    (f := fun q : ℝ × Contour => (q.1 + s, q.2)) ((measurable_fst.add_const s).prodMk measurable_snd)).sub measurable_ev

/-- The dilation by `b` of an area-time contour, back in area time. -/
def Hb (b : ℝ) (c : Contour) : Contour := ⟨fun v => (b : ℂ) * c.η ((b ^ 2)⁻¹ * v)⟩

theorem Hb_Hb (a b : ℝ) (c : Contour) : Hb a (Hb b c) = Hb (a * b) c := by
  refine congrArg Contour.mk (funext fun v => ?_)
  show (a : ℂ) * ((b : ℂ) * c.η ((b ^ 2)⁻¹ * ((a ^ 2)⁻¹ * v))) = ((a * b : ℝ) : ℂ) * c.η (((a * b) ^ 2)⁻¹ * v)
  have e : (b ^ 2)⁻¹ * ((a ^ 2)⁻¹ * v) = ((a * b) ^ 2)⁻¹ * v := by
    rw [mul_pow, mul_inv]
    ring
  rw [e, Complex.ofReal_mul, mul_assoc]

theorem continuous_Hb {c : Contour} (hc : Continuous c.η) (b : ℝ) : Continuous (Hb b c).η :=
  continuous_const.mul (hc.comp (continuous_const.mul continuous_id))

/-- `Hb (e^s)`, measurably in `s` and the contour. -/
def Hm (s : ℝ) (c : Contour) : Contour :=
  ⟨fun v => (Real.exp s : ℂ) * ev ((Real.exp s ^ 2)⁻¹ * v) c⟩

theorem Hm_eq {c : Contour} (hc : Continuous c.η) (s : ℝ) : Hm s c = Hb (Real.exp s) c :=
  congrArg Contour.mk (funext fun v => by simp only [ev_eq hc])

theorem measurable_Hm : Measurable fun q : ℝ × Contour => Hm q.1 q.2 := by
  refine measurable_of_cont _ (fun v => ?_) fun q =>
    continuous_const.mul ((continuous_ev q.2).comp (continuous_const.mul continuous_id))
  have h1 : Measurable fun q : ℝ × Contour => (Real.exp q.1 : ℂ) :=
    (Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp measurable_fst
  have h2 : Measurable fun q : ℝ × Contour => (Real.exp q.1 ^ 2)⁻¹ * v :=
    (((Real.continuous_exp.measurable.comp measurable_fst).pow_const 2).inv).mul_const v
  exact h1.mul (measurable_ev.comp (g := fun q : ℝ × Contour => ev q.1 q.2)
    (f := fun q : ℝ × Contour => ((Real.exp q.1 ^ 2)⁻¹ * v, q.2)) (h2.prodMk measurable_snd))

/-! #### The volume clock, read at the rational times -/

/-- The volume clock of the contour at the rational time `q`. -/
def kap (c : Contour) (q : ℚ) : ℝ :=
  if 0 < q then (volume {z | Hit c.η 0 q z}).toReal
  else if q < 0 then -(volume {z | Hit c.η q 0 z}).toReal else 0

/-- The first rational time at which the clock passes `v`. -/
def sig (v : ℝ) (c : Contour) : ℝ := (⨅ q : ℚ, if v < kap c q then ((q : ℝ) : EReal) else ⊤).toReal

/-- The contour in area time, read from the clock at rational times. It is measurable in the contour. -/
def areaRead (c : Contour) : ℝ → ℂ := fun v => ev (sig v c) c

theorem measurable_kap (q : ℚ) : Measurable fun c : Contour => kap c q := by
  unfold kap
  split_ifs
  · exact (meas_area 0 q).ennreal_toReal
  · exact (meas_area q 0).ennreal_toReal.neg
  · exact measurable_const

theorem measurable_areaRead : Measurable areaRead := by
  refine measurable_pi_iff.2 fun v => ?_
  have hs : Measurable fun c : Contour => sig v c := by
    refine (Measurable.iInf fun q => ?_).ereal_toReal
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_kap q)) measurable_const measurable_const
  exact measurable_ev.comp (g := fun q : ℝ × Contour => ev q.1 q.2)
    (f := fun c : Contour => (sig v c, c)) (hs.prodMk measurable_id)

theorem kap_retime {e : Contour} (he : Continuous e.η) (hA : e.areaTime) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (q : ℚ) :
    kap (retime e τ) q = τ q := by
  have hc : Continuous (retime e τ).η := he.comp τ.continuous
  have hint : ∀ a b : ℝ, (retime e τ).interval a b = e.interval (τ a) (τ b) := fun a b => by
    show (e.η ∘ τ) '' Icc a b = e.η '' Icc (τ a) (τ b)
    rw [image_comp, τ.image_Icc]
  have hvol : ∀ a b : ℝ, a < b → volume {z | Hit (retime e τ).η a b z} = ENNReal.ofReal (τ b - τ a) :=
    fun a b hab => by
      rw [hit_set hc hab, hint, hA _ _ (τ.monotone hab.le)]
  unfold kap
  split_ifs with h1 h2
  · have h : (0 : ℝ) < q := by exact_mod_cast h1
    rw [hvol _ _ h, h0, sub_zero, ENNReal.toReal_ofReal]
    rw [← h0]
    exact τ.monotone h.le
  · have h : (q : ℝ) < 0 := by exact_mod_cast h2
    have hq : τ q ≤ 0 := h0 ▸ τ.monotone h.le
    rw [hvol _ _ h, h0, zero_sub, ENNReal.toReal_ofReal (neg_nonneg.2 hq), neg_neg]
  · have : q = 0 := le_antisymm (not_lt.1 h1) (not_lt.1 h2)
    rw [this, Rat.cast_zero, h0]

/-- Of a change of clock of an area-time contour, `areaRead` gives back the area-time contour. -/
theorem areaRead_retime {e : Contour} (he : Continuous e.η) (hA : e.areaTime) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) :
    areaRead (retime e τ) = e.η := by
  funext v
  have hsig : sig v (retime e τ) = τ.symm v := by
    have hinf : (⨅ q : ℚ, if v < kap (retime e τ) q then ((q : ℝ) : EReal) else ⊤) = ((τ.symm v : ℝ) : EReal) := by
      have hiff : ∀ q : ℚ, v < kap (retime e τ) q ↔ τ.symm v < q := fun q => by
        rw [kap_retime he hA τ h0, τ.symm_apply_lt]
      refine le_antisymm ?_ (le_iInf fun q => ?_)
      · refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
        obtain ⟨q, h1, h2⟩ := EReal.exists_rat_btwn_of_lt ha
        refine iInf_le_of_le q ?_
        rw [if_pos ((hiff q).2 (EReal.coe_lt_coe_iff.1 h1))]
        exact h2.le
      · split_ifs with hq
        · exact EReal.coe_le_coe_iff.2 ((hiff q).1 hq).le
        · exact le_top
    unfold sig
    rw [hinf, EReal.toReal_coe]
  have hc : Continuous (retime e τ).η := he.comp τ.continuous
  unfold areaRead
  rw [hsig, ev_eq hc]
  show e.η (τ (τ.symm v)) = e.η v
  rw [τ.apply_symm_apply]

/-! ### The witness: one curve for almost every dilation -/

/-- The walks of the contour dilated by `e^s`, dilated back, are the curve `B` for almost every `s`. -/
def Wit (γ : ℝ) (i : Side) (c : Contour) (B : Curve) : Prop :=
  ∀ᵐ s : ℝ, (rootWalk (γ ^ 2) i (Hb (Real.exp s) c)).map (dil (-s)) = B

/-- Each colour has such a curve, with the common length and the edge rule. -/
def Gw (γ : ℝ) (h : PlaneField) (c : Contour) : Prop := ∀ i, ∃ B, Wit γ i c B ∧ Good2 γ h B (pt 0)

theorem wit_unique {γ : ℝ} {i : Side} {c : Contour} {A B : Curve} (hA : Wit γ i c A) (hB : Wit γ i c B) : A = B := by
  obtain ⟨s, h1, h2⟩ := (hA.and hB).exists
  exact h1.symm.trans h2

/-- **The property is carried back through every dilation.** -/
theorem Gw_inv {γ : ℝ} {h : PlaneField} {c : Contour} {b : ℝ} (hb : 0 < b)
    (hG : Gw γ (chg γ ⊤ (fun z => (b : ℂ) * z) h) (Hb b⁻¹ c)) : Gw γ h c := by
  intro i
  obtain ⟨A, hW, hg⟩ := hG i
  set β := Real.log b with hβ
  have hbe : Real.exp β = b := Real.exp_log hb
  refine ⟨A.map (dil β), ?_, ?_⟩
  · have h1 := (measurePreserving_add_right volume β).quasiMeasurePreserving.ae hW
    refine h1.mono fun r hr => ?_
    have e1 : Hb (Real.exp (r + β)) (Hb b⁻¹ c) = Hb (Real.exp r) c := by
      rw [Hb_Hb, Real.exp_add, hbe, mul_inv_cancel_right₀ hb.ne']
    rw [e1] at hr
    rw [← hr, map_dil]
    congr 2
    ring
  · have ha : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    have e : (fun z => (b : ℂ) * z) = fun z => (b : ℂ) * z + 0 := by
      funext z
      rw [add_zero]
    rw [e] at hg
    have h2 := good2_move ha hg
    have e2 : (aff (b : ℂ) 0 ha : Sph → Sph) = dil β := by
      funext x
      induction x using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show aff (b : ℂ) 0 ha (pt z) = dil β (pt z)
        rw [aff_pt, dil_pt, hbe, add_zero]
    rwa [e2] at h2

/-! ### Almost every area-time contour has the walk itself as its curve -/

theorem atInfinity_eq_dil (s : ℝ) : (atInfinity fun z => (Real.exp s : ℂ) * z) = dil s := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show atInfinity (fun z => (Real.exp s : ℂ) * z) (pt z) = dil s (pt z)
    rw [dil_pt]
    rfl

theorem rootWalk_Hb {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (i : Side) (s : ℝ) :
    ∀ᵐ c ∂curveLaw γ, (rootWalk (γ ^ 2) i (Hb (Real.exp s) c)).map (dil (-s)) = rootWalk (γ ^ 2) i c := by
  have ha : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.exp_ne_zero s)
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  filter_upwards [walks_dilate γ hγ _ ha, hmd] with c hc hm
  have e : clocked volume (dilate (Real.exp s : ℂ) c) = Hb (Real.exp s) c := by
    rw [clocked_dilate hm ha, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos s).le]
    rfl
  rw [e, atInfinity_eq_dil] at hc
  have key : rootWalk (γ ^ 2) i (Hb (Real.exp s) c) = (rootWalk (γ ^ 2) i c).map (dil s) := by
    unfold rootWalk
    rw [hc]
    cases i <;> rfl
  rw [key, map_dil, add_neg_cancel, map_dil_zero]

theorem ae_wit {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [SFinite (curveLaw γ)] :
    ∀ᵐ c ∂curveLaw γ, ∀ i, Wit γ i c (rootWalk (γ ^ 2) i c) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hcont : ∀ᵐ c ∂curveLaw γ, Continuous c.η := (ae_md (flowing_sq hγ)).mono fun c hc => hc.1.1.1.1
  refine ae_all_iff.2 fun i => ?_
  let E : Set (ℝ × Contour) :=
    {q | dist ((rootWalk (γ ^ 2) i (Hm q.1 q.2)).map (dil (-q.1))) (rootWalk (γ ^ 2) i q.2) = 0}
  have hE : MeasurableSet E := by
    have h1 : Measurable fun q : ℝ × Contour => (rootWalk (γ ^ 2) i (Hm q.1 q.2)).map (dil (-q.1)) :=
      measurable_map_dil.comp (g := fun q : ℝ × Curve => q.2.map (dil q.1))
        (f := fun q : ℝ × Contour => (-q.1, rootWalk (γ ^ 2) i (Hm q.1 q.2)))
        (measurable_fst.neg.prodMk ((measurable_rootWalk hk i).comp measurable_Hm))
    exact measurableSet_eq_fun (h1.dist ((measurable_rootWalk hk i).comp measurable_snd)) measurable_const
  have hs : ∀ s : ℝ, ∀ᵐ c ∂curveLaw γ, (s, c) ∈ E := fun s => by
    filter_upwards [rootWalk_Hb hγ i s, hcont] with c hc h2
    show dist _ _ = 0
    rw [Hm_eq h2, hc, dist_self]
  have h3 : ∀ᵐ s : ℝ, ∀ᵐ c ∂curveLaw γ, (s, c) ∈ E := Eventually.of_forall hs
  have h4 := (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := curveLaw γ) hE).2 h3
  have h5 := (Measure.measurePreserving_swap (μ := curveLaw γ) (ν := volume)).quasiMeasurePreserving.ae h4
  filter_upwards [Measure.ae_ae_of_ae_prod h5, hcont] with c hc h2
  refine hc.mono fun s hs => ?_
  have h6 : dist ((rootWalk (γ ^ 2) i (Hm s c)).map (dil (-s))) (rootWalk (γ ^ 2) i c) = 0 := hs
  rw [Hm_eq h2] at h6
  exact dist_eq_zero.1 h6

/-! ### Time zero -/

theorem ae_Gw (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
    [IsProbabilityMeasure (curveLaw γ)] :
    ∀ᵐ p ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), Gw γ p.1 p.2 := by
  set ν := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hν
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hgood : ∀ i, ∀ᵐ p ∂ν, Good2 γ p.1 (rootWalk (γ ^ 2) i p.2) (pt 0) := fun i => by
    let g : PlaneField × Contour → PlaneField × (Fin 1 → Curve) := fun p => (p.1, fun _ => rootWalk (γ ^ 2) i p.2)
    have hF : Measurable (rootWalk (γ ^ 2) i) := measurable_rootWalk hk i
    have hg : Measurable g :=
      measurable_fst.prodMk (measurable_pi_iff.2 fun _ => hF.comp measurable_snd)
    have hmap : ν.map g = coneSlit γ (4 - γ ^ 2) := by
      have e1 : wpTrace (γ ^ 2) (4 - γ ^ 2 - 2) 0 = (curveLaw γ).map (rootWalk (γ ^ 2) i) := by
        rw [law_rootWalk γ hγ i]
        congr 1
        ring
      have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
      unfold coneSlit oneCurve
      rw [e1, Measure.map_map hc hF]
      conv_rhs => rw [← Measure.map_id (μ := coneField γ (4 - γ ^ 2))]
      rw [Measure.map_prod_map _ _ measurable_id (hc.comp hF)]
      rfl
    have h1 := (anc_16_1_outward γ _ hγ hW).2
    have h2 := slit_chart_length γ hγ
    have h3 := slit_chart_edge γ hγ
    rw [← hmap] at h1 h2 h3
    have hends : ∀ᵐ p ∂ν, Ends (rootWalk (γ ^ 2) i p.2) :=
      (Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)).ae
        ((ae_ends γ hγ).mono fun c hc => hc i)
    filter_upwards [ae_of_ae_map hg.aemeasurable h1, ae_of_ae_map hg.aemeasurable h2,
      ae_of_ae_map hg.aemeasurable h3, hends] with p c1 c2 c3 ce
    obtain ⟨⟨d, hd⟩, hm⟩ := c1
    have hL := walkLength_of_cut ce.2.1 hd (hm d hd) (c2 d hd)
    exact ⟨⟨ce, hL.1, hL.2⟩, c3⟩
  have hwit : ∀ᵐ p ∂ν, ∀ i, Wit γ i p.2 (rootWalk (γ ^ 2) i p.2) :=
    (Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2)) (ν := curveLaw γ)).ae (ae_wit hγ)
  filter_upwards [ae_all_iff.2 hgood, hwit] with p h1 h2 i
  exact ⟨_, h2 i, h1 i⟩

/-! ### Measurable events of contours, read on their functions -/

/-- A measurable set of pairs with a contour is, on continuous contours, a measurable set of the functions. -/
theorem read_set {X : Type} [MeasurableSpace X] {S : Set (X × Contour)} (hS : MeasurableSet S) :
    ∃ T : Set (X × (ℝ → ℂ)), MeasurableSet T ∧ ∀ x c, Continuous c.η → ((x, c) ∈ S ↔ (x, c.η) ∈ T) := by
  let ob : Contour → (ℝ → ℂ) × Bool := fun c => (c.η, decide (Continuous c.η))
  have e : (Prod.instMeasurableSpace : MeasurableSpace (X × Contour)) =
      MeasurableSpace.comap (Prod.map id ob) Prod.instMeasurableSpace := by
    have h : Contour.instMeasurableSpace =
        MeasurableSpace.comap ob (Prod.instMeasurableSpace : MeasurableSpace ((ℝ → ℂ) × Bool)) := rfl
    show MeasurableSpace.comap Prod.fst _ ⊔ MeasurableSpace.comap Prod.snd Contour.instMeasurableSpace = _
    rw [h]
    simp only [Prod.instMeasurableSpace, MeasurableSpace.prod, MeasurableSpace.comap_sup, MeasurableSpace.comap_comp]
    rfl
  rw [e] at hS
  obtain ⟨U, hU, rfl⟩ := hS
  refine ⟨(fun q : X × (ℝ → ℂ) => (q.1, (q.2, true))) ⁻¹' U, ?_, fun x c hc => ?_⟩
  · exact (measurable_fst.prodMk (measurable_snd.prodMk measurable_const)) hU
  · show (x, (c.η, decide (Continuous c.η))) ∈ U ↔ (x, (c.η, true)) ∈ U
    rw [decide_eq_true hc]

/-- A full measurable set inside a full set. -/
theorem full_inside {X : Type} [MeasurableSpace X] {μ : Measure X} {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∃ S : Set X, MeasurableSet S ∧ (∀ x ∈ S, p x) ∧ ∀ᵐ x ∂μ, x ∈ S := by
  refine ⟨(toMeasurable μ {x | ¬ p x})ᶜ, (measurableSet_toMeasurable _ _).compl, fun x hx => ?_, ?_⟩
  · by_contra hp
    exact hx (subset_toMeasurable _ _ hp)
  · refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 h

/-! ### Every time -/

section

variable {Ω : Type} [MeasurableSpace Ω]

/-- Both clauses for both walks of the time `t`. -/
def AtTime (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) : Prop :=
  ∀ i, WalkLength γ h c t i ∧ WalkEdge γ h c t i

theorem atTime_all (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ t : ℝ, ∀ᵐ x ∂P, AtTime γ (h x) (η x) t) ∧
      ∀ᵐ w ∂(volume : Measure ℝ).prod P, AtTime γ (h w.2) (η w.2) w.1 := by
  intro η
  haveI := hC.prob
  set Z := fun x => (h x, η x) with hZdef
  obtain ⟨hZ, a, ha0, hT, hTj⟩ := rerooting γ hγ P h ξ hC
  have hZ' : AEMeasurable Z P := hZ
  set μ := P.map Z with hμ
  haveI : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hZ').2 inferInstance
  haveI : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  haveI : IsProbabilityMeasure (curveLaw γ) := by
    rw [← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  set ν := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hν
  have hpair : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  have hlaw : P.map (fun x => (h x, ξ x)) = ν := by
    rw [hν, ← hC.field.2, ← hC.curve.2]
    exact (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep
  -- the measurable events
  obtain ⟨S, hS, hSG, hSae⟩ := full_inside (ae_Gw γ hγ)
  obtain ⟨St, hSt, hSiff⟩ := read_set hS
  obtain ⟨E, hE, hEw, hEae⟩ := full_inside (ae_wit (γ := γ) hγ)
  obtain ⟨Et, hEt, hEiff⟩ := read_set (X := Unit) (S := {q | q.2 ∈ E}) (measurable_snd hE)
  -- what holds for almost every sample at every time
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md (flowing_sq hγ)
  have nice : ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ η x = retime (ξ x) τ ∧ (ξ x).areaTime ∧
      Continuous (ξ x).η ∧ (ξ x).η 0 = 0 := by
    have h1 : ∀ᵐ x ∂P, ξ x ∈ Md := by
      rw [← hC.curve.2] at hmd
      exact ae_of_ae_map hC.curve.1 hmd
    filter_upwards [h1, quantum_clock γ hγ P h ξ hC] with x hm hq
    obtain ⟨-, -, -, -, -, τ, -, h0, hx⟩ := hq
    refine ⟨τ.symm, (τ.symm_apply_eq).2 h0.symm, ?_, area_of_md hm, hm.1.1.1.1, hm.1.2.1⟩
    refine congrArg Contour.mk (funext fun s => ?_)
    have := congrArg (fun c : Contour => c.η (τ.symm s)) hx
    simp only [retime, Function.comp_apply, τ.apply_symm_apply] at this
    exact this.symm
  -- the deterministic step
  have key : ∀ᵐ x ∂P, ∀ t : ℝ, (∀ b : ℝ, 0 < b → b = a t (Z x) →
        ((shiftPair γ b (Z x) t).1, areaRead (shiftPair γ b (Z x) t).2) ∈ St) →
      ((), areaRead (rr t (η x))) ∈ Et → AtTime γ (h x) (η x) t := by
    filter_upwards [nice] with x hx t h1 h2
    obtain ⟨τ, h0, hη, hA, hc, h00⟩ := hx
    set e₀ := reroot (ξ x) (τ t) with he₀
    have he₀c : Continuous e₀.η := (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    have he₀A : e₀.areaTime := areaTime_reroot hA _
    have he₀0 : e₀.η 0 = 0 := by simp [he₀, reroot]
    have hηc : Continuous (η x).η := by
      rw [hη]
      exact hc.comp τ.continuous
    obtain ⟨τ', h0', hre⟩ := reroot_retime (ξ x) τ t
    rw [← hη] at hre
    have hread : areaRead (rr t (η x)) = e₀.η := by
      rw [rr_eq hηc, hre]
      exact areaRead_retime he₀c he₀A τ' h0'
    set b := a t (Z x) with hb
    have hbpos : 0 < b := ha0 t (Z x)
    have hb2 : (0 : ℝ) < (b⁻¹) ^ 2 := pow_pos (inv_pos.2 hbpos) 2
    have hHc : Continuous (Hb b⁻¹ e₀).η := continuous_Hb he₀c _
    have hHA : (Hb b⁻¹ e₀).areaTime := by
      have hbc : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hbpos.ne'
      have hl : (((b⁻¹) ^ 2)⁻¹ : ℝ) = ‖(b : ℂ)‖ ^ 2 := by
        rw [inv_pow, inv_inv, Complex.norm_real, Real.norm_of_nonneg hbpos.le]
      have := areaTime_moved he₀A (a := (b : ℂ)) hbc (l := ((b⁻¹) ^ 2)⁻¹) (z₀ := 0) (t₀ := 0) hl he₀0
      rw [reroot_zero he₀0] at this
      have e : Hb b⁻¹ e₀ = retime (dilate (b : ℂ)⁻¹ e₀) fun s => ((b⁻¹) ^ 2)⁻¹ * s := by
        refine congrArg Contour.mk (funext fun v => ?_)
        show ((b⁻¹ : ℝ) : ℂ) * e₀.η (((b⁻¹) ^ 2)⁻¹ * v) = (b : ℂ)⁻¹ * e₀.η (((b⁻¹) ^ 2)⁻¹ * v)
        rw [Complex.ofReal_inv]
      rw [e]
      exact this
    have hdil : dilate ((b : ℂ)⁻¹) (reroot (η x) t) =
        retime (Hb b⁻¹ e₀) (τ'.trans (OrderIso.mulLeft₀ _ hb2)) := by
      rw [hre]
      refine congrArg Contour.mk (funext fun s => ?_)
      simp only [dilate, retime, Hb, Function.comp_apply, OrderIso.trans_apply, OrderIso.mulLeft₀_apply,
        inv_mul_cancel_left₀ hb2.ne', Complex.ofReal_inv]
      rfl
    have hread2 : areaRead (dilate ((b : ℂ)⁻¹) (reroot (η x) t)) = (Hb b⁻¹ e₀).η := by
      rw [hdil]
      refine areaRead_retime hHc hHA _ ?_
      show (b⁻¹) ^ 2 * τ' 0 = 0
      rw [h0', mul_zero]
    have hrr : rerootField γ (h x) (η x) t = chg γ ⊤ (fun z => z + (η x).η t) (h x) := rfl
    -- the property at the re-rooted pair
    have hG : Gw γ (rerootField γ (h x) (η x) t) e₀ := by
      have h3 := h1 b hbpos rfl
      have h4 : (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t),
          areaRead (dilate ((b : ℂ)⁻¹) (reroot (η x) t))) ∈ St := h3
      rw [hread2] at h4
      have h5 : (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t), Hb b⁻¹ e₀) ∈ S :=
        (hSiff (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t)) (Hb b⁻¹ e₀) hHc).2 h4
      have h6 := hSG (chg γ ⊤ (fun z => (b : ℂ) * z) (rerootField γ (h x) (η x) t), Hb b⁻¹ e₀) h5
      exact Gw_inv (γ := γ) (h := rerootField γ (h x) (η x) t) (c := e₀) hbpos h6
    have hE' : e₀ ∈ E := by
      rw [hread] at h2
      exact (hEiff () e₀ he₀c).2 h2
    intro i
    obtain ⟨B, hB, hg⟩ := hG i
    have hBF : B = rootWalk (γ ^ 2) i e₀ := wit_unique hB (hEw _ hE' i)
    rw [hBF, hrr] at hg
    have e1 : chg γ ⊤ (fun z => z + (η x).η t) (h x) = chg γ ⊤ (fun z => 1 * z + (η x).η t) (h x) := by
      simp only [one_mul]
    rw [e1] at hg
    have h5 := good2_move one_ne_zero hg
    have e2 : (aff 1 ((η x).η t) one_ne_zero : Sph → Sph) = IGBlueprint.translate ((η x).η t) := by
      funext y
      induction y using OnePoint.rec with
      | infty => rfl
      | coe z =>
        show aff 1 ((η x).η t) one_ne_zero (pt z) = IGBlueprint.translate ((η x).η t) (pt z)
        rw [aff_pt, one_mul]
        rfl
    have e3 : walk (γ ^ 2) (η x) t i = (rootWalk (γ ^ 2) i e₀).map (IGBlueprint.translate ((η x).η t)) := by
      have e4 : clocked volume (reroot (η x) t) = e₀ := by
        rw [hre]
        exact clocked_unique he₀A τ' h0' rfl
      unfold walk rootWalk
      rw [e4]
    rw [e2, ← e3] at h5
    exact ⟨h5.1, h5.2⟩
  -- the field and contour in quantum time have the read property
  have hStμ : ∀ᵐ p ∂μ, (p.1, areaRead p.2) ∈ St := by
    have hm : MeasurableSet {p : PlaneField × Contour | (p.1, areaRead p.2) ∈ St} :=
      (measurable_fst.prodMk (measurable_areaRead.comp measurable_snd)) hSt
    rw [hμ, ae_map_iff hZ' hm]
    have h1 : ∀ᵐ x ∂P, (h x, ξ x) ∈ S := by
      rw [hν] at hlaw
      rw [← hlaw] at hSae
      exact ae_of_ae_map hpair hSae
    filter_upwards [h1, nice] with x hx hn
    obtain ⟨τ, h0, hη, hA, hc, -⟩ := hn
    show (h x, areaRead (η x)) ∈ St
    rw [hη, areaRead_retime hc hA τ h0]
    exact (hSiff _ _ hc).1 hx
  have hEtP : ∀ t : ℝ, ∀ᵐ x ∂P, ((), areaRead (rr t (η x))) ∈ Et := fun t => by
    filter_upwards [reroot_ac γ hγ P h ξ hC t (fun c => c ∈ E) hEae, nice] with x hx hn
    obtain ⟨τ, h0, hη, hA, hc, -⟩ := hn
    have hηc : Continuous (η x).η := by
      rw [hη]
      exact hc.comp τ.continuous
    obtain ⟨τ', h0', hre⟩ := reroot_retime (ξ x) τ t
    rw [← hη] at hre
    have he₀c : Continuous (reroot (ξ x) (τ t)).η :=
      (hc.comp (continuous_const.add continuous_id)).sub continuous_const
    have he₀A := areaTime_reroot hA (τ t)
    have e4 : clocked volume (reroot (η x) t) = reroot (ξ x) (τ t) := by
      rw [hre]
      exact clocked_unique he₀A τ' h0' rfl
    have hx' : clocked volume (reroot (η x) t) ∈ E := hx
    rw [e4] at hx'
    rw [rr_eq hηc, hre, areaRead_retime he₀c he₀A τ' h0']
    exact (hEiff () _ he₀c).1 hx'
  refine ⟨fun t => ?_, ?_⟩
  · have h1 : ∀ᵐ p ∂μ, ((shiftPair γ (a t p) p t).1, areaRead (shiftPair γ (a t p) p t).2) ∈ St :=
      (hT t).quasiMeasurePreserving.ae hStμ
    filter_upwards [key, ae_of_ae_map hZ' h1, hEtP t] with x k c1 c2
    refine k t (fun b _ hb => ?_) c2
    rw [hb]
    exact c1
  · -- jointly in time and sample
    set Z₁ := hZ'.mk Z with hZ₁
    have hZm : Measurable Z₁ := hZ'.measurable_mk
    have hZe : Z =ᵐ[P] Z₁ := hZ'.ae_eq_mk
    have hμ₁ : μ = P.map Z₁ := Measure.map_congr hZe
    set Tm := hTj.mk _ with hTm
    have hTmm : Measurable Tm := hTj.measurable_mk
    have hTe : (fun w : ℝ × (PlaneField × Contour) => shiftPair γ (a w.1 w.2) w.2 w.1)
        =ᵐ[(volume : Measure ℝ).prod μ] Tm := hTj.ae_eq_mk
    have hS1 : MeasurableSet {p : PlaneField × Contour | (p.1, areaRead p.2) ∈ St} :=
      (measurable_fst.prodMk (measurable_areaRead.comp measurable_snd)) hSt
    have j1 : ∀ᵐ w ∂(volume : Measure ℝ).prod μ,
        ((shiftPair γ (a w.1 w.2) w.2 w.1).1, areaRead (shiftPair γ (a w.1 w.2) w.2 w.1).2) ∈ St := by
      have h1 : ∀ᵐ t : ℝ, ∀ᵐ p ∂μ, (Tm (t, p)).1 ∈ univ ∧ ((Tm (t, p)).1, areaRead (Tm (t, p)).2) ∈ St := by
        filter_upwards [Measure.ae_ae_of_ae_prod hTe] with t ht
        have h2 : ∀ᵐ p ∂μ, ((shiftPair γ (a t p) p t).1, areaRead (shiftPair γ (a t p) p t).2) ∈ St :=
          (hT t).quasiMeasurePreserving.ae hStμ
        filter_upwards [ht, h2] with p e1 e2
        rw [← e1]
        exact ⟨mem_univ _, e2⟩
      have h3 : ∀ᵐ w ∂(volume : Measure ℝ).prod μ, ((Tm w).1, areaRead (Tm w).2) ∈ St := by
        have hm : MeasurableSet {w : ℝ × (PlaneField × Contour) | ((Tm w).1, areaRead (Tm w).2) ∈ St} :=
          hTmm hS1
        exact (Measure.ae_prod_iff_ae_ae hm).2 (h1.mono fun t ht => ht.mono fun p hp => hp.2)
      filter_upwards [h3, hTe] with w c1 c2
      rw [c2]
      exact c1
    have hq : Measure.QuasiMeasurePreserving (Prod.map id Z₁) ((volume : Measure ℝ).prod P)
        ((volume : Measure ℝ).prod μ) := by
      refine ⟨measurable_id.prodMap hZm, ?_⟩
      rw [hμ₁, ← Measure.map_prod_map _ _ measurable_id hZm, Measure.map_id]
    have hsnd := Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := P)
    have j2 := hq.ae j1
    have j3 : ∀ᵐ w ∂(volume : Measure ℝ).prod P, ((), areaRead (rr w.1 (η w.2))) ∈ Et := by
      have h1 : ∀ᵐ w ∂(volume : Measure ℝ).prod P, ((), areaRead (rr w.1 (Z₁ w.2).2)) ∈ Et := by
        have hm : MeasurableSet {w : ℝ × Ω | ((), areaRead (rr w.1 (Z₁ w.2).2)) ∈ Et} :=
          (measurable_const.prodMk (measurable_areaRead.comp (measurable_rr.comp
            (g := fun q : ℝ × Contour => rr q.1 q.2) (f := fun w : ℝ × Ω => (w.1, (Z₁ w.2).2))
            (measurable_fst.prodMk (measurable_snd.comp (hZm.comp measurable_snd)))))) hEt
        refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun t => ?_)
        filter_upwards [hEtP t, hZe] with x c1 c2
        rw [← c2]
        exact c1
      filter_upwards [h1, hsnd.ae hZe] with w c1 c2
      have e : (Z₁ w.2).2 = η w.2 := by rw [← c2]
      rwa [e] at c1
    filter_upwards [hsnd.ae key, j2, j3, hsnd.ae hZe] with w k c1 c2 c3
    refine k w.1 (fun b _ hb => ?_) c2
    rw [hb, c3]
    exact c1

end

/-! ### 18.N18.4 -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- **18.N18.4, product form**: for almost every (sample, time), both walks of this time have one common length with the
properties of the lemma, and the edge rule holds in every shore chart. -/
theorem n18_4_prod (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ p ∂P.prod (volume : Measure ℝ), ∀ i, WalkLength γ (h p.1) (η p.1) p.2 i ∧ WalkEdge γ (h p.1) (η p.1) p.2 i := by
  intro η
  haveI := hC.prob
  exact (Measure.measurePreserving_swap (μ := P) (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae
    (atTime_all γ hγ P h ξ hC).2

theorem atTime_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, AtTime γ (h x) (η x) t) ∧ ∀ᵐ t : ℝ, AtTime γ (h x) (η x) t := by
  intro η
  have h1 := walks_at_marks γ hγ P h ξ hC z
  have h2 : ∀ᵐ x ∂P, ∀ n, AtTime γ (h x) (η x) (T n) :=
    ae_all_iff.2 fun n => (atTime_all γ hγ P h ξ hC).1 (T n)
  have h3 : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, AtTime γ (h x) (η x) t := Measure.ae_ae_of_ae_prod (n18_4_prod γ hγ P h ξ hC)
  filter_upwards [h1, h2, h3] with x c1 c2 c3
  refine ⟨fun t ht => ?_, c3⟩
  rcases ht with ⟨n, rfl⟩ | ⟨n, rfl⟩
  · exact c1 n
  · exact c2 n

/-- **18.N18.4**: each walk from a mark, a fixed time or a typical time has one length common to both banks, without atoms,
of full support and of infinite total; the walks end at `∞` only, and their multiple points carry no length. -/
theorem n18_4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, ∀ i, WalkLength γ (h x) (η x) t i) ∧
      ∀ᵐ t : ℝ, ∀ i, WalkLength γ (h x) (η x) t i := by
  intro η
  filter_upwards [atTime_marks γ hγ P h ξ hC z T] with x c
  exact ⟨fun t ht i => (c.1 t ht i).1, c.2.mono fun t ht i => (ht i).1⟩

/-- **18.N18.4, edge rule**: in every shore chart of every such walk the field satisfies the edge rule. -/
theorem n18_4_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, (∀ t ∈ markTimes (η x) z ∪ range T, ∀ i, WalkEdge γ (h x) (η x) t i) ∧
      ∀ᵐ t : ℝ, ∀ i, WalkEdge γ (h x) (η x) t i := by
  intro η
  filter_upwards [atTime_marks γ hγ P h ξ hC z T] with x c
  exact ⟨fun t ht i => (c.1 t ht i).2, c.2.mono fun t ht i => (ht i).2⟩

end MoT.Pf.S18_N4
