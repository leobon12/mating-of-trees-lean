/-
The walks from a point merge with the walks from nearby points at times close to zero, for a set of points of positive area.
-/
import MoT.Pf.S18_N5sf
import MoT.Pf.S17_N17_2b

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

open IGBlueprint.Lib.N60_4Fin (run_cont)

/-! ### Maps of the sphere -/

lemma map_map (A : Curve) {f g : Sph → Sph} (hf : Continuous f) (hg : Continuous g) :
    (A.map f).map g = A.map (g ∘ f) := by
  rw [map_eq_ofFun A f, IGBlueprint.Lib.N77_4Narrow.map_ofFun (hf.comp (run_cont A)).continuousOn hg.continuousOn]
  rfl

lemma map_id' (A : Curve) : A.map (fun x => x) = A := by
  rw [map_eq_ofFun]
  have h : Curve.ofFun A.run = Curve.ofRaw A.rep :=
    IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw fun u => (IGBlueprint.Lib.N1_2.run_eq_rep A u).symm
  rw [show ((fun x : Sph => x) ∘ A.run) = A.run from rfl, h, IGBlueprint.Lib.CurveMeas.ofRaw_rep]

/-- The dilation of the sphere. -/
def dil (a : ℂ) : Sph → Sph := atInfinity fun z => a * z

lemma dil_continuous {a : ℂ} (ha : a ≠ 0) : Continuous (dil a) :=
  (Homeomorph.mulLeft₀ a ha).onePointCongr.continuous

lemma dil_injective {a : ℂ} (ha : a ≠ 0) : Function.Injective (dil a) :=
  Option.map_injective (mul_right_injective₀ ha)

lemma translate_translate (v w : ℂ) : IGBlueprint.translate v ∘ IGBlueprint.translate w = IGBlueprint.translate (v + w) := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring)

lemma translate_dil (a w : ℂ) : IGBlueprint.translate (a * w) ∘ dil a = dil a ∘ IGBlueprint.translate w := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by ring)

lemma dil_dil {a : ℂ} (ha : a ≠ 0) : dil a ∘ dil a⁻¹ = fun x => x := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (mul_inv_cancel_left₀ ha z)

lemma translate_disc (w0 : ℂ) (r : ℝ) : IGBlueprint.translate w0 '' disc 0 r ⊆ disc w0 r := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨z + w0, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  simpa using hz

lemma dil_disc {a : ℂ} (ha : a ≠ 0) (r : ℝ) : dil a '' disc 0 (r / ‖a‖) ⊆ disc 0 r := by
  rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
  refine ⟨a * z, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hz ⊢
  rw [norm_mul, mul_comm]
  exact (le_div_iff₀ (norm_pos_iff.2 ha)).1 hz

/-! ### The first visits of a translate and of a dilate -/

lemma isLeast_through {c : Contour} (hc : c.atArea) (w : ℂ) : IsLeast (c.η ⁻¹' {w}) (c.through w) := by
  refine ⟨(IGBlueprint.Lib.N34_4.Trav.through_spec hc w).1, fun t ht => ?_⟩
  have h1 : ∀ᶠ t in atBot, (pt ∘ c.η) t ∈ ({pt w}ᶜ : Set Sph) :=
    hc.1.2.1.eventually (isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe w))
  obtain ⟨b, hb⟩ := eventually_atBot.1 h1
  have hbdd : BddBelow (c.η ⁻¹' {w}) := by
    refine ⟨b, fun t ht => le_of_not_gt fun htb => hb t htb.le ?_⟩
    show pt (c.η t) = pt w
    exact congrArg pt ht
  exact csInf_le hbdd ht

/-- The walks from the point `w0 + w` are the walks from `w` of the curve re-rooted at `w0`, moved back. -/
lemma pwalk_translate {γ : ℝ} {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) (w0 : ℂ)
    (hd : reroot c (c.through w0) ∈ MoT.Pf.S17_N17_2.Md) (w : ℂ) (i : Side) :
    pwalk γ c (w0 + w) i = (pwalk γ (reroot c (c.through w0)) w i).map (IGBlueprint.translate w0) := by
  set t0 := c.through w0 with ht0
  set d := reroot c t0 with hdd
  have hca := atArea_of_md hc
  have h0 : c.η t0 = w0 := (IGBlueprint.Lib.N34_4.Trav.through_spec hca w0).1
  have hm := isLeast_through hca (w0 + w)
  have hmem : c.η (c.through (w0 + w)) = w0 + w := hm.1
  have hthr : d.through w = c.through (w0 + w) - t0 := by
    refine IsLeast.csInf_eq ⟨?_, fun s hs => ?_⟩
    · show c.η (t0 + (c.through (w0 + w) - t0)) - c.η t0 = w
      rw [add_sub_cancel, hmem, h0, add_sub_cancel_left]
    have hs' : c.η (t0 + s) - c.η t0 = w := hs
    rw [h0, sub_eq_iff_eq_add'] at hs'
    have := hm.2 (show t0 + s ∈ c.η ⁻¹' {w0 + w} from hs')
    linarith
  have hre : reroot d (d.through w) = reroot c (c.through (w0 + w)) := by
    refine congrArg Contour.mk (funext fun s => ?_)
    show (c.η (t0 + (d.through w + s)) - c.η t0) - (c.η (t0 + d.through w) - c.η t0) =
      c.η (c.through (w0 + w) + s) - c.η (c.through (w0 + w))
    rw [hthr, show t0 + (c.through (w0 + w) - t0 + s) = c.through (w0 + w) + s by ring,
      show t0 + (c.through (w0 + w) - t0) = c.through (w0 + w) by ring]
    ring
  unfold pwalk
  rw [MoT.Pf.S18_N6.walk_mark hc, MoT.Pf.S18_N6.walk_mark hd, hre,
    map_map _ (translate_continuous w) (translate_continuous w0), translate_translate]

/-- The walks of a dilate, from the dilate of a point, are the dilates of the walks. -/
lemma pwalk_dil {γ : ℝ} {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) {a : ℂ} (ha : a ≠ 0)
    (hc' : clocked volume (dilate a c) ∈ MoT.Pf.S17_N17_2.Md) (w : ℂ)
    (he : reroot c (c.through w) ∈ MoT.Pf.S17_N17_2.Md)
    (hroot : rootWalks (γ ^ 2) (clocked volume (dilate a (reroot c (c.through w)))) =
      ((rootWalks (γ ^ 2) (reroot c (c.through w))).1.map (dil a),
        (rootWalks (γ ^ 2) (reroot c (c.through w))).2.map (dil a))) (i : Side) :
    pwalk γ (clocked volume (dilate a c)) (a * w) i = (pwalk γ c w i).map (dil a) := by
  set l := (‖a‖ ^ 2)⁻¹ with hl
  have hl0 : 0 < l := inv_pos.2 (pow_pos (norm_pos_iff.2 ha) 2)
  set c' := clocked volume (dilate a c) with hcc
  have hη : ∀ s, c'.η s = a * c.η (l * s) := fun s => by
    rw [hcc, MoT.Pf.S17_N17_2.clocked_dilate hc ha]
    rfl
  have hca := atArea_of_md hc
  have hm := isLeast_through hca w
  have hmem : c.η (c.through w) = w := hm.1
  set t1 := l⁻¹ * c.through w with ht1
  have hlt : l * t1 = c.through w := by rw [ht1, mul_inv_cancel_left₀ hl0.ne']
  have hthr : c'.through (a * w) = t1 := by
    refine IsLeast.csInf_eq ⟨?_, fun s hs => ?_⟩
    · show c'.η t1 = a * w
      rw [hη, hlt, hmem]
    have hs' : c'.η s = a * w := hs
    rw [hη] at hs'
    have := hm.2 (show l * s ∈ c.η ⁻¹' {w} from mul_left_cancel₀ ha hs')
    rw [← hlt] at this
    exact le_of_mul_le_mul_left this hl0
  have hre : reroot c' (c'.through (a * w)) = clocked volume (dilate a (reroot c (c.through w))) := by
    rw [MoT.Pf.S17_N17_2.clocked_dilate he ha]
    refine congrArg Contour.mk (funext fun s => ?_)
    show c'.η (c'.through (a * w) + s) - c'.η (c'.through (a * w)) =
      a * (c.η (c.through w + l * s) - c.η (c.through w))
    rw [hthr, hη, hη, mul_add, hlt, mul_sub]
  have hsel : i.select (rootWalks (γ ^ 2) (reroot c' (c'.through (a * w)))).1
        (rootWalks (γ ^ 2) (reroot c' (c'.through (a * w)))).2 =
      (i.select (rootWalks (γ ^ 2) (reroot c (c.through w))).1
        (rootWalks (γ ^ 2) (reroot c (c.through w))).2).map (dil a) := by
    rw [hre, hroot]
    cases i <;> rfl
  unfold pwalk
  rw [MoT.Pf.S18_N6.walk_mark hc', MoT.Pf.S18_N6.walk_mark hc, hsel,
    map_map _ (dil_continuous ha) (translate_continuous (a * w)),
    map_map _ (translate_continuous w) (dil_continuous ha), translate_dil]

/-! ### The estimates under the law of the curve -/

/-- The walks from `z` and `w` merge before the walk from `z` leaves the disc of radius `r` around `z`. -/
def Near (γ : ℝ) (c : Contour) (z w : ℂ) (r : ℝ) (i : Side) : Prop :=
  InU (disc z r) (pwalk γ c z i) (pwalk γ c w i)

lemma near_translate (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w0 w : ℂ) (r : ℝ) (i : Side) :
    curveLaw γ {c | ¬ Near γ c w0 (w0 + w) r i} ≤ curveLaw γ {c | ¬ Near γ c 0 w r i} := by
  have hl := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ w0
  set d := fun c : Contour => reroot c (c.through w0) with hd
  have hP : ∀ {p : Contour → Prop}, (∀ᵐ c ∂curveLaw γ, p c) → ∀ᵐ c ∂curveLaw γ, p (d c) := fun {p} h => by
    refine ae_of_ae_map (p := p) hl.1 ?_
    rw [hl.2]
    exact h
  have hsub : ∀ᵐ c ∂curveLaw γ, c ∈ {c | ¬ Near γ c w0 (w0 + w) r i} → c ∈ d ⁻¹' {c | ¬ Near γ c 0 w r i} := by
    filter_upwards [ae_mem_md hγ, hP (ae_mem_md hγ), hP (thin_mark γ hγ 0), hP (thin_mark γ hγ w)]
      with c h1 h2 h3 h4 hn hnear
    apply hn
    have e0 := pwalk_translate (γ := γ) h1 w0 h2 0 i
    rw [add_zero] at e0
    have := InU.map (h3 i) (h4 i) (translate_continuous w0) (translate_injective w0) hnear
    unfold Near
    rw [e0, pwalk_translate h1 w0 h2 w i]
    exact this.mono (translate_disc w0 r)
  refine (measure_mono_ae hsub).trans ((Measure.le_map_apply hl.1 _).trans ?_)
  rw [hl.2]

lemma near_dil (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {a : ℂ} (ha : a ≠ 0) (r : ℝ) (i : Side) :
    curveLaw γ {c | ¬ Near γ c 0 a r i} ≤ curveLaw γ {c | ¬ Near γ c 0 1 (r / ‖a‖) i} := by
  have hb : a⁻¹ ≠ 0 := inv_ne_zero ha
  have hl := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ a⁻¹ hb
  set f := fun c : Contour => clocked volume (dilate a⁻¹ c) with hf
  have hf' : ∀ᵐ c ∂curveLaw γ, f c ∈ MoT.Pf.S17_N17_2.Md := by
    refine ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) hl.1 ?_
    rw [hl.2]
    exact ae_mem_md hγ
  have hmark : ∀ z : ℂ, ∀ᵐ c ∂curveLaw γ, reroot c (c.through z) ∈ MoT.Pf.S17_N17_2.Md ∧
      rootWalks (γ ^ 2) (clocked volume (dilate a⁻¹ (reroot c (c.through z)))) =
        ((rootWalks (γ ^ 2) (reroot c (c.through z))).1.map (dil a⁻¹),
          (rootWalks (γ ^ 2) (reroot c (c.through z))).2.map (dil a⁻¹)) := by
    intro z
    have hm := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
    refine ae_of_ae_map (p := fun e => e ∈ MoT.Pf.S17_N17_2.Md ∧
      rootWalks (γ ^ 2) (clocked volume (dilate a⁻¹ e)) =
        ((rootWalks (γ ^ 2) e).1.map (dil a⁻¹), (rootWalks (γ ^ 2) e).2.map (dil a⁻¹))) hm.1 ?_
    rw [hm.2]
    exact (ae_mem_md hγ).and (MoT.Pf.S17_N17_2b.walks_dilate γ hγ a⁻¹ hb)
  have hsub : ∀ᵐ c ∂curveLaw γ, c ∈ {c | ¬ Near γ c 0 a r i} → c ∈ f ⁻¹' {c | ¬ Near γ c 0 1 (r / ‖a‖) i} := by
    filter_upwards [ae_mem_md hγ, hf', hmark 0, hmark a, thin_mark γ hγ 0, thin_mark γ hγ a]
      with c h1 h2 h3 h4 h5 h6 hn hnear
    apply hn
    have key : ∀ z : ℂ, reroot c (c.through z) ∈ MoT.Pf.S17_N17_2.Md →
        rootWalks (γ ^ 2) (clocked volume (dilate a⁻¹ (reroot c (c.through z)))) =
          ((rootWalks (γ ^ 2) (reroot c (c.through z))).1.map (dil a⁻¹),
            (rootWalks (γ ^ 2) (reroot c (c.through z))).2.map (dil a⁻¹)) → Thin (pwalk γ c z i) →
        pwalk γ c z i = (pwalk γ (f c) (a⁻¹ * z) i).map (dil a) ∧ Thin (pwalk γ (f c) (a⁻¹ * z) i) := by
      intro z hz hr ht
      have e : pwalk γ (f c) (a⁻¹ * z) i = (pwalk γ c z i).map (dil a⁻¹) := pwalk_dil h1 hb h2 z hz hr i
      refine ⟨?_, ?_⟩
      · rw [e, map_map _ (dil_continuous hb) (dil_continuous ha), dil_dil ha, map_id']
      · rw [e]
        exact thin_map ht (dil_continuous hb) (dil_injective hb)
    have k0 := key 0 h3.1 h3.2 (h5 i)
    have k1 := key a h4.1 h4.2 (h6 i)
    rw [mul_zero] at k0
    rw [inv_mul_cancel₀ ha] at k1
    have := InU.map k0.2 k1.2 (dil_continuous ha) (dil_injective ha) hnear
    unfold Near
    rw [k0.1, k1.1]
    exact this.mono (dil_disc ha r)
  refine (measure_mono_ae hsub).trans ((Measure.le_map_apply hl.1 _).trans ?_)
  rw [hl.2]

variable {Ω : Type} [MeasurableSpace Ω]

/-- At scale one the walks from `0` and `1` merge inside a disc of large radius, up to a small probability. -/
lemma tendsto_far (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (i : Side) :
    Tendsto (fun n => curveLaw γ {c | ¬ Meets n (pwalk γ c 0 i, pwalk γ c 1 i)}) atTop (𝓝 0) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have hX : AEMeasurable (fun c => (pwalk γ c 0 i, pwalk γ c 1 i)) (curveLaw γ) :=
    (MoT.Pf.S18_N6.aemeasurable_walk γ hγ 0 i).prodMk (MoT.Pf.S18_N6.aemeasurable_walk γ hγ 1 i)
  set s : ℕ → Set Contour := fun n => (hX.mk _ ⁻¹' {p | Meets n p})ᶜ with hs
  have hsm : ∀ n, MeasurableSet (s n) := fun n => (hX.measurable_mk (measurableSet_meets n)).compl
  have he : ∀ n, curveLaw γ {c | ¬ Meets n (pwalk γ c 0 i, pwalk γ c 1 i)} = curveLaw γ (s n) := fun n => by
    refine measure_congr ?_
    filter_upwards [hX.ae_eq_mk] with c hc
    change (¬ Meets n (pwalk γ c 0 i, pwalk γ c 1 i)) = (¬ Meets n (hX.mk _ c))
    rw [← hc]
  have hanti : Antitone s := fun n m hnm => compl_subset_compl.2 fun c hc => meets_mono hc hnm
  have h0 : curveLaw γ (⋂ n, s n) = 0 := by
    have htail : ∀ᵐ c ∂curveLaw γ, ((pwalk γ c 0 i).tailPairs (pwalk γ c 1 i)).Nonempty := by
      filter_upwards [MoT.Pf.S18_N6.merge_marks γ hγ (fun n => if n = 0 then 0 else 1)] with c hc
      have h01 := hc 0 1 (by simp) i
      simp only [ite_true, Nat.one_ne_zero, ite_false] at h01
      exact ⟨_, h01.1⟩
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [htail, ae_away γ hγ P h ξ hC i, hX.ae_eq_mk] with c h1 h2 h3 hc
    obtain ⟨n, hn⟩ := exists_meets (show Away (pwalk γ c 0 i) from h2) h1
    refine (mem_iInter.1 hc n) ?_
    show Meets n (hX.mk _ c)
    rw [← h3]
    exact hn
  have := tendsto_measure_iInter_atTop (μ := curveLaw γ) (fun n => (hsm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at this
  exact this.congr fun n => (he n).symm

/-- A walk does not stay in a small disc up to a positive time, up to a small probability. -/
lemma tendsto_stays (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (w0 : ℂ) (i : Side) {q : ℚ} (hq : 0 < q) (hq1 : q ≤ 1) :
    Tendsto (fun m : ℕ => curveLaw γ {c | Stays (disc w0 (1 / ((m : ℝ) + 1))) q (pwalk γ c w0 i)}) atTop (𝓝 0) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  have hX : AEMeasurable (fun c => pwalk γ c w0 i) (curveLaw γ) := MoT.Pf.S18_N6.aemeasurable_walk γ hγ w0 i
  set s : ℕ → Set Contour := fun m => hX.mk _ ⁻¹' {A | Stays (disc w0 (1 / ((m : ℝ) + 1))) q A} with hs
  have hsm : ∀ m, MeasurableSet (s m) := fun m => hX.measurable_mk (measurableSet_stays (isClosed_disc _ _) q)
  have he : ∀ m : ℕ, curveLaw γ {c | Stays (disc w0 (1 / ((m : ℝ) + 1))) q (pwalk γ c w0 i)} = curveLaw γ (s m) :=
    fun m => by
    refine measure_congr ?_
    filter_upwards [hX.ae_eq_mk] with c hc
    change Stays (disc w0 (1 / ((m : ℝ) + 1))) q (pwalk γ c w0 i) = Stays (disc w0 (1 / ((m : ℝ) + 1))) q (hX.mk _ c)
    rw [← hc]
  have hanti : Antitone s := fun n m hnm c hc a ha => by
    refine (image_mono (Metric.closedBall_subset_closedBall ?_)) (hc a ha)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)
  have h0 : curveLaw γ (⋂ m, s m) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [thin_mark γ hγ w0, hX.ae_eq_mk] with c h1 h2 hc
    have hc' : ∀ m : ℕ, Stays (disc w0 (1 / ((m : ℝ) + 1))) q (pwalk γ c w0 i) := fun m => by
      have := mem_iInter.1 hc m
      change Stays (disc w0 (1 / ((m : ℝ) + 1))) q (hX.mk _ c) at this
      rwa [← h2] at this
    have hconst : ∀ a ∈ Icc (0 : ℝ) q, (pwalk γ c w0 i).run a = pt w0 := by
      intro a ha
      obtain ⟨z, -, hz⟩ := hc' 0 a ha
      have hle : ∀ m : ℕ, dist z w0 ≤ 1 / ((m : ℝ) + 1) := fun m => by
        obtain ⟨z', hz', e⟩ := hc' m a ha
        rw [← hz] at e
        rw [OnePoint.coe_injective e] at hz'
        exact hz'
      have hz0 : dist z w0 ≤ 0 :=
        ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat hle
      rw [← hz, dist_le_zero.1 hz0]
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    refine not_const (h1 i) (a := 0) (b := q) le_rfl hqR (by exact_mod_cast hq1) fun x hx => ?_
    change (pwalk γ c w0 i).run x = (pwalk γ c w0 i).run 0
    rw [hconst x hx, hconst 0 ⟨le_rfl, hqR.le⟩]
  have := tendsto_measure_iInter_atTop (μ := curveLaw γ) (fun n => (hsm n).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [h0] at this
  exact this.congr fun n => (he n).symm

/-! ### Fubini -/

lemma dense_time (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (w0 : ℂ) (i : Side) {q : ℚ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∀ᵐ c ∂curveLaw γ, volume {w | ∃ x ∈ (pwalk γ c w0 i).tailPairs (pwalk γ c w i), x.1 < (q : ℝ)} ≠ 0 := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  set μ := curveLaw γ with hμ
  set Z : Set (Contour × ℂ) := {p | ∃ x ∈ (pwalk γ p.1 w0 i).tailPairs (pwalk γ p.1 p.2 i), x.1 < (q : ℝ)} with hZ
  have hY : AEMeasurable (fun p : Contour × ℂ => (pwalk γ p.1 w0 i, pwalk γ p.1 p.2 i)) (μ.prod volume) :=
    ((MoT.Pf.S18_N6.aemeasurable_walk γ hγ w0 i).comp_fst).prodMk (MoT.Pf.S18_N5p.aemeasurable_walk γ hγ i)
  set M : Set (Curve × Curve) := {p | ∃ x ∈ p.1.tailPairs p.2, x.1 < (q : ℝ)} with hM
  have hMm : MeasurableSet M := MoT.Pf.S18_N6.meas_exists_tail Prod.fst continuous_fst _
  set Z' := hY.mk _ ⁻¹' M with hZ'
  have hZm : MeasurableSet Z' := hY.measurable_mk hMm
  have hZZ : ∀ᵐ p ∂μ.prod volume, (p ∈ Z ↔ p ∈ Z') := by
    filter_upwards [hY.ae_eq_mk] with p hp
    show (pwalk γ p.1 w0 i, pwalk γ p.1 p.2 i) ∈ M ↔ hY.mk _ p ∈ M
    rw [← hp]
  set Bad : Set Contour := {c | volume (Prod.mk c ⁻¹' Z') = 0} with hBad
  have hBm : MeasurableSet Bad := measurable_measure_prodMk_left hZm (measurableSet_singleton 0)
  have hsec : ∀ᵐ w ∂(volume : Measure ℂ), ∀ᵐ c ∂μ, ((c, w) ∈ Z ↔ (c, w) ∈ Z') := by
    have h1 := (Measure.measurePreserving_swap (μ := (volume : Measure ℂ)) (ν := μ)).quasiMeasurePreserving.ae hZZ
    exact Measure.ae_ae_of_ae_prod h1
  have hBad0 : μ Bad = 0 := by
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
    rw [zero_add]
    have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hη.ne')
    obtain ⟨m, hm⟩ := ((tendsto_stays γ hγ w0 i hq hq1).eventually_lt_const hη2).exists
    obtain ⟨n, hn⟩ := ((tendsto_far γ hγ P h ξ hC i).eventually_lt_const hη2).exists
    set r : ℝ := 1 / ((m : ℝ) + 1) with hr
    have hr0 : 0 < r := by positivity
    set ε : ℝ := r / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    set B := Metric.ball w0 ε with hB
    have hV0 : volume B ≠ 0 := (Metric.measure_ball_pos volume w0 hε0).ne'
    have hVt : volume B ≠ ∞ := measure_ball_lt_top.ne
    have hpt : ∀ᵐ w ∂(volume : Measure ℂ), w ∈ B → μ ((fun c => (c, w)) ⁻¹' Z'ᶜ) ≤ (η : ℝ≥0∞) := by
      filter_upwards [hsec, Measure.ae_ne volume w0] with w hw hne hwB
      have h1 : μ ((fun c => (c, w)) ⁻¹' Z'ᶜ) = μ {c | (c, w) ∉ Z} := by
        refine measure_congr ?_
        filter_upwards [hw] with c hc
        change ((c, w) ∉ Z') = ((c, w) ∉ Z)
        rw [hc]
      have h2 : {c : Contour | (c, w) ∉ Z} ⊆
          {c | ¬ Near γ c w0 w r i} ∪ {c | Stays (disc w0 r) q (pwalk γ c w0 i)} := by
        intro c hc
        by_contra hcon
        rw [mem_union, not_or] at hcon
        obtain ⟨hnear, hst⟩ := hcon
        obtain ⟨x, hx, hxU⟩ := not_not.1 hnear
        refine hc ⟨x, hx, lt_of_not_ge fun hge => hst fun a ha => hxU a ⟨ha.1, ha.2.trans hge⟩⟩
      have ha : w - w0 ≠ 0 := sub_ne_zero.2 hne
      have hna : 0 < ‖w - w0‖ := norm_pos_iff.2 ha
      have h3 : μ {c | ¬ Near γ c w0 w r i} ≤ μ {c | ¬ Meets n (pwalk γ c 0 i, pwalk γ c 1 i)} := by
        have t1 := near_translate γ hγ w0 (w - w0) r i
        rw [add_sub_cancel] at t1
        refine t1.trans ((near_dil γ hγ ha r i).trans (measure_mono fun c hc hmeet => hc ?_))
        refine inU_of_meets hmeet ?_
        rw [le_div_iff₀ hna]
        have hlt : ‖w - w0‖ < ε := by rwa [hB, Metric.mem_ball, dist_eq_norm] at hwB
        calc (n : ℝ) * ‖w - w0‖ ≤ ((n : ℝ) + 1) * ε :=
              mul_le_mul (by linarith) hlt.le (norm_nonneg _) (by positivity)
          _ = r := by rw [hε, mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
      rw [h1]
      refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
      calc μ {c | ¬ Near γ c w0 w r i} + μ {c | Stays (disc w0 r) q (pwalk γ c w0 i)}
          ≤ (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := add_le_add (h3.trans hn.le) hm.le
        _ = η := ENNReal.add_halves _
    have hzero : (μ.prod volume) (Z' ∩ Bad ×ˢ B) = 0 := by
      rw [Measure.prod_apply (hZm.inter (hBm.prod measurableSet_ball))]
      refine (lintegral_congr fun c => ?_).trans lintegral_zero
      by_cases hc : c ∈ Bad
      · exact measure_mono_null (preimage_mono inter_subset_left) hc
      · have : Prod.mk c ⁻¹' (Z' ∩ Bad ×ˢ B) = ∅ :=
          eq_empty_of_forall_notMem fun w hw => hc hw.2.1
        rw [this, measure_empty]
    have hrest : (μ.prod volume) (Z'ᶜ ∩ univ ×ˢ B) ≤ (η : ℝ≥0∞) * volume B := by
      rw [Measure.prod_apply_symm (hZm.compl.inter (MeasurableSet.univ.prod measurableSet_ball)),
        ← lintegral_indicator_const measurableSet_ball]
      refine lintegral_mono_ae ?_
      filter_upwards [hpt] with w hw
      by_cases hwB : w ∈ B
      · rw [indicator_of_mem hwB]
        exact (measure_mono (preimage_mono inter_subset_left)).trans (hw hwB)
      · have : (fun c => (c, w)) ⁻¹' (Z'ᶜ ∩ univ ×ˢ B) = ∅ :=
          eq_empty_of_forall_notMem fun c hc => hwB hc.2.2
        rw [this, measure_empty]
        exact bot_le
    have hle : μ Bad * volume B ≤ (η : ℝ≥0∞) * volume B := by
      rw [← Measure.prod_prod]
      have hsub : Bad ×ˢ B ⊆ (Z' ∩ Bad ×ˢ B) ∪ (Z'ᶜ ∩ univ ×ˢ B) := fun p hp => by
        by_cases hpz : p ∈ Z'
        · exact Or.inl ⟨hpz, hp⟩
        · exact Or.inr ⟨hpz, mem_univ _, hp.2⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [hzero, zero_add]
      exact hrest
    exact (ENNReal.mul_le_mul_iff_left hV0 hVt).1 hle
  have hae : ∀ᵐ c ∂μ, c ∉ Bad := measure_eq_zero_iff_ae_notMem.1 hBad0
  filter_upwards [hae, Measure.ae_ae_of_ae_prod hZZ] with c hc hcz h0
  apply hc
  show volume (Prod.mk c ⁻¹' Z') = 0
  refine (measure_congr ?_).symm.trans h0
  filter_upwards [hcz] with w hw
  exact propext hw

/-- **The walks from a point merge at early times with the walks from a set of points of positive area.** -/
theorem dense_mark (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (w0 : ℂ) : ∀ᵐ c ∂curveLaw γ, DenseAt γ c (c.through w0) := by
  have hcount : ∀ᵐ c ∂curveLaw γ, ∀ i, ∀ k : ℕ,
      volume {w | ∃ x ∈ (pwalk γ c w0 i).tailPairs (pwalk γ c w i), x.1 < ((1 / ((k : ℚ) + 1) : ℚ) : ℝ)} ≠ 0 := by
    have hs : ∀ i : Side, ∀ᵐ c ∂curveLaw γ, ∀ k : ℕ,
        volume {w | ∃ x ∈ (pwalk γ c w0 i).tailPairs (pwalk γ c w i), x.1 < ((1 / ((k : ℚ) + 1) : ℚ) : ℝ)} ≠ 0 := by
      intro i
      refine ae_all_iff.2 fun k => dense_time γ hγ P h ξ hC w0 i (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith [show (0 : ℚ) ≤ k from Nat.cast_nonneg k]
    filter_upwards [hs .left, hs .right] with c hl hr i
    cases i
    · exact hl
    · exact hr
  filter_upwards [hcount] with c hc i δ hδ
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  intro h0
  refine hc i k (measure_mono_null (fun w hw => ?_) h0)
  obtain ⟨x, hx, hxk⟩ := hw
  refine ⟨x, hx, hxk.trans (lt_of_eq_of_lt ?_ hk)⟩
  push_cast
  rfl

end MoT.Pf.S18_N5s
