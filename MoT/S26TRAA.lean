import MoT.Pf.S17_N17_2b
import MoT.Pf.S17_N17_3b
import MoT.S16RAB

/-!
# 26.Tr1, part A: the walks at the root and random dilations

`rootWalks` is a version for almost every curve only, and the similarity of 17.N17.7 has a random factor, which depends on the curve. `Eqv k c`: the curve
`c` is good, and for almost every factor `m > 0` the walks of the dilated curve are the dilated walks. Almost every curve has this property (Fubini,
17.N17.2). If `B` and its dilation by *any* `s > 0` both have it, the walks of the second are the dilated walks of the first (`walks_of_eqv`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRA

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b
open IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N32_2Fin

/-- The dilation `z ↦ a z` of the sphere. -/
def dl (a : ℂ) : SphereMap := atInfinity fun z => a * z

/-- The dilation as a homeomorphism. -/
def dh (a : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ a ha).onePointCongr

theorem dh_coe (a : ℂ) (ha : a ≠ 0) : (dh a ha : Sph → Sph) = dl a := rfl

theorem dl_cont {a : ℂ} (ha : a ≠ 0) : Continuous (dl a) := (dh a ha).continuous

theorem dl_dl (a b : ℂ) : dl a ∘ dl b = dl (a * b) := by
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (mul_assoc a b z).symm

theorem dl_one : dl 1 = id := by
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (one_mul z)

theorem map_dl {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (X : Curve) : (X.map (dl b)).map (dl a) = X.map (dl (a * b)) := by
  rw [N61_1.map_comp_curve (dl_cont hb) (dl_cont ha), dl_dl]

theorem map_dl_inj {a : ℂ} (ha : a ≠ 0) {X Y : Curve} (h : X.map (dl a) = Y.map (dl a)) : X = Y := by
  have h1 := congrArg (fun Z : Curve => Z.map (dl a⁻¹)) h
  simp only [map_dl (inv_ne_zero ha) ha, inv_mul_cancel₀ ha, dl_one] at h1
  have h2 : ∀ Z : Curve, Z.map id = Z := fun Z => N62_7Fin.ofFun_run Z
  rwa [h2, h2] at h1

/-- Both walks dilated. -/
def dp (a : ℂ) (p : Curve × Curve) : Curve × Curve := (p.1.map (dl a), p.2.map (dl a))

/-- `c` is a good curve, and for almost every `m > 0` the walks of the dilated curve are the dilated walks. -/
def Eqv (k : ℝ) (c : Contour) : Prop :=
  c ∈ Md ∧ ∀ᵐ m : ℝ, 0 < m → rootWalks k (clocked volume (dilate m c)) = dp m (rootWalks k c)

/-- A Borel version of the dilation in area time, in curve and factor. -/
def dv (q : Contour × ℝ) : Contour := ⟨fun t => (q.2 : ℂ) * cur ((‖(q.2 : ℂ)‖ ^ 2)⁻¹ * t) q.1⟩

theorem dv_eq {c : Contour} (hc : c ∈ Md) {m : ℝ} (hm : 0 < m) : dv (c, m) = clocked volume (dilate m c) := by
  rw [clocked_dilate hc (Complex.ofReal_ne_zero.2 hm.ne')]
  refine congrArg Contour.mk (funext fun t => ?_)
  show (m : ℂ) * cur _ c = m * c.η _
  rw [cur, ite_eq_left hc.1.1]

theorem measurable_dv : Measurable dv := by
  have hu : Measurable fun q : ℝ × Contour => cur q.1 q.2 := meas_cur
  have hc : ∀ q : Contour × ℝ, Continuous (dv q).η := fun q => by
    refine continuous_const.mul ?_
    by_cases h : q.1 ∈ Gd
    · simp only [cur, ite_eq_left h]
      exact h.1.1.comp (continuous_const.mul continuous_id)
    · simp only [cur, ite_eq_right h]
      exact continuous_const
  refine meas_contour _ (fun t => ?_) ?_
  · have h1 : Measurable fun q : Contour × ℝ => (q.2 : ℂ) := Complex.measurable_ofReal.comp measurable_snd
    exact h1.mul (hu.comp ((((h1.norm.pow_const 2).inv).mul_const t).prodMk measurable_fst))
  · have e : (fun q : Contour × ℝ => decide (Continuous (dv q).η)) = fun _ => true := funext fun q => decide_eq_true (hc q)
    rw [e]; exact measurable_const

theorem measurable_dp : Measurable fun q : ℂ × (Curve × Curve) => dp (S16RA.nz q.1) q.2 := by
  have h0 : Measurable fun p : ℂ × Curve => p.2.map (dl (S16RA.nz p.1)) := S16RA.measurable_curveMul
  have m1 : Measurable fun q : ℂ × (Curve × Curve) => (q.1, q.2.1) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have m2 : Measurable fun q : ℂ × (Curve × Curve) => (q.1, q.2.2) := measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h1 := h0.comp m1
  have h2 := h0.comp m2
  exact h1.prodMk h2

/-- The good pairs of curve and factor. -/
def Es (k : ℝ) : Set (Contour × ℝ) := {q | rootWalks k (dv q) = dp (S16RA.nz (q.2 : ℂ)) (rootWalks k q.1)}

theorem meas_Es {k : ℝ} (hw : Measurable (rootWalks k)) : MeasurableSet (Es k) := by
  have h1 : Measurable fun q : Contour × ℝ => rootWalks k (dv q) := hw.comp measurable_dv
  have h2 : Measurable fun q : Contour × ℝ => ((q.2 : ℂ), rootWalks k q.1) :=
    (Complex.measurable_ofReal.comp measurable_snd).prodMk (hw.comp measurable_fst)
  have h3 := measurable_dp.comp h2
  exact measurableSet_eq_fun h1 h3

theorem mem_Es {k : ℝ} {c : Contour} (hc : c ∈ Md) {m : ℝ} (hm : 0 < m) :
    (c, m) ∈ Es k ↔ rootWalks k (clocked volume (dilate m c)) = dp m (rootWalks k c) := by
  show rootWalks k (dv (c, m)) = dp (S16RA.nz (m : ℂ)) (rootWalks k c) ↔ _
  rw [dv_eq hc hm, S16RA.nz_eq (Complex.ofReal_ne_zero.2 hm.ne')]

theorem fubini {μ : Measure Contour} [SFinite μ] {E : Set (Contour × ℝ)} (hE : MeasurableSet E)
    (h : ∀ m : ℝ, 0 < m → ∀ᵐ c ∂μ, (c, m) ∈ E) : ∀ᵐ c ∂μ, ∀ᵐ m : ℝ, 0 < m → (c, m) ∈ E := by
  set F : Set (Contour × ℝ) := {q | 0 < q.2 → q ∈ E} with hF
  have hs : MeasurableSet {q : Contour × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have hFm : MeasurableSet F := by
    have e : F = {q : Contour × ℝ | 0 < q.2}ᶜ ∪ E := by
      ext q; simp only [hF, mem_ofPred_eq, mem_union, mem_compl_iff, imp_iff_not_or]
    rw [e]; exact hs.compl.union hE
  have h1 : ∀ᵐ q ∂(μ.prod volume), q ∈ F := by
    refine (Measure.ae_prod_mem_iff_ae_ae_mem hFm).2 ?_
    refine (Measure.ae_ae_comm (p := fun (m : ℝ) (c : Contour) => (c, m) ∈ F) (hFm.preimage measurable_swap)).1 ?_
    refine Eventually.of_forall fun m => ?_
    by_cases hm : 0 < m
    · exact (h m hm).mono fun c hc _ => hc
    · exact Eventually.of_forall fun c h => absurd h hm
  exact Measure.ae_ae_of_ae_prod h1

/-- **Almost every curve is good for almost every dilation.** -/
theorem ae_eqv {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂curveLaw γ, Eqv (γ ^ 2) c := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hP : IsProbabilityMeasure (curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hw : Measurable (rootWalks (γ ^ 2)) := (rootWalks_spec hk).1
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md hk
  have h2 := fubini (meas_Es hw) fun m hm => by
    filter_upwards [walks_dilate γ hγ (m : ℂ) (Complex.ofReal_ne_zero.2 hm.ne'), hmd] with c h2 h3
    exact (mem_Es h3 hm).2 h2
  filter_upwards [h2, hmd] with c h3 h4
  exact ⟨h4, h3.mono fun m hm hm0 => (mem_Es h4 hm0).1 (hm hm0)⟩

/-- **Any dilation between two good curves** carries the walks to the walks. -/
theorem walks_of_eqv {k : ℝ} {A B : Contour} (hA : Eqv k A) (hB : Eqv k B) {s : ℝ} (hs : 0 < s)
    (h : A = clocked volume (dilate s B)) : rootWalks k A = dp s (rootWalks k B) := by
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have hq : Measure.QuasiMeasurePreserving (fun m : ℝ => m * s) volume volume :=
    ⟨measurable_id.mul_const s, by
      rw [Real.map_volume_mul_right hs.ne']; exact Measure.smul_absolutelyContinuous⟩
  have h1 : ∀ᵐ m : ℝ, (0 < m → rootWalks k (clocked volume (dilate m A)) = dp m (rootWalks k A)) ∧
      (0 < m * s → rootWalks k (clocked volume (dilate ((m * s : ℝ) : ℂ) B)) = dp ((m * s : ℝ) : ℂ) (rootWalks k B)) :=
    hA.2.and (hq.ae hB.2)
  have h2 : ∃ m : ℝ, 0 < m ∧ (0 < m → rootWalks k (clocked volume (dilate m A)) = dp m (rootWalks k A)) ∧
      (0 < m * s → rootWalks k (clocked volume (dilate ((m * s : ℝ) : ℂ) B)) = dp ((m * s : ℝ) : ℂ) (rootWalks k B)) := by
    by_contra hn
    push Not at hn
    have h3 : volume (Ioi (0 : ℝ)) = 0 := measure_mono_null (fun m hm => fun h4 => hn m hm h4.1 |>.2 (h4.2 |> fun f => f (hn m hm h4.1).1)) h1
    simp at h3
  obtain ⟨m, hm, h3, h4⟩ := h2
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have h5 := h3 hm
  have h6 := h4 (mul_pos hm hs)
  have e : clocked volume (dilate m A) = clocked volume (dilate ((m * s : ℝ) : ℂ) B) := by
    rw [clocked_dilate hA.1 hm0, clocked_dilate hB.1 (Complex.ofReal_ne_zero.2 (mul_pos hm hs).ne'), h, clocked_dilate hB.1 hs0]
    refine congrArg Contour.mk (funext fun t => ?_)
    show (m : ℂ) * (s * B.η _) = ((m * s : ℝ) : ℂ) * B.η _
    rw [Complex.ofReal_mul, norm_mul, mul_assoc]
    congr 3
    rw [mul_pow, mul_inv]; ring
  rw [e, h6] at h5
  have e2 : ∀ X : Curve, X.map (dl ((m * s : ℝ) : ℂ)) = (X.map (dl (s : ℂ))).map (dl (m : ℂ)) := fun X => by
    rw [map_dl hm0 hs0, Complex.ofReal_mul]
  have h7 := Prod.ext_iff.1 h5
  simp only [dp, e2] at h7
  exact Prod.ext (map_dl_inj hm0 h7.1.symm) (map_dl_inj hm0 h7.2.symm)

end MoT.S26TRA
