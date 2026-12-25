import MoT.Num.N30_Pin
import MoT.Num.N30_Driver
import MoT.S04L4D
import QuantumZipper.Proofs.Zipper.UnzipInvariance

/-!
# The field after the cut

`unzip_rev`: the chart at the time `t` of the driver `√K w` is the reverse map of the driver run backwards from `t`. `Jf`: the field `g_t^* H - b log|·|` as a Borel
function of `(w, G)`; it sees `w` until `t` only. `Jf_free`: it is a free field. This is the coupling of a free field with the reverse flow (Sheffield,
*Conformal weldings of random surfaces*, Theorem 1.2), which is proved in the library.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S03F1 MoT.S29N0
open QuantumZipper (fwdMapInv revMap)
open QuantumZipper.CharFun (Wof)

variable {γ : ℝ} {ρ : ℂ → ℝ}

/-- The increments backwards from `t`, on `[0,t]`. -/
def bk (t : ℝ≥0) (w : HalfPath) : C(Icc (0 : ℝ) t, ℝ) := ⟨fun s => w (t - s.1.toNNReal) - w t, by fun_prop⟩

theorem measurable_bk (t : ℝ≥0) : Measurable (bk t) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)

theorem bk_stop (t : ℝ≥0) (w : HalfPath) : bk t (S04L1.stopPath t w) = bk t w := by
  ext s
  show w (min (t - s.1.toNNReal) t) - w (min t t) = w (t - s.1.toNNReal) - w t
  rw [min_eq_left tsub_le_self, min_self]

/-- The chart of a driver is the reverse map of the driver backwards. -/
theorem unzip_rev {K : ℝ} {a : Stage} {w : HalfPath} (hW : ∀ u, a.W u = Real.sqrt K * w u) (h0 : w 0 = 0) (t : ℝ≥0) :
    EqOn (a.unzip t) (revMap (Wof K t t.coe_nonneg (bk t w)) t) IGBlueprint.H := by
  intro z hz
  have hr : a.toDrive.realDriver = fun s : ℝ => Real.sqrt K * w s.toNNReal := by
    funext s; exact hW _
  have hc : Continuous a.toDrive.realDriver := by rw [hr]; fun_prop
  show fwdMapInv a.toDrive.realDriver t z = _
  rw [QuantumZipper.UnzipInvariance.fwdMapInv_eq_revMap_timeRev _ hc (by rw [hr]; simp [h0]) t.coe_nonneg hz]
  refine QuantumZipper.ReverseFlow.revMap_congr_drive z fun s hs => ?_
  rw [hr]
  have h1 : (projIcc (0 : ℝ) t t.coe_nonneg s) = ⟨s, hs⟩ := projIcc_of_mem t.coe_nonneg hs
  have h2 : ((t : ℝ) - s).toNNReal = t - s.toNNReal := by
    rw [← NNReal.coe_inj, Real.coe_toNNReal _ (sub_nonneg.2 hs.2), NNReal.coe_sub (Real.toNNReal_le_iff_le_coe.2 hs.2), Real.coe_toNNReal _ hs.1]
  show Real.sqrt K * w ((t : ℝ) - s).toNNReal - Real.sqrt K * w (t : ℝ).toNNReal = Real.sqrt K * bk t w (projIcc (0 : ℝ) t t.coe_nonneg s)
  rw [h1, h2, Real.toNNReal_coe]
  show _ = Real.sqrt K * (w (t - s.toNNReal) - w t)
  ring

/-- `4/γ`: the parameter of the coupling with `K = 16/γ²`. -/
def dg (γ : ℝ) : ℝ := 4 / γ

theorem dg_pos (hγ : Zip.Range γ) : 0 < dg γ := div_pos (by norm_num) (rng hγ).1

theorem dg_sq (hγ : Zip.Range γ) : dg γ ^ 2 = Zip.ctr γ := by
  have := (rng hγ).1
  unfold dg Zip.ctr dual; field_simp; try norm_num

theorem Q_dg (hγ : Zip.Range γ) : Q (dg γ) = Q γ := by
  have := (rng hγ).1
  unfold Q QuantumZipper.Qc dg; field_simp; ring

theorem chg_dg (hγ : Zip.Range γ) (f : ℂ → ℂ) (h : HField) : chg (dg γ) hWin f h = chg γ hWin f h := by
  unfold chg corr; rw [Q_dg hγ]

theorem logMean_dg (hγ : Zip.Range γ) : S10.logMean (dg γ) = fun z => bN γ * Real.log ‖z‖ := by
  have := (rng hγ).1
  funext z; unfold S10.logMean dg bN; congr 1; field_simp; try norm_num

/-- The field `H = G + b log|·|`. -/
def lg (γ : ℝ) : HField := regular hWin fun z => bN γ * Real.log ‖z‖

/-- `g_t^* H - b log|·|` as a function of `(w, G)`. -/
def Jf (γ : ℝ) (t : ℝ≥0) (p : HalfPath × HField) : HField := S10.sG (dg γ) t t.coe_nonneg (fun q : HalfPath × HField => bk t q.1) (fun q => q.2) p

theorem measurable_Jf (hγ : Zip.Range γ) (t : ℝ≥0) : Measurable (Jf γ t) :=
  S10.measurable_sG (dg_pos hγ) t.coe_nonneg measurable_snd ((measurable_bk t).comp measurable_fst)

theorem Jf_stop (t : ℝ≥0) (w : HalfPath) (G : HField) : Jf γ t (S04L1.stopPath t w, G) = Jf γ t (w, G) := by
  show S10.slitField (dg γ) (Wof (dg γ ^ 2) t t.coe_nonneg (bk t (S04L1.stopPath t w))) t G - _ = S10.slitField (dg γ) (Wof (dg γ ^ 2) t t.coe_nonneg (bk t w)) t G - _
  rw [bk_stop]

/-- The formula. -/
theorem Jf_eq (hγ : Zip.Range γ) {a : Stage} {c : Curve} (_ha : Zip.Drives a c) {w : HalfPath} (hW : ∀ u, a.W u = Real.sqrt (Zip.ctr γ) * w u)
    (h0 : w 0 = 0) (t : ℝ≥0) (G : HField) : Zip.cutField γ (G + lg γ) a t = Jf γ t (w, G) + lg γ := by
  have h1 := S10.sF_eq (γ := dg γ) (G := fun q : HalfPath × HField => q.2) t.coe_nonneg (fun q : HalfPath × HField => bk t q.1) (w, G)
  unfold Jf
  rw [show lg γ = regular hWin (S10.logMean (dg γ)) by rw [logMean_dg hγ]; rfl, ← h1]
  unfold S10.sF S10.slitField Zip.cutField
  rw [chg_dg hγ, dg_sq hγ]
  exact chg_congr γ (unzip_rev hW h0 t) _

/-- **The field after the cut is free.** -/
theorem Jf_free (hγ : Zip.Range γ) (hρ : IsSigma ρ) {t : ℝ≥0} (ht : 0 < t) : IsFree hWin kerH (Lev.wiener.prod (pinnedField ρ)) (Jf γ t) := by
  have hP : IsProbabilityMeasure (pinnedField ρ) := (pinned_free hρ).1.prob
  have hF : IsFree hWin kerH (Lev.wiener.prod (pinnedField ρ)) (fun q : HalfPath × HField => q.2) := by
    refine ⟨inferInstance, measurable_snd.aemeasurable, fun φ hφ => ?_⟩
    have h1 := (pinned_free hρ).1.char φ hφ
    have hc : Measurable fun g : HField => cis (g φ) := continuous_cis.measurable.comp (Lib.N25_2.measurable_eval φ)
    rw [← integral_map (μ := Lev.wiener.prod (pinnedField ρ)) (φ := Prod.snd) measurable_snd.aemeasurable hc.aestronglyMeasurable,
      Measure.map_snd_prod, measure_univ, one_smul]
    exact h1
  let B : ℝ≥0 → HalfPath × HField → ℝ := fun u q => -(S04L3.rv t q.1 u)
  have hBw : MeasurePreserving (fun w : HalfPath => -(S04L3.rv t w)) Lev.wiener Lev.wiener := by
    have h1 : MeasurePreserving (S04L3.rv t) Lev.wiener Lev.wiener := ⟨S04L3.measurable_rv t, S04L3.map_rv t⟩
    exact (S04L1.wiener_eq ▸ S04L4.mp_neg).comp h1
  have hw : IsProbabilityMeasure (Lev.wiener.prod (pinnedField ρ)) := inferInstance
  have hB : IsBrownianReal B (Lev.wiener.prod (pinnedField ρ)) := by
    have h1 : MeasurePreserving (fun q : HalfPath × HField => -(S04L3.rv t q.1)) (Lev.wiener.prod (pinnedField ρ)) Lev.wiener :=
      hBw.comp measurePreserving_fst
    refine ⟨⟨fun I => ?_⟩, ae_of_all _ fun q => (-(S04L3.rv t q.1)).continuous⟩
    have h2 := S04L1.isPreBrownianReal_wiener.hasLaw I
    exact h2.comp h1.hasLaw
  have hBG : IndepFun (QuantumZipper.pathOf B) (fun q : HalfPath × HField => q.2) (Lev.wiener.prod (pinnedField ρ)) := by
    have h1 : Measurable fun w : HalfPath => fun u : ℝ≥0 => -(S04L3.rv t w u) := measurable_pi_iff.2 fun u =>
      ((ContinuousMap.measurable_eval u).comp (S04L3.measurable_rv t)).neg
    exact (indepFun_prod (μ := Lev.wiener) (ν := pinnedField ρ) h1 measurable_id)
  refine S10.slit_free hF measurable_snd (dg_pos hγ) (NNReal.coe_pos.2 ht) hB hBG ⟨(measurable_bk t).comp measurable_fst, ?_, ?_⟩
  · exact indepFun_prod (μ := Lev.wiener) (ν := pinnedField ρ) (measurable_bk t) measurable_id
  · refine ae_of_all _ fun q => ?_
    funext z
    refine QuantumZipper.ReverseFlow.revMap_congr_drive z fun s hs => ?_
    show Real.sqrt (dg γ ^ 2) * -(S04L3.rv t q.1 s.toNNReal) = Real.sqrt (dg γ ^ 2) * bk t q.1 (projIcc (0 : ℝ) t t.coe_nonneg s)
    rw [projIcc_of_mem t.coe_nonneg hs]
    have h1 : s.toNNReal ≤ t := Real.toNNReal_le_iff_le_coe.2 hs.2
    show _ * -(q.1 (max s.toNNReal t) - q.1 (t - min s.toNNReal t)) = _ * (q.1 (t - s.toNNReal) - q.1 t)
    rw [max_eq_right h1, min_eq_left h1]; ring

end MoT.N30
