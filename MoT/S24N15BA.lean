import LQGMetric.Papers.CONF.S3D112M2
import MoT.Sk24tDef
import MoT.S33P1A
import MoT.S03A4
import MoT.S03S2A

/-!
# 24.N15b, part A: the length near the tag, for one field

`near_le`: if the field `k` in the coordinate `e^L (ζ - e)` is, on the half-disk of radius `e^L`, a good field `B` plus `ε(z) = -b log|1 + z/e|` (`near'` of
`Sk24t.AtMax`), then the length of `k` near the tag is at most a constant times the total length of `B`. No probability. The only charts are `z ↦ a z + b`, so
existence of the limit and the end bands are enough (`S33P1.aff_event`). The length of `k` at the tag itself is a hypothesis: it is `0`, see part B.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15B

open MoT.Anc MoT.For MoT.Sk24t MoT.S03A2 MoT.S03A1B

variable {γ : ℝ}

/-- `1 - 1/e`, the least value of `|1 + z/e|` on the unit disk. -/
def low : ℝ := 1 - Real.exp (-1)

theorem low_pos : 0 < low := by
  have : Real.exp (-1) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by norm_num)
  unfold low; linarith

/-- The function `ε` of `near'`, cut off outside the half-disk: continuous and bounded above on the whole plane. -/
def eps (γ L : ℝ) (z : ℂ) : ℝ := -(γ / 2 * Real.log (max ‖1 + (Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)‖ low))

theorem eps_cont (γ L : ℝ) : Continuous (eps γ L) := by
  unfold eps
  refine (continuous_const.mul (Continuous.log (by fun_prop) fun z => ?_)).neg
  exact (low_pos.trans_le (le_max_right _ _)).ne'

theorem eps_le (hγ : 0 < γ) (L : ℝ) (z : ℂ) : eps γ L z ≤ -(γ / 2 * Real.log low) := by
  unfold eps
  have := Real.log_le_log low_pos (le_max_right ‖1 + (Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)‖ low)
  nlinarith

theorem eps_eq (γ L : ℝ) {z : ℂ} (hz : ‖z‖ < Real.exp L) :
    eps γ L z = -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)‖) := by
  unfold eps
  rw [max_eq_left]
  have h1 : ‖(Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)‖ ≤ Real.exp (-1) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h2 : Real.exp (-L) * ‖z‖ ≤ 1 := by
      calc Real.exp (-L) * ‖z‖ ≤ Real.exp (-L) * Real.exp L := by gcongr
        _ = 1 := by rw [← Real.exp_add]; simp
    exact mul_le_of_le_one_right (Real.exp_pos _).le h2
  have h3 := norm_sub_norm_le (1 : ℂ) (-((Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)))
  rw [norm_neg, sub_neg_eq_add, norm_one] at h3
  unfold low; linarith

theorem mem_ballWin {r : ℝ} {z : ℂ} : z ∈ points (Anc.ballWin hWin r) ↔ ‖z‖ < r ∧ z ∈ points hWin := by
  have ho : IsOpen (Metric.ball (0 : ℂ) r ∩ points hWin) := Metric.isOpen_ball.inter hWin.isOpen
  have e : points (Anc.ballWin hWin r) = Metric.ball (0 : ℂ) r ∩ points hWin := by
    unfold Anc.ballWin win points
    exact ho.interior_eq
  rw [e, mem_inter_iff, mem_ball_zero_iff]

/-- **The length near the tag**, for one field `k` whose zoom is `B + ε`. -/
theorem near_le (hγ : γ ∈ Ioo 0 2) {k B : HField} {L : ℝ} (hB : EdgeWeyl γ {0}ᶜ B)
    (hz : zoomFld γ L k = restrictField (Anc.ballWin hWin (Real.exp L)) B +
      regular (Anc.ballWin hWin (Real.exp L)) fun z => -(γ / 2 * Real.log ‖1 + (Real.exp (-1) : ℂ) * ((Real.exp (-L) : ℂ) * z)‖))
    (h0 : qLen γ k {Real.exp 1} = 0) :
    qLen γ k nearTag ≤ ENNReal.ofReal (Real.exp (γ / 2 * -(γ / 2 * Real.log low))) * qLen γ B univ := by
  have qe : ∀ h : HField, qLen γ h = edgeLen γ {0}ᶜ h := fun h => (edgeLen_half γ _ h).symm
  set a := Real.exp L with ha
  have ha0 : 0 < a := Real.exp_pos L
  have hai : Real.exp (-L) = a⁻¹ := Real.exp_neg L
  set e := Real.exp 1 with he
  set W := Anc.ballWin hWin a with hW
  have hWU : W ≤ hWin := fun z hz => (mem_ballWin.1 hz).2
  set V : Window := halfBallW e 1 with hV
  have hVU : V ≤ hWin := inf_le_right
  set ψ := affChart (Real.exp (-L)) e with hψ
  set χ := affChart a (-(a * e)) with hχ
  have cψ : Conf ψ hWin hWin := (S35S4B.confOnto_aff e (Real.exp_pos _)).conf
  have cχ : Conf χ hWin hWin := (S35S4B.confOnto_aff _ ha0).conf
  have cχV : Conf χ V W := by
    refine ⟨cχ.diff.mono hVU, cχ.inj.mono hVU, fun z hz => mem_ballWin.2 ⟨?_, cχ.maps (hVU hz)⟩⟩
    have h1 : ‖z - (e : ℂ)‖ < 1 := by simpa [dist_eq_norm] using (show z ∈ Metric.ball (e : ℂ) 1 from hz.1)
    have h2 : χ z = (a : ℂ) * (z - e) := by simp only [hχ, affChart]; push_cast; ring
    rw [h2, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    nlinarith
  set B' : HField := B + regular hWin (eps γ L) with hB'
  have hloc : ∀ U : Window, LocallyIntegrableOn (eps γ L) (points U) := fun U => (eps_cont γ L).locallyIntegrable.locallyIntegrableOn _
  have e1 : restrictField W B' = restrictField W (chg γ hWin ψ k) := by
    rw [hB', S03S2.rest_add hWU, S03S2.rest_reg hWU (hloc _)]
    refine Eq.trans ?_ hz.symm
    congr 1
    exact S03S2.reg_congr fun z hz => eps_eq γ L (mem_ballWin.1 hz).1
  have e2 : restrictField V (chg γ hWin χ B') = restrictField V k := by
    rw [S03S2.rest_chg γ cχ hVU, ← S03S2.chg_rest γ cχV hWU, e1, S03S2.chg_rest γ cχV hWU, ← S03S2.rest_chg γ cχ hVU, chg_comp γ cψ cχ]
    have : ψ ∘ χ = id := by
      funext z
      have : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha0.ne'
      simp only [hψ, hχ, affChart, Function.comp, hai, id]
      push_cast; field_simp; ring
    rw [this, chg_id]
  have hc : ContinuousOn (eps γ L) (points hWin ∪ onLine {0}ᶜ) := (eps_cont γ L).continuousOn
  obtain ⟨k1, k2⟩ := S33P1.aff_event hγ isOpen_compl_singleton (hB.add _ hc) (-(a * e)) ha0
  set J : Set ℝ := (fun x => a * x + -(a * e)) ⁻¹' {0}ᶜ with hJ
  set I : Set ℝ := Ioo (e - 1) (e + 1) ∩ {e}ᶜ with hI
  have hIo : IsOpen I := isOpen_Ioo.inter isOpen_compl_singleton
  have hfl : FlatEdge V I := by
    refine ⟨hIo, fun x hx => ?_⟩
    have hx1 : |x - e| < 1 := abs_lt.2 ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
    refine ⟨1 - |x - e|, by linarith, ?_⟩
    ext z
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨?_, h2⟩, h1⟩
      show z ∈ Metric.ball (e : ℂ) 1
      have h3 : dist z (x : ℂ) < 1 - |x - e| := h1
      have h4 : dist (x : ℂ) (e : ℂ) = |x - e| := by rw [Complex.dist_of_im_eq (by simp)]; simp [Real.dist_eq]
      have := dist_triangle z (x : ℂ) (e : ℂ)
      rw [Metric.mem_ball]; linarith
  have he1 : 1 < e := by rw [he]; exact Real.one_lt_exp_iff.2 one_pos
  have hI1 : I ⊆ {0}ᶜ := fun x hx (h : x = 0) => by have := hx.1.1; linarith
  have hI2 : I ⊆ J := fun x hx (h : a * x + -(a * e) = 0) => hx.2 (mul_left_cancel₀ ha0.ne' (by linarith : a * x = a * e))
  have h1 : qLen γ k nearTag ≤ qLen γ k I := by
    have hs : nearTag ⊆ I ∪ {e} := fun x hx => by
      by_cases h : x = e
      · exact Or.inr h
      · exact Or.inl ⟨hx, h⟩
    refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
    rw [h0, add_zero]
  refine h1.trans ?_
  by_cases H : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (edgeSeq γ k) ν
  · obtain ⟨ν, hν⟩ := H
    have h2 := S03A4.edge_local hVU hVU hfl hI1 hI2 (edgeLen_spec hν) k1.lim e2.symm
    have h3 : qLen γ k I = edgeLen γ J (chg γ hWin χ B') I := by
      rw [qe, ← Measure.restrict_apply_self, h2, Measure.restrict_apply_self]
    rw [h3]
    refine (measure_mono (subset_univ _)).trans ?_
    rw [k2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, hB.weyl _ hc, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, qe B, ← lintegral_const]
    refine lintegral_mono fun x => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    exact mul_le_mul_of_nonneg_left (eps_le hγ.1 L _) (by linarith [hγ.1])
  · have : edgeLen γ {0}ᶜ k = 0 := by unfold edgeLen; rw [dite_eq_right H]
    rw [qe, this]; simp

end MoT.S24N15B
