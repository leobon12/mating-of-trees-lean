import MoT.Num.N14_RJ
import MoT.Num.N14_2e
import MoT.Num.N14_2f

/-! # The contact sets of the chord are good for every radius (`n14_good`, from 14.1 as a premise) -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15 MoT.S03F1
open QuantumZipper (foldedCircle)

/-- On test functions of mean zero all the pinned kernels have the same variance. -/
theorem pinKer_meanZero {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') (ψ : Test hWin) (h0 : ∫ z, ψ z = 0) :
    ∫ z, ∫ w, pinKer kerH (foldedCircle 0 R) z w * ψ z * ψ w =
      ∫ z, ∫ w, pinKer kerH (foldedCircle 0 R') z w * ψ z * ψ w := by
  have hc : Continuous fun z => ψ z := ψ.contDiff.continuous
  have hs : HasCompactSupport fun z => ψ z := ψ.hasCompactSupport
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc
  obtain ⟨S, hS⟩ := hs.isCompact.isBounded.subset_closedBall 0
  have hS' : ∀ z, S < ‖z‖ → ψ z = 0 := fun z hz => by
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact absurd (mem_closedBall_zero_iff.1 (hS h)) (not_le.2 hz)
  have i : ∀ Q : ℝ, 0 < Q → Integrable (fun p : ℂ × ℂ => pinKer kerH (foldedCircle 0 Q) p.1 p.2 * ψ p.1 * ψ p.2)
      (volume.prod volume) := fun Q hQ =>
    integrable_pinKer hQ hc hs (M := M) (S := S) (fun z => by simpa using hM z) hS'
  set f : ℂ → ℝ := fun z => 2 * Real.posLog (‖z‖ / R) - 2 * Real.posLog (‖z‖ / R') with hf
  set c : ℝ := 2 * Real.log R - 2 * Real.log R' with hcdef
  have hp : ∀ Q : ℝ, Continuous fun z : ℂ => Real.posLog (‖z‖ / Q) := fun Q =>
    Real.continuous_posLog.comp (continuous_norm.div_const Q)
  have fc : Continuous fun z => f z * ψ z :=
    ((continuous_const.mul (hp R)).sub (continuous_const.mul (hp R'))).mul hc
  have fi : Integrable fun z => f z * ψ z := fc.integrable_of_hasCompactSupport hs.mul_left
  have ψi : Integrable fun z => ψ z := hc.integrable_of_hasCompactSupport hs
  have d : (fun p : ℂ × ℂ => pinKer kerH (foldedCircle 0 R) p.1 p.2 * ψ p.1 * ψ p.2) = fun p =>
      pinKer kerH (foldedCircle 0 R') p.1 p.2 * ψ p.1 * ψ p.2 +
        ((f p.1 * ψ p.1) * ψ p.2 + ψ p.1 * (f p.2 * ψ p.2) + c * (ψ p.1 * ψ p.2)) := by
    funext p
    rw [pinKer_foldedCircle hR, pinKer_foldedCircle hR', hf, hcdef]
    ring
  have j1 : Integrable (fun p : ℂ × ℂ => (f p.1 * ψ p.1) * ψ p.2) (volume.prod volume) := fi.mul_prod ψi
  have j2 : Integrable (fun p : ℂ × ℂ => ψ p.1 * (f p.2 * ψ p.2)) (volume.prod volume) := ψi.mul_prod fi
  have j3 : Integrable (fun p : ℂ × ℂ => c * (ψ p.1 * ψ p.2)) (volume.prod volume) := (ψi.mul_prod ψi).const_mul c
  have j12 : Integrable (fun p : ℂ × ℂ => (f p.1 * ψ p.1) * ψ p.2 + ψ p.1 * (f p.2 * ψ p.2)) (volume.prod volume) :=
    j1.add j2
  have j : Integrable (fun p : ℂ × ℂ => (f p.1 * ψ p.1) * ψ p.2 + ψ p.1 * (f p.2 * ψ p.2) + c * (ψ p.1 * ψ p.2))
      (volume.prod volume) := j12.add j3
  rw [integral_integral (i R hR), integral_integral (i R' hR'), d, integral_add (i R' hR') j, integral_add j12 j3,
    integral_add j1 j2, integral_const_mul, integral_prod_mul (fun z => f z * ψ z) (fun z => ψ z),
    integral_prod_mul (fun z => ψ z) (fun z => f z * ψ z), integral_prod_mul (fun z => ψ z) (fun z => ψ z), h0]
  ring

/-- The field with its additive constant fixed by the test function `φ₀`. -/
def nz (φ0 : Test hWin) (h : HField) : HField := h + cst (-(h φ0))

theorem nz_apply (φ0 : Test hWin) (h : HField) (φ : Test hWin) : nz φ0 h φ = h (φ - (∫ z, φ z) • φ0) := by
  have e : nz φ0 h φ = h φ + cst (-(h φ0)) φ := rfl
  have e2 : cst (-(h φ0)) φ = ∫ z, -(h φ0) * φ z := regular_const hWin _ φ
  rw [e, e2, integral_const_mul, map_sub, map_smul, smul_eq_mul]
  ring

theorem measurable_nz (φ0 : Test hWin) : Measurable (nz φ0) := by
  refine IGBlueprint.Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp_rw [nz_apply]
  exact (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) _

/-- The law of the field modulo constants does not depend on the radius of the pin. -/
theorem map_nz (φ0 : Test hWin) (h1 : ∫ z, φ0 z = 1) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R') :
    (fieldR R).map (nz φ0) = (fieldR R').map (nz φ0) := by
  have g1 := isGaussField_pin Flat.half (isPin_foldedCircle hR)
  have g2 := isGaussField_pin Flat.half (isPin_foldedCircle hR')
  have p1 : IsProbabilityMeasure (fieldR R) := g1.1
  have p2 : IsProbabilityMeasure (fieldR R') := g2.1
  have hm := measurable_nz φ0
  refine InteractingSLE.RandomTest.ext_of_integral_cexp_rat fun s c => ?_
  have e : ∀ x : ℝ, Complex.exp (Complex.I * (x : ℂ)) = cis x := fun x => by
    rw [cis, mul_comm]
  simp only [e]
  have hcis : Continuous cis := by
    unfold cis; fun_prop
  have key : ∀ (Q : ℝ), 0 < Q → ∀ ψ : Test hWin, ∫ h, cis (h ψ) ∂(fieldR Q).map (nz φ0) =
      charGaussian 0 (∫ z, ∫ w, pinKer kerH (foldedCircle 0 Q) z w * (ψ - (∫ u, ψ u) • φ0 : Test hWin) z *
        (ψ - (∫ u, ψ u) • φ0 : Test hWin) w) := by
    intro Q hQ ψ
    have g := isGaussField_pin Flat.half (isPin_foldedCircle hQ)
    have hev : Measurable fun h : HField => h ψ := (IGBlueprint.Lib.N2_3R.measurable_fld_iff.1 measurable_id) ψ
    rw [integral_map hm.aemeasurable (show AEStronglyMeasurable (fun h : HField => cis (h ψ)) _ from
      (hcis.measurable.comp hev).aestronglyMeasurable)]
    simp_rw [nz_apply]
    exact g.2 _
  have h0 : ∀ ψ : Test hWin, ∫ z, (ψ - (∫ u, ψ u) • φ0 : Test hWin) z = 0 := by
    intro ψ
    have i : ∀ χ : Test hWin, Integrable fun z => χ z := fun χ =>
      χ.contDiff.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
    have : ∀ z, (ψ - (∫ u, ψ u) • φ0 : Test hWin) z = ψ z - (∫ u, ψ u) * φ0 z := fun z => rfl
    simp_rw [this]
    rw [integral_sub (i ψ) ((i φ0).const_mul _), integral_const_mul, h1, mul_one, sub_self]
  refine (key R hR _).trans (Eq.trans ?_ (key R' hR' _).symm)
  rw [pinKer_meanZero hR hR' _ (h0 _)]

/-- A test function of integral one on the half plane. -/
theorem exists_unit_test : ∃ φ0 : Test hWin, ∫ z, φ0 z = 1 := by
  have hne : ∃ φ : Test hWin, ∫ z, φ z ≠ 0 := by
    have hI : Complex.I ∈ points hWin := by
      show (0 : ℝ) < Complex.I.im
      simp
    have hopen : IsOpen (points hWin) := hWin.2
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hopen _ hI
    let b : ContDiffBump Complex.I := ⟨ρ / 4, ρ / 2, by positivity, by linarith⟩
    have hsub : tsupport (b : ℂ → ℝ) ⊆ points hWin := by
      rw [b.tsupport_eq]
      exact (Metric.closedBall_subset_ball (show ρ / 2 < ρ by linarith)).trans hball
    refine ⟨⟨b, b.contDiff, b.hasCompactSupport, hsub⟩, ?_⟩
    exact b.integral_pos.ne'
  obtain ⟨φ, hφ⟩ := hne
  refine ⟨(∫ z, φ z)⁻¹ • φ, ?_⟩
  have : ∀ z, ((∫ u, φ u)⁻¹ • φ : Test hWin) z = (∫ u, φ u)⁻¹ * φ z := fun z => rfl
  simp_rw [this]
  rw [integral_const_mul, inv_mul_cancel₀ hφ]

/-- **The existence of the limit passes from one radius to every other.** -/
theorem ae_limit_change {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (J E : Set ℝ) {R R' : ℝ} (hR : 0 < R) (hR' : 0 < R')
    (h : ∀ᵐ h ∂fieldR R', ∃ m, IsCountLimit γ w J E h m) : ∀ᵐ h ∂fieldR R, ∃ m, IsCountLimit γ w J E h m := by
  obtain ⟨φ0, h1⟩ := exists_unit_test
  have p2 : IsProbabilityMeasure (fieldR R') := (isGaussField_pin Flat.half (isPin_foldedCircle hR')).1
  have sb : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have ne : Nonempty HField := ⟨0⟩
  have hm := measurable_nz φ0
  have a1 : ∀ᵐ h ∂fieldR R', ∃ m, IsCountLimit γ w J E (nz φ0 h) m := by
    filter_upwards [h, good_ae (r := 1) hγ hR'] with h ⟨m, hm'⟩ g
    exact ⟨_, hm'.shift hγ.1 (g (-(h φ0))).1⟩
  have a2 := ae_map_of_ae_comp (fieldR R') hm (Q := fun g => ∃ m, IsCountLimit γ w J E g m) a1
  rw [← map_nz φ0 h1 hR hR'] at a2
  have a3 := ae_of_ae_map hm.aemeasurable a2
  filter_upwards [a3, good_ae (r := 1) hγ hR] with h ⟨m, hm'⟩ g
  have hq : qLen γ h = ENNReal.ofReal (Real.exp (γ / 2 * h φ0)) • qLen γ (nz φ0 h) := by
    have e := (g (-(h φ0))).1
    unfold nz
    rw [e, smul_smul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, mul_neg, add_neg_cancel,
      Real.exp_zero, ENNReal.ofReal_one, one_smul]
  exact ⟨_, hm'.shift hγ.1 hq⟩

/-- A limit on an open set restricts to every smaller open set. -/
theorem IsCountLimit.restrict' {γ w : ℝ} {J J' E : Set ℝ} {h : HField} {m : Measure ℝ}
    (H : IsCountLimit γ w J E h m) (hJ' : IsOpen J') (hsub : J' ⊆ J) : IsCountLimit γ w J' E h (m.restrict J') := by
  refine ⟨?_, fun K hK hKJ => ⟨?_, (H.fin K hK (hKJ.trans hsub)).2⟩, fun φ hφ hc hs => ?_⟩
  · rw [Measure.restrict_apply hJ'.measurableSet.compl, compl_inter_self, measure_empty]
  · exact (Measure.restrict_apply_le _ _).trans_lt (H.fin K hK (hKJ.trans hsub)).1
  · have e : ∫ x, φ x ∂m.restrict J' = ∫ x, φ x ∂m :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
    rw [e]
    exact H.lim φ hφ hc (hs.trans hsub)

theorem measurable_restrict_measure {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable fun m : Measure ℝ => m.restrict s := by
  refine Measure.measurable_of_measurable_coe _ fun t ht => ?_
  simp_rw [Measure.restrict_apply ht]
  exact Measure.measurable_coe (ht.inter hs)

/-- **`n14_good`, from the clause of 14.1 on the pinned fields.** -/
theorem n14_good_of {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2)
    (h14 : ∀ R : ℝ, 0 < R →
      AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
        let m := mLim γ w (Ioi 0) (contacts p.1) p.2
        IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 m ∧ (∀ s, m {s} = 0) ∧ m (contacts p.1)ᶜ = 0 ∧ m ≠ 0) :
    ∀ᵐ a ∂fwdLaw γ w, ∀ r R : ℝ, 0 < r → r ≤ R →
      CountGood γ w (Ioo 0 r) (contacts a) R ∧
        ∀ φ : ℝ → ℝ≥0∞, Measurable φ → (∀ x ∉ Ioo 0 r, φ x = 0) →
          lam γ w (Ioi 0) (contacts a) R φ = lam γ w (Ioo 0 r) (contacts a) R φ := by
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have P : ∀ n : ℕ, IsProbabilityMeasure (fieldR (n + 1)) := fun n =>
    (isGaussField_pin Flat.half (isPin_foldedCircle (pos n))).1
  have key : ∀ᵐ a ∂fwdLaw γ w, ∀ n : ℕ,
      AEMeasurable (fun h => mLim γ w (Ioi 0) (contacts a) h) (fieldR (n + 1)) ∧
      ∀ᵐ h ∂fieldR (n + 1),
        IsCountLimit γ w (Ioi 0) (contacts a) h (mLim γ w (Ioi 0) (contacts a) h) ∧
          (∀ s, mLim γ w (Ioi 0) (contacts a) h {s} = 0) ∧ mLim γ w (Ioi 0) (contacts a) h (contacts a)ᶜ = 0 := by
    refine ae_all_iff.2 fun n => ?_
    have := P n
    obtain ⟨hm, hae⟩ := h14 _ (pos n)
    have s1 := Measure.ae_ae_of_ae_prod hm.ae_eq_mk
    have s2 := Measure.ae_ae_of_ae_prod hae
    filter_upwards [s1, s2] with a a1 a2
    refine ⟨⟨fun h => hm.mk _ (a, h), hm.measurable_mk.comp measurable_prodMk_left, a1⟩, ?_⟩
    filter_upwards [a2] with h hh
    exact ⟨hh.1, hh.2.1, hh.2.2.1⟩
  have fin : ∀ᵐ a ∂fwdLaw γ w, ∀ n k : ℕ,
      ∫⁻ h, mLim γ w (Ioi 0) (contacts a) h (Icc (1 / (k + 2)) (n + 1 - 1 / (k + 2))) ∂fieldR (n + 1) < ⊤ := by
    refine ae_all_iff.2 fun n => ae_all_iff.2 fun k => ?_
    have := P n
    have hk : (0 : ℝ) < 1 / (k + 2) := by positivity
    have hk2 : (1 : ℝ) / (k + 2) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos (by
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith)
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    obtain ⟨hm, hlt⟩ := n14_2_of hγ hw hw' (R := n + 1) (x := 1 / (k + 2)) (y := n + 1 - 1 / (k + 2)) hk
      (by linarith) (by linarith) (h14 _ (pos n)).1 ((h14 _ (pos n)).2.mono fun p hp => hp.1)
      (gap_law hγ.1 (pos n))
    rw [lintegral_prod _ hm] at hlt
    exact ae_lt_top' hm.lintegral_prod_right' hlt.ne
  filter_upwards [key, fin] with a ha hfin r R hr hrR
  set E := contacts a
  set n : ℕ := ⌈R⌉₊ with hn
  have hRn : R ≤ n + 1 := (Nat.le_ceil R).trans (by linarith)
  have hR : 0 < R := hr.trans_le hrR
  have ne : ((Ioo 0 r : Set ℝ)ᶜ).Nonempty := zero_nmem_Ioo r
  have loc : ∀ (h : HField) (m : Measure ℝ), IsCountLimit γ w (Ioi 0) E h m →
      mLim γ w (Ioo 0 r) E h = m.restrict (Ioo 0 r) := fun h m H =>
    (H.restrict' isOpen_Ioo Ioo_subset_Ioi_self).mLim_eq isOpen_Ioo ne
  have base : CountGood γ w (Ioo 0 r) E (n + 1) := by
    obtain ⟨hm, hae⟩ := ha n
    refine ⟨?_, ?_, fun K hK hKJ => ?_⟩
    · refine ((measurable_restrict_measure (s := Ioo 0 r) measurableSet_Ioo).comp_aemeasurable hm).congr ?_
      filter_upwards [hae] with h hh
      exact (loc h _ hh.1).symm
    · filter_upwards [hae] with h hh
      rw [loc h _ hh.1]
      refine ⟨hh.1.restrict' isOpen_Ioo Ioo_subset_Ioi_self, fun s => ?_, ?_⟩
      · exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hh.2.1 s).le) zero_le
      · exact le_antisymm ((Measure.restrict_apply_le _ _).trans hh.2.2.le) zero_le
    · rcases K.eq_empty_or_nonempty with rfl | hne
      · simp
      have h1 := (hKJ (hK.sInf_mem hne)).1
      have h2 := (hKJ (hK.sSup_mem hne)).2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) (lt_min h1 (show (0 : ℝ) < n + 1 - sSup K by linarith))
      have hk' : (1 : ℝ) / (k + 2) ≤ 1 / (k + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      have sub : K ⊆ Icc (1 / (k + 2)) (n + 1 - 1 / (k + 2)) := fun x hx => by
        have a1 := csInf_le hK.bddBelow hx
        have a2 := le_csSup hK.bddAbove hx
        have a3 := (hk'.trans_lt hk).trans_le (min_le_left _ _)
        have a4 := (hk'.trans_lt hk).trans_le (min_le_right _ _)
        constructor <;> linarith
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) (hfin n k)
      filter_upwards [hae] with h hh
      rw [loc h _ hh.1]
      exact (Measure.restrict_apply_le _ _).trans (measure_mono sub)
  have good := (lam_indep hγ hw' E hr (hrR.trans hRn) hrR base).1
  refine ⟨good, fun φ hφ h0 => ?_⟩
  have ex : ∀ᵐ h ∂fieldR R, ∃ m, IsCountLimit γ w (Ioi 0) E h m :=
    ae_limit_change hγ _ _ hR (pos n) ((ha n).2.mono fun h hh => ⟨_, hh.1⟩)
  unfold lam
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ex] with h ⟨m, hm⟩
  rw [loc h m hm, hm.mLim_eq isOpen_Ioi ⟨0, lt_irrefl (0 : ℝ)⟩, setLIntegral_eq_of_support_subset]
  intro x hx
  by_contra hc
  exact hx (h0 x hc)

end MoT.N14
