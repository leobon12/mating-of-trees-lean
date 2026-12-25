import MoT.S23ZA
import MoT.S23ZB
import MoT.S23ZC
import MoT.S23ZD
import QuantumZipper.Proofs.LQG.LogSingGood
import QuantumZipper.Proofs.LQG.WedgeCRegCirc
import QuantumZipper.Proofs.LQG.WedgeMeasurable

/-!
# The canonical wedge of the zipper library and the thick wedge field on one space

On `base` (two Brownian motions and a free field pinned on the unit semicircle) stand: the reference wedge `refW` of the zipper library, its
canonical description `canW`, and the distributions `rawF` and `canF`. Almost surely `refW` has the distribution `rawF` (`ae_ref`), and `canW` has
on every nonnegative test, raw and regularized, the value of `canF` (`ae_dict`). `canW` is a quantum wedge (`wedge_canW`), and `rawF` has the
law of the last-zero chart (`rawF_law`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar H FieldSample evalReg avgReg radius IsRegularWith radius_pos H_subset_Hbar foldedCircle
  wedgeField lateralPart radAvgReg wedgePath canonical scaleParam Qc IsFreeGFFModConstH IsWedgeProcess IsLQGGood
  IsQuantumWedge fieldLawFull pathOf)
open MoT.S03F1 (kerH IsFree IsMean pinKer semi continuous_cis measurable_eval)
open MoT.S03F3 (semiAt)
open QuantumZipper.RegClosure (tendsto_radius_nhdsGT)
open MoT.S10 (smp dens smp_free)
open MoT.Anc (Lat)
open MoT.S04L4 (Tme fieldOf measurable_fieldOf radF radZ dil lz recL)
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-! ## Independence on a product, without measurability -/

section Indep

variable {A B S T : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace S] [MeasurableSpace T] {μ : Measure A} {ν : Measure B}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem prod_fst (s : Set A) : (μ.prod ν) (Prod.fst ⁻¹' s) = μ s := by
  have h : (Prod.fst ⁻¹' s : Set (A × B)) = s ×ˢ univ := by ext p; simp
  rw [h, Measure.prod_prod, measure_univ, mul_one]

theorem prod_snd (t : Set B) : (μ.prod ν) (Prod.snd ⁻¹' t) = ν t := by
  have h : (Prod.snd ⁻¹' t : Set (A × B)) = univ ×ˢ t := by ext p; simp
  rw [h, Measure.prod_prod, measure_univ, one_mul]

theorem indep_prod (f : A → S) (g : B → T) : IndepFun (fun p : A × B => f p.1) (fun p : A × B => g p.2) (μ.prod ν) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t _ _ => ?_
  have h1 : (μ.prod ν) ((fun p : A × B => f p.1) ⁻¹' s) = μ (f ⁻¹' s) := prod_fst (f ⁻¹' s)
  have h2 : (μ.prod ν) ((fun p : A × B => g p.2) ⁻¹' t) = ν (g ⁻¹' t) := prod_snd (g ⁻¹' t)
  rw [h1, h2]
  exact Measure.prod_prod (f ⁻¹' s) (g ⁻¹' t)

theorem indep_fst {f : A → S} {g : A → T} (h : IndepFun f g μ) :
    IndepFun (fun p : A × B => f p.1) (fun p : A × B => g p.1) (μ.prod ν) := by
  refine indepFun_iff_measure_inter_preimage_eq_mul.2 fun s t hs ht => ?_
  have h1 : (μ.prod ν) ((fun p : A × B => f p.1) ⁻¹' s) = μ (f ⁻¹' s) := prod_fst (f ⁻¹' s)
  have h2 : (μ.prod ν) ((fun p : A × B => g p.1) ⁻¹' t) = μ (g ⁻¹' t) := prod_fst (g ⁻¹' t)
  rw [h1, h2, ← indepFun_iff_measure_inter_preimage_eq_mul.1 h s t hs ht]
  exact prod_fst (f ⁻¹' s ∩ g ⁻¹' t)

end Indep

/-- A free field read through a measure preserving map. -/
theorem isFree_mp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {G : Ω → HField} (hG : IsFree hWin kerH P G) (hm : Measurable G) {f : Ω' → Ω} (hf : MeasurePreserving f P' P) :
    IsFree hWin kerH P' fun ω => G (f ω) := by
  refine ⟨inferInstance, (hm.comp hf.measurable).aemeasurable, fun φ hφ => ?_⟩
  have h1 : Measurable fun ω => cis (G ω φ) := continuous_cis.measurable.comp ((measurable_eval φ).comp hm)
  have h := integral_map (μ := P') hf.measurable.aemeasurable (f := fun ω => cis (G ω φ)) h1.aestronglyMeasurable
  rw [hf.map_eq] at h
  exact h.symm.trans (hG.char φ hφ)

/-! ## Two complements on `Fits` -/

theorem ae_fits {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField} (hG : IsFree hWin kerH P G) (hm : Measurable G) :
    ∀ᵐ ω ∂P, ∃ F, Fits (smp (G ω)) F (G ω) := by
  filter_upwards [ae_all hG hm] with ω hω
  obtain ⟨F, h1, h2, h3⟩ := hω
  exact ⟨F, h1, fun φ => by rw [← h3 φ]; exact lim_test h1 h2 φ⟩

/-- The relation holds with every witness of the regularity. -/
theorem Fits.witness {x : FieldSample} {F F' : ℂ × ℝ → ℝ} {T : HField} (h : Fits x F T) (h' : IsRegularWith x F') : Fits x F' T := by
  refine ⟨h', fun φ => (h.2 φ).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  by_cases hu : u ∈ H
  · have e : F (u, s) = F' (u, s) :=
      (h.1.evalReg_fc_of_mem (H_subset_Hbar hu) hs).symm.trans (h'.evalReg_fc_of_mem (H_subset_Hbar hu) hs)
    show F (u, s) * φ u = F' (u, s) * φ u
    rw [e]
  · have e : φ u = 0 := image_eq_zero_of_notMem_tsupport fun hh => hu (φ.tsupport_subset hh)
    show F (u, s) * φ u = F' (u, s) * φ u
    rw [e, mul_zero, mul_zero]

/-- The raw value of the dilated sample on a nonnegative test. -/
theorem Fits.raw_dilate {x : FieldSample} {F : ℂ × ℝ → ℝ} {T : HField} (h : Fits x F T) (γ : ℝ) {s : ℝ} (hs : 0 < s) (φ : HTest)
    (h0 : ∀ z, 0 ≤ φ z) : QuantumZipper.rescale x (Q γ) s (dens φ) = chg γ hWin (mulChart (s : ℂ)) T φ := by
  have hc : Conf (mulChart (s : ℂ)) hWin hWin := S03F3.conf_smul hs
  obtain ⟨ψ, hψ, -⟩ := Lib.N21_2Fin.exists_push hc.diff hc.inj hc.maps φ
  have hT : chg γ hWin (mulChart (s : ℂ)) T φ = T ψ + Q γ * Real.log s * ∫ z, φ z := by
    unfold chg
    rw [hψ.apply hc.diff hc.inj hc.maps (hc.corr_cont γ)]
    simp only [corr_mul γ hs]
    rw [integral_const_mul]
  have hs0 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have h1 : ∀ k, ∫ v, avgReg x k v ∂((dens φ).map fun z => (s : ℂ) * z) = ∫ y, F (y, radius k) * ψ y := fun k => by
    have e1 : ∫ v, avgReg x k v ∂((dens φ).map fun z => (s : ℂ) * z) = ∫ z, avgReg x k ((s : ℂ) * z) ∂(dens φ) :=
      (Homeomorph.mulLeft₀ (s : ℂ) hs0).measurableEmbedding.integral_map (g := avgReg x k)
    have e2 : ∫ z, avgReg x k ((s : ℂ) * z) ∂(dens φ) = ∫ z, avgReg x k ((s : ℂ) * z) * max (φ z) 0 :=
      QuantumZipper.D3Plus.integral_withDensity_ofReal_eq (g := fun z => avgReg x k ((s : ℂ) * z)) φ.continuous
    have e3 : ∫ y, avgReg x k y * ψ y = ∫ z, avgReg x k ((s : ℂ) * z) * φ z :=
      hψ.integral hc.diff hc.inj hc.maps fun y => avgReg x k y
    rw [e1, e2]
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun z => ?_)) (e3.symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
    · show avgReg x k ((s : ℂ) * z) * max (φ z) 0 = _
      rw [max_eq_left (h0 z)]
    · by_cases hy : y ∈ H
      · have h3 : avgReg x k y = F (y, radius k) := (h.1.2.1 k y (H_subset_Hbar hy)).limUnder_eq
        show avgReg x k y * ψ y = F (y, radius k) * ψ y
        rw [h3]
      · have e : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hh => hy (ψ.tsupport_subset hh)
        show avgReg x k y * ψ y = F (y, radius k) * ψ y
        rw [e, mul_zero, mul_zero]
  have h2 : Tendsto (fun k => ∫ v, avgReg x k v ∂((dens φ).map fun z => (s : ℂ) * z)) atTop (𝓝 (T ψ)) :=
    ((h.2 ψ).comp tendsto_radius_nhdsGT).congr fun k => (h1 k).symm
  have h3 : evalReg x ((dens φ).map fun z => (s : ℂ) * z) = T ψ := h2.limUnder_eq
  have h4 : ∫ z, Real.log ‖deriv (fun z : ℂ => (s : ℂ) * z) z‖ ∂(dens φ) = Real.log s * ∫ z, φ z := by
    have e : ∀ z : ℂ, Real.log ‖deriv (fun z : ℂ => (s : ℂ) * z) z‖ = Real.log s := fun z => by
      have : deriv (fun z : ℂ => (s : ℂ) * z) z = s := by simp
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    simp only [e]
    refine (QuantumZipper.D3Plus.integral_withDensity_ofReal_eq (g := fun _ => Real.log s) φ.continuous).trans ?_
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun z => by simp only [max_eq_left (h0 z)])
  show evalReg x ((dens φ).map fun z => (s : ℂ) * z) + Q γ * ∫ z, Real.log ‖deriv (fun z : ℂ => (s : ℂ) * z) z‖ ∂(dens φ) = _
  rw [h3, h4, hT, mul_assoc]

theorem rescale_zero (x : FieldSample) (q s : ℝ) : QuantumZipper.rescale x q s 0 = 0 := by
  show evalReg x ((0 : Measure ℂ).map fun z => (s : ℂ) * z) + q * ∫ z, Real.log ‖deriv (fun z : ℂ => (s : ℂ) * z) z‖ ∂(0 : Measure ℂ) = 0
  rw [Measure.map_zero, evalReg_zero, integral_zero_measure, mul_zero, add_zero]

/-! ## The space -/

/-- The free field pinned on the unit semicircle. -/
def pin : Measure HField := gaussField hWin (pinKer kerH semi)

instance : IsProbabilityMeasure pin := by unfold pin; infer_instance

theorem free_pin : IsFree hWin kerH pin id := (S03S2.free_pinned .half S03F1.semi_pin.1).2

/-- Two paths and a field. -/
abbrev Base : Type := (HalfPath × HalfPath) × HField

def base : Measure Base := (wiener.prod wiener).prod pin

instance : IsProbabilityMeasure base := by unfold base; infer_instance

/-- The field less its radial part. -/
def latWith (R : HField → C(ℝ, ℝ)) (k : HField) : HField := k + regular hWin fun z => -(R k (Real.log ‖z‖))

theorem exists_rad : ∃ R : HField → C(ℝ, ℝ), Measurable R ∧ AEMeasurable (latWith R) pin ∧ pin.map (latWith R) = gaussField hWin latH ∧
    ∀ x, IsMean kerH pin id (semiAt x) fun k => R k x := by
  obtain ⟨R, mR, h⟩ := S03F3.radial_half
  obtain ⟨⟨h1, h2⟩, h3⟩ := h (S03S2.free_pinned .half S03F1.semi_pin.1).1
  have : IsProbabilityMeasure (S03F3.radLaw 2) := (S03F3.radLaw_spec zero_le_two).1
  have e : latWith R = fun k => k - S03F3.radFld hWin (R k) := by
    funext k
    unfold latWith
    rw [S03S2.reg_neg (S03F3.radFld_loc.1 (R k))]
    exact (sub_eq_add_neg _ _).symm
  have h4 := congrArg (Measure.map Prod.snd) h2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable h1, Measure.map_snd_prod, measure_univ, one_smul] at h4
  refine ⟨R, mR, ?_, ?_, h3⟩
  · rw [e]; exact measurable_snd.comp_aemeasurable h1
  · rw [e]; exact h4

/-- The radial path of the pinned field. -/
def latR : HField → C(ℝ, ℝ) := exists_rad.choose

theorem latR_spec : Measurable latR ∧ AEMeasurable (latWith latR) pin ∧ pin.map (latWith latR) = gaussField hWin latH ∧
    ∀ x, IsMean kerH pin id (semiAt x) fun k => latR k x := exists_rad.choose_spec

/-- The radial path of the wedge, read along `log |z|`. -/
def pth (d : ℝ) (p : HalfPath × HalfPath) : C(ℝ, ℝ) := glue d (p.1, after (dr d p.2))

theorem measurable_pth (d : ℝ) : Measurable (pth d) :=
  (measurable_glue d).comp (measurable_fst.prodMk ((measurable_after.comp (measurable_dr d)).comp measurable_snd))

/-- The radial process of the reference wedge. -/
def refA (γ α : ℝ) (t : ℝ) (q : Base) : ℝ := wedgePath α (Qc γ) (fun s => q.1.1 s) (fun s => q.1.2 s) t

/-- The reference wedge before the choice of the scale. -/
def refW (γ α : ℝ) (q : Base) : FieldSample := wedgeField (lateralPart (smp q.2)) (fun t => refA γ α t q) (Qc γ)

/-- Its scale. -/
def refS (γ α : ℝ) (q : Base) : ℝ := scaleParam γ (refW γ α q)

/-- The canonical wedge. -/
def canW (γ α : ℝ) (q : Base) : FieldSample := canonical γ (refW γ α q)

/-- The distribution of the reference wedge. -/
def rawF (γ α : ℝ) (q : Base) : HField := radField γ (pth (Qc γ - α) q.1) (latWith latR q.2)

/-- The distribution of the canonical wedge. -/
def canF (γ α : ℝ) (q : Base) : HField := chg γ hWin (mulChart (refS γ α q : ℂ)) (rawF γ α q)

theorem free_base : IsFree hWin kerH base fun q => q.2 :=
  isFree_mp free_pin measurable_id (measurePreserving_snd (μ := wiener.prod wiener) (ν := pin))

theorem smp_base : IsFreeGFFModConstH (fun q : Base => smp q.2) base := smp_free free_base measurable_snd

theorem refA_process (γ α : ℝ) : IsWedgeProcess α (Qc γ) (refA γ α) base := by
  have h0 : MeasurePreserving (fun q : Base => q.1) base (wiener.prod wiener) := measurePreserving_fst
  have h1 : MeasurePreserving (fun q : Base => q.1.1) base wiener := measurePreserving_fst.comp h0
  have h2 : MeasurePreserving (fun q : Base => q.1.2) base wiener := measurePreserving_snd.comp h0
  refine ⟨fun t q => q.1.1 t, fun t q => q.1.2 t, S04L2.isBrownianReal_comp isWiener_wiener h1,
    S04L2.isBrownianReal_comp isWiener_wiener h2, ?_, fun q t => rfl⟩
  exact indep_fst (indep_prod (μ := wiener) (ν := wiener) (fun w : HalfPath => (fun t => w t : ℝ≥0 → ℝ))
    fun w : HalfPath => (fun t => w t : ℝ≥0 → ℝ))

theorem indep_base (γ α : ℝ) : IndepFun (fun q : Base => smp q.2) (fun q t => refA γ α t q) base :=
  (indep_prod (μ := wiener.prod wiener) (ν := pin)
    (fun p : HalfPath × HalfPath => fun t => wedgePath α (Qc γ) (fun s => p.1 s) (fun s => p.2 s) t) fun k : HField => smp k).symm

variable {γ α : ℝ}

theorem ae_good (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Qc γ) : ∀ᵐ q ∂base, IsLQGGood γ (refW γ α q) :=
  QuantumZipper.LogSingGood.wedgeRefGoodAS_holds hγ hγ2 hα Base _ base _ _ inferInstance smp_base (refA_process γ α) (indep_base γ α)

theorem ae_scale (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Qc γ) : ∀ᵐ q ∂base, 0 < refS γ α q := by
  have h := QuantumZipper.WedgeCan4.ae_wedge_canonical_spec_of_inputs (QuantumZipper.WedgeFinZero.wedgeFiniteNearZero_holds hγ hγ2 hα)
    (QuantumZipper.WedgeInf.wedgeInfiniteTotal hγ hγ2 hα) hγ hγ2 hα smp_base (refA_process γ α) (indep_base γ α)
  exact h.mono fun q hq => hq.1

/-- The facts on the pinned field alone. -/
theorem ae_pin : ∀ᵐ k ∂pin, ∃ F, Fits (smp k) F k ∧ QuantumZipper.WedgeTK.GoodRad (smp k) F ∧ ∀ t, F (0, Real.exp t) = latR k t := by
  obtain ⟨G, hG⟩ := QuantumZipper.WedgeTK.exists_isRegVersion (smp_free free_pin measurable_id)
  filter_upwards [ae_fits free_pin measurable_id, hG.ae_good, rad_all free_pin measurable_id latR_spec.2.2.2] with k h1 h2 h3
  obtain ⟨F, hF⟩ := h1
  exact ⟨G k, hF.witness h2.1, h2, fun t => (h2.radAvgReg_eq (Real.exp_pos t)).symm.trans (h3 t)⟩

/-- The radial function added to the pinned field in `rawF`. -/
def rr (γ α : ℝ) (q : Base) : C(ℝ, ℝ) := ⟨fun t => pth (Qc γ - α) q.1 t - latR q.2 t - Q γ * t, by fun_prop⟩

theorem rawF_eq (γ α : ℝ) (q : Base) : rawF γ α q = q.2 + regular hWin fun z => rr γ α q (Real.log ‖z‖) := by
  obtain ⟨r, hr0⟩ : ∃ r : C(ℝ, ℝ), ∀ t, r t = pth (Qc γ - α) q.1 t - Q γ * t :=
    ⟨⟨fun t => pth (Qc γ - α) q.1 t - Q γ * t, by fun_prop⟩, fun _ => rfl⟩
  have l1 : LocallyIntegrableOn (fun z : ℂ => -(latR q.2 (Real.log ‖z‖))) (points hWin) := S03F3.radFld_loc.1 (-latR q.2)
  have l2 : LocallyIntegrableOn (fun z : ℂ => r (Real.log ‖z‖)) (points hWin) := S03F3.radFld_loc.1 r
  have e1 : (fun z : ℂ => rr γ α q (Real.log ‖z‖)) = fun z => -(latR q.2 (Real.log ‖z‖)) + r (Real.log ‖z‖) := funext fun z => by
    rw [hr0]
    show pth (Qc γ - α) q.1 _ - latR q.2 _ - Q γ * _ = _
    ring
  have e2 : (fun z : ℂ => pth (Qc γ - α) q.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) = fun z => r (Real.log ‖z‖) :=
    funext fun z => (hr0 _).symm
  unfold rawF radField latWith
  rw [e1, S03S2.reg_add l1 l2, e2, add_assoc]

/-- **The reference wedge has the distribution `rawF`.** -/
theorem ae_ref (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Qc γ) : ∀ᵐ q ∂base, ∃ F, Fits (refW γ α q) F (rawF γ α q) := by
  have h1 : ∀ᵐ q ∂base, ∃ F, Fits (smp q.2) F q.2 ∧ QuantumZipper.WedgeTK.GoodRad (smp q.2) F ∧ ∀ t, F (0, Real.exp t) = latR q.2 t :=
    Measure.quasiMeasurePreserving_snd.ae ae_pin
  have h2 : ∀ᵐ q ∂base, ∀ x, wedgePath α (Qc γ) q.1.1 q.1.2 (-x) = pth (Qc γ - α) q.1 x :=
    Measure.quasiMeasurePreserving_fst.ae (ae_wedge α (Qc γ))
  filter_upwards [h1, h2, ae_good hγ hγ2 hα] with q a b c
  obtain ⟨F, hF, hG, hr⟩ := a
  obtain ⟨Fw, hw⟩ := c.1
  have hA : Continuous fun t => refA γ α t q := by
    have e : (fun t => refA γ α t q) = fun t => pth (Qc γ - α) q.1 (-t) := by
      funext t
      rw [← b (-t), neg_neg]; rfl
    rw [e]; exact (pth (Qc γ - α) q.1).continuous.comp continuous_neg
  rw [rawF_eq]
  refine ⟨Fw, hF.wedge hG hA (Qc γ) hw (rr γ α q) fun t => ?_⟩
  show pth (Qc γ - α) q.1 t - latR q.2 t - Q γ * t = _
  rw [hr t, show refA γ α (-t) q = pth (Qc γ - α) q.1 t from b t]
  show _ - _ - Qc γ * t = _
  ring

/-- **The canonical wedge and its distribution on all nonnegative tests at once**, raw and regularized. -/
theorem ae_dict (hγ : 0 < γ) (hγ2 : γ < 2) (hα : α < Qc γ) : ∀ᵐ q ∂base,
    (∀ φ : HTest, (∀ z, 0 ≤ φ z) → canW γ α q (dens φ) = canF γ α q φ ∧ evalReg (canW γ α q) (dens φ) = canF γ α q φ) ∧
      canW γ α q 0 = 0 := by
  filter_upwards [ae_ref hγ hγ2 hα, ae_scale hγ hγ2 hα] with q h1 h2
  obtain ⟨F, hF⟩ := h1
  exact ⟨fun φ h0 => ⟨hF.raw_dilate γ h2 φ h0, (hF.dilate γ h2).eval φ h0⟩, rescale_zero _ _ _⟩

/-- **The canonical wedge of the model is a quantum wedge.** -/
theorem wedge_canW (hα : α < Qc γ) : IsQuantumWedge γ α (canW γ α) base :=
  ⟨hα, Base, inferInstance, base, fun q => smp q.2, refA γ α, inferInstance, smp_base, refA_process γ α, indep_base γ α, rfl⟩

/-! ## The law -/

theorem pth_law (hα : α < Qc γ) : (wiener.prod wiener).map (pth (Qc γ - α)) = radZ 2 (Qc γ - α) := by
  have h := (S04L4.mp_two _ _).comp (S04L4.mp_hz 2 (Qc γ - α))
  have e : (fun b => Anc.toR (Anc.lastZero 2 (Qc γ - α) b)) =ᵐ[twoSided] (S04L4.two ∘ S04L4.hz 2 (Qc γ - α)) := by
    filter_upwards [S04B1.ae_zero 2 (Qc γ - α)] with b hb
    rw [S04L4.lastZero_eq hb]; exact S04L4.toR_coe _
  refine (wedge_path_law hα).trans ((Measure.map_congr e).trans ?_)
  exact h.map_eq

theorem rawF_law (hα : α < Qc γ) : AEMeasurable (rawF γ α) base ∧
    base.map (rawF γ α) = ((radZ 2 (Qc γ - α)).prod (gaussField hWin latH)).map (fieldOf γ) := by
  obtain ⟨-, m1, h1, -⟩ := latR_spec
  have hT : ∀ᵐ p ∂wiener.prod wiener, Tme (pth (Qc γ - α) p) := by
    have h := S04L4.ae_tme_Z 2 (Qc γ - α)
    rw [← pth_law hα] at h
    exact ae_of_ae_map (measurable_pth _).aemeasurable h
  have m2 : Measurable fun q : Base => (pth (Qc γ - α) q.1, m1.mk _ q.2) :=
    ((measurable_pth _).comp measurable_fst).prodMk (m1.measurable_mk.comp measurable_snd)
  have h2 : base.map (fun q : Base => (pth (Qc γ - α) q.1, m1.mk _ q.2)) = (radZ 2 (Qc γ - α)).prod (gaussField hWin latH) := by
    have h3 := Measure.map_prod_map (wiener.prod wiener) pin (measurable_pth (Qc γ - α)) m1.measurable_mk
    rw [pth_law hα, ← Measure.map_congr m1.ae_eq_mk, h1] at h3
    exact h3.symm
  have e : rawF γ α =ᵐ[base] fun q => fieldOf γ (pth (Qc γ - α) q.1, m1.mk _ q.2) := by
    have e1 : ∀ᵐ q ∂base, Tme (pth (Qc γ - α) q.1) := Measure.quasiMeasurePreserving_fst.ae hT
    have e2 : ∀ᵐ q ∂base, latWith latR q.2 = m1.mk _ q.2 := Measure.quasiMeasurePreserving_snd.ae m1.ae_eq_mk
    filter_upwards [e1, e2] with q a b
    unfold rawF S04L4.fieldOf
    rw [b]
    exact (ite_eq_left a).symm
  refine ⟨((measurable_fieldOf γ).comp m2).aemeasurable.congr e.symm, ?_⟩
  rw [Measure.map_congr e, ← h2, Measure.map_map (measurable_fieldOf γ) m2]
  rfl

theorem drift_four {γ : ℝ} (hγ : 0 < γ) : wedgeDrift γ 4 = Qc γ - (γ - 2 / γ) := by
  show (4 - γ ^ 2 / 2) / γ = 2 / γ + γ / 2 - (γ - 2 / γ)
  field_simp
  ring

end MoT.S23Z
