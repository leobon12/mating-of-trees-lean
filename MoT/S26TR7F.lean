import MoT.S26TR7E
import MoT.S26DA
import MoT.Pf.S24_N11A
import MoT.S26BA

/-!
# 26.Tr7, part F: the field of the disk of a gap is a Borel function of its area

`Rcv Rec`: in its median chart the field is given back by `Rec` from its area. By 24.N11 (`field_of_area`) this is an event of full measure for all local free
fields, so it holds in the charts of all gaps (`charts_in`). The field of the timed disk is the field in the median chart. Result: `exists_rec`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR7

open MoT.Sfc MoT.Lev MoT.Sec25Comp MoT.Sk25 MoT.Sk26 MoT.S26DA IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe IsHalfArea IsBalanced)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {ψ : SphereMap} {κ : ℝ → Sph}

/-- The scale of the median chart, positive for every measure. -/
def scl (m : Measure ℂ) : ℝ := Real.exp (Real.log (medIm m))

theorem scl_pos (m : Measure ℂ) : 0 < scl m := Real.exp_pos _

/-- The field in its median chart. -/
def cen (γ : ℝ) (k : HField) : HField := chg γ hWin (chart (scl (qArea γ k)) (medRe (qArea γ k))) k

theorem measurable_cen (γ : ℝ) : Measurable (cen γ) := by
  obtain ⟨h1, h2⟩ := Pf.S24_N10.measurable_chart
  have hQ := S08K.area_meas γ hWin
  have h3 := S05M6.measurable_chg_family γ (U := hWin) (V := hWin) (F := fun p : ℝ × ℝ => chart (Real.exp p.1) p.2)
    (fun p => S26B.conf_chart p.2 (Real.exp_pos _)) fun z _ => by unfold chart; fun_prop
  have h4 : Measurable fun k : HField => (Real.log (medIm (qArea γ k)), medRe (qArea γ k)) :=
    (Real.measurable_log.comp (h2.comp hQ)).prodMk (h1.comp hQ)
  have h5 : Measurable fun k : HField => (k, (Real.log (medIm (qArea γ k)), medRe (qArea γ k))) := measurable_id.prodMk h4
  have h6 := h3.comp h5
  have e : cen γ = (fun q : HField × (ℝ × ℝ) => chg γ hWin (chart (Real.exp q.2.1) q.2.2) q.1) ∘
      fun k : HField => (k, (Real.log (medIm (qArea γ k)), medRe (qArea γ k))) := by
    funext k; simp only [cen, scl, Function.comp_apply]
  rw [e]; exact h6

/-- In the median chart `Rec` gives back the field from its area. -/
def Rcv (γ : ℝ) (Rec : Measure ℂ → HField) : Set HField := {k | Rec (qArea γ (cen γ k)) = cen γ k}

theorem confOnto_chart {a : ℝ} (t : ℝ) (ha : 0 < a) : ConfOnto (chart a t) hWin hWin := by
  refine ⟨(S26B.conf_chart t ha).diff, InvOn.bijOn (f' := chart a⁻¹ (-t / a)) ⟨fun z _ => (S26B.chart_inv t ha z).2, fun z _ => (S26B.chart_inv t ha z).1⟩
    (S26B.conf_chart t ha).maps (S26B.conf_chart _ (inv_pos.2 ha)).maps⟩

theorem exists_rcv (hγ : γ ∈ Ioo 0 2) : ∃ Rec : Measure ℂ → HField, Measurable Rec ∧ Full (Rcv γ Rec ∩ Fine γ) := by
  obtain ⟨Rec, hm, H⟩ := Pf.S24_N11A.field_of_area hγ (U := hWin) (Or.inl rfl)
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  refine ⟨Rec, hm, (measurableSet_eq_fun (hm.comp ((S08K.area_meas γ hWin).comp (measurable_cen γ))) (measurable_cen γ)).inter (meas_fine γ),
    fun μ hμ => ?_⟩
  filter_upwards [H μ (Or.inl hμ), ae_fine hγ hμ] with k h1 h2
  exact ⟨(h1 _ (confOnto_chart _ (scl_pos _))).2.2, h2⟩

/-- **A centred `Raw` is the timed disk of the interval**, with both ends at the root; its field is the field in the chart (`S26DA.Raw.timed` with this one more clause). -/
theorem timed_of {a b : ℝ≥0} (R : Raw γ h η a b ψ κ) (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h))
    (hη : Continuous η.η) (hm : IsHalfArea (qArea γ (chg γ hWin (localCoord ψ) h))) (hb : IsBalanced (qArea γ (chg γ hWin (localCoord ψ) h))) :
    ∃ q : TDisk, IsTimedDisk γ h η a b q ∧ q.2 (b - a) = pole ∧ (∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u = κ (a + u)) ∧ q.1 = chg γ hWin (localCoord ψ) h := by
  have hab : (a : ℝ) < b := R.lt
  have hle : a ≤ b := NNReal.coe_le_coe.1 hab.le
  have hI : ∀ u : ℝ≥0, (a : ℝ) + min (u : ℝ) (b - a) ∈ Icc (a : ℝ) b := fun u =>
    ⟨le_add_of_nonneg_right (le_min u.2 (sub_nonneg.2 hab.le)), by linarith [min_le_right (u : ℝ) (b - a)]⟩
  have hc : Continuous fun u : ℝ≥0 => κ ((a : ℝ) + min (u : ℝ) (b - a)) :=
    R.cont.comp_continuous (by fun_prop) hI
  let f : C(ℝ≥0, Sph) := ⟨_, hc⟩
  have hf : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → f u = κ (a + u) := fun u hu => by
    show κ ((a : ℝ) + min (u : ℝ) (b - a)) = _
    rw [min_eq_left hu]
  have hf' : ∀ u : ℝ≥0, (b : ℝ) - a ≤ u → f u = pole := fun u hu => by
    show κ ((a : ℝ) + min (u : ℝ) (b - a)) = _
    rw [min_eq_right hu, add_sub_cancel, R.right]
  have hin : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → (a + u : ℝ) ∈ Icc (a : ℝ) b := fun u hu => ⟨le_add_of_nonneg_right u.2, by linarith⟩
  have hend : f ((b : ℝ) - a).toNNReal = pole := hf' _ (Real.le_coe_toNNReal _)
  refine ⟨(chg γ hWin (localCoord ψ) h, f), ⟨hab, ⟨ψ, R.ext, rfl, fun u hu => ?_⟩, ?_, fun u hu => ?_, ?_, ?_, hm, hb, fun B hB hBm => ?_, ?_⟩,
    hf' _ (by rw [NNReal.coe_sub hle]), hf, rfl⟩
  · show ψ (f u) = _
    rw [hf u hu]; exact R.lift _ (hin u hu)
  · show f 0 = pole
    rw [hf 0 (by simpa using hab.le), NNReal.coe_zero, add_zero, R.left]
  · show f u = f _
    rw [hf' u hu, hend]
  · show f '' _ = _
    rw [← R.onto]
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hf u hu]; exact mem_image_of_mem κ (hin u hu)
    · rintro ⟨s, hs, rfl⟩
      have h0 : 0 ≤ s - a := sub_nonneg.2 hs.1
      refine ⟨⟨s - a, h0⟩, show s - a ≤ b - a from sub_le_sub_right hs.2 _, ?_⟩
      rw [hf ⟨s - a, h0⟩ (show s - a ≤ b - a from sub_le_sub_right hs.2 _)]
      show κ (a + (s - a)) = _
      rw [add_sub_cancel]
  · show f _ ∈ _
    rw [hend]; exact pole_front
  · rw [(R.area hγ hg hη).2 B hB hBm]
    refine leb_eq a b (hη.measurable (R.meas hB hBm)) fun u => and_congr_right fun hu => ?_
    show f u ∈ _ ↔ _
    rw [hf u hu]; exact R.mem_iff hB (hin u hu)
  · rw [← R.null hη]
    refine leb_eq a b (hη.measurable (R.ext.1.2.1.1.preimage OnePoint.continuous_coe).measurableSet.compl) fun u => and_congr_right fun hu => ?_
    show f u ∉ half ↔ _
    rw [hf u hu]; exact not_congr (R.half_iff (hin u hu))

/-- **The median chart**, with the field in it (`S26DA.Raw.centre` with this one more clause). -/
theorem centre_of {a b : ℝ} (R : Raw γ h η a b ψ κ) (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h))
    (hη : Continuous η.η) (hm : IsHalfArea (qArea γ (chg γ hWin (localCoord ψ) h))) :
    ∃ ψ' κ', Raw γ h η a b ψ' κ' ∧ IsHalfArea (qArea γ (chg γ hWin (localCoord ψ') h)) ∧
      IsBalanced (qArea γ (chg γ hWin (localCoord ψ') h)) ∧ chg γ hWin (localCoord ψ') h = cen γ (chg γ hWin (localCoord ψ) h) := by
  set m := qArea γ (chg γ hWin (localCoord ψ) h) with hmd
  obtain ⟨h1, h2, -⟩ := Pf.S24_N10.existsUnique_chart m hm
  set r := (medIm m)⁻¹ with hr
  set t := -(medRe m) / medIm m with ht
  have hr0 : 0 < r := inv_pos.2 h1
  have R' := R.aff t hr0
  have hc := S26B.conf_chart (-t / r) (inv_pos.2 hr0)
  have e1 : chg γ hWin (localCoord (ψ ∘ atInfinity (chart r⁻¹ (-t / r)))) h = chg γ hWin (chart r⁻¹ (-t / r)) (chg γ hWin (localCoord ψ) h) := by
    rw [← S03S2.chg_rest γ R.conf le_top, chg_comp γ R.conf hc, S03S2.chg_rest γ (R.conf.comp hc) le_top]
    rfl
  have e2 : qArea γ (chg γ hWin (localCoord (ψ ∘ atInfinity (chart r⁻¹ (-t / r)))) h) = m.map (chart r t) := by
    rw [e1, S26B.area_aff hγ (R.area hγ hg hη).1 (-t / r) (inv_pos.2 hr0), inv_inv]
    congr 2
    field_simp
  refine ⟨_, _, R', ?_, ?_, ?_⟩
  · rw [e2]; exact Pf.S24_N10.isHalfArea_map hm hr0
  · rw [e2]; exact h2
  · rw [e1]
    have e3 : r⁻¹ = scl m := by rw [hr, inv_inv, scl, Real.exp_log h1]
    have e4 : -t / r = medRe m := by rw [ht, hr]; field_simp
    rw [e3, e4]; rfl

/-- **The timed disks with their fields.** One Borel map gives the field of the timed disk of every gap from the area. -/
theorem exists_rec (hγ : γ ∈ Ioo (√2) 2) : ∃ Rec : Measure ℂ → HField, Measurable Rec ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
          ∃ q, IsTimedDisk γ (h x) η a b q ∧ q.2 (b - a) = pole ∧ DiskCurve (b - a) 0 (b - a) q.curve ∧ Rec (qArea γ q.1) = q.1 := by
  obtain ⟨Rec, hRec, hA⟩ := exists_rcv (γ := γ) ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  refine ⟨Rec, hRec, fun {Ω} _ P h ξ hC => ?_⟩
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [gap_fill hγ P h ξ hC 0, charts_in hγ hA P h ξ hC 0, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0,
    S25FL3.flat_area hγ P h ξ hC 0, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC, Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC,
    ae_of_ae_map hC.field.1 (hC.field.2.symm ▸ S25FL3.good_cone hγ' (4 - γ ^ 2))]
    with x hgap hfine hbeads hF4 hF3 hclock harea hgood
  intro η a b hab
  have hη : Continuous η.η := hclock.2.1.1
  have h0 : η.η 0 = 0 := hclock.2.2.2.2.1
  obtain ⟨hμ, hfacts, hmul, -⟩ := harea
  have hab' : IsGap (ancFree (incrZ (lengthPair γ (h x) η) 0)) a b := by rw [ancFree_incr]; exact hab
  obtain ⟨D, p₀, F₀, o, e, β₀, hb₀, V₀, hV₀, ha₀, hb₀'⟩ := hgap a b hab'
  obtain ⟨p, F, β, V, χ, hb, hV, e1, e2, hχ, hf⟩ := hfine D p₀ F₀ o e β₀ hb₀ V₀ hV₀
  rw [← e1] at ha₀
  rw [← e2] at hb₀'
  obtain ⟨-, -, hs, -, -, -, hall⟩ := hbeads.2.2 D p F o e β hb
  obtain ⟨hB, s, φ, u, hw, hr⟩ := hall V hV
  obtain ⟨-, -, -, -, -, hvis, hfr⟩ := hF4 D p F o e β hb V hV
  have hocc := ((hF3 D p F o e β hb).2 V hV).2.2
  have R := raw_of hfacts h0 hb hV hB hχ (root_eq hs hV hχ hw hr) hvis hfr hocc (ha₀ ▸ a.2)
  rw [← ha₀, ← hb₀'] at R
  obtain ⟨ψ, κ, R', hm, hbal, he⟩ := centre_of R hγ' hgood hη (fine_area hf.2 (R.finite hγ' hgood hη))
  obtain ⟨q, hq, hend, hval, hq1⟩ := timed_of R' hγ' hgood hη hm hbal
  refine ⟨q, hq, hend, R'.disk hη hμ hmul hval, ?_⟩
  rw [hq1, he]; exact hf.1

end MoT.S26TR7
