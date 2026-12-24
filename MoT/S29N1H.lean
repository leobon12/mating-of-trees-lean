import MoT.S29N1Def
import MoT.S13R1A

/-!
# Piece 29.N1, part H: the area of the disks is a Borel function of the forest
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S29N1

open MoT.For

variable {γ : ℝ}

theorem aff_conf {a : ℝ} (b : ℝ) (ha : 0 < a) : Conf (affChart a b) hWin hWin := by
  refine ⟨?_, fun z _ w _ e => ?_, fun z hz => ?_⟩
  · unfold affChart; fun_prop
  · have h1 : (a : ℂ) * z = a * w := add_right_cancel (b := (b : ℂ)) e
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 ha.ne') h1
  · have h1 : 0 < z.im := hz
    show 0 < (affChart a b z).im
    simpa [affChart] using mul_pos ha h1

theorem aff_onto {a : ℝ} (b : ℝ) (ha : 0 < a) : affChart a b '' points hWin = points hWin := by
  refine Subset.antisymm (aff_conf b ha).maps.image_subset fun z hz => ?_
  have hz' : 0 < z.im := hz
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  refine ⟨((a⁻¹ : ℝ) : ℂ) * (z - b), ?_, ?_⟩
  · show 0 < (((a⁻¹ : ℝ) : ℂ) * (z - b)).im
    simpa using mul_pos (inv_pos.2 ha) hz'
  · simp only [affChart, Complex.ofReal_inv]; rw [mul_inv_cancel_left₀ ha']; ring

theorem affArea_eq {h : HField} (H : AreaReadings γ h) : affArea γ h = qArea γ h univ := by
  unfold affArea
  have : (fun p : ℝ × ℝ => qArea γ (chg γ hWin (affChart (Real.exp p.1) p.2) h) univ) = fun _ => qArea γ h univ := funext fun p => by
    rw [S13R1.qArea_inter, univ_inter, H.chart hWin _ (aff_conf p.2 (Real.exp_pos _)) _ Subset.rfl hWin.isOpen.measurableSet, aff_onto _ (Real.exp_pos _),
      S13R1.qArea_inter _ univ, univ_inter]
  rw [this]; exact essSup_const' _

theorem affArea_le (h : HField) {a : ℝ} (b : ℝ) (ha : 0 < a) : affArea γ (chg γ hWin (affChart a b) h) ≤ affArea γ h := by
  refine essSup_le_of_ae_le _ ?_
  have h1 : ∀ᵐ p : ℝ × ℝ, qArea γ (chg γ hWin (affChart (Real.exp p.1) p.2) h) univ ≤ affArea γ h := ENNReal.ae_le_essSup _
  have h2 : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => (Real.log a + p.1, b + a * p.2)) := by
    have h3 : Measure.QuasiMeasurePreserving (fun q : ℝ => b + a * q) volume volume := by
      refine (measurePreserving_add_left volume b).quasiMeasurePreserving.comp (g := fun q => b + q) (f := fun q => a * q) ⟨measurable_const_mul a, ?_⟩
      rw [Real.map_volume_mul_left ha.ne']
      exact Measure.smul_absolutelyContinuous
    exact MeasureTheory.QuasiMeasurePreserving.prodMap (measurePreserving_add_left volume (Real.log a)).quasiMeasurePreserving h3
  filter_upwards [h2.ae h1] with p hp
  rw [chg_comp γ (aff_conf b ha) (aff_conf p.2 (Real.exp_pos _))]
  refine le_of_eq_of_le ?_ hp
  congr 3
  funext z
  simp only [affChart, Function.comp, Real.exp_add, Real.exp_log ha]; push_cast; ring

theorem affArea_same {h h' : HField} (H : SameRooted γ h h') : affArea γ h' = affArea γ h := by
  obtain ⟨a, b, ha, rfl⟩ := H
  refine le_antisymm (affArea_le h b ha) ?_
  have := affArea_le (γ := γ) (chg γ hWin (affChart a b) h) (-(b / a)) (inv_pos.2 ha)
  have e : affChart a b ∘ affChart a⁻¹ (-(b / a)) = id := by
    funext z
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
    simp only [affChart, Function.comp, id]; push_cast; field_simp; ring
  rwa [chg_comp γ (aff_conf b ha) (aff_conf _ (inv_pos.2 ha)), e, chg_id] at this

theorem affArea_eqv {h h' : HField} (H : Relation.EqvGen (SameRooted γ) h h') : affArea γ h = affArea γ h' := by
  induction H with
  | rel a b h => exact (affArea_same h).symm
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih1 ih2 => exact ih1.trans ih2

theorem measurable_affArea (γ : ℝ) : Measurable (affArea γ) := by
  have h0 : Measurable fun q : HField × (ℝ × ℝ) => chg γ hWin (affChart (Real.exp q.2.1) q.2.2) q.1 :=
    S05M6.measurable_chg_family γ (F := fun p : ℝ × ℝ => affChart (Real.exp p.1) p.2) (fun p => aff_conf p.2 (Real.exp_pos _)) fun z _ => by
      unfold affChart; fun_prop
  have hf : Measurable fun q : HField × (ℝ × ℝ) => qArea γ (chg γ hWin (affChart (Real.exp q.2.1) q.2.2) q.1) univ :=
    (Measure.measurable_coe MeasurableSet.univ).comp (((S03A2M.choice_borel γ).1 hWin).1.comp h0)
  refine measurable_of_Iic fun c => ?_
  have h2 := measurable_measure_prodMk_left (ν := (volume : Measure (ℝ × ℝ))) (measurableSet_lt (measurable_const (a := c)) hf)
  have : affArea γ ⁻¹' Iic c = {h | volume (Prod.mk h ⁻¹' {q : HField × (ℝ × ℝ) | c < qArea γ (chg γ hWin (affChart (Real.exp q.2.1) q.2.2) q.1) univ}) = 0} := by
    ext h
    have h3 : affArea γ h ≤ c ↔ ∀ᵐ p : ℝ × ℝ, qArea γ (chg γ hWin (affChart (Real.exp p.1) p.2) h) univ ≤ c :=
      ⟨fun h => (ENNReal.ae_le_essSup _).mono fun _ hs => hs.trans h, fun h => essSup_le_of_ae_le _ h⟩
    show affArea γ h ≤ c ↔ _
    rw [h3, ae_iff]
    simp only [not_le]; rfl
  rw [this]
  exact h2 (measurableSet_singleton 0)

theorem measurable_disk_area (γ : ℝ) : Measurable fun d : RDisk γ => affArea γ d.rep := by
  refine measurable_iff_comap_le.2 ?_ |>.mono le_rfl le_rfl
  rintro _ ⟨B, hB, rfl⟩
  show MeasurableSet (RDisk.mk γ ⁻¹' _)
  have : RDisk.mk γ ⁻¹' ((fun d : RDisk γ => affArea γ d.rep) ⁻¹' B) = affArea γ ⁻¹' B := by
    ext h
    have h1 : affArea γ (RDisk.mk γ h).rep = affArea γ h := affArea_eqv (Quot.eqvGen_exact (RDisk.mk_rep (RDisk.mk γ h)))
    show affArea γ (RDisk.mk γ h).rep ∈ B ↔ affArea γ h ∈ B
    rw [h1]
  rw [this]
  exact measurable_affArea γ hB

/-- **The area met by the contour is a Borel function of the forest.** -/
theorem measurable_discArea (s : Side) (u : ℝ≥0) : Measurable fun F : Forest γ s => discArea F u := by
  have hm : Measurable fun F : Forest γ s => Lev.markMeasure (Lev.jumps F.path) F.disk := by
    have h : Measurable (fun F : Forest γ s => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path)) :=
      measurable_iff_comap_le.2 le_rfl
    exact measurable_snd.comp (measurable_fst.comp h)
  have hf : Measurable fun p : ℝ≥0 × RDisk γ => if p.1 < u then affArea γ p.2.rep else 0 :=
    Measurable.ite (measurableSet_lt measurable_fst measurable_const) ((measurable_disk_area γ).comp measurable_snd) measurable_const
  have e : (fun F : Forest γ s => discArea F u) = fun F => ∫⁻ p, (if p.1 < u then affArea γ p.2.rep else 0) ∂Lev.markMeasure (Lev.jumps F.path) F.disk := by
    funext F
    unfold discArea Lev.markMeasure
    rw [lintegral_sum_measure]
    exact tsum_congr fun v => (lintegral_dirac' ((v : ℝ≥0), F.disk v) hf).symm
  rw [e]
  exact (Measure.measurable_lintegral hf).comp hm

end MoT.S29N1
