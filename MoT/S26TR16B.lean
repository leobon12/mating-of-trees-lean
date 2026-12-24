import MoT.S34J1DDef
import MoT.S29N1H
import MoT.Sk26Def

/-!
# 26.Tr16, part B: the area of the disks

`area_seed`: at perimeter `l` the area is `l²` times one variable of the seed. `exists_area_set`: an invariant Borel set of fields on which the total area is
the same in all charts of `(ℍ; ∞)`; so the area is a function of the rooted disk (`S29N1.affArea`). `area_of_rooted`: a law of fields with the rooted disks of
perimeter `l` has the area of `diskAt γ 2 l`, whatever the choice of the charts. `disk_area`: the area of a timed disk is the length of its interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR16

open MoT.Anc MoT.For MoT.Sfc MoT.Lev MoT.Sk26 MoT.S34J1

variable {γ : ℝ}

theorem measurable_area (γ : ℝ) : Measurable fun h : HField => qArea γ h univ := S04C1.measurable_area γ

theorem zero_loc (γ c : ℝ) : LocGFF hWin (maxZero γ c) := by
  refine (S03S2.half_rad γ (P := fieldSample hWin latH) (h := Prod.snd) measurable_snd.aemeasurable
    Measure.quasiMeasurePreserving_snd.absolutelyContinuous (X := fun p x => 0 + hat 2 c p.1 x) (fun x => ?_) ?_).1
  · exact measurable_const.add ((measurable_hat 2 _).comp (measurable_fst.prodMk measurable_const))
  · exact (Measure.quasiMeasurePreserving_fst.ae S03S2.good_ae).mono fun p hp => continuous_const.add (S03S2.cont_hat hp _ _)

theorem seed_ac (γ : ℝ) : diskSeed γ ≪ maxZero γ (wedgeDrift γ 2) := S04C3.norm_ac

/-- The fields of the seed are good for the area and have a positive perimeter. -/
theorem seed_good (hγ : γ ∈ Ioo 0 2) : ∀ᵐ h ∂diskSeed γ, Sk03.AreaGood γ h ∧ 0 < perimeter γ h := by
  refine (seed_ac γ).ae_le ?_
  filter_upwards [S05M4.ae_area hγ (zero_loc γ _), ((S04C1.tails hγ).2.1 _ (drift_pos hγ)).2.1] with h h1 hh
  exact ⟨h1, ENNReal.toReal_pos ((hh.2.2 .left).1.trans_le le_self_add).ne' (ENNReal.add_lt_top.2 ⟨(hh.2.2 _).2, (hh.2.2 _).2⟩).ne⟩

theorem measurable_size (γ l : ℝ) : Measurable (resize γ l) := (measurable_resize γ).comp measurable_prodMk_left

/-- **The area at perimeter `l`** is `l²` times the variable `area / perimeter²` of the seed. -/
theorem area_seed (hγ : γ ∈ Ioo 0 2) {l : ℝ} (hl : 0 < l) : (diskAt γ 2 l).map (fun g => qArea γ g univ) =
    ((diskSeed γ).map fun h => ENNReal.ofReal ((perimeter γ h)⁻¹ ^ 2) * qArea γ h univ).map fun x => ENNReal.ofReal (l ^ 2) * x := by
  have hp : Measurable (perimeter γ) := ((S04C1.measurable_bank γ _).add (S04C1.measurable_bank γ _)).ennreal_toReal
  have hW : Measurable fun h : HField => ENNReal.ofReal ((perimeter γ h)⁻¹ ^ 2) * qArea γ h univ :=
    (hp.inv.pow_const 2).ennreal_ofReal.mul (measurable_area γ)
  rw [diskAt_eq_resize, Measure.map_map (measurable_area γ) (measurable_size γ l), Measure.map_map (measurable_const_mul _) hW]
  refine Measure.map_congr ?_
  filter_upwards [seed_good hγ] with h ⟨h1, h2⟩
  show qArea γ (IGBlueprint.shift h _) univ = ENNReal.ofReal (l ^ 2) * (ENNReal.ofReal _ * _)
  rw [(S09D2.area_shift hγ h1 _ univ).2, ← mul_assoc (ENNReal.ofReal (l ^ 2)), ← ENNReal.ofReal_mul (sq_nonneg l)]
  congr 2
  have h3 : 0 < l / perimeter γ h := div_pos hl h2
  have h4 := hγ.1.ne'
  rw [show γ * ((γ / 2)⁻¹ * Real.log (l / perimeter γ h)) = Real.log (l / perimeter γ h) + Real.log (l / perimeter γ h) by field_simp; ring,
    Real.exp_add, Real.exp_log h3]
  field_simp

/-- The total area is the same in all charts of `(ℍ; ∞)`. -/
def AreaInv (γ : ℝ) (f : HField) : Prop := ∀ a b : ℝ, 0 < a → qArea γ (chg γ hWin (affChart a b) f) univ = qArea γ f univ

theorem areaInv_of_good (hγ : γ ∈ Ioo 0 2) {f : HField} (H : Sk03.AreaGood γ f) : AreaInv γ f := fun a b ha => by
  rw [S13R1.qArea_inter, univ_inter, (S03A4.area_chart hγ H (S29N1.aff_conf b ha)).2 _ Subset.rfl hWin.isOpen.measurableSet, S29N1.aff_onto b ha,
    S13R1.qArea_inter _ univ, univ_inter]

theorem AreaInv.move {f : HField} (H : AreaInv γ f) {a : ℝ} (b : ℝ) (ha : 0 < a) : AreaInv γ (chg γ hWin (affChart a b) f) := fun a' b' ha' => by
  rw [chg_aff_aff _ _ ha ha', H _ _ (mul_pos ha ha'), H _ _ ha]

theorem back {f : HField} {a : ℝ} (b : ℝ) (ha : 0 < a) : chg γ hWin (affChart a⁻¹ (-(b / a))) (chg γ hWin (affChart a b) f) = f := by
  rw [chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * -(b / a) + b = 0 by field_simp; ring, chg_aff_one]

theorem areaInv_iff {f : HField} {a : ℝ} (b : ℝ) (ha : 0 < a) : AreaInv γ (chg γ hWin (affChart a b) f) ↔ AreaInv γ f :=
  ⟨fun H => by have := H.move (-(b / a)) (inv_pos.2 ha); rwa [back b ha] at this, fun H => H.move b ha⟩

/-- **An invariant Borel set** on which the total area does not depend on the chart. -/
theorem exists_area_set {μ : Measure HField} [SFinite μ] (H : ∀ᵐ f ∂μ, AreaInv γ f) :
    ∃ A : Set HField, MeasurableSet A ∧ (∀ f ∈ A, AreaInv γ f) ∧ (∀ᵐ f ∂μ, f ∈ A) ∧
      ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A := by
  have hT : Measurable fun q : HField × ℝ × ℝ => chg γ hWin (affChart (Real.exp q.2.1) q.2.2) q.1 :=
    measurable_aff (Ω := ℝ × ℝ) γ (a := fun q => Real.exp q.1) (b := fun q => q.2) (by fun_prop) (by fun_prop) fun _ => Real.exp_pos _
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_inv (ν := (volume : Measure (ℝ × ℝ))) hT H fun f g => areaInv_iff _ (Real.exp_pos _)
  have a1 : ∀ a b : ℝ, 0 < a → ∀ f ∈ A, chg γ hWin (affChart a b) f ∈ A := fun a b ha => by
    refine h4 _ (fun g => (g.1 + Real.log a, a * g.2 + b)) ?_ fun f g => ?_
    · exact quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving (quasi_affine b ha)
    · show chg γ hWin (affChart (Real.exp g.1) g.2) (chg γ hWin (affChart a b) f) = chg γ hWin (affChart (Real.exp (g.1 + Real.log a)) (a * g.2 + b)) f
      rw [chg_aff_aff _ _ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm a]
  refine ⟨A, h1, h2, h3, fun a b ha f => ⟨fun h => ?_, a1 a b ha f⟩⟩
  have := a1 a⁻¹ (-(b / a)) (inv_pos.2 ha) _ h
  rwa [back b ha] at this

/-- On such a field the area of the rooted disk is the area of the field. -/
theorem disk_eq {f : HField} (H : AreaInv γ f) : S29N1.affArea γ (RDisk.mk γ f).rep = qArea γ f univ := by
  rw [S29N1.affArea_eqv (Quot.eqvGen_exact (RDisk.mk_rep (RDisk.mk γ f)))]
  unfold S29N1.affArea
  rw [show (fun p : ℝ × ℝ => qArea γ (chg γ hWin (affChart (Real.exp p.1) p.2) f) univ) = fun _ => qArea γ f univ from
    funext fun p => H _ _ (Real.exp_pos _)]
  exact essSup_const' _

/-- **The area is a function of the rooted disk**: fields with the rooted disks of perimeter `l`, in any charts, have the area of `diskAt γ 2 l`. -/
theorem area_of_rooted (hγ : γ ∈ Ioo 0 2) {l : ℝ} {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → HField}
    (hF : Measurable F) (e : μ.map (fun x => RDisk.mk γ (F x)) = rootedAt γ l) :
    μ.map (fun x => qArea γ (F x) univ) = (diskAt γ 2 l).map fun g => qArea γ g univ := by
  have hP := GEN.isProb_diskSeed hγ
  have hD : ∀ᵐ f ∂diskAt γ 2 l, AreaInv γ f := by
    rw [diskAt_eq_resize]
    refine ae_map' (measurable_size γ l) ?_
    filter_upwards [seed_good hγ] with h hh using areaInv_of_good hγ (S09D2.area_shift hγ hh.1 _ univ).1
  have : SFinite (diskAt γ 2 l) := by rw [diskAt_eq_resize]; infer_instance
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_area_set hD
  have hmk := RDisk.measurable_mk γ
  let L : RDisk γ → Prop := Quot.lift (fun g => g ∈ A) (by
    rintro g _ ⟨a, b, ha, rfl⟩
    exact (propext (h4 a b ha g)).symm)
  have hL : MeasurableSet {d | L d} := show MeasurableSet (RDisk.mk γ ⁻¹' {d | L d}) from h1
  have h5 : ∀ᵐ d ∂rootedAt γ l, L d := (ae_map_iff hmk.aemeasurable hL).2 h3
  have h6 : ∀ᵐ x ∂μ, F x ∈ A := by
    rw [← e] at h5
    exact (ae_map_iff (hmk.comp hF).aemeasurable hL).1 h5
  have hm := S29N1.measurable_disk_area γ
  calc μ.map (fun x => qArea γ (F x) univ) = μ.map ((fun d : RDisk γ => S29N1.affArea γ d.rep) ∘ fun x => RDisk.mk γ (F x)) :=
        Measure.map_congr (h6.mono fun x hx => (disk_eq (h2 _ hx)).symm)
    _ = (rootedAt γ l).map fun d : RDisk γ => S29N1.affArea γ d.rep := by
        rw [← e]; exact (Measure.map_map hm (hmk.comp hF)).symm
    _ = (diskAt γ 2 l).map ((fun d : RDisk γ => S29N1.affArea γ d.rep) ∘ RDisk.mk γ) := by rw [rootedAt, Measure.map_map hm hmk]
    _ = _ := Measure.map_congr (h3.mono fun x hx => disk_eq (h2 _ hx))

/-- **The area of a timed disk is the length of its interval.** -/
theorem disk_area {h : PlaneField} {η : Contour} {a b : ℝ≥0} {q : TDisk} (H : IsTimedDisk γ h η a b q) :
    qArea γ q.1 univ = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have hab : a ≤ b := by exact_mod_cast H.lt.le
  have h1 := H.occ _ Subset.rfl hWin.isOpen.measurableSet
  rw [S13R1.qArea_inter, univ_inter, ← h1]
  have h2 : {u : ℝ≥0 | (u : ℝ) ≤ (b : ℝ) - a} = Iic (b - a) := by
    ext u
    rw [mem_ofPred_eq, ← NNReal.coe_sub hab, NNReal.coe_le_coe, mem_Iic]
  rw [← S04C0.leb_Iic, ← h2]
  refine le_antisymm (measure_mono fun u hu => hu.1) ?_
  refine (measure_mono (t := {u : ℝ≥0 | (u : ℝ) ≤ (b : ℝ) - a ∧ q.2 u ∈ pt '' points hWin} ∪ {u : ℝ≥0 | (u : ℝ) ≤ (b : ℝ) - a ∧ q.2 u ∉ half})
    fun u hu => ?_).trans ((measure_union_le _ _).trans (by rw [H.bdry, add_zero]))
  by_cases h3 : q.2 u ∈ half
  · exact Or.inl ⟨hu, h3⟩
  · exact Or.inr ⟨hu, h3⟩

end MoT.S26TR16
