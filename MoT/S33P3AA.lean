import MoT.S33P1G
import MoT.S33P1N
import MoT.S34J1B
import MoT.S05M5C

/-!
# 33.P3a, part A: lengths of a bead as Borel functions of the surface, and the Borel list of the beads

`big T ν f x` is the essential supremum of `f` over all charts of `x`: it is Borel and exactly invariant, and it is `f x` if `f` does not depend on
the chart (`exists_bank`, `exists_perim`). With these lengths `S05M5.recd` lists the beads of a chain in a Borel way (`exists_list`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3A

open MoT.For MoT.Zip MoT.Sk33 MoT.S05M5

variable {γ : ℝ} {e : Side}

/-! ## The value over all charts -/

section Big

variable {X G : Type} [MeasurableSpace X] [MeasurableSpace G] {ν : Measure G} {T : X × G → X} {f : X → ℝ≥0∞}

def big (T : X × G → X) (ν : Measure G) (f : X → ℝ≥0∞) (x : X) : ℝ≥0∞ := essSup (fun g => f (T (x, g))) ν

omit [MeasurableSpace X] in
theorem big_le {x : X} {c : ℝ≥0∞} : big T ν f x ≤ c ↔ ∀ᵐ g ∂ν, f (T (x, g)) ≤ c :=
  ⟨fun h => (ENNReal.ae_le_essSup fun g => f (T (x, g))).mono fun _ hg => hg.trans h, fun h => essSup_le_of_ae_le c h⟩

theorem measurable_big [SFinite ν] (hT : Measurable T) (hf : Measurable f) : Measurable (big T ν f) := by
  refine measurable_of_Iic fun c => ?_
  have h1 : MeasurableSet {q : X × G | f (T q) ≤ c}ᶜ := (measurableSet_le (hf.comp hT) measurable_const).compl
  have h2 : big T ν f ⁻¹' Iic c = {x | ν (Prod.mk x ⁻¹' {q : X × G | f (T q) ≤ c}ᶜ) = 0} := by
    ext x
    exact big_le.trans ae_iff
  rw [h2]
  exact measurable_measure_prodMk_left h1 (measurableSet_singleton 0)

omit [MeasurableSpace X] in
theorem big_shift {S : X → X} {σ : G → G} (hσ : Measure.QuasiMeasurePreserving σ ν ν) (hS : ∀ x g, T (S x, g) = T (x, σ g)) (x : X) :
    big T ν f (S x) ≤ big T ν f x := by
  refine big_le.2 ?_
  filter_upwards [hσ.ae (big_le.1 (le_refl (big T ν f x)))] with g hg
  rw [hS]; exact hg

omit [MeasurableSpace X] in
theorem big_const [NeZero ν] {x : X} (h : ∀ g, f (T (x, g)) = f x) : big T ν f x = f x := by
  unfold big
  simp only [h]
  exact essSup_const _ (NeZero.ne ν)

end Big

/-- The affine charts with two parameters. -/
def aff2 (γ : ℝ) (q : HField × ℝ × ℝ) : HField := chg γ hWin (affChart (Real.exp q.2.1) q.2.2) q.1

theorem measurable_aff2 (γ : ℝ) : Measurable (aff2 γ) :=
  S34J1.measurable_aff (Ω := ℝ × ℝ) γ (a := fun q => Real.exp q.1) (b := fun q => q.2) (by fun_prop) (by fun_prop) fun _ => Real.exp_pos _

/-- The dilations. -/
def dil (γ : ℝ) (q : HField × ℝ) : HField := chg γ hWin (affChart (Real.exp q.2) 0) q.1

theorem measurable_dil (γ : ℝ) : Measurable (dil γ) :=
  S34J1.measurable_aff (Ω := ℝ) γ (a := fun q => Real.exp q) (b := fun _ => 0) (by fun_prop) (by fun_prop) fun _ => Real.exp_pos _

theorem aff_back {a : ℝ} (b : ℝ) (ha : 0 < a) (g : HField) : chg γ hWin (affChart a⁻¹ (-(b / a))) (chg γ hWin (affChart a b) g) = g := by
  rw [S34J1.chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * -(b / a) + b = 0 by field_simp; ring, S34J1.chg_aff_one]

theorem big_aff2 (f : HField → ℝ≥0∞) {a : ℝ} (b : ℝ) (ha : 0 < a) (g : HField) :
    big (aff2 γ) volume f (chg γ hWin (affChart a b) g) = big (aff2 γ) volume f g := by
  have h1 : ∀ {a : ℝ} (b : ℝ), 0 < a → ∀ g, big (aff2 γ) volume f (chg γ hWin (affChart a b) g) ≤ big (aff2 γ) volume f g := by
    intro a b ha g
    refine big_shift (S := chg γ hWin (affChart a b)) (σ := fun q => (q.1 + Real.log a, a * q.2 + b))
      (S34J1.quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving (S34J1.quasi_affine b ha)) (fun x q => ?_) g
    unfold aff2
    rw [S34J1.chg_aff_aff _ _ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm a]
  refine le_antisymm (h1 b ha g) ?_
  have h2 := h1 (-(b / a)) (inv_pos.2 ha) (chg γ hWin (affChart a b) g)
  rwa [aff_back b ha] at h2

theorem big_dil (f : HField → ℝ≥0∞) {a : ℝ} (ha : 0 < a) (g : HField) :
    big (dil γ) volume f (chg γ hWin (affChart a 0) g) = big (dil γ) volume f g := by
  have h1 : ∀ {a : ℝ}, 0 < a → ∀ g, big (dil γ) volume f (chg γ hWin (affChart a 0) g) ≤ big (dil γ) volume f g := by
    intro a ha g
    refine big_shift (S := chg γ hWin (affChart a 0)) (σ := fun q => q + Real.log a)
      (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving (fun x q => ?_) g
    unfold dil
    rw [S34J1.chg_aff_aff _ _ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm a, mul_zero, add_zero]
  refine le_antisymm (h1 ha g) ?_
  have h2 := h1 (inv_pos.2 ha) (chg γ hWin (affChart a 0) g)
  have h3 := aff_back (γ := γ) 0 ha g
  rw [zero_div, neg_zero] at h3
  rwa [h3] at h2

/-! ## Functions of the surface -/

/-- The length of a bank is a Borel function of the bead, right for all beads for which it does not depend on the chart. -/
theorem exists_bank (γ : ℝ) (s : Side) : ∃ L : Bead γ → ℝ≥0∞, Measurable L ∧
    ∀ g, (∀ a, 0 < a → bankTotal γ (chg γ hWin (affChart a 0) g) s = bankTotal γ g s) → L (Bead.of γ g) = bankTotal γ g s := by
  obtain ⟨L, h1, h2⟩ := S33P1.exists_lift (γ := γ) (measurable_big (ν := (volume : Measure ℝ)) (measurable_dil γ) (S33P1.measurable_bankTotal γ s))
    fun h a ha => big_dil _ ha h
  exact ⟨L, h1, fun g hg => (h2 g).trans (big_const fun x => hg _ (Real.exp_pos x))⟩

/-- The perimeter is a Borel function of the rooted disk, right for all disks for which it does not depend on the chart. -/
theorem exists_perim (γ : ℝ) : ∃ R : RDisk γ → ℝ≥0∞, Measurable R ∧
    ∀ g, (∀ a b, 0 < a → rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ) → R (RDisk.mk γ g) = rootLen γ g univ := by
  have hf : Measurable fun g => rootLen γ g univ := (Measure.measurable_coe MeasurableSet.univ).comp (S33P1.measurable_rootLen γ)
  have hm := measurable_big (ν := (volume : Measure (ℝ × ℝ))) (measurable_aff2 γ) hf
  refine ⟨Quot.lift (big (aff2 γ) volume fun g => rootLen γ g univ) ?_, fun B hB => hm hB, fun g hg => ?_⟩
  · rintro g _ ⟨a, b, ha, rfl⟩
    exact (big_aff2 _ b ha g).symm
  · exact big_const (T := aff2 γ) (ν := (volume : Measure (ℝ × ℝ))) (f := fun g => rootLen γ g univ) fun x => hg _ _ (Real.exp_pos x.1)

theorem exists_disk (γ : ℝ) : ∃ D : Bead γ → RDisk γ, Measurable D ∧ ∀ g, D (Bead.of γ g) = RDisk.mk γ g :=
  S33P1.exists_lift (RDisk.measurable_mk γ) fun h _ ha => S33P1.mk_dil h ha

/-! ## Good beads -/

theorem GoodBead.perim_chart {g : HField} (H : GoodBead γ g) (a b : ℝ) (ha : 0 < a) :
    rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ := by
  rw [H.chart a b ha, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

theorem GoodBead.bank_dil {g : HField} (H : GoodBead γ g) {a : ℝ} (ha : 0 < a) (H' : GoodBead γ (chg γ hWin (affChart a 0) g)) (s : Side) :
    bankTotal γ (chg γ hWin (affChart a 0) g) s = bankTotal γ g s := by
  rw [bankTotal_eq, bankTotal_eq, ← H'.whole, H.chart a 0 ha, H.whole, Measure.map_apply (by fun_prop) (S33P1.measurable_ray s)]
  congr 1
  ext x
  simp only [Side.ray, mem_preimage, mem_ofPred_eq, sub_zero, ← mul_div_assoc]
  exact div_pos_iff_of_pos_right ha

theorem GoodBead.bank_le {g : HField} (H : GoodBead γ g) (s : Side) : bankTotal γ g s ≤ ENNReal.ofReal (perim γ g) := by
  have h0 : rootLen γ g univ ≤ bankTotal γ g .left + bankTotal γ g .right := by
    have h1 : (univ : Set ℝ) ⊆ (Side.left.ray ∪ Side.right.ray) ∪ {0} := fun x _ => by
      rcases lt_trichotomy x 0 with h | h | h
      · exact .inl (.inl (by simpa [Side.ray, Side.sign] using h))
      · exact .inr h
      · exact .inl (.inr (by simpa [Side.ray, Side.sign] using h))
    refine (measure_mono h1).trans ((measure_union_le _ _).trans ?_)
    rw [H.diffuse.1 0, add_zero, bankTotal_eq, bankTotal_eq, H.whole]
    exact measure_union_le _ _
  have h2 : rootLen γ g univ ≠ ⊤ := (h0.trans_lt (ENNReal.add_lt_top.2 ⟨(H.banks _).2, (H.banks _).2⟩)).ne
  rw [perim, ENNReal.ofReal_toReal h2, bankTotal_eq, H.whole]
  exact measure_mono (subset_univ _)

/-! ## The list of the beads -/

/-- For all embeddings a chain is good, so the lengths of its beads do not depend on the chart. -/
theorem good_dil {C : Chain (Bead γ)} (H : ∀ r, plainBeads γ r = C → GoodExt γ e r) {r : RawChain HField} (hr : plainBeads γ r = C) (i : Occ r) {a : ℝ}
    (ha : 0 < a) : GoodBead γ (chg γ hWin (affChart a 0) (ob r i)) := by
  have h1 : plainBeads γ (r.map (chg γ hWin (affChart a 0))) = C := by
    rw [← hr]
    unfold plainBeads
    congr 1
    funext n
    simp only [RawChain.map, Option.map_map]
    congr 1
    funext q
    exact congrArg (Prod.mk q.1) (S33P1.bead_dil q.2 ha)
  have h2 := (H _ h1).bead (occMap (chg γ hWin (affChart a 0)) r i) (occMap _ r i).2
  rwa [fieldAt_occ, ob_map] at h2

/-- **The Borel list of the beads of a chain.** Entry: label `A₋`, the glued length `a`, the rooted disk. -/
theorem exists_list (γ : ℝ) (e : Side) : ∃ E : Chain (Bead γ) → RawChain (ℝ≥0∞ × RDisk γ), Measurable E ∧
    ∀ C, (∀ r, plainBeads γ r = C → GoodExt γ e r) → ∀ r, plainBeads γ r = C → ∃ ε : Occ r ≃ Occ (E C), ∀ i : Occ r,
      gluedEnd γ e r i = lab (E C) (ε i) + (ob (E C) (ε i)).1.toReal ∧ (ob (E C) (ε i)).2 = RDisk.mk γ (fieldAt r i) := by
  obtain ⟨L, hL, hL'⟩ := exists_bank γ e.opp
  obtain ⟨D, hD, hD'⟩ := exists_disk γ
  let N : Bead γ → ℝ≥0∞ × RDisk γ := fun b => (L b, D b)
  refine ⟨Quotient.lift (recd L N) fun r s h => recd_congr h, fun B hB => measurable_recd hL (hL.prodMk hD) hB, fun C H r hr => ?_⟩
  have hg := H r hr
  have hLr : ∀ i : Occ r, bankTotal γ (ob r i) e.opp = L (Bead.of γ (ob r i)) := fun i => by
    have h1 : GoodBead γ (ob r i) := by have := hg.bead i i.2; rwa [fieldAt_occ] at this
    exact (hL' _ fun a ha => GoodBead.bank_dil h1 ha (good_dil H hr i ha) _).symm
  have hT : Tidy (fun h => bankTotal γ h e.opp) r := by
    refine ⟨fun i => ?_, fun i => ?_, fun i j h => Subtype.ext (hg.labels i j i.2 j.2 h)⟩
    · have h1 := ((hg.bead i i.2).banks e.opp).1; rwa [fieldAt_occ] at h1
    · refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun j => ?_) (hg.summable i i.2)
      by_cases h : (r j).isSome ∧ lab r j < lab r i
      · rw [ite_eq_left h, ite_eq_left ⟨h.1, h.2.le⟩, len_occ _ r ⟨j, h.1⟩, ← fieldAt_occ r ⟨j, h.1⟩]
        exact GoodBead.bank_le (hg.bead j h.1) _
      · rw [ite_eq_right h]; exact zero_le
  obtain ⟨ε, hε⟩ := exists_recd_iso (N := N) (tidy_map (M := L) (Bead.of γ) r hLr hT)
  have hE : (Quotient.lift (recd L N) fun r s h => recd_congr h : Chain (Bead γ) → _) C = recd L N (r.map (Bead.of γ)) := by rw [← hr]; rfl
  rw [hE]
  refine ⟨(occMap (Bead.of γ) r).trans ε, fun i => ?_⟩
  obtain ⟨h1, h2, -⟩ := hε (occMap (Bead.of γ) r i)
  rw [ob_map] at h1
  have h3 : pre L (r.map (Bead.of γ)) (occMap (Bead.of γ) r i) = pre (fun h => bankTotal γ h e.opp) r i :=
    (pre_iso (occMap (Bead.of γ) r) (fun j => by rw [ob_map, hLr]) (fun i j => by rw [lab_map, lab_map]; exact Iff.rfl) i).symm
  constructor
  · show _ = lab _ (ε (occMap (Bead.of γ) r i)) + (ob _ (ε (occMap (Bead.of γ) r i))).1.toReal
    rw [h2, h1, h3, S33P1.gluedEnd_eq, Anc.endLen, prefixLen_eq, ENNReal.toReal_add (hT.fin i).ne ((hg.bead i i.2).banks e.opp).2.ne]
    show _ = _ + (L (Bead.of γ (ob r i))).toReal
    rw [← hLr, fieldAt_occ]
  · show (ob _ (ε (occMap (Bead.of γ) r i))).2 = _
    rw [h1, fieldAt_occ]; exact hD' _

end MoT.S33P3A
