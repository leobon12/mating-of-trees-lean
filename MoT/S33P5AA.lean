import MoT.S34J1C
import MoT.S33P1F

/-!
# 33.P5a, part A: a Borel normal form of rooted disks, and the opening mark

The length of a `GoodBead` follows every affine chart, but the set of these fields is not known to be Borel. `exists_inv_fun`: a Borel function of
the field which is equivariant on good fields has a version which is equivariant on an invariant Borel set (average over the charts).
`exists_nf`: a Borel choice of an embedding of a rooted disk. `readBead`: the doubly marked disk with the opening mark at a given length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.For MoT.Zip MoT.Sk33
open MoT.S34J1 (measurable_aff chg_aff_aff chg_aff_one quasi_prod quasi_affine)

variable {γ : ℝ} {g : HField} {e : Side}

/-- The field `g` in the chart `z ↦ a z + b`. -/
def tr (γ : ℝ) (g : HField) (a b : ℝ) : HField := chg γ hWin (affChart a b) g

theorem tr_tr {a a' : ℝ} (b b' : ℝ) (ha : 0 < a) (ha' : 0 < a') : tr γ (tr γ g a b) a' b' = tr γ g (a * a') (a * b' + b) :=
  chg_aff_aff b b' ha ha' g

/-! ## Equivariant functions -/

/-- The value of `m` in the chart `(exp s, b)`, carried back. -/
def back (γ : ℝ) (m : HField → ℝ) (q : HField × ℝ × ℝ) : ℝ := Real.exp q.2.1 * m (tr γ q.1 (Real.exp q.2.1) q.2.2) + q.2.2

theorem measurable_back {m : HField → ℝ} (hm : Measurable m) : Measurable (back γ m) := by
  have h := measurable_aff (Ω := ℝ × ℝ) γ (a := fun q => Real.exp q.1) (b := fun q => q.2) (by fun_prop) (by fun_prop) fun _ => Real.exp_pos _
  have h2 : Measurable fun q : HField × ℝ × ℝ => m (tr γ q.1 (Real.exp q.2.1) q.2.2) := hm.comp h
  exact ((by fun_prop : Measurable fun q : HField × ℝ × ℝ => Real.exp q.2.1).mul h2).add (by fun_prop)

def box : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

theorem box_vol : (volume : Measure (ℝ × ℝ)).real box = 1 := by
  rw [box, Measure.volume_eq_prod, measureReal_prod_prod]; simp

theorem box_meas : MeasurableSet box := measurableSet_Icc.prod measurableSet_Icc

theorem exists_inv_fun {m : HField → ℝ} (hm : Measurable m) :
    ∃ (A : Set HField) (M : HField → ℝ), MeasurableSet A ∧ Measurable M ∧
      (∀ g ∈ A, ∀ a b : ℝ, 0 < a → tr γ g a b ∈ A ∧ M (tr γ g a b) = (M g - b) / a) ∧
      ∀ g, (∀ a b : ℝ, 0 < a → m (tr γ g a b) = (m g - b) / a) → g ∈ A ∧ M g = m g := by
  have hB := measurable_back (γ := γ) hm
  set M : HField → ℝ := fun g => ∫ x in box, back γ m (g, x) with hM
  have hMm : Measurable M := (hB.stronglyMeasurable.integral_prod_right' (ν := volume.restrict box)).measurable
  have const : ∀ g c, (∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), back γ m (g, x) = c) → M g = c := fun g c h => by
    rw [hM]
    show ∫ x in box, back γ m (g, x) = c
    rw [integral_congr_ae (ae_restrict_of_ae h), setIntegral_const, box_vol, one_smul]
  refine ⟨{g | ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), back γ m (g, x) = M g}, M, ?_, hMm, ?_, ?_⟩
  · have hS : MeasurableSet {q : HField × ℝ × ℝ | ¬ back γ m q = M q.1} := (measurableSet_eq_fun hB (hMm.comp measurable_fst)).compl
    have h1 := measurable_measure_prodMk_left (ν := (volume : Measure (ℝ × ℝ))) hS (measurableSet_singleton 0)
    exact h1
  · intro g hg a b ha
    have hq : Measure.QuasiMeasurePreserving (Prod.map (fun s : ℝ => s + Real.log a) fun x : ℝ => a * x + b)
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving (quasi_affine b ha)
    have h1 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), back γ m (tr γ g a b, x) = (M g - b) / a := by
      have hg' : ∀ᵐ x ∂((volume : Measure ℝ).prod (volume : Measure ℝ)), back γ m (g, x) = M g := hg
      have := hq.ae hg'
      rw [Measure.volume_eq_prod]
      filter_upwards [this] with x hx
      have h2 : Real.exp (x.1 + Real.log a) = a * Real.exp x.1 := by rw [Real.exp_add, Real.exp_log ha, mul_comm]
      simp only [back, Prod.map_fst, Prod.map_snd, h2] at hx ⊢
      rw [tr_tr _ _ ha (Real.exp_pos _), ← hx]
      field_simp
      ring
    have h2 := const _ _ h1
    refine ⟨?_, h2⟩
    show ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), back γ m (tr γ g a b, x) = M (tr γ g a b)
    rw [h2]; exact h1
  · intro g hg
    have h1 : ∀ x : ℝ × ℝ, back γ m (g, x) = m g := fun x => by
      unfold back
      rw [hg _ _ (Real.exp_pos _)]
      have := (Real.exp_pos x.1).ne'
      field_simp
      ring
    have h2 := const g (m g) (ae_of_all _ h1)
    exact ⟨ae_of_all _ fun x => (h1 x).trans h2.symm, h2⟩

/-! ## Quantiles of the length -/

/-- The point with the part `c` of the length on its left. -/
def frac (γ c : ℝ) (g : HField) : ℝ := sInf {s : ℝ | ENNReal.ofReal (c * perim γ g) ≤ rootLen γ g (Iic s)}

theorem measurable_perim (γ : ℝ) : Measurable (perim γ) :=
  ((Measure.measurable_coe MeasurableSet.univ).comp (S33P1.measurable_rootLen γ)).ennreal_toReal

theorem measurable_frac (γ c : ℝ) : Measurable (frac γ c) :=
  S34J1.measurable_first (Φ := fun g s => rootLen γ g (Iic s)) (fun s => (Measure.measurable_coe measurableSet_Iic).comp (S33P1.measurable_rootLen γ))
    (fun _ _ _ h => measure_mono (Iic_subset_Iic.2 h)) ((measurable_perim γ).const_mul c).ennreal_ofReal

theorem good_univ (H : GoodBead γ g) : rootLen γ g univ < ⊤ := by
  have h0 : rootLen γ g univ ≤ rootLen γ g (Side.left.ray) + (rootLen γ g {0} + rootLen γ g (Side.right.ray)) := by
    refine (measure_mono fun x _ => ?_).trans ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (by simp [Side.ray, Side.sign, h])
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by simp [Side.ray, Side.sign, h]))
  have hb : ∀ s : Side, rootLen γ g s.ray < ⊤ := fun s => by
    rw [H.whole, ← bankTotal_eq]; exact (H.banks s).2
  rw [H.diffuse.1 0, zero_add] at h0
  exact h0.trans_lt (ENNReal.add_lt_top.2 ⟨hb _, hb _⟩)

theorem good_perim (H : GoodBead γ g) : rootLen γ g univ = ENNReal.ofReal (perim γ g) := (ENNReal.ofReal_toReal (good_univ H).ne).symm

theorem good_perim_pos (H : GoodBead γ g) : 0 < perim γ g :=
  ENNReal.toReal_pos (H.diffuse.2 univ (subset_univ _) isOpen_univ univ_nonempty).ne' (good_univ H).ne

theorem perim_tr (H : GoodBead γ g) {a : ℝ} (b : ℝ) (ha : 0 < a) : perim γ (tr γ g a b) = perim γ g := by
  unfold perim tr
  rw [H.chart a b ha, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

theorem frac_lt (H : GoodBead γ g) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) :
    0 < ENNReal.ofReal (c * perim γ g) ∧ ENNReal.ofReal (c * perim γ g) < rootLen γ g univ := by
  have h := good_perim_pos H
  refine ⟨ENNReal.ofReal_pos.2 (mul_pos hc.1 h), ?_⟩
  rw [good_perim H]
  exact (ENNReal.ofReal_lt_ofReal_iff h).2 (by nlinarith [hc.2])

theorem frac_tr (H : GoodBead γ g) {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (a b : ℝ) (ha : 0 < a) :
    frac γ c (tr γ g a b) = (frac γ c g - b) / a := by
  have hf : IsFiniteMeasure (rootLen γ g) := ⟨good_univ H⟩
  obtain ⟨h1, h2⟩ := S34J1.quant_set (frac_lt H hc).1 (frac_lt H hc).2
  have hmono : Monotone fun s : ℝ => (s - b) / a := fun s t _ => by
    show (s - b) / a ≤ (t - b) / a
    gcongr
  have h3 := hmono.map_csInf_of_continuousAt (f := fun s : ℝ => (s - b) / a) (by fun_prop) h1 h2
  unfold frac
  rw [perim_tr H b ha, h3]
  congr 1
  ext s
  have e : rootLen γ (tr γ g a b) (Iic s) = rootLen γ g (Iic (a * s + b)) := by
    unfold tr
    rw [H.chart a b ha, Measure.map_apply (by fun_prop) measurableSet_Iic]
    congr 1
    ext x
    simp only [mem_preimage, mem_Iic]
    rw [div_le_iff₀ ha]
    constructor <;> intro h <;> linarith
  simp only [mem_ofPred_eq, mem_image, e]
  constructor
  · intro h; exact ⟨_, h, by field_simp; ring⟩
  · rintro ⟨t, ht, rfl⟩
    rwa [show a * ((t - b) / a) + b = t by field_simp; ring]

theorem frac_mono (H : GoodBead γ g) : frac γ (1 / 2) g < frac γ (3 / 4) g := by
  have hf : IsFiniteMeasure (rootLen γ g) := ⟨good_univ H⟩
  have a1 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have a2 : (3 / 4 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  have h1 := S34J1.mass_quant H.diffuse.1 (frac_lt H a1).1 (frac_lt H a1).2
  have h2 := S34J1.mass_quant H.diffuse.1 (frac_lt H a2).1 (frac_lt H a2).2
  by_contra h
  have h3 : rootLen γ g (Iic (frac γ (3 / 4) g)) ≤ rootLen γ g (Iic (frac γ (1 / 2) g)) := measure_mono (Iic_subset_Iic.2 (not_lt.1 h))
  have h4 : ENNReal.ofReal (3 / 4 * perim γ g) ≤ ENNReal.ofReal (1 / 2 * perim γ g) := by
    calc _ = _ := h2.symm
      _ ≤ _ := h3
      _ = _ := h1
  have h5 := good_perim_pos H
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  linarith

/-! ## The normal form -/

theorem mk_tr {a : ℝ} (b : ℝ) (ha : 0 < a) : RDisk.mk γ (tr γ g a b) = RDisk.mk γ g :=
  (Quot.sound ⟨a, b, ha, rfl⟩).symm

/-- **A Borel choice of an embedding.** -/
theorem exists_nf (γ : ℝ) : ∃ nf : RDisk γ → HField, Measurable nf ∧
    (∀ g, GoodBead γ g → ∃ a b : ℝ, 0 < a ∧ nf (RDisk.mk γ g) = tr γ g a b) ∧
    ∀ R, (R = default ∨ ∃ g, GoodBead γ g ∧ RDisk.mk γ g = R) → RDisk.mk γ (nf R) = R := by
  obtain ⟨A, M, hA, hM, a1, a2⟩ := exists_inv_fun (γ := γ) (measurable_frac γ (1 / 2))
  obtain ⟨A', M', hA', hM', b1, b2⟩ := exists_inv_fun (γ := γ) (measurable_frac γ (3 / 4))
  set G : Set HField := {g | g ∈ A ∧ g ∈ A' ∧ M g < M' g} with hG
  have hGm : MeasurableSet G := hA.inter (hA'.inter (measurableSet_lt hM hM'))
  set f : HField → HField := fun g => if g ∈ G then tr γ g (M' g - M g) (M g) else 0 with hf
  have hfm : Measurable f := by
    set s : HField → ℝ := fun g => if M g < M' g then M' g - M g else 1 with hs
    have hsm : Measurable s := Measurable.ite (measurableSet_lt hM hM') (hM'.sub hM) measurable_const
    have h1 := (measurable_aff (Ω := HField) γ (a := s) (b := M) hsm hM fun g => by
      rw [hs]; dsimp only; split_ifs with h
      · exact sub_pos.2 h
      · exact one_pos).comp (measurable_id.prodMk measurable_id)
    have e : f = fun g => if g ∈ G then tr γ g (s g) (M g) else 0 := by
      funext g
      rw [hf]
      by_cases h : g ∈ G
      · have : s g = M' g - M g := ite_eq_left h.2.2
        simp only [ite_eq_left h, this]
      · simp only [ite_eq_right h]
    rw [e]
    exact Measurable.ite hGm h1 measurable_const
  have hin : ∀ g ∈ G, ∀ a b : ℝ, 0 < a → tr γ g a b ∈ G ∧ f (tr γ g a b) = f g := fun g hg a b ha => by
    obtain ⟨c1, c2⟩ := a1 g hg.1 a b ha
    obtain ⟨d1, d2⟩ := b1 g hg.2.1 a b ha
    have h3 : tr γ g a b ∈ G := ⟨c1, d1, by rw [c2, d2]; have := hg.2.2; gcongr⟩
    refine ⟨h3, ?_⟩
    have h4 : 0 < (M' g - b) / a - (M g - b) / a := by have := h3.2.2; rw [c2, d2] at this; linarith
    rw [hf]
    simp only [ite_eq_left h3, ite_eq_left hg]
    rw [c2, d2, tr_tr _ _ ha h4]
    congr 1 <;> field_simp <;> ring
  have hall : ∀ g, ∀ a b : ℝ, 0 < a → f (tr γ g a b) = f g := fun g a b ha => by
    by_cases hg : g ∈ G
    · exact (hin g hg a b ha).2
    · have h2 : tr γ g a b ∉ G := fun h => hg (by
        have := (hin _ h a⁻¹ (-(b / a)) (inv_pos.2 ha)).1
        rw [tr_tr _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * -(b / a) + b = 0 by field_simp; ring] at this
        rwa [show tr γ g 1 0 = g from chg_aff_one g] at this)
      rw [hf]; simp only [ite_eq_right h2, ite_eq_right hg]
  have hmk : ∀ g ∈ G, RDisk.mk γ (f g) = RDisk.mk γ g := fun g hg => by
    rw [hf]; simp only [ite_eq_left hg]
    exact mk_tr _ (sub_pos.2 hg.2.2)
  have good : ∀ g, GoodBead γ g → g ∈ G := fun g H => by
    obtain ⟨c1, c2⟩ := a2 g fun a b ha => frac_tr H (by constructor <;> norm_num) a b ha
    obtain ⟨d1, d2⟩ := b2 g fun a b ha => frac_tr H (by constructor <;> norm_num) a b ha
    exact ⟨c1, d1, by rw [c2, d2]; exact frac_mono H⟩
  refine ⟨Quot.lift f ?_, ?_, fun g H => ?_, fun R hR => ?_⟩
  · rintro g _ ⟨a, b, ha, rfl⟩
    exact (hall g a b ha).symm
  · intro B hB
    exact hfm hB
  · refine ⟨M' g - M g, M g, sub_pos.2 (good g H).2.2, ?_⟩
    show f g = _
    rw [hf]; simp only [ite_eq_left (good g H)]
  · rcases hR with rfl | ⟨g, H, rfl⟩
    · show RDisk.mk γ (f 0) = RDisk.mk γ 0
      by_cases h : (0 : HField) ∈ G
      · exact hmk 0 h
      · rw [hf]; simp only [ite_eq_right h]
    · exact hmk g (good g H)

/-! ## The opening mark -/

theorem bank_ray (e : Side) (H : GoodBead γ g) : rootLen γ g {x | along e x ≤ 0} = ENNReal.ofReal (bankD γ e g) := by
  have h1 : {x : ℝ | along e x ≤ 0} ⊆ e.ray ∪ {0} := fun x hx => by
    have hx' : -e.sign * x ≤ 0 := hx
    rcases (show 0 ≤ e.sign * x by linarith).lt_or_eq with h | h
    · exact Or.inl h
    · refine Or.inr ?_
      rcases mul_eq_zero.1 h.symm with h | h
      · cases e <;> simp [Side.sign] at h
      · exact h
  have h2 : e.ray ⊆ {x : ℝ | along e x ≤ 0} := fun x (hx : 0 < e.sign * x) => by
    show -e.sign * x ≤ 0
    linarith
  have h3 : rootLen γ g e.ray = ENNReal.ofReal (bankD γ e g) := by
    rw [bankD, ENNReal.ofReal_toReal (H.banks e).2.ne, bankTotal_eq, H.whole]
  rw [← h3]
  refine le_antisymm ((measure_mono h1).trans ((measure_union_le _ _).trans ?_)) (measure_mono h2)
  rw [H.diffuse.1 0, add_zero]

theorem sum_banks (e : Side) (H : GoodBead γ g) : bankA γ e g + bankD γ e g = perim γ g := by
  have hm : MeasurableSet e.opp.ray := S33P1.measurable_ray _
  have h1 : univ = {x : ℝ | along e x ≤ 0} ∪ e.opp.ray := by
    ext x
    simp only [mem_univ, mem_union, true_iff]
    rcases le_or_gt (along e x) 0 with h | h
    · exact Or.inl h
    · exact Or.inr (by show 0 < e.opp.sign * x; rw [S33P1.sign_opp]; exact h)
  have h2 : Disjoint {x : ℝ | along e x ≤ 0} e.opp.ray := disjoint_left.2 fun x hx hx' => by
    have h3 : 0 < e.opp.sign * x := hx'
    rw [S33P1.sign_opp] at h3
    exact absurd (show -e.sign * x ≤ 0 from hx) (not_le.2 h3)
  have h3 : rootLen γ g e.opp.ray = ENNReal.ofReal (bankA γ e g) := by
    rw [bankA, ENNReal.ofReal_toReal (H.banks e.opp).2.ne, bankTotal_eq, H.whole]
  have h4 : rootLen γ g univ = ENNReal.ofReal (bankD γ e g) + ENNReal.ofReal (bankA γ e g) := by
    rw [h1, measure_union h2 hm, bank_ray e H, h3]
  unfold perim
  have k1 : 0 ≤ bankD γ e g := ENNReal.toReal_nonneg
  have k2 : 0 ≤ bankA γ e g := ENNReal.toReal_nonneg
  rw [h4, ← ENNReal.ofReal_add k1 k2, ENNReal.toReal_ofReal (add_nonneg k1 k2), add_comm]

theorem bankD_pos (e : Side) (H : GoodBead γ g) : 0 < bankD γ e g := ENNReal.toReal_pos (H.banks e).1.ne' (H.banks e).2.ne

theorem bankA_pos (e : Side) (H : GoodBead γ g) : 0 < bankA γ e g := ENNReal.toReal_pos (H.banks e.opp).1.ne' (H.banks e.opp).2.ne

/-- In every chart the opening mark is the point with coordinate `d`, the length of the real bank. -/
theorem openPos_tr (H : GoodBead γ g) (e : Side) {a : ℝ} (b : ℝ) (ha : 0 < a) : openPos γ e (tr γ g a b) (bankD γ e g) = -b / a := by
  have hsq := S33P1.sign_sq e
  have hcont : Continuous (along e) := by unfold along; fun_prop
  have hset : {s : ℝ | ENNReal.ofReal (bankD γ e g) ≤ rootLen γ (tr γ g a b) {y | along e y ≤ s}} = Ici (e.sign * b / a) := by
    ext s
    have e1 : rootLen γ (tr γ g a b) {y | along e y ≤ s} = rootLen γ g {x | along e x ≤ a * s - e.sign * b} := by
      unfold tr
      rw [H.chart a b ha, Measure.map_apply (by fun_prop) (measurableSet_le hcont.measurable measurable_const)]
      congr 1
      ext x
      show -e.sign * ((x - b) / a) ≤ s ↔ -e.sign * x ≤ a * s - e.sign * b
      rw [← mul_div_assoc, div_le_iff₀ ha]
      constructor <;> intro h <;> linarith
    rw [mem_ofPred_eq, e1, mem_Ici, div_le_iff₀ ha, ← bank_ray e H]
    constructor
    · intro h
      by_contra hlt
      set c := a * s - e.sign * b with hc
      have hc0 : c < 0 := by linarith [not_le.1 hlt]
      have ho : IsOpen {x : ℝ | c < along e x ∧ along e x < 0} := (isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const)
      have hne : {x : ℝ | c < along e x ∧ along e x < 0}.Nonempty :=
        ⟨along e (c / 2), by rw [mem_ofPred_eq, S33P1.along_along]; constructor <;> linarith⟩
      have hpos := H.diffuse.2 _ (subset_univ _) ho hne
      have hle : rootLen γ g {x | along e x ≤ c} + rootLen γ g {x : ℝ | c < along e x ∧ along e x < 0} ≤ rootLen γ g {x | along e x ≤ 0} := by
        have hdis : Disjoint {x : ℝ | along e x ≤ c} {x : ℝ | c < along e x ∧ along e x < 0} :=
          disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx)
        refine (measure_union hdis ho.measurableSet).symm.trans_le (measure_mono ?_)
        rintro x (hx | hx)
        · exact le_trans (show along e x ≤ c from hx) hc0.le
        · exact hx.2.le
      have hfin : rootLen γ g {x | along e x ≤ c} ≠ ⊤ := ((measure_mono (subset_univ _)).trans_lt (good_univ H)).ne
      have h5 := hle.trans h
      have h6 := ENNReal.lt_add_right hfin hpos.ne'
      exact absurd h5 (not_le.2 h6)
    · intro h
      exact measure_mono fun x (hx : along e x ≤ 0) => le_trans hx (by linarith)
  unfold openPos
  rw [hset, csInf_Ici]
  have : -e.sign * (e.sign * b / a) = -(e.sign * e.sign) * b / a := by ring
  rw [this, hsq]; ring

/-- The doubly marked disk: embedding `q.1` with the root at `∞`, opening mark at the length `q.2`. -/
def readBead (γ : ℝ) (e : Side) (q : HField × ℝ) : Bead γ := Bead.of γ (S33P1.at0 γ q.1 (S33P1.openPosM γ e q))

theorem measurable_readBead (γ : ℝ) (e : Side) : Measurable (readBead γ e) :=
  (Bead.measurable_of γ).comp ((S33P1.measurable_at0 γ).comp (measurable_fst.prodMk (S33P1.measurable_openPosM γ e)))

/-- **The bead is read back**, from any embedding of its rooted disk and the length of its real bank. -/
theorem readBead_eq (H : GoodBead γ g) (e : Side) {a : ℝ} (b : ℝ) (ha : 0 < a) : readBead γ e (tr γ g a b, bankD γ e g) = Bead.of γ g := by
  have h1 : rootLen γ (tr γ g a b) univ = ENNReal.ofReal (perim γ g) := by
    unfold tr
    rw [H.chart a b ha, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, good_perim H]
  have h2 : bankD γ e g ∈ Ioo 0 (perim γ g) := ⟨bankD_pos e H, by linarith [sum_banks e H, bankA_pos e H]⟩
  unfold readBead
  rw [S33P1.openPosM_eq h1 h2, openPos_tr H e b ha]
  have h3 : S33P1.at0 γ (tr γ g a b) (-b / a) = tr γ g a 0 := by
    show tr γ (tr γ g a b) 1 (-b / a) = _
    rw [tr_tr _ _ ha one_pos, mul_one, show a * (-b / a) + b = 0 by field_simp; ring]
  rw [h3]
  exact S33P1.bead_dil g ha

end MoT.S33P5A
