import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S34J1A
import MoT.S04C3A
import MoT.S05M6
import MoT.AncBTest2
import MoT.Sk03Bridge

/-!
# Pieces 34.J1 and 35.S3b, part B: an invariant Borel version of an invariant property

`exists_inv`: a property of points which is invariant under a measurable action, and true almost everywhere, holds on an invariant *Borel* set of full
measure. It is used for "the length is good off the opening mark" (dilations) and for `Full2` (affine charts and constants).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Anc MoT.Sk03 MoT.For QuantumZipper.CA

variable {γ : ℝ} {f : HField}

/-! ## The abstract lemma -/

theorem ae_map' {X Y : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y] [StandardBorelSpace Y] {μ : Measure X} [SFinite μ]
    {F : X → Y} (hF : Measurable F) {p : Y → Prop} (h : ∀ᵐ x ∂μ, p (F x)) : ∀ᵐ y ∂μ.map F, p y := by
  have h1 := Lib.AeFactor.ae_map_of_ae (P := μ.toFinite) hF (toFinite_absolutelyContinuous μ |>.ae_le h)
  exact ((absolutelyContinuous_toFinite μ).map hF).ae_le h1

theorem exists_inv {X G : Type} [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace G] [StandardBorelSpace G]
    {μ : Measure X} [SFinite μ] {ν : Measure G} [SFinite ν] [NeZero ν] {T : X × G → X} (hT : Measurable T) {p : X → Prop}
    (hp : ∀ᵐ x ∂μ, p x) (h1 : ∀ x g, p (T (x, g)) ↔ p x) :
    ∃ A : Set X, MeasurableSet A ∧ (∀ x ∈ A, p x) ∧ (∀ᵐ x ∂μ, x ∈ A) ∧
      ∀ (S : X → X) (σ : G → G), Measure.QuasiMeasurePreserving σ ν ν → (∀ x g, T (S x, g) = T (x, σ g)) → ∀ x ∈ A, S x ∈ A := by
  have h2 : ∀ᵐ q ∂μ.prod ν, p (T q) := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := μ) (ν := ν)).ae hp] with q hq
    exact (h1 q.1 q.2).2 hq
  have h3 := ae_map' hT h2
  set N := toMeasurable ((μ.prod ν).map T) {x | ¬ p x} with hN
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN0 : (μ.prod ν) (T ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hT hNm, hN, measure_toMeasurable]; exact ae_iff.1 h3
  have hA : ∀ x, x ∈ {x | ν (Prod.mk x ⁻¹' (T ⁻¹' N)) = 0} ↔ ∀ᵐ g ∂ν, T (x, g) ∉ N := fun x => by
    rw [ae_iff]; simp only [not_not]; rfl
  refine ⟨{x | ν (Prod.mk x ⁻¹' (T ⁻¹' N)) = 0}, measurable_measure_prodMk_left (hT hNm) (measurableSet_singleton 0), fun x hx => ?_, ?_, ?_⟩
  · obtain ⟨g, hg⟩ := ((hA x).1 hx).exists
    by_contra hne
    exact hg (subset_toMeasurable _ _ fun h => hne ((h1 x g).1 h))
  · have h4 : ∀ᵐ q ∂μ.prod ν, T q ∉ N := by rw [ae_iff]; simp only [not_not]; exact hN0
    filter_upwards [Measure.ae_ae_of_ae_prod h4] with x hx
    exact (hA x).2 hx
  · intro S σ hσ hS x hx
    refine (hA _).2 ?_
    filter_upwards [hσ.ae ((hA x).1 hx)] with g hg
    rw [hS]; exact hg

/-! ## Constants -/

theorem Full1.shift (hγ : γ ∈ Ioo 0 2) (H : Full1 γ f) (c : ℝ) : Full1 γ (IGBlueprint.shift f c) := by
  obtain ⟨h1, h2⟩ := MoT.Sk03.A2d_of hγ (flat isOpen_univ) H.1 (u := fun _ => c) continuousOn_const
  refine ⟨h1, ?_⟩
  have e : edgeLen γ univ (IGBlueprint.shift f c) = ENNReal.ofReal (Real.exp (γ / 2 * c)) • edgeLen γ univ f := by
    show edgeLen γ univ (f + regular hWin fun _ => c) = _
    rw [h2, withDensity_const]
  have h0 : ENNReal.ofReal (Real.exp (γ / 2 * c)) ≠ 0 := by simpa using Real.exp_pos _
  rw [e]
  refine ⟨fun x => ?_, fun B hB ho hne => ?_⟩
  · rw [Measure.smul_apply, H.2.1 x, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos h0 (H.2.2 B hB ho hne).ne'

theorem shift_zero' (f : HField) : IGBlueprint.shift f 0 = f := by
  refine S03S2.fext fun φ => ?_
  rw [S03F1.shift_eval]; ring

theorem full1_shift (hγ : γ ∈ Ioo 0 2) (c : ℝ) : Full1 γ (IGBlueprint.shift f c) ↔ Full1 γ f := by
  refine ⟨fun H => ?_, fun H => H.shift hγ c⟩
  have := H.shift hγ (-c)
  rwa [S04C3.shift_shift, add_neg_cancel, shift_zero'] at this

theorem conf_turn : Conf (realMobius 0 (-1) 1 0) hWin hWin := conf_mob (by norm_num)

theorem full2_shift (hγ : γ ∈ Ioo 0 2) (c : ℝ) : Full2 γ (IGBlueprint.shift f c) ↔ Full2 γ f := by
  unfold Full2 turned
  rw [Anc8.chg_shift conf_turn, full1_shift hγ, full1_shift hγ]

/-! ## Affine charts -/

theorem aff_eq (a b : ℝ) : affChart a b = realMobius a b 0 1 := by
  funext z; simp [affChart, realMobius]

theorem conf_aff {a : ℝ} (b : ℝ) (ha : 0 < a) : Conf (affChart a b) hWin hWin := by
  rw [aff_eq]; exact conf_mob (by simpa using ha)

theorem aff_aff (a b a' b' : ℝ) : affChart a b ∘ affChart a' b' = affChart (a * a') (a * b' + b) := by
  funext z; simp only [affChart, Function.comp_apply]; push_cast; ring

theorem chg_aff_aff {a a' : ℝ} (b b' : ℝ) (ha : 0 < a) (ha' : 0 < a') (f : HField) :
    chg γ hWin (affChart a' b') (chg γ hWin (affChart a b) f) = chg γ hWin (affChart (a * a') (a * b' + b)) f := by
  rw [chg_comp γ (conf_aff b ha) (conf_aff b' ha'), aff_aff]

theorem chg_aff_one (f : HField) : chg γ hWin (affChart 1 0) f = f := by
  rw [show affChart 1 0 = id by funext z; simp [affChart]]; exact chg_id γ f

theorem full2_aff (hγ : γ ∈ Ioo 0 2) {a : ℝ} (b : ℝ) (ha : 0 < a) : Full2 γ (chg γ hWin (affChart a b) f) ↔ Full2 γ f := by
  have h1 : ∀ {g : HField} {a : ℝ} (b : ℝ), 0 < a → Full2 γ g → Full2 γ (chg γ hWin (affChart a b) g) := fun b ha H => by
    rw [aff_eq]; exact H.chart hγ (by simpa using ha)
  refine ⟨fun H => ?_, h1 b ha⟩
  have := h1 (-(b / a)) (inv_pos.2 ha) H
  rw [chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * -(b / a) + b = 0 by field_simp; ring, chg_aff_one] at this
  exact this

theorem quasi_affine {a : ℝ} (b : ℝ) (ha : 0 < a) : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x + b) volume volume := by
  have h1 : Measure.QuasiMeasurePreserving (fun x : ℝ => a * x) volume volume :=
    ⟨by fun_prop, by rw [Real.map_volume_mul_left ha.ne']; exact Measure.smul_absolutelyContinuous⟩
  exact (measurePreserving_add_right volume b).quasiMeasurePreserving.comp h1

theorem quasi_prod {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν] {F : X → X} {G : Y → Y}
    (hF : Measure.QuasiMeasurePreserving F μ μ) (hG : Measure.QuasiMeasurePreserving G ν ν) :
    Measure.QuasiMeasurePreserving (Prod.map F G) (μ.prod ν) (μ.prod ν) :=
  ⟨hF.1.prodMap hG.1, by rw [← Measure.map_prod_map _ _ hF.1 hG.1]; exact hF.2.prod hG.2⟩

/-- All affine charts and all constants, with parameters. -/
def move (γ : ℝ) (q : HField × ℝ × ℝ × ℝ) : HField := IGBlueprint.shift (chg γ hWin (affChart (Real.exp q.2.1) q.2.2.1) q.1) q.2.2.2

theorem measurable_aff {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) {a b : Ω → ℝ} (ha : Measurable a) (hb : Measurable b) (h0 : ∀ ω, 0 < a ω) :
    Measurable fun q : HField × Ω => chg γ hWin (affChart (a q.2) (b q.2)) q.1 :=
  S05M6.measurable_chg_family γ (fun ω => conf_aff (b ω) (h0 ω)) fun z _ => by unfold affChart; fun_prop

theorem measurable_move (γ : ℝ) : Measurable (move γ) := by
  have h := measurable_aff (Ω := ℝ × ℝ × ℝ) γ (a := fun q => Real.exp q.1) (b := fun q => q.2.1) (by fun_prop) (by fun_prop) fun _ => Real.exp_pos _
  exact S04C3.meas_shift h (by fun_prop)

theorem chg_id_mul (γ a : ℝ) (f : HField) : chg γ hWin (mulChart a) f = chg γ hWin (affChart a 0) f := by
  congr 1; funext z; simp [affChart, mulChart]

/-- **An invariant Borel version of `Full2`**, for every s-finite law under which it is almost sure. -/
theorem exists_full (hγ : γ ∈ Ioo 0 2) {μ : Measure HField} [SFinite μ] (H : ∀ᵐ f ∂μ, Full2 γ f) :
    ∃ A : Set HField, MeasurableSet A ∧ (∀ f ∈ A, Full2 γ f) ∧ (∀ᵐ f ∂μ, f ∈ A) ∧
      (∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) ∧ ∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A := by
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_inv (ν := (volume : Measure (ℝ × ℝ × ℝ))) (measurable_move γ) H fun f g => by
    unfold move; rw [full2_shift hγ, full2_aff hγ _ (Real.exp_pos _)]
  have a1 : ∀ a b : ℝ, 0 < a → ∀ f ∈ A, chg γ hWin (affChart a b) f ∈ A := fun a b ha => by
    refine h4 _ (fun g => (g.1 + Real.log a, a * g.2.1 + b, g.2.2)) ?_ fun f g => ?_
    · exact quasi_prod (measurePreserving_add_right volume (Real.log a)).quasiMeasurePreserving
        (quasi_prod (quasi_affine b ha) (Measure.QuasiMeasurePreserving.id volume))
    · unfold move
      rw [chg_aff_aff _ _ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm a]
  have a2 : ∀ c, ∀ f ∈ A, IGBlueprint.shift f c ∈ A := fun c => by
    refine h4 _ (fun g => (g.1, g.2.1, g.2.2 + c)) ?_ fun f g => ?_
    · exact quasi_prod (Measure.QuasiMeasurePreserving.id volume) (quasi_prod (Measure.QuasiMeasurePreserving.id volume)
        (measurePreserving_add_right volume c).quasiMeasurePreserving)
    · unfold move
      rw [Anc8.chg_shift (conf_aff _ (Real.exp_pos _)), S04C3.shift_shift, add_comm c]
  refine ⟨A, h1, h2, h3, fun a b ha f => ⟨fun h => ?_, a1 a b ha f⟩, fun c f => ⟨fun h => ?_, a2 c f⟩⟩
  · have := a1 a⁻¹ (-(b / a)) (inv_pos.2 ha) _ h
    rwa [chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * -(b / a) + b = 0 by field_simp; ring, chg_aff_one] at this
  · have := a2 (-c) _ h
    rwa [S04C3.shift_shift, add_neg_cancel, shift_zero'] at this

end MoT.S34J1
