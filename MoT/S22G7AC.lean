import MoT.S22G7AB
import MoT.S04L5
import MoT.S22G7AA

/-!
# 22.G7a, part C: the lengths up to `e^{-T_y}`, probabilities

The sample `Pr d` is the right half path, the left half path and the lateral field; `fld γ` makes the field of it (`mp_fld`). `small_Lam`: `Lam` is bounded with
probability close to one. `tilt_Lam`: under the tilt the path after `T_y` and the dilated lateral field have their old laws.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S22G7A

open Anc S04L4 S04L5 S03S2

variable {γ d q y : ℝ}

/-! ## Probabilities -/

/-- The sample: right half, left half, lateral field. -/
abbrev Pr (d : ℝ) : Measure ((HalfPath × HalfPath) × HField) := ((Dl 2 d).prod (Cl 2 d)).prod (gaussField hWin latH)

/-- The left half and the lateral field. -/
theorem mp_left (d : ℝ) : MeasurePreserving (fun z : (HalfPath × HalfPath) × HField => (z.1.2, z.2)) (Pr d) ((Cl 2 d).prod (gaussField hWin latH)) :=
  measurePreserving_snd.prod (MeasurePreserving.id _)

/-- The field on the sample. -/
def fld (γ : ℝ) (z : (HalfPath × HalfPath) × HField) : HField := fieldOf γ (two z.1, z.2)

theorem mp_fld (γ W : ℝ) : MeasurePreserving (fld γ) (Pr (wedgeDrift γ W)) (thickField γ W) := by
  have h1 := (mp_two (Dl 2 (wedgeDrift γ W)) (Cl 2 (wedgeDrift γ W))).prod (MeasurePreserving.id (gaussField hWin latH))
  refine ⟨(measurable_fieldOf γ).comp h1.measurable, ?_⟩
  have h2 := (firstHit_law (U := hWin) (G := latH) γ .strip (wedgeDrift γ W)).2
  unfold thickField
  rw [h2, radF, ← h1.map_eq, Measure.map_map (measurable_fieldOf γ) h1.measurable]; rfl

theorem ae_tme (d : ℝ) : ∀ᵐ z ∂Pr d, Tme (two z.1) :=
  Measure.quasiMeasurePreserving_fst.ae (ae_of_ae_map measurable_two.aemeasurable (ae_tme_F two_pos.le d))

theorem ae_gd (hd : 0 ≤ d) : ∀ᵐ z ∂Pr d, Gd z.1.1 z.1.2 := Measure.quasiMeasurePreserving_fst.ae (ae_Gd two_pos hd)

/-- The lateral field seen from the last visit. -/
def lat (y : ℝ) (z : HalfPath × HField) : HField := dil hWin (-(Lev.lastVisit z.1 y : ℝ)) z.2

theorem measurable_neg_last (y : ℝ) : Measurable fun r : HalfPath => -(Lev.lastVisit r y : ℝ) :=
  (measurable_coe_nnreal_real.comp (S04L2.measurable_lastVisit y)).neg

theorem measurable_last_pair (y : ℝ) : Measurable fun z : HalfPath × HField => (-(Lev.lastVisit z.1 y : ℝ), z.2) :=
  ((measurable_neg_last y).comp measurable_fst).prodMk measurable_snd

theorem measurable_dilH : Measurable (Function.uncurry (dil hWin)) := measurable_dil Anc.Lat.strip

theorem measurable_lat' (y : ℝ) : Measurable fun z : HalfPath × HField => Function.uncurry (dil hWin) (-(Lev.lastVisit z.1 y : ℝ), z.2) :=
  measurable_dilH.comp (measurable_last_pair y)

theorem measurable_lat (y : ℝ) : Measurable (lat y) := measurable_lat' y

theorem mp_lat (d y : ℝ) : MeasurePreserving (fun z : HalfPath × HField => (z.1, lat y z)) ((Cl 2 d).prod (gaussField hWin latH))
    ((Cl 2 d).prod (gaussField hWin latH)) := by
  have h2 : Measurable (Function.uncurry fun (r : HalfPath) (Y : HField) => lat y (r, Y)) := measurable_lat y
  have h3 : ∀ᵐ r ∂Cl 2 d, (gaussField hWin latH).map (fun Y => lat y (r, Y)) = gaussField hWin latH :=
    ae_of_all _ fun r => (mp_dil .strip (-(Lev.lastVisit r y : ℝ))).map_eq
  exact (MeasurePreserving.id (Cl 2 d)).skew_product (g := fun (r : HalfPath) (Y : HField) => lat y (r, Y)) h2 h3

/-- The dilated field is good, too. -/
theorem ae_dil (hγ : γ ∈ Ioo 0 2) (d y : ℝ) : ∀ᵐ z ∂Pr d, Gl γ (lat y (z.1.2, z.2)) :=
  (mp_left d).quasiMeasurePreserving.ae
    ((mp_lat d y).quasiMeasurePreserving.ae (p := fun z : HalfPath × HField => Gl γ z.2) (Measure.quasiMeasurePreserving_snd.ae (ae_Gl hγ)))

/-- `Lam` is finite almost surely. -/
theorem ae_Lam (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) (s : Side) :
    ∀ᵐ z ∂(Cl 2 (wedgeDrift γ W)).prod (gaussField hWin latH), Lam γ s z < ⊤ := by
  have hd : 0 ≤ wedgeDrift γ W := div_nonneg (sub_nonneg.2 hW) hγ.1.le
  have h1 := (mp_fld γ W).quasiMeasurePreserving.ae ((two_ends hγ).1 W hW)
  rw [← (mp_left (wedgeDrift γ W)).map_eq]
  refine (ae_map_iff (mp_left (wedgeDrift γ W)).measurable.aemeasurable (measurableSet_lt (measurable_Lam γ s) measurable_const)).2 ?_
  filter_upwards [h1, ae_tme _, ae_gd hd, Measure.quasiMeasurePreserving_snd.ae (ae_Gl hγ)] with z h hT hG hY
  rw [← len_left hγ s hY hG.p0 hT]
  exact (h.2 s).fin 1

/-- It is bounded with probability close to one. -/
theorem small_Lam (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ s, (Cl 2 (wedgeDrift γ W)).prod (gaussField hWin latH) {z | ENNReal.ofReal L ≤ Lam γ s z} ≤ ε := by
  have key : ∀ s, ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → (Cl 2 (wedgeDrift γ W)).prod (gaussField hWin latH) {z | ENNReal.ofReal n ≤ Lam γ s z} ≤ ε := by
    intro s
    have h := tendsto_measure_iInter_atTop (μ := (Cl 2 (wedgeDrift γ W)).prod (gaussField hWin latH))
      (s := fun n : ℕ => {z | ENNReal.ofReal n ≤ Lam γ s z}) (fun n => (measurableSet_le measurable_const (measurable_Lam γ s)).nullMeasurableSet)
      (fun a b hab z hz => (ENNReal.ofReal_le_ofReal (Nat.cast_le.2 hab)).trans hz) ⟨0, measure_ne_top _ _⟩
    have e : (Cl 2 (wedgeDrift γ W)).prod (gaussField hWin latH) (⋂ n : ℕ, {z | ENNReal.ofReal n ≤ Lam γ s z}) = 0 := by
      refine measure_mono_null (fun z hz => ?_) (ae_iff.1 (ae_Lam hγ hW s))
      intro hlt
      obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hlt.ne
      have := mem_iInter.1 hz n
      rw [mem_ofPred_eq, ENNReal.ofReal_natCast] at this
      exact absurd hn (not_lt.2 this)
    rw [e] at h
    exact eventually_atTop.1 (h.eventually (ge_mem_nhds hε))
  obtain ⟨a, ha⟩ := key .left
  obtain ⟨b, hb⟩ := key .right
  refine ⟨((a + b + 1 : ℕ) : ℝ), by push_cast; linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)], fun s => ?_⟩
  cases s
  · exact ha _ (by omega)
  · exact hb _ (by omega)

/-- Under the tilt the path after `T_y`, less `y`, and the lateral field seen from there have their old laws. -/
theorem tilt_lat (hd : 0 ≤ d) (hq : 0 < q) (hy : 0 < y) {Φ : HalfPath × HField → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, wt q y z.1.2 * Φ (S04L2.fwdT y (Lev.lastVisit z.1.2 y, z.1.2), lat y (z.1.2, z.2)) ∂Pr d =
      Zt d q y * ∫⁻ z, Φ z ∂(Cl 2 d).prod (gaussField hWin latH) := by
  have mF : Measurable fun r : HalfPath => S04L2.fwdT y (Lev.lastVisit r y, r) :=
    (S04L2.continuous_fwdT y).measurable.comp ((S04L2.measurable_lastVisit y).prodMk measurable_id)
  have m0 : Measurable fun z : HalfPath × HField => wt q y z.1 * Φ (S04L2.fwdT y (Lev.lastVisit z.1 y, z.1), z.2) :=
    ((measurable_wt q y).comp measurable_fst).mul (hΦ.comp ((mF.comp measurable_fst).prodMk measurable_snd))
  have m1 : Measurable fun z : HalfPath × HField => wt q y z.1 * Φ (S04L2.fwdT y (Lev.lastVisit z.1 y, z.1), lat y z) :=
    m0.comp (measurable_fst.prodMk (measurable_lat y))
  have h1 := (mp_left d).lintegral_comp m1
  have h2 := (mp_lat d y).lintegral_comp m0
  have mG : Measurable fun R : HalfPath => ∫⁻ Y, Φ (R, Y) ∂gaussField hWin latH := hΦ.lintegral_prod_right'
  have h3 := tilt_post hd hq hy mG
  rw [← lintegral_prod _ hΦ.aemeasurable] at h3
  refine h1.trans (h2.trans (Eq.trans ?_ h3))
  rw [lintegral_prod _ m0.aemeasurable]
  refine lintegral_congr fun r => ?_
  exact lintegral_const_mul (wt q y r) (f := fun Y : HField => Φ (S04L2.fwdT y (Lev.lastVisit r y, r), Y)) (hΦ.comp measurable_prodMk_left)

end MoT.S22G7A
