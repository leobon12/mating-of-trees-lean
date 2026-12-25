import MoT.S04L4D

/-!
# From the last-zero chart back to the first-hit chart

`recL` shifts the radial path of the first-hit chart to its last zero. The path is recovered from the shifted one by the shift to its first
zero, `recF (recL f) = f` (`recF_recL`). So `recF` carries the law of the radial path in the last-zero chart to the one in the first-hit
chart (`mp_recF`); the shift is a function of the path alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.S04L4
open scoped NNReal ENNReal Real

namespace MoT.S23Z

/-- The first zero of a path which is negative near `-∞`, if it is not positive. -/
def fz (f : C(ℝ, ℝ)) : ℝ := -(Lev.lastVisit (halves f).2 0 : ℝ)

theorem measurable_fz : Measurable fz :=
  (measurable_coe_nnreal_real.comp ((S04L2.measurable_lastVisit 0).comp (measurable_snd.comp measurable_halves))).neg

/-- The path seen from its first zero. -/
def recF (f : C(ℝ, ℝ)) : C(ℝ, ℝ) := shR (fz f, 0, f)

theorem measurable_recF : Measurable recF :=
  continuous_shR.measurable.comp (measurable_fz.prodMk (measurable_const.prodMk measurable_id))

theorem recF_apply (f : C(ℝ, ℝ)) (x : ℝ) : recF f x = f (fz f + x) := sub_zero _

theorem recL_apply (f : C(ℝ, ℝ)) (x : ℝ) : recL f x = f (lz f + x) := sub_zero _

theorem fz_recL {p r : HalfPath} (h : Gd p r) : fz (recL (two (p, r))) = -lz (two (p, r)) := by
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = Lev.lastVisit (halves (two (p, r))).1 0 := ⟨_, rfl⟩
  have hz : lz (two (p, r)) = (Z : ℝ) := by rw [hZ]; rfl
  have key : IsGreatest {t : ℝ≥0 | (halves (recL (two (p, r)))).2 t = 0} Z := by
    have e : ∀ t : ℝ≥0, (halves (recL (two (p, r)))).2 t = -two (p, r) (Z - t) := fun t => by
      show -recL (two (p, r)) (-(t : ℝ)) = _
      rw [recL_apply, hz, sub_eq_add_neg]
    refine ⟨?_, fun t ht => ?_⟩
    · show (halves (recL (two (p, r)))).2 Z = 0
      rw [e, sub_self, two_nonneg h.r0 le_rfl, Real.toNNReal_zero, h.p0, neg_zero]
    · by_contra hlt
      have h1 : (Z : ℝ) - t < 0 := sub_neg.2 (NNReal.coe_lt_coe.2 (not_le.1 hlt))
      have h2 := h.pos (-((Z : ℝ) - t)).toNNReal (Real.toNNReal_pos.2 (neg_pos.2 h1))
      have h3 : (halves (recL (two (p, r)))).2 t = 0 := ht
      rw [e, two_nonpos h.p0 h1.le, neg_neg] at h3
      exact h2.ne' h3
  have h4 : Lev.lastVisit (halves (recL (two (p, r)))).2 0 = Z := key.csSup_eq
  rw [fz, h4, hz]

theorem recF_recL {p r : HalfPath} (h : Gd p r) : recF (recL (two (p, r))) = two (p, r) := by
  ext x
  rw [recF_apply, recL_apply, fz_recL h]
  congr 1
  ring

variable {v d : ℝ}

/-- **The last-zero chart seen from its first zero is the first-hit chart.** -/
theorem mp_recF (hv : 0 < v) (hd : 0 < d) : MeasurePreserving recF (radZ v d) (radF v d) := by
  refine ⟨measurable_recF, ?_⟩
  rw [← (mp_recL hv hd).map_eq, Measure.map_map measurable_recF measurable_recL]
  have h : recF ∘ recL =ᵐ[radF v d] id := by
    have hS : MeasurableSet {f : C(ℝ, ℝ) | (recF ∘ recL) f = id f} :=
      measurableSet_eq_fun (measurable_recF.comp measurable_recL) measurable_id
    rw [radF]
    refine (ae_map_iff measurable_two.aemeasurable hS).2 ?_
    exact (ae_Gd hv hd.le).mono fun q hq => recF_recL hq
  exact (Measure.map_congr h).trans Measure.map_id

end MoT.S23Z
