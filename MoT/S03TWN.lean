import MoT.Pf.S24_N7d
import MoT.S04B2H

/-!
# 24.N7: the split of the Brownian motion with drift at its maximum, from 4.B2

`N7Split a` is 4.B2 (b) at the level `r = 0` (`S04B2.map_ch`): the excursions with maximum `m ≥ 0` have total mass one, and the path seen from its first hit
of zero is, to the right, `√2 B - a t`. The first hit is minus the last visit of the left half to `m`; so the right part is the glued path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S03TWN

open Pf.S24_N7

/-- The path on the line, restricted to `[0, oo)`. -/
def rst (f : C(ℝ, ℝ)) : HalfPath := ⟨fun t => f t, by fun_prop⟩

theorem meas_rst : Measurable rst := by
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t => (continuous_eval_const (t : ℝ)).measurable

/-- The measurable version of the glued path. -/
def G (a : ℝ) (q : ((Fin 3 → HalfPath) × (Fin 3 → HalfPath)) × ℝ) : HalfPath :=
  rst (S04B2.two 0 (S04B2.pt (q.2 - 0, S04B2.cp 2 a q.1.1, S04B2.cp 2 a q.1.2)))

theorem meas_G (a : ℝ) : Measurable (G a) := by
  refine meas_rst.comp ((S04B2.continuous_two 0).measurable.comp (S04B2.measurable_pt.comp ?_))
  exact (measurable_snd.sub_const 0).prodMk (((S04B2.measurable_cp 2 a).comp measurable_fst.fst).prodMk
    ((S04B2.measurable_cp 2 a).comp measurable_fst.snd))

theorem ae_good {a : ℝ} (ha : 0 < a) :
    ∀ᵐ b ∂pi3, (∀ m : ℝ, 0 < m → S04B2.GoodHalf m (S04B2.cp 2 a b)) :=
  (S04B2.mp_cp 2 a).quasiMeasurePreserving.ae (S04B2.ae_goodHalf two_pos ha)

theorem splitPath_eq {a m : ℝ} (hm : 0 < m) {b1 b2 : Fin 3 → HalfPath} (h1 : ∀ m : ℝ, 0 < m → S04B2.GoodHalf m (S04B2.cp 2 a b1))
    (h2 : ∀ m : ℝ, 0 < m → S04B2.GoodHalf m (S04B2.cp 2 a b2)) : splitPath a ((b1, b2), m) = G a ((b1, b2), m) := by
  have z1 : condPos 2 a b1 0 = 0 := (h1 1 one_pos).zero
  have z2 : condPos 2 a b2 0 = 0 := (h2 1 one_pos).zero
  obtain ⟨p0, -, p2⟩ := S04B2.first_hit_path (m := m) (r := 0) (h1 (m - 0) (by linarith)) (h2 1 one_pos).zero
  rw [p0] at p2
  have hL : Lev.lastVisit (S04B2.cp 2 a b1) (m - 0) = lastAt 2 a b1 m := by rw [sub_zero]; rfl
  rw [hL] at p2
  set L := lastAt 2 a b1 m
  have key : (fun t : ℝ≥0 => if t ≤ L then m - condPos 2 a b1 (L - t) else m - condPos 2 a b2 (t - L)) = G a ((b1, b2), m) := by
    funext t
    refine Eq.trans ?_ (p2 t)
    split_ifs with h
    · have h' : (t : ℝ) ≤ L := by exact_mod_cast h
      rw [S04B2.two_left z2 (by linarith)]
      have e : (-(-(L : ℝ) + t)).toNNReal = L - t := by rw [NNReal.sub_def]; congr 1; ring
      rw [e]; rfl
    · have h' : (L : ℝ) < t := by exact_mod_cast not_le.1 h
      rw [S04B2.two_right z1 (by linarith)]
      have e : (-(L : ℝ) + t).toNNReal = t - L := by rw [NNReal.sub_def]; congr 1; ring
      rw [e]; rfl
  show toH (fun t : ℝ≥0 => if t ≤ L then m - condPos 2 a b1 (L - t) else m - condPos 2 a b2 (t - L)) = _
  rw [key]
  unfold toH
  rw [dite_eq_left (G a ((b1, b2), m)).continuous]
  rfl

/-- **24.N7, the input**: two independent copies of `R^{2,a}`, glued at an `Exp(a)` maximum, form a Brownian motion of variance rate two with drift `-a`. -/
theorem n7Split (a : ℝ) (ha : 0 < a) : N7Split a := by
  have hm0 : ∀ᵐ m ∂(maxInt 2 a).restrict (Ici 0), 0 < m := by
    have h2 : ∀ᵐ m ∂maxInt 2 a, m ≠ 0 := withDensity_absolutelyContinuous _ _ (Measure.ae_ne volume 0)
    filter_upwards [ae_restrict_mem measurableSet_Ici, ae_restrict_of_ae h2] with m hm hne
    exact lt_of_le_of_ne hm (Ne.symm hne)
  have hae : splitPath a =ᵐ[splitLaw a] G a := by
    have g1 := (Measure.quasiMeasurePreserving_fst (μ := pi3) (ν := pi3)).ae (ae_good ha)
    have g2 := (Measure.quasiMeasurePreserving_snd (μ := pi3) (ν := pi3)).ae (ae_good ha)
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := pi3.prod pi3) (ν := (maxInt 2 a).restrict (Ici 0))).ae (g1.and g2),
      (Measure.quasiMeasurePreserving_snd (μ := pi3.prod pi3) (ν := (maxInt 2 a).restrict (Ici 0))).ae hm0] with ⟨⟨b1, b2⟩, m⟩ h hm
    exact splitPath_eq hm h.1 h.2
  have hdm : Measurable (driftW a) := by
    rw [ContinuousMap.measurable_iff_eval]
    exact fun t => ((continuous_eval_const t).measurable.const_mul _).sub_const _
  refine ⟨?_, ⟨(meas_G a).aemeasurable.congr hae.symm, hdm.aemeasurable, ?_⟩⟩
  · filter_upwards [ae_good ha] with b hb s hs using (hb 1 one_pos).pos s hs
  rw [Measure.map_congr hae]
  have hp : MeasurePreserving (fun q : TwoSided × ℝ => (q.1.2, q.2)) (twoSided.prod ((maxInt 2 a).restrict (Ici 0))) (splitLaw a) :=
    (measurePreserving_snd (μ := MoT.wiener) (ν := pi3.prod pi3)).prod (MeasurePreserving.id _)
  rw [← hp.map_eq, Measure.map_map (meas_G a) hp.measurable]
  have e1 : (G a ∘ fun q : TwoSided × ℝ => (q.1.2, q.2)) = rst ∘ S04B2.ch 2 a 0 := rfl
  rw [e1, ← Measure.map_map meas_rst (S04B2.measurable_ch 2 a 0), ← S04B2.excM_restrict, S04B2.map_ch two_pos ha 0]
  have hc : ENNReal.ofReal (Real.exp (-(2 * a * 0 / 2))) = 1 := by simp
  have hq : MeasurePreserving (fun b : TwoSided => b.1) twoSided MoT.wiener := measurePreserving_fst
  have hfd : (fun b : TwoSided => toR (firstDown 2 a 0 b)) =ᵐ[twoSided] fun b => S04B2.two 0 (S04B2.fd 2 a b) := by
    filter_upwards [S04B2.ae_twoSided two_pos ha] with b hb using S04B2.toR_firstDown 0 hb.1 hb.2.2.1
  have hmt : Measurable fun b : TwoSided => S04B2.two 0 (S04B2.fd 2 a b) :=
    (S04B2.continuous_two 0).measurable.comp (S04B2.mp_fd 2 a).measurable
  rw [hc, one_smul, Measure.map_congr hfd, Measure.map_map meas_rst hmt, ← hq.map_eq, Measure.map_map hdm hq.measurable]
  refine Measure.map_congr ?_
  filter_upwards [S04B2.ae_twoSided two_pos ha] with b hb
  ext t
  show S04B2.two 0 (S04B2.fd 2 a b) (t : ℝ) = √2 * b.1 t - a * t
  have z : (S04B2.fd 2 a b).2 0 = 0 := hb.2.2.1
  rw [S04B2.two_right z t.coe_nonneg, Real.toNNReal_coe]
  show 0 - (0 + √2 * -b.1 t + a * (t : ℝ)) = _
  ring

/-- **24.N7 (c)** without hypothesis: the lifted measure is the integral of the shifted bead paths. -/
theorem n7_bead (a : ℝ) (ha : 0 < a) :
    liftLaw a = ((beadRad a).prod volume).map fun p => toR fun x => p.1 (x + p.2) :=
  n7_bead_of a ha (n7Split a ha)

end MoT.S03TWN
