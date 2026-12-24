import MoT.S04L4H
import MoT.Pf.S17_N17_5g

/-!
# S17BS, first part: the cone plus a constant, in its own frame

`T` (of `Pf.S17_N17_5f`) is the first zero of the radial part, a Borel function of the field. `nrm γ (c, g)` is the field `g + c` in the
frame `e^T`. For each `c` it keeps the law of the cone of weight `4 - γ²` (`nrm_law`). This is `GEN.cone_shift` with its factor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S17BS

open MoT.Anc MoT.S04L4 MoT.Pf.S17_N17_5f

/-- The frame of `g + c`. -/
def frm (γ : ℝ) (p : ℝ × PlaneField) : ℝ := T γ (shift p.2 p.1)

/-- The field `g + c` in its frame. -/
def nrm (γ : ℝ) (p : ℝ × PlaneField) : PlaneField := act γ (frm γ p) 0 (shift p.2 p.1)

theorem measurable_shift2 : Measurable fun p : ℝ × PlaneField => shift p.2 p.1 := by
  refine Lib.N2_3R.measurable_fld_iff.2 fun φ => ?_
  simp only [shift_apply]
  exact ((Lib.N25_2.measurable_eval φ).comp measurable_snd).add (measurable_fst.mul_const _)

theorem measurable_frm (γ : ℝ) : Measurable (frm γ) := (measurable_T γ).comp measurable_shift2

attribute [local irreducible] act frm IGBlueprint.shift in
theorem measurable_nrm (γ : ℝ) : Measurable (nrm γ) := by
  have h : Measurable fun p : ℝ × PlaneField => ((frm γ p, (0 : ℂ)), shift p.2 p.1) :=
    ((measurable_frm γ).prodMk measurable_const).prodMk measurable_shift2
  exact Measurable.comp (g := fun p : (ℝ × ℂ) × PlaneField => act γ p.1.1 p.1.2 p.2) (measurable_act γ) h

theorem act_eq (γ r : ℝ) (g : PlaneField) : act γ r 0 g = chg γ ⊤ (mulChart (Real.exp r)) g := by
  unfold act
  congr 1
  funext z
  simp [sim, mulChart]

theorem act_neg (γ r : ℝ) (g : PlaneField) : act γ (-r) 0 (act γ r 0 g) = g := by
  rw [act_act, add_neg_cancel, mul_zero, add_zero, act_zero]

/-- Almost every sample of the first-hit chart has its first zero at the time `0`. -/
theorem ae_frame (γ : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    ∀ᵐ q ∂(radF 1 d).prod (gaussField ⊤ latC), Tme q.1 ∧ (∃ f, Good γ (fieldOf γ q) f) ∧ T γ (fieldOf γ q) = 0 := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_tme_F zero_le_one d),
    Measure.quasiMeasurePreserving_fst.ae (ae_radF one_pos hd),
    Measure.quasiMeasurePreserving_snd.ae MoT.Pf.S17_N17_5g.ae_all] with q h1 h2 h3
  obtain ⟨e, hG⟩ := h2
  have hL : IsLeast {x | q.1 x = 0} 0 := by
    have h := hG.isLeast 0
    rwa [hG.tau_zero, Prod.mk.eta, ← e] at h
  have hg : Good γ (fieldOf γ q) q.1 := by
    refine ⟨fun φ hφ _ => ?_, ⟨_, hL.1⟩, ⟨_, hL.2⟩⟩
    have e1 : fieldOf γ q = radField γ q.1 q.2 := ite_eq_left h1
    rw [e1, radField_apply γ h1, h3 φ hφ, zero_add, ← integral_const_mul,
      ← integral_sub (int_test h1 φ) ((int_test loc_log φ).const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    show _ = (_ - _) * _
    ring
  exact ⟨h1, ⟨_, hg⟩, by rw [T_eq hg]; exact hL.csInf_eq⟩

/-- **Adding a constant, in the frame of the new field, keeps the law of the cone.** -/
theorem nrm_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (c : ℝ) :
    (coneField γ (4 - γ ^ 2)).map (fun g => nrm γ (c, g)) = coneField γ (4 - γ ^ 2) := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set d := coneDrift γ (4 - γ ^ 2) with hdd
  have hd : 0 ≤ d := (coneDrift_pos hγ hW).le
  have hv : Lat ⊤ latC 1 := .cylinder
  have hF := measurable_fieldOf (U := (⊤ : Window)) γ
  have hs := mp_skew hv (mp_rec one_pos hd (-c)) (measurable_tau (-c))
  have hm : Measurable fun g : PlaneField => nrm γ (c, g) := (measurable_nrm γ).comp measurable_prodMk_left
  have hcone : coneField γ (4 - γ ^ 2) = ((radF 1 d).prod (gaussField ⊤ latC)).map (fieldOf γ) := (firstHit_law γ hv d).2
  rw [hcone, Measure.map_map hm hF]
  conv_rhs => rw [← hs.map_eq, Measure.map_map hF hs.measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_frame γ hd, hs.quasiMeasurePreserving.ae (ae_frame γ hd)] with q hq hq'
  obtain ⟨-, ⟨f, hf⟩, h0⟩ := hq'
  set k : PlaneField := fieldOf γ (rec (-c) q.1, dil ⊤ (tau (-c) q.1) q.2) with hk
  have e1 : act γ (tau (-c) q.1) 0 (shift (fieldOf γ q) c) = k := by
    have h := fieldOf_chart γ hv hq.1 (tau (-c) q.1) (-c) q.2
    rw [neg_neg] at h
    rw [act_eq]
    exact h
  have e2 : shift (fieldOf γ q) c = act γ (-tau (-c) q.1) 0 k := by rw [← e1, act_neg]
  have e3 : T γ (shift (fieldOf γ q) c) = tau (-c) q.1 := by
    rw [e2, (good_act hf).2, h0]; ring
  show act γ (T γ (shift (fieldOf γ q) c)) 0 (shift (fieldOf γ q) c) = k
  rw [e3, e1]

end MoT.S17BS
