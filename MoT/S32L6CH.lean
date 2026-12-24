import MoT.S32L6CF

/-!
# 32.L6c, part H: the density above a positive level; sets which cover the coded points
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev

variable {p : ℝ} {𝓓 : Type*} [MeasurableSpace 𝓓]

theorem leb_Iic (v : ℝ≥0) : leb (Iic v) < ⊤ := by
  rw [leb, Measure.map_apply measurable_real_toNNReal measurableSet_Iic,
    Measure.restrict_apply (measurable_real_toNNReal measurableSet_Iic)]
  refine (measure_mono (t := Icc (0 : ℝ) v) fun x hx => ⟨hx.2, ?_⟩).trans_lt measure_Icc_lt_top
  exact Real.toNNReal_le_iff_le_coe.1 hx.1

/-- The part of the intensity above a positive level is finite. -/
theorem density_lt_top (hp : 1 < p) {ε : ℝ} (hε : 0 < ε) :
    ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (cStable p * (a + d) ^ (-1 - p)) * (if ε < a + d then 1 else 0) < ⊤ := by
  let G : ℝ → ℝ := fun x => (x + ε) ^ (-(1 + p) / 2) * (1 / 2 : ℝ) ^ (-(1 + p) / 2)
  have hs : -(1 + p) / 2 < -1 := by linarith
  have hG : IntegrableOn G (Ioi 0) := (integrableOn_add_rpow_Ioi_of_lt hs (by linarith)).mul_const _
  have hGl : ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (G x) < ⊤ := hG.lintegral_lt_top
  have hG0 : ∀ x, 0 < x → 0 ≤ G x := fun x hx => by positivity
  have hGe : ∀ x, 0 < x → ∀ z, (x + ε) / 2 ≤ z → z ^ (-(1 + p) / 2) ≤ G x := fun x hx z hz => by
    have h1 : G x = ((x + ε) / 2) ^ (-(1 + p) / 2) := by
      rw [div_eq_mul_one_div (x + ε) 2, Real.mul_rpow (by positivity) (by norm_num)]
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) hz (by linarith)
  calc _ ≤ ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (cStable p) * ENNReal.ofReal (G a) * ENNReal.ofReal (G d) := by
        refine setLIntegral_mono' measurableSet_Ioi fun a ha => setLIntegral_mono' measurableSet_Ioi fun d hd => ?_
        have ha' : 0 < a := ha
        have hd' : 0 < d := hd
        split_ifs with h
        · have h0 : 0 < a + d := by positivity
          have e : (a + d) ^ (-1 - p) = (a + d) ^ (-(1 + p) / 2) * (a + d) ^ (-(1 + p) / 2) := by
            rw [← Real.rpow_add h0]; congr 1; ring
          have h1 := hGe a ha' (a + d) (by linarith)
          have h2 := hGe d hd' (a + d) (by linarith)
          rw [mul_one, ENNReal.ofReal_mul' (by positivity), e, mul_assoc, ← ENNReal.ofReal_mul (hG0 a ha')]
          gcongr
        · simp
    _ = ENNReal.ofReal (cStable p) * (∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (G x)) * ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (G x) := by
        have hm : Measurable fun x => ENNReal.ofReal (G x) := by fun_prop
        simp only [lintegral_const_mul _ hm]
        rw [lintegral_mul_const _ (hm.const_mul _), lintegral_const_mul _ hm]
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hGl) hGl

/-- Sets of finite intensity which cover the space of coded points. -/
def lvl (n : ℕ) : Set (Pt 𝓓) := {s | s.1 ≤ n ∧ 1 / ((n : ℝ) + 1) < s.2.1 + s.2.2.1} ∪ {s | s.2.1 + s.2.2.1 ≤ 0}

theorem measurableSet_lvl (n : ℕ) : MeasurableSet (lvl n : Set (Pt 𝓓)) := by
  have h1 : Measurable fun s : Pt 𝓓 => s.1 := by fun_prop
  have h2 : Measurable fun s : Pt 𝓓 => s.2.1 + s.2.2.1 := by fun_prop
  exact ((measurableSet_le h1 measurable_const).inter (measurableSet_lt measurable_const h2)).union (measurableSet_le h2 measurable_const)

omit [MeasurableSpace 𝓓] in
theorem iUnion_lvl : ⋃ n, (lvl n : Set (Pt 𝓓)) = univ := by
  refine eq_univ_of_forall fun s => ?_
  rcases le_or_gt (s.2.1 + s.2.2.1) 0 with h | h
  · exact mem_iUnion.2 ⟨0, Or.inr h⟩
  · obtain ⟨a, ha⟩ := exists_nat_ge s.1
    obtain ⟨b, hb⟩ := exists_nat_one_div_lt h
    refine mem_iUnion.2 ⟨max a b, Or.inl ⟨ha.trans (by exact_mod_cast le_max_left a b), lt_of_le_of_lt ?_ hb⟩⟩
    have : (b : ℝ) ≤ (max a b : ℕ) := by exact_mod_cast le_max_right a b
    gcongr

end MoT.S32L6C
