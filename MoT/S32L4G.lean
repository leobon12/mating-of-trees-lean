import MoT.S32L4F
import MoT.S32L4E

/-!
# 32.L4, part G: the occupation of the running supremum, the identity

`E ∫ G(cut Y S_t, S_t) rho(dt) = λ ∫_0^∞ E[e^{-qτ_a} G(cut Y a, a)] da`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {q l : ℝ}

/-- (level at the time `t`, `ω`). -/
def lev (Y : ℝ≥0 → Ω → ℝ) (r : ℝ≥0 × Ω) : ℝ × Ω := (supOn (path Y r.2) r.1, r.2)

/-- The law of (level, `ω`) at the exponential time. -/
def occ (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (q : ℝ) : Measure (ℝ × Ω) := ((rho q).prod P).map (lev Y)

/-- `λ da e^{-qτ_a} P(dω)`. -/
def lad (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (q l : ℝ) : Measure (ℝ × Ω) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod P).withDensity fun r => ENNReal.ofReal l * disc q (path Y r.2) r.1

omit [IsProbabilityMeasure P] in
theorem Proc.meas_lev (h : Proc 𝓕 Y P q l) : Measurable (lev Y) :=
  (meas_supOn (Z := fun r : ℝ≥0 × Ω => path Y r.2) (fun u => (h.meas u).comp measurable_snd) (fun r => (h.good r.2).cad)
    measurable_fst).prodMk measurable_snd

omit [IsProbabilityMeasure P] in
theorem Proc.meas_dens (h : Proc 𝓕 Y P q l) : Measurable fun r : ℝ × Ω => ENNReal.ofReal l * disc q (path Y r.2) r.1 :=
  (meas_disc h.q_pos (Z := fun r : ℝ × Ω => path Y r.2) (fun u => (h.meas u).comp measurable_snd) (fun r => (h.good r.2).cad)
    measurable_fst).const_mul _

theorem Proc.occ_eq_lad (h : Proc 𝓕 Y P q l) :
    (occ Y P q).trim (Ev_le (𝓕 := 𝓕) (Y := Y)) = (lad Y P q l).trim (Ev_le (𝓕 := 𝓕) (Y := Y)) := by
  have hrp := rho_prob h.q_pos
  have h1 : (occ Y P q) univ = 1 := by
    rw [occ, Measure.map_apply h.meas_lev .univ, preimage_univ, measure_univ]
  have h2 : (lad Y P q l) univ = 1 := by
    rw [lad, withDensity_apply _ .univ, Measure.restrict_univ, lintegral_prod _ h.meas_dens.aemeasurable]
    calc _ = ∫⁻ a in Ioi (0 : ℝ), ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((a - 0) * l))) :=
          setLIntegral_congr_fun measurableSet_Ioi fun a ha => by
            dsimp only
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, h.laplace a (mem_Ioi.1 ha).le, sub_zero]
      _ = 1 := by rw [lintegral_level h.l_pos]; simp
  have : IsFiniteMeasure ((occ Y P q).trim (Ev_le (𝓕 := 𝓕) (Y := Y))) :=
    @isFiniteMeasure_trim _ _ _ _ Ev_le ⟨by rw [h1]; exact ENNReal.one_lt_top⟩
  refine @ext_of_generate_finite _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ _ (Ev 𝓕 Y) rfl isPiSystem_Ev this ?_ ?_
  · intro B hB
    have hBm : MeasurableSet[MeasurableSpace.generateFrom (Ev 𝓕 Y)] B := MeasurableSpace.measurableSet_generateFrom hB
    have hBm' : MeasurableSet B := Ev_le B hBm
    rw [trim_measurableSet_eq _ hBm, trim_measurableSet_eq _ hBm]
    obtain ⟨b, s, A, hb, hA, hAb, rfl⟩ := hB
    have hA' : MeasurableSet A := 𝓕.le s A hA
    have e1 : (occ Y P q) (Ioi b ×ˢ A) = ∫⁻ ω in A, disc q (path Y ω) b ∂P := by
      rw [occ, Measure.map_apply h.meas_lev hBm', Measure.prod_apply_symm (h.meas_lev hBm'), ← lintegral_indicator hA']
      refine lintegral_congr fun ω => ?_
      by_cases hω : ω ∈ A
      · rw [indicator_of_mem hω, disc]
        congr 1
        ext t
        simp [lev, hω]
      · rw [indicator_of_notMem hω]
        convert! measure_empty (μ := rho q)
        ext t
        simp [lev, hω]
    have e2 : (lad Y P q l) (Ioi b ×ˢ A) = ∫⁻ a in Ioi b, ∫⁻ ω in A, ENNReal.ofReal l * disc q (path Y ω) a ∂P := by
      rw [lad, withDensity_apply _ hBm', ← Measure.prod_restrict, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi,
        max_eq_left hb, lintegral_prod _ h.meas_dens.aemeasurable]
    have hY := h.meas s
    have hm : Measurable fun r : ℝ × Ω => ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((r.1 - Y s r.2) * l))) := by fun_prop
    rw [e1, e2, h.markov hA fun ω hω => (hAb ω hω).le]
    symm
    calc _ = ∫⁻ a in Ioi b, ENNReal.ofReal (Real.exp (-q * s)) *
            ∫⁻ ω in A, ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((a - Y s ω) * l))) ∂P :=
          setLIntegral_congr_fun measurableSet_Ioi fun a ha => by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              h.markov hA fun ω hω => (hAb ω hω).le.trans (mem_Ioi.1 ha).le]
            ring
      _ = ENNReal.ofReal (Real.exp (-q * s)) *
            ∫⁻ ω in A, (∫⁻ a in Ioi b, ENNReal.ofReal l * ENNReal.ofReal (Real.exp (-((a - Y s ω) * l)))) ∂P := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_lintegral_swap hm.aemeasurable]
      _ = _ := by simp only [lintegral_level h.l_pos]
  · rw [trim_measurableSet_eq _ (@MeasurableSet.univ _ (MeasurableSpace.generateFrom (Ev 𝓕 Y))),
      trim_measurableSet_eq _ (@MeasurableSet.univ _ (MeasurableSpace.generateFrom (Ev 𝓕 Y))), h1, h2]

theorem aux_pair {β : Type*} [MeasurableSpace β] {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) {f : β → ℝ≥0 → ℝ} {g : β → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun x => G (f x, g x) := hG.comp (hf.prodMk hg)

/-- **The occupation of the running supremum.** -/
theorem Proc.forward (h : Proc 𝓕 Y P q l) {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ t, ∫⁻ ω, G (cut (path Y ω) (supOn (path Y ω) t), supOn (path Y ω) t) ∂P ∂rho q =
      ENNReal.ofReal l * ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ω, disc q (path Y ω) a * G (cut (path Y ω) a, a) ∂P := by
  have hrp := rho_prob h.q_pos
  set g : ℝ × Ω → ℝ≥0∞ := fun r => G (cut (path Y r.2) r.1, max r.1 0) with hg
  have hgm : Measurable[MeasurableSpace.generateFrom (Ev 𝓕 Y)] g :=
    @aux_pair _ (MeasurableSpace.generateFrom (Ev 𝓕 Y)) _ hG _ _ (meas_cut_Ev h.good h.adapted) (meas_level h.good)
  have hgm' : Measurable g := hgm.mono Ev_le le_rfl
  have hsup : ∀ t ω, 0 ≤ supOn (path Y ω) t := fun t ω => by
    have := le_supOn (h.good ω).cad (u := 0) (s := t) zero_le
    rwa [(h.good ω).zero] at this
  have e1 : ∫⁻ r, g r ∂occ Y P q = ∫⁻ t, ∫⁻ ω, G (cut (path Y ω) (supOn (path Y ω) t), supOn (path Y ω) t) ∂P ∂rho q := by
    rw [occ, lintegral_map hgm' h.meas_lev, lintegral_prod (fun r => g (lev Y r)) (hgm'.comp h.meas_lev).aemeasurable]
    refine lintegral_congr fun t => lintegral_congr fun ω => ?_
    simp only [hg, lev, max_eq_left (hsup t ω)]
  have e2 : ∫⁻ r, g r ∂lad Y P q l = ENNReal.ofReal l * ∫⁻ a in Ioi (0 : ℝ), ∫⁻ ω, disc q (path Y ω) a * G (cut (path Y ω) a, a) ∂P := by
    rw [lad, lintegral_withDensity_eq_lintegral_mul _ h.meas_dens hgm', lintegral_prod _ (h.meas_dens.mul hgm').aemeasurable,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun ω => ?_
    simp only [hg, Pi.mul_apply, max_eq_left (mem_Ioi.1 ha).le, mul_assoc]
  rw [← e1, ← e2, ← lintegral_trim Ev_le hgm, ← lintegral_trim Ev_le hgm, h.occ_eq_lad]

end MoT.S32L4
