import MoT.S32L4C

/-!
# 32.L4, part E: independence from the past, and the passage of a level after a fixed time

`disc q y a` is `e^{-qτ_a}`, the discount at the passage of the level `a`. By the independence of the increments after `s` its mean on an
event of the past of `s`, on which the level is not yet reached, is `e^{-qs} E e^{-λ(a - Y_s)}`, with `λ = q^{1/p}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Independence**, for functions of a càdlàg path. -/
theorem indep_split {Θ : Type*} {𝓖 mΘ : MeasurableSpace Θ} {P : Measure Θ} [IsProbabilityMeasure P] (h𝓖 : 𝓖 ≤ mΘ) {W W' : Θ → ℝ≥0 → ℝ} (hW : Measurable W) (hc : ∀ ω, IsCadlag (W ω))
    (hc' : ∀ ω, IsCadlag (W' ω)) (hid : IdentDistrib W W' P P) (hind : Indep 𝓖 (MeasurableSpace.comap W MeasurableSpace.pi) P)
    {H : CadPath ℝ × ℝ → ℝ≥0∞} (hH : Measurable H) {f : Θ → ℝ≥0∞} (hf : Measurable[𝓖] f) {u : Θ → ℝ} (hu : Measurable[𝓖] u) :
    ∫⁻ ω, f ω * H (⟨W ω, hc ω⟩, u ω) ∂P = ∫⁻ ω, f ω * ∫⁻ ω', H (⟨W' ω', hc' ω'⟩, u ω) ∂P ∂P := by
  set w : Θ → CadPath ℝ := fun ω => ⟨W ω, hc ω⟩ with hw
  have hwm : Measurable w := hW.subtype_mk
  have hfu : Measurable[𝓖] fun ω => (f ω, u ω) := hf.prodMk hu
  have hfu' : Measurable fun ω => (f ω, u ω) := hfu.mono h𝓖 le_rfl
  have hi : IndepFun (fun ω => (f ω, u ω)) w P := by
    refine (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) hfu.comap_le)
    rintro _ ⟨A, ⟨B, hB, rfl⟩, rfl⟩
    exact ⟨B, hB, rfl⟩
  have hlaw : ∀ x : ℝ, ∫⁻ ω', H (w ω', x) ∂P = ∫⁻ ω', H (⟨W' ω', hc' ω'⟩, x) ∂P := by
    intro x
    have hW'a : AEMeasurable (fun ω' => (⟨W' ω', hc' ω'⟩ : CadPath ℝ)) P := hid.aemeasurable_snd.subtype_mk
    have hx : Measurable fun e : CadPath ℝ => H (e, x) := hH.comp measurable_prodMk_right
    have hmap : P.map w = P.map fun ω' => (⟨W' ω', hc' ω'⟩ : CadPath ℝ) := by
      refine Measure.ext fun A hA => ?_
      obtain ⟨B, hB, rfl⟩ := hA
      rw [Measure.map_apply_of_aemeasurable hwm.aemeasurable (measurable_subtype_coe hB),
        Measure.map_apply_of_aemeasurable hW'a (measurable_subtype_coe hB)]
      exact hid.measure_mem_eq hB
    rw [← lintegral_map hx hwm, hmap, lintegral_map' hx.aemeasurable hW'a]
  have hF : Measurable fun r : (ℝ≥0∞ × ℝ) × CadPath ℝ => r.1.1 * H (r.2, r.1.2) :=
    (measurable_fst.comp measurable_fst).mul (hH.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
  have e1 : ∫⁻ ω, f ω * H (w ω, u ω) ∂P = ∫⁻ r, r.1.1 * H (r.2, r.1.2) ∂(P.map fun ω => ((f ω, u ω), w ω)) :=
    (lintegral_map hF (hfu'.prodMk hwm)).symm
  rw [e1, (indepFun_iff_map_prod_eq_prod_map_map hfu'.aemeasurable hwm.aemeasurable).1 hi, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' hfu']
  refine lintegral_congr fun ω => ?_
  dsimp only
  have h2 : Measurable fun e : CadPath ℝ => H (e, u ω) := hH.comp measurable_prodMk_right
  rw [lintegral_const_mul _ h2, lintegral_map h2 hwm, hlaw]

/-- The discount at the passage of the level `a`: the mass of the times at which the running supremum is above `a`. -/
def disc (q : ℝ) (y : ℝ≥0 → ℝ) (a : ℝ) : ℝ≥0∞ := rho q {t | a < supOn y t}

section Meas
variable {α : Type*} [MeasurableSpace α] {Z : α → ℝ≥0 → ℝ}

theorem meas_disc {q : ℝ} (hq : 0 < q) (hZ : ∀ u, Measurable fun a => Z a u) (hc : ∀ a, IsCadlag (Z a)) {b : α → ℝ}
    (hb : Measurable b) : Measurable fun a => disc q (Z a) (b a) := by
  have := rho_prob hq
  have h1 : MeasurableSet {r : α × ℝ≥0 | b r.1 < supOn (Z r.1) r.2} :=
    measurableSet_lt (hb.comp measurable_fst)
      (meas_supOn (Z := fun r : α × ℝ≥0 => Z r.1) (fun u => (hZ u).comp measurable_fst) (fun r => hc r.1) measurable_snd)
  exact measurable_measure_prodMk_left h1

theorem measSet_passage {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (a : ℝ) : MeasurableSet {t | a < supOn y t} :=
  measurableSet_lt measurable_const (supOn_mono hy).measurable

end Meas

variable {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- What is used of the process from here on: all paths are good, the increments after `s` are independent of the past and have the law
of the path, and `E e^{-qτ_a} = e^{-aλ}`. -/
structure Proc (𝓕 : Filtration ℝ≥0 mΩ) (Y : ℝ≥0 → Ω → ℝ) (P : Measure Ω) (q l : ℝ) : Prop where
  good : ∀ ω, Good (path Y ω)
  adapted : ∀ t, Measurable[𝓕 t] (Y t)
  indep : ∀ t, Indep (𝓕 t) (MeasurableSpace.comap (fun ω (u : ℝ≥0) => Y (t + u) ω - Y t ω) MeasurableSpace.pi) P
  law : ∀ t, IdentDistrib (fun ω (u : ℝ≥0) => Y (t + u) ω - Y t ω) (path Y) P P
  q_pos : 0 < q
  l_pos : 0 < l
  laplace : ∀ x : ℝ, 0 ≤ x → ∫⁻ ω, disc q (path Y ω) x ∂P = ENNReal.ofReal (Real.exp (-(x * l)))

variable {q l : ℝ}

omit [IsProbabilityMeasure P] in
theorem Proc.meas (h : Proc 𝓕 Y P q l) (t : ℝ≥0) : Measurable (Y t) := (h.adapted t).mono (𝓕.le t) le_rfl

theorem Proc.markov (h : Proc 𝓕 Y P q l) {s : ℝ≥0} {A : Set Ω} (hA : MeasurableSet[𝓕 s] A) {a : ℝ}
    (ha : ∀ ω ∈ A, supOn (path Y ω) s ≤ a) :
    ∫⁻ ω in A, disc q (path Y ω) a ∂P =
      ENNReal.ofReal (Real.exp (-q * s)) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-((a - Y s ω) * l))) ∂P := by
  have hA' : MeasurableSet A := 𝓕.le s A hA
  have hH : Measurable fun r : CadPath ℝ × ℝ => disc q r.1.1 r.2 :=
    meas_disc h.q_pos (Z := fun r : CadPath ℝ × ℝ => r.1.1)
      (fun u => (measurable_pi_apply u).comp (measurable_subtype_coe.comp measurable_fst)) (fun r => r.1.2) measurable_snd
  have h1 := indep_split (𝓕.le s) (W := fun ω (u : ℝ≥0) => Y (s + u) ω - Y s ω) (W' := path Y)
    (measurable_pi_iff.2 fun u => (h.meas _).sub (h.meas _)) (fun ω => cad_shift (h.good ω).cad s) (fun ω => (h.good ω).cad)
    (h.law s) (h.indep s) hH (f := A.indicator fun _ => 1) (by exact Measurable.indicator measurable_const hA) (u := fun ω => a - Y s ω)
    ((h.adapted s).const_sub a)
  have hind : ∀ f : Ω → ℝ≥0∞, ∫⁻ ω in A, f ω ∂P = ∫⁻ ω, A.indicator (fun _ => 1) ω * f ω ∂P := fun f => by
    rw [← lintegral_indicator hA']
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ A <;> simp [hω]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc _ = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-q * s)) * disc q (fun u => Y (s + u) ω - Y s ω) (a - Y s ω) ∂P :=
        setLIntegral_congr_fun hA' fun ω hω =>
          rho_passage_shift (h.good ω).cad h.q_pos (ha ω hω) (measSet_passage (h.good ω).cad a)
    _ = ENNReal.ofReal (Real.exp (-q * s)) * ∫⁻ ω in A, disc q (fun u => Y (s + u) ω - Y s ω) (a - Y s ω) ∂P :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (Real.exp (-q * s)) * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-((a - Y s ω) * l))) ∂P := by
        congr 1
        rw [hind, hind]
        refine h1.trans (lintegral_congr fun ω => ?_)
        by_cases hω : ω ∈ A
        · congr 1
          exact h.laplace _ (sub_nonneg.2 ((le_supOn (h.good ω).cad le_rfl).trans (ha ω hω)))
        · simp [hω]
    _ = _ := (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm

end MoT.S32L4
