import MoT.S32L4C
import MoT.S32L4D

/-!
# 32.L4, part H: the path read back at a fixed time

`back0 y t` is `backAt y t` with values instead of left limits. It is the functional `Psi t` of the reversed path `u ↦ y_t - y_{t-u}`, and
`Psi t` of the path stopped at `t` is `(cut y S_t, S_t)`. For almost every `t` the left limits change nothing at countably many ages.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev MoT.Sk31 MoT.S32L1A

/-- `backAt` with the values of the path in place of its left limits. -/
def back0 (y : ℝ≥0 → ℝ) (t s : ℝ≥0) : ℝ := if infOn y 0 t < infOn y (t - s) t then y (t - s) - infOn y 0 t else 0

/-- The supremum along the rational fractions of `[0,s]`. -/
def supQ (z : ℝ≥0 → ℝ) (s : ℝ≥0) : ℝ := ⨆ r : Q01, z (s * (r : ℚ≥0))

/-- (supremum minus the path until the supremum is reached, supremum) on `[0,t]`. -/
def Psi (t : ℝ≥0) (z : ℝ≥0 → ℝ) : (ℝ≥0 → ℝ) × ℝ :=
  (fun s => if supQ z (min s t) < supQ z t then supQ z t - z s else 0, supQ z t)

theorem measurable_supQ (s : ℝ≥0) : Measurable fun z : ℝ≥0 → ℝ => supQ z s := Measurable.iSup fun _ => measurable_pi_apply _

theorem measurable_Psi (t : ℝ≥0) : Measurable (Psi t) :=
  (measurable_pi_iff.2 fun s => Measurable.ite (measurableSet_lt (measurable_supQ _) (measurable_supQ _))
    ((measurable_supQ _).sub (measurable_pi_apply s)) measurable_const).prodMk (measurable_supQ t)

variable {y : ℝ≥0 → ℝ}

theorem Psi_stop (h : IsCadlag y) (t : ℝ≥0) : Psi t (fun u => y (min u t)) = (cut y (supOn y t), supOn y t) := by
  have h1 : ∀ s ≤ t, supQ (fun u => y (min u t)) s = supOn y s := fun s hs => by
    rw [supOn_eq h, supQ]
    refine iSup_congr fun r => ?_
    rw [min_eq_left ((mul_le_of_le_one_right zero_le r.2).trans hs)]
  refine Prod.ext (funext fun s => ?_) (h1 t le_rfl)
  simp only [Psi, cut, h1 t le_rfl, h1 _ (min_le_right s t)]
  rcases le_total s t with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, ite_eq_right (lt_irrefl _), ite_eq_right (not_lt.2 (supOn_mono h hs))]

theorem Psi_rev (h : IsCadlag y) (t : ℝ≥0) : Psi t (fun u => y t - y (t - u)) = (back0 y t, aboveInf y t) := by
  have h1 : ∀ s ≤ t, supQ (fun u => y t - y (t - u)) s = y t - infOn y (t - s) t := fun s hs => by
    have hle : ∀ r : Q01, y t - y (t - s * (r : ℚ≥0)) ≤ y t - infOn y (t - s) t := fun r =>
      sub_le_sub_left (infOn_le h ⟨tsub_le_tsub_left (mul_le_of_le_one_right zero_le r.2) t, tsub_le_self⟩) _
    have hb : BddAbove (range fun r : Q01 => y t - y (t - s * (r : ℚ≥0))) := ⟨_, by rintro _ ⟨r, rfl⟩; exact hle r⟩
    refine le_antisymm (ciSup_le hle) (sub_le_comm.1 (le_infOn tsub_le_self fun u hu => le_of_forall_gt fun c hc => ?_))
    obtain ⟨r, hr⟩ := exists_frac h hu (Iio_mem_nhds hc)
    have hr1 : (r : ℚ≥0) ≤ 1 := by exact_mod_cast r.2
    let r' : Q01 := ⟨1 - r, by exact_mod_cast tsub_le_self⟩
    have he : t - s * ((r' : ℚ≥0) : ℝ≥0) = t - s + (t - (t - s)) * ((r : ℚ≥0) : ℝ≥0) := by
      have h2 : ((r' : ℚ≥0) : ℝ≥0) = 1 - ((r : ℚ≥0) : ℝ≥0) := by
        rw [show (r' : ℚ≥0) = 1 - r from rfl]
        refine eq_tsub_of_add_eq ?_
        exact_mod_cast tsub_add_cancel_of_le hr1
      have h3 : s * (1 - ((r : ℚ≥0) : ℝ≥0)) ≤ t := (mul_le_of_le_one_right zero_le tsub_le_self).trans hs
      rw [h2, tsub_tsub_cancel_of_le hs]
      apply NNReal.coe_injective
      push_cast [NNReal.coe_sub h3, NNReal.coe_sub hs, NNReal.coe_sub r.2]
      ring
    have h4 := le_ciSup hb r'
    have h5 : y (t - s * ((r' : ℚ≥0) : ℝ≥0)) < c := he ▸ hr
    have h6 : y t - y (t - s * ((r' : ℚ≥0) : ℝ≥0)) ≤ supQ (fun u => y t - y (t - u)) s := h4
    linarith
  have ht := h1 t le_rfl
  rw [tsub_self] at ht
  refine Prod.ext (funext fun s => ?_) ht
  simp only [Psi, back0, ht, h1 _ (min_le_right s t)]
  have e : t - min s t = t - s := by
    rcases le_total s t with hs | hs
    · rw [min_eq_left hs]
    · rw [min_eq_right hs, tsub_self, tsub_eq_zero_of_le hs]
  rw [e]
  exact if_congr ⟨fun h => by linarith, fun h => by linarith⟩ (by ring) rfl

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}

/-- **Reversal at a fixed time.** -/
theorem back0_law (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, IsCadlag (path Y ω)) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hi : HasIndepIncrements Y P)
    (hs : ∀ s t, s ≤ t → IdentDistrib (fun ω => Y t ω - Y s ω) (Y (t - s)) P P) {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G)
    (t : ℝ≥0) : ∫⁻ ω, G (back0 (path Y ω) t, aboveInf (path Y ω) t) ∂P =
      ∫⁻ ω, G (cut (path Y ω) (supOn (path Y ω) t), supOn (path Y ω) t) ∂P := by
  have h := ((reversal hm h0 hi hs t).comp (hG.comp (measurable_Psi t))).lintegral_eq
  refine (lintegral_congr fun ω => ?_).trans (h.trans (lintegral_congr fun ω => ?_))
  · exact congrArg G (Psi_rev (hc ω) t).symm
  · exact congrArg G (Psi_stop (hc ω) t)

theorem countable_jumps (h : IsCadlag y) : {r | Function.leftLim y r ≠ y r}.Countable := by
  have : {r | Function.leftLim y r ≠ y r} ⊆ ⋃ n : ℕ × ℕ, {r : ℝ≥0 | r ≤ n.1 ∧ 1 / ((n.2 : ℝ) + 1) < |jump y r|} := by
    intro r hr
    have h1 : 0 < |jump y r| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hr))
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt h1
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact mem_iUnion.2 ⟨(n, m), hn, hm⟩
  exact (countable_iUnion fun n => (Pf.S27_F1.finite_jumps h (by positivity) _).countable).mono this

/-- Left limits change nothing under `rho q (dt) P(dω)`. -/
theorem backAt_law {q : ℝ} (hq : 0 < q) (hm : ∀ t, Measurable (Y t)) (hc : ∀ ω, IsCadlag (path Y ω)) (hn : ∀ ω, Nice (path Y ω))
    {G : (ℝ≥0 → ℝ) × ℝ → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, ∫⁻ t, G (backAt (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P =
      ∫⁻ ω, ∫⁻ t, G (back0 (path Y ω) t, aboveInf (path Y ω) t) ∂rho q ∂P := by
  have hrp := rho_prob hq
  set Z : Ω × ℝ≥0 → ℝ≥0 → ℝ := fun r => path Y r.1 with hZ
  have hZm : ∀ u, Measurable fun r => Z r u := fun u => (hm u).comp measurable_fst
  have hZc : ∀ r, IsCadlag (Z r) := fun r => hc r.1
  have hR : Measurable fun r : Ω × ℝ≥0 => aboveInf (Z r) r.2 := meas_aboveInf hZm hZc measurable_snd
  have hA : Measurable fun r : Ω × ℝ≥0 => backAt (Z r) r.2 := meas_backAt hZm hZc (fun r => hn r.1) measurable_snd
  have hI := meas_infOn hZm hZc (measurable_const (a := (0 : ℝ≥0))) measurable_snd fun _ => zero_le
  have hV : ∀ s : ℝ≥0, Measurable fun r : Ω × ℝ≥0 => Z r (r.2 - s) := fun s => meas_eval hZm hZc (measurable_snd.sub_const s)
  have hB : Measurable fun r : Ω × ℝ≥0 => back0 (Z r) r.2 := by
    refine measurable_pi_iff.2 fun s => ?_
    exact Measurable.ite (measurableSet_lt hI (meas_infOn hZm hZc (measurable_snd.sub_const s) measurable_snd fun _ => tsub_le_self))
      ((hV s).sub hI) measurable_const
  have hae : ∀ s, (fun r : Ω × ℝ≥0 => backAt (Z r) r.2 s) =ᵐ[P.prod (rho q)] fun r => back0 (Z r) r.2 s := by
    intro s
    have hL := meas_leftLim hZm hZc (measurable_snd.sub_const s)
    have hnull : (P.prod (rho q)) {r | Function.leftLim (Z r) (r.2 - s) ≠ Z r (r.2 - s)} = 0 := by
      refine (Measure.measure_prod_null (measurableSet_eq_fun hL (hV s)).compl).2 (.of_forall fun ω => ?_)
      have hsub : {t : ℝ≥0 | Function.leftLim (path Y ω) (t - s) ≠ path Y ω (t - s)} ⊆
          (fun r => s + r) '' {r | Function.leftLim (path Y ω) r ≠ path Y ω r} := by
        intro t ht
        refine ⟨t - s, ht, add_tsub_cancel_of_le ?_⟩
        by_contra hts
        simp only [mem_ofPred_eq, tsub_eq_zero_of_le (not_le.1 hts).le] at ht
        exact ht leftLim_zero
      have hct := ((countable_jumps (hc ω)).image fun r => s + r).mono hsub
      have : NullSingletonClass (rho q) := ⟨rho_singleton q⟩
      exact hct.measure_zero _
    filter_upwards [compl_mem_ae_iff.2 hnull] with r hr
    have hr' : Function.leftLim (Z r) (r.2 - s) = Z r (r.2 - s) := not_not.1 hr
    rw [backAt_eq (hZc r) (hn r.1), back0, hr']
  set A' : Option ℝ≥0 → Ω × ℝ≥0 → ℝ := fun o r => o.elim (aboveInf (Z r) r.2) (backAt (Z r) r.2)
  set B' : Option ℝ≥0 → Ω × ℝ≥0 → ℝ := fun o r => o.elim (aboveInf (Z r) r.2) (back0 (Z r) r.2)
  have hA' : Measurable fun r o => A' o r := measurable_pi_iff.2 fun o => by
    cases o with
    | none => exact hR
    | some s => exact (measurable_pi_apply s).comp hA
  have hB' : Measurable fun r o => B' o r := measurable_pi_iff.2 fun o => by
    cases o with
    | none => exact hR
    | some s => exact (measurable_pi_apply s).comp hB
  have hmap := map_eq_of_forall_ae_eq hA'.aemeasurable hB'.aemeasurable (P := P.prod (rho q)) fun o => by
    cases o with
    | none => exact .rfl
    | some s => exact hae s
  have hj : Measurable fun z : Option ℝ≥0 → ℝ => G (fun s => z (some s), z none) :=
    hG.comp ((measurable_pi_iff.2 fun s => measurable_pi_apply (some s)).prodMk (measurable_pi_apply none))
  rw [← lintegral_prod (fun r : Ω × ℝ≥0 => G (backAt (Z r) r.2, aboveInf (Z r) r.2)) (hG.comp (hA.prodMk hR)).aemeasurable,
    ← lintegral_prod (fun r : Ω × ℝ≥0 => G (back0 (Z r) r.2, aboveInf (Z r) r.2)) (hG.comp (hB.prodMk hR)).aemeasurable]
  have e1 := lintegral_map (μ := P.prod (rho q)) hj hA'
  have e2 := lintegral_map (μ := P.prod (rho q)) hj hB'
  rw [hmap, e2] at e1
  exact e1.symm

end MoT.S32L4
