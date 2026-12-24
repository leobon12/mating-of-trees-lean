import MoT.S27F4C
import MoT.S27F4B

/-!
# 27.F4, part D: the process reversed at a fixed time is the same stable process
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec27
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **The reversed process is the same stable process.** -/
theorem isPosStable_rev (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (h0 : ∀ ω, X 0 ω = 0) (t : ℝ≥0) :
    IsPosStable p 1 (fun u ω => rev (path X ω) t u) P := by
  set Z : ℝ≥0 → Ω → ℝ := fun u ω => if u ≤ t then X t ω - X (t - u) ω else X u ω with hZ
  have hYZ : ∀ u, (fun ω => rev (path X ω) t u) =ᵐ[P] Z u := by
    intro u
    filter_upwards [ae_jump_zero hp hX (t - u)] with ω hω
    simp only [hZ, rev]
    split_ifs with h
    · rw [jump, sub_eq_zero] at hω
      rw [← hω]; rfl
    · rfl
  have hinc : ∀ a b, a ≤ b → ∀ ω, Z b ω - Z a ω =
      (X (t - min a t) ω - X (t - min b t) ω) + (X (max b t) ω - X (max a t) ω) := by
    intro a b hab ω
    simp only [hZ]
    rcases le_or_gt b t with hb | hb
    · have ha := hab.trans hb
      simp only [hb, ha, ite_true, min_eq_left, max_eq_right]; ring
    · rcases le_or_gt a t with ha | ha
      · simp only [ha, hb.not_ge, ite_true, ite_false, min_eq_left, max_eq_right, min_eq_right hb.le, max_eq_left hb.le, tsub_self, h0]
        ring
      · simp only [ha.not_ge, hb.not_ge, ite_false, min_eq_right hb.le, max_eq_left hb.le, min_eq_right ha.le, max_eq_left ha.le]
        ring
  have hZm : ∀ u, AEMeasurable (Z u) P := by
    intro u
    by_cases h : u ≤ t
    · simp only [hZ, h, ite_true]; exact (hX.meas _).sub (hX.meas _)
    · simp only [hZ, h, ite_false]; exact hX.meas _
  have hZX : ∀ u, IdentDistrib (Z u) (X u) P P := by
    intro u
    by_cases h : u ≤ t
    · simp only [hZ, h, ite_true]
      have := hX.stat (t - u) t tsub_le_self
      rwa [tsub_tsub_cancel_of_le h] at this
    · simp only [hZ, h, ite_false]; exact IdentDistrib.refl (hX.meas _)
  refine ⟨⟨fun u => (hZm u).congr (hYZ u).symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [ae_jump_zero hp hX t] with ω hω
    rw [rev_zero, hω]
  · -- independent increments
    intro n u hu
    set v : ℕ → ℝ≥0 := fun i => u ⟨min i n, by omega⟩ with hv
    have hvm : Monotone v := fun a b hab => hu (Fin.mk_le_mk.2 (by omega))
    set s : ℕ → ℝ≥0 := fun j => if j ≤ n then t - min (v (n - j)) t else max (v (j - (n + 1))) t with hs
    have hsm : Monotone s := by
      refine monotone_nat_of_le_succ fun j => ?_
      simp only [hs]
      rcases lt_trichotomy j n with h | h | h
      · rw [ite_eq_left h.le, ite_eq_left (show j + 1 ≤ n by omega)]
        exact tsub_le_tsub_left (min_le_min_right _ (hvm (by omega))) _
      · rw [ite_eq_left h.le, ite_eq_right (show ¬ j + 1 ≤ n by omega)]
        exact tsub_le_self.trans (le_max_right _ _)
      · rw [ite_eq_right h.not_ge, ite_eq_right (show ¬ j + 1 ≤ n by omega)]
        exact max_le_max_right _ (hvm (by omega))
    have hi := hX.indep.nat hsm
    set idx : Bool × Fin n → ℕ := fun q => if q.1 then n - 1 - q.2 else n + 1 + q.2 with hidx
    have hinj : Function.Injective idx := by
      rintro ⟨b, i⟩ ⟨b', i'⟩ h
      have h1 := i.2
      have h2 := i'.2
      cases b <;> cases b' <;> simp only [hidx, Bool.false_eq_true, ite_true, ite_false] at h
      · have : i = i' := Fin.ext (by omega)
        rw [this]
      · omega
      · omega
      · have : i = i' := Fin.ext (by omega)
        rw [this]
    have hg := (indep_group (fun q => (hX.meas _).sub (hX.meas _)) (hi.precomp hinj)).comp (fun _ w => w true + w false)
      fun _ => by fun_prop
    refine hg.congr fun i => ?_
    filter_upwards [hYZ (u i.succ), hYZ (u i.castSucc)] with ω h1 h2
    rw [h1, h2, hinc _ _ (hu (Fin.castSucc_lt_succ (i := i)).le)]
    have hi2 := i.2
    have e1 : u i.succ = v (i + 1) := by simp only [hv]; congr 1; ext; simp [Nat.succ_le_of_lt hi2]
    have e2 : u i.castSucc = v i := by simp only [hv]; congr 1; ext; simp [hi2.le]
    simp only [Function.comp, hidx, hs, ite_true, Bool.false_eq_true, ite_false, e1, e2]
    rw [ite_eq_left (show n - 1 - (i : ℕ) + 1 ≤ n by omega), ite_eq_left (show n - 1 - (i : ℕ) ≤ n by omega),
      ite_eq_right (show ¬ n + 1 + (i : ℕ) + 1 ≤ n by omega), ite_eq_right (show ¬ n + 1 + (i : ℕ) ≤ n by omega),
      show n - (n - 1 - (i : ℕ) + 1) = i by omega, show n - (n - 1 - (i : ℕ)) = i + 1 by omega,
      show n + 1 + (i : ℕ) + 1 - (n + 1) = i + 1 by omega, show n + 1 + (i : ℕ) - (n + 1) = i by omega]
    simp only [Pi.sub_apply]
  · -- stationary increments
    intro a b hab
    have key : IdentDistrib (fun ω => Z b ω - Z a ω) (X (b - a)) P P := by
      simp_rw [hinc a b hab]
      have hA : IdentDistrib (fun ω => X (t - min a t) ω - X (t - min b t) ω) (X (min b t - min a t)) P P := by
        have := hX.stat (t - min b t) (t - min a t) (tsub_le_tsub_left (min_le_min_right _ hab) _)
        rwa [show t - min a t - (t - min b t) = min b t - min a t from
          tsub_tsub_tsub_cancel_left (min_le_right _ _)] at this
      have hB : IdentDistrib (fun ω => X (max b t) ω - X (max a t) ω) (fun ω => X (b - a) ω - X (min b t - min a t) ω) P P := by
        have h1 := hX.stat (max a t) (max b t) (max_le_max_right _ hab)
        have hle : min b t - min a t ≤ b - a := by
          rw [tsub_le_iff_right]
          rcases le_total a t with h | h
          · rw [min_eq_left h, tsub_add_cancel_of_le hab]; exact min_le_left _ _
          · rw [min_eq_right h, min_eq_right (h.trans hab)]; exact le_add_self
        have h2 := hX.stat (min b t - min a t) (b - a) hle
        have h3 : b - a - (min b t - min a t) = max b t - max a t := by
          have hq := min_le_min_right t hab
          have hr := max_le_max_right t hab
          rw [← NNReal.coe_inj, NNReal.coe_sub hle, NNReal.coe_sub hab, NNReal.coe_sub hq, NNReal.coe_sub hr]
          have e1 := min_add_max a t
          have e2 := min_add_max b t
          have e1' : ((min a t : ℝ≥0) : ℝ) + ((max a t : ℝ≥0) : ℝ) = a + t := by exact_mod_cast congrArg NNReal.toReal e1
          have e2' : ((min b t : ℝ≥0) : ℝ) + ((max b t : ℝ≥0) : ℝ) = b + t := by exact_mod_cast congrArg NNReal.toReal e2
          linarith
        rw [h3] at h2
        exact h1.trans h2.symm
      have hle : min b t - min a t ≤ b - a := by
        rw [tsub_le_iff_right]
        rcases le_total a t with h | h
        · rw [min_eq_left h, tsub_add_cancel_of_le hab]; exact min_le_left _ _
        · rw [min_eq_right h, min_eq_right (h.trans hab)]; exact le_add_self
      have hI := hX.indep.nat (t := fun j => if j = 0 then t - min b t else if j = 1 then t - min a t else
          if j = 2 then max a t else max b t) (by
        refine monotone_nat_of_le_succ fun j => ?_
        rcases j with _ | _ | _ | j
        · simpa using tsub_le_tsub_left (min_le_min_right _ hab) _
        · simp
        · simpa using max_le_max_right t hab
        · simp)
      have hI1 := hI.indepFun (show (0 : ℕ) ≠ 2 by decide)
      have hI2 := hX.indep.indepFun_eval_sub (zero_le (a := min b t - min a t)) hle hX.zero
      have := identDistrib_add hA hB (by simpa using hI1) hI2
      simpa using this
    have h1 : (fun ω => rev (path X ω) t b - rev (path X ω) t a) =ᵐ[P] fun ω => Z b ω - Z a ω := (hYZ b).sub (hYZ a)
    exact ((IdentDistrib.of_ae_eq ((hZm b).sub (hZm a)) h1.symm).symm.trans key).trans
      ((hZX (b - a)).symm.trans (IdentDistrib.of_ae_eq (hZm _) (hYZ _).symm))
  · filter_upwards [hX.cadlag] with ω hω
    exact isCadlag_rev hω (h0 ω) t
  · intro u l hl
    have h1 := ((hZX u).comp (u := fun y : ℝ => Real.exp (-l * y)) (by fun_prop)).integral_eq
    simp only [Function.comp] at h1
    rw [← hX.laplace u l hl, ← h1]
    refine integral_congr_ae ?_
    filter_upwards [hYZ u] with ω hω
    simp only [hω]

end MoT.S27F4
