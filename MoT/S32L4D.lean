import MoT.S32L1A

/-!
# 32.L4, part D: reversal of the increments at a fixed time

For a process with independent stationary increments and `Y_0 = 0`, the path `u ↦ Y_t - Y_{t-u}` has the law of `u ↦ Y_{min u t}`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L4

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ}

theorem reversal (hm : ∀ t, Measurable (Y t)) (h0 : ∀ᵐ ω ∂P, Y 0 ω = 0) (hi : HasIndepIncrements Y P)
    (hs : ∀ s t, s ≤ t → IdentDistrib (fun ω => Y t ω - Y s ω) (Y (t - s)) P P) (t : ℝ≥0) :
    IdentDistrib (fun ω (u : ℝ≥0) => Y t ω - Y (t - u) ω) (fun ω (u : ℝ≥0) => Y (min u t) ω) P P := by
  have hA : ∀ u, Measurable fun ω => Y t ω - Y (t - u) ω := fun u => (hm _).sub (hm _)
  have hB : ∀ u : ℝ≥0, Measurable (Y (min u t)) := fun u => hm _
  refine (identDistrib_iff_forall_finset_identDistrib (X := fun u ω => Y t ω - Y (t - u) ω) (Y := fun u => Y (min u t))
    (measurable_pi_iff.2 hA).aemeasurable (measurable_pi_iff.2 hB).aemeasurable).2 fun I => ?_
  set g : Fin (I.card + 1) → ℝ≥0 := Fin.cons 0 (I.orderEmbOfFin rfl) with hg
  have hgm : Monotone g := by
    intro i j hij
    induction i using Fin.cases with
    | zero => simp [hg]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd hij (not_le.2 (Fin.succ_pos i))
      | succ j => simpa [hg] using (I.orderEmbOfFin rfl).monotone (Fin.succ_le_succ_iff.1 hij)
  set Φ : (Fin I.card → ℝ) → (I → ℝ) := fun x u => ∑ j ∈ Finset.Iic ((I.orderIsoOfFin rfl).symm u), x j with hΦ
  have hΦm : Measurable Φ := by fun_prop
  have hgu : ∀ u : I, g ((I.orderIsoOfFin rfl).symm u).succ = u := fun u => by
    simp only [hg, Fin.cons_succ, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  have key : ∀ X : ℝ≥0 → ℝ, X 0 = 0 → I.restrict X = Φ fun i => X (g i.succ) - X (g i.castSucc) := by
    intro X hX
    funext u
    have h := Fin.sum_Iic_sub ((I.orderIsoOfFin rfl).symm u) fun j => X (g j)
    rw [hΦ]
    dsimp only
    rw [h, hgu, show g 0 = 0 from rfl, hX, sub_zero]
    rfl
  refine S32L1A.ident_congr (f := fun ω => Φ fun i => (Y t ω - Y (t - g i.succ) ω) - (Y t ω - Y (t - g i.castSucc) ω))
    (g := fun ω => Φ fun i => Y (min (g i.succ) t) ω - Y (min (g i.castSucc) t) ω) ?_
    (.of_forall fun ω => (key (fun u => Y t ω - Y (t - u) ω) (by simp)).symm)
    (by filter_upwards [h0] with ω h using (key (fun u => Y (min u t) ω) (by simpa using h)).symm)
  refine IdentDistrib.comp (u := Φ) ?_ hΦm
  have i2 : iIndepFun (fun (i : Fin I.card) ω => Y (min (g i.succ) t) ω - Y (min (g i.castSucc) t) ω) P :=
    hi _ (fun i => min (g i) t) fun i j hij => min_le_min_right _ (hgm hij)
  have i1 : iIndepFun (fun (i : Fin I.card) ω => (Y t ω - Y (t - g i.succ) ω) - (Y t ω - Y (t - g i.castSucc) ω)) P := by
    have h := (hi _ (fun i : Fin (I.card + 1) => t - g i.rev) fun i j hij => tsub_le_tsub_left (hgm (Fin.rev_le_rev.2 hij)) t).precomp
      (g := (Fin.rev : Fin I.card → Fin I.card)) Fin.rev_injective
    refine h.congr fun i => .of_forall fun ω => ?_
    simp only [Fin.rev_succ, Fin.rev_castSucc, Fin.rev_rev]
    ring
  refine IdentDistrib.pi (fun i => ?_) i1 i2
  have hle : g i.castSucc ≤ g i.succ := hgm (Fin.castSucc_lt_succ).le
  have k1 := hs (t - g i.succ) (t - g i.castSucc) (tsub_le_tsub_left hle t)
  have k2 := hs (min (g i.castSucc) t) (min (g i.succ) t) (min_le_min_right _ hle)
  have he : t - g i.castSucc - (t - g i.succ) = min (g i.succ) t - min (g i.castSucc) t := by
    apply NNReal.coe_injective
    rw [NNReal.coe_sub (tsub_le_tsub_left hle t), NNReal.coe_sub (min_le_min_right _ hle), NNReal.coe_sub_def, NNReal.coe_sub_def]
    push_cast
    have : (g i.castSucc : ℝ) ≤ g i.succ := by exact_mod_cast hle
    grind
  rw [he] at k1
  exact S32L1A.ident_congr (k1.trans k2.symm) (.of_forall fun ω => by ring) .rfl

end MoT.S32L4
