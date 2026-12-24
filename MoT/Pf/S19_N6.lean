import MoT.SfcLength

/-!
# N19.6: Gaussian law and continuous version of stationary, independent, scale invariant increments
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal

namespace MoT

/-- The hypotheses of N19.6 on the two-time increments `D s t` (from `s` to `t`). -/
structure StatIncr {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (D : ℝ → ℝ → Ω → ℝ × ℝ) : Prop where
  prob : IsProbabilityMeasure P
  meas : ∀ s t, AEMeasurable (D s t) P
  add : ∀ s t u, ∀ᵐ x ∂P, D s u x = D s t x + D t u x
  stat : ∀ s t, s ≤ t → IdentDistrib (D s t) (D 0 (t - s)) P P
  indep : HasIndepIncrements (D 0) P
  scale : ∀ c : ℝ, 0 < c → IdentDistrib (D 0 (c ^ 2)) (fun x => c • D 0 1 x) P P

namespace Pf.S19_N6

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D : ℝ → ℝ → Ω → ℝ × ℝ}

theorem ae_zero (hD : StatIncr P D) : ∀ᵐ x ∂P, D 0 0 x = 0 := by
  filter_upwards [hD.add 0 0 0] with x hx
  exact left_eq_add.mp hx

theorem ae_diff (hD : StatIncr P D) (s t : ℝ) : ∀ᵐ x ∂P, D 0 t x - D 0 s x = D s t x := by
  filter_upwards [hD.add 0 s t] with x hx
  rw [hx, add_sub_cancel_left]

theorem sum_increments {n : ℕ} (f : Fin (n + 1) → ℝ × ℝ) (j : Fin (n + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < j), (f i.succ - f i.castSucc) = f j - f 0 := by
  induction j using Fin.induction with
  | zero =>
    rw [sub_self]
    exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (Fin.not_lt_zero _)
  | succ j ih =>
    have e : Finset.univ.filter (fun i : Fin n => i.castSucc < j.succ) =
        insert j (Finset.univ.filter (fun i : Fin n => i.castSucc < j.castSucc)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.castSucc_lt_succ_iff, Fin.castSucc_lt_castSucc_iff]
      exact le_iff_eq_or_lt
    rw [e, Finset.sum_insert (by simp), ih, sub_add_sub_cancel]

/-- Independent Gaussian increments and the value `0` at time `0` make a Gaussian process on the whole line. -/
theorem isGaussianProcess_of_increments {Y : ℝ → Ω → ℝ × ℝ} (h0 : ∀ x, Y 0 x = 0)
    (indep : HasIndepIncrements Y P) (incr : ∀ s t, s ≤ t → HasGaussianLaw (fun x => Y t x - Y s x) P) :
    IsGaussianProcess Y P := by
  refine ⟨fun I => ?_⟩
  set J : Finset ℝ := insert 0 I with hJ
  obtain ⟨n, hn⟩ : ∃ n, J.card = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero_of_mem (Finset.mem_insert_self 0 I))
  set e : Fin (n + 1) ↪o ℝ := J.orderEmbOfFin hn with he
  have hidx : ∀ s ∈ J, ∃ j, e j = s := by
    intro s hs
    have : s ∈ Set.range e := by rw [he, Finset.range_orderEmbOfFin]; exact hs
    exact this
  obtain ⟨k, hk⟩ := hidx 0 (Finset.mem_insert_self 0 I)
  have hidx' : ∀ s : I, ∃ j, e j = s := fun s => hidx s (Finset.mem_insert_of_mem s.2)
  choose idx hidxe using hidx'
  have hV := (indep n e e.monotone).hasGaussianLaw fun i =>
    incr _ _ (e.monotone (Fin.castSucc_lt_succ (i := i)).le)
  set L : (Fin n → ℝ × ℝ) →L[ℝ] (I → ℝ × ℝ) := ContinuousLinearMap.pi fun s =>
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < idx s), ContinuousLinearMap.proj i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), ContinuousLinearMap.proj i with hL
  refine (hV.map L).congr (ae_of_all _ fun x => funext fun s => ?_)
  have h1 := sum_increments (fun j => Y (e j) x) (idx s)
  have h2 := sum_increments (fun j => Y (e j) x) k
  have hLv : ∀ v : Fin n → ℝ × ℝ, L v s = (∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < idx s), v i) -
      ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.castSucc < k), v i := by
    intro v
    simp [hL]
  show L (fun i => Y (e i.succ) x - Y (e i.castSucc) x) s = Y s x
  rw [hLv, h1, h2, sub_sub_sub_cancel_right, hidxe, hk, h0, sub_zero]

end

/-- The bridge to `thm19_3`: equal variances and a nondegenerate `Σ` give `Sfc.BrownianPair`, with `σ = √v`, `r = c / v`. -/
theorem brownianPair_of_cov {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : ℝ → Ω → ℝ × ℝ) (v c : ℝ)
    (meas : ∀ t, AEMeasurable (Y t) P) (zero : ∀ᵐ x ∂P, Y 0 x = 0) (cont : ∀ᵐ x ∂P, Continuous fun t => Y t x)
    (indep : HasIndepIncrements Y P)
    (law : ∀ s t, s ≤ t → ∀ a b : ℝ, P.map (fun x => a * (Y t x - Y s x).1 + b * (Y t x - Y s x).2) =
      gaussianReal 0 ((t - s) * (a ^ 2 * v + 2 * a * b * c + b ^ 2 * v)).toNNReal)
    (nondeg : ∀ a b : ℝ, (a, b) ≠ (0, 0) → 0 < a ^ 2 * v + 2 * a * b * c + b ^ 2 * v) :
    0 < √v ∧ c / v ∈ Ioo (-1 : ℝ) 1 ∧ Sfc.BrownianPair (√v) (c / v) Y P := by
  have hv : 0 < v := by
    have := nondeg 1 0 (by simp)
    linarith
  have h1 : 0 < v * ((v - c) * (v + c)) := by
    have := nondeg c (-v) (by simp [hv.ne'])
    linear_combination this
  have h2 : 0 < (v - c) * (v + c) := pos_of_mul_pos_right h1 hv.le
  have h3 : -v < c ∧ c < v := by
    constructor <;> nlinarith
  refine ⟨Real.sqrt_pos.2 hv, ⟨?_, ?_⟩, ⟨inferInstance, meas, zero, cont, indep, fun s t hst a b => ?_⟩⟩
  · rw [lt_div_iff₀ hv]
    linarith [h3.1]
  · rw [div_lt_one hv]
    exact h3.2
  · have e : √v ^ 2 * (a ^ 2 + 2 * (c / v) * a * b + b ^ 2) = a ^ 2 * v + 2 * a * b * c + b ^ 2 * v := by
      rw [Real.sq_sqrt hv.le]
      field_simp
    rw [e]
    exact law s t hst a b

/-- The shape `thm19_3` needs: with `D s t` = the two increments of length, the version of `n19_6` is an `IsPair`, so it is
`lengthPair` (`Sfc.isPair_unique`). The hypothesis is the last clause of `n19_6`, read pointwise in `x`. -/
theorem isPair_of_version (γ : ℝ) (h : IGBlueprint.PlaneField) (η : IGBlueprint.Contour) (z : ℝ → ℝ × ℝ) (hz : Continuous z)
    (hae : ∀ᵐ t, z t = (Sfc.increment γ h η .left 0 t, Sfc.increment γ h η .right 0 t)) :
    Sfc.IsPair γ h η z := by
  refine ⟨hz, ?_⟩
  filter_upwards [hae] with t ht
  intro i
  rw [ht]
  cases i <;> rfl

end Pf.S19_N6
end MoT
