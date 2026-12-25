import MoT.Num.N30_Integrals

/-!
# Exact stationarity of the integrals

`theta_theta`: `θ_u θ_s = θ_{s+u}` and `C_u(θ_s x) = C_{s+u}(x) - C_s(x)`, so the weighted clock is a cocycle. `avg`: cut `(0, 1]` into `n` cells; the mean of the
integral over `(0, 1]` of a function which sees the pair at the left end of the cell of `t` is `n` times the mean of the integral over the first cell.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ CA : ℝ} {ρ : ℂ → ℝ} {x : HField × Curve}

/-- The cut of a changed field. -/
theorem cut_add (G : Good γ x) {φ : ℂ → ℝ} (hφ : ContinuousOn φ IGBlueprint.H) (t : ℝ≥0) :
    Zip.cutAt γ (addF x φ) t = addF (Zip.cutAt γ x t) fun z => φ ((Zip.capOf x.2).unzip t z) :=
  Prod.ext (S03S2.chg_add γ (unzip_conf G.drv t) x.1 hφ) rfl

theorem capC_add (hρ : IsSigma ρ) (G : Good γ x) {φ : ℂ → ℝ} (hφ : ContinuousOn φ IGBlueprint.H) (t : ℝ≥0) :
    capC γ ρ (addF x φ) t = capC γ ρ x t + ∫ z, φ ((Zip.capOf x.2).unzip t z) * ρ z := by
  have hc := unzip_conf G.drv t
  have hl : LocallyIntegrableOn (fun z => φ ((Zip.capOf x.2).unzip t z)) (points hWin) :=
    S03S2.loc_cont (hφ.comp hc.diff.continuousOn fun z hz => hc.maps hz)
  show (Zip.cutAt γ (addF x φ) t).1 (rhoT ρ) - _ = (Zip.cutAt γ x t).1 (rhoT ρ) - _ + _
  rw [cut_add G hφ]
  show (Zip.cutAt γ x t).1 (rhoT ρ) + regular hWin (fun z => φ ((Zip.capOf x.2).unzip t z)) (rhoT ρ) - _ = _
  rw [S03S2.reg_apply hl]
  simp only [rhoT_apply hρ]
  ring

theorem theta_theta (hρ : IsSigma ρ) (G : Good γ x) (s u : ℝ≥0) :
    theta γ ρ u (theta γ ρ s x) = theta γ ρ (s + u) x ∧ capC γ ρ (theta γ ρ s x) u = capC γ ρ x (s + u) - capC γ ρ x s := by
  have hcc := cut_cut γ G.chd s u
  have hd : ∃ a, Zip.Drives a (Zip.cutAt γ x s).2 := hcc.1
  have hdr := Zip.capOf_spec hd
  have h1 : Zip.cutAt γ (theta γ ρ s x) u = addF (Zip.cutAt γ x (s + u)) fun _ => -capC γ ρ x s := by
    rw [theta_eq, ← hcc.2.2]
    exact Prod.ext (S03S2.chg_add γ (unzip_conf hdr u) (Zip.cutAt γ x s).1 (u := fun _ => -capC γ ρ x s) continuousOn_const) rfl
  have hm : ∀ (f : HField) (c : ℝ), (shift f c) (rhoT ρ) = f (rhoT ρ) + c := fun f c => by
    rw [Lib.N21_2Fin.shift_apply, mass_rhoT hρ, mul_one]
  have h2 : capC γ ρ (theta γ ρ s x) u = capC γ ρ x (s + u) - capC γ ρ x s := by
    show (Zip.cutAt γ (theta γ ρ s x) u).1 (rhoT ρ) - _ = (Zip.cutAt γ x (s + u)).1 (rhoT ρ) - _ - _
    rw [h1]
    show (shift (Zip.cutAt γ x (s + u)).1 (-capC γ ρ x s)) (rhoT ρ) - _ = _
    rw [hm]; ring
  refine ⟨?_, h2⟩
  rw [theta_eq ρ u, h2, h1, addF_addF _ continuousOn_const continuousOn_const, theta_eq]
  congr 1; funext z; ring

/-- The shift, trivial for the time zero. -/
def th (γ : ℝ) (ρ : ℂ → ℝ) (s : ℝ≥0) (x : HField × Curve) : HField × Curve := if s = 0 then x else theta γ ρ s x

theorem int_shift {m : Measure ℝ≥0} (s δ : ℝ≥0) {f : ℝ≥0 → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ u in Ioc 0 δ, f u ∂shiftM m s = ∫⁻ t in Ioc s (s + δ), f (t - s) ∂m := by
  unfold shiftM
  rw [Measure.restrict_map (meas_sub s) measurableSet_Ioc, lintegral_map hf (meas_sub s),
    Measure.restrict_restrict ((meas_sub s) measurableSet_Ioc)]
  have hset : (fun t : ℝ≥0 => t - s) ⁻¹' Ioc 0 δ ∩ Ioi s = Ioc s (s + δ) := by
    ext t
    constructor
    · rintro ⟨⟨-, h3⟩, h4⟩
      exact ⟨h4, by rw [add_comm]; exact tsub_le_iff_right.1 h3⟩
    · rintro ⟨h3, h4⟩
      exact ⟨⟨tsub_pos_of_lt h3, tsub_le_iff_right.2 (by rwa [add_comm])⟩, h3⟩
  rw [hset]

theorem wgt_shift (hρ : IsSigma ρ) (G : Good γ x) {s t : ℝ≥0} (h : s ≤ t) :
    ENNReal.ofReal (Real.exp (-(cN γ * capC γ ρ x s))) * wgt γ ρ (theta γ ρ s x) (t - s) = wgt γ ρ x t := by
  have h3 := (theta_theta hρ G s (t - s)).2
  rw [add_tsub_cancel_of_le h] at h3
  unfold wgt
  rw [h3, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2; ring

theorem fun_sec {Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞} (hΨ : Fun Ψ) {x : HField × Curve} (hc : x.2 ∈ Chords) : Measurable (Ψ x) :=
  hΨ.comp (show Measurable fun t : ℝ≥0 => ((x.1, (⟨x.2, hc⟩ : Chords)), t) from measurable_const.prodMk measurable_id)

/-- One cell. -/
theorem cell (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) (h : Nice γ CA x) {Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞} (hΨ : Fun Ψ) (s δ : ℝ≥0) :
    ∫⁻ t in Ioc s (s + δ), Ψ (th γ ρ s x) (t - s) * wgt γ ρ x t ∂areaClock γ CA x = tint γ CA ρ Ψ δ (th γ ρ s x) := by
  unfold th
  rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
  · unfold tint; simp only [ite_true, zero_add, tsub_zero]
  rw [ite_eq_right hs.ne']
  obtain ⟨h1, h2⟩ := h.theta hγ hCA ρ hs
  obtain ⟨y, hy⟩ : ∃ y, y = theta γ ρ s x := ⟨_, rfl⟩
  have hm : Measurable fun u => Ψ y u * wgt γ ρ y u := (fun_sec hΨ (hy ▸ h1.1.chd)).mul (fun_sec (meas_wgt γ ρ) (hy ▸ h1.1.chd))
  have h4 : ∀ t ∈ Ioc s (s + δ), Ψ y (t - s) * wgt γ ρ x t = ENNReal.ofReal (Real.exp (-(cN γ * capC γ ρ x s))) * (Ψ y (t - s) * wgt γ ρ y (t - s)) :=
    fun t ht => by rw [mul_left_comm, hy, wgt_shift hρ h.1 ht.1.le]
  unfold tint
  rw [h2, Measure.restrict_smul, lintegral_smul_measure, ← hy, int_shift s δ hm, smul_eq_mul, setLIntegral_congr_fun measurableSet_Ioc h4]
  exact lintegral_const_mul _ (hm.comp (meas_sub s))

/-- The left end of the cell of `t`. -/
def left (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌈(n : ℝ≥0) * t⌉₊ - 1 : ℕ) : ℝ≥0) / n

theorem left_eq {n : ℕ} (hn : 0 < n) (j : ℕ) {t : ℝ≥0} (ht : t ∈ Ioc ((j : ℝ≥0) / n) ((j : ℝ≥0) / n + 1 / n)) : left n t = (j : ℝ≥0) / n := by
  have hn' : (0 : ℝ≥0) < n := Nat.cast_pos.2 hn
  have h1 : ⌈(n : ℝ≥0) * t⌉₊ = j + 1 := by
    refine (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).2 ⟨?_, ?_⟩
    · rw [Nat.succ_sub_one, mul_comm]; exact (div_lt_iff₀ hn').1 ht.1
    · rw [mul_comm]
      have := ht.2
      rw [← add_div, le_div_iff₀ hn'] at this
      push_cast; exact this
  unfold left; rw [h1, Nat.add_sub_cancel]

theorem left_le {n : ℕ} (hn : 0 < n) {t : ℝ≥0} (ht : 0 < t) : left n t < t ∧ t ≤ left n t + 1 / n := by
  have hn' : (0 : ℝ≥0) < n := Nat.cast_pos.2 hn
  have h0 : 0 < ⌈(n : ℝ≥0) * t⌉₊ := Nat.ceil_pos.2 (mul_pos hn' ht)
  obtain ⟨j, hj⟩ : ∃ j, ⌈(n : ℝ≥0) * t⌉₊ = j + 1 := ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  obtain ⟨h1, h2⟩ := (Nat.ceil_eq_iff (Nat.succ_ne_zero j)).1 hj
  rw [Nat.succ_sub_one, mul_comm] at h1
  rw [mul_comm] at h2
  unfold left; rw [hj, Nat.add_sub_cancel]
  refine ⟨(div_lt_iff₀ hn').2 h1, ?_⟩
  rw [← add_div, le_div_iff₀ hn']
  push_cast at h2; exact h2

/-- **Exact stationarity.** -/
theorem avg (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) {Ψ : HField × Curve → ℝ≥0 → ℝ≥0∞} (hΨ : Fun Ψ) {n : ℕ} (hn : 0 < n) :
    ∫⁻ x, ∫⁻ t in Ioc 0 1, Ψ (th γ ρ (left n t) x) (t - left n t) * wgt γ ρ x t ∂areaClock γ CA x ∂pairLaw γ ρ =
      n * ∫⁻ x, tint γ CA ρ Ψ (1 / n) x ∂pairLaw γ ρ := by
  have hn' : (0 : ℝ≥0) < n := Nat.cast_pos.2 hn
  have hT := tint_meas hγ hρ hCA hΨ (1 / n : ℝ≥0)
  have hshift : ∀ s : ℝ≥0, AEMeasurable (fun x => tint γ CA ρ Ψ (1 / n) (th γ ρ s x)) (pairLaw γ ρ) ∧
      ∫⁻ x, tint γ CA ρ Ψ (1 / n) (th γ ρ s x) ∂pairLaw γ ρ = ∫⁻ x, tint γ CA ρ Ψ (1 / n) x ∂pairLaw γ ρ := fun s => by
    unfold th
    rcases (zero_le : 0 ≤ s).eq_or_lt with rfl | hs
    · simp only [ite_true]; exact ⟨hT, trivial⟩
    · simp only [hs.ne', ite_false]
      obtain ⟨h1, h2⟩ := theta_law hγ hρ hs
      have hT' : AEMeasurable (tint γ CA ρ Ψ (1 / n)) ((pairLaw γ ρ).map (theta γ ρ s)) := by rw [h2]; exact hT
      refine ⟨hT'.comp_aemeasurable h1, ?_⟩
      conv_rhs => rw [← h2]
      exact (lintegral_map' hT' h1).symm
  have h1 : ∀ᵐ x ∂pairLaw γ ρ, ∫⁻ t in Ioc 0 1, Ψ (th γ ρ (left n t) x) (t - left n t) * wgt γ ρ x t ∂areaClock γ CA x =
      ∑ j ∈ Finset.range n, tint γ CA ρ Ψ (1 / n) (th γ ρ ((j : ℝ≥0) / n) x) := by
    filter_upwards [ae_nice hγ hρ hCA] with x hx
    have h2 : ∀ k : ℕ, ∫⁻ t in Ioc 0 ((k : ℝ≥0) / n), Ψ (th γ ρ (left n t) x) (t - left n t) * wgt γ ρ x t ∂areaClock γ CA x =
        ∑ j ∈ Finset.range k, tint γ CA ρ Ψ (1 / n) (th γ ρ ((j : ℝ≥0) / n) x) := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        have h3 : ((k + 1 : ℕ) : ℝ≥0) / n = (k : ℝ≥0) / n + 1 / n := by push_cast; rw [add_div]
        rw [Finset.sum_range_succ, ← ih, h3, ← Ioc_union_Ioc_eq_Ioc (zero_le : 0 ≤ (k : ℝ≥0) / n) (le_self_add : (k : ℝ≥0) / n ≤ (k : ℝ≥0) / n + 1 / n),
          lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl), ← cell hγ hρ hCA hx hΨ]
        congr 1
        exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => by rw [left_eq hn k ht]
    have h3 := h2 n
    rw [div_self hn'.ne'] at h3; exact h3
  rw [lintegral_congr_ae h1, lintegral_finsetSum' _ fun j _ => (hshift _).1]
  simp only [(hshift _).2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

end MoT.N30
