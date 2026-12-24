import MoT.S24N13E
import MoT.S24N13F
import MoT.S24N12

/-!
# 24.N13, `eq:remote` (`36-disklimit.tex` 50-89)

`remote`: the same for EVERY order `q ∈ (λ_*, 1)`.

With `R_i` the length of the part of the unit band `i` off the tag, for `u = 0`: `y_out^q ≤ (W/x₀)^q ∑ R_i^q`. `W` is independent and has moments, the bias is `x₀^{-λ_*}`,
so the claim is `∑ E [R_i^q x₀^{-(λ_* + q)}] < ∞`, which is `band_int` (part E). One Hölder inequality replaces the interpolation of the text.

24.N12 is `S24N12.n12`, 22.G3 is `Pf.S22_G3.n22_G3`, 3.A6 is `S03A6B.band_moments`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S24N13

open MoT.Sk24t

variable {γ : ℝ}

/-- The length of the bank of the tag off `{|z| < 1}` has moments of every order `q ∈ (λ_*, 1)`. -/
theorem remote (hγ : Zip.Range γ) {q : ℝ} (hq : q ∈ Ioo (lamS γ) 1) :
    ∫⁻ p, qLen γ (modFld γ p) (Ioi 0 \ nearTag) ^ q ∂tagMod γ < ⊤ := by
  have h0 := (range_mem hγ).1
  have hl := (lamS_mem hγ).1
  have hq0 : 0 < q := hl.trans hq.1
  obtain ⟨n1, -, -, n4, -⟩ := S24N12.n12 hγ
  obtain ⟨K, hK, θ, hθ, hB⟩ := band_int hγ n1 hq
  have mR : ∀ i : Bool × ℕ, Measurable fun G => RR γ i.1 i.2 G ^ q := fun i => (measurable_RR γ i.1 i.2).pow_const _
  have mx : ∀ a : ℝ, Measurable fun G => x0 γ G ^ a := fun a => (measurable_x0 γ).pow_const a
  have mH : Measurable fun G => x0 γ G ^ (-q) * ∑' i : Bool × ℕ, RR γ i.1 i.2 G ^ q := (mx _).mul (Measurable.tsum mR)
  have mW : Measurable fun w : ℝ => ENNReal.ofReal w ^ q := by fun_prop
  have e1 : ∫⁻ G, x0 γ G ^ (-q) * ∑' i : Bool × ℕ, RR γ i.1 i.2 G ^ q ∂freeH.withDensity (fun G => x0 γ G ^ (-lamS γ)) =
      ∑' i : Bool × ℕ, ∫⁻ G, RR γ i.1 i.2 G ^ q * x0 γ G ^ (-(lamS γ + q)) ∂freeH := by
    have e0 := lintegral_tsum (μ := freeH) (f := fun (i : Bool × ℕ) G => RR γ i.1 i.2 G ^ q * x0 γ G ^ (-(lamS γ + q)))
      fun i => ((mR i).mul (mx _)).aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul _ (mx _) mH, ← e0]
    refine lintegral_congr fun G => ?_
    show x0 γ G ^ (-lamS γ) * (x0 γ G ^ (-q) * ∑' i : Bool × ℕ, RR γ i.1 i.2 G ^ q) = _
    rw [← mul_assoc, neg_rpow_mul _ hl hq0, ENNReal.tsum_mul_right, mul_comm]
  have e2 : ∑' i : Bool × ℕ, ∫⁻ G, RR γ i.1 i.2 G ^ q * x0 γ G ^ (-(lamS γ + q)) ∂freeH < ⊤ := by
    refine (ENNReal.tsum_le_tsum fun i : Bool × ℕ => hB i.1 i.2).trans_lt ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_prod (f := fun (_ : Bool) (n : ℕ) => ENNReal.ofReal (Real.exp (-(θ * n)))), tsum_bool]
    exact ENNReal.mul_lt_top hK (ENNReal.add_lt_top.2 ⟨tsum_exp_lt hθ, tsum_exp_lt hθ⟩)
  calc ∫⁻ p, qLen γ (modFld γ p) (Ioi 0 \ nearTag) ^ q ∂tagMod γ
      ≤ ∫⁻ p, (x0 γ p.1 ^ (-q) * ∑' i : Bool × ℕ, RR γ i.1 i.2 p.1 ^ q) * ENNReal.ofReal p.2 ^ q ∂tagMod γ := by
        refine lintegral_mono_ae (n4.mono fun p hp => ?_)
        obtain ⟨h1, h2, h3, -, -, h4, -⟩ := hp
        exact off_le h0 h1 h2 h3 h4 hq0 hq.2.le
    _ = (∫⁻ G, x0 γ G ^ (-q) * ∑' i : Bool × ℕ, RR γ i.1 i.2 G ^ q ∂freeH.withDensity (fun G => x0 γ G ^ (-lamS γ))) *
          ∫⁻ w, ENNReal.ofReal w ^ q ∂lawW (lamS γ) := by
        have : SFinite (lawW (lamS γ)) := by unfold lawW; infer_instance
        exact lintegral_prod_mul mH.aemeasurable mW.aemeasurable
    _ < ⊤ := ENNReal.mul_lt_top (e1.trans_lt e2) (mom_W hl hq0)

open scoped BoundedContinuousFunction Real Classical in
/-- **24.N13**, `eq:remote`. -/
theorem n13 : ∀ {γ : ℝ} (hγ : Zip.Range γ),
    ∃ q ∈ Ioo (lamS γ) 1, ∫⁻ p, qLen γ (modFld γ p) (Ioi 0 \ nearTag) ^ q ∂tagMod γ < ⊤ := by
  intro γ hγ
  obtain ⟨q, h1, h2⟩ := exists_between (lamS_mem hγ).2
  exact ⟨q, ⟨h1, h2⟩, remote hγ ⟨h1, h2⟩⟩

end MoT.S24N13
