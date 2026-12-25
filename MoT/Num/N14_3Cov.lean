import MoT.Num.N14_CovH

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- **14.3, covariance.** `Λ_{f(E)} = f_*(|f'|^d Λ_E)` for a conformal change of upper half neighbourhoods of a real interval with
positive boundary derivative, whenever the local limits exist with their almost sure properties for both sets. -/
theorem n14_3_cov {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (E E' : Set ℝ) (hE : IsClosed E)
    (hE' : IsClosed E') (N : Set ℂ) (hN : IsOpen N) (f : ℂ → ℂ) (hf : AnalyticOnNhd ℂ f N) (hi : InjOn f N)
    (hreal : ∀ t : ℝ, (t : ℂ) ∈ N → (f t).im = 0 ∧ 0 < (deriv f t).re ∧ (deriv f t).im = 0)
    (hup : ∀ z ∈ N, 0 < z.im → 0 < (f z).im) (x y R R' : ℝ) (hx : 0 < x) (hxy : x < y) (hy : y < R)
    (hI : ∀ t ∈ Icc x y, (t : ℂ) ∈ N) (hx' : 0 < (f x).re) (hy' : (f y).re < R')
    (hEE : ∀ t ∈ Icc x y, t ∈ E ↔ (f t).re ∈ E')
    (hg : CountGood γ w (Ioo x y) E R) (hg' : CountGood γ w (Ioo (f x).re (f y).re) E' R')
    (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
    lam γ w (Ioo (f x).re (f y).re) E' R' φ =
      lam γ w (Ioo x y) E R (fun t => φ (f t).re * ENNReal.ofReal (‖deriv f t‖ ^ dExp γ w)) :=
  Cov.n14_3_cov hγ hw hw' E E' hE hE' N hN f hf hi hreal hup x y R R' hx hxy hy hI hx' hy' hEE hg hg' φ hφ

end MoT.N14
