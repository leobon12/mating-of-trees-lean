import MoT.S33M1C
import MoT.S33M1D

/-!
# 33.M1: separation (47-orient.tex 64 to 72)

Almost surely exactly one piece, the line or one circle, separates two jumps `r < t`, `t` after the descent of `r`; the later one has the larger
line coordinate or the strictly smaller height; also with almost every time in place of `r` or `t`.

Shorter than the plan: no stopping times. With `m = inf_[r,t] X < X_{r-}`, a rational `q` just after `r` has `inf_[q,t] X = m`, and the circles in
progress at `q` whose interval contains `m` are in progress at `r`. So only rational times, and almost every `t`, are needed (`ae_off_after`, `core`);
just before a jump `t` the infimum from `r` is constant (`const_before`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sk33
open scoped NNReal ENNReal Real

namespace MoT.S33M1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

theorem separation (hp : 1 < p ∧ p < 2) (hX : Lev.IsPosStable p 1 X P) :
    ∀ᵐ ω ∂P, let x := Lev.path X ω
      (∀ r ∈ Lev.jumps x, ∀ t ∈ Lev.jumps x, Lev.circleTime x r 0 < t → Separated x r t) ∧
      (∀ r ∈ Lev.jumps x, ∀ᵐ t ∂Lev.leb, Lev.circleTime x r 0 < t → Separated x r t) ∧
      (∀ᵐ r ∂Lev.leb, ∀ t ∈ Lev.jumps x, r < t → Separated x r t) ∧
      ∀ᵐ r ∂Lev.leb, ∀ᵐ t ∂Lev.leb, r < t → Separated x r t := by
  filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos hX, ae_all_iff.2 (ae_off_after hp hX), ae_fall hp hX] with ω hx hoff hfall
  intro x
  have hx' : IsGoodPath x := hx
  have hgood : ∀ᵐ t ∂leb, ∀ q : ℚ≥0, (q : ℝ≥0) < t → Off q (fun s => x s) (infOn x q t) := ae_all_iff.2 hoff
  have hleft : ∀ᵐ r ∂leb, ∀ t, r < t → infOn x r t < Function.leftLim x r := by
    filter_upwards [hfall, compl_mem_ae_iff.2 (leb_countable (countable_jumps hx'.cadlag))] with r h1 h2 t hrt
    have h3 : ¬ 0 < x r - Function.leftLim x r := h2
    exact (h1 t hrt).trans_le (by linarith)
  -- for almost every `t`, and for every jump `t`
  have hae : ∀ᵐ t ∂leb, ∀ r, r < t → infOn x r t < Function.leftLim x r → Separated x r t := by
    filter_upwards [hgood] with t ht r hrt hm
    exact sep_of_core hx' hrt hm (core hx' hrt hm ht)
  have hjump : ∀ t ∈ jumps x, ∀ r, r < t → infOn x r t < Function.leftLim x r → Separated x r t := by
    intro t ht r hrt hm
    obtain ⟨b, hrb, hbt, hb⟩ := const_before hx' ht hrt
    obtain ⟨s, hs, hs'⟩ : ∃ s ∈ Ioo b t, ∀ q : ℚ≥0, (q : ℝ≥0) < s → Off q (fun s => x s) (infOn x q s) := by
      by_contra h
      push Not at h
      have h1 : leb (Ioo b t) = 0 := measure_mono_null (fun s hs => by
        obtain ⟨q, h2, h3⟩ := h s hs
        exact fun h4 => h3 (h4 q h2)) hgood
      obtain ⟨c, hc1, hc2⟩ := exists_between hbt
      have h2 := measure_mono_null (show Ioc b c ⊆ Ioo b t from fun s hs => ⟨hs.1, hs.2.trans_lt hc2⟩) h1
      rw [MoT.Pf.S27_F1.leb_Ioc, ENNReal.coe_eq_zero] at h2
      exact absurd h2 (tsub_pos_of_lt hc1).ne'
    have hrs := hrb.trans_lt hs.1
    have h1 := core hx' hrs (by rw [hb s hs]; exact hm) hs'
    rw [hb s hs] at h1
    exact sep_of_core hx' hrt hm h1
  refine ⟨fun r _ t ht h => ?_, fun r _ => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := below_of_descent hx' h
    exact hjump t ht r h1 h2
  · filter_upwards [hae] with t ht h
    obtain ⟨h1, h2⟩ := below_of_descent hx' h
    exact ht r h1 h2
  · filter_upwards [hleft] with r hr t ht hrt using hjump t ht r hrt (hr t hrt)
  · filter_upwards [hleft] with r hr
    filter_upwards [hae] with t ht hrt using ht r hrt (hr t hrt)

end MoT.S33M1
