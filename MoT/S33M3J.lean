import MoT.S33M3G
import MoT.S33M3H
import MoT.S33M3I

/-!
# 33.M3, part J: the hypotheses of the limit theorem on one sample
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C MoT.Zip MoT.Sk33

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {p a : ℝ} {x : ℝ≥0 → ℝ} {D : ℝ≥0 → 𝓓}

/-- A good point: its passages exist, and are read by `CT`. -/
theorem Ok.circle {ρ : Rcd 𝓓} {s : ℝ≥0} {c : ℝ × 𝓓} (h : Ok p ρ (s, c)) (hr : Reg (pth p ρ) ρ.1) :
    {t | s ≤ t ∧ pth p ρ t < Function.leftLim (pth p ρ) s}.Nonempty ∧ jump (pth p ρ) s = c.1 ∧
      ∀ u : ℝ, 0 ≤ u → CT (pth p ρ) ρ.1 s u = circleTime (pth p ρ) s u := by
  obtain ⟨⟨h0, h1, h2⟩, k, k1, k2, k3⟩ := h
  have hL := hr.left_value h1 h0
  replace k3 : pth p ρ (q k) < Ll (pth p ρ) s := k3
  replace h2 : Rr (pth p ρ) s - Ll (pth p ρ) s = c.1 := h2
  rw [hL] at k3 h2
  rw [hr.value h1] at h2
  exact ⟨⟨q k, k1, k3⟩, h2, fun u hu => CT_eq hr h0 ⟨q k, k1, by linarith, k2⟩⟩

theorem Gd.line {ρ : Rcd 𝓓} (h : Gd p a ρ) (u : Qu) : {t | pth p ρ t < -(((u : ℚ) : ℝ) * a)}.Nonempty ∧
    vL p a ρ u = lineTime (pth p ρ) (((u : ℚ) : ℝ) * a) := by
  obtain ⟨k, k1, k2⟩ := h.2.2 u
  exact ⟨⟨q k, k2⟩, LT_eq h.1.reg ⟨q k, k2, k1⟩⟩

/-- Every fraction is finally a multiple of `1/N`, `N = n!`. -/
theorem frac (u : Qu) : ∀ᶠ n in atTop, ∃ j : ℕ, j < Nn n ∧ ((u : ℚ) : ℝ) = j / Nn n := by
  filter_upwards [eventually_ge_atTop (u : ℚ).den] with n hn
  obtain ⟨k, hk⟩ := Nat.dvd_factorial (u : ℚ).den_pos hn
  have hN : (0 : ℝ) < Nn n := by exact_mod_cast Nn_pos n
  have hd : (0 : ℝ) < (u : ℚ).den := by exact_mod_cast (u : ℚ).den_pos
  have h1 : ((u : ℚ) : ℝ) = (((u : ℚ).num.toNat * k : ℕ) : ℝ) / Nn n := by
    have h2 : (((u : ℚ).num.toNat : ℕ) : ℝ) = (u : ℚ).num := by exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.2 u.2.1)
    have h3 : (Nn n : ℝ) = (u : ℚ).den * k := by exact_mod_cast hk
    have h4 : (k : ℝ) ≠ 0 := fun h0 => by rw [h3, h0, mul_zero] at hN; exact lt_irrefl _ hN
    rw [Nat.cast_mul, h2, h3, mul_div_mul_right _ _ h4]
    exact_mod_cast (Rat.num_div_den (u : ℚ)).symm
  refine ⟨_, ?_, h1⟩
  have h5 := (u_mem u).2
  rw [h1, div_lt_one hN] at h5
  exact_mod_cast h5

section Back
variable [Nonempty 𝓓]

/-- **What the limit theorem says on one sample.** -/
theorem Pa.mir (h : Pa x a) (hc : Pc p x) (hg : Gd p a (dec (refl p a (Fw x D a)))) (hC : Cn p a (refl p a (Fw x D a))) :
    dec (refl p a (Fw x D a)) = backRec x D 0 a ∧ Gd p a (backRec x D 0 a) ∧ Mir x a (compPath p (backRec x D 0 a).2) := by
  have e : dec (refl p a (Fw x D a)) = backRec x D 0 a := by rw [h.refl_eq hc, dec_rep, h.back_eq]
  rw [h.refl_eq hc, Cn_iff h.fam] at hC
  rw [e] at hg
  refine ⟨e, hg, ?_⟩
  rw [compPath_eq]
  have e2 := h.back_eq (D := D)
  obtain ⟨h1, h2⟩ := hC
  dsimp only at h1 h2
  rw [← e2] at h1 h2
  have e3 : (backRec x D 0 a).1 = lineTime x a := by rw [e2]
  have hok : ∀ r : segJumps x 0 a, Ok p (backRec x D 0 a) (lineTime x a - circleTime x r 0, cc x D a r) := by
    have := hg.2.1.2
    nth_rw 1 [e2] at this
    exact (pts_ok _).1 this
  refine ⟨fun u => ⟨(hg.line u).1, ?_⟩, fun r hr u => ?_, fun r hr => ((hok ⟨r, hr⟩).circle hg.1.reg).1,
    fun r hr => ((hok ⟨r, hr⟩).circle hg.1.reg).2.1⟩
  · rw [← (hg.line u).2]
    exact (congrFun h1 u).symm
  · have h3 := congrFun (h2 ⟨r, hr⟩) u
    rw [← ((hok ⟨r, hr⟩).circle hg.1.reg).2.2 _ (mul_nonneg (u_mem u).1 (le_of_lt (h.mem_seg.1 hr).1))]
    exact h3.symm

end Back

/-- The rearranged record as a family of points. -/
theorem Pa.rearr_eq (h : Pa x a) (ε : ℝ) (N : ℕ) : rearrRec x D a ε N = (lineTime x a, pts (fun r : segJumps x 0 a => rearrStart x a ε N r) (cc x D a)) := by
  rw [rearrRec, h.dur]
  rfl

/-- The passages of the line in the rearranged paths converge. -/
theorem Pa.lim_line (_h : Pa x a) (hg : ∀ n, Gd p a (rearrRec x D a (en n) (Nn n)))
    (h2 : ∀ n, ∀ j : ℕ, j < Nn n → lineTime (compPath p (rearrRec x D a (en n) (Nn n)).2) (j * a / Nn n) = lineTime x a - lineTime x (a - j * a / Nn n))
    (u : Qu) : Tendsto (fun n => vL p a (rearrRec x D a (en n) (Nn n)) u) atTop (𝓝 (lineTime x a - lineTime x ((1 - (u : ℚ)) * a))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [frac u] with n hn
  obtain ⟨j, hj, hu⟩ := hn
  rw [((hg n).line u).2, ← compPath_eq]
  have e : ((u : ℚ) : ℝ) * a = j * a / Nn n := by rw [hu]; ring
  rw [e, h2 n j hj, ← e]
  congr 2
  ring

/-- The passages of a circle in the rearranged paths converge. -/
theorem Pa.lim_circle (h : Pa x a) (hg : ∀ n, Gd p a (rearrRec x D a (en n) (Nn n))) {r : ℝ≥0} (hr : r ∈ segJumps x 0 a)
    (h2 : ∀ n, en n < jump x r → ∀ j : ℕ, j ≤ Nn n →
      circleTime (compPath p (rearrRec x D a (en n) (Nn n)).2) (rearrStart x a (en n) (Nn n) r) (j * jump x r / Nn n) =
        rearrStart x a (en n) (Nn n) r + (circleTime x r 0 - circleTime x r (jump x r - j * jump x r / Nn n)))
    (h3 : Tendsto (fun n => rearrStart x a (en n) (Nn n) r) atTop (𝓝 (lineTime x a - circleTime x r 0))) (u : Qu) :
    Tendsto (fun n => vC p (rearrRec x D a (en n) (Nn n)) (rearrStart x a (en n) (Nn n) r) (jump x r) u) atTop
      (𝓝 (lineTime x a - circleTime x r ((1 - (u : ℚ)) * jump x r))) := by
  obtain ⟨hr1, hr2⟩ := h.mem_seg.1 hr
  have hl : 0 < jump x r := hr1
  have hu0 := u_mem u
  have h4 : circleTime x r ((1 - ((u : ℚ) : ℝ)) * jump x r) ≤ circleTime x r 0 :=
    h.circle_anti hr1 le_rfl (mul_nonneg (by linarith) hl.le) (by nlinarith)
  have h5 := h3.add_const (circleTime x r 0 - circleTime x r ((1 - ((u : ℚ) : ℝ)) * jump x r))
  rw [tsub_add_tsub_cancel (h.circle_lt_S hr1 hr2).le h4] at h5
  refine h5.congr' ?_
  filter_upwards [frac u, tendsto_en.eventually (gt_mem_nhds hl)] with n hn hn'
  obtain ⟨j, hj, hu⟩ := hn
  have hok : Ok p (rearrRec x D a (en n) (Nn n)) (rearrStart x a (en n) (Nn n) r, cc x D a ⟨r, hr⟩) := by
    have := (hg n).2.1.2
    nth_rw 1 [h.rearr_eq] at this
    exact (pts_ok _).1 this ⟨r, hr⟩
  have h6 := (hok.circle (hg n).1.reg).2.2 (((u : ℚ) : ℝ) * jump x r) (mul_nonneg hu0.1 hl.le)
  have e : ((u : ℚ) : ℝ) * jump x r = j * jump x r / Nn n := by rw [hu]; ring
  show _ = CT _ _ _ _
  rw [h6, ← compPath_eq, e, h2 n hn' j hj.le, ← e]
  congr 3
  ring

end MoT.S33M3
