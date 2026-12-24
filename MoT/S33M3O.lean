import MoT.S33M3J
import MoT.S33M3M
import MoT.S33M3K

/-!
# 33.M3, part O: reading twice, and the clauses for the segment `[x, x+a]` on one sample
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C MoT.Zip

/-- **Reading twice is the identity.** -/
theorem Pa.refl_back {𝓓 : Type*} [MeasurableSpace 𝓓] [Nonempty 𝓓] {p a : ℝ} {x : ℝ≥0 → ℝ} {D : ℝ≥0 → 𝓓} (h : Pa x a)
    (hg : Gd p a (backRec x D 0 a)) (m : Mir x a (compPath p (backRec x D 0 a).2)) : dec (refl p a (backRec x D 0 a)) = Fw x D a := by
  have e := h.back_eq (D := D)
  have hB : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => ((x.1.1 - CT (pth p x.1) x.1.1 x.2.1 0,
      fun u : Qu => x.1.1 - CT (pth p x.1) x.1.1 x.2.1 ((1 - (u : ℚ)) * x.2.2.1)) : Vp) :=
    ((measurable_fst.comp measurable_fst).sub (meas_CT measurable_fst (measurable_fst.comp measurable_snd) measurable_const)).prodMk
      (measurable_pi_iff.2 fun _ => (measurable_fst.comp measurable_fst).sub (meas_CT measurable_fst (measurable_fst.comp measurable_snd)
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).const_mul _)))
  have h1 := root_pts (A := fun ρ : Rcd 𝓓 => ((ρ.1, fun u : Qu => ρ.1 - LT (pth p ρ) ρ.1 ((1 - (u : ℚ)) * a)) : Vp)) hB
    (d := lineTime x a) (s := fun r : segJumps x 0 a => lineTime x a - circleTime x r 0) (h.fam (D := D))
  have hok : ∀ r : segJumps x 0 a, Ok p (backRec x D 0 a) (lineTime x a - circleTime x r 0, cc x D a r) := by
    have := hg.2.1.2
    nth_rw 1 [e] at this
    exact (pts_ok _).1 this
  have e3 : (backRec x D 0 a).1 = lineTime x a := by rw [e]
  have h2 : ∀ r : segJumps x 0 a, CT (pth p (backRec x D 0 a)) (lineTime x a) (lineTime x a - circleTime x r 0) 0 = lineTime x a - r := fun r => by
    have h3 := ((hok r).circle hg.1.reg).2.2 0 le_rfl
    rw [e3] at h3
    rw [h3, ← compPath_eq]
    exact m.zero h r.2
  have h4 : refl p a (backRec x D 0 a) = _ := (congrArg (refl p a) e).trans h1
  rw [h4, dec_rep, Fw]
  refine congrArg (Prod.mk _) (congrArg (fun s => pts s _) (funext fun r => ?_))
  show lineTime x a - CT (pth p (lineTime x a, _)) (lineTime x a) (lineTime x a - circleTime x r 0) 0 = r
  rw [← e, h2 r, tsub_tsub_cancel_of_le (h.mem_seg.1 r.2).2.le]

/-- **The clauses of 33.M3 on one sample.** `X'` is the path of the backward record. -/
theorem clauses {z X' : ℝ≥0 → ℝ} {x a c : ℝ} (hz : Pa z c) (hx : 0 ≤ x) (hy : Pa (sh z (lineTime z x)) a)
    (m : Mir (sh z (lineTime z x)) a X') : let S := lineTime z (x + a)
      (∀ r ∈ segJumps z x a, jump X' (S - circleTime z r 0) = jump z r ∧
        (∀ᵐ h' ∂volume.restrict (Ioo 0 (jump z r)), circleTime X' (S - circleTime z r 0) (jump z r - h') = S - circleTime z r h') ∧
        circleTime X' (S - circleTime z r 0) 0 = S - r) ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 a), lineTime X' (a - y) = S - lineTime z (x + y)) ∧
      ∀ r ∈ segJumps z x a, lineCoord X' (S - circleTime z r 0) = x + a - lineCoord z r ∧
        ∀ s ∈ segJumps z x a, r < s → s < circleTime z r 0 →
          height X' (S - circleTime z r 0) (S - circleTime z s 0) = jump z r - height z r s := by
  intro S
  have hS : S = lineTime z x + lineTime (sh z (lineTime z x)) a := sh_line hz hx hy.pos.le
  have hr' : ∀ r ∈ segJumps z x a, ∃ r₀ ∈ segJumps (sh z (lineTime z x)) 0 a, r = lineTime z x + r₀ := fun r hr => by
    have h1 := add_tsub_cancel_of_le hr.2.1.le
    exact ⟨r - lineTime z x, (sh_seg hz hx hy).1 (by rw [h1]; exact hr), h1.symm⟩
  have hc : ∀ r ∈ segJumps (sh z (lineTime z x)) 0 a, ∀ b ∈ Icc 0 (jump (sh z (lineTime z x)) r),
      S - circleTime z (lineTime z x + r) b = lineTime (sh z (lineTime z x)) a - circleTime (sh z (lineTime z x)) r b := fun r hr b hb => by
    rw [hS, sh_circle hz hx (hy.mem_seg.1 hr).1 hb, add_tsub_add_eq_tsub_left]
  have hc0 : ∀ r ∈ segJumps (sh z (lineTime z x)) 0 a,
      S - circleTime z (lineTime z x + r) 0 = lineTime (sh z (lineTime z x)) a - circleTime (sh z (lineTime z x)) r 0 := fun r hr =>
    hc r hr 0 ⟨le_rfl, le_of_lt (hy.mem_seg.1 hr).1⟩
  refine ⟨fun r hr => ?_, ?_, fun r hr => ?_⟩
  · obtain ⟨r, hq, rfl⟩ := hr' r hr
    replace hr := hq
    rw [hc0 r hr, sh_jump hz hx]
    refine ⟨m.jmp r hr, ?_, ?_⟩
    · filter_upwards [m.heights hy hr, ae_restrict_mem measurableSet_Ioo] with h' h1 h2
      rw [h1, hc r hr h' ⟨h2.1.le, h2.2.le⟩]
    · rw [m.zero hy hr, hS, add_tsub_add_eq_tsub_left]
  · filter_upwards [m.lines hy, ae_restrict_mem measurableSet_Ioo] with y h1 h2
    rw [h1, hS, sh_line hz hx h2.1.le, add_tsub_add_eq_tsub_left]
  · obtain ⟨r, hq, rfl⟩ := hr' r hr
    replace hr := hq
    rw [hc0 r hr, m.coord hy hr, sh_coord hz hx]
    refine ⟨by ring, fun s hs hrs hsr => ?_⟩
    obtain ⟨s, hq', rfl⟩ := hr' s hs
    replace hs := hq'
    have hj := (hy.mem_seg.1 hr).1
    rw [sh_circle hz hx hj ⟨le_rfl, le_of_lt hj⟩, add_lt_add_iff_left] at hsr
    rw [hc0 s hs, sh_jump hz hx, sh_height hz hx]
    exact Mir.height m hy hr hs ((add_lt_add_iff_left _).1 hrs) hsr

end MoT.S33M3
