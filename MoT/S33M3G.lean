import MoT.S33M3F
import MoT.S33M3E

/-!
# 33.M3, part G: the forward record is good, and its reversal is explicit
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C MoT.Zip

/-- The path is the locally uniform limit of the compensated sums of its jumps. -/
structure Pc (p : ℝ) (x : ℝ≥0 → ℝ) : Prop where
  fin : ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ z in Iic t ×ˢ Ioi (un n), ENNReal.ofReal z.2 ∂markMeasure (jumps x) (jump x) ≠ ⊤
  unif : ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => Sn 1 p (markMeasure (jumps x) (jump x)) n t) x atTop (Iic T)

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {p a : ℝ} {x : ℝ≥0 → ℝ} {D : ℝ≥0 → 𝓓}

/-- The size and the mark of a jump before `τ_a`. -/
def cc (x : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (a : ℝ) (r : segJumps x 0 a) : ℝ × 𝓓 := (jump x r, D r)

/-- The forward record of `[0,a]`. -/
def Fw (x : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (a : ℝ) : Rcd 𝓓 := (lineTime x a, pts (fun r : segJumps x 0 a => (r : ℝ≥0)) (cc x D a))

omit [MeasurableSpace 𝓓] in
theorem Pa.dur (h : Pa x a) : segDur x 0 a = lineTime x a := by rw [segDur, h.line0, zero_add, tsub_zero]

theorem Pa.fwd_eq (h : Pa x a) : fwdRec x D 0 a = Fw x D a := by
  rw [fwdRec, h.dur, h.line0]
  simp only [tsub_zero]
  rfl

theorem Pa.back_eq (h : Pa x a) : backRec x D 0 a = (lineTime x a, pts (fun r : segJumps x 0 a => lineTime x a - circleTime x r 0) (cc x D a)) := by
  rw [backRec, h.dur, zero_add]
  rfl

omit [MeasurableSpace 𝓓] in
theorem Pa.fam (h : Pa x a) : Fam (cc x D a) := by
  refine ⟨fun r => (h.mem_seg.1 r.2).1, fun δ hδ => ?_⟩
  refine Set.Finite.of_finite_image ((finite_jumps h.good.cadlag hδ (lineTime x a)).subset ?_) Subtype.val_injective.injOn
  rintro _ ⟨r, hr, rfl⟩
  exact ⟨(h.mem_seg.1 r.2).2.le, lt_of_lt_of_le hr (le_abs_self _)⟩

theorem Pa.nu_eq (h : Pa x a) : nu (Fw x D a) = (markMeasure (jumps x) (jump x)).restrict (Iio (lineTime x a) ×ˢ univ) := by
  have hB : MeasurableSet (Iio (lineTime x a) ×ˢ univ : Set (ℝ≥0 × ℝ)) := measurableSet_Iio.prod MeasurableSet.univ
  have e : nu (Fw x D a) = Measure.sum fun r : segJumps x 0 a => Measure.dirac ((r : ℝ≥0), jump x r) :=
    map_pts (measurable_fst.prodMk (measurable_fst.comp measurable_snd)) _ _
  refine Measure.ext fun A hA => ?_
  rw [e, Measure.restrict_apply hA, markMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ (hA.inter hB)]
  rw [tsum_subtype (segJumps x 0 a) fun r => Measure.dirac (r, jump x r) A,
    tsum_subtype (jumps x) fun r => Measure.dirac (r, jump x r) (A ∩ Iio (lineTime x a) ×ˢ univ)]
  refine tsum_congr fun r => ?_
  simp only [indicator_apply, Measure.dirac_apply' _ hA, Measure.dirac_apply' _ (hA.inter hB)]
  by_cases h1 : r ∈ jumps x <;> by_cases h2 : r < lineTime x a <;> by_cases h3 : (r, jump x r) ∈ A <;>
    simp [h.mem_seg, h1, h2, h3]

theorem Pa.Sn_eq (h : Pa x a) (n : ℕ) {t : ℝ≥0} (ht : t < lineTime x a) :
    Sn 1 p (nu (Fw x D a)) n t = Sn 1 p (markMeasure (jumps x) (jump x)) n t := by
  rw [Sn, Sn, h.nu_eq, Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi), inter_eq_left.2]
  exact prod_mono (fun s hs => lt_of_le_of_lt hs ht) (subset_univ _)

theorem Pa.pth_eq (h : Pa x a) (hc : Pc p x) : ∀ t < lineTime x a, pth p (Fw x D a) t = x t := by
  intro t ht
  have h1 := (hc.unif t).tendsto_at (mem_Iic.2 le_rfl)
  exact (h1.congr fun n => (h.Sn_eq n ht).symm).limUnder_eq

theorem Pa.ur (h : Pa x a) (hc : Pc p x) : Ur p (Fw x D a) := by
  refine ⟨fun n => ?_, fun i k hi => ?_⟩
  · rw [h.nu_eq, Measure.restrict_restrict (MeasurableSet.univ.prod measurableSet_Ioi)]
    refine ne_top_of_le_ne_top (hc.fin n (lineTime x a)) (lintegral_mono_set ?_)
    rintro z ⟨h1, h2⟩
    exact ⟨mem_Iic.2 (le_of_lt (mem_Iio.1 h2.1)), h1.2⟩
  · obtain ⟨m, hm⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 (hc.unif (q i)) (1 / ((k : ℝ) + 1)) (by positivity))
    refine ⟨m, fun n hn j hj => ?_⟩
    have hjS : q j < lineTime x a := lt_of_le_of_lt hj hi
    rw [h.Sn_eq n hjS, h.pth_eq hc _ hjS, abs_sub_comm]
    exact (hm n hn (q j) hj).le

theorem Pa.gd (h : Pa x a) (hc : Pc p x) : Gd p a (Fw x D a) := by
  have hy := h.pth_eq (D := D) hc
  have hreg := (h.ur (D := D) hc).reg
  refine ⟨h.ur hc, ⟨h.fam.bands _, (pts_ok _).2 fun r => ?_⟩, fun u => ?_⟩
  · obtain ⟨hr, hrS⟩ := h.mem_seg.1 r.2
    have h0 : 0 < (r : ℝ≥0) := pos_of_jump (x := x) (ne_of_gt hr)
    have hL : Ll (pth p (Fw x D a)) r = Function.leftLim x r := (Ll_congr hy hrS).trans ((h.reg _).left_value hrS h0)
    refine ⟨⟨h0, hrS, ?_⟩, ?_⟩
    · show Rr (pth p (Fw x D a)) r - Ll (pth p (Fw x D a)) r = jump x r
      rw [hL, hreg.value hrS, hy _ hrS, jump]
    · obtain ⟨t, h1, h2, h3⟩ := h.circle_seen hr hrS
      obtain ⟨k, k1, k2, k3⟩ := (h.reg _).seen h1 h3 h2
      refine ⟨k, k1, k2, ?_⟩
      show pth p (Fw x D a) (q k) < Ll (pth p (Fw x D a)) r
      rw [hL, hy _ k2]
      exact k3
  · have hu : (0 : ℝ) ≤ (u : ℚ) := by exact_mod_cast u.2.1
    have hu1 : ((u : ℚ) : ℝ) < 1 := by exact_mod_cast u.2.2
    obtain ⟨t, h1, h2⟩ := h.line_seen (mul_nonneg hu h.pos.le) (by nlinarith [h.pos] : ((u : ℚ) : ℝ) * a < a)
    obtain ⟨k, -, k2, k3⟩ := (h.reg _).seen le_rfl h2 h1
    exact ⟨k, k2, by rw [hy _ k2]; exact k3⟩

/-- **The reversal of the forward record.** -/
theorem Pa.refl_eq (h : Pa x a) (hc : Pc p x) : refl p a (Fw x D a) =
    rep (lineTime x a, fun u : Qu => lineTime x a - lineTime x ((1 - (u : ℚ)) * a))
      (fun r : segJumps x 0 a => (lineTime x a - circleTime x r 0, fun u : Qu => lineTime x a - circleTime x r ((1 - (u : ℚ)) * jump x r)))
      (cc x D a) := by
  have hy := h.pth_eq (D := D) hc
  have hB : Measurable fun x : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) => ((x.1.1 - CT (pth p x.1) x.1.1 x.2.1 0,
      fun u : Qu => x.1.1 - CT (pth p x.1) x.1.1 x.2.1 ((1 - (u : ℚ)) * x.2.2.1)) : Vp) :=
    ((measurable_fst.comp measurable_fst).sub (meas_CT measurable_fst (measurable_fst.comp measurable_snd) measurable_const)).prodMk
      (measurable_pi_iff.2 fun _ => (measurable_fst.comp measurable_fst).sub (meas_CT measurable_fst (measurable_fst.comp measurable_snd)
        ((measurable_fst.comp (measurable_snd.comp measurable_snd)).const_mul _)))
  have h1 := root_pts (A := fun ρ : Rcd 𝓓 => ((ρ.1, fun u : Qu => ρ.1 - LT (pth p ρ) ρ.1 ((1 - (u : ℚ)) * a)) : Vp)) hB
    (d := lineTime x a) (s := fun r : segJumps x 0 a => (r : ℝ≥0)) (h.fam (D := D))
  have hu : ∀ u : Qu, (0 : ℝ) ≤ 1 - ((u : ℚ) : ℝ) ∧ (1 - ((u : ℚ) : ℝ)) ≤ 1 := fun u => by
    have h2 : (0 : ℝ) ≤ (u : ℚ) := by exact_mod_cast u.2.1
    have h3 : ((u : ℚ) : ℝ) < 1 := by exact_mod_cast u.2.2
    constructor <;> linarith
  refine h1.trans ?_
  congr 1
  · refine Prod.ext rfl (funext fun u => ?_)
    show lineTime x a - LT (pth p (Fw x D a)) (lineTime x a) _ = _
    rw [LT_congr hy, h.LT_line (mul_nonneg (hu u).1 h.pos.le) (by nlinarith [h.pos, (hu u).2])]
  · funext r
    have hrS := (h.mem_seg.1 r.2).2
    have hl : 0 < jump x r := (h.mem_seg.1 r.2).1
    refine Prod.ext ?_ (funext fun u => ?_)
    · show lineTime x a - CT (pth p (Fw x D a)) (lineTime x a) r 0 = _
      rw [CT_congr hy hrS, h.CT_circle r.2 le_rfl]
    · show lineTime x a - CT (pth p (Fw x D a)) (lineTime x a) r ((1 - (u : ℚ)) * jump x r) = _
      rw [CT_congr hy hrS, h.CT_circle r.2 (mul_nonneg (hu u).1 hl.le)]

end MoT.S33M3
