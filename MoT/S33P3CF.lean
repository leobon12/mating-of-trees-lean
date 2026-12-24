import MoT.S33P3CC
import MoT.S33P3CD
import MoT.S33M3

/-!
# Piece 33.P3c, part F: almost every path of the stable process has the properties `Rev`

33.M3 is used for the segments `[0,N]` only, with trivial marks. The uniform convergence of the compensated sums on `[0,τ_N)` is a measurable property of the
record; it holds for the forward record, so for the backward record, which has the same law.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.Lev MoT.S33J1
open MoT.Pf.S27_F1 (un mm Sn Phi un_pos measurable_Sn)

/-- The record without marks. -/
def two (N : Measure (ℝ≥0 × ℝ × Unit)) : Measure (ℝ≥0 × ℝ) := N.map fun q => (q.1, q.2.1)

/-- The compensated sums of the record converge uniformly before its duration. -/
def Unif (p : ℝ) : Set (ℝ≥0 × Measure (ℝ≥0 × ℝ × Unit)) :=
  {r | ∀ k : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m → ∀ n : ℕ, M ≤ n → ∀ i : ℕ × ℕ, (i.1 : ℝ≥0) / 2 ^ i.2 < r.1 →
    |Sn 1 p (two r.2) m ((i.1 : ℝ≥0) / 2 ^ i.2) - Sn 1 p (two r.2) n ((i.1 : ℝ≥0) / 2 ^ i.2)| ≤ 1 / (k + 1)}

theorem measurable_two : Measurable two := Measure.measurable_map _ (by fun_prop)

theorem measurableSet_unif (p : ℝ) : MeasurableSet (Unif p) := by
  have h1 : ∀ (n : ℕ) (t : ℝ≥0), Measurable fun r : ℝ≥0 × Measure (ℝ≥0 × ℝ × Unit) => Sn 1 p (two r.2) n t := fun n t =>
    (measurable_Sn 1 p n t).comp (measurable_two.comp measurable_snd)
  unfold Unif
  simp only [ofPred_forall, ofPred_exists]
  refine .iInter fun k => .iUnion fun M => .iInter fun m => .iInter fun _ => .iInter fun n => .iInter fun _ => .iInter fun i => ?_
  exact (measurableSet_lt measurable_const measurable_fst).imp (measurableSet_le ((h1 m _).sub (h1 n _)).abs measurable_const)

variable {x : ℝ≥0 → ℝ} {p : ℝ}

theorem two_points {J : Set ℝ≥0} (g : ℝ≥0 → ℝ≥0) (D : ℝ≥0 → Unit) :
    two (Measure.sum fun v : J => Measure.dirac (g v, jump x v, D v)) = Measure.sum fun v : J => Measure.dirac (g v, jump x v) := by
  have hm : Measurable fun q : ℝ≥0 × ℝ × Unit => (q.1, q.2.1) := by fun_prop
  rw [two, Measure.map_sum hm.aemeasurable]
  congr 1
  funext v
  rw [Measure.map_dirac' hm]

theorem two_back (D : ℝ≥0 → Unit) (N : ℕ) : two (Zip.backRec x D 0 N).2 = bck x N :=
  two_points (x := x) (J := Zip.segJumps x 0 N) (fun v => lineTime x (0 + N) - circleTime x v 0) D

/-- Before the time `τ_N` the forward record has the sums of the path. -/
theorem fwd_sum (h0 : lineTime x 0 = 0) (D : ℝ≥0 → Unit) (N n : ℕ) {q : ℝ≥0} (hq : q < lineTime x N) :
    Sn 1 p (two (Zip.fwdRec x D 0 N).2) n q = Sn 1 p (fwd x) n q := by
  have h1 : two (Zip.fwdRec x D 0 N).2 = Measure.sum fun v : Zip.segJumps x 0 N => Measure.dirac ((v : ℝ≥0) - lineTime x 0, jump x v) :=
    two_points (x := x) (J := Zip.segJumps x 0 N) (fun v => v - lineTime x 0) D
  rw [h1, Sn_eq, Sn_eq, lab_set (x := x) (J := Zip.segJumps x 0 N) (fun _ h => h.1) (fun v => v - lineTime x 0) n measurableSet_Iic,
    lab_fwd n measurableSet_Iic]
  congr 2
  refine tsum_congr fun v => ?_
  by_cases h : v ∈ jumps x
  · simp only [h, true_and, mem_Iic, h0, tsub_zero]
    by_cases h2 : v ≤ q
    · have h3 : v ∈ Zip.segJumps x 0 N := ⟨h, by rw [h0, zero_add]; exact ⟨jump_pos h, h2.trans_lt hq⟩⟩
      simp [h2, h3]
    · simp [h2]
  · have h3 : v ∉ Zip.segJumps x 0 N := fun h' => h h'.1
    simp [h, h3]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ}

theorem trivial_marks (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) :
    CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) (fun _ _ => ())
      (fun r ω => (Kernel.const ℝ (Measure.dirac ()) : Kernel ℝ Unit) (jump (path X ω) r)) := by
  intro n V _ _ _ G _ A hA
  simp only [Kernel.const_apply, Measure.dirac_apply' _ (hA _), lintegral_const, Measure.restrict_apply_univ]
  by_cases h : ∀ i, () ∈ A i
  · simp [h]
  · have h1 : (G ∩ {ω : Ω | ∀ i, () ∈ A i}) = ∅ := by ext; simp [h]
    obtain ⟨i, hi⟩ := not_forall.1 h
    rw [h1, measure_empty, Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _), zero_mul]

/-- **Almost every path has the properties `Rev`.** -/
theorem ae_rev (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, Rev p (path X ω) := by
  obtain ⟨N, hNm, hN, hae⟩ := MoT.Pf.S27_F1.stable_jumps hX hp one_pos
  set K : Kernel ℝ Unit := Kernel.const ℝ (Measure.dirac ())
  set D : ℝ≥0 → Ω → Unit := fun _ _ => ()
  have hzero : ∀ᵐ ω ∂P, lineTime (path X ω) 0 = 0 := by
    filter_upwards [MoT.Pf.S27_F3.f3_both_signs hp hX] with ω h
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    obtain ⟨t, ht, h1⟩ := (h ε hε).1
    rw [zero_add]
    have h2 : path X ω t < -(0 : ℝ) := by rw [neg_zero]; exact h1
    have h3 : lineTime (path X ω) 0 ≤ t := csInf_le (OrderBot.bddBelow _) h2
    exact h3.trans ht
  have hsum : ∀ᵐ ω ∂P, N ω = fwd (path X ω) ∧ (∀ T, TendstoUniformlyOn (fun n t => Sn 1 p (fwd (path X ω)) n t) (path X ω) atTop (Iic T)) ∧
      ∀ n t, labt (fwd (path X ω)) n (Iic t) ≠ ⊤ := by
    filter_upwards [hae, MoT.Pf.S27_F1.ae_uniform hN hNm one_pos hp, MoT.Pf.S27_F1.ae_fin hN hNm one_pos hp] with ω h1 h2 h3
    have h4 : N ω = fwd (path X ω) := h1.2.2.2
    rw [← h4]
    refine ⟨rfl, fun T => ?_, fun n t => ?_⟩
    · have := h2 T
      rwa [← show path X ω = Phi 1 p (N ω) from h1.2.2.1] at this
    · rw [labt, MoT.Pf.S27_F1.lab_apply _ n measurableSet_Iic]; exact h3.1 n t
  have hgood := MoT.S27F4.ae_isGoodPath hp one_pos hX
  have hback : ∀ᵐ ω ∂P, ∀ M : ℕ, 0 < M → Zip.backRec (path X ω) (path D ω) 0 M ∈ Unif p ∧
      Mirror (path X ω) (Zip.compPath p (Zip.backRec (path X ω) (path D ω) 0 M).2) M := by
    refine ae_all_iff.2 fun M => ?_
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · exact Eventually.of_forall fun ω h => absurd h0 h.ne'
    have hM : (0 : ℝ) < M := Nat.cast_pos.2 h0
    obtain ⟨hid, -, -, hcl⟩ := MoT.S33M3.mirror K hp hX D (trivial_marks P X) (x := 0) (a := M) le_rfl hM
    have h1 : ∀ᵐ ω ∂P, Zip.fwdRec (path X ω) (path D ω) 0 M ∈ Unif p := by
      filter_upwards [hsum, hzero, hgood] with ω h2 h3 hx k
      obtain ⟨m₀, hm⟩ := Metric.uniformCauchySeqOn_iff.1 (h2.2.1 (lineTime (path X ω) M)).uniformCauchySeqOn (1 / (k + 1)) (by positivity)
      refine ⟨m₀, fun m h4 n h5 i hi => ?_⟩
      have h6 : (i.1 : ℝ≥0) / 2 ^ i.2 < lineTime (path X ω) M := by
        have h7 : (Zip.fwdRec (path X ω) (path D ω) 0 M).1 = lineTime (path X ω) M := by
          simp only [Zip.fwdRec, Zip.segDur, zero_add, h3, tsub_zero]
        rwa [h7] at hi
      rw [fwd_sum h3 _ M m h6, fwd_sum h3 _ M n h6, ← Real.dist_eq]
      exact (hm m h4 n h5 _ h6.le).le
    filter_upwards [hid.symm.ae_mem_snd (measurableSet_unif p) h1, hcl, hzero, hgood] with ω h2 h3 h4 hx _
    refine ⟨h2, ?_, ?_⟩
    · intro v hv hv'
      have := h3.1 v ((mem_seg hx h4).2 ⟨hv, hv'⟩)
      simp only [zero_add] at this
      exact this.2
    · have := h3.2.1
      simp only [zero_add] at this
      exact this
  filter_upwards [hsum, hzero, hgood, hback] with ω h1 h2 hx h3
  have hS : Sums p (path X ω) := by
    refine ⟨hx, h2, h1.2.2, fun t => (h1.2.1 t).tendsto_at (mem_Iic.2 le_rfl), fun M ε hε => ?_⟩
    rcases Nat.eq_zero_or_pos M with h0 | h0
    · subst h0
      refine ⟨0, fun m _ n _ i hi => ?_⟩
      rw [Nat.cast_zero, h2] at hi
      exact absurd hi not_lt_zero
    · obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m₀, hm⟩ := (h3 M h0).1 k
      refine ⟨m₀, fun m h4 n h5 i hi => ?_⟩
      have h7 : (Zip.backRec (path X ω) (path D ω) 0 M).1 = lineTime (path X ω) M := by
        simp only [Zip.backRec, Zip.segDur, zero_add, h2, tsub_zero]
      have h6 := hm m h4 n h5 i (by rw [h7]; exact hi)
      rw [two_back] at h6
      exact h6.trans hk.le
  exact hS.rev (fun M => Zip.compPath p (Zip.backRec (path X ω) (path D ω) 0 M).2)
    (fun M t => by rw [comp_eq]; exact congrArg (fun ν => Phi 1 p ν t) (two_back (path D ω) M)) fun M hM => (h3 M hM).2

end MoT.S33P3C
