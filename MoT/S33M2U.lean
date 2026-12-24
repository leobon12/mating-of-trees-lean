import MoT.S33M2T
import MoT.S33M2N

/-!
# 33.M2, part U: the law after `n` steps, and the good paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

section
variable {α : Type*} [MeasurableSpace α]

theorem meas_sel {β : Type*} [MeasurableSpace β] {κ : α → ℕ} (hκ : Measurable κ) {f : ℕ → α → β} (hf : ∀ k, Measurable (f k)) :
    Measurable fun a => f (κ a) a :=
  (measurable_from_prod_countable_right (f := fun q : ℕ × α => f q.1 q.2) hf).comp (hκ.prodMk measurable_id)

theorem meas_swp {T : α → ℕ → ℝ≥0} (hT : ∀ k, Measurable fun a => T a k) {t : α → ℝ≥0} (ht : Measurable t) (N : ℕ) :
    Measurable fun a => swp (T a) N (t a) := by
  have hb : Measurable fun a => blk (T a) N (t a) := by
    simp only [blk, Finset.card_filter]
    exact Finset.measurable_fun_sum _ fun j _ => Measurable.ite (measurableSet_lt (hT _) ht) measurable_const measurable_const
  have h1 : Measurable fun a => T a (blk (T a) N (t a) + 1) := meas_sel hb (f := fun k a => T a (k + 1)) fun k => hT _
  have h2 : Measurable fun a => T a (blk (T a) N (t a)) := meas_sel hb (f := fun k a => T a k) fun k => hT _
  have h4 : MeasurableSet {a | T a N < t a} := measurableSet_lt (hT N) ht
  have h5 : MeasurableSet {a | t a = 0} := ht (measurableSet_singleton 0)
  have h3 : MeasurableSet {a | t a = 0 ∨ T a N < t a} := h5.union h4
  exact Measurable.ite h3 ht (((hT N).sub h1).add (ht.sub h2))

theorem meas_tmap {h : α → ℝ} (hh : Measurable h) {z : α → ℝ≥0 → ℝ} (hz : Measurable z) {σ t : α → ℝ≥0} (hσ : Measurable σ)
    (ht : Measurable t) (N : ℕ) : Measurable fun a => tmap N (h a) (z a) (σ a) (t a) :=
  Measurable.ite (measurableSet_lt ht hσ) ht
    (hσ.add (meas_swp (fun k => measurable_tk hh (measurable_aft hz hσ) k) (ht.sub hσ) N))

end

theorem measurable_zs (ε a : ℝ) (N n : ℕ) : Measurable (zs ε a N n) := by
  induction n with
  | zero => exact measurable_stp N measurable_id measurable_const measurable_const
  | succ n ih => exact measurable_stp N ih ((measurable_tm ε n).comp ih) (((measurable_sz ε n).comp ih).div_const _)

theorem measurable_ph (ε a : ℝ) (N n : ℕ) {g : (ℝ≥0 → ℝ) → ℝ≥0} (hg : Measurable g) : Measurable fun x => ph ε a N n x (g x) := by
  induction n with
  | zero => exact meas_tmap measurable_const measurable_id measurable_const hg N
  | succ n ih =>
    have hz := measurable_zs ε a N n
    exact meas_tmap (((measurable_sz ε n).comp hz).div_const _) hz ((measurable_tm ε n).comp hz) ih N

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **The law after `n` steps.** -/
theorem law_all (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) (n : ℕ) : IsPosStable p 1 (fun t ω => zs ε a N n (path X ω) t) P ∧
      P.map (fun ω => zs ε a N n (path X ω)) = P.map (path X) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  have hm : ∀ n, Measurable fun ω => zs ε a N n (path X ω) := fun n => (measurable_zs ε a N n).comp hpath
  have key : ∀ n, P.map (fun ω => zs ε a N n (path X ω)) = P.map (path X) → (∀ᵐ ω ∂P, IsCadlag (zs ε a N n (path X ω))) →
      IsPosStable p 1 (fun t ω => zs ε a N n (path X ω) t) P := fun n h1 h2 =>
    posStable_of_law hX ⟨(hm n).aemeasurable, hpath.aemeasurable, h1⟩ (fun t => ((measurable_pi_apply t).comp (hm n)).aemeasurable) h2
  induction n with
  | zero =>
    have h1 : P.map (fun ω => zs ε a N 0 (path X ω)) = P.map (path X) := by
      refine (Measure.map_congr ?_).trans (Ro_law hp hX hXm (div_pos ha hN') N)
      filter_upwards [ae_reg hp hX] with ω h
      exact stp_zero h N _
    refine ⟨key 0 h1 ?_, h1⟩
    filter_upwards [ae_reg hp hX] with ω h
    exact stp_cadlag h.cad (by rw [aft_zero h]; exact h) (div_pos ha hN') hN
  | succ n ih =>
    have hYm : ∀ t, Measurable fun ω => zs ε a N n (path X ω) t := fun t => (measurable_pi_apply t).comp (hm n)
    obtain ⟨h1, h2⟩ := step_law hp ih.1 hYm hε n hN
    have h3 : P.map (fun ω => zs ε a N (n + 1) (path X ω)) = P.map (path X) := h1.trans ih.2
    refine ⟨key (n + 1) h3 ?_, h3⟩
    filter_upwards [ih.1.cadlag, h2, ae_big hp ih.1 hε n] with ω h4 h5 h6
    exact stp_cadlag h4 h5.1 (div_pos (h6.2.2.2.symm ▸ hε.trans h6.2.2.1) hN') hN

/-- Almost every path is good. -/
theorem ae_good (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) : ∀ᵐ ω ∂P, Good ε a N (path X ω) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL := fun n => law_all hp hX hXm hε ha hN n
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  have hYm : ∀ n t, Measurable fun ω => zs ε a N n (path X ω) t := fun n t =>
    (measurable_pi_apply t).comp ((measurable_zs ε a N n).comp hpath)
  have h1 : ∀ᵐ ω ∂P, ∀ k : ℕ, Lc (path X ω) ((k + 1 : ℕ) * (a / N)) := ae_all_iff.2 fun k =>
    ae_Lc hp hX (mul_pos (by positivity) (div_pos ha hN'))
  have h2 : ∀ᵐ ω ∂P, ∀ n, Reg (zs ε a N n (path X ω)) := ae_all_iff.2 fun n => ae_reg hp (hL n).1
  have h3 : ∀ᵐ ω ∂P, ∀ n, IsCadlag (zs ε a N n (path X ω)) ∧ total ε (zs ε a N n (path X ω)) = ⊤ :=
    ae_all_iff.2 fun n => ae_total hp (hL n).1 hε
  have h4 : ∀ᵐ ω ∂P, ∀ n, Reg (aft (zs ε a N n (path X ω)) (tm ε n (zs ε a N n (path X ω)))) ∧
      Lc (aft (zs ε a N n (path X ω)) (tm ε n (zs ε a N n (path X ω)))) (sz ε n (zs ε a N n (path X ω))) :=
    ae_all_iff.2 fun n => (step_law hp (hL n).1 (hYm n) hε n hN).2
  have h5 : ∀ᵐ ω ∂P, ∀ n, Lc (zs ε a N n (path X ω)) a := ae_all_iff.2 fun n => ae_Lc hp (hL n).1 ha
  filter_upwards [ae_reg hp hX, h1, h2, h3, h4, h5] with ω g0 g1 g2 g3 g4 g5
  exact ⟨g0, fun k _ => g1 k, g2, fun n => (g3 n).2, fun n => (g4 n).1, fun n => (g4 n).2, g5⟩

/-- Every one of the paths is the compensated sum of its jumps. -/
theorem ae_phi (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a)
    {N : ℕ} (hN : 1 ≤ N) : ∀ᵐ ω ∂P, ∀ n t, zs ε a N n (path X ω) t =
      Phi 1 p (markMeasure (jumps (zs ε a N n (path X ω))) (jump (zs ε a N n (path X ω)))) t := by
  refine ae_all_iff.2 fun n => ?_
  obtain ⟨M, -, -, h⟩ := stable_jumps (law_all hp hX hXm hε ha hN n).1 hp one_pos
  filter_upwards [h] with ω h t
  have h1 := congrFun h.2.2.1 t
  rw [h.2.2.2] at h1
  exact h1

end MoT.S33M2
