import MoT.S33M2C
import MoT.Pf.S27_F3

/-!
# 33.M2, part G: the first `N` pieces of the stable path in the opposite order give a path with the same law

The pieces between the passages of the depths `k h` are independent with one law (27.F3), so a permutation of the list keeps its law, and
the path is a Borel function of the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1 MoT.Sec27

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The path without marks, as a marked path. -/
theorem hasMarks_unit (hXm : ∀ t, Measurable (X t)) :
    HasMarks (Kernel.const ℝ (Measure.dirac ())) X (fun _ _ => ()) P := by
  refine ⟨measurable_const, fun n V _ _ _ G hG A _ => ?_⟩
  have hGm : MeasurableSet G := (measurable_pi_iff.2 hXm : Measurable (path X)).comap_le _ hG
  by_cases h : ∀ i, () ∈ A i
  · have e : ∀ i, A i = univ := fun i => eq_univ_of_forall fun _ => h i
    simp [e]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    have e1 : {ω : Ω | ∀ i, () ∈ A i} = ∅ := eq_empty_of_forall_notMem fun ω hω => h hω
    have e2 : A i = ∅ := eq_empty_of_forall_notMem fun u hu => hi hu
    have e3 : ∏ i, (Measure.dirac () : Measure Unit) (A i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [e2, measure_empty])
    rw [e1, inter_empty, measure_empty]
    simp only [Kernel.const_apply, e3, lintegral_zero]

/-- Almost every path can be cut at all depths. -/
theorem ae_reg (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, Reg (path X ω) := by
  obtain ⟨_, -, -, hj⟩ := MoT.Pf.S27_F1.stable_jumps hX hp one_pos
  filter_upwards [hX.cadlag, hX.zero, hj.mono fun _ h => h.2.1, MoT.Pf.S27_F3.f3_unbounded hp hX, MoT.Pf.S27_F3.f3_both_signs hp hX] with ω h1 h2 h3 h4 h5
  refine ⟨h1, h3, h2, fun v => ?_, fun δ hδ => ?_⟩
  · by_contra hne
    push Not at hne
    exact h4.2 ⟨v, by rintro _ ⟨t, rfl⟩; exact hne t⟩
  · obtain ⟨t, ht, ht'⟩ := (h5 (δ / 2) (half_pos hδ)).1
    exact ⟨t, zero_le, by rw [zero_add]; exact ht.trans_lt (NNReal.half_lt_self hδ.ne'), ht'⟩

variable {h : ℝ}

theorem pcs_eq {w : ℝ≥0 → ℝ} (hw : IsCadlag w) (n : ℕ) :
    pcs h w n = (piece w (lineTime w (n * h)) (lineTime w ((n + 1 : ℕ) * h)), lineTime w ((n + 1 : ℕ) * h) - lineTime w (n * h)) := by
  simp only [pcs, tk, LT_eq hw, ev_cad hw]
  rfl

/-- The pieces are independent. -/
theorem pcs_indep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (hh : 0 < h) :
    iIndepFun (fun n ω => pcs h (path X ω) n) P := by
  have h1 := MoT.Pf.S27_F3.f3_pieces_indep hp hX (hasMarks_unit hXm) (fun n => n * h) (by simp) fun m n hmn =>
    mul_lt_mul_of_pos_right (by exact_mod_cast hmn) hh
  have hf : Measurable fun q : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × Unit) × ℝ≥0 => (q.1, q.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  refine (h1.comp (fun _ => _) fun _ => hf).congr fun n => ?_
  filter_upwards [hX.cadlag] with ω hω
  rw [pcs_eq hω]
  rfl

/-- The pieces have one law. -/
theorem pcs_ident (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (hh : 0 < h) (n : ℕ) :
    P.map (fun ω => pcs h (path X ω) n) = P.map fun ω => pcs h (path X ω) 0 := by
  have h1 := MoT.Pf.S27_F3.f3_pieces_ident hp hX (hasMarks_unit hXm) (n * h) 0 h (by positivity) le_rfl hh.le
  have hf : Measurable fun q : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × Unit) × ℝ≥0 => (q.1, q.2.2) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have h2 := (h1.comp hf).map_eq
  have e : ∀ m : ℕ, ∀ a : ℝ, a = m * h → P.map (fun ω => pcs h (path X ω) m) = P.map ((fun q => (q.1, q.2.2)) ∘ fun ω =>
      markedPiece (path X ω) (fun _ => ()) (lineTime (path X ω) a) (lineTime (path X ω) (a + h))) := by
    intro m a ha
    refine Measure.map_congr ?_
    filter_upwards [hX.cadlag] with ω hω
    rw [pcs_eq hω, ha]
    have : ((m + 1 : ℕ) : ℝ) * h = m * h + h := by push_cast; ring
    rw [this]
    rfl
  rw [e n _ rfl, e 0 0 (by simp)]
  exact h2

/-- **The reversal of the first `N` pieces keeps the law.** -/
theorem Ro_law (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (hh : 0 < h) (N : ℕ) :
    P.map (fun ω => Ro N h (path X ω)) = P.map (path X) := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  have hm : ∀ n, Measurable fun ω => pcs h (path X ω) n := fun n =>
    (measurable_pcs1 (h := fun _ => h) measurable_const hpath n).prodMk (measurable_pcs2 (h := fun _ => h) measurable_const hpath n)
  have hi := pcs_indep hp hX hXm hh
  have hseq : P.map (fun ω n => pcs h (path X ω) (Rv N n)) = P.map fun ω n => pcs h (path X ω) n := by
    have h1 := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => hm n)).1 hi
    have h2 := (iIndepFun_iff_map_fun_eq_infinitePi_map (fun n => hm (Rv N n))).1 (hi.precomp (Rv N).injective)
    rw [h1, h2]
    congr 1
    funext n
    rw [pcs_ident hp hX hXm hh, pcs_ident hp hX hXm hh n]
  have hc : Measurable fun e : ℕ → (ℝ≥0 → ℝ) × ℝ≥0 => cat h e := measurable_pi_iff.2 fun t =>
    measurable_cat (h := fun _ => h) (t := fun _ => t) measurable_const (fun n => measurable_fst.comp (measurable_pi_apply n))
      (fun n => measurable_snd.comp (measurable_pi_apply n)) measurable_const
  have h1 : P.map (fun ω => Ro N h (path X ω)) = (P.map fun ω n => pcs h (path X ω) (Rv N n)).map (cat h) := by
    rw [Measure.map_map hc (measurable_pi_iff.2 fun n => hm _)]; rfl
  rw [h1, hseq, Measure.map_map hc (measurable_pi_iff.2 hm)]
  refine Measure.map_congr ?_
  filter_upwards [ae_reg hp hX] with ω hω
  exact cat_pcs hω hh

end MoT.S33M2
