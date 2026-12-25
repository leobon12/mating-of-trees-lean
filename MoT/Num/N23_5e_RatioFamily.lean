import MoT.Num.N23_ratio
import MoT.SrfRad

/-! # 23.5, step e: the ratio lemma for the masses of intervals

`n23_ratio` asks for a Borel random measure. Here only the masses of the intervals are given, almost everywhere measurable, and almost surely
they are the values of one measure; a Borel version of the measure is built from the intervals with rational ends. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

/-- **The ratio lemma for a family of masses.** `R a b` are the masses of the intervals `(a, b]` under a random measure; if the mean density
over every interval has the law of the mass of `(0, 1]`, the random measure is a multiple of the length. -/
theorem ratio_family {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] (R : ℝ → ℝ → α → ℝ≥0∞)
    (hm : ∀ a b, 0 ≤ a → a < b → AEMeasurable (R a b) μ) (hfin : ∀ᵐ x ∂μ, ∀ b, 0 < b → R 0 b x ≠ ∞)
    (hρ : ∀ᵐ x ∂μ, ∃ ρ : Measure ℝ, ∀ a b, 0 ≤ a → a < b → R a b x = ρ (Ioc a b))
    (hlaw : ∀ a b, 0 ≤ a → a < b → μ.map (fun x => R a b x / ENNReal.ofReal (b - a)) = μ.map (R 0 1)) :
    ∀ᵐ x ∂μ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ a b, 0 ≤ a → a < b → R a b x = C * ENNReal.ofReal (b - a) := by
  -- a Borel set of full measure on which everything is good
  choose! R' hR'm hR' using fun (a b : ℝ) (h : 0 ≤ a ∧ a < b) => hm a b h.1 h.2
  let ι := {p : ℚ × ℚ // (0 : ℝ) ≤ p.1 ∧ (p.1 : ℝ) < p.2}
  have h1 : ∀ᵐ x ∂μ, (∃ ρ : Measure ℝ, ∀ a b, 0 ≤ a → a < b → R a b x = ρ (Ioc a b)) ∧ (∀ b, 0 < b → R 0 b x ≠ ∞) ∧
      ∀ p : ι, R p.1.1 p.1.2 x = R' p.1.1 p.1.2 x := by
    filter_upwards [hρ, hfin, ae_all_iff.2 fun p : ι => hR' p.1.1 p.1.2 p.2] with x a b c using ⟨a, b, c⟩
  obtain ⟨S, hS, hSm, hS0⟩ := ae_iff_exists_measurableSet_conull h1
  choose! ρ hρ' using fun x (hx : x ∈ S) => (hS x hx).1
  let σ : α → Measure ℝ := fun x => if x ∈ S then (ρ x).restrict (Ioi 0) else 0
  have hσ : ∀ x ∈ S, ∀ a b, 0 ≤ a → a < b → σ x (Ioc a b) = R a b x := fun x hx a b ha hab => by
    show (if x ∈ S then (ρ x).restrict (Ioi 0) else 0) (Ioc a b) = _
    rw [ite_eq_left hx, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.2 fun y hy => mem_Ioi.2 (ha.trans_lt hy.1), hρ' x hx a b ha hab]
  have hq : ∀ a b : ℚ, (0 : ℝ) ≤ a → (a : ℝ) < b → Measurable fun x => σ x (Ioc a b) := fun a b ha hab => by
    have e : (fun x => σ x (Ioc (a : ℝ) b)) = S.indicator (R' a b) := by
      funext x
      by_cases hx : x ∈ S
      · rw [indicator_of_mem hx, hσ x hx a b ha hab]; exact (hS x hx).2.2 ⟨(a, b), ha, hab⟩
      · rw [indicator_of_notMem hx]
        show (if x ∈ S then (ρ x).restrict (Ioi 0) else 0) _ = _
        rw [ite_eq_right hx]; rfl
    rw [e]; exact (hR'm a b ⟨ha, hab⟩).indicator hSm
  have hσ0 : ∀ x, σ x (Iic 0) = 0 := fun x => by
    show (if x ∈ S then (ρ x).restrict (Ioi 0) else 0) _ = _
    split_ifs
    · rw [Measure.restrict_apply measurableSet_Iic, ← compl_Ioi, compl_inter_self, measure_empty]
    · rfl
  have hσf : ∀ x, ∀ n : ℕ, σ x (Iic (n : ℝ)) ≠ ∞ := fun x n => by
    have h2 : σ x (Iic ((n : ℝ) + 1)) ≠ ∞ := by
      by_cases hx : x ∈ S
      · have e : Iic ((n : ℝ) + 1) = Iic 0 ∪ Ioc 0 ((n : ℝ) + 1) := (Iic_union_Ioc_eq_Iic (by positivity)).symm
        rw [e]
        refine ne_top_of_le_ne_top ?_ (measure_union_le _ _)
        rw [hσ0, zero_add, hσ x hx 0 _ le_rfl (by positivity)]
        exact (hS x hx).2.1 _ (by positivity)
      · show (if x ∈ S then (ρ x).restrict (Ioi 0) else 0) _ ≠ _
        rw [ite_eq_right hx]; simp
    exact ne_top_of_le_ne_top h2 (measure_mono (Iic_subset_Iic.2 (by linarith)))
  -- the value on every half-line with a rational end
  have hI : ∀ c : ℚ, Measurable fun x => σ x (Iic (c : ℝ)) := fun c => by
    rcases le_or_gt (c : ℝ) 0 with h | h
    · have e : (fun x => σ x (Iic (c : ℝ))) = fun _ => 0 :=
        funext fun x => measure_mono_null (Iic_subset_Iic.2 h) (hσ0 x)
      rw [e]; exact measurable_const
    · have e : (fun x => σ x (Iic (c : ℝ))) = fun x => σ x (Ioc ((0 : ℚ) : ℝ) c) := funext fun x => by
        rw [Rat.cast_zero, ← Iic_union_Ioc_eq_Iic h.le, measure_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc, hσ0, zero_add]
      rw [e]; exact hq 0 c (by simp) (by simpa using h)
  have hσm : Measurable σ := by
    have hn : ∀ n : ℕ, Measurable fun x => (σ x).restrict (Iic (n : ℝ)) := fun n => by
      have : ∀ x, IsFiniteMeasure ((σ x).restrict (Iic (n : ℝ))) := fun x => ⟨by
        rw [Measure.restrict_apply_univ]; exact (hσf x n).lt_top⟩
      refine Measurable.measure_of_isPiSystem (S := ⋃ a : ℚ, {Iic (a : ℝ)}) Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat ?_ ?_
      · intro s hs
        obtain ⟨c, hc⟩ := mem_iUnion.1 hs
        rw [mem_singleton_iff.1 hc]
        have e : (fun x => (σ x).restrict (Iic (n : ℝ)) (Iic (c : ℝ))) = fun x => σ x (Iic ((min c n : ℚ) : ℝ)) := funext fun x => by
          rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Iic]; push_cast; rfl
        rw [e]; exact hI _
      · have e : (fun x => (σ x).restrict (Iic (n : ℝ)) univ) = fun x => σ x (Iic ((n : ℚ) : ℝ)) := funext fun x => by
          rw [Measure.restrict_apply_univ]; push_cast; rfl
        rw [e]; exact hI _
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have e : (fun x => σ x B) = fun x => ⨆ n : ℕ, (σ x).restrict (Iic (n : ℝ)) B := funext fun x => by
      have h2 : B = ⋃ n : ℕ, B ∩ Iic (n : ℝ) := by
        rw [← inter_iUnion, show (⋃ n : ℕ, Iic (n : ℝ)) = univ from iUnion_eq_univ_iff.2 fun y => (exists_nat_ge y).imp fun _ h => mem_Iic.2 h, inter_univ]
      conv_lhs => rw [h2]
      rw [Monotone.measure_iUnion fun i j hij => inter_subset_inter_right _ (Iic_subset_Iic.2 (by exact_mod_cast hij))]
      exact iSup_congr fun n => (Measure.restrict_apply hB).symm
    rw [e]; exact .iSup fun n => (Measure.measurable_coe hB).comp (hn n)
  have hSa : ∀ᵐ x ∂μ, x ∈ S := hS0
  have h2 := MoT.N23.Piece.n23_ratio μ σ hσm (ae_of_all _ fun x b => by
      obtain ⟨n, hn⟩ := exists_nat_ge b
      exact ne_top_of_le_ne_top (hσf x n) (measure_mono fun y hy => hy.2.trans hn)) fun a b ha hab => by
    rw [Measure.map_congr (hSa.mono fun x hx => show σ x (Ioc a b) / ENNReal.ofReal (b - a) = R a b x / ENNReal.ofReal (b - a) by
      rw [hσ x hx a b ha hab]), hlaw a b ha hab]
    exact Measure.map_congr (hSa.mono fun x hx => (hσ x hx 0 1 le_rfl one_pos).symm)
  filter_upwards [h2, hSa] with x ⟨C, hC⟩ hx
  have h3 : ∀ a b, 0 ≤ a → a < b → R a b x = C * ENNReal.ofReal (b - a) := fun a b ha hab => by
    have h4 := congrArg (fun ν : Measure ℝ => ν (Ioc a b)) hC
    have h5 : Ioc a b ∩ Ioi 0 = Ioc a b := inter_eq_left.2 fun y hy => mem_Ioi.2 (ha.trans_lt hy.1)
    simp only [Measure.smul_apply, Measure.restrict_apply measurableSet_Ioc, h5, Real.volume_Ioc, smul_eq_mul] at h4
    rw [← h4, hσ x hx a b ha hab]
  refine ⟨C, fun h => ?_, h3⟩
  have h4 := (hS x hx).2.1 1 one_pos
  rw [h3 0 1 le_rfl one_pos, h] at h4
  simp at h4

end MoT.N23.ChordChaos
