import MoT.Pf.S27_F1

/-!
# 33.M2, part W: the marks along the enumeration of the jumps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-- The marks at finitely many indices are, given the path, independent with the laws of the sizes. -/
theorem marks_fin (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t))
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))) (F : Finset (ℕ × ℕ)) (A : ℕ × ℕ → Set 𝓓) (hA : ∀ i, MeasurableSet (A i)) (G : Set Ω)
    (hG : MeasurableSet[MeasurableSpace.comap (path X) MeasurableSpace.pi] G) (hGE : ∀ q ∈ F, G ⊆ {ω | q ∈ idx (path X ω)}) :
    P (G ∩ {ω | ∀ q ∈ F, D (tm (lev q.1) q.2 (path X ω)) ω ∈ A q}) =
      ∫⁻ ω in G, ∏ q ∈ F, K (sz (lev q.1) q.2 (path X ω)) (A q) ∂P := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  obtain ⟨B, hB, rfl⟩ := hG
  have hgood : ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ total (lev 0) (path X ω) = ⊤ := ae_total hp hX (lev_pos 0)
  set e : F ≃ Fin F.card := F.equivFin with he
  set v : Fin F.card → (ℝ≥0 → ℝ) → ℝ≥0 := fun k z =>
    if z ∈ B then tm (lev (e.symm k).1.1) (e.symm k).1.2 z else tm (lev 0) k z with hv
  have hvm : ∀ k, Measurable (v k) := fun k => Measurable.ite hB (measurable_tm _ _) (measurable_tm _ _)
  set V : Fin F.card → Ω → ℝ≥0 := fun k ω => v k (path X ω) with hV
  have hVm : ∀ k, Measurable[MeasurableSpace.comap (path X) MeasurableSpace.pi] (V k) := fun k =>
    (hvm k).comp (comap_measurable (path X))
  have hnth : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ r, ((lev 0 : ℝ) < jump (path X ω) r) ∧ (big (lev 0) r (path X ω)).encard = (k + 1 : ℕ) ∧
      tm (lev 0) k (path X ω) = r := by
    filter_upwards [hgood] with ω h k
    obtain ⟨r, -, h2, h3, h4⟩ := exists_nth h.1 (lev_pos 0) (show ((k + 1 : ℕ) : ℕ∞) ≤ total (lev 0) (path X ω) by
      rw [h.2]; exact le_top)
    exact ⟨r, h2, h3, h4⟩
  have hmem : ∀ ω, path X ω ∈ B → ∀ k : Fin F.card, (e.symm k).1 ∈ idx (path X ω) := fun ω h k => hGE _ (e.symm k).2 h
  have hVJ : ∀ᵐ ω ∂P, ∀ k, V k ω ∈ jumps (path X ω) := by
    filter_upwards [hgood, hnth] with ω h hn k
    simp only [hV, hv]
    split_ifs with hb
    · exact (idx_jump h.1 (hmem ω hb k)).1
    · obtain ⟨r, h1, -, h3⟩ := hn k
      rw [h3]
      exact (lev_pos 0).trans h1
  have hVinj : ∀ᵐ ω ∂P, Function.Injective fun k => V k ω := by
    filter_upwards [hgood, hnth] with ω h hn k k' hkk
    simp only [hV, hv] at hkk
    split_ifs at hkk with hb
    · exact e.symm.injective (Subtype.ext (idx_inj h.1 (hmem ω hb k) (hmem ω hb k') hkk))
    · obtain ⟨r, -, h2, h3⟩ := hn k
      obtain ⟨r', -, h2', h3'⟩ := hn k'
      have hrr : r = r' := by rw [← h3, ← h3']; exact hkk
      subst hrr
      rw [h2] at h2'
      exact Fin.ext (Nat.succ_injective (by exact_mod_cast h2' : (k : ℕ) + 1 = (k' : ℕ) + 1))
  have hmain := hD F.card V hVm hVJ hVinj (path X ⁻¹' B) ⟨B, hB, rfl⟩ (fun k => A (e.symm k).1) (fun k => hA _)
  have hVY : ∀ ω, path X ω ∈ B → ∀ k, V k ω = tm (lev (e.symm k).1.1) (e.symm k).1.2 (path X ω) := by
    intro ω hb k
    simp only [hV, hv]
    rw [ite_eq_left hb]
  have hL : path X ⁻¹' B ∩ {ω | ∀ q ∈ F, D (tm (lev q.1) q.2 (path X ω)) ω ∈ A q}
      = path X ⁻¹' B ∩ {ω | ∀ k, D (V k ω) ω ∈ A (e.symm k).1} := by
    ext ω
    refine and_congr_right fun (hb : path X ω ∈ B) => ⟨fun ha k => ?_, fun ha q hq => ?_⟩
    · rw [hVY ω hb k]
      exact ha _ (e.symm k).2
    · have := ha (e ⟨q, hq⟩)
      rw [hVY ω hb, e.symm_apply_apply] at this
      exact this
  rw [hL, hmain]
  refine setLIntegral_congr_fun_ae (hpath hB) ?_
  filter_upwards [hgood] with ω h hb
  rw [← Finset.prod_coe_sort F]
  refine Fintype.prod_equiv e.symm _ _ fun k => ?_
  rw [hVY ω hb k, ← (idx_jump h.1 (hmem ω hb k)).2]

omit [IsProbabilityMeasure P] in
/-- A set which splits a measurable set additively is measurable up to null sets. -/
theorem null_of_split [IsFiniteMeasure P] {E S : Set Ω} (hE : MeasurableSet E) (h : P (E ∩ S) + P (E ∩ Sᶜ) = P E) :
    NullMeasurableSet (E ∩ S) P := by
  set T := toMeasurable P (E ∩ S) with hT
  set T' := toMeasurable P (E ∩ Sᶜ) with hT'
  have m1 : MeasurableSet T := measurableSet_toMeasurable _ _
  have m2 : MeasurableSet T' := measurableSet_toMeasurable _ _
  have s1 : E ∩ S ⊆ T := subset_toMeasurable _ _
  have s2 : E ∩ Sᶜ ⊆ T' := subset_toMeasurable _ _
  have hsub : E ⊆ T ∪ T' := fun ω hω => by
    by_cases hs : ω ∈ S
    · exact Or.inl (s1 ⟨hω, hs⟩)
    · exact Or.inr (s2 ⟨hω, hs⟩)
  have h1 := measure_union_add_inter (μ := P) T m2
  rw [hT, hT', measure_toMeasurable, measure_toMeasurable, h, ← hT, ← hT'] at h1
  have h2 : P (T ∩ T') = 0 := by
    have h3 : P (T ∪ T') + P (T ∩ T') ≤ P (T ∪ T') + 0 := by rw [h1, add_zero]; exact measure_mono hsub
    exact le_antisymm ((ENNReal.add_le_add_iff_left (measure_ne_top P _)).1 h3) zero_le
  refine (m1.inter hE).nullMeasurableSet.congr ?_
  refine (ae_eq_set (μ := P)).2 ⟨measure_mono_null ?_ h2, ?_⟩
  · rintro ω ⟨⟨h3, h4⟩, h5⟩
    exact ⟨h3, s2 ⟨h4, fun h6 => h5 ⟨h4, h6⟩⟩⟩
  · rw [sdiff_eq_empty.2 (subset_inter s1 inter_subset_left), measure_empty]

/-- The mark at an index has a measurable version. -/
theorem mark_version [MeasurableSpace.CountablyGenerated 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t))
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))) (q : ℕ × ℕ) :
    ∃ y : Ω → 𝓓, Measurable y ∧ ∀ᵐ ω ∂P, q ∈ idx (path X ω) → y ω = D (tm (lev q.1) q.2 (path X ω)) ω := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  obtain ⟨d⟩ : Nonempty 𝓓 := (K 0).nonempty_of_neZero
  set E : Set Ω := {ω | q ∈ idx (path X ω)} with hE
  have hE1 : MeasurableSet[MeasurableSpace.comap (path X) MeasurableSpace.pi] E := ⟨_, measurableSet_idx q, rfl⟩
  have hEm : MeasurableSet E := hpath (measurableSet_idx q)
  have hone : ∀ A : Set 𝓓, MeasurableSet A → P (E ∩ {ω | D (tm (lev q.1) q.2 (path X ω)) ω ∈ A}) =
      ∫⁻ ω in E, K (sz (lev q.1) q.2 (path X ω)) A ∂P := fun A hA => by
    have := marks_fin hp hX hXm hD {q} (fun _ => A) (fun _ => hA) E hE1 (fun q' hq' => by rw [Finset.mem_singleton.1 hq'])
    simpa only [Finset.mem_singleton, forall_eq, Finset.prod_singleton] using this
  have hf : NullMeasurable (fun ω => if ω ∈ E then D (tm (lev q.1) q.2 (path X ω)) ω else d) P := by
    intro A hA
    have e : (fun ω => if ω ∈ E then D (tm (lev q.1) q.2 (path X ω)) ω else d) ⁻¹' A =
        (E ∩ {ω | D (tm (lev q.1) q.2 (path X ω)) ω ∈ A}) ∪ (Eᶜ ∩ {_ω | d ∈ A}) := by
      ext ω
      by_cases h : ω ∈ E
      · simp [h]
      · simp [h]
    rw [e]
    refine NullMeasurableSet.union (null_of_split hEm ?_) (hEm.compl.inter (MeasurableSet.const _)).nullMeasurableSet
    have e2 : {ω | D (tm (lev q.1) q.2 (path X ω)) ω ∈ A}ᶜ = {ω | D (tm (lev q.1) q.2 (path X ω)) ω ∈ Aᶜ} := rfl
    have hKm : Measurable fun ω => K (sz (lev q.1) q.2 (path X ω)) A :=
      (K.measurable_coe hA).comp ((measurable_sz _ _).comp hpath)
    rw [e2, hone A hA, hone Aᶜ hA.compl, ← lintegral_add_left hKm]
    simp only [measure_add_measure_compl hA, measure_univ, lintegral_const, one_mul, Measure.restrict_apply_univ]
  obtain ⟨y, hy, hy'⟩ := hf.aemeasurable
  refine ⟨y, hy, ?_⟩
  filter_upwards [hy'] with ω h hq
  rw [← h, ite_eq_left (show ω ∈ E from hq)]

end MoT.S33M2
