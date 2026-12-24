import MoT.Pf.S02_C8b2a
import MoT.Pf.S02_B3bL
import MoT.Pf.S02_B7a
import MoT.Pf.S02_C4

/-!
2.C8b, second file: the gaps longer than `u` on the grid `j u / 2`, and the law of Brownian motion on path space.
-/

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2C8b
open scoped NNReal ENNReal Real

namespace MoT.Pf.S02_C8bb

/-! ## The gaps longer than `u`, path by path -/

section pathwise
variable {z : ℝ≥0 → ℝ × ℝ}

/-- The `j`-th grid point `j u / 2` belongs to a gap which starts less than `u / 2` before it and lives longer than `u`. -/
def Grid (z : ℝ≥0 → ℝ × ℝ) (u : ℝ≥0) (j : ℕ) : Prop :=
  0 < MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) ∧ j * (u / 2) - u / 2 ≤ MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) ∧
    MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) < j * (u / 2) ∧
    IsAnc z (MoT.Pf.S02_C4.ancOrigin z (j * (u / 2))) (MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) + u)

lemma ancOrigin_gap (hz : Continuous z) {a b q : ℝ≥0} (h : IsGap (ancFree z) a b) (ha : 0 < a) (hq : q ∈ Ioo a b) :
    MoT.Pf.S02_C4.ancOrigin z q = a := by
  have haq : IsAnc z a q := (MoT.Pf.S02_C4.gap_isAnc hz h ha).1 q hq
  refine IsLeast.csInf_eq ⟨⟨ha, haq⟩, fun s hs => not_lt.1 fun hsa => ?_⟩
  exact h.left s hs.1 (MoT.Pf.S02_C4.isAnc_restrict hs.2 hsa hq.1.le)

lemma exists_gap (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) {q : ℝ≥0} (hq : q ∉ ancFree z) :
    ∃ a b, IsGap (ancFree z) a b ∧ q ∈ Ioo a b := by
  have hb := MoT.Pf.S02_C4.next_mem hz hF q
  set b := next (ancFree z) q with hbdef
  have hne : (ancFree z ∩ Iic q).Nonempty := ⟨0, MoT.Pf.S02_C4.zero_mem_ancFree, show (0 : ℝ≥0) ≤ q from zero_le⟩
  have hbdd : BddAbove (ancFree z ∩ Iic q) := ⟨q, fun x hx => hx.2⟩
  have ha := ((MoT.Pf.S02_C4.isClosed_ancFree hz).inter isClosed_Iic).csSup_mem hne hbdd
  set a := sSup (ancFree z ∩ Iic q) with hadef
  have haq : a < q := lt_of_le_of_ne ha.2 fun e => hq (e ▸ ha.1)
  have hqb : q < b := lt_of_le_of_ne hb.2 fun e => hq (e.symm ▸ hb.1)
  refine ⟨a, b, ⟨haq.trans hqb, ha.1, hb.1, fun t ht htF => ?_⟩, haq, hqb⟩
  rcases le_or_gt t q with h | h
  · exact not_lt.2 (le_csSup hbdd ⟨htF, h⟩) ht.1
  · exact not_lt.2 (csInf_le (OrderBot.bddBelow _) (show t ∈ ancFree z ∩ Ici q from ⟨htF, h.le⟩)) ht.2

lemma grid_gap (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) (h0 : ∀ b, ¬ IsGap (ancFree z) 0 b) {u : ℝ≥0}
    {j : ℕ} (hG : Grid z u j) : ∃ b, IsGap (ancFree z) (MoT.Pf.S02_C4.ancOrigin z (j * (u / 2))) b ∧
      (j : ℝ≥0) * (u / 2) ∈ Ioo (MoT.Pf.S02_C4.ancOrigin z (j * (u / 2))) b ∧
      MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) + u < b := by
  obtain ⟨h1, h2, h3, h4⟩ := hG
  set a := MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) with ha
  set q : ℝ≥0 := j * (u / 2) with hqdef
  have hqa : q ≤ a + u := (tsub_le_iff_right.1 h2).trans (add_le_add le_rfl (half_le_self zero_le))
  have haq : IsAnc z a q := MoT.Pf.S02_C4.isAnc_restrict h4 h3 hqa
  have hqF : q ∉ ancFree z := fun h => h a h1 haq
  obtain ⟨a', b, hg, hqg⟩ := exists_gap hz hF hqF
  have ha' : 0 < a' := pos_iff_ne_zero.2 fun e => h0 b (e ▸ hg)
  have e : a = a' := ancOrigin_gap hz hg ha' hqg
  rw [← e] at hg hqg
  refine ⟨b, hg, hqg, ?_⟩
  have := ((MoT.Pf.S02_C4.isAnc_iff_lt_exitAfter hz _ _).1 h4).2
  rw [(MoT.Pf.S02_C4.gap_isAnc hz hg h1).2] at this
  exact ENNReal.coe_lt_coe.1 this

lemma grid_index {u : ℝ≥0} (hu : 0 < u) {j : ℕ} (hG : Grid z u j) :
    j = ⌊MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) / (u / 2)⌋₊ + 1 := by
  obtain ⟨-, h2, h3, -⟩ := hG
  set a := MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) with ha
  have hh : 0 < u / 2 := half_pos hu
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
    rw [e, Nat.cast_zero, zero_mul] at h3
    exact not_lt_zero h3
  have e : ((k + 1 : ℕ) : ℝ≥0) * (u / 2) - u / 2 = k * (u / 2) := by
    rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_right]
  rw [e] at h2
  have : ⌊a / (u / 2)⌋₊ = k := by
    refine (Nat.floor_eq_iff zero_le).2 ⟨(le_div_iff₀ hh).2 h2, (div_lt_iff₀ hh).2 ?_⟩
    exact_mod_cast h3
  rw [this]

lemma gap_grid (hz : Continuous z) {u : ℝ≥0} (hu : 0 < u) {a b : ℝ≥0} (h : IsGap (ancFree z) a b) (ha : 0 < a)
    (hl : u < b - a) : ∃ j : ℕ, Grid z u j ∧ MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) = a := by
  have hh : 0 < u / 2 := half_pos hu
  set k := ⌊a / (u / 2)⌋₊ with hk
  have h1 : (k : ℝ≥0) * (u / 2) ≤ a := (le_div_iff₀ hh).1 (Nat.floor_le zero_le)
  have h2 : a < ((k + 1 : ℕ) : ℝ≥0) * (u / 2) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one _)
  set q : ℝ≥0 := ((k + 1 : ℕ) : ℝ≥0) * (u / 2) with hq
  have e : q - u / 2 = k * (u / 2) := by
    rw [hq, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_tsub_cancel_right]
  have hqa : q < a + u := by
    have : q = k * (u / 2) + u / 2 := by rw [hq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [this]
    exact add_lt_add_of_le_of_lt h1 (NNReal.half_lt_self hu.ne')
  have hDb : a + u < b := by
    rw [add_comm]
    exact lt_tsub_iff_right.1 hl
  have hor : MoT.Pf.S02_C4.ancOrigin z q = a := ancOrigin_gap hz h ha ⟨h2, hqa.trans hDb⟩
  refine ⟨k + 1, ?_, ?_⟩
  · unfold Grid
    rw [← hq, hor, e]
    exact ⟨ha, h1, h2, (MoT.Pf.S02_C4.gap_isAnc hz h ha).1 _ ⟨lt_add_of_pos_right a hu, hDb⟩⟩
  · rw [← hq, hor]

/-- The marks with label at most one which live longer than `u`, listed by the grid. -/
lemma sum_marks_eq_grid (hz : Continuous z) (hF : ¬ BddAbove (ancFree z)) (h0 : ∀ b, ¬ IsGap (ancFree z) 0 b)
    {ℓ : ℝ≥0 → ℝ≥0} (hcl : IsClock (ancFree z) ℓ) (x : ℝ≥0 → ℂ) {u : ℝ≥0} (hu : 0 < u)
    (f : C(ℝ≥0, ℂ) × ℝ≥0 → ℝ≥0∞) [∀ j : ℕ, Decidable (Grid z u j ∧ ℓ (j * (u / 2)) ≤ 1)] :
    ∑' v : gapLabels ℓ, (if (v : ℝ≥0) ≤ 1 ∧ u < (gapMark ℓ x v).2 then f (gapMark ℓ x v) else 0) =
      ∑' j : ℕ, if Grid z u j ∧ ℓ (j * (u / 2)) ≤ 1 then f (gapMark ℓ x (ℓ (j * (u / 2)))) else 0 := by
  classical
  -- the label of a gap of the grid
  have hlab : ∀ j, Grid z u j → ∃ hv : ℓ (j * (u / 2)) ∈ gapLabels ℓ,
      invL ℓ (ℓ (j * (u / 2))) = MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) ∧ u < (gapMark ℓ x (ℓ (j * (u / 2)))).2 := by
    intro j hj
    obtain ⟨b, hg, hq, hD⟩ := grid_gap hz hF h0 hj
    have e1 := (MoT.Pf.S02_B7.gap_iff hcl MoT.Pf.S02_C4.zero_mem_ancFree _ _).1 hg
    have e2 : ℓ (j * (u / 2)) = ℓ b := by
      refine le_antisymm (hcl.mono hq.2.le) ?_
      rw [← MoT.Pf.S02_B7.clock_gap_eq hcl hg]
      exact hcl.mono hq.1.le
    rw [e2]
    refine ⟨e1.1, e1.2.1.symm, ?_⟩
    show u < invR ℓ (ℓ b) - invL ℓ (ℓ b)
    rw [← e1.2.1, ← e1.2.2]
    exact lt_tsub_iff_left.2 hD
  set F : gapLabels ℓ → ℝ≥0∞ := fun v =>
    if (v : ℝ≥0) ≤ 1 ∧ u < (gapMark ℓ x v).2 then f (gapMark ℓ x v) else 0 with hFdef
  have key : ∀ v : gapLabels ℓ, F v = ∑' j : ℕ, if Grid z u j ∧ ℓ (j * (u / 2)) = v then F v else 0 := by
    intro v
    by_cases hv : (v : ℝ≥0) ≤ 1 ∧ u < (gapMark ℓ x v).2
    swap
    · have : F v = 0 := ite_eq_right hv
      simp [this]
    have hva : IsGap (ancFree z) (invL ℓ v) (invR ℓ v) := by
      have e := MoT.Pf.S02_B7.clock_invR hcl (v : ℝ≥0)
      refine (MoT.Pf.S02_B7.gap_iff hcl MoT.Pf.S02_C4.zero_mem_ancFree _ _).2 ?_
      rw [e]
      exact ⟨v.2, rfl, rfl⟩
    have ha0 : 0 < invL ℓ (v : ℝ≥0) := pos_iff_ne_zero.2 fun e => h0 _ (e ▸ hva)
    obtain ⟨j, hj, hja⟩ := gap_grid hz hu hva ha0 hv.2
    have hjv : ℓ (j * (u / 2)) = v := by
      obtain ⟨b, hg, hq, -⟩ := grid_gap hz hF h0 hj
      rw [hja] at hg hq
      have hbb : b = invR ℓ (v : ℝ≥0) := by
        rcases lt_trichotomy b (invR ℓ (v : ℝ≥0)) with h | h | h
        · exact absurd hg.right (hva.empty b ⟨hg.lt, h⟩)
        · exact h
        · exact absurd hva.right (hg.empty _ ⟨hva.lt, h⟩)
      rw [hbb] at hg hq
      refine le_antisymm ?_ ?_
      · exact (hcl.mono hq.2.le).trans_eq (MoT.Pf.S02_B7.clock_invR hcl _)
      · exact (MoT.Pf.S02_B7.clock_invR hcl (v : ℝ≥0)).symm.trans_le
          ((MoT.Pf.S02_B7.clock_gap_eq hcl hg).symm.trans_le (hcl.mono hq.1.le))
    rw [tsum_eq_single j, ite_eq_left ⟨hj, hjv⟩]
    intro i hi
    refine ite_eq_right fun ⟨hi', hiv⟩ => hi ?_
    have e1 := (hlab i hi').2.1
    have e2 := (hlab j hj).2.1
    rw [hiv] at e1
    rw [hjv] at e2
    calc i = ⌊MoT.Pf.S02_C4.ancOrigin z (i * (u / 2)) / (u / 2)⌋₊ + 1 := grid_index hu hi'
      _ = ⌊MoT.Pf.S02_C4.ancOrigin z (j * (u / 2)) / (u / 2)⌋₊ + 1 := by rw [← e1, ← e2]
      _ = j := (grid_index hu hj).symm
  change ∑' v, F v = _
  rw [tsum_congr key, ENNReal.tsum_comm]
  refine tsum_congr fun j => ?_
  by_cases hj : Grid z u j ∧ ℓ (j * (u / 2)) ≤ 1
  · obtain ⟨hv, -, hlen⟩ := hlab j hj.1
    rw [ite_eq_left hj, tsum_eq_single (⟨ℓ (j * (u / 2)), hv⟩ : gapLabels ℓ), ite_eq_left ⟨hj.1, rfl⟩]
    · exact ite_eq_left ⟨hj.2, hlen⟩
    · intro v hv'
      exact ite_eq_right fun h => hv' (Subtype.ext h.2.symm)
  · rw [ite_eq_right hj]
    refine ENNReal.tsum_eq_zero.2 fun v => ?_
    split_ifs with h
    · exact ite_eq_right fun h' => hj ⟨h.1, h.2.trans_le h'.1⟩
    · rfl

end pathwise

/-! ## The law of planar Brownian motion on path space -/

section law
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 ‹MeasurableSpace Ω›}
  {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} {𝓖 : Filtration ℝ≥0 ‹MeasurableSpace Ω'›}
  {B : ℝ≥0 → Ω → ℂ} {B' : ℝ≥0 → Ω' → ℂ}

lemma vec_law (hB : IsPlanarBrownian 𝓕 B P) (hB' : IsPlanarBrownian 𝓖 B' P') (h0 : ∀ ω, B 0 ω = 0)
    (h0' : ∀ ω, B' 0 ω = 0) {t : ℕ → ℝ≥0} (ht : Monotone t) (ht0 : t 0 = 0) (n : ℕ) :
    P.map (fun ω (i : Iic n) => B (t i) ω) = P'.map (fun ω (i : Iic n) => B' (t i) ω) := by
  have := hB.isProbabilityMeasure
  have := hB'.isProbabilityMeasure
  have mB : ∀ s, Measurable (B s) := fun s => (hB.measurable s).mono (𝓕.le s) le_rfl
  have mB' : ∀ s, Measurable (B' s) := fun s => (hB'.measurable s).mono (𝓖.le s) le_rfl
  induction n with
  | zero =>
    have e : ∀ i : Iic 0, t i = 0 := fun i => by rw [Nat.le_zero.1 i.2, ht0]
    simp only [e, h0, h0', Measure.map_const, measure_univ, one_smul]
  | succ n ih =>
    set V : Ω → (Iic n → ℂ) := fun ω i => B (t i) ω with hV
    set V' : Ω' → (Iic n → ℂ) := fun ω i => B' (t i) ω with hV'
    set D : Ω → ℂ := fun ω => B (t (n + 1)) ω - B (t n) ω with hD
    set D' : Ω' → ℂ := fun ω => B' (t (n + 1)) ω - B' (t n) ω with hD'
    have mV : Measurable V := Measurable.of_eval fun i => mB _
    have mV' : Measurable V' := Measurable.of_eval fun i => mB' _
    have mD : Measurable D := (mB _).sub (mB _)
    have mD' : Measurable D' := (mB' _).sub (mB' _)
    have hle : t n ≤ t (n + 1) := ht (Nat.le_succ n)
    have hVF : Measurable[𝓕 (t n)] V := by
      let : MeasurableSpace Ω := 𝓕 (t n)
      exact Measurable.of_eval fun i => (hB.measurable _).mono (𝓕.mono (ht (mem_Iic.1 i.2))) le_rfl
    have hVF' : Measurable[𝓖 (t n)] V' := by
      let : MeasurableSpace Ω' := 𝓖 (t n)
      exact Measurable.of_eval fun i => (hB'.measurable _).mono (𝓖.mono (ht (mem_Iic.1 i.2))) le_rfl
    have hi : IndepFun V D P := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hB.indep _ _ hle).symm hVF.comap_le
    have hi' : IndepFun V' D' P' := by
      rw [IndepFun_iff_Indep]
      exact indep_of_indep_of_le_left (hB'.indep _ _ hle).symm hVF'.comap_le
    have hpair : P.map (fun ω => (V ω, D ω)) = P'.map (fun ω => (V' ω, D' ω)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map mV.aemeasurable mD.aemeasurable).1 hi,
        (indepFun_iff_map_prod_eq_prod_map_map mV'.aemeasurable mD'.aemeasurable).1 hi', ih,
        hB.map_sub _ _ hle, hB'.map_sub _ _ hle]
    set g : (Iic n → ℂ) × ℂ → (Iic (n + 1) → ℂ) := fun p i =>
      if h : (i : ℕ) ≤ n then p.1 ⟨i, h⟩ else p.1 ⟨n, mem_Iic.2 le_rfl⟩ + p.2 with hg
    have mg : Measurable g := by
      refine Measurable.of_eval fun i => ?_
      by_cases h : (i : ℕ) ≤ n
      · simp only [hg, dite_eq_left h]
        exact (measurable_pi_apply _).comp measurable_fst
      · simp only [hg, dite_eq_right h]
        exact ((measurable_pi_apply _).comp measurable_fst).add measurable_snd
    have hsplit : ∀ i : Iic (n + 1), ¬ (i : ℕ) ≤ n → (i : ℕ) = n + 1 := fun i h => by
      have := mem_Iic.1 i.2
      omega
    have e : (fun ω (i : Iic (n + 1)) => B (t i) ω) = g ∘ fun ω => (V ω, D ω) := by
      funext ω i
      by_cases h : (i : ℕ) ≤ n
      · simp only [Function.comp_apply, hg, dite_eq_left h, hV]
      · simp only [Function.comp_apply, hg, dite_eq_right h, hV, hD, hsplit i h, add_sub_cancel]
        split_ifs <;> first | rfl | omega
    have e' : (fun ω (i : Iic (n + 1)) => B' (t i) ω) = g ∘ fun ω => (V' ω, D' ω) := by
      funext ω i
      by_cases h : (i : ℕ) ≤ n
      · simp only [Function.comp_apply, hg, dite_eq_left h, hV']
      · simp only [Function.comp_apply, hg, dite_eq_right h, hV', hD', hsplit i h, add_sub_cancel]
        split_ifs <;> first | rfl | omega
    rw [e, e', ← Measure.map_map mg (mV.prodMk mD), ← Measure.map_map mg (mV'.prodMk mD'), hpair]

lemma process_law (hB : IsPlanarBrownian 𝓕 B P) (hB' : IsPlanarBrownian 𝓖 B' P') (h0 : ∀ ω, B 0 ω = 0)
    (h0' : ∀ ω, B' 0 ω = 0) : P.map (fun ω s => B s ω) = P'.map (fun ω s => B' s ω) := by
  have := hB.isProbabilityMeasure
  have := hB'.isProbabilityMeasure
  have aX : AEMeasurable (fun ω s => B s ω) P :=
    (Measurable.of_eval fun s => (hB.measurable s).mono (𝓕.le s) le_rfl).aemeasurable
  have aY : AEMeasurable (fun ω s => B' s ω) P' :=
    (Measurable.of_eval fun s => (hB'.measurable s).mono (𝓖.le s) le_rfl).aemeasurable
  have key : ∀ I : Finset ℝ≥0, P.map (fun ω => I.restrict (fun s => B s ω)) =
      P'.map (fun ω => I.restrict (fun s => B' s ω)) := by
    intro I
    obtain ⟨n, t, hmono, ht0, hv⟩ := MoT.Pf.S02_B3bL.exists_times (insert 0 I) (Finset.mem_insert_self _ _)
    have hv' : ∀ v : I, ∃ k ≤ n, t k = v := fun v => by
      obtain ⟨k, hk, e⟩ := hv v (Finset.mem_insert_of_mem v.2)
      exact ⟨k, hk.le, e⟩
    choose k hkn hk using hv'
    set F : (Iic n → ℂ) → (I → ℂ) := fun x v => x ⟨k v, mem_Iic.2 (hkn v)⟩ with hF
    have mF : Measurable F := Measurable.of_eval fun v => measurable_pi_apply _
    have e : (fun ω => I.restrict (fun s => B s ω)) = F ∘ fun ω (i : Iic n) => B (t i) ω := by
      funext ω v
      simp only [hF, Function.comp_apply, Finset.restrict, hk]
    have e' : (fun ω => I.restrict (fun s => B' s ω)) = F ∘ fun ω (i : Iic n) => B' (t i) ω := by
      funext ω v
      simp only [hF, Function.comp_apply, Finset.restrict, hk]
    have m1 : Measurable fun ω (i : Iic n) => B (t i) ω :=
      Measurable.of_eval fun i => (hB.measurable _).mono (𝓕.le _) le_rfl
    have m2 : Measurable fun ω (i : Iic n) => B' (t i) ω :=
      Measurable.of_eval fun i => (hB'.measurable _).mono (𝓖.le _) le_rfl
    rw [e, e', ← Measure.map_map mF m1, ← Measure.map_map mF m2, vec_law hB hB' h0 h0' hmono ht0 n]
  have hX := isProjectiveLimit_map aX
  simp_rw [key] at hX
  have : ∀ I : Finset ℝ≥0, IsFiniteMeasure (P'.map (fun ω => I.restrict (fun s => B' s ω))) := fun _ => inferInstance
  exact hX.unique (isProjectiveLimit_map aY)

/-- The path of a planar Brownian motion from the origin, as an element of `C(ℝ≥0, ℂ)`. -/
def pathC {B : ℝ≥0 → Ω → ℂ} (hc : ∀ ω, Continuous fun t => B t ω) (ω : Ω) : C(ℝ≥0, ℂ) := ⟨fun t => B t ω, hc ω⟩

lemma map_pathC (hB : IsPlanarBrownian 𝓕 B P) (h0 : ∀ ω, B 0 ω = 0) : P.map (pathC hB.continuous) = wienerC := by
  obtain ⟨Ω₁, m₁, P₁, 𝓖, Z, W, hZ, hZ0, hWm, hW, hZW⟩ := MoT.Pf.S02_C8b2.exists_wiener_bm 0
  have hlaw := process_law hB hZ h0 hZ0
  have mB : Measurable (pathC hB.continuous) :=
    ContinuousMap.measurable_iff_eval.2 fun t => (hB.measurable t).mono (𝓕.le t) le_rfl
  have eW : (fun ω s => Z s ω) = (fun (w : C(ℝ≥0, ℂ)) s => w s) ∘ W := by
    funext ω s
    rw [hZW, zero_add]
    rfl
  have mc : Measurable fun (w : C(ℝ≥0, ℂ)) s => w s :=
    Measurable.of_eval fun s => ContinuousMap.measurable_eval s
  have key : (P.map (pathC hB.continuous)).map (fun w s => w s) = (wienerC).map (fun w s => w s) := by
    rw [← hW, Measure.map_map mc mB, Measure.map_map mc hWm, ← eW, ← hlaw]
    rfl
  have hsp : (inferInstance : MeasurableSpace C(ℝ≥0, ℂ)) =
      MeasurableSpace.comap (fun (w : C(ℝ≥0, ℂ)) s => w s) MeasurableSpace.pi := by
    refine le_antisymm ?_ mc.comap_le
    have h : ∀ {α : Type} [MeasurableSpace α] (g : α → C(ℝ≥0, ℂ)), (∀ t, Measurable fun a => g a t) → Measurable g :=
      fun g hg => ContinuousMap.measurable_iff_eval.2 hg
    exact fun s hs => @h C(ℝ≥0, ℂ) (MeasurableSpace.comap (fun (w : C(ℝ≥0, ℂ)) s => w s) MeasurableSpace.pi) id
      (fun t => (measurable_pi_apply t).comp (comap_measurable fun (w : C(ℝ≥0, ℂ)) s => w s)) s hs
  ext s hs
  replace hs : MeasurableSet[MeasurableSpace.comap (fun (w : C(ℝ≥0, ℂ)) s => w s) MeasurableSpace.pi] s := hsp.le s hs
  obtain ⟨t, ht, rfl⟩ := hs
  rw [← Measure.map_apply mc ht, ← Measure.map_apply mc ht, key]

end law

end MoT.Pf.S02_C8bb
