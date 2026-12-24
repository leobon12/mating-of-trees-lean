import MoT.S05M5C
import MoT.S04C2BA
import MoT.S15O1C

/-!
# 24.N1b2, part B: the labels read from the counts of a size

`cnt D r n ε`: the number of entries of the chain `r` before the entry `n` with size `D > ε`. `rat D K β r n`: the upper limit of `cnt · ε^β / K` along
`ε = 1/(j+1)`. `redo`: the chain with the labels `c · rat` and the objects `N x`. All this uses only the order of the labels: the point measure of `redo r`
is the same for two lists of one ordered chain (`redo_congr`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N1D

open S05M5 (Occ ob len eq_some len_occ measurable_lab measurable_len)

variable {X Y : Type}

/-- The number of entries before the entry `n` with size larger than `ε`. -/
def cnt (D : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) (ε : ℝ) : ℝ≥0∞ := ∑' i, if lab r i < lab r n ∧ ENNReal.ofReal ε < len D r i then 1 else 0

/-- The places which are counted. -/
def big (D : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) (ε : ℝ) : Set ℕ := {i | lab r i < lab r n ∧ ENNReal.ofReal ε < len D r i}

/-- The scale number `j`. -/
def eps (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity

theorem tendsto_eps : Tendsto eps atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall eps_pos⟩

/-- The label read from the counts. -/
def rat (D : X → ℝ≥0∞) (K β : ℝ) (r : RawChain X) (n : ℕ) : ℝ≥0∞ :=
  limsup (fun j => cnt D r n (eps j) * ENNReal.ofReal (eps j ^ β / K)) atTop

/-- The chain with the labels `c · rat` and the objects `N x`. -/
def redo (D : X → ℝ≥0∞) (K β c : ℝ) (N : X → Y) (r : RawChain X) : RawChain Y :=
  fun n => (r n).map fun p => (c * (rat D K β r n).toReal, N p.2)

/-! ## The order only -/

theorem isSome_of_len {D : X → ℝ≥0∞} {r : RawChain X} {i : ℕ} {a : ℝ≥0∞} (h : a < len D r i) : (r i).isSome := by
  unfold len at h
  cases e : r i with
  | none => rw [e] at h; simp at h
  | some x => rfl

theorem cnt_occ (D : X → ℝ≥0∞) (r : RawChain X) (n : ℕ) (ε : ℝ) :
    cnt D r n ε = ∑' i : Occ r, if lab r i < lab r n ∧ ENNReal.ofReal ε < D (ob r i) then 1 else 0 := by
  have h : Function.support (fun i => if lab r i < lab r n ∧ ENNReal.ofReal ε < len D r i then (1 : ℝ≥0∞) else 0) ⊆ {i | (r i).isSome} := by
    intro i hi
    by_contra h
    exact hi (ite_eq_right fun h' => h (isSome_of_len h'.2))
  unfold cnt
  rw [← tsum_subtype_eq_of_support_subset h]
  refine tsum_congr fun i => ?_
  rw [len_occ D r i]

theorem cnt_iso {D : X → ℝ≥0∞} {r s : RawChain X} (e : Occ r ≃ Occ s) (h1 : ∀ j, ob r j = ob s (e j))
    (h2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (n : Occ r) (ε : ℝ) : cnt D r n ε = cnt D s (e n) ε := by
  rw [cnt_occ, cnt_occ, ← e.tsum_eq]
  refine tsum_congr fun i => ?_
  rw [h1 i]
  exact if_congr (and_congr_left' (h2 i n)) rfl rfl

theorem rat_iso {D : X → ℝ≥0∞} {K β : ℝ} {r s : RawChain X} (e : Occ r ≃ Occ s) (h1 : ∀ j, ob r j = ob s (e j))
    (h2 : ∀ i j : Occ r, lab r i < lab r j ↔ lab s (e i) < lab s (e j)) (n : Occ r) : rat D K β r n = rat D K β s (e n) := by
  unfold rat; simp only [cnt_iso e h1 h2 n]

variable [MeasurableSpace X] [MeasurableSpace Y]

omit [MeasurableSpace X] in
/-- **Two lists of one ordered chain give the same points.** -/
theorem redo_congr {D : X → ℝ≥0∞} {K β c : ℝ} {N : X → Y} {r s : RawChain X} (h : SameChain r s) :
    pointMeasure (redo D K β c N r) = pointMeasure (redo D K β c N s) := by
  obtain ⟨e, h1, h2⟩ := S05M5.exists_iso h
  have key : ∀ (t : RawChain X) (A : Set (ℝ × Y)), ∑' n, (redo D K β c N t n).elim 0 (A.indicator (1 : ℝ × Y → ℝ≥0∞)) =
      ∑' n : Occ t, A.indicator (1 : ℝ × Y → ℝ≥0∞) (c * (rat D K β t n).toReal, N (ob t n)) := fun t A => by
    have h : Function.support (fun n => (redo D K β c N t n).elim 0 (A.indicator (1 : ℝ × Y → ℝ≥0∞))) ⊆ {i | (t i).isSome} := by
      intro i hi
      by_contra h
      have h0 : t i = none := by simpa using h
      exact hi (by simp [redo, h0])
    rw [← tsum_subtype_eq_of_support_subset h]
    refine tsum_congr fun n => ?_
    show (Option.map _ (t n)).elim _ _ = _
    rw [eq_some t n]; rfl
  refine Measure.ext fun A hA => ?_
  rw [S04C2B.pointMeasure_apply _ hA, S04C2B.pointMeasure_apply _ hA, key, key, ← e.tsum_eq]
  refine tsum_congr fun n => ?_
  rw [h1 n, rat_iso e h1 h2 n]

/-- The chains whose objects lie in `B` and whose read labels are positive and finite. -/
def Fine (D : X → ℝ≥0∞) (K β : ℝ) (B : Set X) (r : RawChain X) : Prop :=
  ∀ n x, r n = some x → x.2 ∈ B ∧ rat D K β r n ≠ 0 ∧ rat D K β r n ≠ ⊤

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem fine_occ {D : X → ℝ≥0∞} {K β : ℝ} {B : Set X} {r : RawChain X} :
    Fine D K β B r ↔ ∀ n : Occ r, ob r n ∈ B ∧ rat D K β r n ≠ 0 ∧ rat D K β r n ≠ ⊤ :=
  ⟨fun h n => by have h1 := h n _ (eq_some r n); exact h1, fun h n x hx => by
    have h1 := h ⟨n, by rw [hx]; rfl⟩
    have h2 : ob r ⟨n, by rw [hx]; rfl⟩ = x.2 := by simp only [ob, hx, Option.get_some]
    rwa [h2] at h1⟩

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem fine_congr {D : X → ℝ≥0∞} {K β : ℝ} {B : Set X} {r s : RawChain X} (h : SameChain r s) (hr : Fine D K β B r) : Fine D K β B s := by
  obtain ⟨e, h1, h2⟩ := S05M5.exists_iso h
  rw [fine_occ] at hr ⊢
  intro n
  have := hr (e.symm n)
  rw [h1, rat_iso e h1 h2, e.apply_symm_apply] at this
  exact this

/-! ## Measurability -/

omit [MeasurableSpace Y] in
theorem measurable_cnt {D : X → ℝ≥0∞} (hD : Measurable D) (n : ℕ) (ε : ℝ) : Measurable fun r : RawChain X => cnt D r n ε :=
  Measurable.tsum fun i => Measurable.ite ((measurableSet_lt (measurable_lab i) (measurable_lab n)).inter
    (measurableSet_lt measurable_const (measurable_len hD i))) measurable_const measurable_const

omit [MeasurableSpace Y] in
theorem measurable_rat {D : X → ℝ≥0∞} (hD : Measurable D) (K β : ℝ) (n : ℕ) : Measurable fun r : RawChain X => rat D K β r n :=
  Measurable.limsup fun j => (measurable_cnt hD n (eps j)).mul_const _

theorem measurable_redo {D : X → ℝ≥0∞} (hD : Measurable D) (K β c : ℝ) {N : X → Y} (hN : Measurable N) : Measurable (redo D K β c N) := by
  refine measurable_pi_iff.2 fun n => ?_
  have h1 : Measurable fun q : (ℝ × X) × ℝ => (c * q.2, N q.1.2) := (measurable_snd.const_mul c).prodMk (hN.comp measurable_fst.snd)
  have h2 : Measurable fun r : RawChain X => (r n, (rat D K β r n).toReal) := (measurable_pi_apply n).prodMk (measurable_rat hD K β n).ennreal_toReal
  have e : (fun r : RawChain X => redo D K β c N r n) = Option.map (fun q : (ℝ × X) × ℝ => (c * q.2, N q.1.2)) ∘
      (fun p : Option (ℝ × X) × ℝ => p.1.map fun x => (x, p.2)) ∘ fun r => (r n, (rat D K β r n).toReal) := by
    funext r
    simp only [redo, Function.comp_apply, Option.map_map]
    rfl
  rw [e]
  exact (measurable_option_map h1).comp (S15O1.measurable_option_pair.comp h2)

omit [MeasurableSpace Y] in
theorem measurableSet_fine {D : X → ℝ≥0∞} (hD : Measurable D) (K β : ℝ) {B : Set X} (hB : MeasurableSet B) : MeasurableSet {r | Fine D K β B r} := by
  have e : {r | Fine D K β B r} = ⋂ n : ℕ, ({r : RawChain X | (r n).isSome}ᶜ ∪ ((fun r : RawChain X => r n) ⁻¹' {o | ∀ x, o = some x → x ∈ Prod.snd ⁻¹' B} ∩
      ((fun r => rat D K β r n) ⁻¹' {0, ⊤}ᶜ))) := by
    ext r
    simp only [Fine, mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff, mem_inter_iff, mem_preimage, mem_insert_iff, mem_singleton_iff, not_or]
    refine forall_congr' fun n => ?_
    cases h : r n with
    | none => simp
    | some x => simp
  rw [e]
  refine MeasurableSet.iInter fun n => (S05M5.measurableSet_occ n).compl.union (((S15O1.measurableSet_all (measurable_snd hB)).preimage
    (measurable_pi_apply n)).inter ((measurable_rat hD K β n) ((measurableSet_singleton _).insert _).compl))

/-! ## The value of the read label -/

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem cnt_ncard {D : X → ℝ≥0∞} {r : RawChain X} {n : ℕ} {ε : ℝ} (h : (big D r n ε).Finite) : cnt D r n ε = ENNReal.ofReal (big D r n ε).ncard := by
  have e : cnt D r n ε = ∑' i, (big D r n ε).indicator (fun _ => (1 : ℝ≥0∞)) i := tsum_congr fun i => by simp only [big, Set.indicator, mem_ofPred_eq]; congr
  rw [e, ← tsum_subtype, ENNReal.tsum_set_one, ENNReal.ofReal_natCast, ← h.cast_ncard_eq]
  rfl

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem rat_term {D : X → ℝ≥0∞} {K β : ℝ} {r : RawChain X} {n : ℕ} (hf : ∀ ε, 0 < ε → (big D r n ε).Finite) (j : ℕ) :
    cnt D r n (eps j) * ENNReal.ofReal (eps j ^ β / K) = ENNReal.ofReal (eps j ^ β * (big D r n (eps j)).ncard / K) := by
  rw [cnt_ncard (hf _ (eps_pos j)), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1; ring

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- If the counts have the order `ε^{-β'}` and the read label is positive and finite, then `β' = β`, and the read label is the limit. -/
theorem rat_eq {D : X → ℝ≥0∞} {K β β' a : ℝ} (hK : 0 < K) (ha : 0 < a) {r : RawChain X} {n : ℕ} (hf : ∀ ε, 0 < ε → (big D r n ε).Finite)
    (hl : Tendsto (fun ε : ℝ => ε ^ β' * (big D r n ε).ncard) (𝓝[>] 0) (𝓝 a)) (h0 : rat D K β r n ≠ 0) (h1 : rat D K β r n ≠ ⊤) :
    β' = β ∧ rat D K β r n = ENNReal.ofReal (a / K) := by
  have hl' := hl.comp tendsto_eps
  have e : ∀ j, eps j ^ β * (big D r n (eps j)).ncard / K = eps j ^ (β - β') * (eps j ^ β' * (big D r n (eps j)).ncard) / K := fun j => by
    rw [← mul_assoc, ← Real.rpow_add (eps_pos j), sub_add_cancel]
  have e' : rat D K β r n = limsup (fun j => ENNReal.ofReal (eps j ^ (β - β') * (eps j ^ β' * (big D r n (eps j)).ncard) / K)) atTop := by
    unfold rat; simp only [rat_term hf, e]
  rcases lt_trichotomy β β' with h | h | h
  · exfalso
    refine h1 (e'.trans ?_)
    have h2 := ((tendsto_rpow_neg_nhdsGT_zero (sub_neg.2 h)).comp tendsto_eps).atTop_mul_pos ha hl'
    exact (ENNReal.tendsto_ofReal_atTop.comp (h2.atTop_div_const hK)).limsup_eq
  · subst h
    refine ⟨rfl, e'.trans ?_⟩
    simp only [sub_self, Real.rpow_zero, one_mul]
    exact (ENNReal.tendsto_ofReal (hl'.div_const K)).limsup_eq
  · exfalso
    refine h0 (e'.trans ?_)
    have h2 : Tendsto (fun j => eps j ^ (β - β')) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (β - β') (Or.inr (by linarith))).tendsto.mono_left nhdsWithin_le_nhds).comp tendsto_eps
      rwa [Real.zero_rpow (by linarith)] at this
    have h3 := ENNReal.tendsto_ofReal ((h2.mul hl').div_const K)
    rw [zero_mul, zero_div, ENNReal.ofReal_zero] at h3
    exact h3.limsup_eq

omit [MeasurableSpace X] [MeasurableSpace Y] in
/-- The read label, when the counts have the right order. -/
theorem rat_lim {D : X → ℝ≥0∞} {K β a : ℝ} {r : RawChain X} {n : ℕ} (hf : ∀ ε, 0 < ε → (big D r n ε).Finite)
    (hl : Tendsto (fun ε : ℝ => (big D r n ε).ncard / (K * ε ^ (-β))) (𝓝[>] 0) (𝓝 a)) : rat D K β r n = ENNReal.ofReal a := by
  unfold rat
  simp only [rat_term hf]
  have h := ENNReal.tendsto_ofReal (hl.comp tendsto_eps)
  refine (h.congr fun j => ?_).limsup_eq
  have := Real.rpow_pos_of_pos (eps_pos j) β
  show ENNReal.ofReal (_ / (K * eps j ^ (-β))) = _
  rw [Real.rpow_neg (eps_pos j).le]
  congr 1; field_simp

end MoT.S24N1D
