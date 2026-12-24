import MoT.S33M3A

/-!
# 27.O3, part A: points by decreasing size

`exists_pick`: the `k`-th point by decreasing size of a point measure is a Borel function of the measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.S33M3 MoT.Pf.S27_F1

section Pick
variable {S : Type*} [MeasurableSpace S] {sz : S → ℝ}

/-- The size of the point which has `k` larger ones. -/
def rk (sz : S → ℝ) (k : ℕ) (n : Measure S) : ℝ≥0∞ :=
  ⨆ q : ℚ, if ((k + 1 : ℕ) : ℝ≥0∞) ≤ n {s | (q : ℝ) < sz s} then ENNReal.ofReal q else 0

theorem measurable_rk (h : Measurable sz) (k : ℕ) : Measurable (rk sz k) :=
  Measurable.iSup fun _ => Measurable.ite (measurableSet_le measurable_const (Measure.measurable_coe (h measurableSet_Ioi)))
    measurable_const measurable_const

variable {I : Type*} {pt : I → S}

theorem pts_card {A : Set S} (hA : MeasurableSet A) : (Measure.sum fun i => Measure.dirac (pt i)) A = ({i | pt i ∈ A}.encard : ℝ≥0∞) := by
  rw [Measure.sum_apply _ hA, ← ENNReal.tsum_set_one, tsum_subtype {i | pt i ∈ A} fun _ => (1 : ℝ≥0∞)]
  refine tsum_congr fun i => ?_
  rw [Measure.dirac_apply' _ hA]
  rfl

theorem rk_eq (h : Measurable sz) {k : ℕ} {i₀ : I} (hfin : {i | sz (pt i₀) < sz (pt i)}.Finite)
    (hk : {i | sz (pt i₀) < sz (pt i)}.ncard = k) : rk sz k (Measure.sum fun i => Measure.dirac (pt i)) = ENNReal.ofReal (sz (pt i₀)) := by
  have hc : {i | sz (pt i₀) < sz (pt i)}.encard = (k : ℕ∞) := by rw [← hk, hfin.cast_ncard_eq]
  have e : ∀ q : ℚ, (Measure.sum fun i => Measure.dirac (pt i)) {s | (q : ℝ) < sz s} = ({i | (q : ℝ) < sz (pt i)}.encard : ℝ≥0∞) := fun q =>
    pts_card (h measurableSet_Ioi)
  refine le_antisymm (iSup_le fun q => ?_) (le_of_forall_lt fun c hc' => ?_)
  · split_ifs with hq
    · refine ENNReal.ofReal_le_ofReal (not_lt.1 fun hlt => ?_)
      rw [e] at hq
      have h1 : {i | (q : ℝ) < sz (pt i)}.encard ≤ (k : ℕ∞) := hc ▸ encard_le_encard fun i hi => hlt.trans hi
      have h2 : ((k + 1 : ℕ) : ℕ∞) ≤ {i | (q : ℝ) < sz (pt i)}.encard := by exact_mod_cast hq
      have h3 := h2.trans h1
      have h4 : k + 1 ≤ k := by exact_mod_cast h3
      omega
    · exact zero_le
  · have hc0 : c ≠ ⊤ := hc'.ne_top
    have h1 : c.toReal < sz (pt i₀) := by
      rcases le_or_gt (sz (pt i₀)) 0 with h0 | h0
      · rw [ENNReal.ofReal_of_nonpos h0] at hc'; exact absurd hc' not_lt_zero
      · exact (ENNReal.lt_ofReal_iff_toReal_lt hc0).1 hc'
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h1
    have h2 : c < ENNReal.ofReal q := (ENNReal.lt_ofReal_iff_toReal_lt hc0).2 hq1
    refine h2.trans_le ?_
    have h3 : ((k + 1 : ℕ) : ℝ≥0∞) ≤ (Measure.sum fun i => Measure.dirac (pt i)) {s | (q : ℝ) < sz s} := by
      rw [e]
      have h4 : insert i₀ {i | sz (pt i₀) < sz (pt i)} ⊆ {i | (q : ℝ) < sz (pt i)} := by
        rintro i (rfl | hi)
        · exact hq2
        · exact hq2.trans hi
      have h5 := encard_le_encard h4
      have h6 : i₀ ∉ {i | sz (pt i₀) < sz (pt i)} := fun hi => lt_irrefl _ (show sz (pt i₀) < sz (pt i₀) from hi)
      rw [encard_insert_of_notMem h6, hc] at h5
      exact_mod_cast h5
    exact (ite_eq_left h3).ge.trans (le_iSup (fun q : ℚ => if ((k + 1 : ℕ) : ℝ≥0∞) ≤ (Measure.sum fun i => Measure.dirac (pt i))
      {s | (q : ℝ) < sz s} then ENNReal.ofReal q else 0) q)

/-- The value of `G` at the point which has `k` larger ones. -/
def ex (h : Measurable sz) (G : S → ℝ≥0∞) (k : ℕ) (n : Measure S) : ℝ≥0∞ :=
  ∫⁻ v, v ∂kmap h (fun s => if ENNReal.ofReal (sz s) = rk sz k n then G s else 0) n

theorem measurable_ex (h : Measurable sz) {G : S → ℝ≥0∞} (hG : Measurable G) (k : ℕ) : Measurable (ex h G k) := by
  have h1 : Measurable fun x : Measure S × S => if ENNReal.ofReal (sz x.2) = rk sz k x.1 then G x.2 else 0 :=
    Measurable.ite (measurableSet_eq_fun (h.comp measurable_snd).ennreal_ofReal ((measurable_rk h k).comp measurable_fst))
      (hG.comp measurable_snd) measurable_const
  have h2 : Measurable fun n : Measure S => kmap h (fun s => if ENNReal.ofReal (sz s) = rk sz k n then G s else 0) n :=
    measurable_kmap (X := Measure S) (N := fun n => n) h measurable_id
      (G := fun x : Measure S × S => if ENNReal.ofReal (sz x.2) = rk sz k x.1 then G x.2 else 0) h1
  have h3 : Measurable fun μ : Measure ℝ≥0∞ => ∫⁻ v, v ∂μ := Measure.measurable_lintegral measurable_id
  exact h3.comp h2

theorem pts_bands (h : Measurable sz) (h0 : ∀ i, 0 < sz (pt i)) (hf : ∀ δ : ℝ, 0 < δ → {i | δ < sz (pt i)}.Finite) (j : ℕ) :
    (Measure.sum fun i => Measure.dirac (pt i)) (Bd sz j) ≠ ⊤ := by
  rw [pts_card (measurableSet_Bd h j)]
  have : {i | pt i ∈ Bd sz j}.Finite := by
    rcases j with _ | j
    · exact Set.finite_empty.subset fun i hi => absurd (h0 i) (not_lt.2 hi)
    · exact (hf _ (lev_pos j)).subset fun i hi => hi.1
  have h2 := this.encard_lt_top.ne
  exact_mod_cast h2

theorem ex_eq (h : Measurable sz) {G : S → ℝ≥0∞} (hG : Measurable G) {k : ℕ} (h0 : ∀ i, 0 < sz (pt i))
    (hf : ∀ δ : ℝ, 0 < δ → {i | δ < sz (pt i)}.Finite) {i₀ : I} (hd : ∀ i, sz (pt i) = sz (pt i₀) → i = i₀)
    (hk : {i | sz (pt i₀) < sz (pt i)}.ncard = k) : ex h G k (Measure.sum fun i => Measure.dirac (pt i)) = G (pt i₀) := by
  have hr := rk_eq h (hf _ (h0 i₀)) hk
  have hm : Measurable fun s => if ENNReal.ofReal (sz s) = rk sz k (Measure.sum fun i => Measure.dirac (pt i)) then G s else 0 :=
    Measurable.ite (measurableSet_eq_fun h.ennreal_ofReal measurable_const) hG measurable_const
  rw [ex, kmap_eq h hm (pts_bands h h0 hf), lintegral_map (f := fun v : ℝ≥0∞ => v) measurable_id hm, lintegral_sum_measure]
  simp only [lintegral_dirac' _ hm]
  rw [tsum_eq_single i₀, hr, ite_eq_left rfl]
  · intro i hi
    refine ite_eq_right fun he => hi (hd i ?_)
    rw [hr] at he
    exact (ENNReal.ofReal_eq_ofReal_iff (h0 i).le (h0 i₀).le).1 he

/-- **The `k`-th point by decreasing size** is a Borel function of the point measure. -/
theorem exists_pick [StandardBorelSpace S] [Nonempty S] (h : Measurable sz) (k : ℕ) : ∃ pk : Measure S → S, Measurable pk ∧
    ∀ (I : Type) (pt : I → S), (∀ i, 0 < sz (pt i)) → (∀ δ : ℝ, 0 < δ → {i | δ < sz (pt i)}.Finite) → ∀ i₀ : I,
      (∀ i, sz (pt i) = sz (pt i₀) → i = i₀) → {i | sz (pt i₀) < sz (pt i)}.ncard = k →
        pk (Measure.sum fun i => Measure.dirac (pt i)) = pt i₀ := by
  let f : S → ℝ≥0∞ := fun s => ENNReal.ofReal (Real.exp (embeddingReal S s))
  have hf : Measurable f := (Real.measurable_exp.comp (measurableEmbedding_embeddingReal S).measurable).ennreal_ofReal
  have hi : Function.Injective f := fun s t hst => (measurableEmbedding_embeddingReal S).injective
    (Real.exp_injective ((ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le).1 hst))
  obtain ⟨g, hg, hgf⟩ := (hf.measurableEmbedding hi).exists_measurable_extend (g := id) measurable_id fun _ => inferInstance
  refine ⟨fun n => g (ex h f k n), hg.comp (measurable_ex h hf k), fun I pt h0 hfin i₀ hd hk => ?_⟩
  show g (ex h f k _) = _
  rw [ex_eq h hf h0 hfin hd hk]
  exact congrFun hgf _

end Pick

end MoT.S27O3
