import MoT.Num.N14_2a
import MoT.Num.N14_2d
import MoT.Num.N14_Pin
import MoT.S15A1B
import MoT.S03F1

/-!
# The mean of the contact measure on a compact interval

The count of the gaps with length above `ε` whose left end lies in a compact interval is split into the
long gaps, which are boundedly many, and the dyadic classes. A gap of a class is found next to a mesh
point, where the contact and the boundary length are independent: the first has probability at most a
power of the mesh, the second a Gaussian integral. The sum over the classes is of order `ε^{-a}`, and
Fatou's lemma gives the bound for the limit measure.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N14

open MoT MoT.Anc MoT.Sk15

/-- The value of the count on a set of left ends. -/
theorem countMeas_eq_encard (γ w : ℝ) (E : Set ℝ) (h : HField) (ε : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    countMeas γ w E h ε I = ENNReal.ofReal (ε ^ aExp γ w / bankK γ w) *
      ({g : ℝ × ℝ | (RealGap E g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ h (Ioo g.1 g.2)) ∧ g.1 ∈ I}.encard : ℝ≥0∞) := by
  set P : ℝ × ℝ → Prop := fun g => RealGap E g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ h (Ioo g.1 g.2) with hP
  unfold countMeas
  rw [Measure.smul_apply, smul_eq_mul, Measure.sum_apply _ hI]
  congr 1
  have e : (fun g : {g : ℝ × ℝ // P g} => Measure.dirac g.1.1 I) = fun g => (Prod.fst ⁻¹' I).indicator (fun _ => (1 : ℝ≥0∞)) g.1 := by
    funext g
    rw [Measure.dirac_apply' _ hI]
    rfl
  change ∑' g : {g : ℝ × ℝ // P g}, Measure.dirac g.1.1 I = _
  rw [e]
  refine (tsum_subtype {g | P g} ((Prod.fst ⁻¹' I).indicator fun _ => (1 : ℝ≥0∞))).trans ?_
  rw [indicator_indicator, ← tsum_subtype]
  exact ENNReal.tsum_set_one _

/-- Two gaps of a class do not share a mesh cell. -/
theorem gap_cell {E : Set ℝ} {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) {g g' : ℝ × ℝ} (hg : RealGap E g.1 g.2)
    (hg' : RealGap E g'.1 g'.2) (l : δ < g.2 - g.1) (l' : δ < g'.2 - g'.1) (h1 : x ≤ g.1) (h1' : x ≤ g'.1)
    (hk : ⌊(g.1 - x) / (δ / 2)⌋₊ = ⌊(g'.1 - x) / (δ / 2)⌋₊) : g = g' := by
  have hd : 0 < δ / 2 := by positivity
  have close : |g.1 - g'.1| < δ / 2 := by
    have a1 := Nat.floor_le (div_nonneg (sub_nonneg.2 h1) hd.le)
    have a2 := Nat.lt_floor_add_one ((g.1 - x) / (δ / 2))
    have b1 := Nat.floor_le (div_nonneg (sub_nonneg.2 h1') hd.le)
    have b2 := Nat.lt_floor_add_one ((g'.1 - x) / (δ / 2))
    rw [hk] at a1 a2
    set n : ℝ := (⌊(g'.1 - x) / (δ / 2)⌋₊ : ℝ)
    rw [le_div_iff₀ hd] at a1 b1
    rw [div_lt_iff₀ hd] at a2 b2
    exact abs_lt.2 ⟨by linarith, by linarith⟩
  have c := abs_lt.1 close
  have no : ∀ {p q : ℝ × ℝ}, RealGap E p.1 p.2 → RealGap E q.1 q.2 → 0 < p.1 → p.1 < q.1 → q.1 < p.2 → False := by
    intro p q hp hq p0 pq qp
    have : q.1 ∈ E := by
      rcases hq.2.2.1 with h | h
      · exact absurd h (by linarith)
      · exact h
    exact Set.disjoint_left.1 hp.2.2.2.2 ⟨pq, qp⟩ this
  have e1 : g.1 = g'.1 := by
    rcases lt_trichotomy g.1 g'.1 with h | h | h
    · exact (no hg hg' (hx.trans_le h1) h (by linarith)).elim
    · exact h
    · exact (no hg' hg (hx.trans_le h1') h (by linarith)).elim
  have e2 : g.2 = g'.2 := by
    rcases lt_trichotomy g.2 g'.2 with h | h | h
    · exact (Set.disjoint_left.1 hg'.2.2.2.2 ⟨by rw [← e1]; exact hg.2.1, h⟩ hg.2.2.2.1).elim
    · exact h
    · exact (Set.disjoint_left.1 hg.2.2.2.2 ⟨by rw [e1]; exact hg'.2.1, h⟩ hg'.2.2.2.1).elim
  exact Prod.ext e1 e2

set_option maxHeartbeats 2000000 in
-- one long computation
/-- **14.2**, given the existence of the counting measure and the law of the length of a short interval. -/
theorem n14_2_of {γ w : ℝ} (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {R x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < R)
    (hm : AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2) ((fwdLaw γ w).prod (fieldR R)))
    (hlim : ∀ᵐ p ∂(fwdLaw γ w).prod (fieldR R),
      IsCountLimit γ w (Ioi 0) (contacts p.1) p.2 (mLim γ w (Ioi 0) (contacts p.1) p.2))
    (hgap : ∃ C K c₀ : ℝ, 0 < C ∧ 0 < K ∧ ∀ l Δ ε u : ℝ, 0 ≤ l → 0 < Δ → l + Δ < R → 0 < ε →
      Real.log (R / Δ) + c₀ ≤ u →
      fieldR R {h | ENNReal.ofReal ε < qLen γ h (Ioo l (l + Δ))} ≤
        ENNReal.ofReal C * ∫⁻ z, ENNReal.ofReal (min 1 (K / ε * Real.exp (-(1 + γ ^ 2 / 4) * -Real.log Δ + z)))
          ∂gaussianReal 0 (γ ^ 2 / 2 * u).toNNReal) :
    AEMeasurable (fun p : Stage × HField => mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y)) ((fwdLaw γ w).prod (fieldR R)) ∧
      ∫⁻ p, mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y) ∂(fwdLaw γ w).prod (fieldR R) < ⊤ := by
  have mI := (Measure.measurable_coe (measurableSet_Icc (a := x) (b := y))).comp_aemeasurable hm
  refine ⟨mI, ?_⟩
  have hγ0 : 0 < γ := hγ.1
  have hR : 0 < R := hx.trans_le (hxy.trans hy.le)
  have : IsProbabilityMeasure (fwdLaw γ w) := MoT.S15A1.prob_fwd hγ0 _
  have : IsProbabilityMeasure (fieldR R) :=
    (MoT.S03F1.isGaussField_pin_aux .half (isPin_foldedCircle hR)).1
  set P := fwdLaw γ w with hPd
  set Q := fieldR R with hQd
  set x' : ℝ := x / 2 with hx'
  set y' : ℝ := (y + R) / 2 with hy'
  have hx'0 : 0 < x' := by positivity
  have hxx : x' < x := by rw [hx']; linarith
  have hyy : y < y' := by rw [hy']; linarith
  have hxy' : x' ≤ y' := by linarith
  set I := Icc x' y' with hI
  -- exponents
  set a : ℝ := aExp γ w with haa
  set m : ℝ := 1 + γ ^ 2 / 4 with hmm
  set q : ℝ := qExp γ w with hqq
  set σ : ℝ := Real.sqrt (γ ^ 2 / 2) with hσ
  have σ2 : σ ^ 2 = γ ^ 2 / 2 := Real.sq_sqrt (by positivity)
  have hγ2 : (0 : ℝ) < γ ^ 2 := by positivity
  have hγ4 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have hwg : 2 * w / γ ^ 2 < 1 := (div_lt_one hγ2).2 (by linarith)
  have ha0 : 0 < a := by rw [haa]; unfold aExp; linarith
  have ha1 : a < 1 := by
    rw [haa]; unfold aExp
    have : 0 < 2 * w / γ ^ 2 := by positivity
    linarith
  have hv : 0 < m - σ ^ 2 * a := by
    have : σ ^ 2 * a = γ ^ 2 / 2 - w := by
      rw [σ2, haa]; unfold aExp; field_simp
    rw [this, hmm]; linarith
  have hd : 1 - q = m * a - σ ^ 2 * a ^ 2 / 2 := by
    rw [hqq, qExp_eq hγ0, σ2, haa, hmm]; unfold aExp; field_simp; ring
  have hd0 : 0 < 1 - q := by
    have : m * a - σ ^ 2 * a ^ 2 / 2 = a * (m - σ ^ 2 * a) + σ ^ 2 * a ^ 2 / 2 := by ring
    rw [hd, this]
    have := mul_pos ha0 hv
    positivity
  set L : ℝ := Real.log 2 with hL
  have hL0 : 0 < L := Real.log_pos one_lt_two
  have pow2 : ∀ n : ℕ, Real.exp (-(n * L)) = (1 / 2 : ℝ) ^ n := by
    intro n
    rw [Real.exp_neg, Real.exp_nat_mul, hL, Real.exp_log two_pos, one_div, inv_pow]
  obtain ⟨C₁, hC₁, hcontact⟩ := contact_bound hγ hw hw' hx'0 hxy'
  obtain ⟨C₂, K, c₀, hC₂, hK, hgapb⟩ := hgap
  obtain ⟨C₅, hC₅, hsum⟩ := gauss_sum (a := a) (m := m) (σ := σ) (h := L) (d := 1 - q) ha0 ha1
    (Real.sqrt_pos.2 (by positivity)) hL0 hv hd
  -- the first dyadic class and the shift of the scale
  obtain ⟨j₁, hj₁⟩ : ∃ j : ℕ, (1 / 2 : ℝ) ^ j < (R - y) / 8 :=
    exists_pow_lt_of_lt_one (by linarith) (by norm_num)
  obtain ⟨j₀, hj₀⟩ : ∃ j : ℕ, |Real.log R| + |c₀| ≤ j * L := by
    obtain ⟨n, hn⟩ := exists_nat_ge ((|Real.log R| + |c₀|) / L)
    exact ⟨n, (div_le_iff₀ hL0).1 hn⟩
  set δ : ℕ → ℝ := fun i => (1 / 2 : ℝ) ^ (j₁ + i + 1) with hδ
  have δ0 : ∀ i, 0 < δ i := fun i => by positivity
  set N : ℕ → ℕ := fun i => ⌊(y' - x') / (δ i / 2)⌋₊ + 1 with hN
  set c : ℕ → ℕ → ℝ := fun i k => x' + k * (δ i / 2) with hc
  set A : ℕ → ℕ → Set Stage := fun i k => toMeasurable P {s | ∃ z ∈ contacts s, |z - c i k| ≤ δ i / 2} with hA
  set N₁ : ℕ := ⌊(y' - x') / ((1 / 2 : ℝ) ^ j₁ / 2)⌋₊ + 1 with hN₁
  set B : ℕ → ℕ → ℝ → Set HField := fun i k ε => toMeasurable Q {h | ENNReal.ofReal ε < qLen γ h (Ioo (c i k) (c i k + 4 * δ i))}
    with hB
  set G : ℝ → Stage × HField → ℝ≥0∞ := fun ε p => ENNReal.ofReal (ε ^ a / bankK γ w) *
    ((N₁ : ℝ≥0∞) + ∑' i : ℕ, ∑ k ∈ Finset.range (N i), (A i k ×ˢ B i k ε).indicator 1 p) with hG
  have mAB : ∀ i k ε, MeasurableSet (A i k ×ˢ B i k ε) := fun i k ε =>
    (measurableSet_toMeasurable _ _).prod (measurableSet_toMeasurable _ _)
  have mG : ∀ ε, Measurable (G ε) := fun ε =>
    measurable_const.mul (measurable_const.add (Measurable.ennreal_tsum fun i =>
      Finset.measurable_sum _ fun k _ => measurable_one.indicator (mAB i k ε)))
  -- the count is at most `G`
  have dom : ∀ (ε : ℝ) (p : Stage × HField), countMeas γ w (contacts p.1) p.2 ε I ≤ G ε p := by
    intro ε p
    rw [countMeas_eq_encard _ _ _ _ _ measurableSet_Icc]
    simp only [hG, ← haa]
    refine mul_le_mul_right ?_ _
    set E := contacts p.1 with hE
    set S := {g : ℝ × ℝ | (RealGap E g.1 g.2 ∧ ENNReal.ofReal ε < qLen γ p.2 (Ioo g.1 g.2)) ∧ g.1 ∈ I} with hS
    set long := {g : ℝ × ℝ | RealGap E g.1 g.2 ∧ (1 / 2 : ℝ) ^ j₁ < g.2 - g.1 ∧ g.1 ∈ I} with hlong
    set cls : ℕ → Set (ℝ × ℝ) := fun i => {g | g ∈ S ∧ δ i < g.2 - g.1 ∧ g.2 - g.1 ≤ 2 * δ i} with hcls
    have cover : S ⊆ long ∪ ⋃ i, cls i := by
      intro g hg
      by_cases h : (1 / 2 : ℝ) ^ j₁ < g.2 - g.1
      · exact Or.inl ⟨hg.1.1, h, hg.2⟩
      refine Or.inr (mem_iUnion.2 ?_)
      have len : 0 < g.2 - g.1 := sub_pos.2 hg.1.1.2.1
      have ex : ∃ n : ℕ, (1 / 2 : ℝ) ^ (j₁ + n + 1) < g.2 - g.1 := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one len (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)).trans_lt hn⟩
      refine ⟨Nat.find ex, hg, Nat.find_spec ex, ?_⟩
      have two : 2 * δ (Nat.find ex) = (1 / 2 : ℝ) ^ (j₁ + Nat.find ex) := by
        simp only [hδ, pow_succ]; ring
      rw [two]
      rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
      · rw [h0, add_zero]; exact not_lt.1 h
      · have := Nat.find_min ex (Nat.sub_lt h0 one_pos)
        have e : j₁ + (Nat.find ex - 1) + 1 = j₁ + Nat.find ex := by omega
        rw [e] at this
        exact not_lt.1 this
    have blong : (long.encard : ℝ≥0∞) ≤ N₁ := by
      have h1 := encard_gaps_le E (x := x') (y := y') (δ := (1 / 2 : ℝ) ^ j₁) hx'0 (by positivity)
      have h2 : long.encard ≤ (Finset.range N₁ : Set ℕ).encard := by
        refine h1.trans (encard_le_encard fun k hk => ?_)
        rw [Finset.coe_range, mem_Iio, hN₁]
        exact Nat.lt_succ_of_le hk.1
      rw [encard_coe_eq_coe_finsetCard, Finset.card_range] at h2
      exact_mod_cast h2
    have bcls : ∀ i, ((cls i).encard : ℝ≥0∞) ≤ ∑ k ∈ Finset.range (N i), (A i k ×ˢ B i k ε).indicator 1 p := by
      intro i
      set key : ℝ × ℝ → ℕ := fun g => ⌊(g.1 - x') / (δ i / 2)⌋₊ with hkey
      set T : Finset ℕ := (Finset.range (N i)).filter fun k => p ∈ A i k ×ˢ B i k ε with hT
      have maps : MapsTo key (cls i) T := by
        intro g hg
        obtain ⟨⟨⟨hgap', hlen⟩, hgI⟩, l1, l2⟩ := hg
        have hd2 : 0 < δ i / 2 := by have := δ0 i; positivity
        have f1 := Nat.floor_le (div_nonneg (sub_nonneg.2 hgI.1) hd2.le)
        have f2 := Nat.lt_floor_add_one ((g.1 - x') / (δ i / 2))
        rw [le_div_iff₀ hd2] at f1
        rw [div_lt_iff₀ hd2] at f2
        have c1 : c i (key g) ≤ g.1 := by simp only [hc, hkey]; linarith
        have c2 : g.1 < c i (key g) + δ i / 2 := by simp only [hc, hkey]; linarith
        rw [hT, Finset.coe_filter]
        refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_le_floor ?_)), ?_, ?_⟩
        · exact div_le_div_of_nonneg_right (by linarith [hgI.2]) hd2.le
        · refine subset_toMeasurable _ _ ⟨g.1, ?_, abs_le.2 ⟨by linarith, by linarith⟩⟩
          rcases hgap'.2.2.1 with h | h
          · exact absurd h (by linarith [hgI.1])
          · exact h
        · refine subset_toMeasurable _ _ (hlen.trans_le (measure_mono (Ioo_subset_Ioo c1 ?_)))
          have := δ0 i
          linarith
      have inj : InjOn key (cls i) := by
        intro g hg g' hg' e
        exact gap_cell hx'0 (δ0 i) hg.1.1.1 hg'.1.1.1 hg.2.1 hg'.2.1 hg.1.2.1 hg'.1.2.1 e
      have h2 := encard_le_encard_of_injOn maps inj
      rw [encard_coe_eq_coe_finsetCard] at h2
      have e : ∑ k ∈ Finset.range (N i), (A i k ×ˢ B i k ε).indicator (1 : Stage × HField → ℝ≥0∞) p = (T.card : ℝ≥0∞) := by
        rw [hT, Finset.natCast_card_filter]
        exact Finset.sum_congr rfl fun k _ => by rw [indicator_apply]; rfl
      rw [e]
      exact_mod_cast h2
    have sub : (S.encard : ℝ≥0∞) ≤ long.encard + ∑' i, ((cls i).encard : ℝ≥0∞) := by
      simp only [← ENNReal.tsum_set_one]
      have u := ENNReal.tsum_union_le (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) long (⋃ i, cls i)
      have v := ENNReal.tsum_iUnion_le_tsum (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) cls
      exact (ENNReal.tsum_mono_subtype (fun _ : ℝ × ℝ => (1 : ℝ≥0∞)) cover).trans (u.trans (add_le_add le_rfl v))
    exact sub.trans (add_le_add blong (ENNReal.tsum_le_tsum bcls))
  -- the mean of `G`
  have hσu : ∀ n : ℕ, σ ^ 2 * (n * L) = γ ^ 2 / 2 * (n * L) := fun n => by rw [σ2]
  have mean : ∃ M : ℝ≥0∞, M < ⊤ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∫⁻ p, G ε p ∂P.prod Q ≤ M := by
    set C₃ : ℝ := 4 * (y' - x') + 1 with hC₃
    have hC₃0 : 0 < C₃ := by rw [hC₃]; linarith
    set B₀ : ℝ := K * Real.exp (m * ((j₀ + 1 : ℕ) * L)) with hB₀
    have hB₀0 : 0 < B₀ := by positivity
    set C₄ : ℝ := C₃ * C₁ * C₂ * Real.exp ((1 - q) * (j₁ * L)) * Real.exp (-((1 - q) * ((j₁ + j₀ : ℕ) * L))) with hC₄
    have hC₄0 : 0 < C₄ := by positivity
    refine ⟨ENNReal.ofReal (1 / bankK γ w) * N₁ + ENNReal.ofReal (C₄ * C₅ * B₀ ^ a / bankK γ w), ?_, fun ε hε hε1 => ?_⟩
    · exact ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.natCast_lt_top _), ENNReal.ofReal_lt_top⟩
    set Aε : ℝ := B₀ / ε with hAε
    have hAε0 : 0 < Aε := div_pos hB₀0 hε
    set t : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (Real.exp ((1 - q) * (n * L))) *
      ∫⁻ z, ENNReal.ofReal (min 1 (Aε * Real.exp (-m * (n * L) + z))) ∂gaussianReal 0 (σ ^ 2 * (n * L)).toNNReal with ht
    have term : ∀ i, ∑ k ∈ Finset.range (N i), (P.prod Q) (A i k ×ˢ B i k ε) ≤ ENNReal.ofReal C₄ * t (j₁ + i + j₀) := by
      intro i
      set n : ℕ := j₁ + i + j₀ with hn
      set J : ℝ≥0∞ := ∫⁻ z, ENNReal.ofReal (min 1 (Aε * Real.exp (-m * (n * L) + z))) ∂gaussianReal 0 (σ ^ 2 * (n * L)).toNNReal
        with hJ
      have δle : δ i ≤ (1 / 2 : ℝ) ^ j₁ / 2 := by
        simp only [hδ]
        rw [pow_succ, mul_one_div]
        exact div_le_div_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) two_pos.le
      have δsmall : 4 * δ i < (R - y) / 4 := by
        have := δle
        linarith
      have each : ∀ k ∈ Finset.range (N i), (P.prod Q) (A i k ×ˢ B i k ε) ≤
          ENNReal.ofReal (C₁ * (δ i / 2) ^ q) * (ENNReal.ofReal C₂ * J) := by
        intro k hk
        have hd2 : 0 < δ i / 2 := by have := δ0 i; positivity
        have hkle : (k : ℝ) * (δ i / 2) ≤ y' - x' := by
          have h1 : k ≤ ⌊(y' - x') / (δ i / 2)⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.1 hk)
          have h2 := (Nat.le_floor_iff (div_nonneg (sub_nonneg.2 hxy') hd2.le)).1 h1
          exact (le_div_iff₀ hd2).1 h2
        have cI : c i k ∈ Icc x' y' := by
          refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hd2.le), ?_⟩
          simp only [hc]; linarith
        rw [Measure.prod_prod]
        refine mul_le_mul' ?_ ?_
        · simp only [hA, measure_toMeasurable]
          refine hcontact _ cI _ ⟨hd2, ?_⟩
          have : (1 / 2 : ℝ) ^ j₁ ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          linarith [δle]
        · simp only [hB, measure_toMeasurable]
          have l0 : 0 ≤ c i k := hx'0.le.trans cI.1
          have lR : c i k + 4 * δ i < R := by
            have : y' = R - (R - y) / 2 := by rw [hy']; ring
            linarith [cI.2]
          have eΔ : 4 * δ i = Real.exp (-(((j₁ + i : ℕ) : ℝ) * L - L)) := by
            have e1 : -(((j₁ + i : ℕ) : ℝ) * L - L) = L + -(((j₁ + i : ℕ) : ℝ) * L) := by ring
            rw [e1, Real.exp_add, pow2, hL, Real.exp_log two_pos]
            simp only [hδ, pow_succ]; ring
          have lΔ : Real.log (4 * δ i) = -(((j₁ + i : ℕ) : ℝ) * L - L) := by rw [eΔ, Real.log_exp]
          have ncast : (n : ℝ) * L = ((j₁ + i : ℕ) : ℝ) * L + j₀ * L := by
            rw [hn]; push_cast; ring
          have hu : Real.log (R / (4 * δ i)) + c₀ ≤ n * L := by
            rw [Real.log_div hR.ne' (by have := δ0 i; positivity), lΔ, ncast]
            linarith [le_abs_self (Real.log R), le_abs_self c₀]
          refine (hgapb _ _ ε _ l0 (by have := δ0 i; positivity) lR hε hu).trans ?_
          rw [hJ, hσu]
          refine mul_le_mul_right (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (le_of_eq ?_))) _
          have e2 : Aε * Real.exp (-m * (n * L) + z) = K / ε * (Real.exp (m * ((j₀ + 1 : ℕ) * L)) * Real.exp (-m * (n * L) + z)) := by
            rw [hAε, hB₀]; ring
          rw [e2, lΔ, ← Real.exp_add]
          congr 2
          rw [ncast]; push_cast; ring
      refine (Finset.sum_le_sum each).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have e0 : (1 / 2 : ℝ) ^ (j₁ + i) = Real.exp (-(((j₁ + i : ℕ) : ℝ) * L)) := (pow2 _).symm
      have card : ((N i : ℕ) : ℝ) ≤ C₃ * Real.exp (((j₁ + i : ℕ) : ℝ) * L) := by
        set e : ℝ := Real.exp (((j₁ + i : ℕ) : ℝ) * L) with he
        have e1 : 1 ≤ e := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hL0.le)
        have dv : (y' - x') / (δ i / 2) = 4 * (y' - x') * e := by
          have : δ i / 2 = e⁻¹ / 4 := by
            simp only [hδ, pow_succ, e0, he, Real.exp_neg]; ring
          rw [this]; field_simp
        have h1 : ((N i : ℕ) : ℝ) ≤ 4 * (y' - x') * e + 1 := by
          simp only [hN, dv]
          push_cast
          exact add_le_add (Nat.floor_le (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.2 hxy')) (by linarith))) le_rfl
        refine h1.trans ?_
        rw [hC₃]; nlinarith
      have pq : (δ i / 2) ^ q ≤ Real.exp (-(q * (((j₁ + i : ℕ) : ℝ) * L))) := by
        have q0 : 0 ≤ q := by
          rw [hqq, qExp_eq hγ0]
          exact div_nonneg (mul_nonneg hw.le (by linarith)) (by positivity)
        have h1 : δ i / 2 ≤ Real.exp (-(((j₁ + i : ℕ) : ℝ) * L)) := by
          rw [← e0]; simp only [hδ, pow_succ]
          have : (0 : ℝ) ≤ (1 / 2) ^ (j₁ + i) := by positivity
          linarith
        refine (Real.rpow_le_rpow (by have := δ0 i; positivity) h1 q0).trans_eq ?_
        rw [← Real.exp_mul]; congr 1; ring
      have real : ((N i : ℕ) : ℝ) * (C₁ * (δ i / 2) ^ q) * C₂ ≤ C₄ * Real.exp ((1 - q) * (n * L)) := by
        have e1 : C₄ * Real.exp ((1 - q) * (n * L)) =
            C₃ * Real.exp (((j₁ + i : ℕ) : ℝ) * L) * (C₁ * Real.exp (-(q * (((j₁ + i : ℕ) : ℝ) * L)))) * C₂ := by
          have e2 : Real.exp ((1 - q) * (j₁ * L)) * Real.exp (-((1 - q) * ((j₁ + j₀ : ℕ) * L))) * Real.exp ((1 - q) * (n * L)) =
              Real.exp (((j₁ + i : ℕ) : ℝ) * L) * Real.exp (-(q * (((j₁ + i : ℕ) : ℝ) * L))) := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, hn]; congr 1; push_cast; ring
          rw [hC₄]
          linear_combination (C₃ * C₁ * C₂) * e2
        rw [e1]
        have := δ0 i
        exact mul_le_mul_of_nonneg_right (mul_le_mul card (mul_le_mul_of_nonneg_left pq hC₁.le) (by positivity)
          (by positivity)) hC₂.le
      have lift := ENNReal.ofReal_le_ofReal real
      have := δ0 i
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_mul hC₄0.le] at lift
      simp only [ht, ← hJ]
      calc (N i : ℝ≥0∞) * (ENNReal.ofReal (C₁ * (δ i / 2) ^ q) * (ENNReal.ofReal C₂ * J))
          = ((N i : ℝ≥0∞) * ENNReal.ofReal (C₁ * (δ i / 2) ^ q) * ENNReal.ofReal C₂) * J := by ring
        _ ≤ (ENNReal.ofReal C₄ * ENNReal.ofReal (Real.exp ((1 - q) * (n * L)))) * J := mul_le_mul_left lift _
        _ = _ := mul_assoc _ _ _
    have series : ∑' i, ∑ k ∈ Finset.range (N i), (P.prod Q) (A i k ×ˢ B i k ε) ≤ ENNReal.ofReal (C₄ * C₅ * Aε ^ a) := by
      refine (ENNReal.tsum_le_tsum term).trans ?_
      rw [ENNReal.tsum_mul_left, mul_assoc, ENNReal.ofReal_mul hC₄0.le]
      have inj : Function.Injective fun i : ℕ => j₁ + i + j₀ := fun i i' h => by
        dsimp only at h; omega
      exact mul_le_mul_right ((ENNReal.tsum_comp_le_tsum_of_injective inj t).trans (hsum Aε hAε0)) _
    have int : ∫⁻ p, G ε p ∂P.prod Q = ENNReal.ofReal (ε ^ a / bankK γ w) *
        ((N₁ : ℝ≥0∞) + ∑' i, ∑ k ∈ Finset.range (N i), (P.prod Q) (A i k ×ˢ B i k ε)) := by
      have mi : ∀ i, Measurable fun p => ∑ k ∈ Finset.range (N i), (A i k ×ˢ B i k ε).indicator (1 : Stage × HField → ℝ≥0∞) p :=
        fun i => Finset.measurable_sum _ fun k _ => measurable_one.indicator (mAB i k ε)
      simp only [hG]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left measurable_const, lintegral_const, measure_univ,
        mul_one, lintegral_tsum fun i => (mi i).aemeasurable]
      congr 2
      refine tsum_congr fun i => ?_
      rw [lintegral_finsetSum _ fun k _ => measurable_one.indicator (mAB i k ε)]
      exact Finset.sum_congr rfl fun k _ => lintegral_indicator_one (mAB i k ε)
    rw [int]
    have εa : ε ^ a ≤ 1 := Real.rpow_le_one hε.le hε1 ha0.le
    have εa0 : 0 < ε ^ a := Real.rpow_pos_of_pos hε _
    have K0 : 0 ≤ bankK γ w := ENNReal.toReal_nonneg
    refine (mul_le_mul_right (add_le_add le_rfl series) _).trans ?_
    rw [mul_add]
    refine add_le_add (mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right εa K0)) _) (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (div_nonneg εa0.le K0)]
    congr 1
    rw [hAε, Real.div_rpow hB₀0.le hε.le]
    field_simp
  -- Fatou
  obtain ⟨M, hM, hmean⟩ := mean
  set ε : ℕ → ℝ := fun n => (1 / 2 : ℝ) ^ n with hεd
  have ε0 : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), ?_⟩
    exact Eventually.of_forall fun n => by simp only [hεd, mem_Ioi]; positivity
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen (isCompact_Icc (a := x) (b := y))
    (isOpen_Ioo (a := x') (b := y')) (fun z hz => ⟨hxx.trans_le hz.1, hz.2.trans_lt hyy⟩)
  have f0 : ∀ z, 0 ≤ f z := fun z => (f4 z).1
  have fsupp : tsupport f ⊆ Ioi 0 := f3.trans fun z hz => hx'0.trans hz.1
  have le1 : ∀ μ : Measure ℝ, ENNReal.ofReal (∫ z, f z ∂μ) ≤ μ I := by
    intro μ
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ f0) f.continuous.aestronglyMeasurable]
    refine ENNReal.ofReal_toReal_le.trans ?_
    rw [← lintegral_indicator_one (measurableSet_Icc : MeasurableSet I)]
    refine lintegral_mono fun z => ?_
    by_cases hz : z ∈ I
    · rw [indicator_of_mem hz]; exact ENNReal.ofReal_le_one.2 (f4 z).2
    · rw [image_eq_zero_of_notMem_tsupport (fun h => hz (Ioo_subset_Icc_self (f3 h))), ENNReal.ofReal_zero]; exact zero_le
  have key : ∀ᵐ p ∂P.prod Q, mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y) ≤ liminf (fun n => G (ε n) p) atTop := by
    filter_upwards [hlim] with p hp
    set ν := mLim γ w (Ioi 0) (contacts p.1) p.2 with hν
    have fin : ν (tsupport f) < ⊤ := (hp.fin _ f2 fsupp).1
    have i1 : Integrable f ν := by
      have i0 : Integrable ((tsupport f).indicator (fun _ : ℝ => (1 : ℝ))) ν :=
        (integrable_indicator_iff (isClosed_tsupport _).measurableSet).2 (integrableOn_const fin.ne)
      refine i0.mono' f.continuous.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_of_nonneg (f0 z)]
      by_cases hz : z ∈ tsupport f
      · rw [indicator_of_mem hz]; exact (f4 z).2
      · rw [image_eq_zero_of_notMem_tsupport hz, indicator_of_notMem hz]
    have low : ν (Icc x y) ≤ ENNReal.ofReal (∫ z, f z ∂ν) := by
      rw [ofReal_integral_eq_lintegral_ofReal i1 (ae_of_all _ f0), ← lintegral_indicator_one (measurableSet_Icc (a := x) (b := y))]
      refine lintegral_mono fun z => ?_
      by_cases hz : z ∈ Icc x y
      · rw [indicator_of_mem hz, f1 hz]; simp
      · rw [indicator_of_notMem hz]; exact zero_le
    have lim := ENNReal.tendsto_ofReal ((hp.lim f f.continuous f2 fsupp).comp ε0)
    refine low.trans (lim.liminf_eq.symm.le.trans (liminf_le_liminf (Eventually.of_forall fun n => ?_)))
    exact (le1 _).trans (dom (ε n) p)
  calc ∫⁻ p, mLim γ w (Ioi 0) (contacts p.1) p.2 (Icc x y) ∂P.prod Q
      ≤ ∫⁻ p, liminf (fun n => G (ε n) p) atTop ∂P.prod Q := lintegral_mono_ae key
    _ ≤ liminf (fun n => ∫⁻ p, G (ε n) p ∂P.prod Q) atTop := lintegral_liminf_le fun n => mG _
    _ ≤ M := by
      refine liminf_le_of_frequently_le' (Frequently.of_forall fun n => ?_)
      exact hmean _ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    _ < ⊤ := hM

end MoT.N14
