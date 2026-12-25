import Mathlib

/-!
# Normalized counts under a change of weights

Points `b ∈ B` have a time `d b` and a mark `A b`; `ncnt` is `ε^q/(2C)` times the number of marks above `ε` in a window of times. Suppose that the counts
of `A` tend to a measure `m` of the windows, and that for every precision `A' b ≈ e^{ψ(d b)} A b` holds up to finitely many `b`, with `ψ` continuous. Then the
counts of `A'` tend to `e^{qψ} m` (`weights`). This is the Weyl rule (29.3) without fields and curves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.N30

variable {ι : Type*}

/-- The points of the window `(s, t]` with mark above `ε`. -/
def sel (B : Set ι) (d : ι → ℝ≥0) (A : ι → ℝ≥0∞) (s t : ℝ≥0) (ε : ℝ) : Set ι := {b | b ∈ B ∧ s < d b ∧ d b ≤ t ∧ ENNReal.ofReal ε < A b}

/-- The normalized count. -/
def ncnt (q C : ℝ) (B : Set ι) (d : ι → ℝ≥0) (A : ι → ℝ≥0∞) (s t : ℝ≥0) (ε : ℝ) : ℝ := ε ^ q / (2 * C) * ((sel B d A s t ε).ncard : ℝ)

/-- The points for which the change of marks is not `e^{ψ ± e}`. -/
def bad (B : Set ι) (d : ι → ℝ≥0) (A A' : ι → ℝ≥0∞) (ψ : ℝ≥0 → ℝ) (s t : ℝ≥0) (e : ℝ) : Set ι :=
  {b | b ∈ B ∧ s < d b ∧ d b ≤ t ∧
    ¬ (ENNReal.ofReal (Real.exp (ψ (d b) - e)) * A b ≤ A' b ∧ A' b ≤ ENNReal.ofReal (Real.exp (ψ (d b) + e)) * A b)}

variable {q C : ℝ} {B : Set ι} {d : ι → ℝ≥0} {A A' : ι → ℝ≥0∞} {ψ : ℝ≥0 → ℝ} {m : Measure ℝ≥0}

theorem sel_mono {s s' t t' : ℝ≥0} (hs : s' ≤ s) (ht : t ≤ t') (ε : ℝ) : sel B d A s t ε ⊆ sel B d A s' t' ε :=
  fun _ h => ⟨h.1, hs.trans_lt h.2.1, h.2.2.1.trans ht, h.2.2.2⟩

theorem bad_mono {s s' t t' : ℝ≥0} (hs : s' ≤ s) (ht : t ≤ t') (e : ℝ) : bad B d A A' ψ s t e ⊆ bad B d A A' ψ s' t' e :=
  fun _ h => ⟨h.1, hs.trans_lt h.2.1, h.2.2.1.trans ht, h.2.2.2⟩

theorem ofReal_lt_of {a ε : ℝ} (ha : 0 < a) {x y : ℝ≥0∞} (h : ENNReal.ofReal ε < y) (hy : y ≤ ENNReal.ofReal a * x) :
    ENNReal.ofReal (ε / a) < x := by
  rw [ENNReal.ofReal_div_of_pos ha]
  refine ENNReal.div_lt_of_lt_mul' (h.trans_le hy)

theorem lt_ofReal_of {a ε : ℝ} (ha : 0 < a) {x y : ℝ≥0∞} (h : ENNReal.ofReal (ε / a) < x) (hy : ENNReal.ofReal a * x ≤ y) :
    ENNReal.ofReal ε < y := by
  refine lt_of_lt_of_le ?_ hy
  rw [ENNReal.ofReal_div_of_pos ha] at h
  rw [mul_comm]
  exact (ENNReal.div_lt_iff (Or.inl (by simpa using ha)) (Or.inl ENNReal.ofReal_ne_top)).1 h

/-- The marks above `ε` after the change. -/
theorem sel_change {s t : ℝ≥0} {v e : ℝ} (hv : ∀ u, s < u → u ≤ t → |ψ u - v| ≤ e) (ε : ℝ) :
    sel B d A' s t ε ⊆ sel B d A s t (ε / Real.exp (v + 2 * e)) ∪ bad B d A A' ψ s t e ∧
    sel B d A s t (ε / Real.exp (v - 2 * e)) ⊆ sel B d A' s t ε ∪ bad B d A A' ψ s t e := by
  constructor
  · intro b hb
    by_cases h : b ∈ bad B d A A' ψ s t e
    · exact Or.inr h
    left
    have h1 : _ := not_not.1 fun h' => h ⟨hb.1, hb.2.1, hb.2.2.1, h'⟩
    have h2 := abs_le.1 (hv _ hb.2.1 hb.2.2.1)
    refine ⟨hb.1, hb.2.1, hb.2.2.1, ofReal_lt_of (Real.exp_pos _) hb.2.2.2 (h1.2.trans ?_)⟩
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [h2.2]))) _
  · intro b hb
    by_cases h : b ∈ bad B d A A' ψ s t e
    · exact Or.inr h
    left
    have h1 : _ := not_not.1 fun h' => h ⟨hb.1, hb.2.1, hb.2.2.1, h'⟩
    have h2 := abs_le.1 (hv _ hb.2.1 hb.2.2.1)
    refine ⟨hb.1, hb.2.1, hb.2.2.1, lt_ofReal_of (Real.exp_pos _) hb.2.2.2 (le_trans ?_ h1.1)⟩
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith [h2.1]))) _

variable {S T : ℝ≥0}

/-- Finitely many marks above `ε` after the change. -/
theorem sel_finite (hf : ∀ ε : ℝ, 0 < ε → (sel B d A S T ε).Finite) (hψ : ContinuousOn ψ (Icc S T)) (hb : ∀ e : ℝ, 0 < e → (bad B d A A' ψ S T e).Finite)
    {ε : ℝ} (hε : 0 < ε) : (sel B d A' S T ε).Finite := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ
  have hM' : ∀ u, S < u → u ≤ T → |ψ u - 0| ≤ max M 1 := fun u h1 h2 => by
    rw [sub_zero]; exact (hM u ⟨h1.le, h2⟩).trans (le_max_left _ _)
  exact ((hf _ (by positivity)).union (hb _ (lt_max_of_lt_right one_pos))).subset (sel_change hM' ε).1

/-- The integral of the weight. -/
def wint (q : ℝ) (ψ : ℝ≥0 → ℝ) (m : Measure ℝ≥0) (s t : ℝ≥0) : ℝ := ∫ u in Ioc s t, Real.exp (q * ψ u) ∂m

/-- The two-sided bound, up to `δ`. -/
def Near (q C : ℝ) (B : Set ι) (d : ι → ℝ≥0) (A' : ι → ℝ≥0∞) (ψ : ℝ≥0 → ℝ) (m : Measure ℝ≥0) (κ : ℝ) (s t : ℝ≥0) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ ε in 𝓝[>] (0 : ℝ), Real.exp (-κ) * wint q ψ m s t - δ ≤ ncnt q C B d A' s t ε ∧
    ncnt q C B d A' s t ε ≤ Real.exp κ * wint q ψ m s t + δ

theorem wint_int (hψ : ContinuousOn ψ (Icc S T)) (hm : m (Icc S T) ≠ ⊤) : IntegrableOn (fun u => Real.exp (q * ψ u)) (Icc S T) m := by
  have hc : ContinuousOn (fun u => Real.exp (q * ψ u)) (Icc S T) := (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hψ))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact IntegrableOn.of_bound hm.lt_top (hc.aestronglyMeasurable measurableSet_Icc) M ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ hM))

theorem wint_add (hψ : ContinuousOn ψ (Icc S T)) (hm : m (Icc S T) ≠ ⊤) {s t u : ℝ≥0} (h0 : S ≤ s) (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ T) :
    wint q ψ m s u = wint q ψ m s t + wint q ψ m t u := by
  unfold wint
  rw [← Ioc_union_Ioc_eq_Ioc h1 h2]
  have h := wint_int (q := q) hψ hm
  refine setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (h.mono_set ?_) (h.mono_set ?_)
  · exact fun v hv => ⟨h0.trans hv.1.le, hv.2.trans (h2.trans h3)⟩
  · exact fun v hv => ⟨(h0.trans h1).trans hv.1.le, hv.2.trans h3⟩

theorem ncnt_add {s t u : ℝ≥0} (h1 : s ≤ t) (h2 : t ≤ u) {ε : ℝ} (hf : (sel B d A s u ε).Finite) :
    ncnt q C B d A s u ε = ncnt q C B d A s t ε + ncnt q C B d A t u ε := by
  unfold ncnt
  have e : sel B d A s u ε = sel B d A s t ε ∪ sel B d A t u ε := by
    ext b; constructor
    · rintro ⟨a1, a2, a3, a4⟩
      rcases le_or_gt (d b) t with h | h
      · exact Or.inl ⟨a1, a2, h, a4⟩
      · exact Or.inr ⟨a1, h, a3, a4⟩
    · rintro (h | h)
      · exact sel_mono le_rfl h2 _ h
      · exact sel_mono h1 le_rfl _ h
  rw [e, ncard_union_eq ?_ (hf.subset (sel_mono le_rfl h2 _)) (hf.subset (sel_mono h1 le_rfl _))]
  · push_cast; ring
  · exact disjoint_left.2 fun b h h' => absurd h.2.2.1 (not_le.2 h'.2.1)

theorem Near.add (hψ : ContinuousOn ψ (Icc S T)) (hm : m (Icc S T) ≠ ⊤) (hf : ∀ ε : ℝ, 0 < ε → (sel B d A' S T ε).Finite) {κ : ℝ}
    {s t u : ℝ≥0} (h0 : S ≤ s) (h1 : s ≤ t) (h2 : t ≤ u) (h3 : u ≤ T) (a : Near q C B d A' ψ m κ s t) (b : Near q C B d A' ψ m κ t u) :
    Near q C B d A' ψ m κ s u := by
  intro δ hδ
  filter_upwards [a _ (half_pos hδ), b _ (half_pos hδ), self_mem_nhdsWithin] with ε ha hb hε
  rw [ncnt_add h1 h2 ((hf ε hε).subset (sel_mono h0 h3 _)), wint_add hψ hm h0 h1 h2 h3]
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- The change of the threshold. -/
theorem ncnt_scale (hl : ∀ s t, S ≤ s → s ≤ t → t ≤ T → Tendsto (ncnt q C B d A s t) (𝓝[>] 0) (𝓝 (m (Ioc s t)).toReal)) {s t : ℝ≥0}
    (h0 : S ≤ s) (h1 : s ≤ t) (h2 : t ≤ T) (x : ℝ) :
    Tendsto (fun ε : ℝ => ε ^ q / (2 * C) * ((sel B d A s t (ε / Real.exp x)).ncard : ℝ)) (𝓝[>] 0) (𝓝 (Real.exp (q * x) * (m (Ioc s t)).toReal)) := by
  have h3 : Tendsto (fun ε : ℝ => ε / Real.exp x) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun ε : ℝ => ε / Real.exp x) (𝓝 0) (𝓝 (0 / Real.exp x)) := tendsto_id.div_const _
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact div_pos hε (Real.exp_pos _)
  refine (((hl s t h0 h1 h2).comp h3).const_mul (Real.exp (q * x))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε' : (0 : ℝ) < ε := hε
  simp only [Function.comp, ncnt]
  rw [Real.div_rpow hε'.le (Real.exp_pos _).le, ← Real.exp_mul, mul_comm x q]
  field_simp

/-- One short window. -/
theorem near_short (hq : 0 < q) (hC : 0 < C) (hf : ∀ ε : ℝ, 0 < ε → (sel B d A S T ε).Finite)
    (hl : ∀ s t, S ≤ s → s ≤ t → t ≤ T → Tendsto (ncnt q C B d A s t) (𝓝[>] 0) (𝓝 (m (Ioc s t)).toReal)) (hm : m (Icc S T) ≠ ⊤)
    (hψ : ContinuousOn ψ (Icc S T)) (hb : ∀ e : ℝ, 0 < e → (bad B d A A' ψ S T e).Finite) {e : ℝ} (he : 0 < e) {s t : ℝ≥0} {v : ℝ}
    (h0 : S ≤ s) (h1 : s ≤ t) (h2 : t ≤ T) (hv : ∀ u, s < u → u ≤ t → |ψ u - v| ≤ e) : Near q C B d A' ψ m (q * (3 * e)) s t := by
  intro δ hδ
  have hmf : m (Ioc s t) ≠ ⊤ := ne_top_of_le_ne_top hm (measure_mono fun u hu => ⟨h0.trans hu.1.le, hu.2.trans h2⟩)
  have hI := (wint_int (q := q) hψ hm).mono_set (show Ioc s t ⊆ Icc S T from fun u hu => ⟨h0.trans hu.1.le, hu.2.trans h2⟩)
  have hu1 : wint q ψ m s t ≤ Real.exp (q * (v + e)) * (m (Ioc s t)).toReal := by
    have := setIntegral_mono_on hI (integrableOn_const (C := Real.exp (q * (v + e))) hmf) measurableSet_Ioc fun u hu => by
      have := (abs_le.1 (hv u hu.1 hu.2)).2
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hq.le)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have hu2 : Real.exp (q * (v - e)) * (m (Ioc s t)).toReal ≤ wint q ψ m s t := by
    have := setIntegral_mono_on (integrableOn_const (C := Real.exp (q * (v - e))) hmf) hI measurableSet_Ioc fun u hu => by
      have := (abs_le.1 (hv u hu.1 hu.2)).1
      exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hq.le)
    rwa [setIntegral_const, smul_eq_mul, mul_comm] at this
  have hbf := (hb e he).subset (bad_mono (A := A) (A' := A') (ψ := ψ) (B := B) (d := d) h0 h2 e)
  obtain ⟨k, hkd⟩ : ∃ k : ℝ, k = ((bad B d A A' ψ s t e).ncard : ℝ) := ⟨_, rfl⟩
  have hk : Tendsto (fun ε : ℝ => ε ^ q / (2 * C) * k) (𝓝[>] 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ => ε ^ q / (2 * C) * k) (𝓝 0) (𝓝 ((0 : ℝ) ^ q / (2 * C) * k)) :=
      ((Real.continuousAt_rpow_const 0 q (Or.inr hq.le)).tendsto.div_const _).mul_const _
    rw [Real.zero_rpow hq.ne', zero_div, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have t1 := (ncnt_scale hl h0 h1 h2 (v + 2 * e)).eventually (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hδ)))
  have t2 := (ncnt_scale hl h0 h1 h2 (v - 2 * e)).eventually (lt_mem_nhds (sub_lt_self _ (half_pos hδ)))
  have t3 := hk.eventually (gt_mem_nhds (half_pos hδ))
  filter_upwards [t1, t2, t3, self_mem_nhdsWithin] with ε a1 a2 a3 hε
  have hε' : (0 : ℝ) < ε := hε
  have hw : 0 ≤ ε ^ q / (2 * C) := by positivity
  obtain ⟨c1, c2⟩ := sel_change (B := B) (d := d) (A := A) (A' := A') hv ε
  have f1 : ∀ x, (sel B d A s t (ε / Real.exp x)).Finite := fun x => (hf _ (by positivity)).subset (sel_mono h0 h2 _)
  have f2 : (sel B d A' s t ε).Finite := ((f1 _).union hbf).subset c1
  have n1 : ((sel B d A' s t ε).ncard : ℝ) ≤ ((sel B d A s t (ε / Real.exp (v + 2 * e))).ncard : ℝ) + k := by
    rw [hkd]; exact_mod_cast (ncard_le_ncard c1 ((f1 _).union hbf)).trans (ncard_union_le _ _)
  have n2 : ((sel B d A s t (ε / Real.exp (v - 2 * e))).ncard : ℝ) ≤ ((sel B d A' s t ε).ncard : ℝ) + k := by
    rw [hkd]; exact_mod_cast (ncard_le_ncard c2 (f2.union hbf)).trans (ncard_union_le _ _)
  have p1 := mul_le_mul_of_nonneg_left n1 hw
  have p2 := mul_le_mul_of_nonneg_left n2 hw
  rw [mul_add] at p1 p2
  have hM : 0 ≤ (m (Ioc s t)).toReal := ENNReal.toReal_nonneg
  have g1 : Real.exp (q * (v + 2 * e)) * (m (Ioc s t)).toReal ≤ Real.exp (q * (3 * e)) * wint q ψ m s t := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hu2 (Real.exp_pos _).le)
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  have g2 : Real.exp (-(q * (3 * e))) * wint q ψ m s t ≤ Real.exp (q * (v - 2 * e)) * (m (Ioc s t)).toReal := by
    refine le_trans (mul_le_mul_of_nonneg_left hu1 (Real.exp_pos _).le) (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]; ring_nf
  unfold ncnt
  constructor <;> linarith

/-- **The change of weights.** -/
theorem weights (hq : 0 < q) (hC : 0 < C) (hST : S ≤ T) (hf : ∀ ε : ℝ, 0 < ε → (sel B d A S T ε).Finite)
    (hl : ∀ s t, S ≤ s → s ≤ t → t ≤ T → Tendsto (ncnt q C B d A s t) (𝓝[>] 0) (𝓝 (m (Ioc s t)).toReal)) (hm : m (Icc S T) ≠ ⊤)
    (hψ : ContinuousOn ψ (Icc S T)) (hb : ∀ e : ℝ, 0 < e → (bad B d A A' ψ S T e).Finite) :
    (∀ ε : ℝ, 0 < ε → (sel B d A' S T ε).Finite) ∧ Tendsto (ncnt q C B d A' S T) (𝓝[>] 0) (𝓝 (wint q ψ m S T)) := by
  have hf' : ∀ ε : ℝ, 0 < ε → (sel B d A' S T ε).Finite := fun ε hε => sel_finite hf hψ hb hε
  refine ⟨hf', ?_⟩
  have all : ∀ e : ℝ, 0 < e → Near q C B d A' ψ m (q * (3 * e)) S T := by
    intro e he
    obtain ⟨h, hh, hu⟩ := Metric.uniformContinuousOn_iff_le.1 (isCompact_Icc.uniformContinuousOn_of_continuous hψ) e he
    have hs : ∀ s t, S ≤ s → s ≤ t → t ≤ T → t ≤ s + h.toNNReal → Near q C B d A' ψ m (q * (3 * e)) s t := fun s t h0 h1 h2 h3 =>
      near_short hq hC hf hl hm hψ hb he h0 h1 h2 (v := ψ t) fun u h4 h5 => by
        have h6 : (t : ℝ) ≤ s + h := by
          have := NNReal.coe_le_coe.2 h3
          rwa [NNReal.coe_add, Real.coe_toNNReal _ hh.le] at this
        refine hu u ⟨h0.trans h4.le, h5.trans h2⟩ t ⟨h0.trans h1, h2⟩ ?_
        have h7 : (u : ℝ) ≤ t := h5
        have h8 : (s : ℝ) < u := h4
        rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have ind : ∀ (n : ℕ) (t : ℝ≥0), S ≤ t → t ≤ T → t ≤ S + n * h.toNNReal → Near q C B d A' ψ m (q * (3 * e)) S t := by
      intro n
      induction n with
      | zero => exact fun t h1 h2 h3 => hs S t le_rfl h1 h2 (h3.trans (by simp))
      | succ n ih =>
        intro t h1 h2 h3
        rcases le_total t (S + n * h.toNNReal) with h4 | h4
        · exact ih t h1 h2 h4
        have h5 : S ≤ S + n * h.toNNReal := le_self_add
        refine Near.add hψ hm hf' le_rfl h5 h4 h2 (ih _ h5 (h4.trans h2) le_rfl) (hs _ _ h5 h4 h2 (h3.trans (le_of_eq ?_)))
        push_cast; ring
    obtain ⟨n, hn⟩ := exists_nat_ge ((T : ℝ) / h)
    refine ind n T hST le_rfl ?_
    rw [← NNReal.coe_le_coe]
    push_cast
    rw [Real.coe_toNNReal _ hh.le]
    rw [div_le_iff₀ hh] at hn
    linarith [S.coe_nonneg]
  have hI0 : 0 ≤ wint q ψ m S T := setIntegral_nonneg measurableSet_Ioc fun _ _ => (Real.exp_pos _).le
  rw [Metric.tendsto_nhds]
  intro δ hδ
  set I := wint q ψ m S T
  have hc : Tendsto (fun e : ℝ => Real.exp (q * (3 * e)) * I) (𝓝[>] 0) (𝓝 I) := by
    have : Continuous fun e : ℝ => Real.exp (q * (3 * e)) * I := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, Real.exp_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hc' : Tendsto (fun e : ℝ => Real.exp (-(q * (3 * e))) * I) (𝓝[>] 0) (𝓝 I) := by
    have : Continuous fun e : ℝ => Real.exp (-(q * (3 * e))) * I := by fun_prop
    have := this.tendsto 0
    simp only [mul_zero, neg_zero, Real.exp_zero, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨e, he1, he2, he⟩ := ((hc.eventually (gt_mem_nhds (lt_add_of_pos_right I (half_pos hδ)))).and
    ((hc'.eventually (lt_mem_nhds (sub_lt_self I (half_pos hδ)))).and self_mem_nhdsWithin)).exists
  filter_upwards [all e he _ (half_pos hδ)] with ε hε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hε.1, hε.2]

end MoT.N30
