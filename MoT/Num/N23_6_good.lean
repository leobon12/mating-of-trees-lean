import MoT.Num.N23_6_fwd
import IGBlueprint.Lib.N1_1LiftMeas

/-! # 23.6: a countable form of `ContactsForwardNull`

`ContactsForwardNull` quantifies over masses on the pieces of a curve. `Good` says the same with countably many rational
times: if the run is finite and injective on `[s1,s2]` and the rational subarcs carry additive contents which are uniformly
small on short arcs, then finitely many rational intervals off the contacts with `[t',t'']` carry almost all of the content.
`Good` is a measurable event on curves and is equivalent to `ContactsForwardNull`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Rays

/-- A continuous path with its own clock. A `Curve` has a canonical clock (`Curve.run`), which is not the clock of a ray. -/
structure Run where
  run : ℝ → Sph
  continuous : Continuous run

/-- The points of `ℂ` which the path visits between the times `s` and `t`. -/
def Run.arc (A : Run) (s t : ℝ) : Set ℂ := pt ⁻¹' (A.run '' Icc s t)

/-- The point of `ℂ` at the time `t`. -/
def Run.pnt (A : Run) (t : ℝ) : ℂ := value (A.run t)

/-- A curve with its canonical clock. -/
def ofCurve (A : Curve) : Run := ⟨A.run, continuous_run A⟩

instance : Coe Curve Run := ⟨ofCurve⟩

/-- `ContactsForwardNull` for a path with any clock. -/
def RunNull (d : ℝ) (A : Run) : Prop :=
  ∀ x y : ℝ, 0 < x → x ≤ y → y < 1 → InjOn A.pnt (Icc x y) → (∀ u ∈ Icc x y, A.run u = pt (A.pnt u)) →
    ∀ μ : Measure ℝ, (∀ t, μ {t} = 0) → μ (Icc x y) ≠ ∞ →
      (∀ s t, x ≤ s → s ≤ t → t ≤ y → HasContent d (A.arc s t) (μ (Icc s t))) →
      ∀ J : Set ℝ, IsCompact J → J ⊆ Ioo y 1 → μ {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' J} = 0

theorem contactsForwardNull_iff {d : ℝ} {A : Curve} : ContactsForwardNull d A ↔ RunNull d (ofCurve A) := Iff.rfl

/-- The normalised area of the `ε`-neighbourhood of the arc of `A` between `s` and `t`. -/
def area (d : ℝ) (A : Run) (s t ε : ℝ) : ℝ≥0∞ :=
  volume (Metric.cthickening ε (A.arc s t)) * ENNReal.ofReal (ε ^ (d - 2))

/-- Positive rationals tending to `0`. -/
def rfil : Filter ℚ := comap (fun q : ℚ => (q : ℝ)) (𝓝[>] 0)

/-- The lower content of a rational arc, along rational radii. -/
def cont (d : ℝ) (A : Run) (s t : ℚ) : ℝ≥0∞ := liminf (fun q : ℚ => area d A s t q) rfil

theorem rfil_basis : rfil.HasBasis (fun r : ℝ => 0 < r) (fun r => (fun q : ℚ => (q : ℝ)) ⁻¹' Ioo 0 r) :=
  (nhdsGT_basis (0 : ℝ)).comap _

instance : rfil.NeBot := by
  refine rfil_basis.neBot_iff.2 fun {r} hr => ?_
  obtain ⟨q, h1, h2⟩ := exists_rat_btwn hr
  exact ⟨q, h1, h2⟩

theorem tendsto_rat : Tendsto (fun q : ℚ => (q : ℝ)) rfil (𝓝[>] 0) := tendsto_comap

/-- Rational radii are enough, since the neighbourhoods grow with the radius. -/
theorem tendsto_area_of_rat {d : ℝ} (hd : d ≤ 2) {A : Run} {s t : ℝ} {c : ℝ≥0∞}
    (h : Tendsto (fun q : ℚ => area d A s t q) rfil (𝓝 c)) : Tendsto (area d A s t) (𝓝[>] 0) (𝓝 c) := by
  set e : ℝ := d - 2 with he
  have he0 : e ≤ 0 := by linarith
  have hθ : ∀ (p : ℝ) (b' : ℝ≥0∞), b' ≠ ∞ → Tendsto (fun θ : ℝ => b' * ENNReal.ofReal (θ ^ p)) (𝓝[<] 1) (𝓝 b') := by
    intro p b' hb'
    have h1 : Tendsto (fun θ : ℝ => θ ^ p) (𝓝[<] 1) (𝓝 1) := by
      have := (Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto
      rw [Real.one_rpow] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h2 := ENNReal.Tendsto.const_mul (ENNReal.tendsto_ofReal h1) (Or.inr hb')
    simpa using h2
  have hθ01 : ∀ᶠ θ : ℝ in 𝓝[<] 1, θ ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
  -- comparison of two radii
  have hmul : ∀ ε q : ℝ, 0 < ε → 0 < q →
      ENNReal.ofReal (ε ^ e) = ENNReal.ofReal (q ^ e) * ENNReal.ofReal ((ε / q) ^ e) := by
    intro ε q hε hq
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hq.le _), ← Real.mul_rpow hq.le (div_pos hε hq).le,
      mul_div_cancel₀ _ hq.ne']
  refine tendsto_order.2 ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨b', hb1, hb2⟩ := exists_between hb
    obtain ⟨r, hr, hsub⟩ := rfil_basis.eventually_iff.1 (h.eventually_const_lt hb2)
    obtain ⟨θ, hθb, hθ1⟩ := ((hθ (-e) b' (ne_top_of_lt hb2)).eventually_const_lt hb1 |>.and hθ01).exists
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (mul_lt_of_lt_one_left hε.1 hθ1.2)
    have hq : (0 : ℝ) < q := (mul_pos hθ1.1 hε.1).trans h1
    have h3 : b' < area d A s t q := hsub ⟨hq, h2.trans hε.2⟩
    have h4 : θ ^ (-e) ≤ (ε / q) ^ e := by
      rw [Real.rpow_neg hθ1.1.le, ← Real.inv_rpow hθ1.1.le]
      refine Real.rpow_le_rpow_of_nonpos (div_pos hε.1 hq) ?_ he0
      rw [div_le_iff₀ hq, inv_mul_eq_div, le_div_iff₀ hθ1.1]
      linarith [h1]
    refine hθb.trans_le ?_
    refine (mul_le_mul' h3.le (ENNReal.ofReal_le_ofReal h4)).trans ?_
    unfold area
    rw [← he, hmul ε q hε.1 hq, mul_assoc]
    exact mul_le_mul' (measure_mono (Metric.cthickening_mono h2.le _)) le_rfl
  · obtain ⟨b', hb1, hb2⟩ := exists_between hb
    obtain ⟨r, hr, hsub⟩ := rfil_basis.eventually_iff.1 (h.eventually_lt_const hb1)
    obtain ⟨θ, hθb, hθ1⟩ := ((hθ e b' (ne_top_of_lt hb2)).eventually_lt_const hb2 |>.and hθ01).exists
    filter_upwards [Ioo_mem_nhdsGT (mul_pos hθ1.1 hr)] with ε hε
    have hεθ : ε < ε / θ := by
      rw [lt_div_iff₀ hθ1.1]; exact mul_lt_of_lt_one_right hε.1 hθ1.2
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn hεθ
    have hq : (0 : ℝ) < q := hε.1.trans h1
    have hqr : (q : ℝ) < r := by
      refine h2.trans ?_
      rw [div_lt_iff₀ hθ1.1, mul_comm]; exact hε.2
    have h3 : area d A s t q < b' := hsub ⟨hq, hqr⟩
    have h4 : (ε / q) ^ e ≤ θ ^ e := by
      refine Real.rpow_le_rpow_of_nonpos hθ1.1 ?_ he0
      rw [le_div_iff₀ hq]
      rw [lt_div_iff₀ hθ1.1] at h2
      linarith
    refine lt_of_le_of_lt ?_ hθb
    refine le_trans ?_ (mul_le_mul' h3.le (ENNReal.ofReal_le_ofReal h4))
    unfold area
    rw [← he, hmul ε q hε.1 hq, ← mul_assoc]
    exact mul_le_mul' (mul_le_mul' (measure_mono (Metric.cthickening_mono h1.le _)) le_rfl) le_rfl

theorem hasContent_iff_rat {d : ℝ} (hd : d ≤ 2) {A : Run} {s t : ℝ} {c : ℝ≥0∞} :
    HasContent d (A.arc s t) c ↔ Tendsto (fun q : ℚ => area d A s t q) rfil (𝓝 c) :=
  ⟨fun h => h.comp tendsto_rat, tendsto_area_of_rat hd⟩

theorem cont_eq {d : ℝ} (hd : d ≤ 2) {A : Run} {s t : ℚ} {c : ℝ≥0∞} (h : HasContent d (A.arc s t) c) :
    cont d A s t = c :=
  ((hasContent_iff_rat hd).1 h).liminf_eq

theorem hasContent_cont_iff {d : ℝ} (hd : d ≤ 2) {A : Run} {s t : ℚ} :
    HasContent d (A.arc s t) (cont d A s t) ↔ limsup (fun q : ℚ => area d A s t q) rfil ≤ cont d A s t := by
  rw [hasContent_iff_rat hd]
  exact ⟨fun h => h.limsup_eq.le, fun h => tendsto_of_le_liminf_of_limsup_le le_rfl h⟩

/-! ### The countable statement -/

/-- The piece `[s1,s2]` is finite, simple, and its rational subarcs carry additive contents, uniformly small on short arcs. -/
structure Cond (d : ℝ) (A : Run) (s1 s2 : ℚ) : Prop where
  fin : ∀ u ∈ Icc (s1 : ℝ) s2, A.run u ≠ OnePoint.infty
  inj : InjOn A.run (Icc (s1 : ℝ) s2)
  has : ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → HasContent d (A.arc s t) (cont d A s t)
  ne_top : ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → cont d A s t ≠ ∞
  add : ∀ s t u : ℚ, s1 ≤ s → s ≤ t → t ≤ u → u ≤ s2 → cont d A s t + cont d A t u = cont d A s u
  small : ∀ δ : ℚ, 0 < δ → ∃ η : ℚ, 0 < η ∧
    ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → t - s ≤ η → cont d A s t ≤ ENNReal.ofReal δ

/-- Finitely many rational intervals off the contacts with `[t',t'']` carry almost all of the content of `[s1,s2]`. -/
def Cut (d : ℝ) (A : Run) (s1 s2 t' t'' : ℚ) : Prop :=
  ∀ δ : ℚ, 0 < δ → ∃ (n : ℕ) (p q : Fin n → ℚ),
    (∀ r, s1 < p r ∧ p r ≤ q r ∧ q r < s2 ∧
      Disjoint (A.run '' Icc (p r : ℝ) (q r)) (A.run '' Icc (t' : ℝ) t'')) ∧
    Pairwise (fun r r' => Disjoint (Icc (p r : ℝ) (q r)) (Icc (p r' : ℝ) (q r'))) ∧
    cont d A s1 s2 ≤ (∑ r, cont d A (p r) (q r)) + ENNReal.ofReal δ

/-- The countable form of `ContactsForwardNull`. -/
def Good (d : ℝ) (A : Run) : Prop :=
  ∀ s1 s2 t' t'' : ℚ, 0 < s1 → s1 < s2 → s2 < t' → t' < t'' → t'' < 1 → Cond d A s1 s2 → Cut d A s1 s2 t' t''

/-! ### `Good` gives `ContactsForwardNull` -/

/-- A finite measure without atoms is uniformly small on short intervals. -/
theorem exists_short_le (μ : Measure ℝ) (hμ : ∀ t, μ {t} = 0) {x y : ℝ} (hfin : μ (Icc x y) ≠ ∞) {δ : ℝ≥0∞}
    (hδ : δ ≠ 0) : ∃ η : ℝ, 0 < η ∧ ∀ s t : ℝ, x ≤ s → s ≤ t → t ≤ y → t - s ≤ η → μ (Icc s t) ≤ δ := by
  set ρ : Measure ℝ := μ.restrict (Icc x y) with hρ
  have : IsFiniteMeasure ρ := isFiniteMeasure_restrict.2 hfin
  have hz : ∀ z : ℝ, ∃ r : ℝ, 0 < r ∧ ρ (Icc (z - r) (z + r)) < δ := by
    intro z
    have hI : ⋂ n : ℕ, Icc (z - 1 / (n + 1)) (z + 1 / (n + 1)) = {z} := by
      refine Subset.antisymm (fun w hw => ?_) (singleton_subset_iff.2 (mem_iInter.2 fun n => ?_))
      · rw [mem_iInter] at hw
        by_contra hne
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.2 (sub_ne_zero.2 hne))
        have := abs_le.2 (show -(1 / ((n : ℝ) + 1)) ≤ w - z ∧ w - z ≤ 1 / ((n : ℝ) + 1) from
          ⟨by linarith [(hw n).1], by linarith [(hw n).2]⟩)
        linarith
      · have : (0 : ℝ) < 1 / (n + 1) := by positivity
        exact ⟨by linarith, by linarith⟩
    have ht := tendsto_measure_iInter_atTop (μ := ρ)
      (s := fun n : ℕ => Icc (z - 1 / (n + 1)) (z + 1 / (n + 1)))
      (fun n => measurableSet_Icc.nullMeasurableSet)
      (fun n m hnm => by
        have : (1 : ℝ) / (m + 1) ≤ 1 / (n + 1) := Nat.one_div_le_one_div hnm
        exact Icc_subset_Icc (by linarith) (by linarith))
      ⟨0, measure_ne_top _ _⟩
    rw [hI, le_antisymm ((Measure.restrict_apply_le _ _).trans (hμ z).le) zero_le'] at ht
    obtain ⟨n, hn⟩ := (ht.eventually_lt_const (pos_iff_ne_zero.2 hδ)).exists
    exact ⟨1 / (n + 1), by positivity, hn⟩
  choose r hr0 hr using hz
  obtain ⟨η, hη, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_Icc (a := x) (b := y))
    (c := fun z : ℝ => Ioo (z - r z) (z + r z)) (fun _ => isOpen_Ioo)
    (fun z _ => mem_iUnion.2 ⟨z, by linarith [hr0 z], by linarith [hr0 z]⟩)
  refine ⟨η / 2, half_pos hη, fun s t hs hst ht hle => ?_⟩
  obtain ⟨z, hz⟩ := hleb s ⟨hs, hst.trans ht⟩
  have h1 : Icc s t ⊆ Icc (z - r z) (z + r z) := fun u hu => by
    refine Ioo_subset_Icc_self (hz ?_)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h2 : ρ (Icc s t) = μ (Icc s t) := Measure.restrict_eq_self μ (Icc_subset_Icc hs ht)
  rw [← h2]
  exact (measure_mono h1).trans (hr z).le

theorem measure_Icc_add (μ : Measure ℝ) (hμ : ∀ t, μ {t} = 0) {s t u : ℝ} (hst : s ≤ t) (htu : t ≤ u) :
    μ (Icc s t) + μ (Icc t u) = μ (Icc s u) := by
  have h2 : μ (Icc s t ∩ Icc t u) = 0 :=
    measure_mono_null (fun w hw => le_antisymm hw.1.2 hw.2.1) (hμ t)
  have := measure_union_add_inter (μ := μ) (Icc s t) (measurableSet_Icc (a := t) (b := u))
  rw [h2, add_zero, Icc_union_Icc_eq_Icc hst htu] at this
  exact this.symm

theorem Good.runNull {d : ℝ} (hd : d ≤ 2) {A : Run} (hA : Good d A) : RunNull d A := by
  intro x y hx hxy hy hinj hfin μ hμ hμf hc J hJ hJs
  rcases J.eq_empty_or_nonempty with rfl | hJne
  · simp
  have hJmin := hJs (hJ.sInf_mem hJne)
  have hJmax := hJs (hJ.sSup_mem hJne)
  obtain ⟨t', h1, h2⟩ := exists_rat_btwn hJmin.1
  obtain ⟨t'', h3, h4⟩ := exists_rat_btwn hJmax.2
  have hle : sInf J ≤ sSup J := csInf_le_csSup hJne hJ.bddBelow hJ.bddAbove
  have htt : t' < t'' := by exact_mod_cast h2.trans_le (hle.trans h3.le)
  have hJsub : J ⊆ Icc (t' : ℝ) t'' := fun v hv =>
    ⟨h2.le.trans (csInf_le hJ.bddBelow hv), (le_csSup hJ.bddAbove hv).trans h3.le⟩
  set E : Set ℝ := {u | u ∈ Icc x y ∧ A.run u ∈ A.run '' J} with hE
  have hmain : ∀ s1 s2 : ℚ, x < s1 → s1 < s2 → (s2 : ℝ) < y → μ (E ∩ Icc (s1 : ℝ) s2) = 0 := by
    intro s1 s2 hs1 hs12 hs2
    have hs12' : (s1 : ℝ) < s2 := by exact_mod_cast hs12
    have hsub : Icc (s1 : ℝ) s2 ⊆ Icc x y := Icc_subset_Icc hs1.le hs2.le
    have hsubr : ∀ s t : ℚ, s1 ≤ s → t ≤ s2 → Icc (s : ℝ) t ⊆ Icc (s1 : ℝ) s2 := fun s t h h' =>
      Icc_subset_Icc (by exact_mod_cast h) (by exact_mod_cast h')
    have hcont : ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → HasContent d (A.arc s t) (μ (Icc (s : ℝ) t)) :=
      fun s t h h' h'' => by
        have h1 := hsubr s t h h''
        have h2 : (s : ℝ) ≤ t := by exact_mod_cast h'
        exact hc _ _ (hsub (h1 (left_mem_Icc.2 h2))).1 h2 (hsub (h1 (right_mem_Icc.2 h2))).2
    have heq : ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → cont d A s t = μ (Icc (s : ℝ) t) :=
      fun s t h h' h'' => cont_eq hd (hcont s t h h' h'')
    have hmf : ∀ s t : ℚ, s1 ≤ s → t ≤ s2 → μ (Icc (s : ℝ) t) ≠ ∞ := fun s t h h' =>
      ne_top_of_le_ne_top hμf (measure_mono ((hsubr s t h h').trans hsub))
    have hC : Cond d A s1 s2 := by
      refine ⟨fun u hu => ?_, fun u hu v hv huv => ?_, fun s t h h' h'' => ?_, fun s t h h' h'' => ?_,
        fun s t u h h' h'' h''' => ?_, fun δ hδ => ?_⟩
      · rw [hfin u (hsub hu)]; exact OnePoint.coe_ne_infty _
      · exact hinj (hsub hu) (hsub hv) (congrArg value huv)
      · rw [heq s t h h' h'']; exact hcont s t h h' h''
      · rw [heq s t h h' h'']; exact hmf s t h h''
      · rw [heq s t h h' (h''.trans h'''), heq t u (h.trans h') h'' h''', heq s u h (h'.trans h'') h''']
        exact measure_Icc_add μ hμ (by exact_mod_cast h') (by exact_mod_cast h'')
      · obtain ⟨η, hη, hsm⟩ := exists_short_le μ hμ (hmf s1 s2 le_rfl le_rfl) (δ := ENNReal.ofReal δ)
          (ENNReal.ofReal_pos.2 (by exact_mod_cast hδ)).ne'
        obtain ⟨η', h1, h2⟩ := exists_rat_btwn hη
        refine ⟨η', by exact_mod_cast h1, fun s t h h' h'' h''' => ?_⟩
        rw [heq s t h h' h'']
        refine hsm _ _ (by exact_mod_cast h) (by exact_mod_cast h') (by exact_mod_cast h'') ?_
        have : ((t : ℝ) - s) ≤ η' := by exact_mod_cast h'''
        linarith
    have hG := hA s1 s2 t' t'' (by exact_mod_cast hx.trans hs1) hs12 (by exact_mod_cast hs2.trans h1) htt
      (by exact_mod_cast h4) hC
    refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le'
    rw [zero_add]
    obtain ⟨δ, hδ0, hδε⟩ := exists_rat_btwn (show (0 : ℝ) < ε by exact_mod_cast hε)
    obtain ⟨n, p, q, hV, hVd, hsum⟩ := hG δ (by exact_mod_cast hδ0)
    set V : Set ℝ := ⋃ r, Icc (p r : ℝ) (q r) with hVV
    have hVm : MeasurableSet V := MeasurableSet.iUnion fun _ => measurableSet_Icc
    have hVsub : V ⊆ Icc (s1 : ℝ) s2 := iUnion_subset fun r => hsubr _ _ (hV r).1.le (hV r).2.2.1.le
    have hVμ : μ V = ∑ r, cont d A (p r) (q r) := by
      rw [hVV, measure_iUnion hVd fun _ => measurableSet_Icc, tsum_fintype]
      exact Finset.sum_congr rfl fun r _ => (heq _ _ (hV r).1.le (hV r).2.1 (hV r).2.2.1.le).symm
    have hEV : E ∩ Icc (s1 : ℝ) s2 ⊆ Icc (s1 : ℝ) s2 \ V := by
      rintro u ⟨⟨_, v, hv, huv⟩, hu⟩
      refine ⟨hu, fun huV => ?_⟩
      obtain ⟨r, hr⟩ := mem_iUnion.1 huV
      exact disjoint_left.1 (hV r).2.2.2 ⟨u, hr, rfl⟩ ⟨v, hJsub hv, huv⟩
    have hVfin : μ V ≠ ∞ := ne_top_of_le_ne_top (hmf s1 s2 le_rfl le_rfl) (measure_mono hVsub)
    refine (measure_mono hEV).trans ?_
    rw [measure_diff hVsub hVm.nullMeasurableSet hVfin, tsub_le_iff_left, hVμ]
    rw [heq s1 s2 le_rfl hs12.le le_rfl] at hsum
    refine hsum.trans (add_le_add le_rfl ?_)
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal hδε.le
  have hcover : E ⊆ (⋃ (s1 : ℚ) (s2 : ℚ) (_ : x < s1 ∧ s1 < s2 ∧ (s2 : ℝ) < y), E ∩ Icc (s1 : ℝ) s2) ∪ ({x} ∪ {y}) := by
    intro u hu
    rcases hu.1.1.lt_or_eq with h | h
    swap
    · exact Or.inr (Or.inl h.symm)
    rcases hu.1.2.lt_or_eq with h' | h'
    swap
    · exact Or.inr (Or.inr h')
    obtain ⟨s1, a1, a2⟩ := exists_rat_btwn h
    obtain ⟨s2, b1, b2⟩ := exists_rat_btwn h'
    exact Or.inl (mem_iUnion.2 ⟨s1, mem_iUnion.2 ⟨s2, mem_iUnion.2
      ⟨⟨a1, by exact_mod_cast a2.trans b1, b2⟩, hu, a2.le, b1.le⟩⟩⟩)
  refine measure_mono_null hcover (measure_union_null ?_ (measure_union_null (hμ _) (hμ _)))
  refine measure_iUnion_null fun s1 => measure_iUnion_null fun s2 => measure_iUnion_null fun h => ?_
  exact hmain s1 s2 h.1 h.2.1 h.2.2

/-! ### `Good` is a measurable event -/

section Meas

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.PathMeasurable.sph_borel

theorem exists_rat_tendsto {s t u : ℝ} (hu : u ∈ Icc s t) (hst : s ≤ t) :
    ∃ q : ℕ → ℚ, Tendsto (fun n => (projIcc s t hst (q n) : ℝ)) atTop (𝓝 u) := by
  have h : u ∈ closure (range ((↑) : ℚ → ℝ)) := Rat.denseRange_cast u
  obtain ⟨x, hx, hl⟩ := mem_closure_iff_seq_limit.1 h
  choose q hq using hx
  refine ⟨q, ?_⟩
  have := ((continuous_subtype_val.comp (continuous_projIcc (h := hst))).tendsto u).comp hl
  simp only [Function.comp_def, projIcc_of_mem hst hu] at this
  simpa only [hq] using this

theorem infEDist_arc (A : Run) {s t : ℝ} (hst : s ≤ t) (z : ℂ) :
    Metric.infEDist z (A.arc s t) = ⨅ q : ℚ, if A.run (projIcc s t hst q) = OnePoint.infty then ⊤
      else edist z (value (A.run (projIcc s t hst q))) := by
  refine le_antisymm (le_iInf fun q => ?_) (Metric.le_infEDist.2 fun w hw => ?_)
  · split_ifs with h
    · exact le_top
    · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 h
      refine Metric.infEDist_le_edist_of_mem ?_
      rw [← hw]
      exact ⟨_, (projIcc s t hst q).2, hw.symm⟩
  · obtain ⟨u, hu, huw⟩ := hw
    obtain ⟨q, hq⟩ := exists_rat_tendsto hu hst
    have hrun : Tendsto (fun n => A.run (projIcc s t hst (q n))) atTop (𝓝 (pt w)) := by
      rw [← huw]
      exact ((A.continuous).tendsto u).comp hq
    have hval : Tendsto (fun n => edist z (value (A.run (projIcc s t hst (q n))))) atTop (𝓝 (edist z w)) :=
      tendsto_const_nhds.edist ((IGBlueprint.Lib.N1_1.continuousAt_value w).tendsto.comp hrun)
    have hne : ∀ᶠ n in atTop, A.run (projIcc s t hst (q n)) ≠ OnePoint.infty :=
      hrun.eventually (isOpen_ne.mem_nhds (OnePoint.coe_ne_infty w))
    refine ge_of_tendsto hval (hne.mono fun n hn => ?_)
    refine iInf_le_of_le (q n) ?_
    rw [if_neg hn]

theorem measurable_area (d : ℝ) (s t ε : ℝ) : Measurable fun A : Curve => area d A s t ε := by
  refine Measurable.mul_const ?_ _
  by_cases hst : s ≤ t
  swap
  · have : ∀ A : Curve, (ofCurve A).arc s t = ∅ := fun A => by simp [Run.arc, Icc_eq_empty hst]
    simp only [this]
    exact measurable_const
  have hg : Measurable fun p : Curve × ℂ => Metric.infEDist p.2 ((ofCurve p.1).arc s t) := by
    simp only [infEDist_arc _ hst]
    refine Measurable.iInf fun q => ?_
    have hr : Measurable fun p : Curve × ℂ => p.1.run (projIcc s t hst q) :=
      (IGBlueprint.Lib.N1_1.measurable_run _).comp measurable_fst
    exact Measurable.ite (hr (measurableSet_singleton _)) measurable_const
      (measurable_snd.edist (IGBlueprint.Lib.N1_1.measurable_value.comp hr))
  exact measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) (measurableSet_le hg measurable_const)

theorem rfil_basis_nat :
    rfil.HasBasis (fun _ : ℕ => True) (fun n => (fun q : ℚ => (q : ℝ)) ⁻¹' Ioo (0 : ℝ) (1 / (n + 1))) := by
  refine rfil_basis.to_hasBasis (fun r hr => ?_) (fun n _ => ⟨1 / (n + 1), by positivity, Subset.rfl⟩)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hr
  exact ⟨n, trivial, preimage_mono (Ioo_subset_Ioo_right hn.le)⟩

theorem measurable_cont (d : ℝ) (s t : ℚ) : Measurable fun A : Curve => cont d A s t := by
  have h : ∀ A : Curve, cont d A s t =
      ⨆ n : ℕ, ⨅ q : ℚ, ⨅ _ : (q : ℝ) ∈ Ioo (0 : ℝ) (1 / (n + 1)), area d A s t q := by
    intro A
    unfold cont
    rw [rfil_basis_nat.liminf_eq_iSup_iInf]
    simp [mem_preimage]
  simp only [h]
  exact Measurable.iSup fun n => Measurable.iInf fun q => Measurable.iInf fun _ => measurable_area d _ _ _

theorem measurableSet_hasContent {d : ℝ} (hd : d ≤ 2) (s t : ℚ) :
    Measurable fun A : Curve => HasContent d ((ofCurve A).arc s t) (cont d A s t) := by
  simp only [hasContent_cont_iff hd]
  refine measurableSet_setOfPred.1 (measurableSet_le ?_ (measurable_cont d s t))
  exact Measurable.limsup' (fun q : ℚ => measurable_area d s t q)
    ⟨rfil_basis_nat, Set.to_countable _⟩ (fun _ => Set.to_countable _)

/-- A positive minimum on a compact set is read on a dense sequence. -/
theorem forall_pos_iff_dense {X : Type*} [TopologicalSpace X] [CompactSpace X] {D : ℕ → X} (hD : DenseRange D)
    {f : X → ℝ} (hf : Continuous f) : (∀ x, 0 < f x) ↔ ∃ n : ℕ, ∀ i, 1 / ((n : ℝ) + 1) ≤ f (D i) := by
  constructor
  · intro h
    cases isEmpty_or_nonempty X
    · exact ⟨0, fun i => isEmptyElim (D i)⟩
    obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty hf.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (h x)
    exact ⟨n, fun i => hn.le.trans (hx (mem_univ (D i)))⟩
  · rintro ⟨n, h⟩ x
    have h1 : ∀ x, 1 / ((n : ℝ) + 1) ≤ f x := fun x =>
      hD.induction_on x (isClosed_le continuous_const hf) h
    exact lt_of_lt_of_le (by positivity) (h1 x)

theorem measurable_run_ne_infty (a b : ℝ) :
    Measurable fun A : Curve => ∀ u ∈ Icc a b, A.run u ≠ OnePoint.infty := by
  by_cases hab : a ≤ b
  swap
  · have h : (fun A : Curve => ∀ u ∈ Icc a b, A.run u ≠ OnePoint.infty) = fun _ => True :=
      funext fun A => eq_true fun u hu => absurd (hu.1.trans hu.2) hab
    rw [h]
    exact measurable_const
  have : Nonempty (Icc a b) := ⟨⟨a, le_rfl, hab⟩⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (Icc a b)
  have h : ∀ A : Curve, (∀ u ∈ Icc a b, A.run u ≠ OnePoint.infty) ↔
      ∃ n : ℕ, ∀ i, 1 / ((n : ℝ) + 1) ≤ dist (A.run (D i)) OnePoint.infty := by
    intro A
    rw [← forall_pos_iff_dense hD (f := fun u : Icc a b => dist (A.run u) OnePoint.infty)
      (((continuous_run A).comp continuous_subtype_val).dist continuous_const)]
    simp only [dist_pos, Subtype.forall]
  simp only [h]
  refine Measurable.exists fun n => Measurable.forall fun i => ?_
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
    ((IGBlueprint.Lib.N1_1.measurable_run _).dist measurable_const))

theorem measurable_run_disjoint (a b c e : ℝ) :
    Measurable fun A : Curve => Disjoint (A.run '' Icc a b) (A.run '' Icc c e) := by
  by_cases h : a ≤ b ∧ c ≤ e
  swap
  · have : ∀ A : Curve, Disjoint (A.run '' Icc a b) (A.run '' Icc c e) := fun A => by
      rcases not_and_or.1 h with h | h <;> simp [Icc_eq_empty h]
    simp only [this]
    exact measurable_const
  have : Nonempty (Icc a b × Icc c e) := ⟨(⟨a, le_rfl, h.1⟩, ⟨c, le_rfl, h.2⟩)⟩
  obtain ⟨D, hD⟩ := TopologicalSpace.exists_dense_seq (Icc a b × Icc c e)
  have h' : ∀ A : Curve, Disjoint (A.run '' Icc a b) (A.run '' Icc c e) ↔
      ∃ n : ℕ, ∀ i, 1 / ((n : ℝ) + 1) ≤ dist (A.run (D i).1) (A.run (D i).2) := by
    intro A
    rw [← forall_pos_iff_dense hD (f := fun w : Icc a b × Icc c e => dist (A.run w.1) (A.run w.2))
      ((((continuous_run A).comp continuous_subtype_val).comp continuous_fst).dist
        (((continuous_run A).comp continuous_subtype_val).comp continuous_snd))]
    simp only [dist_pos, Prod.forall, Subtype.forall, disjoint_left, mem_image]
    constructor
    · intro H u hu v hv huv
      exact H ⟨u, hu, rfl⟩ ⟨v, hv, huv.symm⟩
    · rintro H w ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
      exact H u hu v hv hvu.symm
  simp only [h']
  refine Measurable.exists fun n => Measurable.forall fun i => ?_
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
    ((IGBlueprint.Lib.N1_1.measurable_run _).dist (IGBlueprint.Lib.N1_1.measurable_run _)))

theorem injOn_run_iff (A : Curve) (a b : ℝ) : InjOn A.run (Icc a b) ↔
    ∀ p q : ℚ, a ≤ p → p < q → (q : ℝ) ≤ b → Disjoint (A.run '' Icc a p) (A.run '' Icc (q : ℝ) b) := by
  constructor
  · intro h p q hp hpq hq
    have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
    refine disjoint_left.2 ?_
    rintro w ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    have := h ⟨(hp.trans hpq'.le).trans hv.1, hv.2⟩ ⟨hu.1, hu.2.trans (hpq'.le.trans hq)⟩ hvu
    linarith [hu.2, hv.1]
  · intro h u hu v hv huv
    by_contra hne
    wlog hlt : u < v generalizing u v
    · exact this hv hu huv.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
    obtain ⟨p, h1, h2⟩ := exists_rat_btwn hlt
    obtain ⟨q, h3, h4⟩ := exists_rat_btwn h2
    refine disjoint_left.1 (h p q (hu.1.trans h1.le) (by exact_mod_cast h3) (h4.le.trans hv.2))
      ⟨u, ⟨hu.1, h1.le⟩, rfl⟩ ⟨v, ⟨h4.le, hv.2⟩, huv.symm⟩

theorem measurable_cond {d : ℝ} (hd : d ≤ 2) (s1 s2 : ℚ) : Measurable fun A : Curve => Cond d A s1 s2 := by
  have h : ∀ A : Curve, Cond d A s1 s2 ↔
      (∀ u ∈ Icc (s1 : ℝ) s2, A.run u ≠ OnePoint.infty) ∧
      (∀ p q : ℚ, (s1 : ℝ) ≤ p → p < q → (q : ℝ) ≤ s2 →
        Disjoint (A.run '' Icc (s1 : ℝ) p) (A.run '' Icc (q : ℝ) s2)) ∧
      (∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → HasContent d (arc A s t) (cont d A s t)) ∧
      (∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → cont d A s t ≠ ∞) ∧
      (∀ s t u : ℚ, s1 ≤ s → s ≤ t → t ≤ u → u ≤ s2 → cont d A s t + cont d A t u = cont d A s u) ∧
      (∀ δ : ℚ, 0 < δ → ∃ η : ℚ, 0 < η ∧
        ∀ s t : ℚ, s1 ≤ s → s ≤ t → t ≤ s2 → t - s ≤ η → cont d A s t ≤ ENNReal.ofReal δ) := by
    intro A
    rw [← injOn_run_iff]
    exact ⟨fun h => ⟨h.fin, h.inj, h.has, h.ne_top, h.add, h.small⟩,
      fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩⟩
  simp only [h]
  refine (measurable_run_ne_infty _ _).and (Measurable.and ?_ (Measurable.and ?_ (Measurable.and ?_
    (Measurable.and ?_ ?_))))
  · refine Measurable.forall fun p => Measurable.forall fun q => ?_
    refine measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_run_disjoint _ _ _ _)))
  · refine Measurable.forall fun s => Measurable.forall fun t => ?_
    exact measurable_const.imp (measurable_const.imp (measurable_const.imp (measurableSet_hasContent hd s t)))
  · refine Measurable.forall fun s => Measurable.forall fun t => ?_
    refine measurable_const.imp (measurable_const.imp (measurable_const.imp ?_))
    exact measurableSet_setOfPred.1 ((measurable_cont d s t) (measurableSet_singleton ∞)).compl
  · refine Measurable.forall fun s => Measurable.forall fun t => Measurable.forall fun u => ?_
    refine measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp ?_)))
    exact measurableSet_setOfPred.1 (measurableSet_eq_fun ((measurable_cont d s t).add (measurable_cont d t u))
      (measurable_cont d s u))
  · refine Measurable.forall fun δ => measurable_const.imp ?_
    refine Measurable.exists fun η => measurable_const.and ?_
    refine Measurable.forall fun s => Measurable.forall fun t => ?_
    refine measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp ?_)))
    exact measurableSet_setOfPred.1 (measurableSet_le (measurable_cont d s t) measurable_const)

theorem measurable_cut (d : ℝ) (s1 s2 t' t'' : ℚ) : Measurable fun A : Curve => Cut d A s1 s2 t' t'' := by
  unfold Cut
  refine Measurable.forall fun δ => measurable_const.imp ?_
  refine Measurable.exists fun n => Measurable.exists fun p => Measurable.exists fun q => ?_
  refine Measurable.and ?_ (measurable_const.and ?_)
  · refine Measurable.forall fun r => ?_
    exact measurable_const.and (measurable_const.and (measurable_const.and (measurable_run_disjoint _ _ _ _)))
  · exact measurableSet_setOfPred.1 (measurableSet_le (measurable_cont d s1 s2)
      ((Finset.measurable_sum _ fun r _ => measurable_cont d _ _).add measurable_const))

theorem measurableSet_good {d : ℝ} (hd : d ≤ 2) : MeasurableSet {A : Curve | Good d A} := by
  refine measurableSet_setOfPred.2 ?_
  unfold Good
  refine Measurable.forall fun s1 => Measurable.forall fun s2 => Measurable.forall fun t' =>
    Measurable.forall fun t'' => ?_
  exact measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp
    (measurable_const.imp ((measurable_cond hd s1 s2).imp (measurable_cut d s1 s2 t' t''))))))

end Meas

end MoT.N23.Rays
