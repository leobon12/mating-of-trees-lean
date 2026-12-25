import MoT.Num.N23_C7Area

/-! # The measure on the times and the scaled areas of sets

For a time interval `[a,b]` inside `(0,1)` the scaled area of the part of `E` near the arc is, in the limit, at most the measure of the
times at which the path is in the closure of `E` (`Data.upper`) and at least the measure of the times at which it is in the interior
(`Data.lower`). If the path spends no time on the boundary, both are equal (`Data.boxMass`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.N23.Arcs

variable {d : ℝ} {T : Set ℂ} {g : ℝ → ℂ}

/-- `m` gives every compact arc its content, and points have no mass. -/
structure IsLen (d : ℝ) (g : ℝ → ℂ) (m : Measure ℝ) : Prop where
  supp : m (Ioo 0 1)ᶜ = 0
  arc : ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → m (Icc s t) = len d g s t
  single : ∀ t : ℝ, m {t} = 0

theorem exists_step {x : ℕ → ℝ} {t : ℝ} (h0 : x 0 ≤ t) : ∀ n : ℕ, t ≤ x (n + 1) →
    ∃ i < n + 1, t ∈ Icc (x i) (x (i + 1))
  | 0, h => ⟨0, by omega, h0, h⟩
  | n + 1, h => by
    by_cases h' : t ≤ x (n + 1)
    · obtain ⟨i, hi, hit⟩ := exists_step h0 n h'
      exact ⟨i, by omega, hit⟩
    · exact ⟨n + 1, by omega, (not_le.1 h').le, h⟩

namespace Data

variable {m : Measure ℝ} {a b : ℝ}

theorem isClosed_times (D : Data d T g) (ha : 0 < a) (hb : b < 1) {C : Set ℂ} (hC : IsClosed C) :
    IsClosed (Icc a b ∩ g ⁻¹' C) :=
  (D.cont.mono (Icc_sub ha hb)).preimage_isClosed_of_isClosed isClosed_Icc hC

theorem mass_ne_top (D : Data d T g) (hm : IsLen d g m) (ha : 0 < a) (hab : a ≤ b) (hb : b < 1) (B : Set ℝ) :
    m (Icc a b ∩ B) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_left)
  rw [hm.arc a b ha hab hb]
  exact D.len_ne_top ha hab hb

theorem upper_aux (D : Data d T g) (hm : IsLen d g m) (ha : 0 < a) (hab : a < b) (hb : b < 1) (E : Set ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    limsup (area d E (g '' Icc a b)) atTop ≤ m (Icc a b ∩ g ⁻¹' Metric.cthickening δ E) := by
  classical
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous (D.cont.mono (Icc_sub ha hb))
  obtain ⟨ε, hε, hosc⟩ := Metric.uniformContinuousOn_iff.1 huc (δ / 2) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ε)
  have hba : 0 < b - a := sub_pos.2 hab
  have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set h : ℝ := (b - a) / ((n : ℝ) + 1) with hh
  have h0 : 0 < h := by positivity
  have hhε : h < ε := by
    rw [hh, div_lt_iff₀ hN]
    have := (div_lt_iff₀ hε).1 hn
    nlinarith
  set x : ℕ → ℝ := fun i => a + i * h with hx
  have xmono : Monotone x := fun i j hij => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    simp only [hx]
    gcongr
  have x0 : x 0 = a := by simp [hx]
  have xN : x (n + 1) = b := by
    simp only [hx, hh]
    push_cast
    field_simp
    ring
  have xs : ∀ i, x (i + 1) = x i + h := fun i => by
    simp only [hx]
    push_cast
    ring
  have hsub : ∀ i ∈ Finset.range (n + 1), Icc (x i) (x (i + 1)) ⊆ Icc a b := by
    intro i hi
    have h1 := Finset.mem_range.1 hi
    exact Icc_subset_Icc (x0 ▸ xmono (Nat.zero_le i)) (xN ▸ xmono (by omega))
  have hxa : ∀ i, 0 < x i := fun i => ha.trans_le (x0 ▸ xmono (Nat.zero_le i))
  have hxb : ∀ i ∈ Finset.range (n + 1), x (i + 1) < 1 := fun i hi =>
    (xN ▸ xmono (by have := Finset.mem_range.1 hi; omega) : x (i + 1) ≤ b).trans_lt hb
  set F := (Finset.range (n + 1)).filter fun i => ∃ u ∈ Icc (x i) (x (i + 1)), ∃ w ∈ E, dist (g u) w ≤ δ / 2 with hF
  have hFr : ∀ i ∈ F, i ∈ Finset.range (n + 1) := fun i hi => (Finset.mem_filter.1 hi).1
  have hK := (D.arc_compact ha hb).isClosed
  have hKne : (g '' Icc a b).Nonempty := arc_ne hab.le
  have hlim : Tendsto (fun r => ∑ i ∈ F, area d univ (g '' Icc (x i) (x (i + 1))) r) atTop
      (𝓝 (∑ i ∈ F, len d g (x i) (x (i + 1)))) :=
    tendsto_finsetSum _ fun i hi => D.tendsto_len (hxa i) (xmono i.le_succ) (hxb i (hFr i hi))
  have hle : ∀ᶠ r in atTop, area d E (g '' Icc a b) r ≤ ∑ i ∈ F, area d univ (g '' Icc (x i) (x (i + 1))) r := by
    filter_upwards [ev_small (half_pos hδ)] with r hr
    refine area_le_sum F (fun _ => univ) _ ?_
    rintro z ⟨hzE, hz⟩
    obtain ⟨_, ⟨t, ht, rfl⟩, hzt⟩ := (mem_near hK hKne).1 hz
    obtain ⟨i, hi, hit⟩ := exists_step (x := x) (x0.le.trans ht.1) n (ht.2.trans xN.ge)
    refine mem_iUnion₂.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, t, hit, z, hzE, ?_⟩, mem_univ _, ?_⟩
    · rw [dist_comm]
      exact hzt.trans hr
    · exact (Metric.infDist_le_dist_of_mem (mem_image_of_mem g hit)).trans hzt
  refine (limsup_le_limsup hle).trans ?_
  rw [hlim.limsup_eq]
  have : NullSingletonClass m := ⟨hm.single⟩
  have hico : ∀ i ∈ F, len d g (x i) (x (i + 1)) = m (Ico (x i) (x (i + 1))) := fun i hi => by
    rw [← hm.arc _ _ (hxa i) (xmono i.le_succ) (hxb i (hFr i hi))]
    exact (measure_congr Ico_ae_eq_Icc).symm
  have hdis : (F : Set ℕ).PairwiseDisjoint fun i => Ico (x i) (x (i + 1)) :=
    (xmono.pairwise_disjoint_on_Ico_succ).set_pairwise _
  rw [Finset.sum_congr rfl hico, ← measure_biUnion_finset hdis fun _ _ => measurableSet_Ico]
  refine measure_mono (iUnion₂_subset fun i hi t ht => ?_)
  have hi' := hFr i hi
  have ht' : t ∈ Icc (x i) (x (i + 1)) := Ico_subset_Icc_self ht
  obtain ⟨-, u, hu, w, hw, huw⟩ := Finset.mem_filter.1 hi
  refine ⟨hsub i hi' ht', Metric.mem_cthickening_of_dist_le (g t) w δ E hw ?_⟩
  have h1 : dist (g t) (g u) < δ / 2 := by
    apply hosc t (hsub i hi' ht') u (hsub i hi' hu)
    rw [Real.dist_eq, abs_lt]
    have := xs i
    constructor <;> linarith [ht'.1, ht'.2, hu.1, hu.2]
  have := dist_triangle (g t) (g u) w
  linarith

/-- The scaled area is, in the limit, at most the measure of the times at which the path is in the closure. -/
theorem upper (D : Data d T g) (hm : IsLen d g m) (ha : 0 < a) (hab : a < b) (hb : b < 1) (E : Set ℂ) :
    limsup (area d E (g '' Icc a b)) atTop ≤ m (Icc a b ∩ g ⁻¹' closure E) := by
  have hanti : Antitone fun n : ℕ => Icc a b ∩ g ⁻¹' Metric.cthickening (1 / ((n : ℝ) + 1)) E := fun i j hij =>
    inter_subset_inter_right _ (preimage_mono (Metric.cthickening_mono (Nat.one_div_le_one_div hij) E))
  have hI : ⋂ n : ℕ, Icc a b ∩ g ⁻¹' Metric.cthickening (1 / ((n : ℝ) + 1)) E = Icc a b ∩ g ⁻¹' closure E := by
    ext t
    simp only [mem_iInter, mem_inter_iff, mem_preimage]
    constructor
    · intro h
      refine ⟨(h 0).1, ?_⟩
      rw [Metric.closure_eq_iInter_cthickening]
      refine mem_iInter₂.2 fun δ hδ => ?_
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
      exact Metric.cthickening_mono hn.le E (h n).2
    · intro h n
      exact ⟨h.1, Metric.closure_subset_cthickening _ E h.2⟩
  have hlim := tendsto_measure_iInter_atTop (μ := m)
    (fun n : ℕ => (D.isClosed_times ha hb (C := Metric.cthickening (1 / ((n : ℝ) + 1)) E)
      Metric.isClosed_cthickening).measurableSet.nullMeasurableSet) hanti ⟨0, D.mass_ne_top hm ha hab.le hb _⟩
  rw [hI] at hlim
  exact ge_of_tendsto' hlim fun n => D.upper_aux hm ha hab hb E (by positivity)

/-- The scaled area is, in the limit, at least the measure of the times at which the path is in the interior. -/
theorem lower (D : Data d T g) (hm : IsLen d g m) (ha : 0 < a) (hab : a < b) (hb : b < 1) (E : Set ℂ) :
    m (Icc a b ∩ g ⁻¹' interior E) ≤ limsup (area d E (g '' Icc a b)) atTop := by
  set l := limsup (area d E (g '' Icc a b)) atTop with hl
  by_cases htop : l = ∞
  · rw [htop]
    exact le_top
  set q := m (Icc a b ∩ g ⁻¹' closure Eᶜ) with hq
  have hqt : q ≠ ∞ := D.mass_ne_top hm ha hab.le hb _
  have hsplit : m (Icc a b ∩ g ⁻¹' interior E) + q = m (Icc a b) := by
    have hc := (D.isClosed_times ha hb (C := closure Eᶜ) isClosed_closure).measurableSet
    have i1 : Icc a b ∩ (Icc a b ∩ g ⁻¹' closure Eᶜ) = Icc a b ∩ g ⁻¹' closure Eᶜ := by rw [← inter_assoc, inter_self]
    have i2 : Icc a b \ (Icc a b ∩ g ⁻¹' closure Eᶜ) = Icc a b ∩ g ⁻¹' interior E := by
      ext t
      simp only [closure_compl, Set.mem_sdiff, mem_inter_iff, mem_preimage, mem_compl_iff]
      tauto
    have h := measure_inter_add_sdiff (μ := m) (Icc a b) hc
    rw [i1, i2] at h
    rw [add_comm]
    exact h
  have hle : m (Icc a b) ≤ l + q := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hε2 : (ε : ℝ≥0∞) / 2 ≠ 0 := (ENNReal.half_pos (by exact_mod_cast hε.ne')).ne'
    have e1 : ∀ᶠ r in atTop, area d E (g '' Icc a b) r < l + ε / 2 :=
      eventually_lt_of_limsup_lt (ENNReal.lt_add_right htop hε2)
    have e2 : ∀ᶠ r in atTop, area d Eᶜ (g '' Icc a b) r < q + ε / 2 :=
      eventually_lt_of_limsup_lt ((D.upper hm ha hab hb Eᶜ).trans_lt (ENNReal.lt_add_right hqt hε2))
    rw [hm.arc a b ha hab.le hb]
    refine le_of_tendsto (D.tendsto_len ha hab.le hb) ?_
    filter_upwards [e1, e2] with r h1 h2
    calc area d univ (g '' Icc a b) r ≤ area d E (g '' Icc a b) r + area d Eᶜ (g '' Icc a b) r :=
          area_le_add (by rw [← union_inter_distrib_right, union_compl_self])
      _ ≤ (l + ε / 2) + (q + ε / 2) := add_le_add h1.le h2.le
      _ = l + q + ε := by rw [add_add_add_comm, ENNReal.add_halves]
  rw [← hsplit] at hle
  exact ENNReal.le_of_add_le_add_right hqt hle

/-- The measure of the times in `S` is the limit of the scaled area of `S`, if the boundary of `S` has neighbourhoods of small
scaled area. -/
theorem boxMass (D : Data d T g) (hm : IsLen d g m) {S : Set ℂ} (hS : IsCompact (closure S))
    (hSH : closure S ⊆ IGBlueprint.H) {W : ℕ → Set ℂ} (hW : ∀ n, frontier S ⊆ interior (W n))
    (hW0 : Tendsto (fun n => limsup (area d (W n) T) atTop) atTop (𝓝 0)) :
    m (g ⁻¹' S) = limsup (area d S T) atTop := by
  obtain ⟨a, b, ha, hab, hb, hST⟩ := D.esc _ hS hSH
  have hKT := D.arc_sub ha hb
  have hKne : (g '' Icc a b).Nonempty := arc_ne hab.le
  have hmono : ∀ E : Set ℂ, limsup (area d E (g '' Icc a b)) atTop ≤ limsup (area d E T) atTop := fun E =>
    limsup_le_limsup (Eventually.of_forall fun r => area_mono (inter_subset_inter_right _ (near_mono hKT hKne)))
  have hback : limsup (area d S T) atTop ≤ limsup (area d S (g '' Icc a b)) atTop := by
    have hdis : Disjoint (closure S) (T \ g '' Ioo a b) := by
      rw [Set.disjoint_left]
      exact fun z hz hz' => hz'.2 (hST ⟨hz, hz'.1⟩)
    obtain ⟨δ, hδ, hsep⟩ := sep hS (D.rest a b ha hb) hdis
    refine limsup_le_limsup ?_
    filter_upwards [ev_small hδ] with r hr
    refine area_mono fun z hz => ⟨hz.1, ?_⟩
    obtain ⟨p, hp, hzp⟩ := (mem_near D.closed D.T_ne).1 hz.2
    refine (mem_near (D.arc_compact ha hb).isClosed hKne).2 ⟨p, ?_, hzp⟩
    by_contra hpK
    have := hsep z (subset_closure hz.1) p ⟨hp, fun h => hpK (image_mono Ioo_subset_Icc_self h)⟩
    linarith
  have hfr : m (Icc a b ∩ g ⁻¹' frontier S) = 0 := by
    refine le_antisymm (ge_of_tendsto' hW0 fun n => ?_) bot_le
    exact (measure_mono (inter_subset_inter_right _ (preimage_mono (hW n)))).trans
      ((D.lower hm ha hab hb (W n)).trans (hmono (W n)))
  have hin : m (g ⁻¹' S) ≤ m (Icc a b ∩ g ⁻¹' S) := by
    have hcov : g ⁻¹' S ⊆ Icc a b ∩ g ⁻¹' S ∪ (Ioo 0 1)ᶜ := by
      intro t ht
      by_cases h : t ∈ Ioo (0 : ℝ) 1
      · obtain ⟨u, hu, hut⟩ := hST ⟨subset_closure ht, D.sub t h⟩
        have : u = t := D.inj (Icc_sub ha hb (Ioo_subset_Icc_self hu)) h hut
        exact Or.inl ⟨this ▸ Ioo_subset_Icc_self hu, ht⟩
      · exact Or.inr h
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [hm.supp, add_zero]
  apply le_antisymm
  · have hcov : Icc a b ∩ g ⁻¹' S ⊆ (Icc a b ∩ g ⁻¹' interior S) ∪ (Icc a b ∩ g ⁻¹' frontier S) := by
      rintro t ⟨h1, h2⟩
      by_cases h : g t ∈ interior S
      · exact Or.inl ⟨h1, h⟩
      · exact Or.inr ⟨h1, subset_closure h2, h⟩
    refine hin.trans ((measure_mono hcov).trans ((measure_union_le _ _).trans ?_))
    rw [hfr, add_zero]
    exact (D.lower hm ha hab hb S).trans (hmono S)
  · refine hback.trans ((D.upper hm ha hab hb S).trans ?_)
    have hcov : Icc a b ∩ g ⁻¹' closure S ⊆ g ⁻¹' S ∪ (Icc a b ∩ g ⁻¹' frontier S) := by
      rintro t ⟨h1, h2⟩
      by_cases h : g t ∈ S
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, fun h' => h (interior_subset h')⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans ?_)
    rw [hfr, add_zero]

end Data

end MoT.N23.Arcs
