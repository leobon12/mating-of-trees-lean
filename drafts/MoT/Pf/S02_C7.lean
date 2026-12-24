import MoT.Pf.S02_C5
import MoT.Pf.S02_C6

/-!
# Number 2.C7: simultaneous records

For `θ > π/2` the set `F_*` of simultaneous running minima of correlated planar Brownian motion is closed, has almost
surely no isolated point, and `0` is almost surely a limit of positive points of `F_*`; the same after every finite
stopping time. The limit at `0`: the records in `[c,2c]` have a probability which does not depend on `c`, by scaling,
so with positive probability there are records arbitrarily close to `0`, and this is an event of the germ σ-algebra.
-/

universe u

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S02_C7

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev InteractingSLE

/-! ## Path by path -/

theorem isClosed_simMin {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) : IsClosed (simMin z) := by
  rw [← isOpen_compl_iff]
  refine isOpen_iff_mem_nhds.2 fun t ht => ?_
  have h : ∃ s ≤ t, (z s).1 < (z t).1 ∨ (z s).2 < (z t).2 := by
    by_contra h
    push Not at h
    exact ht fun s hs => h s hs
  obtain ⟨s, hs, hlt⟩ := h
  have hst : s < t := by
    refine lt_of_le_of_ne hs fun e => ?_
    subst e
    exact hlt.elim (lt_irrefl _) (lt_irrefl _)
  have hopen : IsOpen ({v | s < v} ∩ ({v | (z s).1 < (z v).1} ∪ {v | (z s).2 < (z v).2})) :=
    isOpen_Ioi.inter ((isOpen_lt continuous_const hz.fst).union (isOpen_lt continuous_const hz.snd))
  refine mem_of_superset (hopen.mem_nhds ⟨hst, hlt⟩) ?_
  rintro v ⟨hv, hlv⟩ hmem
  have h := hmem s (le_of_lt hv)
  exact hlv.elim (fun h1 => not_lt.2 h.1 h1) (fun h2 => not_lt.2 h.2 h2)

lemma simMin_scale (z : ℝ≥0 → ℝ × ℝ) {k : ℝ} (hk : 0 < k) {c : ℝ≥0} (hc : 0 < c) (t : ℝ≥0) :
    t ∈ simMin (fun u => k • z (c * u)) ↔ c * t ∈ simMin z := by
  constructor
  · intro h s hs
    have h1 : c⁻¹ * s ≤ t := by
      have := mul_le_mul_of_nonneg_left hs (zero_le : 0 ≤ c⁻¹)
      rwa [inv_mul_cancel_left₀ hc.ne'] at this
    have h2 := h (c⁻¹ * s) h1
    simp only [mul_inv_cancel_left₀ hc.ne', Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h2
    exact ⟨le_of_mul_le_mul_left h2.1 hk, le_of_mul_le_mul_left h2.2 hk⟩
  · intro h s hs
    have h2 := h (c * s) (mul_le_mul_of_nonneg_left hs zero_le)
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨mul_le_mul_of_nonneg_left h2.1 hk.le, mul_le_mul_of_nonneg_left h2.2 hk.le⟩

/-- A record of the path counted from a record is a record. -/
lemma add_mem_simMin {z : ℝ≥0 → ℝ × ℝ} {s u : ℝ≥0} (hs : s ∈ simMin z) (hu : u ∈ simMin fun v => z (s + v) - z s) :
    s + u ∈ simMin z := by
  intro r hr
  rcases le_or_gt r s with h | h
  · have h1 := hu 0 zero_le
    simp only [add_zero, sub_self, Prod.fst_zero, Prod.snd_zero, Prod.fst_sub, Prod.snd_sub, sub_nonpos] at h1
    have h2 := hs r h
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  · have h1 := hu (r - s) (tsub_le_iff_left.2 hr)
    simp only [add_tsub_cancel_of_le h.le, Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right] at h1
    exact h1

/-! ## A measurable form of "there is a record in `[a,b]`" -/

/-- The `n`-th point of a dense sequence of `[a,b]`. -/
def pt (a b : ℝ≥0) (n : ℕ) : ℝ≥0 := max a (min (TopologicalSpace.denseSeq ℝ≥0 n) b)

/-- How far `x` at time `v` is above its values at the earlier time `s`. -/
def above (x : ℝ≥0 → ℝ × ℝ) (v s : ℝ≥0) : ℝ≥0∞ := ENNReal.ofReal ((x v).1 - (x s).1) + ENNReal.ofReal ((x v).2 - (x s).2)

/-- Zero exactly when `[a,b]` meets the set of records, for continuous `x`. -/
def defect (a b : ℝ≥0) (x : ℝ≥0 → ℝ × ℝ) : ℝ≥0∞ :=
  ⨅ n, ⨆ m, above x (pt a b n) (min (TopologicalSpace.denseSeq ℝ≥0 m) (pt a b n))

lemma measurable_defect (a b : ℝ≥0) : Measurable (defect a b) := by
  unfold defect above
  exact Measurable.iInf fun n => Measurable.iSup fun m =>
    (((measurable_pi_apply _).fst.sub (measurable_pi_apply _).fst).ennreal_ofReal).add
      (((measurable_pi_apply _).snd.sub (measurable_pi_apply _).snd).ennreal_ofReal)

lemma pt_mem {a b : ℝ≥0} (hab : a ≤ b) (n : ℕ) : pt a b n ∈ Icc a b :=
  ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩

lemma defect_congr {a b : ℝ≥0} (hab : a ≤ b) {x y : ℝ≥0 → ℝ × ℝ} (h : ∀ u ≤ b, x u = y u) :
    defect a b x = defect a b y := by
  unfold defect above
  refine iInf_congr fun n => iSup_congr fun m => ?_
  have h1 := (pt_mem hab n).2
  rw [h _ h1, h _ ((min_le_right _ _).trans h1)]

lemma defect_eq_zero_iff {a b : ℝ≥0} (hab : a ≤ b) {x : ℝ≥0 → ℝ × ℝ} (hx : Continuous x) :
    defect a b x = 0 ↔ (simMin x ∩ Icc a b).Nonempty := by
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  constructor
  · intro h
    have hn : ∀ k : ℕ, ∃ n, ∀ m, above x (pt a b n) (min (d m) (pt a b n)) ≤ ENNReal.ofReal (1 / (k + 1)) := by
      intro k
      have hk : defect a b x < ENNReal.ofReal (1 / (k + 1)) := by
        rw [h]
        exact ENNReal.ofReal_pos.2 (by positivity)
      obtain ⟨n, hn⟩ := iInf_lt_iff.1 hk
      exact ⟨n, fun m => (le_iSup (fun m => above x (pt a b n) (min (d m) (pt a b n))) m).trans hn.le⟩
    choose n hn using hn
    obtain ⟨τ, hτ, φ, hφ, hlim⟩ := (isCompact_Icc (a := a) (b := b)).tendsto_subseq fun k => pt_mem hab (n k)
    refine ⟨τ, fun s hs => ?_, hτ⟩
    rcases hs.eq_or_lt with rfl | hlt
    · exact ⟨le_rfl, le_rfl⟩
    have hε : Tendsto (fun k => (1 : ℝ) / ((φ k : ℕ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have hbound : ∀ k, s ≤ pt a b (n (φ k)) →
        (x (pt a b (n (φ k)))).1 - (x s).1 ≤ 1 / ((φ k : ℕ) + 1) ∧
          (x (pt a b (n (φ k)))).2 - (x s).2 ≤ 1 / ((φ k : ℕ) + 1) := by
      intro k hk
      set v := pt a b (n (φ k)) with hv
      set e : ℝ := 1 / ((φ k : ℕ) + 1) with he
      have he0 : 0 ≤ e := by positivity
      have hall : ∀ r, (x v).1 - (x (min r v)).1 ≤ e ∧ (x v).2 - (x (min r v)).2 ≤ e := by
        have hcl : IsClosed {r : ℝ≥0 | (x v).1 - (x (min r v)).1 ≤ e ∧ (x v).2 - (x (min r v)).2 ≤ e} := by
          have hm : Continuous fun r => x (min r v) := hx.comp (continuous_id.min continuous_const)
          exact (isClosed_le (continuous_const.sub hm.fst) continuous_const).inter
            (isClosed_le (continuous_const.sub hm.snd) continuous_const)
        have hsub : range d ⊆ {r : ℝ≥0 | (x v).1 - (x (min r v)).1 ≤ e ∧ (x v).2 - (x (min r v)).2 ≤ e} := by
          rintro _ ⟨m, rfl⟩
          have h1 := hn (φ k) m
          exact ⟨(ENNReal.ofReal_le_ofReal_iff he0).1 (le_self_add.trans h1),
            (ENNReal.ofReal_le_ofReal_iff he0).1 (le_add_self.trans h1)⟩
        exact fun r => hcl.closure_subset_iff.2 hsub (TopologicalSpace.denseRange_denseSeq ℝ≥0 r)
      have h1 := hall s
      rwa [min_eq_left hk] at h1
    have hev : ∀ᶠ k in atTop, s ≤ pt a b (n (φ k)) := by
      filter_upwards [hlim.eventually (lt_mem_nhds hlt)] with k hk
      exact le_of_lt hk
    have h1 : Tendsto (fun k => x (pt a b (n (φ k)))) atTop (𝓝 (x τ)) := (hx.tendsto τ).comp hlim
    have h2 := le_of_tendsto_of_tendsto (h1.fst_nhds.sub_const (x s).1) hε
      (hev.mono fun k hk => (hbound k hk).1)
    have h3 := le_of_tendsto_of_tendsto (h1.snd_nhds.sub_const (x s).2) hε
      (hev.mono fun k hk => (hbound k hk).2)
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨t, ht, htab⟩
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
    rw [zero_add]
    set e : ℝ := (η : ℝ) / 4 with he
    have he0 : 0 < e := by
      have : (0 : ℝ) < η := by exact_mod_cast hη
      positivity
    obtain ⟨δ, hδ, hc⟩ := Metric.continuous_iff.1 hx t e he0
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_dist_lt t hδ
    set v := pt a b n with hv
    have hvt : dist v t < δ := by
      refine lt_of_le_of_lt ?_ (show dist (d n) t < δ by rw [dist_comm]; exact hn)
      rw [NNReal.dist_eq, NNReal.dist_eq, hv]
      unfold pt
      rw [NNReal.coe_max, NNReal.coe_min, ← hd]
      have h1 : (a : ℝ) ≤ t := NNReal.coe_le_coe.2 htab.1
      have h2 : (t : ℝ) ≤ b := NNReal.coe_le_coe.2 htab.2
      have h3 := le_abs_self ((d n : ℝ) - t)
      have h4 := neg_abs_le ((d n : ℝ) - t)
      refine abs_le.2 ⟨?_, ?_⟩ <;> rcases max_cases (a : ℝ) (min (d n : ℝ) b) with h | h <;>
        rcases min_cases (d n : ℝ) (b : ℝ) with h' | h' <;> linarith [h.1, h.2, h'.1, h'.2]
    refine iInf_le_of_le n (iSup_le fun m => ?_)
    rw [← hv]
    set s := min (d m) v with hs
    have hcomp : ∀ r : ℝ≥0, dist r t < δ → |(x r).1 - (x t).1| < e ∧ |(x r).2 - (x t).2| < e := by
      intro r hr
      have h1 := hc r hr
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h1
      exact h1
    have hv1 := hcomp v hvt
    rw [abs_lt, abs_lt] at hv1
    have key : (x v).1 - (x s).1 ≤ 2 * e ∧ (x v).2 - (x s).2 ≤ 2 * e := by
      rcases le_or_gt s t with h | h
      · have h1 := ht s h
        exact ⟨by linarith [hv1.1.2, h1.1], by linarith [hv1.2.2, h1.2]⟩
      · have hsv : s ≤ v := min_le_right _ _
        have h1 : dist s t < δ := by
          refine lt_of_le_of_lt ?_ hvt
          rw [NNReal.dist_eq, NNReal.dist_eq,
            abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h.le)),
            abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 (h.le.trans hsv)))]
          exact sub_le_sub_right (NNReal.coe_le_coe.2 hsv) _
        have h2 := hcomp s h1
        rw [abs_lt, abs_lt] at h2
        exact ⟨by linarith [hv1.1.2, h2.1.1], by linarith [hv1.2.2, h2.2.1]⟩
    have e2 : (η : ℝ≥0∞) = ENNReal.ofReal (2 * e) + ENNReal.ofReal (2 * e) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
      congr 1
      rw [he]
      ring
    unfold above
    rw [e2]
    exact add_le_add (ENNReal.ofReal_le_ofReal key.1) (ENNReal.ofReal_le_ofReal key.2)

/-! ## The limit at `0` -/

variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}

lemma measurable_path {W : ℝ≥0 → Ω → ℝ × ℝ} (hm : ∀ t, Measurable (W t)) : Measurable fun ω t => W t ω :=
  Measurable.of_eval hm

lemma zero_lim_good (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) {W : ℝ≥0 → Ω → ℝ × ℝ} (hW : IsPlanarBM σ ρ W P)
    {𝓕 : Filtration ℝ≥0 mΩ} (hW𝓕 : IsIncrFilt 𝓕 W P) (hWc : ∀ ω, Continuous fun t => W t ω) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (path W ω), 0 < u ∧ u < ε := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  obtain ⟨B, hB, hB0, haeB⟩ := MoT.Pf.S02_C0.isPlanarBrownian_whiten hσ hρ' hW hW𝓕
  set h : ℕ → ℝ≥0 := fun k => ((k : ℝ≥0) + 1)⁻¹ with hh
  have hpos : ∀ k, 0 < h k := fun k => by positivity
  have hanti : Antitone h := fun a b hab => by
    simp only [hh]
    gcongr
  have h2 : (1 : ℝ≥0) ≤ 2 := by norm_num
  have hle : ∀ c : ℝ≥0, c ≤ 2 * c := fun c => le_mul_of_one_le_left zero_le h2
  set E : ℕ → Set Ω := fun k => {ω | defect (h k / 2) (h k) (fun t => W t ω) = 0} with hE
  have h2h : ∀ k, h k / 2 ≤ h k := fun k => NNReal.half_le_self _
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    ((measurable_defect _ _).comp (measurable_path hWm)) (measurableSet_singleton 0)
  set p0 : ℝ≥0∞ := P {ω | defect 1 2 (fun t => W t ω) = 0} with hp0
  have hp0pos : 0 < p0 := by
    refine lt_of_lt_of_le (MoT.Pf.S02_C6.exists_cone_record hσ hρ hW) (measure_mono ?_)
    rintro ω ⟨t, ht, hrec, -⟩
    refine (defect_eq_zero_iff h2 (hWc ω)).2 ⟨t, fun s hs => ?_, ht⟩
    rcases hrec s hs with h0 | h0
    · rw [sub_eq_zero] at h0
      exact ⟨le_of_eq (congrArg Prod.fst h0).symm, le_of_eq (congrArg Prod.snd h0).symm⟩
    · have ha : 0 < (W s ω).1 - (W t ω).1 := h0.1
      have hb : 0 < (W s ω).2 - (W t ω).2 := h0.2
      exact ⟨(sub_pos.1 ha).le, (sub_pos.1 hb).le⟩
  -- scaling: every `E k` has the probability `p0`
  have hPE : ∀ k, P (E k) = p0 := by
    intro k
    set c : ℝ≥0 := h k / 2 with hc
    have hc0 : 0 < c := half_pos (hpos k)
    have h2c : h k = 2 * c := by rw [hc, mul_div_cancel₀ _ two_ne_zero]
    set r : ℝ := (Real.sqrt c)⁻¹ with hr
    have hr0 : 0 < r := inv_pos.2 (Real.sqrt_pos.2 (by exact_mod_cast hc0))
    set V : ℝ≥0 → Ω → ℝ × ℝ := fun t ω => r • W (c * t) ω with hV
    have hVb : IsPlanarBM σ ρ V P := MoT.Pf.S02_C0.isPlanarBM_scale hW hc0.ne'
    have hVm : ∀ t, Measurable (V t) := fun t => (hWm _).const_smul r
    have hVc : ∀ ω, Continuous fun t => V t ω := fun ω =>
      ((hWc ω).comp (continuous_const.mul continuous_id)).const_smul r
    have hid := MoT.Pf.S02_C5.identDistrib_process hVb hW hVm hWm
    have h1 : P {ω | defect 1 2 (fun t => V t ω) = 0} = p0 :=
      hid.measure_mem_eq ((measurable_defect 1 2) (measurableSet_singleton 0))
    rw [← h1]
    congr 1
    ext ω
    simp only [hE, mem_ofPred_eq]
    rw [← hc, h2c, defect_eq_zero_iff (hle c) (hWc ω), defect_eq_zero_iff h2 (hVc ω)]
    constructor
    · rintro ⟨t, ht, htc⟩
      have e : c * (c⁻¹ * t) = t := mul_inv_cancel_left₀ hc0.ne' t
      refine ⟨c⁻¹ * t, (simMin_scale (fun u => W u ω) hr0 hc0 _).2 (by rwa [e]), ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left htc.1 (zero_le : 0 ≤ c⁻¹)
        rwa [inv_mul_cancel₀ hc0.ne'] at this
      · have := mul_le_mul_of_nonneg_left htc.2 (zero_le : 0 ≤ c⁻¹)
        rwa [mul_left_comm, inv_mul_cancel₀ hc0.ne', mul_one] at this
    · rintro ⟨t, ht, ht12⟩
      refine ⟨c * t, (simMin_scale (fun u => W u ω) hr0 hc0 t).1 ht, ?_, ?_⟩
      · exact le_mul_of_one_le_right zero_le ht12.1
      · rw [mul_comm 2 c]
        exact mul_le_mul_of_nonneg_left ht12.2 zero_le
  set L : Set Ω := ⋂ m, ⋃ k, E (k + m) with hL
  have hLp : p0 ≤ P L := by
    have hmono : Antitone fun m => ⋃ k, E (k + m) := by
      intro a b hab ω hω
      obtain ⟨k, hk⟩ := mem_iUnion.1 hω
      refine mem_iUnion.2 ⟨k + (b - a), ?_⟩
      rwa [show k + (b - a) + a = k + b by omega]
    rw [hL, hmono.measure_iInter (fun m => (MeasurableSet.iUnion fun k => hEm _).nullMeasurableSet)
      ⟨0, measure_ne_top _ _⟩]
    refine le_iInf fun m => ?_
    rw [← hPE m]
    exact measure_mono (subset_iUnion_of_subset 0 (by rw [zero_add]))
  -- the germ law
  have haeW : ∀ᵐ ω ∂P, ∀ t, MoT.Pf.S02_C0.unwhiten σ ρ (B t ω) = W t ω := by
    filter_upwards [haeB] with ω hω t
    rw [hω, MoT.Pf.S02_C0.unwhiten_whiten hσ hρ']
  have hgerm : ∀ n : ℕ, ∃ A' : Set Ω, MeasurableSet[MeasurableSpace.comap
      (fun ω (u : Iic (((n : ℝ≥0) + 1)⁻¹)) => B u ω) MeasurableSpace.pi] A' ∧ L =ᵐ[P] A' := by
    intro n
    set E' : ℕ → Set Ω := fun k =>
      {ω | defect (h k / 2) (h k) (fun t => MoT.Pf.S02_C0.unwhiten σ ρ (B (min t (h k)) ω)) = 0} with hE'
    refine ⟨⋂ m, ⋃ k, E' (k + m + n), ?_, ?_⟩
    · refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => ?_
      set j := k + m + n with hj
      have hjn : h j ≤ h n := hanti (by omega)
      set g : (Iic (h n) → ℂ) → (ℝ≥0 → ℝ × ℝ) := fun f t =>
        MoT.Pf.S02_C0.unwhiten σ ρ (f ⟨min t (h j), (min_le_right _ _).trans hjn⟩) with hg
      have hgm : Measurable g := Measurable.of_eval fun t =>
        (MoT.Pf.S02_C0.measurable_unwhiten σ ρ).comp (measurable_pi_apply _)
      exact ⟨(fun f => defect (h j / 2) (h j) (g f)) ⁻¹' {0},
        ((measurable_defect _ _).comp hgm) (measurableSet_singleton 0), rfl⟩
    · have hEE : ∀ᵐ ω ∂P, ∀ k, ω ∈ E k ↔ ω ∈ E' k := by
        filter_upwards [haeW] with ω hω k
        have e : defect (h k / 2) (h k) (fun t => MoT.Pf.S02_C0.unwhiten σ ρ (B (min t (h k)) ω))
            = defect (h k / 2) (h k) (fun t => W t ω) := by
          refine defect_congr (h2h k) fun t ht => ?_
          rw [min_eq_left ht, hω]
        simp only [hE, hE', mem_ofPred_eq, e]
      filter_upwards [hEE] with ω hω
      refine propext ?_
      simp only [hL, mem_iInter, mem_iUnion]
      constructor
      · intro H m
        obtain ⟨k, hk⟩ := H (m + n)
        refine ⟨k, (hω _).1 ?_⟩
        rwa [show k + m + n = k + (m + n) by omega]
      · intro H m
        obtain ⟨k, hk⟩ := H m
        refine ⟨k + n, ?_⟩
        rw [show k + n + m = k + m + n by omega]
        exact (hω _).2 hk
  have hL1 : P L = 1 := by
    rcases MoT.Pf.S02_C0.germ_zero_one hB hB0 L hgerm with h0 | h1
    · exact absurd (h0 ▸ hLp) (not_le.2 hp0pos)
    · exact h1
  have hLm : MeasurableSet L := MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k => hEm _
  have haeL : ∀ᵐ ω ∂P, ω ∈ L := (mem_ae_iff_prob_eq_one hLm).2 hL1
  filter_upwards [haeL] with ω hω ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < ε by exact_mod_cast hε)
  have hnε : h n < ε := by
    rw [← NNReal.coe_lt_coe]
    simpa [hh, one_div] using hn
  obtain ⟨k, hk⟩ := mem_iUnion.1 (mem_iInter.1 hω n)
  obtain ⟨t, ht, htI⟩ := (defect_eq_zero_iff (h2h _) (hWc ω)).1 hk
  refine ⟨t, ht, lt_of_lt_of_le (half_pos (hpos _)) htI.1, ?_⟩
  exact htI.2.trans_lt ((hanti (Nat.le_add_left n k)).trans_lt hnε)

variable {Z : ℝ≥0 → Ω → ℝ × ℝ}

theorem simMin_zero_lim (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (path Z ω), 0 < u ∧ u < ε := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := MoT.Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ' hZf
  filter_upwards [zero_lim_good hσ hρ hW hW𝓕 hWc, haeZ, hae] with ω h h1 h2
  have e : path Z ω = path W ω := by
    rw [← h2]
    funext t
    exact (h1 t).symm
  rwa [e]

/-! ## After a stopping time -/

theorem simMin_lim_stopping (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Z P)
    (S : Ω → ℝ≥0) (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin (fun t => Z (S ω + t) ω - Z (S ω) ω), 0 < u ∧ u < ε := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ h𝓕
  obtain ⟨hY, -, -⟩ := MoT.Pf.S02_C0.isPlanarBM_restart hσ hρ' hW hW𝓕 hWc S hS
  filter_upwards [simMin_zero_lim hσ hρ hY, hae] with ω h h1
  have e : (fun t => Z (S ω + t) ω - Z (S ω) ω) = path (fun u ω => W (S ω + u) ω - W (S ω) ω) ω := by
    funext t
    have h2 : ∀ r, Z r ω = W r ω := fun r => congrFun h1 r
    simp only [path, h2]
  rwa [e]

/-! ## No isolated point -/

theorem simMin_no_isolated (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ t ∈ simMin (path Z ω), ∀ ε : ℝ≥0, 0 < ε →
      ∃ u ∈ simMin (path Z ω), u ≠ t ∧ u < t + ε ∧ t < u + ε := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', hZf, haeZ⟩ := MoT.Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ' hZf
  set d : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0 with hd
  set T : ℕ → ℕ → Ω → Set ℝ≥0 := fun n N ω => (simMin (path W ω) ∩ Ici (d n)) ∪ {(N : ℝ≥0)} with hT
  set S : ℕ → ℕ → Ω → ℝ≥0 := fun n N ω => sInf (T n N ω) with hSd
  have hSmem : ∀ n N ω, S n N ω ∈ T n N ω := by
    intro n N ω
    have hcl : IsClosed (T n N ω) :=
      ((isClosed_simMin (z := path W ω) (hWc ω)).inter isClosed_Ici).union isClosed_singleton
    exact hcl.csInf_mem ⟨N, Or.inr rfl⟩ (OrderBot.bddBelow _)
  have hSst : ∀ n N, IsStoppingTime 𝓖 fun ω => (S n N ω : WithTop ℝ≥0) := by
    intro n N t
    have e : {ω | (S n N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
        = {ω | (N : ℝ≥0) ≤ t} ∪ {ω | (simMin (path W ω) ∩ Icc (d n) t).Nonempty} := by
      ext ω
      simp only [mem_ofPred_eq, mem_union, WithTop.coe_le_coe]
      constructor
      · intro h
        rcases hSmem n N ω with h1 | h1
        · exact Or.inr ⟨_, h1.1, h1.2, h⟩
        · exact Or.inl ((mem_singleton_iff.1 h1) ▸ h)
      · rintro (h | ⟨v, hv, hv1, hv2⟩)
        · exact (csInf_le (OrderBot.bddBelow _) (show (N : ℝ≥0) ∈ T n N ω from Or.inr rfl)).trans h
        · exact (csInf_le (OrderBot.bddBelow _) (show v ∈ T n N ω from Or.inl ⟨hv, hv1⟩)).trans hv2
    change MeasurableSet[𝓖 t] {ω | (S n N ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
    rw [e]
    refine MeasurableSet.union (MeasurableSet.const _) ?_
    rcases le_or_gt (d n) t with hdt | hdt
    · have e2 : {ω | (simMin (path W ω) ∩ Icc (d n) t).Nonempty}
          = (fun ω u => W (min u t) ω) ⁻¹' (defect (d n) t ⁻¹' {0}) := by
        ext ω
        have h1 : defect (d n) t (fun u => W (min u t) ω) = defect (d n) t (fun u => W u ω) :=
          defect_congr hdt fun u hu => by rw [min_eq_left hu]
        simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, h1]
        exact (defect_eq_zero_iff hdt (hWc ω)).symm
      rw [e2]
      have hm : Measurable[𝓖 t] fun ω u => W (min u t) ω :=
        @Measurable.of_eval _ _ _ (𝓖 t) _ _ fun u => (hW𝓕.adapted _).mono (𝓖.mono (min_le_right _ _)) le_rfl
      exact hm ((measurable_defect _ _) (measurableSet_singleton 0))
    · have e2 : {ω | (simMin (path W ω) ∩ Icc (d n) t).Nonempty} = ∅ := by
        refine eq_empty_of_forall_notMem fun ω h => ?_
        obtain ⟨v, -, hv⟩ := h
        exact not_le.2 hdt (hv.1.trans hv.2)
      rw [e2]
      exact @MeasurableSet.empty Ω (𝓖 t)
  have hlim : ∀ᵐ ω ∂P, ∀ n N, ∀ ε : ℝ≥0, 0 < ε →
      ∃ u ∈ simMin (fun t => W (S n N ω + t) ω - W (S n N ω) ω), 0 < u ∧ u < ε :=
    ae_all_iff.2 fun n => ae_all_iff.2 fun N =>
      simMin_lim_stopping hσ hρ hW hW𝓕 (S n N) (hSst n N)
  filter_upwards [hlim, zero_lim_good hσ hρ hW hW𝓕 hWc, haeZ, hae] with ω h h0 h1 h2
  have e : path Z ω = path W ω := by
    rw [← h2]
    funext t
    exact (h1 t).symm
  rw [e]
  intro t ht ε hε
  rcases eq_zero_or_pos t with rfl | ht0
  · obtain ⟨u, hu, hu0, huε⟩ := h0 ε hε
    exact ⟨u, hu, hu0.ne', by rwa [zero_add], lt_of_lt_of_le hε le_add_self⟩
  by_contra hne
  have honly : ∀ v ∈ simMin (path W ω), v < t + ε → t < v + ε → v = t := by
    intro v hv h3 h4
    by_contra hv'
    exact hne ⟨v, hv, hv', h3, h4⟩
  obtain ⟨q, ⟨n, rfl⟩, hq1, hq2⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_between
    (tsub_lt_self ht0 hε)
  change t - ε < d n at hq1
  change d n < t at hq2
  obtain ⟨N, hN⟩ := exists_nat_gt t
  have hSle : S n N ω ≤ t :=
    csInf_le (OrderBot.bddBelow _) (show t ∈ T n N ω from Or.inl ⟨ht, hq2.le⟩)
  have hSeq : S n N ω = t := by
    rcases hSmem n N ω with h3 | h3
    · refine honly _ h3.1 (hSle.trans_lt (lt_add_of_pos_right _ hε)) ?_
      exact lt_add_of_tsub_lt_right (hq1.trans_le h3.2)
    · rw [mem_singleton_iff] at h3
      exact absurd (h3 ▸ hSle) (not_le.2 hN)
  obtain ⟨u, hu, hu0, huε⟩ := h n N ε hε
  rw [hSeq] at hu
  have h3 : t + u ∈ simMin (path W ω) := add_mem_simMin ht hu
  have h4 := honly _ h3 (add_lt_add_right huε t) (lt_of_le_of_lt le_self_add (lt_add_of_pos_right _ hε))
  exact hu0.ne' (add_eq_left.1 h4)

end MoT.Pf.S02_C7
