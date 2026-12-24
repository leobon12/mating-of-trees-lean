import MoT.S32L1BD

/-!
# 34.Z1'b, part A: formula (sumd) for one path

`gap y s r = (inf_{[s,r)} y - y_r)⁺` is `d_r(s)`. `SumAt y s`: `∑_{s < r ≤ T} d_r(s) = y_s - inf_{[s,T]} y` for all `T ≥ s`.
* `sumAt_of_shift`: `SumAt y u` from the sum of the drops of `y_{u+·} - y_u`;
* `sumAt_of_dense`: if `SumAt y u` holds for a dense set of `u`, it holds for every `s`. No probability.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S34Z1PB

open MoT.Lev MoT.S32L1A MoT.S32L1B MoT.Sk31

variable {y : ℝ≥0 → ℝ}

/-- `d_r(s) = (inf_{[s,r)} y - y_r)⁺`; this is `Zip.realLen` with times in `ℝ≥0`. -/
def gap (y : ℝ≥0 → ℝ) (s r : ℝ≥0) : ℝ := max (sInf (y '' Ico s r) - y r) 0

/-- The terms of the sum from `s` to `T`, as a function of all times. -/
def term (y : ℝ≥0 → ℝ) (s T r : ℝ≥0) : ℝ := if s < r ∧ r ≤ T then gap y s r else 0

/-- Formula (sumd) at the time `s`. -/
def SumAt (y : ℝ≥0 → ℝ) (s : ℝ≥0) : Prop := ∀ T, s ≤ T → HasSum (term y s T) (y s - infOn y s T)

theorem gap_nonneg (s r : ℝ≥0) : 0 ≤ gap y s r := le_max_right _ _

theorem term_nonneg (s T r : ℝ≥0) : 0 ≤ term y s T r := by
  unfold term
  split_ifs
  · exact gap_nonneg s r
  · exact le_rfl

theorem bdd_Ico (h : Nice y) (s r : ℝ≥0) : BddBelow (y '' Ico s r) :=
  (nice_bdd h r).mono (image_mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_left zero_le)))

theorem bdd_Icc (h : Nice y) (s r : ℝ≥0) : BddBelow (y '' Icc s r) :=
  (nice_bdd h r).mono (image_mono (Icc_subset_Icc_left zero_le))

theorem sInf_mono (h : Nice y) {u v r : ℝ≥0} (huv : u ≤ v) (hvr : v < r) : sInf (y '' Ico u r) ≤ sInf (y '' Ico v r) :=
  csInf_le_csInf (bdd_Ico h u r) ⟨y v, v, ⟨le_rfl, hvr⟩, rfl⟩ (image_mono (Ico_subset_Ico_left huv))

/-- `d_r(u)` increases with `u < r`. -/
theorem gap_mono (h : Nice y) {u v r : ℝ≥0} (huv : u ≤ v) (hvr : v < r) : gap y u r ≤ gap y v r :=
  max_le_max (sub_le_sub_right (sInf_mono h huv hvr) _) le_rfl

/-- `d_r(u) → d_r(s)` as `u ↓ s`, by right continuity at `s`. -/
theorem tendsto_gap (h : Nice y) {s r : ℝ≥0} (hsr : s < r) : Tendsto (fun u => gap y u r) (𝓝[>] s) (𝓝 (gap y s r)) := by
  refine ((tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩ : Tendsto (fun u => sInf (y '' Ico u r)) (𝓝[>] s)
    (𝓝 (sInf (y '' Ico s r)))).sub_const _).max tendsto_const_nhds
  · filter_upwards [Ioo_mem_nhdsGT hsr] with u hu
    exact hc.trans_le (sInf_mono h hu.1.le hu.2)
  · obtain ⟨_, ⟨q, hq, rfl⟩, hqc⟩ := (csInf_lt_iff (bdd_Ico h s r) ⟨y s, s, ⟨le_rfl, hsr⟩, rfl⟩).1 hc
    obtain ⟨q', hq', hqc'⟩ : ∃ q' ∈ Ioo s r, y q' < c := by
      rcases hq.1.eq_or_lt with rfl | h1
      · have h2 : ∀ᶠ v in 𝓝[>] s, y v < c :=
          ((h.right s).mono Ioi_subset_Ici_self).tendsto.eventually (gt_mem_nhds hqc)
        obtain ⟨v, hv1, hv2⟩ := (h2.and (Ioo_mem_nhdsGT hsr)).exists
        exact ⟨v, hv2, hv1⟩
      · exact ⟨q, ⟨h1, hq.2⟩, hqc⟩
    filter_upwards [Ioo_mem_nhdsGT hq'.1] with u hu
    exact (csInf_le (bdd_Ico h u r) ⟨q', ⟨hu.2.le, hq'.2⟩, rfl⟩).trans_lt hqc'

theorem sInf_shift {B : Set ℝ} (hB : B.Nonempty) (hb : BddBelow B) (c : ℝ) : sInf ((fun a => a - c) '' B) = sInf B - c :=
  ((OrderIso.subRight c).map_csInf' hB hb).symm

/-- **From the drops of the shifted path.** -/
theorem sumAt_of_shift (hy : Nice y) {u : ℝ≥0} (h : ∀ t, HasSum (fun r : {r // r ∈ drops (fun t => y (u + t) - y u) ∧ r ≤ t} =>
      oldMin (fun t => y (u + t) - y u) r - (y (u + r) - y u)) (-infOn (fun t => y (u + t) - y u) 0 t)) : SumAt y u := by
  intro T hT
  set z : ℝ≥0 → ℝ := fun t => y (u + t) - y u with hz
  have hshift : ∀ A : Set ℝ≥0, z '' A = (fun a => a - y u) '' (y '' ((fun t => u + t) '' A)) := fun A => by
    simp only [image_image, hz]
  have hold : ∀ r, 0 < r → oldMin z r = sInf (y '' Ico u (u + r)) - y u := fun r hr => by
    rw [oldMin, hshift, image_const_add_Ico, add_zero]
    exact sInf_shift ((nonempty_Ico.2 (lt_add_of_pos_right u hr)).image y) (bdd_Ico hy _ _) _
  have hinf : infOn z 0 (T - u) = infOn y u T - y u := by
    rw [infOn, hshift, image_const_add_Icc, add_zero, add_tsub_cancel_of_le hT]
    exact sInf_shift ((nonempty_Icc.2 hT).image y) (bdd_Icc hy _ _) _
  have h1 := h (T - u)
  rw [hinf, neg_sub] at h1
  have h2 := (hasSum_subtype_iff_indicator (f := fun r => oldMin z r - (y (u + r) - y u)) (s := {r | r ∈ drops z ∧ r ≤ T - u})).1 h1
  have h3 : {r | r ∈ drops z ∧ r ≤ T - u}.indicator (fun r => oldMin z r - (y (u + r) - y u)) = term y u T ∘ fun r => u + r := by
    funext r
    simp only [Function.comp, term]
    rcases (zero_le : 0 ≤ r).eq_or_lt with rfl | hr
    · rw [indicator_of_notMem fun h => lt_irrefl _ h.1.1, ite_eq_right fun h => (lt_irrefl u) (by simpa using h.1)]
    have hle : u + r ≤ T ↔ r ≤ T - u := (le_tsub_iff_left hT).symm
    by_cases hrT : r ≤ T - u
    · rw [ite_eq_left ⟨lt_add_of_pos_right u hr, hle.2 hrT⟩, gap]
      by_cases hd : r ∈ drops z
      · have h4 : y (u + r) - y u < oldMin z r := hd.2
        rw [indicator_of_mem (show r ∈ {r | r ∈ drops z ∧ r ≤ T - u} from ⟨hd, hrT⟩)]
        rw [hold r hr] at h4 ⊢
        rw [max_eq_left (by linarith)]
        ring
      · rw [indicator_of_notMem fun h => hd h.1]
        have h4 : ¬ y (u + r) - y u < oldMin z r := fun h => hd ⟨hr, h⟩
        rw [hold r hr] at h4
        exact (max_eq_right (by linarith)).symm
    · rw [indicator_of_notMem fun h => hrT h.2, ite_eq_right fun h => hrT (hle.1 h.2)]
  rw [h3] at h2
  refine (Function.Injective.hasSum_iff (add_right_injective u) fun r hr => ?_).1 h2
  refine ite_eq_right fun h => hr ⟨r - u, add_tsub_cancel_of_le h.1.le⟩

/-- **From a dense set of times to all times.** `u ↓ s` in the dense set; the terms of the times `r > t₀` are dominated by `d_r(t₀)`,
those of `u < r ≤ t₀` have the sum `y_u - inf_{[u,t₀]} y`, which is small. -/
theorem sumAt_of_dense (h : Nice y) (hd : ∀ s w : ℝ≥0, s < w → ∃ u ∈ Ioo s w, SumAt y u) (s : ℝ≥0) : SumAt y s := by
  intro T hT
  rcases hT.eq_or_lt with rfl | hsT
  · have h1 : term y s s = 0 := by
      funext r
      exact ite_eq_right fun h => absurd h.2 (not_le.2 h.1)
    rw [h1, infOn, Icc_self, image_singleton, csInf_singleton, sub_self]
    exact hasSum_zero
  have hne : (𝓝[>] s ⊓ 𝓟 {u | SumAt y u}).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨w, hw, hsub⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hsT).1 hU
    obtain ⟨u, hu, hS⟩ := hd s w hw
    exact ⟨u, hsub hu, hS⟩
  have hl : 𝓝[>] s ⊓ 𝓟 {u | SumAt y u} ≤ 𝓝[>] s := inf_le_left
  have hyu : Tendsto y (𝓝[>] s ⊓ 𝓟 {u | SumAt y u}) (𝓝 (y s)) :=
    ((h.right s).mono Ioi_subset_Ici_self).tendsto.mono_left hl
  have hS : ∀ᶠ u in 𝓝[>] s ⊓ 𝓟 {u | SumAt y u}, SumAt y u := (mem_inf_of_right (mem_principal_self _))
  have hsub : ∀ ⦃u v w x : ℝ≥0⦄, u ≤ v → v ≤ w → w ≤ x → infOn y u x ≤ infOn y v w := fun u v w x h1 h2 h3 =>
    csInf_le_csInf (bdd_Icc h u x) ⟨y v, v, ⟨le_rfl, h2⟩, rfl⟩ (image_mono (Icc_subset_Icc h1 h3))
  -- the upper bound
  have hup : ∀ F : Finset ℝ≥0, ∑ r ∈ F, term y s T r ≤ y s - infOn y s T := fun F => by
    refine ge_of_tendsto (hyu.sub_const (infOn y s T)) ?_
    have h1 : ∀ᶠ u in 𝓝[>] s ⊓ 𝓟 {u | SumAt y u}, ∀ r ∈ F, term y s T r ≤ term y u T r := by
      refine (Finset.eventually_all F).2 fun r _ => hl ?_
      by_cases hr : s < r ∧ r ≤ T
      · filter_upwards [Ioo_mem_nhdsGT hr.1] with u hu
        rw [term, term, ite_eq_left hr, ite_eq_left ⟨hu.2, hr.2⟩]
        exact gap_mono h hu.1.le hu.2
      · refine Eventually.of_forall fun u => ?_
        rw [term, ite_eq_right hr]
        exact term_nonneg _ _ _
    filter_upwards [h1, hS, hl (Ioo_mem_nhdsGT hsT)] with u h2 h3 h4
    calc ∑ r ∈ F, term y s T r ≤ ∑ r ∈ F, term y u T r := Finset.sum_le_sum h2
      _ ≤ y u - infOn y u T := sum_le_hasSum F (fun r _ => term_nonneg _ _ _) (h3 T h4.2.le)
      _ ≤ y u - infOn y s T := sub_le_sub_left (hsub h4.1.le h4.2.le le_rfl) _
  have hsum : Summable (term y s T) := summable_of_sum_le (term_nonneg s T) hup
  refine (hsum.hasSum_iff).2 (le_antisymm (hsum.tsum_le_of_sum_le hup) ?_)
  -- the lower bound
  obtain ⟨m, hm, hmin⟩ := h.attains hT
  have hinf : infOn y s T = y m := le_antisymm (csInf_le (bdd_Icc h s T) ⟨m, hm, rfl⟩)
    (le_csInf ⟨y m, m, hm, rfl⟩ (by rintro _ ⟨r, hr, rfl⟩; exact hmin r hr))
  rw [hinf]
  rcases hm.1.eq_or_lt with rfl | hsm
  · rw [sub_self]
    exact tsum_nonneg (term_nonneg _ _)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h5 : ∀ᶠ v in 𝓝[≥] s, |y v - y s| < ε / 2 := by
    have := (h.right s).tendsto.sub_const (y s)
    rw [sub_self] at this
    exact (tendsto_zero_iff_abs_tendsto_zero _).1 this |>.eventually (gt_mem_nhds (half_pos hε))
  obtain ⟨w, hw, hosc⟩ := (mem_nhdsGE_iff_exists_Ico_subset' hsT).1 h5
  obtain ⟨t₀, ht₀, hS₀⟩ := hd s (min w T) (lt_min hw hsT)
  have ht₀w : t₀ < w := ht₀.2.trans_le (min_le_left _ _)
  have ht₀T : t₀ < T := ht₀.2.trans_le (min_le_right _ _)
  have hlim : Tendsto (fun u => ∑' r, if t₀ < r ∧ r ≤ T then gap y u r else 0) (𝓝[>] s ⊓ 𝓟 {u | SumAt y u})
      (𝓝 (∑' r, if t₀ < r ∧ r ≤ T then gap y s r else 0)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := term y t₀ T) (hS₀ T ht₀T.le).summable (fun r => ?_) ?_
    · by_cases hr : t₀ < r ∧ r ≤ T
      · simp only [ite_eq_left hr]
        exact (tendsto_gap h (ht₀.1.trans hr.1)).mono_left hl
      · simp only [ite_eq_right hr]
        exact tendsto_const_nhds
    · filter_upwards [hl (Ioo_mem_nhdsGT ht₀.1)] with u hu r
      rw [term]
      split_ifs with hr
      · rw [Real.norm_of_nonneg (gap_nonneg _ _)]
        exact gap_mono h hu.2.le hr.1
      · rw [norm_zero]
  have hle : (∑' r, if t₀ < r ∧ r ≤ T then gap y s r else 0) ≤ ∑' r, term y s T r := by
    have h6 : ∀ r, (if t₀ < r ∧ r ≤ T then gap y s r else 0) ≤ term y s T r := fun r => by
      split_ifs with hr
      · rw [term, ite_eq_left ⟨ht₀.1.trans hr.1, hr.2⟩]
      · exact term_nonneg _ _ _
    refine Summable.tsum_le_tsum h6 (hsum.of_nonneg_of_le (fun r => ?_) h6) hsum
    split_ifs
    · exact gap_nonneg _ _
    · exact le_rfl
  refine le_trans ?_ (add_le_add_left hle ε)
  refine sub_le_iff_le_add.1 (ge_of_tendsto hlim ?_)
  filter_upwards [hS, hl (Ioo_mem_nhdsGT ht₀.1), hl (Ioo_mem_nhdsGT hsm)] with u h8 h9 h10
  have a1 := h8 T (h9.2.trans ht₀T).le
  have a2 := h8 t₀ h9.2.le
  have a3 : (fun r => if t₀ < r ∧ r ≤ T then gap y u r else 0) = fun r => term y u T r - term y u t₀ r := by
    funext r
    unfold term
    by_cases b1 : t₀ < r
    · have b2 : u < r := h9.2.trans b1
      simp [b1, b2, not_le.2 b1]
    · have b2 : r ≤ t₀ := not_lt.1 b1
      simp [b1, b2, b2.trans ht₀T.le]
  rw [a3, (a1.sub a2).tsum_eq]
  have a4 : infOn y u T ≤ y m := csInf_le (bdd_Icc h u T) ⟨m, ⟨h10.2.le, hm.2⟩, rfl⟩
  have a5 : y s - ε / 2 ≤ infOn y u t₀ := by
    refine le_csInf ⟨y u, u, ⟨le_rfl, h9.2.le⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    have a6 : |y v - y s| < ε / 2 := hosc ⟨h9.1.le.trans hv.1, hv.2.trans_lt ht₀w⟩
    have := (abs_lt.1 a6).1
    linarith
  linarith

end MoT.S34Z1PB
