import MoT.S33P3CB

/-!
# Piece 33.P3c, part D: the perimeters of the closed beads, and the process of a list (deterministic)

`wts τ l`: the measure on the times with the mass `l_i` at `τ_i`. Its distribution function is right continuous with left limits and jumps by the
masses (`dist_cadlag`, `dist_jump`). `comp_list`: the process of the list of the circle disks and of the beads is `W_u + ∑_{τ_i ≤ u} l_i`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3C

open MoT.Lev MoT.S33J1
open MoT.Pf.S27_F1 (un mm Sn Phi lab_apply un_pos un_anti)

/-! ## Distribution functions -/

section dist
variable {ρ : Measure ℝ≥0}

theorem dist_mono (h : ∀ t, ρ (Iic t) ≠ ⊤) : Monotone fun t => (ρ (Iic t)).toReal := fun _ b hab =>
  ENNReal.toReal_mono (h b) (measure_mono (Iic_subset_Iic.2 hab))

theorem dist_cadlag (h : ∀ t, ρ (Iic t) ≠ ⊤) : IsCadlag fun t => (ρ (Iic t)).toReal := by
  refine ⟨fun a => ?_, fun a => ⟨_, (dist_mono h).tendsto_leftLim a⟩⟩
  have h1 := tendsto_measure_biInter_gt (μ := ρ) (s := fun r : ℝ≥0 => Iic r) (a := a)
    (fun _ _ => measurableSet_Iic.nullMeasurableSet) (fun _ _ _ hij => Iic_subset_Iic.2 hij) ⟨a + 1, lt_add_one a, h _⟩
  have h2 : ⋂ r > a, Iic r = Iic a := by
    ext x
    simp only [mem_iInter, mem_Iic]
    exact ⟨fun hx => le_of_forall_gt_imp_ge_of_dense hx, fun hx r hr => hx.trans hr.le⟩
  rw [h2] at h1
  exact (ENNReal.tendsto_toReal (h a)).comp h1

theorem dist_jump (h : ∀ t, ρ (Iic t) ≠ ⊤) {s : ℝ≥0} (hs : s ≠ 0) : jump (fun t => (ρ (Iic t)).toReal) s = (ρ {s}).toReal := by
  have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hs⟩
  have hsplit : ρ (Iic s) = ρ (Iio s) + ρ {s} := by rw [← measure_union (by simp) (measurableSet_singleton _), Iio_union_right]
  have hIio : ρ (Iio s) ≠ ⊤ := ne_top_of_le_ne_top (h s) (measure_mono Iio_subset_Iic_self)
  have hs1 : ρ {s} ≠ ⊤ := ne_top_of_le_ne_top (h s) (measure_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl)))
  have hL : Function.leftLim (fun t => (ρ (Iic t)).toReal) s = (ρ (Iio s)).toReal := by
    obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto' (pos_iff_ne_zero.2 hs)
    have h1 : Tendsto (fun k => (ρ (Iic (u k))).toReal) atTop (𝓝 (Function.leftLim (fun t => (ρ (Iic t)).toReal) s)) :=
      ((dist_mono h).tendsto_leftLim s).comp (tendsto_nhdsWithin_iff.2 ⟨hu3, Eventually.of_forall fun k => (hu2 k).2⟩)
    have h2 : ⋃ k, Iic (u k) = Iio s := by
      ext x
      simp only [mem_iUnion, mem_Iic, mem_Iio]
      refine ⟨fun ⟨k, hk⟩ => hk.trans_lt (hu2 k).2, fun hx => ?_⟩
      obtain ⟨k, hk⟩ := (hu3.eventually (eventually_gt_nhds hx)).exists
      exact ⟨k, hk.le⟩
    have h3 := tendsto_measure_iUnion_atTop (μ := ρ) (s := fun k => Iic (u k)) (fun _ _ h => Iic_subset_Iic.2 (hu1.monotone h))
    rw [h2] at h3
    exact tendsto_nhds_unique h1 ((ENNReal.tendsto_toReal hIio).comp h3)
  rw [jump, hL, hsplit, ENNReal.toReal_add hIio hs1]
  ring

end dist

/-! ## Weighted points -/

section points
variable {ι : Type} (τ : ι → ℝ≥0) (l : ι → ℝ)

/-- The mass `l_i` at the time `τ_i`. -/
def wts : Measure ℝ≥0 := Measure.sum fun i => ENNReal.ofReal (l i) • Measure.dirac (τ i)

theorem wts_apply {I : Set ℝ≥0} (hI : MeasurableSet I) : wts τ l I = ∑' i, if τ i ∈ I then ENNReal.ofReal (l i) else 0 := by
  rw [wts, Measure.sum_apply _ hI]
  refine tsum_congr fun i => ?_
  rw [Measure.smul_apply, Measure.dirac_apply' _ hI, smul_eq_mul, indicator_apply]
  split_ifs <;> simp

/-- The sums of the sizes `> 2^{-n}` increase to the sum of all sizes. -/
theorem lab_tendsto {I : Set ℝ≥0} (hI : MeasurableSet I) :
    Tendsto (fun n => labt (Measure.sum fun i => Measure.dirac (τ i, l i)) n I) atTop (𝓝 (wts τ l I)) := by
  set σ : Measure (ℝ≥0 × ℝ) := (Measure.sum fun i => Measure.dirac (τ i, l i)).withDensity fun q => ENNReal.ofReal q.2 with hσ
  have h1 : ∀ B : Set ℝ, MeasurableSet B → σ (I ×ˢ B) = ∑' i, if τ i ∈ I ∧ l i ∈ B then ENNReal.ofReal (l i) else 0 := fun B hB => by
    have hA : MeasurableSet (I ×ˢ B) := hI.prod hB
    have hm : Measurable fun q : ℝ≥0 × ℝ => ENNReal.ofReal q.2 := measurable_snd.ennreal_ofReal
    rw [hσ, withDensity_apply _ hA, ← lintegral_indicator hA, lintegral_sum_measure]
    refine tsum_congr fun i => ?_
    rw [lintegral_dirac' _ (hm.indicator hA), indicator_apply]
    rfl
  have h2 := tendsto_measure_iUnion_atTop (μ := σ) (s := fun n => I ×ˢ Ioi (un n)) fun m n h => prod_mono subset_rfl (Ioi_subset_Ioi (un_anti h))
  have h3 : ⋃ n, I ×ˢ Ioi (un n) = I ×ˢ Ioi (0 : ℝ) := by
    have h4 : Tendsto un atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    ext ⟨a, b⟩
    simp only [mem_iUnion, mem_prod, mem_Ioi]
    refine ⟨fun ⟨n, h1, h2⟩ => ⟨h1, (un_pos n).trans h2⟩, fun ⟨h1, h2⟩ => ?_⟩
    obtain ⟨n, hn⟩ := (h4.eventually_lt_const h2).exists
    exact ⟨n, h1, hn⟩
  have h5 : σ (I ×ˢ Ioi (0 : ℝ)) = wts τ l I := by
    rw [h1 _ measurableSet_Ioi, wts_apply τ l hI]
    refine tsum_congr fun i => ?_
    by_cases h : 0 < l i
    · simp [h]
    · simp [h, ENNReal.ofReal_eq_zero.2 (not_lt.1 h)]
  rw [h3, h5] at h2
  refine h2.congr fun n => ?_
  rw [Function.comp_apply, labt, lab_apply _ n hI, hσ, withDensity_apply _ (hI.prod measurableSet_Ioi)]

end points

/-! ## The process of a list -/

section list
variable {𝓓 : Type} [MeasurableSpace 𝓓] {p : ℝ}

theorem comp_eq (p : ℝ) (N : Measure (ℝ≥0 × ℝ × 𝓓)) (t : ℝ≥0) : Zip.compPath p N t = Phi 1 p (N.map fun q => (q.1, q.2.1)) t := by
  unfold Zip.compPath Phi
  congr 1
  funext n
  have hπ : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1) := by fun_prop
  have hm : Measurable fun q : ℝ≥0 × ℝ => ENNReal.ofReal q.2 := measurable_snd.ennreal_ofReal
  have hA : MeasurableSet (Iic t ×ˢ Ioi (un n)) := measurableSet_Iic.prod measurableSet_Ioi
  have hs : {q : ℝ≥0 × ℝ × 𝓓 | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} = (fun q : ℝ≥0 × ℝ × 𝓓 => (q.1, q.2.1)) ⁻¹' (Iic t ×ˢ Ioi (un n)) := by
    ext q; simp [un]
  rw [Sn, setLIntegral_map hA hm hπ, hs, integral_eq_lintegral_of_nonneg_ae]
  · unfold mm un; rw [one_mul]
  · refine (ae_restrict_iff' (hπ hA)).2 (Eventually.of_forall fun q hq => ?_)
    exact ((un_pos n).trans hq.2).le
  · exact (measurable_fst.comp measurable_snd).aestronglyMeasurable

variable {x : ℝ≥0 → ℝ} {ι : Type}

/-- **The process of the circle disks and the beads.** -/
theorem comp_list (H : Sums p x) (N : Measure (ℝ≥0 × ℝ × 𝓓)) (τ : ι → ℝ≥0) (l : ι → ℝ)
    (hN : N.map (fun q => (q.1, q.2.1)) = circ x + Measure.sum fun i => Measure.dirac (τ i, l i)) (hf : ∀ t, wts τ l (Iic t) ≠ ⊤) (t : ℝ≥0) :
    Zip.compPath p N t = Wp p x t + (wts τ l (Iic t)).toReal := by
  rw [comp_eq, hN]
  refine Tendsto.limUnder_eq ?_
  refine ((H.wp_tendsto t).add ((ENNReal.tendsto_toReal (hf t)).comp (lab_tendsto τ l measurableSet_Iic))).congr fun n => ?_
  have h1 : labt (Measure.sum fun i => Measure.dirac (τ i, l i)) n (Iic t) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (hf t) ?_
    rw [lab_points _ n measurableSet_Iic, wts_apply τ l measurableSet_Iic]
    refine ENNReal.tsum_le_tsum fun i => ?_
    by_cases h : τ i ∈ Iic t
    · rw [ite_eq_left h]; split_ifs <;> simp
    · simp [h]
  have h2 : labt (circ x + Measure.sum fun i => Measure.dirac (τ i, l i)) n (Iic t) =
      labt (circ x) n (Iic t) + labt (Measure.sum fun i => Measure.dirac (τ i, l i)) n (Iic t) := by
    rw [labt, labt, labt, lab_apply _ n measurableSet_Iic, lab_apply _ n measurableSet_Iic, lab_apply _ n measurableSet_Iic,
      Measure.restrict_add, lintegral_add_measure]
  rw [Function.comp_apply, Sn_eq, Sn_eq, h2, ENNReal.toReal_add (H.finc n t) h1]
  ring

end list

end MoT.S33P3C
