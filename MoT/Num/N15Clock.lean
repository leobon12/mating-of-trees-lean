import MoT.S15A62

/-!
# 15.2 and 15.3: normalized counts along a decreasing clock (deterministic)

* `tail_limit`: finite measures on `[0,T]` whose tails `μ[v,∞)` converge to those of `ν` converge weakly.
* `timeOf lam`: the right inverse of a decreasing continuous clock `lam`.
* `sum_limit`: normalized sums over points `τ g` whose counts converge to the clock `lam` tend to `∫ u(timeOf lam s) ds` over `(0, lam 0)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

/-- The Riemann sum of `u` for `μ`, with `n` cells of length `T/n`. -/
def cellSum (μ : Measure ℝ) (u : ℝ → ℝ) (d : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, u (i * d) * (μ.real (Ici (i * d)) - μ.real (Ici ((i + 1 : ℕ) * d)))

/-- The integral is near the Riemann sum if `u` varies by at most `η` on a cell. -/
theorem cellSum_close {μ : Measure ℝ} [IsFiniteMeasure μ] {u : ℝ → ℝ} (hu : Continuous u) {d η : ℝ} (hd : 0 < d) {n : ℕ}
    (hs : μ (Ico 0 (n * d))ᶜ = 0) (hη : ∀ x ∈ Icc 0 (n * d), ∀ y ∈ Icc 0 (n * d), |x - y| ≤ d → |u x - u y| ≤ η) :
    |∫ x, u x ∂μ - cellSum μ u d n| ≤ η * μ.real univ := by
  have key : ∀ m ≤ n, IntegrableOn u (Ico 0 (m * d)) μ ∧ |∫ x in Ico 0 (m * d), u x ∂μ - cellSum μ u d m| ≤ η * μ.real (Ico 0 (m * d)) := by
    intro m
    induction m with
    | zero => intro _; simp [cellSum]
    | succ m ih =>
      intro hm
      obtain ⟨i1, h1⟩ := ih (by omega)
      have hm0 : (0 : ℝ) ≤ m * d := by positivity
      have hlt : (m : ℝ) * d ≤ (m + 1 : ℕ) * d := by push_cast; nlinarith
      have hle : ((m + 1 : ℕ) : ℝ) * d ≤ n * d := by have : ((m + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hm
                                                     nlinarith
      have e : Ico (0 : ℝ) ((m + 1 : ℕ) * d) = Ico 0 (m * d) ∪ Ico (m * d) ((m + 1 : ℕ) * d) := (Ico_union_Ico_eq_Ico hm0 hlt).symm
      have hdj : Disjoint (Ico (0 : ℝ) (m * d)) (Ico (m * d) ((m + 1 : ℕ) * d)) :=
        disjoint_left.2 fun x h h' => (h.2.trans_le h'.1).false
      have i2 : IntegrableOn u (Ico (m * d) ((m + 1 : ℕ) * d)) μ :=
        (hu.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
      refine ⟨by rw [e]; exact i1.union i2, ?_⟩
      have e2 : μ.real (Ico (m * d) ((m + 1 : ℕ) * d)) = μ.real (Ici (m * d)) - μ.real (Ici ((m + 1 : ℕ) * d)) := by
        rw [← measureReal_sdiff (Ici_subset_Ici.2 hlt) measurableSet_Ici]
        congr 1; ext x; simp
      have h2 : |∫ x in Ico (m * d) ((m + 1 : ℕ) * d), u x ∂μ - u (m * d) * μ.real (Ico (m * d) ((m + 1 : ℕ) * d))| ≤
          η * μ.real (Ico (m * d) ((m + 1 : ℕ) * d)) := by
        have i3 : IntegrableOn (fun _ : ℝ => u (m * d)) (Ico (m * d) ((m + 1 : ℕ) * d)) μ := integrableOn_const (measure_ne_top _ _)
        have e3 : u (m * d) * μ.real (Ico (m * d) ((m + 1 : ℕ) * d)) = ∫ _ in Ico (m * d) ((m + 1 : ℕ) * d), u (m * d) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
        rw [e3, ← integral_sub i2 i3]
        refine norm_setIntegral_le_of_norm_le_const (μ := μ) (f := fun x => u x - u (m * d)) (measure_lt_top μ _) fun x hx => ?_
        refine hη x ⟨hm0.trans hx.1, hx.2.le.trans hle⟩ _ ⟨hm0, hlt.trans hle⟩ ?_
        rw [abs_of_nonneg (sub_nonneg.2 hx.1)]
        have := hx.2
        push_cast at this; linarith
      have e4 : cellSum μ u d (m + 1) = cellSum μ u d m + u (m * d) * μ.real (Ico (m * d) ((m + 1 : ℕ) * d)) := by
        unfold cellSum; rw [Finset.sum_range_succ, e2]
      rw [e, setIntegral_union hdj measurableSet_Ico i1 i2, measureReal_union hdj measurableSet_Ico, e4]
      have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      exact abs_le.2 ⟨by linarith [a1.1, a2.1], by linarith [a1.2, a2.2]⟩
  obtain ⟨-, h⟩ := key n le_rfl
  have e : μ.restrict (Ico 0 (n * d)) = μ := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hs)
  have e' : μ.real (Ico 0 (n * d)) = μ.real univ := by
    rw [measureReal_def, measureReal_def, ← Measure.restrict_apply_univ, e]
  rwa [e, e'] at h

/-- **Convergence of the tails gives weak convergence.** -/
theorem tail_limit {ι : Type} {l : Filter ι} {μ : ι → Measure ℝ} {ν : Measure ℝ} [∀ i, IsFiniteMeasure (μ i)] [IsFiniteMeasure ν] {T : ℝ} (hT : 0 ≤ T)
    (hμ : ∀ i, μ i (Icc 0 T)ᶜ = 0) (hν : ν (Icc 0 T)ᶜ = 0) (h : ∀ v, Tendsto (fun i => (μ i).real (Ici v)) l (𝓝 (ν.real (Ici v)))) {u : ℝ → ℝ}
    (hu : Continuous u) : Tendsto (fun i => ∫ x, u x ∂μ i) l (𝓝 (∫ x, u x ∂ν)) := by
  have hun : ∀ m : Measure ℝ, m (Icc 0 T)ᶜ = 0 → m.real univ = m.real (Ici 0) := fun m hm => by
    refine measureReal_congr (ae_eq_set.2 ⟨?_, by simp⟩)
    refine measure_mono_null ?_ hm
    exact fun x hx h' => hx.2 h'.1
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K := ν.real univ + 1 with hK
  have hK0 : 0 < K := by have := measureReal_nonneg (μ := ν) (s := univ); linarith
  set η := ε / (4 * K) with hη
  have hη0 : 0 < η := by positivity
  have hT1 : 0 < T + 1 := by linarith
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.uniformContinuousOn_iff_le.1 (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc 0 (T + 1)) hu.continuousOn) η hη0
  obtain ⟨n, hn⟩ := exists_nat_gt ((T + 1) / ρ)
  have hn0 : (0 : ℝ) < n := (div_pos hT1 hρ).trans hn
  set d := (T + 1) / n with hd
  have hd0 : 0 < d := div_pos hT1 hn0
  have hnd : n * d = T + 1 := by rw [hd]; field_simp
  have hdρ : d ≤ ρ := by
    rw [hd, div_le_iff₀ hn0]
    exact ((div_lt_iff₀ hρ).1 hn).le.trans_eq (mul_comm _ _)
  have hosc : ∀ x ∈ Icc 0 (n * d), ∀ y ∈ Icc 0 (n * d), |x - y| ≤ d → |u x - u y| ≤ η := fun x hx y hy hxy => by
    rw [hnd] at hx hy; exact hρ' x hx y hy (hxy.trans hdρ)
  have hsup : ∀ m : Measure ℝ, m (Icc 0 T)ᶜ = 0 → m (Ico 0 (n * d))ᶜ = 0 := fun m hm => by
    refine measure_mono_null (compl_subset_compl.2 fun x hx => ⟨hx.1, ?_⟩) hm
    rw [hnd]; linarith [hx.2]
  have h1 : Tendsto (fun i => cellSum (μ i) u d n) l (𝓝 (cellSum ν u d n)) := by
    unfold cellSum
    exact tendsto_finsetSum _ fun i _ => ((h _).sub (h _)).const_mul _
  have h2 : ∀ᶠ i in l, (μ i).real univ < K := by
    have h3 := h 0
    rw [← hun ν hν] at h3
    refine (h3.eventually (gt_mem_nhds (show ν.real univ < K by linarith))).mono fun i hi => ?_
    rwa [hun _ (hμ i)]
  filter_upwards [Metric.tendsto_nhds.1 h1 (ε / 4) (by positivity), h2] with i h3 h4
  have a1 := cellSum_close hu hd0 (hsup _ (hμ i)) hosc
  have a2 := cellSum_close hu hd0 (hsup _ hν) hosc
  have b1 : η * (μ i).real univ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left h4.le hη0.le).trans_eq ?_
    rw [hη]; field_simp
  have b2 : η * ν.real univ ≤ ε / 4 := by
    refine (mul_le_mul_of_nonneg_left (show ν.real univ ≤ K by linarith) hη0.le).trans_eq ?_
    rw [hη]; field_simp
  rw [Real.dist_eq] at h3 ⊢
  have c1 := abs_le.1 a1
  have c2 := abs_le.1 a2
  have c3 := abs_lt.1 h3
  exact abs_lt.2 ⟨by linarith [c1.1, c2.2, c3.1], by linarith [c1.2, c2.1, c3.2]⟩

/-! ### The inverse of a decreasing clock -/

/-- The first time at which the clock is at most `s`. -/
def timeOf (lam : ℝ≥0 → ℝ≥0) (s : ℝ) : ℝ≥0 := sInf {t | (lam t : ℝ) ≤ max s 0}

section Inv

variable {lam : ℝ≥0 → ℝ≥0} {T : ℝ≥0} (hc : Continuous lam) (ha : Antitone lam) (h0 : lam T = 0)
include h0

theorem timeOf_ne (s : ℝ) : {t | (lam t : ℝ) ≤ max s 0}.Nonempty := ⟨T, by rw [mem_ofPred_eq, h0]; exact le_max_right _ _⟩

/-- It is decreasing. -/
theorem timeOf_anti : Antitone (timeOf lam) := fun s _ h =>
  csInf_le_csInf (OrderBot.bddBelow _) (timeOf_ne h0 s) fun _ ht => le_trans ht (max_le_max_right 0 h)

theorem timeOf_meas : Measurable (timeOf lam) := (timeOf_anti h0).measurable

/-- The inverse stays before the end `T` of the clock. -/
theorem timeOf_le (s : ℝ) : timeOf lam s ≤ T := csInf_le (OrderBot.bddBelow _) (show (lam T : ℝ) ≤ _ by rw [h0]; exact le_max_right _ _)

include hc

/-- `timeOf lam` is a right inverse of the clock. -/
theorem timeOf_eq {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) : (lam (timeOf lam s) : ℝ) = s := by
  have hcl : IsClosed {t | (lam t : ℝ) ≤ max s 0} := isClosed_le (NNReal.continuous_coe.comp hc) continuous_const
  have h1 : (lam (timeOf lam s) : ℝ) ≤ max s 0 := hcl.csInf_mem (timeOf_ne h0 s) (OrderBot.bddBelow _)
  rw [max_eq_left hs.1.le] at h1
  refine le_antisymm h1 (not_lt.1 fun h2 => ?_)
  have hp : 0 < timeOf lam s := pos_iff_ne_zero.2 fun e => by rw [e] at h2; exact (h2.trans hs.2).false
  have h3 : ∀ᶠ t in 𝓝 (timeOf lam s), (lam t : ℝ) < s := (NNReal.continuous_coe.comp hc).continuousAt.eventually (gt_mem_nhds h2)
  have : (𝓝[<] timeOf lam s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hp⟩
  obtain ⟨t, ht, h4⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hp)).exists
  have h5 : timeOf lam s ≤ t := csInf_le (OrderBot.bddBelow _) (show t ∈ {t | (lam t : ℝ) ≤ max s 0} from ht.le.trans (le_max_left _ _))
  exact h5.not_gt h4.2

include ha

/-- When it is at or after `v`. -/
theorem timeOf_ge {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) {v : ℝ≥0} : v ≤ timeOf lam s ↔ s ≤ lam v ∧ (s = lam v → v ≤ timeOf lam s) := by
  constructor
  · intro h
    refine ⟨?_, fun _ => h⟩
    have h1 : (lam (timeOf lam s) : ℝ) ≤ lam v := NNReal.coe_le_coe.2 (ha h)
    rwa [timeOf_eq hc h0 hs] at h1
  · rintro ⟨h1, h2⟩
    by_contra! h3
    have h4 : (lam v : ℝ) ≤ lam (timeOf lam s) := NNReal.coe_le_coe.2 (ha h3.le)
    rw [timeOf_eq hc h0 hs] at h4
    exact h3.not_ge (h2 (le_antisymm h1 h4))

/-- The labels whose time is at or after `v`. -/
theorem timeOf_tail (v : ℝ≥0) : (volume.restrict (Ioo 0 (lam 0 : ℝ))).real {s | v ≤ timeOf lam s} = lam v := by
  have h1 : (volume.restrict (Ioo 0 (lam 0 : ℝ))) {s | v ≤ timeOf lam s} = volume (Ioo (0 : ℝ) (lam v)) := by
    rw [Measure.restrict_apply (measurableSet_le measurable_const (timeOf_meas h0))]
    refine measure_congr ?_
    filter_upwards [Measure.ae_ne volume (lam v : ℝ)] with s hs
    refine propext ⟨fun h => ⟨h.2.1, lt_of_le_of_ne ((timeOf_ge hc ha h0 h.2).1 h.1).1 hs⟩, fun h => ?_⟩
    have h3 : s ∈ Ioo 0 (lam 0 : ℝ) := ⟨h.1, h.2.trans_le (NNReal.coe_le_coe.2 (ha bot_le))⟩
    exact ⟨(timeOf_ge hc ha h0 h3).2 ⟨h.2.le, fun e => absurd e hs⟩, h3⟩
  rw [measureReal_def, h1, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (lam v).coe_nonneg]

end Inv

/-- **Normalized sums over the points of a clock.** -/
theorem sum_limit {ι : Type} {τ : ι → ℝ≥0} {T : ℝ≥0} {lam : ℝ≥0 → ℝ≥0} (hc : Continuous lam) (ha : Antitone lam) (h0 : lam T = 0)
    (hτ : ∀ g, τ g ≤ T) {S : ℝ → Set ι} (hS : ∀ ε, 0 < ε → (S ε).Finite) {W : ℝ → ℝ} (hW : ∀ ε, 0 < ε → 0 < W ε)
    (hcnt : ∀ v ≤ T, Tendsto (fun ε => ({g | v ≤ τ g ∧ g ∈ S ε}.ncard : ℝ) / W ε) (𝓝[>] 0) (𝓝 (lam v))) {u : ℝ → ℝ} (hu : Continuous u) :
    Tendsto (fun ε => (W ε)⁻¹ * ∑' g : S ε, u (τ g)) (𝓝[>] 0) (𝓝 (∫ s in Ioo 0 (lam 0 : ℝ), u (timeOf lam s))) := by
  let F : ℝ → Finset ι := fun ε => if h : 0 < ε then (hS ε h).toFinset else ∅
  have hF : ∀ ε, 0 < ε → ∀ g, g ∈ F ε ↔ g ∈ S ε := fun ε hε g => by simp [F, hε]
  let μ : ℝ → Measure ℝ := fun ε => ∑ g ∈ F ε, ENNReal.ofReal (W ε)⁻¹ • Measure.dirac (τ g : ℝ)
  have hfin : ∀ ε, IsFiniteMeasure (μ ε) := fun ε => ⟨by
    simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.ofReal_lt_top⟩
  let ν : Measure ℝ := (volume.restrict (Ioo 0 (lam 0 : ℝ))).map fun s => (timeOf lam s : ℝ)
  have hm : Measurable fun s => (timeOf lam s : ℝ) := measurable_coe_nnreal_real.comp (timeOf_meas h0)
  have : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have h := tail_limit (l := 𝓝[>] (0 : ℝ)) (μ := μ) (ν := ν) (T := T) T.2 (fun ε => ?_) ?_ (fun v => ?_) hu
  · have e2 : ∫ x, u x ∂ν = ∫ s in Ioo 0 (lam 0 : ℝ), u (timeOf lam s) := integral_map hm.aemeasurable hu.aestronglyMeasurable
    rw [e2] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε : 0 < ε := hε
    have e3 : ∫ x, u x ∂μ ε = ∑ g ∈ F ε, (W ε)⁻¹ * u (τ g) := by
      show ∫ x, u x ∂(∑ g ∈ F ε, ENNReal.ofReal (W ε)⁻¹ • Measure.dirac (τ g : ℝ)) = _
      rw [integral_finsetSum_measure fun g _ => (integrable_dirac (by finiteness)).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (inv_nonneg.2 (hW ε hε).le), smul_eq_mul]
    rw [e3, ← Finset.mul_sum]
    congr 1
    have e4 : S ε = ↑(F ε) := by ext g; exact (hF ε hε g).symm
    rw [e4]
    exact (Finset.tsum_subtype (F ε) fun g => u (τ g)).symm
  · simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [Measure.dirac_apply' _ measurableSet_Icc.compl, indicator_of_notMem, mul_zero]
    exact fun h' => h' ⟨(τ g).2, NNReal.coe_le_coe.2 (hτ g)⟩
  · rw [Measure.map_apply hm measurableSet_Icc.compl]
    refine measure_mono_null (t := ∅) (fun s hs => hs ⟨(timeOf lam s).2, NNReal.coe_le_coe.2 (timeOf_le h0 s)⟩) measure_empty
  · have e5 : ∀ ε, 0 < ε → (μ ε).real (Ici v) = ({g | v.toNNReal ≤ τ g ∧ g ∈ S ε}.ncard : ℝ) / W ε := fun ε hε => by
      have e6 : μ ε (Ici v) = ((F ε).filter fun g => v.toNNReal ≤ τ g).card * ENNReal.ofReal (W ε)⁻¹ := by
        simp only [μ, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul]
        rw [← nsmul_eq_mul, ← Finset.sum_const, Finset.sum_filter]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Measure.dirac_apply' _ measurableSet_Ici]
        by_cases hg : v.toNNReal ≤ τ g
        · rw [ite_eq_left hg, indicator_of_mem (show (τ g : ℝ) ∈ Ici v from Real.toNNReal_le_iff_le_coe.1 hg)]; simp
        · rw [ite_eq_right hg, indicator_of_notMem (show (τ g : ℝ) ∉ Ici v from fun h' => hg (Real.toNNReal_le_iff_le_coe.2 h')), mul_zero]
      have e7 : {g | v.toNNReal ≤ τ g ∧ g ∈ S ε} = ↑((F ε).filter fun g => v.toNNReal ≤ τ g) := by
        ext g; simp [hF ε hε, and_comm]
      rw [measureReal_def, e6, e7, ncard_coe_finset, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 (hW ε hε).le), ENNReal.toReal_natCast,
        div_eq_mul_inv]
    have e8 : ν.real (Ici v) = lam v.toNNReal := by
      rw [← timeOf_tail hc ha h0 v.toNNReal, measureReal_def, Measure.map_apply hm measurableSet_Ici, measureReal_def]
      congr 2; ext s
      exact Real.toNNReal_le_iff_le_coe.symm
    rw [e8]
    refine Tendsto.congr' (eventually_mem_nhdsWithin.mono fun ε hε => (e5 ε hε).symm) ?_
    by_cases hv : v.toNNReal ≤ T
    · exact hcnt _ hv
    · have e9 : lam v.toNNReal = 0 := le_antisymm (h0 ▸ ha (not_le.1 hv).le) bot_le
      rw [e9]
      refine tendsto_const_nhds.congr fun ε => ?_
      have : {g | v.toNNReal ≤ τ g ∧ g ∈ S ε} = ∅ := eq_empty_of_forall_notMem fun g hg => hv (hg.1.trans (hτ g))
      rw [this, ncard_empty]; simp

end MoT.Num.N15
