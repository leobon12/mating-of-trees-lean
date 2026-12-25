import MoT.Num.N23_5e_Laws
import MoT.Num.N23_5e_Chord
import MoT.Num.N23_5_length
import MoT.Num.N23_5_constantPos
import MoT.Num.N23_5_energy
import MoT.S03A2MA

/-! # 23.5, step e: the chaos of the plane field on the chord is not zero

`ConstantPos.pos_chaos` is for one fixed base and one test function. Here the base is the content of an independent random chord. It is
replaced by the finite measures `nb ρ K = (ρ K + 1)⁻¹ ρ|_K`, which depend on the chord in a Borel way, so that Fubini applies; countably many
test functions, one for each compact set of an exhaustion of `ℍ`, are enough. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

/-- The normalized base on `K`. -/
def nb (ρ : Measure ℂ) (K : Set ℂ) : Measure ℂ := (ρ K + 1)⁻¹ • ρ.restrict K

theorem nb_le (ρ : Measure ℂ) (K : Set ℂ) : nb ρ K ≤ ρ := by
  refine Measure.le_iff.2 fun s _ => ?_
  rw [nb, Measure.smul_apply, smul_eq_mul]
  calc (ρ K + 1)⁻¹ * ρ.restrict K s ≤ 1 * ρ s :=
        mul_le_mul' (ENNReal.inv_le_one.2 le_add_self) (Measure.restrict_apply_le _ _)
    _ = ρ s := one_mul _

theorem nb_univ (ρ : Measure ℂ) (K : Set ℂ) : nb ρ K univ ≤ 1 := by
  rw [nb, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)

theorem meas_nb {ρ : Curve → Measure ℂ} (hρ : Measurable ρ) {K : Set ℂ} (hK : MeasurableSet K) : Measurable fun c => nb (ρ c) K := by
  have mm : Measurable fun a => ρ a K := (Measure.measurable_coe hK).comp hρ
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [nb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  exact ((mm.add measurable_const).inv).mul ((Measure.measurable_coe (hs.inter hK)).comp hρ)

theorem energy_mono {ρ ρ' : Measure ℂ} (h : ρ' ≤ ρ) {p : ℝ} (H : HasFiniteEnergy ρ p) : HasFiniteEnergy ρ' p := fun K hKH hK =>
  (lintegral_mono' (Measure.restrict_mono subset_rfl h) fun _ => lintegral_mono' (Measure.restrict_mono subset_rfl h) le_rfl).trans_lt
    (H K hKH hK)

/-- The integral of `F` against the approximation. -/
theorem lint_chaos (γ : ℝ) (g : PlaneField) (ρ : Measure ℂ) (j : ℕ) {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ z, F z ∂chaosSeq γ g ρ j =
      ∫⁻ z, ENNReal.ofReal ((S03A2.areaS (γ / 2)).den (restrictField hWin g) (2 ^ j) z) * F z ∂ρ := by
  have h := ChartAux.den_eq γ (restrictField hWin g) ρ MeasurableSet.univ j
  rw [Measure.restrict_univ, Measure.restrict_univ] at h
  rw [N23.chaosSeq_eq, h]
  exact lintegral_withDensity_eq_lintegral_mul _ ((S03A2.areaS (γ / 2)).meas_den _ _).ennreal_ofReal hF

/-- One test function: where it charges the base, the integrals over the approximations do not tend to zero. -/
theorem pos_one {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (κ : Measure Curve) [IsProbabilityMeasure κ] {ρ : Curve → Measure ℂ} (hρ : Measurable ρ)
    (he : ∀ᵐ c ∂κ, ∃ p, γ ^ 2 / 4 < p ∧ HasFiniteEnergy (ρ c) p) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) {f : ℂ → ℝ}
    (hf : Continuous f) (hf0 : ∀ z, 0 ≤ f z) (hf1 : ∀ z, f z ≤ 1) (hfK : ∀ z, z ∉ K → f z = 0) :
    ∀ᵐ y ∂planeGFF.prod κ, 0 < ∫⁻ z, ENNReal.ofReal (f z) ∂nb (ρ y.2) K →
      ¬ Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (f z) ∂chaosSeq γ y.1 (nb (ρ y.2) K) j) atTop (𝓝 0) := by
  have mf : Measurable fun z => ENNReal.ofReal (f z) := hf.measurable.ennreal_ofReal
  have mk := meas_nb hρ hK.measurableSet
  let k : Kernel (Curve × PlaneField) ℂ := ⟨fun q => nb (ρ q.1) K, mk.comp measurable_fst⟩
  have : IsFiniteKernel k := ⟨⟨1, ENNReal.one_lt_top, fun q => nb_univ _ _⟩⟩
  have mX : ∀ j, Measurable fun q : Curve × PlaneField => ∫⁻ z, ENNReal.ofReal (f z) ∂chaosSeq γ q.2 (nb (ρ q.1) K) j := fun j => by
    simp only [lint_chaos γ _ _ j mf]
    refine Measurable.lintegral_kernel_prod_right (κ := k) (f := fun (q : Curve × PlaneField) z =>
      ENNReal.ofReal ((S03A2.areaS (γ / 2)).den (restrictField hWin q.2) (2 ^ j) z) * ENNReal.ofReal (f z)) ?_
    refine Measurable.mul ?_ (mf.comp measurable_snd)
    exact (((S03A2.areaS (γ / 2)).meas_den2 hWin (2 ^ j)).comp (((Lib.N2_3R.measurable_restrictField le_top).comp
      (measurable_snd.comp measurable_fst)).prodMk measurable_snd)).ennreal_ofReal
  have mp : Measurable fun q : Curve × PlaneField => ∫⁻ z, ENNReal.ofReal (f z) ∂nb (ρ q.1) K :=
    (Measure.measurable_lintegral mf).comp (mk.comp measurable_fst)
  have main : ∀ᵐ q ∂κ.prod planeGFF, 0 < ∫⁻ z, ENNReal.ofReal (f z) ∂nb (ρ q.1) K →
      ¬ Tendsto (fun j => ∫⁻ z, ENNReal.ofReal (f z) ∂chaosSeq γ q.2 (nb (ρ q.1) K) j) atTop (𝓝 0) := by
    refine (Measure.ae_prod_iff_ae_ae ((mp measurableSet_Ioi).himp (measurableSet_tendsto _ mX).compl)).2 ?_
    filter_upwards [he] with c ⟨p, hp, hE⟩
    by_cases hc : 0 < ∫⁻ z, ENNReal.ofReal (f z) ∂nb (ρ c) K
    swap
    · exact ae_of_all _ fun _ h => absurd h hc
    have hi : ∀ ν : Measure ℂ, ∫ z, f z ∂ν = (∫⁻ z, ENNReal.ofReal (f z) ∂ν).toReal := fun ν =>
      integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf0) hf.aestronglyMeasurable
    have hlt : ∫⁻ z, ENNReal.ofReal (f z) ∂nb (ρ c) K < ⊤ := by
      refine (lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hf1 z)).trans_lt ?_
      rw [lintegral_const, ENNReal.ofReal_one, one_mul]
      exact (nb_univ _ _).trans_lt ENNReal.one_lt_top
    have hpos : 0 < ∫ z, f z ∂nb (ρ c) K := by rw [hi]; exact ENNReal.toReal_pos hc.ne' hlt.ne
    filter_upwards [ConstantPos.pos_chaos γ hγ (nb (ρ c) K) p hp (energy_mono (nb_le _ _) hE) K hK hKH f hf hf0 hfK 1
      (by simpa using hf1) hpos] with g ⟨l, hl, hlim⟩ _ h0
    simp only [hi] at hlim
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    exact hl.ne' (tendsto_nhds_unique hlim h1)
  exact (Measure.measurePreserving_swap (μ := planeGFF) (ν := κ)).quasiMeasurePreserving.ae main

/-- **The chaos of the plane field on the chord is not zero.** -/
theorem chaos_ne_zero {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {m : Curve → Measure ℝ} (hm : IsChordContent γ m) :
    ∀ᵐ y ∂planeGFF.prod (adjLaw (γ ^ 2) 0 0), ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosSeq γ y.1 ((m y.2).map (point y.2))) M → M ≠ 0 := by
  have := prob_chord hγ
  obtain ⟨ρ, hρ, hρm⟩ := Piece.measurable_content_image γ m hm.1 hm.2.1
  have hγ1 : γ ^ 2 / 4 < 1 := by nlinarith [hγ.1, hγ.2]
  have hd : (1 : ℝ) < dim γ := by have := pow_pos hγ.1 2; unfold dim; linarith
  have hE : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, HasFiniteEnergy (ρ c) 1 := by
    filter_upwards [Piece.n23_5_energy γ hγ m hm, hρm] with c h1 h2
    rw [h2]; exact h1 1 one_pos hd
  have hb : ∀ n : ℕ, ∃ f : ℂ → ℝ, Continuous f ∧ (∀ z, 0 ≤ f z) ∧ (∀ z, f z ≤ 1) ∧ HasCompactSupport f ∧ tsupport f ⊆ IGBlueprint.H ∧
      ∀ z ∈ ChartAux.exh n, f z = 1 := fun n => by
    obtain ⟨L, hL, hKL, hLH⟩ := exists_compact_between (ChartAux.exh_compact n) hWin.isOpen (ChartAux.exh_sub n)
    obtain ⟨φ, a1, a2, a3, a4⟩ := exists_continuous_one_zero_of_isCompact (ChartAux.exh_compact n)
      (isOpen_interior (s := L)).isClosed_compl (disjoint_compl_right_iff_subset.2 hKL)
    refine ⟨φ, φ.continuous, fun z => (a4 z).1, fun z => (a4 z).2, a3, ?_, fun z hz => a1 hz⟩
    refine (closure_minimal (fun z hz => ?_) hL.isClosed).trans hLH
    by_contra h
    exact hz (a2 fun h' => h (interior_subset h'))
  choose f f1 f2 f3 f4 f5 f6 using hb
  have hpos := ae_all_iff.2 fun n => pos_one hγ (adjLaw (γ ^ 2) 0 0) hρ (hE.mono fun c h => ⟨1, hγ1, h⟩) (f4 n).isCompact (f5 n) (f1 n)
    (f2 n) (f3 n) fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hsnd := Measure.quasiMeasurePreserving_snd (μ := planeGFF) (ν := adjLaw (γ ^ 2) 0 0)
  filter_upwards [hpos, hsnd.ae hρm, hsnd.ae hE, hsnd.ae hm.2.1, hsnd.ae (Piece.ae_openChord γ hγ)] with y hy h1 h2 h3 h4 M hM h0
  rw [← h1] at hM
  subst h0
  have hpt := measurable_point y.2
  -- the base charges one of the compact sets
  obtain ⟨n, hn⟩ : ∃ n, 0 < ρ y.2 (ChartAux.exh n) := by
    by_contra hcon
    push Not at hcon
    have h5 : ∀ n, m y.2 (point y.2 ⁻¹' ChartAux.exh n) = 0 := fun n => by
      rw [← Measure.map_apply hpt (ChartAux.exh_compact n).measurableSet, ← h1]
      exact le_antisymm (hcon n) zero_le
    have h6 : Icc (1 / 4 : ℝ) (1 / 2) ⊆ ⋃ n, point y.2 ⁻¹' ChartAux.exh n := fun t ht => by
      have ht' : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have h7 : y.2.run t ∈ half := h4.inside ⟨t, ht', rfl⟩
      have h8 : point y.2 t ∈ IGBlueprint.H := by
        refine S13C0.pt_mem.1 ?_
        have h9 : pt (point y.2 t) = y.2.run t := Piece.pt_value fun h => Piece.pole_notMem_half' (h ▸ h7)
        rw [h9]; exact h7
      obtain ⟨n, hn⟩ := ChartAux.exh_cover isCompact_singleton (singleton_subset_iff.2 h8)
      exact mem_iUnion.2 ⟨n, hn rfl⟩
    exact (h3.full (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)).ne'
      (measure_mono_null h6 (measure_iUnion_null h5))
  have hfin : ∀ K, IsCompact K → K ⊆ IGBlueprint.H → ρ y.2 K < ⊤ := fun K => Chaos.fin_of_energy _ 1 one_pos h2 K
  have hK := (f4 n).isCompact
  have mf : Measurable fun z => ENNReal.ofReal (f n z) := (f1 n).measurable.ennreal_ofReal
  refine hy n ?_ ?_
  · refine lt_of_lt_of_le ?_ (setLIntegral_le_lintegral (ChartAux.exh n) _)
    rw [setLIntegral_congr_fun (ChartAux.exh_compact n).measurableSet (g := fun _ => 1) fun z hz => by
      simp only [f6 n z hz, ENNReal.ofReal_one], setLIntegral_one, nb, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply (ChartAux.exh_compact n).measurableSet]
    refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 (ENNReal.add_ne_top.2 ⟨(hfin _ hK (f5 n)).ne, ENNReal.one_ne_top⟩)) ?_
    rw [inter_eq_left.2 fun z hz => subset_tsupport _ (by rw [Function.mem_support, f6 n z hz]; exact one_ne_zero)]
    exact hn.ne'
  · have h5 := hM.2.2 (f n) (f1 n) (f4 n) (f5 n)
    rw [integral_zero_measure] at h5
    have h6 := (ENNReal.continuous_ofReal.tendsto 0).comp h5
    rw [ENNReal.ofReal_zero] at h6
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h6 (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [Chaos.chaos_locFin γ (ρ y.2) y.1 _ hK (f5 n) (hfin _ hK (f5 n))] with j hj
    show _ ≤ ENNReal.ofReal (∫ z, f n z ∂chaosSeq γ y.1 (ρ y.2) j)
    rw [ofReal_integral_eq_lintegral_ofReal (S03A2.integrable_cc (f1 n) (f4 n) subset_rfl hj) (ae_of_all _ (f2 n)),
      lint_chaos γ _ _ j mf, lint_chaos γ _ _ j mf]
    exact lintegral_mono' (nb_le _ _) le_rfl

end MoT.N23.ChordChaos
