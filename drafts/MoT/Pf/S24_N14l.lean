import MoT.Pf.S24_N14k

/-!
# 24.N14, part (c): the limit law for fixed radial paths
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Anc
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction RealInnerProductSpace

namespace MoT.Pf.S24_N14

variable {n k l : ℕ} {Ω : Type*} [MeasurableSpace Ω]

/-- The observation together with the number `s`, as a vector. -/
def vec (o : Ix n k l → ℝ) (s : ℝ) : EuclideanSpace ℝ (Option (Ix n k l)) :=
  WithLp.toLp 2 fun j => j.elim s o

theorem inner_vec (o : Ix n k l → ℝ) (s : ℝ) (t : EuclideanSpace ℝ (Option (Ix n k l))) :
    ⟪vec o s, t⟫ = t none * s + ∑ j, t (some j) * o j := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  rfl

theorem meas_vec {X : Type*} [MeasurableSpace X] {P : Measure X} {o : X → Ix n k l → ℝ} {s : X → ℝ}
    (ho : Measurable o) (hs : AEMeasurable s P) : AEMeasurable (fun x => vec (o x) (s x)) P := by
  refine (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_iff.2 fun j => ?_)
  rcases j with _ | j
  · exact hs
  · exact ((measurable_pi_apply j).comp ho).aemeasurable

theorem char_map {ι X : Type*} [Fintype ι] [MeasurableSpace X] (ν : Measure X) {F : X → EuclideanSpace ℝ ι}
    (hF : AEMeasurable F ν) (t : EuclideanSpace ℝ ι) :
    charFun (ν.map F) t = ∫ x, Complex.exp (⟪F x, t⟫ * Complex.I) ∂ν := by
  rw [charFun_apply, integral_map hF]
  exact (by fun_prop : Continuous fun v : EuclideanSpace ℝ ι =>
    Complex.exp (⟪v, t⟫ * Complex.I)).aestronglyMeasurable

/-- The observation at the rescaled fields converges together with `s`, and becomes independent of it. -/
theorem obs_limit {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hPQ : P ≪ Q)
    {Y : Ω → HField} (hY : Measurable Y) (hμ : Q.map Y = gaussField hWin latH) [IsProbabilityMeasure (gaussField hWin latH)]
    {s : Ω → ℝ} (hs : AEMeasurable s P) (a : ℕ → ℝ) (ha : ∀ j, 0 < a j) (ha0 : Tendsto a atTop (𝓝 0))
    (hinv : ∀ b : ℝ, 0 < b → HasLawOn (gaussField hWin latH) (S03F1.comp hWin (mulChart b)) (gaussField hWin latH))
    {o : HField → Ix n k l → ℝ} (ho : Measurable o) [IsProbabilityMeasure (P.map s)] :
    TendstoInDistribution (fun j ω => vec (o (S03F1.comp hWin (mulChart (a j)) (Y ω))) (s ω)) atTop
      (fun q : HField × ℝ => vec (o q.1) q.2) (fun _ => P) ((gaussField hWin latH).prod (P.map s)) := by
  set μ := gaussField hWin latH with hμdef
  set T : ℕ → HField → HField := fun j => S03F1.comp hWin (mulChart (a j)) with hTdef
  have hT : ∀ j, MeasurePreserving (T j) μ μ := fun j => ⟨meas_dil (ha j), (hinv _ (ha j)).2⟩
  have hX : ∀ j, AEMeasurable (fun ω => vec (o (T j (Y ω))) (s ω)) P := fun j =>
    meas_vec (ho.comp ((hT j).measurable.comp hY)) hs
  have hZ : AEMeasurable (fun q : HField × ℝ => vec (o q.1) q.2) (μ.prod (P.map s)) :=
    meas_vec (ho.comp measurable_fst) measurable_snd.aemeasurable
  refine ⟨hX, hZ, ?_⟩
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t => ?_
  set G : HField → ℂ := fun h => Complex.exp ((∑ j, t (some j) * o h j : ℝ) * Complex.I) with hGdef
  set K : ℝ → ℂ := fun x => Complex.exp ((t none * x : ℝ) * Complex.I) with hKdef
  have hGm : Measurable G := by
    have : Measurable fun h => ∑ j, t (some j) * o h j :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul ((measurable_pi_apply j).comp ho)
    exact Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp this).mul_const _)
  have hKm : Measurable K :=
    Complex.measurable_exp.comp ((Complex.measurable_ofReal.comp (measurable_const.mul measurable_id)).mul_const _)
  have hexp : ∀ (o' : Ix n k l → ℝ) (x : ℝ),
      Complex.exp (⟪vec o' x, t⟫ * Complex.I)
        = Complex.exp ((∑ j, t (some j) * o' j : ℝ) * Complex.I) * K x := by
    intro o' x
    rw [hKdef, ← Complex.exp_add, inner_vec]
    congr 1
    push_cast
    ring
  have hlim : charFun ((μ.prod (P.map s)).map fun q : HField × ℝ => vec (o q.1) q.2) t
      = (∫ h, G h ∂μ) * ∫ ω, K (s ω) ∂P := by
    rw [char_map _ hZ]
    simp only [hexp]
    rw [integral_prod_mul G K, integral_map hs hKm.aestronglyMeasurable]
  have hj : ∀ j, charFun (P.map fun ω => vec (o (T j (Y ω))) (s ω)) t = ∫ ω, G (T j (Y ω)) * K (s ω) ∂P := by
    intro j
    rw [char_map _ (hX j)]
    simp only [hexp]
    rfl
  show Tendsto (fun j => charFun (P.map fun ω => vec (o (T j (Y ω))) (s ω)) t) atTop
    (𝓝 (charFun ((μ.prod (P.map s)).map fun q : HField × ℝ => vec (o q.1) q.2) t))
  rw [hlim]
  simp only [hj]
  have hKint : Integrable (fun ω => K (s ω)) P :=
    Integrable.of_bound (hKm.comp_aemeasurable hs).aestronglyMeasurable 1
      (ae_of_all _ fun ω => by rw [hKdef]; exact (Complex.norm_exp_ofReal_mul_I _).le)
  exact mix_sample hPQ hY μ hμ T hT (lat_chr a ha ha0 hinv) hGm
    (M := 1) (fun h => (Complex.norm_exp_ofReal_mul_I _).le) hKint

/-- For fixed radial paths the readings near the tag converge to the readings of the limit field. -/
theorem near_limit {Q P : Measure Ω} [IsProbabilityMeasure Q] [IsProbabilityMeasure P] (hPQ : P ≪ Q)
    {Y : Ω → HField} (hY : Measurable Y) (hμ : Q.map Y = gaussField hWin latH) [IsProbabilityMeasure (gaussField hWin latH)]
    {s : Ω → ℝ} (hs : AEMeasurable s P) {γ : ℝ} (hγ : 0 ≤ γ) (m : ℝ) {c : Two} (hc : Fine2 c)
    (hA : Measurable (qArea γ : HField → Measure ℂ)) (hL : Measurable (qLen γ : HField → Measure ℝ))
    (hAR : ∀ᵐ h ∂gaussField hWin latH, AreaRule γ hWin h)
    (hlp : ∀ v : ℝ, 0 ≤ v → ∀ᵐ h ∂gaussField hWin latH, ∀ t : ℝ, 0 ≤ t → ∀ w : ℂ → ℝ,
      ContinuousOn w (points hWin ∪ onLine {0}ᶜ) → (Measurable fun x : ℝ => w x) →
      Len γ (h + regular hWin fun z => (t - γ) * Real.log ‖z + (Real.exp v : ℂ)‖ + w z))
    (hinv : ∀ b : ℝ, 0 < b → HasLawOn (gaussField hWin latH) (S03F1.comp hWin (mulChart b)) (gaussField hWin latH))
    (φ : Fin n → HTest) (f : Fin k → ℂ → ℝ) (g : Fin l → ℝ → ℝ)
    (hf : ∀ i, Continuous (f i) ∧ HasCompactSupport (f i) ∧ (0 : ℂ) ∉ tsupport (f i))
    (hg : ∀ i, Continuous (g i) ∧ HasCompactSupport (g i) ∧ (0 : ℝ) ∉ tsupport (g i))
    (H : ℕ → ℝ) (hH : Tendsto H atTop atTop) (hH0 : ∀ j, 0 ≤ H j)
    (hX : ∀ j, AEMeasurable (fun ω => readings γ φ f g
      (S03F1.comp hWin (mulChart (Real.exp (-H j))) (Y ω) + regular hWin (nearC γ m (H j) (s ω) c)) (s ω)) P)
    (F : ((Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ) →ᵇ ℝ) :
    Tendsto (fun j => ∫ ω, F (readings γ φ f g
      (S03F1.comp hWin (mulChart (Real.exp (-H j))) (Y ω) + regular hWin (nearC γ m (H j) (s ω) c)) (s ω)) ∂P)
      atTop (𝓝 (∫ q : HField × ℝ, F (rd γ m c φ (obs γ m c φ f g q.1) q.2)
        ∂(gaussField hWin latH).prod (P.map s))) := by
  set μ := gaussField hWin latH with hμdef
  set a : ℕ → ℝ := fun j => Real.exp (-H j) with hadef
  have ha : ∀ j, 0 < a j := fun j => Real.exp_pos _
  have ha0 : Tendsto a atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp hH
  set T : ℕ → HField → HField := fun j => S03F1.comp hWin (mulChart (a j)) with hTdef
  have hT : ∀ j, MeasurePreserving (T j) μ μ := fun j => ⟨meas_dil (ha j), (hinv _ (ha j)).2⟩
  have hfm : ∀ i, Measurable (f i) := fun i => (hf i).1.measurable
  have hgm : ∀ i, Measurable (g i) := fun i => (hg i).1.measurable
  have hfm' : ∀ i, Measurable fun z => |f i z| := fun i => (hfm i).abs
  have hgm' : ∀ i, Measurable fun x => |g i x| := fun i => (hgm i).abs
  have ho : Measurable (obs γ m c φ f g) := meas_obs hA hL m hc φ hfm hgm
  -- the limit form converges
  have h1 := obs_limit (n := n) (k := k) (l := l) hPQ hY hμ hs a ha ha0 hinv ho
  set Θ : EuclideanSpace ℝ (Option (Ix n k l)) → (Fin n → ℝ) × (Fin k → ℝ) × (Fin l → ℝ) × ℝ :=
    fun v => rd γ m c φ (fun j => v (some j)) (v none) with hΘ
  have hΘc : Continuous Θ := by
    have h1 : Continuous fun v : EuclideanSpace ℝ (Option (Ix n k l)) => ((fun j => v (some j)), v none) :=
      Continuous.prodMk (continuous_pi fun j => PiLp.continuous_apply 2 _ (some j)) (PiLp.continuous_apply 2 _ none)
    exact (rd_cont γ m c φ).comp h1
  have h2 := h1.continuous_comp hΘc
  -- the error goes to zero in probability
  obtain ⟨K, hK0, hKφ, hKf, hKg⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ i z, φ i z ≠ 0 → ‖z‖ ≤ K) ∧
      (∀ i z, f i z ≠ 0 → ‖z‖ ≤ K) ∧ (∀ i, ∀ x ∈ tsupport (g i), |x| ≤ K) := by
    have h3 : IsCompact ((⋃ i, tsupport (φ i : ℂ → ℝ)) ∪ (⋃ i, tsupport (f i))
        ∪ ⋃ i, (Complex.ofReal '' tsupport (g i))) :=
      ((isCompact_iUnion fun i => (φ i).hasCompactSupport).union
        (isCompact_iUnion fun i => (hf i).2.1)).union
        (isCompact_iUnion fun i => (show IsCompact (tsupport (g i)) from (hg i).2.1).image Complex.continuous_ofReal)
    obtain ⟨K, hK⟩ := h3.isBounded.exists_norm_le
    refine ⟨max K 0, le_max_right _ _, fun i z hz => ?_, fun i z hz => ?_, fun i x hx => ?_⟩
    · exact (hK z (Or.inl (Or.inl (mem_iUnion.2 ⟨i, subset_tsupport _ hz⟩)))).trans (le_max_left _ _)
    · exact (hK z (Or.inl (Or.inr (mem_iUnion.2 ⟨i, subset_tsupport _ hz⟩)))).trans (le_max_left _ _)
    · have := hK (x : ℂ) (Or.inr (mem_iUnion.2 ⟨i, x, hx, rfl⟩))
      rw [Complex.norm_real, Real.norm_eq_abs] at this
      exact this.trans (le_max_left _ _)
  set δ : ℕ → ℝ := fun j => 2 * (γ + 1) * (γ * (a j * K)) with hδdef
  have hδ0 : ∀ j, 0 ≤ δ j := fun j => by
    have := mul_nonneg hγ (mul_nonneg (ha j).le hK0)
    exact mul_nonneg (by linarith) this
  have hδt : Tendsto δ atTop (𝓝 0) := by
    have := (((ha0.mul_const K).const_mul γ).const_mul (2 * (γ + 1)))
    simpa only [zero_mul, mul_zero] using this
  set W : ℕ → Ω → ℝ := fun j ω => bnd γ m (s ω) c φ f g (T j (Y ω)) with hWdef
  have hW : Tight W P := by
    have hob : ∀ (f' : Fin k → ℂ → ℝ) (g' : Fin l → ℝ → ℝ), (∀ i, Measurable (f' i)) → (∀ i, Measurable (g' i)) →
        ∀ j, Tight (fun q ω => obs γ m c φ f' g' (T q (Y ω)) j) P := fun f' g' h3 h4 j =>
      tight_law hPQ hY hμ hT ((measurable_pi_apply j).comp (meas_obs hA hL m hc φ h3 h4))
    have h0 : ∀ (f' : Fin k → ℂ → ℝ) (i : Fin k) (h : HField), (∀ z, 0 ≤ f' i z) →
        0 ≤ obs γ m c φ f' g h (Sum.inr (Sum.inl i)) := fun f' i h hp =>
      integral_nonneg fun z => mul_nonneg (hp z) (Real.exp_pos _).le
    have h0' : ∀ (g' : Fin l → ℝ → ℝ) (i : Fin l) (h : HField), (∀ x, 0 ≤ g' i x) →
        0 ≤ obs γ m c φ f g' h (Sum.inr (Sum.inr i)) := fun g' i h hp =>
      integral_nonneg fun x => mul_nonneg (hp x) (Real.exp_pos _).le
    have hexp : ∀ r : ℝ, Tight (fun _ ω => Real.exp (r * s ω)) P := fun r =>
      tight_one (Real.measurable_exp.comp_aemeasurable (hs.const_mul r))
    refine tight_add (tight_add (tight_one aemeasurable_const) ?_) ?_
    · exact tight_mul (hexp γ) (tight_sum _ fun i _ => hob _ g hfm' hgm _)
        fun j ω => Finset.sum_nonneg fun i _ => h0 _ i _ fun z => abs_nonneg _
    · exact tight_mul (hexp (γ / 2)) (tight_sum _ fun i _ => hob f _ hfm hgm' _)
        fun j ω => Finset.sum_nonneg fun i _ => h0' _ i _ fun x => abs_nonneg _
  have hgood : ∀ j, ∀ᵐ ω ∂P, Len γ (T j (Y ω)) ∧ AreaRule γ hWin (T j (Y ω))
      ∧ Len γ (T j (Y ω) + regular hWin (nearC γ m (H j) (s ω) c)) := by
    intro j
    have h3 : ∀ᵐ h ∂μ, Len γ h ∧ AreaRule γ hWin h ∧ ∀ x : ℝ, Len γ (h + regular hWin (nearC γ m (H j) x c)) := by
      filter_upwards [len_gauss hlp hγ, hAR, len_near hγ hlp m (hH0 j) hc] with h h4 h5 h6
      exact ⟨h4, h5, h6⟩
    have h7 : ∀ᵐ ω ∂Q, Len γ (T j (Y ω)) ∧ AreaRule γ hWin (T j (Y ω))
        ∧ ∀ x : ℝ, Len γ (T j (Y ω) + regular hWin (nearC γ m (H j) x c)) := by
      have h8 := (hT j).quasiMeasurePreserving.ae h3
      rw [← hμ] at h8
      exact ae_of_ae_map hY.aemeasurable h8
    filter_upwards [hPQ.ae_le h7] with ω hω
    exact ⟨hω.1, hω.2.1, hω.2.2 _⟩
  have hev : ∀ᶠ j in atTop, γ * (a j * K) ≤ 1 / 2 ∧ γ * (γ * (a j * K)) ≤ 1 ∧ a j * K ≤ 1 / 2 ∧ δ j ≤ 1 / 2
      ∧ K < Real.exp (H j) := by
    have t1 : Tendsto (fun j => a j * K) atTop (𝓝 0) := by simpa using ha0.mul_const K
    have t2 : Tendsto (fun j => γ * (a j * K)) atTop (𝓝 0) := by simpa using t1.const_mul γ
    have t3 : Tendsto (fun j => γ * (γ * (a j * K))) atTop (𝓝 0) := by simpa using t2.const_mul γ
    filter_upwards [t2.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      t3.eventually (eventually_le_nhds one_pos),
      t1.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hδt.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      (Real.tendsto_exp_atTop.comp hH).eventually_gt_atTop K] with j h3 h4 h5 h6 h7
    exact ⟨h3, h4, h5, h6, h7⟩
  have hbound : ∀ᶠ j in atTop, ∀ᵐ ω ∂P, ‖readings γ φ f g (T j (Y ω) + regular hWin (nearC γ m (H j) (s ω) c)) (s ω)
      - Θ (vec (obs γ m c φ f g (T j (Y ω))) (s ω))‖ ≤ δ j * W j ω := by
    filter_upwards [hev] with j hj
    obtain ⟨-, j2, j3, j4, j5⟩ := hj
    filter_upwards [hgood j] with ω hω
    have hsm : ∀ z : ℂ, ‖z‖ ≤ K → |eps γ ((a j : ℂ) * z)| ≤ γ * (a j * K) := fun z hz =>
      eps_small hγ (ha j).le hz j3
    have hη0 : 0 ≤ γ * (a j * K) := mul_nonneg hγ (mul_nonneg (ha j).le hK0)
    have hηδ : γ * (a j * K) ≤ δ j := by
      have : (1 : ℝ) * (γ * (a j * K)) ≤ 2 * (γ + 1) * (γ * (a j * K)) :=
        mul_le_mul_of_nonneg_right (by linarith) hη0
      rwa [one_mul] at this
    have hex : ∀ r : ℝ, 0 ≤ r → r ≤ γ → ∀ z : ℂ, ‖z‖ ≤ K →
        |Real.exp (r * eps γ ((a j : ℂ) * z)) - 1| ≤ δ j := by
      intro r hr0 hr z hz
      have h3 : |r * eps γ ((a j : ℂ) * z)| ≤ γ * (γ * (a j * K)) := by
        rw [abs_mul, abs_of_nonneg hr0]
        exact mul_le_mul hr (hsm z hz) (abs_nonneg _) hγ
      refine (Real.abs_exp_sub_one_le (h3.trans j2)).trans ?_
      have h4 : γ * (γ * (a j * K)) ≤ (γ + 1) * (γ * (a j * K)) := mul_le_mul_of_nonneg_right (by linarith) hη0
      have h5 : δ j = 2 * ((γ + 1) * (γ * (a j * K))) := by
        simp only [hδdef]
        ring
      rw [h5]
      exact mul_le_mul_of_nonneg_left (h3.trans h4) zero_le_two
    refine read_tag (H := H j) (W := nearC γ m (H j) (s ω) c) (e := fun z => eps γ ((a j : ℂ) * z)) hc φ f g
      hω.1 hω.2.1 (nearC_meas γ m (H j) (s ω) hc) (eps_meas γ (a j)) (nearC_cont γ m (H j) (s ω) hc) hω.2.2
      ?_ hfm hgm ?_ ?_ hg ?_ (hδ0 j) j4
    · intro z hz
      have hlog : Real.log ‖z‖ ≤ H j := by
        rcases eq_or_ne z 0 with rfl | h0
        · simpa using hH0 j
        · rw [← Real.log_exp (H j)]
          exact (Real.log_lt_log (norm_pos_iff.2 h0) hz).le
      unfold nearC w0
      rw [min_eq_left hlog]
      ring
    · intro i z hz
      have := hKφ i z hz
      exact ⟨this.trans_lt j5, (hsm z this).trans hηδ⟩
    · intro i z hz
      have := hKf i z hz
      exact ⟨this.trans_lt j5, hex γ hγ le_rfl z this⟩
    · intro i x hx
      have h3 := hKg i x hx
      have h4 : ‖(x : ℂ)‖ ≤ K := by rwa [Complex.norm_real, Real.norm_eq_abs]
      exact ⟨h3.trans_lt j5, hex (γ / 2) (by linarith) (by linarith) x h4⟩
  have h3 := measure_tendsto_of_tight (P := P) (Δ := fun j ω =>
    readings γ φ f g (T j (Y ω) + regular hWin (nearC γ m (H j) (s ω) c)) (s ω)
      - Θ (vec (obs γ m c φ f g (T j (Y ω))) (s ω))) hW hδt hδ0 hbound
  have h4 := tendstoInDistribution_of_tendstoInMeasure_sub
    (fun j ω => readings γ φ f g (T j (Y ω) + regular hWin (nearC γ m (H j) (s ω) c)) (s ω))
    (Θ ∘ fun q : HField × ℝ => vec (obs γ m c φ f g q.1) q.2) h2 h3 hX
  have h5 := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 h4.tendsto) F
  have h6 : ∫ x, F x ∂(μ.prod (P.map s)).map (Θ ∘ fun q : HField × ℝ => vec (obs γ m c φ f g q.1) q.2)
      = ∫ q : HField × ℝ, F (rd γ m c φ (obs γ m c φ f g q.1) q.2) ∂μ.prod (P.map s) := by
    rw [integral_map h4.aemeasurable_limit F.continuous.aestronglyMeasurable]
    rfl
  rw [← h6]
  refine h5.congr fun j => ?_
  exact integral_map (hX j) F.continuous.aestronglyMeasurable

end MoT.Pf.S24_N14
