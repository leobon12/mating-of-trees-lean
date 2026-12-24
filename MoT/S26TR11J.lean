import MoT.S10Sg
import MoT.S33P1A
import MoT.S09D2H
import MoT.Pf.S22_G3

/-!
# 26.Tr11, part J: a maximal function of the approximate lengths of the lateral field

`exists_max`: one integrable `V` bounds, for all `T ≥ 1`, the time averages over the scales `[0, T]` of the approximate length of the ring
`e^{-1} ≤ |t| ≤ 1`, and the scales `[0, 1]` for `|t| ≤ 1`. From the rate of convergence in mean (3.A1b). `dens_dil`: the scaling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR11

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S04L6
open MoT.S10 hiding apx

variable {γ : ℝ}

/-- The law of the lateral field. -/
abbrev lat : Measure HField := gaussField hWin latH

instance : IsProbabilityMeasure lat := gauss_latH.1

theorem lip_lat : LipOn2 (fun z w => 2 * Real.log (max ‖z‖ ‖w‖)) (points hWin ∪ onLine {0}ᶜ) := by
  intro K hK hKc
  have h0 : (0 : ℂ) ∉ K := fun h => by
    rcases hK h with h | ⟨x, hx, h⟩
    · exact S03A6B.half_ne0' h
    · exact hx (by simpa using h)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 hKc.isClosed.isOpen_compl 0 h0
  have hn : ∀ z ∈ K, r ≤ ‖z‖ := fun z hz => not_lt.1 fun h => hb (mem_ball_zero_iff.2 h) hz
  refine ⟨2 * r⁻¹, fun z hz z' hz' w hw w' hw' => ?_⟩
  have key : ∀ a b : ℝ, r ≤ a → r ≤ b → |Real.log a - Real.log b| ≤ r⁻¹ * |a - b| := fun a b ha hb => by
    wlog hab : b ≤ a generalizing a b
    · rw [abs_sub_comm, abs_sub_comm a]; exact this b a hb ha (not_le.1 hab).le
    have h0a := hr.trans_le ha
    have h0b := hr.trans_le hb
    rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log h0b hab)), abs_of_nonneg (sub_nonneg.2 hab), ← Real.log_div h0a.ne' h0b.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos h0a h0b)).trans ?_
    rw [div_sub_one h0b.ne', div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hr hb) (sub_nonneg.2 hab)
  rw [← mul_sub, abs_mul, abs_two, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((key _ _ (le_max_of_le_left (hn z hz)) (le_max_of_le_left (hn z' hz'))).trans ?_) zero_le_two
  refine mul_le_mul_of_nonneg_left ((abs_max_sub_max_le_max _ _ _ _).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _) |>.trans
    (add_le_add (abs_norm_sub_norm_le _ _) (abs_norm_sub_norm_le _ _)))) (inv_pos.2 hr).le

theorem lat_conv (hγ : γ ∈ Ioo 0 2) : ∃ β > 0, EdgeConv γ β lat {0}ᶜ (id : HField → HField) := by
  obtain ⟨β, hβ, H⟩ := length_of_ker hγ
  refine ⟨β, hβ, (H HField _ lat hWin {0}ᶜ _ id (S33P1.flat_half isOpen_compl_singleton) lip_lat ?_).2⟩
  rw [← Pf.S22_G3.latH_edge]
  exact ⟨gauss_latH.1, aemeasurable_id, gauss_latH.2⟩

/-- The mean of the approximate length of a set in the ring or the disk number `0`. -/
theorem mean_apx (γ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (s : ℝ) (A : Set ℝ), 0 ≤ s → MeasurableSet A → (∀ t ∈ A, Adm s 0 t) →
    ∫⁻ Y, apx γ s A Y ∂lat ≤ ENNReal.ofReal C := by
  obtain ⟨C, hC, h⟩ := lat_apx γ
  refine ⟨C, hC, fun s A hs mA hA => ?_⟩
  have := h s 0 A 1 (by simpa using hs) mA hA one_pos le_rfl
  simpa using this

theorem measurable_apx2 (γ : ℝ) (A : Set ℝ) : Measurable fun q : HField × ℝ => apx γ q.2 A q.1 := by
  have h : Measurable fun q : (HField × ℝ) × ℝ => ENNReal.ofReal (lenDens γ q.1.1 q.1.2 q.2) :=
    measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact h.lintegral_prod_right' (ν := volume.restrict A)

/-- **The maximal function.** -/
theorem exists_max (hγ : γ ∈ Ioo 0 2) : ∃ V : HField → ℝ≥0∞, AEMeasurable V lat ∧ ∫⁻ G, V G ∂lat < ⊤ ∧ ∀ G : HField,
    (∀ T : ℝ, 1 ≤ T → ∫⁻ u in Icc 0 T, apx γ u (piece 1 0) G ≤ ENNReal.ofReal T * V G) ∧ ∫⁻ u in Icc 0 1, apx γ u (piece 0 0) G ≤ V G := by
  obtain ⟨β, hβ, H⟩ := lat_conv hγ
  obtain ⟨C, hC, hmean⟩ := mean_apx γ
  have hP : ∀ t, t ∈ piece 1 0 ↔ |t| ≤ 1 ∧ Real.exp (-1) ≤ |t| := fun t => by simp [piece]
  have hD : ∀ t, t ∈ piece 0 0 ↔ |t| ≤ 1 := fun t => by simp [piece]
  have hK : IsCompact (piece 1 0) := by
    refine Metric.isCompact_of_isClosed_isBounded ?_ ((Metric.isBounded_Icc (-1 : ℝ) 1).subset fun t ht => abs_le.1 ((hP t).1 ht).1)
    have : piece 1 0 = {t : ℝ | |t| ≤ 1} ∩ {t | Real.exp (-1) ≤ |t|} := by ext t; exact hP t
    rw [this]
    exact (isClosed_le continuous_abs continuous_const).inter (isClosed_le continuous_const continuous_abs)
  have hKU : piece 1 0 ⊆ ({0}ᶜ : Set ℝ) := fun t ht h => by
    have := ((hP t).1 ht).2
    rw [mem_singleton_iff.1 h, abs_zero] at this
    exact absurd this (not_le.2 (Real.exp_pos _))
  obtain ⟨f, f1, f2, f3, f4⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_compl_singleton hKU
  obtain ⟨hL, hrate⟩ := H f f.continuous f2 f3
  obtain ⟨D, s₀, hs₀⟩ := hrate edgeBump isEdgeMoll_edgeBump
  set s₁ := max s₀ 0 with hs₁
  have h1 : 0 ≤ s₁ := le_max_right _ _
  -- the integrals with the test function
  set Φ : HField × ℝ → ℝ := fun q => ∫ x, f x * lenDens γ q.1 q.2 x with hΦ
  have mL : Measurable fun q : (HField × ℝ) × ℝ => lenDens γ q.1.1 q.1.2 q.2 := by
    have h : Measurable fun q : (HField × ℝ) × ℝ => (ENNReal.ofReal (lenDens γ q.1.1 q.1.2 q.2)).toReal :=
      (measurable_dens.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).ennreal_toReal
    convert h using 1
    funext q; exact (ENNReal.toReal_ofReal (lenDens_pos _ _ _ _).le).symm
  have mΦ : Measurable Φ := by
    have : StronglyMeasurable fun q : (HField × ℝ) × ℝ => f q.2 * lenDens γ q.1.1 q.1.2 q.2 :=
      ((f.continuous.measurable.comp measurable_snd).mul mL).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  set L : HField → ℝ := fun G => ∫ x, f x ∂edgeLen γ {0}ᶜ G with hLd
  have aL : AEMeasurable (fun q : HField × ℝ => ENNReal.ofReal |Φ q - L q.1|) (lat.prod (volume.restrict (Ioi s₁))) :=
    (continuous_abs.measurable.comp_aemeasurable (mΦ.aemeasurable.sub
      (hL.aestronglyMeasurable.aemeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst))).ennreal_ofReal
  have aA : AEMeasurable (fun q : HField × ℝ => apx γ q.2 (piece 1 0) q.1) (lat.prod (volume.restrict (Icc 0 s₁))) :=
    (measurable_apx2 γ _).aemeasurable
  have aB : AEMeasurable (fun q : HField × ℝ => apx γ q.2 (piece 0 0) q.1) (lat.prod (volume.restrict (Icc 0 1))) :=
    (measurable_apx2 γ _).aemeasurable
  -- the four parts
  set V1 : HField → ℝ≥0∞ := fun G => ∫⁻ u in Icc 0 s₁, apx γ u (piece 1 0) G with hV1
  set V2 : HField → ℝ≥0∞ := fun G => ENNReal.ofReal (L G) with hV2
  set V3 : HField → ℝ≥0∞ := fun G => ∫⁻ u in Ioi s₁, ENNReal.ofReal |Φ (G, u) - L G| with hV3
  set V4 : HField → ℝ≥0∞ := fun G => ∫⁻ u in Icc 0 1, apx γ u (piece 0 0) G with hV4
  have m1 : AEMeasurable V1 lat := aA.lintegral_prod_right'
  have m2 : AEMeasurable V2 lat := hL.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have m3 : AEMeasurable V3 lat := aL.lintegral_prod_right'
  have m4 : AEMeasurable V4 lat := aB.lintegral_prod_right'
  have i1 : ∫⁻ G, V1 G ∂lat < ⊤ := by
    rw [hV1, lintegral_lintegral_swap aA]
    refine (setLIntegral_mono measurable_const fun u hu => hmean u _ hu.1 hK.measurableSet fun t ht => ?_).trans_lt
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top)
    exact ⟨by simpa using ((hP t).1 ht).1, Or.inl (by simpa using ((hP t).1 ht).2)⟩
  have i2 : ∫⁻ G, V2 G ∂lat < ⊤ := (lintegral_mono fun G => Real.ofReal_le_enorm (L G)).trans_lt hL.2
  have i3 : ∫⁻ G, V3 G ∂lat < ⊤ := by
    rw [hV3, lintegral_lintegral_swap aL]
    have h3 : ∀ u ∈ Ioi s₁, ∫⁻ G, ENNReal.ofReal |Φ (G, u) - L G| ∂lat ≤ ENNReal.ofReal (D * Real.exp (-β * u)) := fun u hu => by
      obtain ⟨g1, g2⟩ := hs₀ u ((le_max_left _ _).trans (le_of_lt hu))
      rw [← ofReal_integral_eq_lintegral_ofReal (f := fun G => |Φ (G, u) - L G|) (g1.sub hL).abs (ae_of_all _ fun _ => abs_nonneg _)]
      exact ENNReal.ofReal_le_ofReal g2
    refine (setLIntegral_mono (by fun_prop) h3).trans_lt ?_
    have h4 : IntegrableOn (fun u => D * Real.exp (-β * u)) (Ioi s₁) := (integrableOn_exp_mul_Ioi (by linarith) s₁).const_mul D
    exact (lintegral_mono fun u => Real.ofReal_le_enorm _).trans_lt h4.2
  have i4 : ∫⁻ G, V4 G ∂lat < ⊤ := by
    rw [hV4, lintegral_lintegral_swap aB]
    refine (setLIntegral_mono measurable_const fun u hu => hmean u _ hu.1 (measurableSet_piece 0 0) fun t ht => ?_).trans_lt
      (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top)
    exact ⟨by simpa using (hD t).1 ht, Or.inr (by simpa using hu.2)⟩
  refine ⟨fun G => V1 G + V2 G + V3 G + V4 G, ((m1.add m2).add m3).add m4, ?_, fun G => ⟨fun T hT => ?_, le_add_self⟩⟩
  · rw [lintegral_add_right' _ m4, lintegral_add_right' _ m3, lintegral_add_right' _ m2]
    exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨i1, i2⟩, i3⟩, i4⟩
  have hb : ∀ u, apx γ u (piece 1 0) G ≤ ENNReal.ofReal (Φ (G, u)) := fun u => by
    have hc : Continuous fun x => f x * lenDens γ G u x := f.continuous.mul ((continuous_lenDens γ G).comp (continuous_const.prodMk continuous_id))
    have hi : Integrable fun x => f x * lenDens γ G u x := hc.integrable_of_hasCompactSupport (HasCompactSupport.mul_right (f := f) f2)
    rw [hΦ]
    show _ ≤ ENNReal.ofReal (∫ x, f x * lenDens γ G u x)
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => mul_nonneg (f4 x).1 (lenDens_pos _ _ _ _).le), apx]
    refine (setLIntegral_mono' hK.measurableSet fun t ht => ?_).trans (setLIntegral_le_lintegral _ _)
    rw [f1 ht]; simp
  have T1 : 1 ≤ ENNReal.ofReal T := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hT
  calc ∫⁻ u in Icc 0 T, apx γ u (piece 1 0) G ≤ ∫⁻ u in Icc 0 s₁ ∪ (Ioi s₁ ∩ Icc 0 T), apx γ u (piece 1 0) G :=
        lintegral_mono_set fun u hu => (le_or_gt u s₁).elim (fun h => Or.inl ⟨hu.1, h⟩) fun h => Or.inr ⟨h, hu⟩
    _ ≤ V1 G + ∫⁻ u in Ioi s₁ ∩ Icc 0 T, apx γ u (piece 1 0) G := lintegral_union_le _ _ _
    _ ≤ V1 G + ∫⁻ u in Ioi s₁ ∩ Icc 0 T, (ENNReal.ofReal (L G) + ENNReal.ofReal |Φ (G, u) - L G|) := by
        refine add_le_add_right (lintegral_mono fun u => (hb u).trans ?_) _
        refine le_trans (ENNReal.ofReal_le_ofReal (q := L G + |Φ (G, u) - L G|) ?_) ENNReal.ofReal_add_le
        linarith [le_abs_self (Φ (G, u) - L G)]
    _ ≤ V1 G + (ENNReal.ofReal T * V2 G + V3 G) := by
        refine add_le_add_right ?_ _
        rw [lintegral_add_left measurable_const, setLIntegral_const]
        refine add_le_add ?_ (lintegral_mono_set inter_subset_left)
        rw [mul_comm]
        refine mul_le_mul' ((measure_mono inter_subset_right).trans ?_) le_rfl
        rw [Real.volume_Icc, sub_zero]
    _ ≤ ENNReal.ofReal T * (V1 G + V2 G + V3 G + V4 G) := by
        have e : ∀ x : ℝ≥0∞, x ≤ ENNReal.ofReal T * x := fun x => le_mul_of_one_le_left' T1
        rw [mul_add, mul_add, mul_add, add_assoc (ENNReal.ofReal T * V1 G)]
        exact (add_le_add (e _) (add_le_add le_rfl (e _))).trans le_self_add

/-- The scaling of the approximate density under a dilation. -/
theorem dens_dil (hγ : γ ∈ Ioo 0 2) (n : ℝ) (G : HField) (u y : ℝ) :
    lenDens γ G (u + n) (Real.exp (-n) * y) = Real.exp n * Real.exp (-(γ / 2 * (Q γ * n))) * lenDens γ (S04L4.dil hWin (-n) G) u y := by
  have h1 := S33P1.aff_dens hγ (a := Real.exp (-n)) 0 (Real.exp_pos _) G u y
  have e : For.affChart (Real.exp (-n)) 0 = mulChart (Real.exp (-n) : ℝ) := by funext z; simp [For.affChart, mulChart]
  rw [e, S09D2.chg_dil, edgeDens_half, edgeDens_half, S10.lenDens_shift, Real.log_exp, sub_neg_eq_add, add_zero] at h1
  have h2 : Real.exp n * Real.exp (-n) = 1 := by rw [← Real.exp_add]; simp
  calc _ = Real.exp n * (Real.exp (-n) * lenDens γ G (u + n) (Real.exp (-n) * y)) := by rw [← mul_assoc, h2, one_mul]
    _ = _ := by rw [← h1, mul_assoc]; congr 3; ring

end MoT.S26TR11
