import MoT.Pf.S27_F3g
import MoT.Pf.S27_F3d

/-!
# 27.F3 (g): the pieces between the passage times
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MeasurableSpace
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F3

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] {D : ℝ≥0 → Ω → 𝓓} {K : Kernel ℝ 𝓓} [IsMarkovKernel K]
variable {Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)}

/-! ## The passage times as measurable functions of the path -/

lemma exists_nnrat_btwn {a b : ℝ≥0} (h : a < b) : ∃ q : ℚ≥0, a < (q : ℝ≥0) ∧ (q : ℝ≥0) < b := by
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (NNReal.coe_lt_coe.2 h)
  have hr0 : 0 ≤ r := by exact_mod_cast a.coe_nonneg.trans hr1.le
  have hqr : ((r.toNNRat : ℝ≥0) : ℝ) = (r : ℝ) := by
    rw [show ((r.toNNRat : ℝ≥0) : ℝ) = (r.toNNRat : ℝ) from map_nnratCast NNReal.toRealHom _]
    exact_mod_cast Rat.coe_toNNRat r hr0
  exact ⟨r.toNNRat, by rw [← NNReal.coe_lt_coe, hqr]; exact hr1, by rw [← NNReal.coe_lt_coe, hqr]; exact hr2⟩

/-- The first passage below `-h`, read at rational times. -/
def levelTime (h : ℝ) (x : ℝ≥0 → ℝ) : ℝ≥0 := (⨅ q : ℚ≥0, if x q < -h then ((q : ℝ≥0) : ℝ≥0∞) else ⊤).toNNReal

lemma measurable_levelTime (h : ℝ) : Measurable (levelTime h) := by
  refine ENNReal.measurable_toNNReal.comp (Measurable.iInf fun q => ?_)
  exact Measurable.ite (measurableSet_lt (measurable_pi_apply (q : ℝ≥0)) measurable_const) measurable_const
    measurable_const

lemma levelTime_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {h : ℝ} (hne : {t | x t < -h}.Nonempty) :
    levelTime h x = lineTime x h := by
  have e : (⨅ q : ℚ≥0, if x q < -h then ((q : ℝ≥0) : ℝ≥0∞) else ⊤) = (lineTime x h : ℝ≥0∞) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine le_of_forall_gt_imp_ge_of_dense fun b hb => ?_
      obtain ⟨b', hb1, hb2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
      obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne (ENNReal.coe_lt_coe.1 hb1)
      obtain ⟨u, hu, hsub⟩ := (nhdsGT_basis t).mem_iff.1 ((hx.isRightContinuous t).tendsto.eventually_lt_const ht)
      obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn (lt_min hu htb)
      have hq : x q < -h := hsub ⟨hq1, hq2.trans_le (min_le_left _ _)⟩
      refine (iInf_le _ q).trans ?_
      rw [if_pos hq]
      exact (ENNReal.coe_le_coe.2 (hq2.trans_le (min_le_right _ _)).le).trans hb2.le
    · split_ifs with hq
      · exact ENNReal.coe_le_coe.2 (csInf_le (OrderBot.bddBelow _) (show (q : ℝ≥0) ∈ {t | x t < -h} from hq))
      · exact le_top
  rw [levelTime, e, ENNReal.toNNReal_coe]

lemma lineTime_mono {x : ℝ≥0 → ℝ} {y z : ℝ} (hne : {t | x t < -z}.Nonempty) (h : y ≤ z) :
    lineTime x y ≤ lineTime x z :=
  csInf_le_csInf (OrderBot.bddBelow _) hne fun t (ht : x t < -z) => show x t < -y by linarith

lemma cadlag_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (s : ℝ≥0) : IsCadlag fun u => x (s + u) - x s := by
  have hc : Continuous fun v : ℝ≥0 => s + v := continuous_const.add continuous_id
  refine ⟨fun a => ?_, fun a => ?_⟩
  · refine ContinuousWithinAt.sub ?_ continuousWithinAt_const
    exact (hx.isRightContinuous (s + a)).comp hc.continuousWithinAt fun v (hv : a < v) =>
      show s + a < s + v by gcongr
  · rcases eq_or_ne a 0 with rfl | ha
    · exact ⟨0, by rw [← bot_eq_zero'', Iio_bot, nhdsWithin_empty]; exact tendsto_bot⟩
    obtain ⟨l, hl⟩ := hx.tendsto_nhdsLT (s + a)
    refine ⟨l - x s, Tendsto.sub_const (hl.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)) _⟩
    · exact (hc.tendsto a).mono_left nhdsWithin_le_nhds
    · exact eventually_mem_nhdsWithin.mono fun v (hv : v < a) => show s + v < s + a by gcongr

lemma unbounded_shift {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hb : ¬ BddBelow (range x)) (s : ℝ≥0) (c : ℝ) :
    {u | x (s + u) - x s < c}.Nonempty := by
  obtain ⟨t, ht, h⟩ := exists_below hx hb s (c + x s)
  refine ⟨t - s, ?_⟩
  show x (s + (t - s)) - x s < c
  rw [add_tsub_cancel_of_le ht]
  linarith

/-- After the passage below `-y` the next passages are those of the shifted path. -/
lemma lineTime_add {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (hb : ¬ BddBelow (range x)) {y h : ℝ} (hh : 0 ≤ h)
    (hat : x (lineTime x y) = -y) :
    lineTime x (y + h) = lineTime x y + lineTime (fun u => x (lineTime x y + u) - x (lineTime x y)) h := by
  set τ := lineTime x y with hτ
  have hT : {u | x (τ + u) - x τ < -h}.Nonempty := unbounded_shift hx hb τ (-h)
  have hmem : ∀ u, x (τ + u) - x τ < -h → x (τ + u) < -(y + h) := fun u hu => by rw [hat] at hu; linarith
  have hS : {t | x t < -(y + h)}.Nonempty := by
    obtain ⟨u, hu⟩ := hT
    exact ⟨_, hmem u hu⟩
  refine le_antisymm ?_ (le_csInf hS fun t (ht : x t < -(y + h)) => ?_)
  · have h1 : lineTime x (y + h) - τ ≤ lineTime (fun u => x (τ + u) - x τ) h :=
      le_csInf hT fun u hu => tsub_le_iff_left.2
        (csInf_le (OrderBot.bddBelow _) (show τ + u ∈ {t | x t < -(y + h)} from hmem u hu))
    exact tsub_le_iff_left.1 h1
  · have hτt : τ ≤ t := csInf_le (OrderBot.bddBelow _) (show x t < -y by linarith)
    have h2 : lineTime (fun u => x (τ + u) - x τ) h ≤ t - τ := by
      refine csInf_le (OrderBot.bddBelow _) ?_
      show x (τ + (t - τ)) - x τ < -h
      rw [add_tsub_cancel_of_le hτt, hat]
      linarith
    calc τ + lineTime (fun u => x (τ + u) - x τ) h ≤ τ + (t - τ) := by gcongr
      _ = t := add_tsub_cancel_of_le hτt

/-! ## The piece as a function of the marked path after its start -/

lemma jump_stop {w : ℝ≥0 → ℝ} (hw : IsCadlag w) (c u : ℝ≥0) :
    jump (fun v => w (min v c)) u = if u ≤ c then jump w u else 0 := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [jump_zero]
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 hu⟩
  split_ifs with h
  · obtain ⟨l, hl⟩ := hw.tendsto_nhdsLT u
    have h2 : Tendsto (fun v => w (min v c)) (𝓝[<] u) (𝓝 l) :=
      hl.congr' (eventually_mem_nhdsWithin.mono fun v (hv : v < u) => by show w v = w (min v c); rw [min_eq_left (hv.le.trans h)])
    unfold jump
    rw [leftLim_eq_of_tendsto h2, leftLim_eq_of_tendsto hl]
    beta_reduce
    rw [min_eq_left h]
  · rw [not_le] at h
    have h2 : Tendsto (fun v => w (min v c)) (𝓝[<] u) (𝓝 (w c)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT h] with v hv
      rw [min_eq_right hv.1.le]
    unfold jump
    rw [leftLim_eq_of_tendsto h2]
    beta_reduce
    rw [min_eq_right h.le, sub_self]

lemma markedPiece_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (d : ℝ≥0 → 𝓓) (a b : ℝ≥0) :
    markedPiece x d a b = (fun u => (markedAfter x d a).1 (min u (b - a)),
      (markedAfter x d a).2.restrict (Iic (b - a) ×ˢ univ), b - a) := by
  set w : ℝ≥0 → ℝ := fun u => x (a + u) - x a with hw
  have hwc : IsCadlag w := cadlag_shift hx a
  have hpc : piece x a b = fun v => w (min v (b - a)) := rfl
  have hj : jumps (piece x a b) = jumps w ∩ Iic (b - a) := by
    ext u
    rw [hpc]
    show 0 < jump (fun v => w (min v (b - a))) u ↔ 0 < jump w u ∧ u ≤ b - a
    rw [jump_stop hwc]
    split_ifs with h
    · simp [h]
    · simp [h]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  show markMeasure (jumps (piece x a b)) (fun u => (jump x (a + u), d (a + u))) =
    (markMeasure (jumps w) fun u => (jump x (a + u), d (a + u))).restrict (Iic (b - a) ×ˢ univ)
  refine Measure.ext fun A hA => ?_
  rw [Measure.restrict_apply hA, markMeasure_apply _ _ hA,
    markMeasure_apply _ _ (hA.inter (measurableSet_Iic.prod .univ)), hj]
  refine tsum_congr fun v => ?_
  by_cases hv : v ∈ jumps w
  · by_cases hvc : v ≤ b - a
    · rw [indicator_of_mem (show v ∈ jumps w ∩ Iic (b - a) from ⟨hv, hvc⟩), indicator_of_mem hv]
      by_cases hA' : (v, jump x (a + v), d (a + v)) ∈ A
      · rw [indicator_of_mem hA', indicator_of_mem (show _ ∈ A ∩ Iic (b - a) ×ˢ univ from ⟨hA', hvc, mem_univ _⟩)]
      · rw [indicator_of_notMem hA', indicator_of_notMem fun h => hA' h.1]
    · rw [indicator_of_notMem (fun h : v ∈ jumps w ∩ Iic (b - a) => hvc h.2), indicator_of_mem hv,
        indicator_of_notMem fun h => hvc h.2.1]
  · rw [indicator_of_notMem (fun h : v ∈ jumps w ∩ Iic (b - a) => hv h.1), indicator_of_notMem hv]

/-! ## A kernel which is the identity on the regular point measures -/

lemma exists_ker : ∃ κ : Kernel (Measure (ℝ≥0 × ℝ × 𝓓)) (ℝ≥0 × ℝ × 𝓓), IsSFiniteKernel κ ∧ ∀ μ ∈ goodm, κ μ = μ := by
  set B : ℕ → Set (ℝ≥0 × ℝ × 𝓓) := disjointed fun n : ℕ => bx n n with hB
  have hBm : ∀ n, MeasurableSet (B n) := fun n => MeasurableSet.disjointed (fun n => measurableSet_bx _ _) n
  set W : ℕ × ℕ → Set (Measure (ℝ≥0 × ℝ × 𝓓)) := fun q => goodm ∩ {μ | μ (B q.1) ∈ Ico (q.2 : ℝ≥0∞) (q.2 + 1)} with hW
  have hgm : MeasurableSet (goodm (𝓓 := 𝓓)) := by
    have e : (goodm : Set (Measure (ℝ≥0 × ℝ × 𝓓))) = (⋂ k : ℕ, ⋂ m : ℕ, {μ | μ (bx k m) ≠ ⊤}) ∩
        {μ | μ (Ioi 0 ×ˢ (Ioi 0 ×ˢ univ))ᶜ = 0} := by
      ext μ
      simp only [goodm, mem_ofPred_eq, mem_inter_iff, mem_iInter]
      refine and_congr_left' ⟨fun h k m => h _ _, fun h k m => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_ge k
      exact ne_top_of_le_ne_top (h n m) (measure_mono (prod_mono (Ioc_subset_Ioc le_rfl hn) Subset.rfl))
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun m => ?_) ?_
    · exact ((Measure.measurable_coe (measurableSet_bx _ _)) (measurableSet_singleton ⊤)).compl
    · exact (Measure.measurable_coe ((measurableSet_Ioi.prod (measurableSet_Ioi.prod .univ)).compl))
        (measurableSet_singleton 0)
  have hWm : ∀ q, MeasurableSet (W q) := fun q =>
    hgm.inter ((Measure.measurable_coe (hBm _)) measurableSet_Ico)
  have hm : ∀ q, Measurable fun μ : Measure (ℝ≥0 × ℝ × 𝓓) => if μ ∈ W q then μ.restrict (B q.1) else 0 := fun q =>
    Measurable.ite (hWm q) (measurable_restrict' (hBm _)) measurable_const
  set k : ℕ × ℕ → Kernel (Measure (ℝ≥0 × ℝ × 𝓓)) (ℝ≥0 × ℝ × 𝓓) := fun q => ⟨_, hm q⟩ with hk
  have hfin : ∀ q, IsFiniteKernel (k q) := fun q => by
    refine ⟨⟨q.2 + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩, fun μ => ?_⟩⟩
    show (if μ ∈ W q then μ.restrict (B q.1) else 0) univ ≤ _
    split_ifs with h
    · rw [Measure.restrict_apply_univ]
      exact h.2.2.le
    · exact zero_le
  refine ⟨Kernel.sum k, Kernel.isSFiniteKernel_sum (hκs := fun q => by have := hfin q; infer_instance),
    fun μ hμ => ?_⟩
  have h1 : ∀ n, Measure.sum (fun j => k (n, j) μ) = μ.restrict (B n) := by
    intro n
    have hfinB : μ (B n) ≠ ⊤ := ne_top_of_le_ne_top (hμ.1 n n) (measure_mono (disjointed_subset _ _))
    obtain ⟨j₀, hj₀⟩ : ∃ j : ℕ, μ (B n) ∈ Ico (j : ℝ≥0∞) (j + 1) := by
      refine ⟨⌊(μ (B n)).toReal⌋₊, ?_, ?_⟩
      · conv_rhs => rw [← ENNReal.ofReal_toReal hfinB]
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.floor_le ENNReal.toReal_nonneg)
      · conv_lhs => rw [← ENNReal.ofReal_toReal hfinB]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (Nat.lt_floor_add_one _)
    have huniq : ∀ j : ℕ, μ (B n) ∈ Ico (j : ℝ≥0∞) (j + 1) → j = j₀ := by
      intro j hj
      have a : (j : ℝ≥0∞) < (j₀ + 1 : ℕ) := by push_cast; exact hj.1.trans_lt hj₀.2
      have b : (j₀ : ℝ≥0∞) < (j + 1 : ℕ) := by push_cast; exact hj₀.1.trans_lt hj.2
      have a' := Nat.cast_lt.1 a
      have b' := Nat.cast_lt.1 b
      omega
    refine Measure.ext fun A hA => ?_
    rw [Measure.sum_apply _ hA, tsum_eq_single j₀]
    · show (if μ ∈ W (n, j₀) then μ.restrict (B n) else 0) A = _
      rw [if_pos ⟨hμ, hj₀⟩]
    · intro j hj
      show (if μ ∈ W (n, j) then μ.restrict (B n) else 0) A = 0
      rw [if_neg fun h => hj (huniq j h.2), Measure.coe_zero, Pi.zero_apply]
  have h2 : Measure.sum (fun n => μ.restrict (B n)) = μ := by
    rw [← Measure.restrict_iUnion (disjoint_disjointed _) hBm, iUnion_disjointed, iUnion_bx]
    exact Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ q ∂μ, q ∈ Ioi (0 : ℝ≥0) ×ˢ (Ioi (0 : ℝ) ×ˢ (univ : Set 𝓓)) from hμ.2)
  refine Measure.ext fun A hA => ?_
  rw [Kernel.sum_apply' _ _ hA, ENNReal.tsum_prod']
  conv_rhs => rw [← h2, Measure.sum_apply _ hA]
  refine tsum_congr fun n => ?_
  rw [← h1 n, Measure.sum_apply _ hA]

/-! ## The piece of depth `h`, measurably from the marked path after its start -/

lemma measurable_at_dyadic (n : ℕ) {α : Type*} [MeasurableSpace α] {w : α → ℝ≥0 → ℝ} {v : α → ℝ≥0}
    (hw : ∀ t, Measurable fun a => w a t) (hv : Measurable v) : Measurable fun a => w a (up n (v a)) := by
  have h : Measurable fun q : α × ℕ => w q.1 ((q.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun k => hw ((k : ℝ≥0) / 2 ^ n)
  exact h.comp (measurable_id.prodMk ((Nat.measurable_floor.comp (hv.mul_const _)).add_const 1))

/-- The first component: the path, stopped at its passage below `-h`. -/
def stopped (h : ℝ) (w : ℝ≥0 → ℝ) (u : ℝ≥0) : ℝ := limUnder atTop fun n => w (up n (min u (levelTime h w)))

lemma exists_psi (h : ℝ) : ∃ Ψ : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) → (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0,
    Measurable Ψ ∧ ∀ w μ, IsCadlag w → {t | w t < -h}.Nonempty → μ ∈ goodm →
      Ψ (w, μ) = (fun u => w (min u (lineTime w h)), μ.restrict (Iic (lineTime w h) ×ˢ univ), lineTime w h) := by
  obtain ⟨κ, hκ, hid⟩ := exists_ker (𝓓 := 𝓓)
  set c : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) → ℝ≥0 := fun z => levelTime h z.1 with hc
  have hcm : Measurable c := (measurable_levelTime h).comp measurable_fst
  set M : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) → Measure (ℝ≥0 × ℝ × 𝓓) := fun z =>
    (κ z.2).restrict (Iic (c z) ×ˢ univ) with hM
  have hMm : Measurable M := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    set κ' : Kernel ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓)) (ℝ≥0 × ℝ × 𝓓) := κ.comap Prod.snd measurable_snd with hκ'
    have hT : MeasurableSet {q : ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓)) × (ℝ≥0 × ℝ × 𝓓) |
        q.2 ∈ A ∧ q.2.1 ≤ c q.1} :=
      (measurable_snd hA).inter (measurableSet_le (f := fun q : ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓)) × (ℝ≥0 × ℝ × 𝓓) => q.2.1)
        (g := fun q => c q.1) (measurable_fst.comp measurable_snd) (hcm.comp measurable_fst))
    have e : (fun z => M z A) = fun z => κ' z (Prod.mk z ⁻¹' {q : ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓)) × (ℝ≥0 × ℝ × 𝓓) |
        q.2 ∈ A ∧ q.2.1 ≤ c q.1}) := by
      funext z
      show (κ z.2).restrict (Iic (c z) ×ˢ univ) A = κ z.2 {q | q ∈ A ∧ q.1 ≤ c z}
      rw [Measure.restrict_apply hA]
      exact congrArg _ (Set.ext fun q => by simp)
    rw [e]
    exact Kernel.measurable_kernel_prodMk_left (κ := κ') hT
  have hs : Measurable fun z : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) => stopped h z.1 := by
    refine Measurable.of_eval fun u => ?_
    refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
    exact measurable_at_dyadic n (fun t => (measurable_pi_apply t).comp measurable_fst) (measurable_const.min hcm)
  refine ⟨fun z => (stopped h z.1, M z, c z), hs.prodMk (hMm.prodMk hcm), fun w μ hw hne hμ => ?_⟩
  have hce : c (w, μ) = lineTime w h := levelTime_eq hw hne
  refine Prod.ext (funext fun u => ?_) (Prod.ext ?_ hce)
  · show stopped h w u = w (min u (lineTime w h))
    unfold stopped
    rw [show levelTime h w = lineTime w h from hce]
    exact ((hw.isRightContinuous _).tendsto.comp (tendsto_up_within _)).limUnder_eq
  · show (κ μ).restrict (Iic (c (w, μ)) ×ˢ univ) = _
    rw [hid μ hμ, hce]

/-! ## The setting of the pieces -/

/-- A measurable version of the path together with the point measure of the marked jumps. -/
lemma exists_setting [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    ∃ (Y : ℝ≥0 → Ω → ℝ) (Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)), IsPosStable p 1 Y P ∧ (∀ t, Measurable (Y t)) ∧
      (∀ᵐ ω ∂P, path X ω = path Y ω) ∧ Rep K p Y D Q P := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  obtain ⟨Q, hR⟩ := exists_rep hp hX hD
  refine ⟨Y, Q, stable_congr hX hYm hXY, hYm, hXY, hR.meas, hR.pois, ?_⟩
  filter_upwards [hR.ae, hXY] with ω h e
  rwa [e] at h

/-- What the good paths satisfy. -/
structure Nice (D : ℝ≥0 → Ω → 𝓓) (Y : ℝ≥0 → Ω → ℝ) (Q : Ω → Measure (ℝ≥0 × ℝ × 𝓓)) (ω : Ω) : Prop where
  cad : IsCadlag (path Y ω)
  unb : ¬ BddBelow (range (path Y ω))
  pass : ∀ y : ℝ, 0 ≤ y → {t | path Y ω t < -y}.Nonempty ∧ path Y ω (lineTime (path Y ω) y) = -y ∧
    Function.leftLim (path Y ω) (lineTime (path Y ω) y) = -y
  rep : Q ω = marks (path Y ω) fun r => D r ω
  mem : Q ω ∈ goodm
  shift : ∀ s, shiftQ s (Q ω) ∈ goodm

variable {Y : ℝ≥0 → Ω → ℝ}

lemma ae_nice (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 Y P) (hR : Rep K p Y D Q P) : ∀ᵐ ω ∂P, Nice D Y Q ω := by
  filter_upwards [hY.cadlag, f3_unbounded hp hY, f3_passages hp hY, hR.ae, rep_mem_goodm hR] with ω h1 h2 h3 h4 h5
  exact ⟨h1, h2.2, h3, h4.2, h5.1, h5.2⟩

lemma Nice.after {ω : Ω} (h : Nice D Y Q ω) (s : ℝ≥0) :
    (markedAfter (path Y ω) (fun r => D r ω) s).2 = shiftQ s (Q ω) := by
  rw [h.rep, shiftQ_marks h.cad]
  rfl

/-- The piece between the passages below `-y` and `-(y+k)` is a function of the marked path after the first of them. -/
lemma Nice.piece_eq {ω : Ω} (h : Nice D Y Q ω) {y k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    {Ψ : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) → (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0}
    (hΨ : ∀ w μ, IsCadlag w → {t | w t < -k}.Nonempty → μ ∈ goodm →
      Ψ (w, μ) = (fun u => w (min u (lineTime w k)), μ.restrict (Iic (lineTime w k) ×ˢ univ), lineTime w k)) :
    markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) y) (lineTime (path Y ω) (y + k)) =
      Ψ (markedAfter (path Y ω) (fun r => D r ω) (lineTime (path Y ω) y)) := by
  set x := path Y ω with hx
  set a := lineTime x y with ha
  have hb : lineTime x (y + k) - a = lineTime (fun u => x (a + u) - x a) k := by
    rw [lineTime_add h.cad h.unb hk (h.pass y hy).2.1, add_tsub_cancel_left]
  have e := hΨ (markedAfter x (fun r => D r ω) a).1 (markedAfter x (fun r => D r ω) a).2 (cadlag_shift h.cad a)
    (unbounded_shift h.cad h.unb a (-k)) (by rw [h.after a]; exact h.shift a)
  rw [markedPiece_eq h.cad, hb, show markedAfter x (fun r => D r ω) a =
    ((markedAfter x (fun r => D r ω) a).1, (markedAfter x (fun r => D r ω) a).2) from rfl, e]
  rfl

/-- The passage times are stopping times of the filtration of the points, almost surely. -/
lemma exists_passage (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 Y P) {𝓕 : Filtration ℝ≥0 mΩ} (h𝓕 : IsIncrFilt 𝓕 Y P)
    (y : ℝ) : ∃ σ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (σ ω : WithTop ℝ≥0)) ∧
      σ =ᵐ[P] fun ω => lineTime (path Y ω) y := by
  have h0 : IsStoppingTime 𝓕 fun _ : Ω => ((0 : ℝ≥0) : WithTop ℝ≥0) := isStoppingTime_const 𝓕 0
  obtain ⟨-, σ, hσ, he⟩ := f3_passage_stopping hp hY h𝓕 (fun _ => 0) h0 (fun _ => -y) measurable_const
  refine ⟨σ, hσ, he.trans (Eventually.of_forall fun ω => ?_)⟩
  show sInf {t | 0 ≤ t ∧ path Y ω t < -y} = sInf {t | path Y ω t < -y}
  simp only [zero_le, true_and]

/-- The law of a piece: that of the piece of the same depth at the start. -/
lemma ident_piece [StandardBorelSpace 𝓓] (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 Y P)
    (hR : Rep K p Y D Q P) (hYm : ∀ t, Measurable (Y t)) {y k : ℝ} (hy : 0 ≤ y) (hk : 0 ≤ k)
    {Ψ : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) → (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0} (hΨm : Measurable Ψ)
    (hΨ : ∀ w μ, IsCadlag w → {t | w t < -k}.Nonempty → μ ∈ goodm →
      Ψ (w, μ) = (fun u => w (min u (lineTime w k)), μ.restrict (Iic (lineTime w k) ×ˢ univ), lineTime w k)) :
    IdentDistrib (fun ω => markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) y) (lineTime (path Y ω) (y + k)))
      (fun ω => Ψ (markedAfter (path Y ω) (fun r => D r ω) 0)) P P := by
  have h𝓕 := isMarkedFilt_filt hR hYm
  obtain ⟨σ, hσ, he⟩ := exists_passage hp hY h𝓕.incr y
  have h1 := (strong_of_rep hR h𝓕 σ hσ).1.comp hΨm
  have h2 : (Ψ ∘ fun ω => markedAfter (path Y ω) (fun r => D r ω) (σ ω)) =ᵐ[P]
      fun ω => markedPiece (path Y ω) (fun r => D r ω) (lineTime (path Y ω) y) (lineTime (path Y ω) (y + k)) := by
    filter_upwards [he, ae_nice hp hY hR] with ω e h
    rw [h.piece_eq hy hk hΨ, ← e]
    rfl
  exact (IdentDistrib.of_ae_eq (h1.aemeasurable_fst.congr h2) h2.symm).trans h1

/-! ## What is known before a stopping time -/

lemma measurable_limUnder_seq {α : Type*} [MeasurableSpace α] {f : ℕ → α → ℝ} (hf : ∀ n, Measurable (f n)) :
    Measurable fun a => limUnder atTop fun n => f n a :=
  (StronglyMeasurable.limUnder fun n => (hf n).stronglyMeasurable).measurable

lemma measurable_iSup_rat {α : Type*} [MeasurableSpace α] {f : ℚ≥0 → α → ℝ≥0∞} (hf : ∀ q, Measurable (f q)) :
    Measurable fun a => ⨆ q, f q a :=
  Measurable.iSup hf

lemma measurableSet_before {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (d : ℝ≥0) {A : Set Ω} (hA : MeasurableSet[𝓕 d] A) :
    MeasurableSet[hS.measurableSpace] ({ω | d < S ω} ∩ A) := by
  have hle : ∀ i, MeasurableSet[𝓕 i] {ω | S ω ≤ i} := fun i => by
    simpa only [WithTop.coe_le_coe] using hS.measurableSet_le i
  have key : ∀ i, MeasurableSet[𝓕 i] ({ω | d < S ω} ∩ A ∩ {ω | S ω ≤ i}) := by
    intro i
    rcases le_or_gt i d with h | h
    · have : {ω | d < S ω} ∩ A ∩ {ω | S ω ≤ i} = ∅ :=
        eq_empty_of_forall_notMem fun ω hω => absurd (hω.1.1.trans_le (hω.2.trans h)) (lt_irrefl d)
      rw [this]
      exact @MeasurableSet.empty _ (𝓕 i)
    · have e : {ω | d < S ω} = {ω | S ω ≤ d}ᶜ := by
        ext ω
        simp
      rw [e]
      exact ((𝓕.mono h.le _ (hle d)).compl.inter (𝓕.mono h.le _ hA)).inter (hle i)
  have hglob : MeasurableSet[⨆ t, (𝓕 t : MeasurableSpace Ω)] ({ω | d < S ω} ∩ A) := by
    have e : {ω | d < S ω} = {ω | S ω ≤ d}ᶜ := by
      ext ω
      simp
    rw [e]
    exact (le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) d _ (hle d)).compl.inter
      (le_iSup (fun t => (𝓕 t : MeasurableSpace Ω)) d _ hA)
  refine ⟨hglob, fun i => ?_⟩
  simpa only [WithTop.coe_le_coe] using key i

lemma measurable_before {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0}
    (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0)) (d : ℝ≥0) {β : Type*} [MeasurableSpace β] [Zero β]
    {f : Ω → β} (hf : Measurable[𝓕 d] f) : Measurable[hS.measurableSpace] fun ω => if d < S ω then f ω else 0 := by
  intro B hB
  have h1 : MeasurableSet[hS.measurableSpace] {ω | d < S ω} := by
    have := measurableSet_before hS d (A := univ) (@MeasurableSet.univ _ (𝓕 d))
    rwa [inter_univ] at this
  have e : (fun ω => if d < S ω then f ω else 0) ⁻¹' B =
      ({ω | d < S ω} ∩ f ⁻¹' B) ∪ ({ω | d < S ω}ᶜ ∩ {_ω | (0 : β) ∈ B}) := by
    ext ω
    by_cases h : d < S ω <;> simp [h]
  rw [e]
  refine (measurableSet_before hS d (hf hB)).union (h1.compl.inter ?_)
  exact @MeasurableSet.const _ hS.measurableSpace _

/-- The value of an adapted right continuous process at a random time before `S` is known at `S`. -/
lemma measurable_value {𝓕 : Filtration ℝ≥0 mΩ} {S : Ω → ℝ≥0} (hS : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0))
    {Z : ℝ≥0 → Ω → ℝ} (hZ : ∀ t, Measurable[𝓕 t] (Z t)) {v : Ω → ℝ≥0} (hv : Measurable[hS.measurableSpace] v) :
    Measurable[hS.measurableSpace] fun ω => limUnder atTop fun n => if up n (v ω) < S ω then Z (up n (v ω)) ω else 0 := by
  refine @measurable_limUnder_seq Ω hS.measurableSpace _ fun n => ?_
  exact @measurable_at_dyadic n Ω hS.measurableSpace (fun ω d => if d < S ω then Z d ω else 0) v
    (fun d => measurable_before hS d (hZ d)) hv

/-- The points strictly before a stopping time are known at that time. -/
lemma measurable_pointsBefore (hQ : Measurable Q) {S : Ω → ℝ≥0}
    (hS : IsStoppingTime (filt P Q hQ) fun ω => (S ω : WithTop ℝ≥0)) :
    Measurable[hS.measurableSpace] fun ω => (Q ω).restrict (Iio (S ω) ×ˢ univ) := by
  refine @Measure.measurable_of_measurable_coe _ _ _ hS.measurableSpace _ fun A hA => ?_
  have e : (fun ω => (Q ω).restrict (Iio (S ω) ×ˢ univ) A) =
      fun ω => ⨆ q : ℚ≥0, if (q : ℝ≥0) < S ω then past Q q ω A else 0 := by
    funext ω
    have hU : A ∩ Iio (S ω) ×ˢ univ = ⋃ q : {q : ℚ≥0 // (q : ℝ≥0) < S ω}, A ∩ Iic ((q.1 : ℚ≥0) : ℝ≥0) ×ˢ univ := by
      ext z
      simp only [mem_inter_iff, mem_prod, mem_Iio, mem_univ, and_true, mem_iUnion, mem_Iic]
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨q, hq1, hq2⟩ := exists_nnrat_btwn h2
        exact ⟨⟨q, hq2⟩, h1, hq1.le⟩
      · rintro ⟨q, h1, h2⟩
        exact ⟨h1, h2.trans_lt q.2⟩
    have hdir : Directed (· ⊆ ·) fun q : {q : ℚ≥0 // (q : ℝ≥0) < S ω} => A ∩ Iic ((q.1 : ℚ≥0) : ℝ≥0) ×ˢ univ := by
      refine Monotone.directed_le fun a b hab => inter_subset_inter_right _ (prod_mono (Iic_subset_Iic.2 ?_) Subset.rfl)
      exact_mod_cast (show (a.1 : ℚ≥0) ≤ b.1 from hab)
    rw [Measure.restrict_apply hA, hU, hdir.measure_iUnion]
    refine le_antisymm (iSup_le fun q => le_iSup_of_le q.1 ?_) (iSup_le fun q => ?_)
    · rw [if_pos q.2]
      exact le_of_eq (Measure.restrict_apply hA).symm
    · split_ifs with h
      · exact le_iSup_of_le ⟨q, h⟩ (le_of_eq (Measure.restrict_apply hA))
      · exact zero_le
  rw [e]
  refine @measurable_iSup_rat Ω hS.measurableSpace _ fun q => ?_
  refine measurable_before hS _ ?_
  exact (Measure.measurable_coe hA).comp ((comap_measurable (past Q (q : ℝ≥0))).mono le_sup_left le_rfl)

end MoT.Pf.S27_F3
