import MoT.S26TR11K
import MoT.S26TR11M

/-!
# 26.Tr11, part N: the length of a bead on the whole line

`ae_bead_univ`: for almost every bead the length exists on the whole line, has no mass at the opening mark, and is `qLen`. The sum of the bounds of part K
over all rings has a finite mean, by the decay of the radial part (4.L5).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S26TR11

open MoT.Anc MoT.S03F1 MoT.S03A1B MoT.S04L6

variable {γ : ℝ}

/-- The radial part of a bead with maximum zero, on the side of the opening mark. -/
def rad0 (c : ℝ) (b : Fin 3 → HalfPath) : C(ℝ, ℝ) :=
  ⟨fun x => -condPos 2 c b (-x).toNNReal, ((continuous_condPos 2 c b).comp (continuous_real_toNNReal.comp continuous_neg)).neg⟩

theorem measurable_rad0 (c : ℝ) : Measurable (rad0 c) :=
  ContinuousMap.measurable_iff_eval.2 fun x => ((measurable_condPos 2 c).comp (measurable_id.prodMk (measurable_const (a := (-x).toNNReal)))).neg

theorem wS_rad (a c : ℝ) (k : ℕ) (b : Fin 3 → HalfPath) : wS a (-(k : ℝ) - 1) (rad0 c b) ≤
    ⨆ t ∈ Icc (k : ℝ≥0) (k + 1), ENNReal.ofReal (Real.exp (-a * condPos 2 c b t)) := by
  refine wS_le fun t ht => ?_
  have h0 : 0 ≤ -t := by have := ht.2; have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith [ht.2]
  have hm : (-t).toNNReal ∈ Icc (k : ℝ≥0) (k + 1) := by
    constructor
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; push_cast; linarith [ht.2]
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ h0]; push_cast; linarith [ht.1]
  refine le_trans (le_of_eq ?_) (le_iSup₂ (f := fun (t : ℝ≥0) (_ : t ∈ Icc (k : ℝ≥0) (k + 1)) => ENNReal.ofReal (Real.exp (-a * condPos 2 c b t))) _ hm)
  show ENNReal.ofReal (Real.exp (a * -condPos 2 c b (-t).toNNReal)) = _
  congr 2; ring

/-- The weights of the rings have summable means. -/
theorem sum_wW (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) :
    ∑' i : ℕ, ∫⁻ b, wW (γ / 2) (i + 1) (rad0 c b) ∂(Measure.pi fun _ : Fin 3 => wiener) < ⊤ := by
  obtain ⟨C, d, hd, H⟩ := S04L5A.decay_exp (v := 2) (lam := γ / 2) two_pos (by positivity) hc
  have h1 : ∀ i j : ℕ, i ≤ j → ∫⁻ b, wS (γ / 2) (-(j : ℝ) - 1) (rad0 c b) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤ ENNReal.ofReal (|C| * Real.exp (-d * i)) :=
    fun i j hij => (lintegral_mono fun b => wS_rad _ c j b).trans ((H j).trans (ENNReal.ofReal_le_ofReal (mul_le_mul (le_abs_self C)
      (Real.exp_le_exp.2 (by have : (i : ℝ) ≤ j := Nat.cast_le.2 hij; nlinarith)) (Real.exp_pos _).le (abs_nonneg _))))
  have hb : ∀ i : ℕ, ∫⁻ b, wW (γ / 2) (i + 1) (rad0 c b) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤ ENNReal.ofReal (4 * |C| * Real.exp (-d) ^ i) := fun i => by
    have m : ∀ x, Measurable fun b => wS (γ / 2) x (rad0 c b) := fun x => (measurable_wS _ _).comp (measurable_rad0 c)
    have m2 : ∀ x y, Measurable fun b => wS (γ / 2) x (rad0 c b) + wS (γ / 2) y (rad0 c b) := fun x y => (m x).add (m y)
    unfold wW
    rw [lintegral_add_left (m2 _ _), lintegral_add_left (m _), lintegral_add_left (m _)]
    have e : ∀ (j : ℕ) (x : ℝ), x = -(j : ℝ) - 1 → i ≤ j → ∫⁻ b, wS (γ / 2) x (rad0 c b) ∂(Measure.pi fun _ : Fin 3 => wiener) ≤ ENNReal.ofReal (|C| * Real.exp (-d * i)) :=
      fun j x hx hij => by rw [hx]; exact h1 i j hij
    refine (add_le_add (add_le_add (e (i + 3) _ (by push_cast; ring) (by omega)) (e (i + 2) _ (by push_cast; ring) (by omega)))
      (add_le_add (e (i + 1) _ (by push_cast; ring) (by omega)) (e i _ (by push_cast; ring) le_rfl))).trans (le_of_eq ?_)
    have p : 0 ≤ |C| * Real.exp (-d * i) := by positivity
    rw [← ENNReal.ofReal_add p p, ← ENNReal.ofReal_add (by positivity) (by positivity), ← Real.exp_nat_mul]
    congr 1
    rw [show -d * (i : ℝ) = i * -d by ring]; ring
  refine (ENNReal.tsum_le_tsum hb).trans_lt ?_
  have hs : Summable fun i : ℕ => 4 * |C| * Real.exp (-d) ^ i :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) hs]
  exact ENNReal.ofReal_lt_top

/-- The terms of the bound. -/
def trm (γ c : ℝ) (V : HField → ℝ≥0∞) (n : ℕ) (p : TwoSided × HField) : ℝ≥0∞ := wW (γ / 2) n (rad0 c p.1.2.1) * V (S04L4.dil hWin (-(n : ℝ)) p.2)

theorem ae_trm (hγ : 0 < γ) {c : ℝ} (hc : 0 < c) {V : HField → ℝ≥0∞} (hV : AEMeasurable V lat) (hV' : ∫⁻ G, V G ∂lat < ⊤) :
    ∀ᵐ p ∂fieldSample hWin latH, ∑' i : ℕ, trm γ c V (i + 1) p ≠ ⊤ := by
  have mp : ∀ T, MeasurePreserving (S04L4.dil hWin T) lat lat := fun T => S04L4.mp_dil Anc.Lat.strip T
  have q : MeasurePreserving (fun b : TwoSided => b.2.1) twoSided (Measure.pi fun _ : Fin 3 => wiener) :=
    measurePreserving_fst.comp measurePreserving_snd
  have a1 : ∀ n, AEMeasurable (fun b : TwoSided => wW (γ / 2) n (rad0 c b.2.1)) twoSided := fun n =>
    ((measurable_wW _ _).comp ((measurable_rad0 c).comp q.measurable)).aemeasurable
  have a2 : ∀ n : ℕ, AEMeasurable (fun G => V (S04L4.dil hWin (-(n : ℝ)) G)) lat := fun n => hV.comp_quasiMeasurePreserving (mp _).quasiMeasurePreserving
  have a3 : ∀ n, AEMeasurable (trm γ c V n) (fieldSample hWin latH) := fun n =>
    ((a1 n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).mul ((a2 n).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hfin : ∫⁻ p, ∑' i : ℕ, trm γ c V (i + 1) p ∂fieldSample hWin latH < ⊤ := by
    rw [lintegral_tsum fun i => a3 _]
    have e : ∀ i : ℕ, ∫⁻ p, trm γ c V (i + 1) p ∂fieldSample hWin latH =
        (∫⁻ b, wW (γ / 2) (i + 1) (rad0 c b) ∂(Measure.pi fun _ : Fin 3 => wiener)) * ∫⁻ G, V G ∂lat := fun i => by
      unfold trm fieldSample
      rw [lintegral_prod_mul (a1 _) (a2 _)]
      congr 1
      · exact q.lintegral_comp ((measurable_wW _ _).comp (measurable_rad0 c))
      · have := (mp (-((i + 1 : ℕ) : ℝ))).map_eq
        conv_rhs => rw [← this]
        rw [lintegral_map' (by rw [this]; exact hV) (mp _).aemeasurable]
    simp only [e]
    rw [ENNReal.tsum_mul_right]
    exact ENNReal.mul_lt_top (sum_wW hγ hc) hV'
  exact (ae_lt_top' (AEMeasurable.tsum fun i => a3 _) hfin.ne).mono fun p hp => hp.ne

/-- The bead with a finite sum has little mass near the mark. -/
theorem thin_bead (hγ : γ ∈ Ioo 0 2) {c : ℝ} {V : HField → ℝ≥0∞} (hV : ∀ G : HField,
      (∀ T : ℝ, 1 ≤ T → ∫⁻ u in Icc 0 T, apx γ u (piece 1 0) G ≤ ENNReal.ofReal T * V G) ∧ ∫⁻ u in Icc 0 1, apx γ u (piece 0 0) G ≤ V G)
    {p : TwoSided × HField} (hc : Continuous (hat 2 c p.1)) (h0 : condPos 2 c p.1.2.1 0 = 0) (hp : ∑' i : ℕ, trm γ c V (i + 1) p ≠ ⊤) (m : ℝ) :
    Thin0 γ (beadOf γ c 2 (p, m)) := by
  intro ε hε
  set E := ENNReal.ofReal (Real.exp (γ / 2 * m)) with hE
  set K := ENNReal.ofReal (Real.exp (γ / 2 * (3 * Q γ))) * 2 * E with hK
  have hKt : K ≠ ⊤ := by rw [hK, hE]; finiteness
  have h1 := ENNReal.Tendsto.const_mul (a := K) (ENNReal.tendsto_sum_nat_add _ hp) (Or.inr hKt)
  rw [mul_zero] at h1
  obtain ⟨i, hi⟩ := (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hε))).exists
  set N := i + 1 with hN
  refine ⟨Real.exp (-N), Real.exp_pos _, N, fun T hT => ?_⟩
  have T1 : 1 ≤ T := le_trans (by rw [hN]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) hT
  have hρ : Continuous fun x => m + hat 2 c p.1 x := continuous_const.add hc
  have key := near_mark hγ hV hρ (w := fun n => E * wW (γ / 2) n (rad0 c p.1.2.1)) (N := N) (fun n hn x hx => ?_) p.2 T1
  · refine key.trans ?_
    rw [mul_comm ε T, ENNReal.ofReal_mul (by linarith)]
    refine mul_le_mul' le_rfl (le_trans (le_of_eq ?_) hi)
    rw [hK, mul_assoc _ E, ← ENNReal.tsum_mul_left (a := E)]
    congr 1
    refine tsum_congr fun k => ?_
    rw [show k + i + 1 = N + k by omega]
    unfold trm
    ring
  · have hx0 : x ≤ 0 := by have : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
                           linarith [hx.2]
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    refine mul_le_mul' le_rfl (le_trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by linarith [hγ.1])))) (le_wW (γ / 2) (rad0 c p.1.2.1) hx))
    show hat 2 c p.1 x ≤ -condPos 2 c p.1.2.1 (-x).toNNReal
    rcases hx0.lt_or_eq with h | rfl
    · unfold hat; rw [ite_eq_right (not_le.2 h)]
    · rw [neg_zero, Real.toNNReal_zero, h0, neg_zero]; exact hat_nonpos _ _ _ _

/-- **The length of a bead on the whole line.** -/
theorem ae_bead_univ (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ h ∂beadMeasure γ c, EdgeEvent γ univ h ∧ For.rootLen γ h = qLen γ h ∧ qLen γ h univ < ⊤ := by
  obtain ⟨V, mV, iV, hV⟩ := exists_max hγ
  have h1 : ∀ᵐ h ∂beadMeasure γ c, EdgeEvent γ {0}ᶜ h ∧ qLen γ h univ < ⊤ := by
    filter_upwards [S03A2.edge_class hγ _ _ _ (S33P1.flat_half isOpen_compl_singleton) (S03S2.bead γ c).2, ((S04C1.tails hγ).2.1 c hc).1] with h h1 h2
    exact ⟨h1.self, (S24N15B.univ_le h).trans_lt (ENNReal.add_lt_top.2 ⟨(h2.2.2 _).2, (h2.2.2 _).2⟩)⟩
  have am : AEMeasurable (beadOf γ c (U := hWin) 2) ((fieldSample hWin latH).prod (maxInt 2 c)) := SRO3.aemeasurable_beadOf latH γ (by norm_num) c
  have ms : MeasurableSet {h : HField | EdgeEvent γ univ h ∧ For.rootLen γ h {0} = 0} :=
    (S33P1.measurable_event isOpen_univ).inter (((Measure.measurable_coe (measurableSet_singleton _)).comp (S33P1.measurable_rootLen γ)) (measurableSet_singleton 0))
  have h2 : ∀ᵐ h ∂beadMeasure γ c, EdgeEvent γ univ h ∧ For.rootLen γ h {0} = 0 := by
    unfold beadMeasure
    rw [ae_map_iff am ms]
    have a1 : ∀ᵐ p ∂fieldSample hWin latH, ∀ m, Thin0 γ (beadOf γ c 2 (p, m)) := by
      filter_upwards [ae_trm hγ.1 hc mV iV, (Measure.quasiMeasurePreserving_fst (μ := twoSided) (ν := lat)).ae S03S2.good_ae] with p hp hg m
      exact thin_bead hγ hV (S03S2.cont_hat hg 2 c) (S03S2.condPos_zero hg.2.1 2 c) hp m
    have a2 := (Measure.quasiMeasurePreserving_fst (μ := fieldSample hWin latH) (ν := maxInt 2 c)).ae a1
    filter_upwards [a2, ae_of_ae_map am h1] with q hq hq'
    obtain ⟨e1, e2⟩ := event_univ hq'.1 hq'.2 (hq q.2)
    refine ⟨e1, ?_⟩
    rw [e2]
    have := hq'.1.lim.1
    rwa [compl_compl, S33P1.edgeLen_zero] at this
  filter_upwards [h1, h2] with h h1 h2
  exact ⟨h2.1, S33P1.root_eq h2.1 h2.2, h1.2⟩

end MoT.S26TR11
