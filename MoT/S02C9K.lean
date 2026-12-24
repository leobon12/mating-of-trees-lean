import MoT.S02C9J
import MoT.Pf.S02_C6
import MoT.Pf.S02_B7m
import MoT.S02BS

/-!
# 2.C9, part K: the setting holds, and the sampled path is a pair of independent stable processes

* `exists_sett`: for `θ > π/2` the index is `β = p/2 < 1` and the setting `Sett` holds; it uses `Lev.lemma_2_2` and `S02BS.gapMeasure`.
* `path_eq`: almost surely, for all `v`, `Z^b(T_v) = Phi c p (axM b) v`.
* `pair`: the pair is `IsPosStablePair p c`; `pair_speed`: change of the speed.
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1
open scoped NNReal ENNReal

namespace MoT.S02C9

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk}

/-- Gaps exist for `θ > π/2`, so the index is smaller than `1`. -/
theorem index_lt (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) : β < 1 := by
  refine lt_of_le_of_ne hβ.2 fun h => ?_
  subst h
  refine (Pf.S02_C6.lemma_2_3_gap hσ hρ hZ).1.ne' (measure_eq_zero_iff_ae_notMem.2 ?_)
  filter_upwards [Pf.S02_B6b.localTime_one hℓ] with ω hω
  rintro ⟨a, b, hg⟩
  obtain ⟨t, ht⟩ := exists_between hg.lt
  exact hg.empty t ht (by rw [hω.1]; exact mem_univ t)

lemma expo_gt (hρ : -1 < ρ ∧ ρ < 1) : 1 < expo ρ := by
  have h := angle_mem hρ
  rw [expo, lt_div_iff₀ h.1, one_mul]
  exact h.2

theorem sett_of (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    β = expo ρ / 2 ∧ Sett σ ρ β Z 𝓕 ℓ n P := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have h1 := index_lt hσ hρ hZ hβ hℓ
  obtain ⟨e, hG⟩ := MoT.S02BS.gapMeasure hσ hρ' hZ h𝓕 hβ.1 h1 hℓ hn
  obtain ⟨n₀, hs, -, hl, hr, hn₀⟩ := MoT.Pf.S02_B7m.lemma_2_2 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ h𝓕) hZ.cont hβ.1 h1 hℓ
  have hnn : n = n₀ := gap_unique_measure hn hn₀
  refine ⟨e, ⟨hσ, hρ, hZ, h𝓕, hβ.1, h1, hℓ, hn, ⟨expo_gt hρ', by linarith⟩, hG, fun δ hδ => ?_, ?_⟩⟩
  · have := hl δ (NNReal.coe_pos.2 hδ)
    rw [hnn, show {q : Mk | δ < q.2} = {q : Mk | (δ : ℝ) < q.2} from ext fun q => NNReal.coe_lt_coe.symm]
    rw [this]; exact ENNReal.ofReal_lt_top
  · rw [hnn]
    refine lt_of_le_of_lt (measure_mono fun q hq => ?_) (hr (1 / 2) (by norm_num))
    obtain ⟨u, hu⟩ := lt_iSup_iff.1 (show 1 < ⨆ u, ‖q.1 u‖ₑ from hq)
    refine ⟨u, ?_⟩
    have h2 : (1 : ℝ) < ‖q.1 u‖ := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff_of_nonneg zero_le_one] at hu
      exact hu
    linarith

theorem exists_sett (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (hβ : 0 < β ∧ β ≤ 1)
    (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    ∃ n : Measure Mk, SigmaFinite n ∧ β = expo ρ / 2 ∧ Sett σ ρ β Z 𝓕 ℓ n P := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨n₀, hs, -, -, -, hn₀⟩ := MoT.Pf.S02_B7m.lemma_2_2 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ h𝓕) hZ.cont hβ.1 (index_lt hσ hρ hZ hβ hℓ) hℓ
  exact ⟨n₀, hs, sett_of hσ hρ hZ h𝓕 hβ hℓ hn₀⟩

/-! ## The whole path -/

/-- Two càdlàg paths which agree at the dyadic times agree. -/
lemma eq_of_dyadic {x y : ℝ≥0 → ℝ} (hx : IsCadlag x) (hy : IsCadlag y)
    (h : ∀ q, x (MoT.Pf.S02_B3b.dd q) = y (MoT.Pf.S02_B3b.dd q)) : x = y := by
  funext v
  have hup : Tendsto (fun k => MoT.Pf.S02_B3b.up k v) atTop (𝓝[>] v) :=
    tendsto_nhdsWithin_iff.2 ⟨MoT.Pf.S02_B3b.tendsto_of_between (fun k => (MoT.Pf.S02_B3b.lt_up k v).le)
      (fun k => MoT.Pf.S02_B3b.up_le k v), Eventually.of_forall fun k => MoT.Pf.S02_B3b.lt_up k v⟩
  refine tendsto_nhds_unique ((hx.isRightContinuous v).tendsto.comp hup) (((hy.isRightContinuous v).tendsto.comp hup).congr fun k => ?_)
  simp only [Function.comp_apply, MoT.Pf.S02_B3b.up_eq, h]

variable {c : ℝ}

/-- The jump measure on the axis `b` is Poisson with the stable intensity, in a measurable version. -/
theorem exists_version [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P)
    (hc : ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) :
    ∃ N : Ω → Measure (ℝ≥0 × Mk), Measurable N ∧ IsPoisson N (leb.prod n) P ∧ (∀ᵐ ω ∂P, pts (path Z ω) (path ℓ ω) = N ω) ∧
      ∀ b, IsPoisson (fun ω => axM b (N ω)) (IntSt c (expo ρ)) P := by
  have q1 : IsPoisson (h.aem.mk _) (leb.prod n) P :=
    MoT.POIA.isPoisson_of_identDistrib h.hn (IdentDistrib.of_ae_eq h.aem h.aem.ae_eq_mk)
  refine ⟨h.aem.mk _, h.aem.measurable_mk, q1, h.aem.ae_eq_mk, fun b => ?_⟩
  have q2 := MoT.POIA.isPoisson_map (MoT.POIA.isPoisson_restrict q1 (MeasurableSet.univ.prod (measurableSet_Ax b))) (measurable_jp b)
  rwa [show ((leb.prod n).restrict (univ ×ˢ Ax b)).map (jp b) = IntSt c (expo ρ) from axM_intensity b (hc b)] at q2

/-- The sampled path. -/
def smp (Z : ℝ≥0 → Ω → ℝ × ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (v : ℝ≥0) (ω : Ω) : ℝ × ℝ := Z (invR (path ℓ ω) v) ω

lemma cadlag_smp (h : Sett σ ρ β Z 𝓕 ℓ n P) (b : Bool) : ∀ᵐ ω ∂P, IsCadlag fun v => cr b (smp Z ℓ v ω) := by
  filter_upwards [h.hℓ.levy.cadlag] with ω hω
  have hk : Continuous fun x : ℝ × (ℝ × ℝ) => cr b x.2 := (cr b).continuous.comp continuous_snd
  refine ⟨fun v => (hk.tendsto _).comp (hω.isRightContinuous v), fun v => ?_⟩
  obtain ⟨l, hl⟩ := hω.tendsto_nhdsLT v
  exact ⟨_, (hk.tendsto l).comp hl⟩

theorem path_eq [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c)
    (hc : ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) (b : Bool) :
    ∀ᵐ ω ∂P, (fun v => cr b (smp Z ℓ v ω)) = fun v => Phi c (expo ρ) (axM b (pts (path Z ω) (path ℓ ω))) v := by
  obtain ⟨N, hNm, -, hN, hb⟩ := exists_version h hc
  have h1 : ∀ᵐ ω ∂P, ∀ q, cr b (smp Z ℓ (MoT.Pf.S02_B3b.dd q) ω) =
      Phi c (expo ρ) (axM b (pts (path Z ω) (path ℓ ω))) (MoT.Pf.S02_B3b.dd q) := ae_all_iff.2 fun q => coord_eq h hc0 b (hc b) _
  filter_upwards [h1, hN, cadlag_smp h b, cadlag_Phi (hb b) ((measurable_axM b).comp hNm) hc0 h.hp] with ω a1 a2 a3 a4
  refine eq_of_dyadic a3 ?_ a1
  rw [a2]; exact a4

/-- A process with the paths of a stable process is stable. -/
lemma posStable_congr {p c : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hY : IsPosStable p c Y P) (h : ∀ᵐ ω ∂P, path X ω = path Y ω) :
    IsPosStable p c X P := by
  have ht : ∀ t, X t =ᵐ[P] Y t := fun t => h.mono fun ω hω => congrFun hω t
  refine ⟨⟨fun t => (hY.meas t).congr (ht t).symm, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hY.zero, ht 0] with ω h1 h2
    rw [h2, h1]
  · intro k s hs
    exact (hY.indep k s hs).congr fun i => ((ht _).sub (ht _)).symm
  · intro s t hst
    have h1 : IdentDistrib (fun ω => X t ω - X s ω) (fun ω => Y t ω - Y s ω) P P :=
      IdentDistrib.of_ae_eq (((hY.meas t).sub (hY.meas s)).congr ((ht t).sub (ht s)).symm) ((ht t).sub (ht s))
    exact h1.trans ((hY.stat s t hst).trans (IdentDistrib.of_ae_eq (hY.meas _) (ht _).symm))
  · filter_upwards [hY.cadlag, h] with ω h1 h2
    rw [h2]; exact h1
  · intro t l hl
    rw [← hY.laplace t l hl]
    exact integral_congr_ae ((ht t).mono fun ω h => by simp only [h])

/-- **2.C9 (b).** -/
theorem pair [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c)
    (hc : ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) : IsPosStablePair (expo ρ) c (smp Z ℓ) P := by
  obtain ⟨N, hNm, hNp, hN, hb⟩ := exists_version h hc
  have hpath : ∀ b, ∀ᵐ ω ∂P, path (fun v ω => cr b (smp Z ℓ v ω)) ω = path (fun v ω => Phi c (expo ρ) (axM b (N ω)) v) ω := fun b => by
    filter_upwards [path_eq h hc0 hc b, hN] with ω a1 a2
    rw [a2] at a1; exact a1
  have hst : ∀ b, IsPosStable (expo ρ) c (fun v ω => cr b (smp Z ℓ v ω)) P := fun b =>
    posStable_congr (posStable_Phi (hb b) ((measurable_axM b).comp hNm) hc0 h.hp) (hpath b)
  refine ⟨hst true, hst false, ?_⟩
  have hdis : Disjoint ((univ : Set ℝ≥0) ×ˢ Ax true) (univ ×ˢ Ax false) :=
    disjoint_left.2 fun x h1 h2 => h1.2.1.ne' h2.2.2
  have hind := MoT.POIA.indepFun_restrict hNp hNm.aemeasurable (MeasurableSet.univ.prod (measurableSet_Ax true))
    (MeasurableSet.univ.prod (measurableSet_Ax false)) hdis
  have hφ : ∀ b, Measurable fun ν : Measure (ℝ≥0 × Mk) => fun v => Phi c (expo ρ) (ν.map (jp b)) v := fun b =>
    measurable_pi_iff.2 fun v => (measurable_Phi c (expo ρ) v).comp (Measure.measurable_map _ (measurable_jp b))
  exact (hind.comp (hφ true) (hφ false)).congr ((hpath true).mono fun _ hω => hω.symm)
    ((hpath false).mono fun _ hω => hω.symm)

/-! ## Change of the speed -/

lemma invR_mul (ℓ : ℝ≥0 → ℝ≥0) {a : ℝ≥0} (ha : 0 < a) (v : ℝ≥0) : invR (fun t => a * ℓ t) v = invR ℓ (v / a) := by
  unfold invR
  congr 1
  ext t
  exact (div_lt_iff₀' ha).symm

lemma tendsto_div_lt {a : ℝ≥0} (ha : 0 < a) (v : ℝ≥0) :
    Tendsto (fun t : ℝ≥0 => t / a) (𝓝[<] v) (𝓝[<] (v / a)) ∧ Tendsto (fun t : ℝ≥0 => t / a) (𝓝[>] v) (𝓝[>] (v / a)) := by
  have hcont : Continuous fun t : ℝ≥0 => t / a := by fun_prop
  exact ⟨tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto v).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht =>
      div_lt_div_of_pos_right ht ha⟩,
    tendsto_nhdsWithin_iff.2 ⟨(hcont.tendsto v).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun t ht =>
      div_lt_div_of_pos_right ht ha⟩⟩

lemma posStable_speed {p c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hX : IsPosStable p c X P) {a : ℝ≥0} (ha : 0 < a) :
    IsPosStable p (c / a) (fun v => X (v / a)) P := by
  have hm : Monotone fun t : ℝ≥0 => t / a := fun s t h => div_le_div_of_nonneg_right h zero_le
  refine ⟨⟨fun t => hX.meas _, ?_, fun k s hs => hX.indep k (fun i => s i / a) (hm.comp hs), fun s t hst => ?_, ?_⟩, fun t l hl => ?_⟩
  · simpa using hX.zero
  · have := hX.stat (s / a) (t / a) (hm hst)
    rwa [← NNReal.sub_div] at this
  · filter_upwards [hX.cadlag] with ω hω
    refine ⟨fun v => (hω.isRightContinuous (v / a)).tendsto.comp (tendsto_div_lt ha v).2, fun v => ?_⟩
    obtain ⟨l, hl⟩ := hω.tendsto_nhdsLT (v / a)
    exact ⟨l, hl.comp (tendsto_div_lt ha v).1⟩
  · rw [hX.laplace (t / a) l hl]
    congr 1
    push_cast
    ring

theorem pair_speed {p c : ℝ} {X : ℝ≥0 → Ω → ℝ × ℝ} (hX : IsPosStablePair p c X P) {a : ℝ≥0} (ha : 0 < a) :
    IsPosStablePair p (c / a) (fun v => X (v / a)) P := by
  refine ⟨posStable_speed hX.fst ha, posStable_speed hX.snd ha, ?_⟩
  have hφ : Measurable fun f : ℝ≥0 → ℝ => fun v => f (v / a) := measurable_pi_iff.2 fun v => measurable_pi_apply _
  exact hX.indep.comp hφ hφ

end MoT.S02C9
