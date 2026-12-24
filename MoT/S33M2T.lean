import MoT.S33M2S
import MoT.S33M2F
import MoT.S33M2G
import MoT.S33M2L

/-!
# 33.M2, part T: the law of one step and of all steps
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1 MoT.Sec27

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- The path stopped at `s`. -/
def stpd (z : ℝ≥0 → ℝ) (s : ℝ≥0) (u : ℝ≥0) : ℝ := ev z (min u s)

/-- The size of the jump at `q.1`, read on the path stopped there. -/
def szA (q : ℝ≥0 × (ℝ≥0 → ℝ)) : ℝ :=
  limUnder atTop fun m : ℕ => ev q.2 q.1 - q.2 (((⌈q.1 * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m)

/-- The path with past `q` and increments `w` after it. -/
def glue (q : ℝ≥0 × (ℝ≥0 → ℝ)) (w : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := if t < q.1 then q.2 t else ev q.2 q.1 + ev w (t - q.1)

theorem ev_stpd {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (s : ℝ≥0) : ev (stpd z s) s = z s := by
  rw [ev_eq, stpd, min_self, ev_cad hz]
  refine ContinuousWithinAt.congr (f := fun _ => z s) continuousWithinAt_const (fun y hy => ?_) ?_
  · rw [stpd, min_eq_right hy, ev_cad hz]
  · rw [stpd, min_self, ev_cad hz]

theorem szA_eq {z : ℝ≥0 → ℝ} (hz : IsCadlag z) {s : ℝ≥0} (hs : 0 < s) : szA (s, stpd z s) = jump z s := by
  have h1 := tendsto_cell hz hs
  have h2 : Tendsto (fun m : ℕ => z ((⌈s * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m)) atTop (𝓝 (z s)) := (cad_right hz s).tendsto.comp (tendsto_dyad s)
  have h3 := (tendsto_const_nhds (x := z s)).sub (h2.sub h1)
  rw [sub_sub_cancel] at h3
  refine Tendsto.limUnder_eq (h3.congr fun m => ?_)
  have h4 : (((⌈s * 2 ^ m⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ m) ≤ s := by
    rw [div_le_iff₀ (by positivity)]
    have h5 : ⌈s * 2 ^ m⌉₊ - 1 < ⌈s * 2 ^ m⌉₊ := Nat.sub_lt (Nat.ceil_pos.2 (by positivity)) one_pos
    exact (Nat.lt_ceil.1 h5).le
  show z s - (z _ - (z _ - z _)) = ev (stpd z s) s - stpd z s _
  rw [ev_stpd hz, stpd, min_eq_left h4, ev_cad hz, sub_sub_cancel]

theorem glue_aft {z : ℝ≥0 → ℝ} (hz : IsCadlag z) (s : ℝ≥0) : glue (s, stpd z s) (aft z s) = z := by
  funext t
  simp only [glue]
  split_ifs with h
  · rw [stpd, min_eq_left h.le, ev_cad hz]
  · rw [ev_stpd hz, ev_cad (aft_cadlag hz s), aft_eq hz, add_tsub_cancel_of_le (not_lt.1 h)]; ring

theorem glue_stp {z : ℝ≥0 → ℝ} (hz : IsCadlag z) {s : ℝ≥0} (hw : Reg (aft z s)) {N : ℕ} (hN : 1 ≤ N) {h : ℝ} (hh : 0 < h) :
    glue (s, stpd z s) (Ro N h (aft z s)) = stp N h z s := by
  funext t
  simp only [glue, stp]
  split_ifs with h
  · rw [stpd, min_eq_left h.le, ev_cad hz]
  · rw [ev_stpd hz, ev_cad (Ro_cadlag hw hN hh), ev_cad hz]

section
variable {α : Type*} [MeasurableSpace α] {z : α → ℝ≥0 → ℝ} {σ : α → ℝ≥0} {h : α → ℝ}

theorem measurable_aft (hz : Measurable z) (hσ : Measurable σ) : Measurable fun a => aft (z a) (σ a) :=
  measurable_pi_iff.2 fun u => (meas_ev (z := z) hz (hσ.add_const u)).sub (meas_ev (z := z) hz hσ)

theorem measurable_stp (N : ℕ) (hz : Measurable z) (hσ : Measurable σ) (hh : Measurable h) :
    Measurable fun a => stp N (h a) (z a) (σ a) := by
  refine measurable_pi_iff.2 fun t => Measurable.ite (measurableSet_lt measurable_const hσ) ((measurable_pi_apply t).comp hz) ?_
  exact (meas_ev (z := z) hz hσ).add (measurable_Ro N hh (measurable_aft hz hσ) (measurable_const.sub hσ))
end

theorem measurable_szA : Measurable szA := by
  refine (StronglyMeasurable.limUnder fun m : ℕ => Measurable.stronglyMeasurable ?_).measurable
  refine (meas_ev (z := fun q : ℝ≥0 × (ℝ≥0 → ℝ) => q.2) measurable_snd measurable_fst).sub ?_
  refine meas_select (κ := fun q : ℝ≥0 × (ℝ≥0 → ℝ) => ⌈q.1 * 2 ^ m⌉₊ - 1) (f := fun k q => q.2 ((k : ℝ≥0) / 2 ^ m)) ?_ fun k => ?_
  · exact (measurable_from_nat (f := fun k => k - 1)).comp (measurable_fst.mul_const _).nat_ceil
  · exact (measurable_pi_apply _).comp measurable_snd

theorem measurable_glue : Measurable fun q : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) => glue q.1 q.2 := by
  have m1 : Measurable fun q : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) => q.1.1 := measurable_fst.comp measurable_fst
  have m2 : Measurable fun q : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) => q.1.2 := measurable_snd.comp measurable_fst
  refine measurable_pi_iff.2 fun t => Measurable.ite (measurableSet_lt measurable_const m1) ((measurable_pi_apply t).comp m2) ?_
  exact (meas_ev (z := fun q : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) => q.1.2) m2 m1).add
    (meas_ev (z := fun q : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) => q.2) measurable_snd (measurable_const.sub m1))

theorem nn_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0} (h : ∀ c, MeasurableSet {a | f a ≤ c}) : Measurable f :=
  measurable_of_Iic h

theorem pair_meas {α : Type*} [MeasurableSpace α] {f : α → ℝ≥0} {g : α → ℝ≥0 → ℝ} (hf : Measurable f)
    (hg : ∀ u, Measurable fun a => g a u) : Measurable fun a => (f a, g a) := hf.prodMk (measurable_pi_iff.2 hg)

/-- What is known almost surely about the `n`-th large jump of a regular path. -/
theorem ae_big (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∀ᵐ ω ∂P, bigJump (path X ω) ε n = tm ε n (path X ω) ∧ 0 < tm ε n (path X ω) ∧
      ε < jump (path X ω) (tm ε n (path X ω)) ∧ sz ε n (path X ω) = jump (path X ω) (tm ε n (path X ω)) := by
  filter_upwards [ae_total hp hX hε] with ω h
  obtain ⟨r, h1, h2, h3, h4, -⟩ := bigJump_eq h.1 hε h.2 n
  exact ⟨h1.trans h2.symm, h2 ▸ h3, h2.symm ▸ h4, by rw [sz_eq h.1 h3 h2, h2]⟩

/-- A change of the second of two independent variables which keeps its law keeps the joint law. -/
theorem kick_law {Q W V : Type*} [MeasurableSpace Q] [MeasurableSpace W] [MeasurableSpace V] {q : Ω → Q} {w : Ω → W} (hq : Measurable q)
    (hw : Measurable w) {ν : Measure W} [IsProbabilityMeasure ν] (hprod : P.map (fun ω => (q ω, w ω)) = (P.map q).prod ν)
    {R : Q → W → W} (hR : Measurable (Function.uncurry R)) (hRν : ∀ᵐ r ∂P.map q, ν.map (R r) = ν) {g : Q × W → V} (hg : Measurable g) :
    P.map (fun ω => g (q ω, R (q ω) (w ω))) = P.map (fun ω => g (q ω, w ω)) := by
  have : IsProbabilityMeasure (P.map q) := (Measure.isProbabilityMeasure_map_iff hq.aemeasurable).2 inferInstance
  have hs := (MeasurePreserving.id (P.map q)).skew_product hR hRν
  have m1 : Measurable fun ω => (q ω, w ω) := hq.prodMk hw
  have m2 : Measurable fun ω => (q ω, R (q ω) (w ω)) := hq.prodMk (hR.comp m1)
  have h1 : P.map (fun ω => (q ω, R (q ω) (w ω))) = P.map (fun ω => (q ω, w ω)) := by
    have h2 := Measure.map_map (μ := P) hs.measurable m1
    rw [hprod, hs.map_eq] at h2
    exact h2.symm.trans hprod.symm
  have h3 := Measure.map_map (μ := P) hg m2
  have h4 := Measure.map_map (μ := P) hg m1
  rw [h1] at h3
  exact h3.symm.trans h4

/-- **The past of the jump and the increments after it.** -/
theorem step_past (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ q : Ω → ℝ≥0 × (ℝ≥0 → ℝ), Measurable q ∧ (∀ᵐ ω ∂P, q ω = (tm ε n (path X ω), stpd (path X ω) (tm ε n (path X ω)))) ∧
      P.map (fun ω => (q ω, aft (path X ω) (q ω).1)) = (P.map q).prod (P.map (path X)) ∧ ∀ᵐ ω ∂P, Reg (aft (path X ω) (q ω).1) := by
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  obtain ⟨𝓕, h𝓕⟩ := MoT.Pf.S27_F3.f3_marked_filtration hp hX hXm (hasMarks_unit hXm)
  have h𝓕 := h𝓕.incr
  obtain ⟨τ, hτ, hτe⟩ := (MoT.Pf.S27_F1.f1_bigJump_stopping hp hX h𝓕 ε hε n).2
  have hτ1 : Measurable[hτ.measurableSpace] τ := by
    refine @nn_meas Ω hτ.measurableSpace τ fun c => ?_
    have := hτ.measurableSet_le' c
    simp only [WithTop.coe_le_coe] at this
    exact this
  have hτm : Measurable τ := hτ1.mono hτ.measurableSpace_le le_rfl
  have hb := ae_big hp hX hε n
  have hτt : ∀ᵐ ω ∂P, τ ω = tm ε n (path X ω) := by
    filter_upwards [hτe, hb] with ω h1 h2
    exact h1.trans h2.1
  obtain ⟨hI, hind⟩ := MoT.Pf.S27_F3.f3_strong_markov_path hp hX h𝓕 τ hτ
  set I : Ω → ℝ≥0 → ℝ := fun ω u => X (τ ω + u) ω - X (τ ω) ω with hIdef
  have hIa : ∀ᵐ ω ∂P, I ω = aft (path X ω) (τ ω) := by
    filter_upwards [hX.cadlag] with ω h
    funext u
    rw [aft_eq h]
    rfl
  have hw : Measurable fun ω => aft (path X ω) (τ ω) := measurable_aft hpath hτm
  -- the past
  set q : Ω → ℝ≥0 × (ℝ≥0 → ℝ) := fun ω => (τ ω, stpd (path X ω) (τ ω)) with hq
  have hq1 : Measurable[hτ.measurableSpace] q :=
    @pair_meas Ω hτ.measurableSpace _ _ hτ1 fun u => stopped_meas h𝓕 hXm hX.cadlag hτ hτm u
  have hqm : Measurable q := hq1.mono hτ.measurableSpace_le le_rfl
  have hqI : IndepFun q I P := indep_of_indep_of_le_left hind hq1.comap_le
  have hqw : IndepFun q (fun ω => aft (path X ω) (τ ω)) P := hqI.congr EventuallyEq.rfl hIa
  have hlaw : P.map (fun ω => aft (path X ω) (τ ω)) = P.map (path X) :=
    (Measure.map_congr hIa).symm.trans hI.map_eq
  have hprod : P.map (fun ω => (q ω, aft (path X ω) (τ ω))) = (P.map q).prod (P.map (path X)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hqm.aemeasurable hw.aemeasurable).1 hqw, hlaw]
  -- regular increments
  have hreg : ∀ᵐ ω ∂P, Reg (aft (path X ω) (τ ω)) := by
    have hIp : IsPosStable p 1 (fun u ω => I ω u) P := by
      refine posStable_of_law hX hI (fun u => ?_) ?_
      · exact (measurable_pi_apply u).comp_aemeasurable hI.aemeasurable_fst
      · filter_upwards [hIa, hX.cadlag] with ω h1 h2
        show IsCadlag (I ω)
        rw [h1]
        exact aft_cadlag h2 _
    filter_upwards [ae_reg hp hIp, hIa] with ω h1 h2
    rw [← h2]
    exact h1
  refine ⟨q, hqm, ?_, hprod, hreg⟩
  filter_upwards [hτt] with ω h
  rw [← h]

/-- The reversal of the increments, with the size read from the past. -/
def kick (N : ℕ) (r : ℝ≥0 × (ℝ≥0 → ℝ)) (w : ℝ≥0 → ℝ) : ℝ≥0 → ℝ := Ro N (szA r / N) w

theorem measurable_kick (N : ℕ) : Measurable (Function.uncurry (kick N)) := by
  have h : Measurable fun r : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) => szA r.1 / (N : ℝ) := (measurable_szA.comp measurable_fst).div_const _
  exact measurable_pi_iff.2 fun t => measurable_Ro N h measurable_snd measurable_const

theorem kick_keep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ≥0 × (ℝ≥0 → ℝ)} (hr : 0 < szA r) : (P.map (path X)).map (kick N r) = P.map (path X) := by
  have h1 := Ro_law hp hX hXm (div_pos hr (by exact_mod_cast hN : (0 : ℝ) < N)) N
  have h2 : Measurable (kick N r) := measurable_pi_iff.2 fun t => measurable_Ro N measurable_const measurable_id measurable_const
  have h3 : Measurable (path X) := measurable_pi_iff.2 hXm
  exact (Measure.map_map h2 h3).trans h1

/-- **One step keeps the law**, and the increments after the jump are as needed. -/
theorem step_law (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) {ε : ℝ} (hε : 0 < ε) (n : ℕ)
    {N : ℕ} (hN : 1 ≤ N) :
    P.map (fun ω => stp N (sz ε n (path X ω) / N) (path X ω) (tm ε n (path X ω))) = P.map (path X) ∧
      ∀ᵐ ω ∂P, Reg (aft (path X ω) (tm ε n (path X ω))) ∧ Lc (aft (path X ω) (tm ε n (path X ω))) (sz ε n (path X ω)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hpath : Measurable (path X) := measurable_pi_iff.2 hXm
  have hb := ae_big hp hX hε n
  obtain ⟨q, hqm, hqe, hprod, hreg⟩ := step_past hp hX hXm hε n
  have hτt : ∀ᵐ ω ∂P, (q ω).1 = tm ε n (path X ω) := hqe.mono fun ω h => by rw [h]
  have hw : Measurable fun ω => aft (path X ω) (q ω).1 := measurable_aft hpath (measurable_fst.comp hqm)
  have : IsProbabilityMeasure (P.map q) := (Measure.isProbabilityMeasure_map_iff hqm.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map (path X)) := (Measure.isProbabilityMeasure_map_iff hpath.aemeasurable).2 inferInstance
  -- the size
  have hsz : ∀ᵐ ω ∂P, szA (q ω) = sz ε n (path X ω) := by
    filter_upwards [hqe, hb, hX.cadlag] with ω h1 h2 h3
    rw [h1, szA_eq h3 h2.2.1, h2.2.2.2]
  have hpos : ∀ᵐ r ∂(P.map q), 0 < szA r := by
    refine (ae_map_iff hqm.aemeasurable (measurableSet_lt measurable_const measurable_szA)).2 ?_
    filter_upwards [hsz, hb] with ω h1 h2
    rw [h1, h2.2.2.2]
    exact hε.trans h2.2.2.1
  have hLc : ∀ᵐ ω ∂P, Lc (aft (path X ω) (q ω).1) (szA (q ω)) := by
    have hm : MeasurableSet {r : (ℝ≥0 × (ℝ≥0 → ℝ)) × (ℝ≥0 → ℝ) | Lc r.2 (szA r.1)} :=
      (measurable_snd.prodMk (measurable_szA.comp measurable_fst)) measurableSet_Lc
    have h1 : ∀ᵐ r ∂((P.map q).prod (P.map (path X))), Lc r.2 (szA r.1) := by
      refine (Measure.ae_prod_iff_ae_ae hm).2 ?_
      filter_upwards [hpos] with r hr
      exact (ae_map_iff hpath.aemeasurable ((measurable_id.prodMk measurable_const) measurableSet_Lc)).2 (ae_Lc hp hX hr)
    rw [← hprod] at h1
    exact ae_of_ae_map (hqm.prodMk hw).aemeasurable h1
  constructor
  · have hg := measurable_kick N
    have hR : ∀ᵐ r ∂P.map q, (P.map (path X)).map (kick N r) = P.map (path X) := by
      filter_upwards [hpos] with r hr
      exact kick_keep hp hX hXm hN hr
    have h2 := kick_law hqm hw hprod hg hR measurable_glue
    refine (Measure.map_congr ?_).trans (h2.trans (Measure.map_congr ?_))
    · filter_upwards [hqe, hsz, hreg, hX.cadlag, hb] with ω h3 h4 h5 h6 h7
      rw [h3] at h5
      rw [kick, h4, h3]
      exact (glue_stp h6 h5 hN (div_pos (by rw [h7.2.2.2]; exact hε.trans h7.2.2.1) hN')).symm
    · filter_upwards [hX.cadlag, hqe] with ω h h'
      rw [h']
      exact glue_aft h _
  · filter_upwards [hreg, hLc, hτt, hsz] with ω h1 h2 h3 h4
    rw [h4] at h2
    rw [← h3]
    exact ⟨h1, h2⟩

end MoT.S33M2
