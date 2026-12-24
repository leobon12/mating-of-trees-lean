import MoT.POIAI
import MoT.Pf.S27_F1e

/-!
# 27.F1: the marked jumps of the stable process, and its large jumps as stopping times

The times, sizes and marks of the jumps of the spectrally positive stable process form a Poisson process, and the `n`-th jump
larger than a level exists and is a stopping time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F1

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type*} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}

/-! ## Words of the statements -/

/-- The jump measure `c_p z^{-1-p} dz` on `z > 0`. -/
def levyUp (p : ℝ) : Measure ℝ := (volume.restrict (Ioi (0 : ℝ))).withDensity fun z => ENNReal.ofReal (cStable p * z ^ (-1 - p))

instance (p : ℝ) : SFinite (levyUp p) := by unfold levyUp; infer_instance

/-- The marks `D r` at the jump times of `X` are, given the path, independent with the laws `K (ΔX_r)`. -/
def HasMarks (K : Kernel ℝ 𝓓) (X : ℝ≥0 → Ω → ℝ) (D : ℝ≥0 → Ω → 𝓓) (P : Measure Ω) : Prop :=
  Measurable (fun q : ℝ≥0 × Ω => D q.1 q.2) ∧
    CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))

/-- The time of the `n`-th (from `0`) jump of size larger than `ε`. -/
def bigJump (x : ℝ≥0 → ℝ) (ε : ℝ) : ℕ → ℝ≥0
  | 0 => sInf {r | r ∈ jumps x ∧ ε < jump x r}
  | n + 1 => sInf {r | bigJump x ε n < r ∧ r ∈ jumps x ∧ ε < jump x r}

/-! ## Infinitely many large jumps -/

lemma PiSt_Ioi {c p u : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) (hu : 0 < u) : PiSt c p (Ioi u) ≠ ⊤ ∧ PiSt c p (Ioi u) ≠ 0 := by
  have h : PiSt c p (Ioi u) = ENNReal.ofReal (c * cStable p * u ^ (((0 : ℕ) : ℝ) - p) / (p - (0 : ℕ))) := by
    rw [← tail_pow hc hp hu 0 (by push_cast; linarith [hp.1])]
    simp
  rw [h]
  refine ⟨ENNReal.ofReal_ne_top,
    (ENNReal.ofReal_pos.2 (div_pos (mul_pos (mul_pos hc (cStable_pos hp)) (Real.rpow_pos_of_pos hu _)) ?_)).ne'⟩
  push_cast; linarith [hp.1]

/-- There are infinitely many points with size above any level. -/
lemma ae_top {c p ε : ℝ} (hc : 0 < c) (hp : 1 < p ∧ p < 2) (hε : 0 < ε) {N : Ω → Measure (ℝ≥0 × ℝ)}
    (hN : IsPoisson N (IntSt c p) P) (hNm : Measurable N) : ∀ᵐ ω ∂P, N ω (univ ×ˢ Ioi ε) = ⊤ := by
  obtain ⟨hat, ha0⟩ := PiSt_Ioi hc hp hε
  set a : ℝ≥0 := (PiSt c p (Ioi ε)).toNNReal with ha
  have ha' : 0 < a := ENNReal.toNNReal_pos ha0 hat
  have hle : ∀ m : ℕ, P {ω | N ω (univ ×ˢ Ioi ε) ≤ m} = 0 := by
    intro m
    have h1 : ∀ k : ℕ, P {ω | N ω (univ ×ˢ Ioi ε) ≤ m}
        ≤ ∑ j ∈ Finset.range (m + 1), ENNReal.ofReal (Real.exp (-((k * a : ℝ≥0) : ℝ)) * ((k * a : ℝ≥0) : ℝ) ^ j / j.factorial) := by
      intro k
      have hA : MeasurableSet (Iic (k : ℝ≥0) ×ˢ Ioi ε) := measurableSet_Iic.prod measurableSet_Ioi
      have hM : IntSt c p (Iic (k : ℝ≥0) ×ˢ Ioi ε) = ((k * a : ℝ≥0) : ℝ≥0∞) := by
        rw [IntSt, Measure.prod_prod, leb_Iic, ENNReal.coe_mul, ha, ENNReal.coe_toNNReal hat]
      have hlaw := hN.law _ hA (by rw [hM]; exact ENNReal.coe_ne_top)
      rw [hM, ENNReal.toNNReal_coe] at hlaw
      have h2 : P {ω | N ω (Iic (k : ℝ≥0) ×ˢ Ioi ε) ≤ m} = poissonMeasure (k * a) (Iic m) := by
        have h3 := Measure.map_apply_of_aemeasurable (μ := P) hlaw.aemeasurable
          (measurableSet_Iic (a := (m : ℝ≥0∞)))
        rw [hlaw.map_eq, Measure.map_apply (by fun_prop) measurableSet_Iic] at h3
        refine h3.symm.trans (congrArg _ ?_)
        ext j
        simp
      refine (measure_mono fun ω h => (measure_mono (prod_mono (subset_univ _) le_rfl)).trans h).trans (h2.le.trans ?_)
      rw [show (Iic m : Set ℕ) = ⋃ j ∈ Finset.range (m + 1), {j} by
        ext j; simp [Nat.lt_succ_iff]]
      refine (measure_biUnion_finset_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      rw [poissonMeasure_singleton]
    have h4 : Tendsto (fun k : ℕ => ∑ j ∈ Finset.range (m + 1),
        ENNReal.ofReal (Real.exp (-((k * a : ℝ≥0) : ℝ)) * ((k * a : ℝ≥0) : ℝ) ^ j / j.factorial)) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∑ _j ∈ Finset.range (m + 1), 0 by simp]
      refine tendsto_finsetSum _ fun j _ => ?_
      have h5 : Tendsto (fun k : ℕ => ((k * a : ℝ≥0) : ℝ)) atTop atTop := by
        simp only [NNReal.coe_mul, NNReal.coe_natCast]
        exact Tendsto.atTop_mul_const (NNReal.coe_pos.2 ha') tendsto_natCast_atTop_atTop
      have h6 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero j).comp h5).div_const (j.factorial : ℝ)
      rw [zero_div] at h6
      have h7 := ENNReal.tendsto_ofReal h6
      rw [ENNReal.ofReal_zero] at h7
      refine h7.congr fun k => ?_
      rw [Function.comp_apply, mul_comm]
    exact nonpos_iff_eq_zero.1 (ge_of_tendsto' h4 h1)
  have : ∀ᵐ ω ∂P, ∀ m : ℕ, ¬ N ω (univ ×ˢ Ioi ε) ≤ m := by
    refine ae_all_iff.2 fun m => ?_
    rw [ae_iff]
    simpa only [not_not] using hle m
  filter_upwards [this] with ω h
  by_contra hne
  obtain ⟨m, hm⟩ := ENNReal.exists_nat_gt hne
  exact h m hm.le

lemma total_eq_top {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε)
    (h : markMeasure (jumps x) (jump x) (univ ×ˢ Ioi ε) = ⊤) : total ε x = ⊤ := by
  set S : Set ℝ≥0 := {r | r ∈ jumps x ∧ ε < jump x r} with hS
  have hA : MeasurableSet (univ ×ˢ Ioi ε : Set (ℝ≥0 × ℝ)) := MeasurableSet.univ.prod measurableSet_Ioi
  have h1 : markMeasure (jumps x) (jump x) (univ ×ˢ Ioi ε) = (S.encard : ℝ≥0∞) := by
    rw [markMeasure, Measure.sum_apply _ hA, ← ENNReal.tsum_set_one,
      tsum_subtype (jumps x) (fun v => Measure.dirac (v, jump x v) (univ ×ˢ Ioi ε)),
      tsum_subtype S (fun _ => (1 : ℝ≥0∞))]
    refine tsum_congr fun v => ?_
    by_cases hv : v ∈ jumps x
    · rw [indicator_of_mem hv, Measure.dirac_apply' _ hA]
      by_cases hv' : ε < jump x v
      · rw [indicator_of_mem (show v ∈ S from ⟨hv, hv'⟩),
          indicator_of_mem (show (v, jump x v) ∈ univ ×ˢ Ioi ε from ⟨mem_univ _, hv'⟩), Pi.one_apply]
      · rw [indicator_of_notMem (show v ∉ S from fun h => hv' h.2),
          indicator_of_notMem (show (v, jump x v) ∉ univ ×ˢ Ioi ε from fun h => hv' h.2)]
    · rw [indicator_of_notMem hv, indicator_of_notMem (show v ∉ S from fun h => hv h.1)]
  have hinf : S.Infinite := by
    intro hfin
    rw [h1, ← hfin.cast_ncard_eq] at h
    rw [ENat.toENNReal_coe] at h
    exact ENNReal.natCast_ne_top _ h
  refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
  obtain ⟨F, hFS, hFf, hFc⟩ := hinf.exists_subset_ncard_eq n
  obtain ⟨M, hM⟩ := hFf.bddAbove
  obtain ⟨k, hk⟩ := exists_nat_ge M
  refine le_trans ?_ (le_iSup (fun k : ℕ => cnt ε k x) k)
  rw [cnt_eq hx hε, ← hFc, hFf.cast_ncard_eq]
  refine encard_le_encard fun r hr => ⟨⟨pos_of_jump (x := x) (hε.trans (hFS hr).2).ne', (hM hr).trans hk⟩, (hFS hr).2⟩

/-- The stable process has infinitely many jumps above any level. -/
lemma ae_total (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂P, IsCadlag (path X ω) ∧ total ε (path X ω) = ⊤ := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  filter_upwards [hae, ae_top one_pos hp hε hN hNm] with ω h ht
  exact ⟨h.1, total_eq_top h.1 hε (h.2.2.2 ▸ ht)⟩

/-! ## F1(a): the marked process -/

/-- Different indices stand for jumps at different times. -/
lemma idx_inj {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {q q' : ℕ × ℕ} (hq : q ∈ idx x) (hq' : q' ∈ idx x)
    (h : tm (lev q.1) q.2 x = tm (lev q'.1) q'.2 x) : q = q' := by
  have key : ∀ q : ℕ × ℕ, q ∈ idx x → ∃ r, tm (lev q.1) q.2 x = r ∧ jump x r ∈ band q.1 ∧
      (big (lev q.1) r x).encard = (q.2 + 1 : ℕ) := by
    intro q hq
    obtain ⟨r, hr0, -, henc, htm⟩ := exists_nth hx (lev_pos q.1) hq.1
    exact ⟨r, htm, sz_eq hx hr0 htm ▸ hq.2, henc⟩
  obtain ⟨r, h1, h3, h4⟩ := key q hq
  obtain ⟨r', h1', h3', h4'⟩ := key q' hq'
  have hrr : r = r' := by rw [← h1, ← h1']; exact h
  subst hrr
  have hj : q.1 = q'.1 := band_unique h3 h3'
  have hn : q.2 = q'.2 := by
    rw [hj, h4'] at h4
    exact_mod_cast (Nat.succ_injective (by exact_mod_cast h4 : q'.2 + 1 = q.2 + 1)).symm
  exact Prod.ext hj hn

lemma idx_jump {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {q : ℕ × ℕ} (hq : q ∈ idx x) :
    tm (lev q.1) q.2 x ∈ jumps x ∧ sz (lev q.1) q.2 x = jump x (tm (lev q.1) q.2 x) := by
  obtain ⟨r, hr0, hrj, -, htm⟩ := exists_nth hx (lev_pos q.1) hq.1
  refine ⟨?_, ?_⟩
  · rw [htm]
    exact (lev_pos _).trans hrj
  · rw [htm]
    exact sz_eq hx hr0 htm

lemma levyUp_eq (p : ℝ) : levyUp p = PiSt 1 p := by
  rw [levyUp, PiSt]
  simp only [one_mul]

instance (p : ℝ) : SigmaFinite (levyUp p) := by
  rw [levyUp_eq]; infer_instance

/-- Moving the size from the point to the mark. -/
lemma map_assoc_intensity {μ : Measure ℝ≥0} {ν : Measure ℝ} [SigmaFinite μ] [SigmaFinite ν] :
    ((μ.prod ν) ⊗ₘ (K.comap (Prod.snd : ℝ≥0 × ℝ → ℝ) measurable_snd)).map MeasurableEquiv.prodAssoc
      = μ.prod (ν ⊗ₘ K) := by
  refine Measure.ext fun A hA => ?_
  have hA' : MeasurableSet (MeasurableEquiv.prodAssoc ⁻¹' A : Set ((ℝ≥0 × ℝ) × 𝓓)) := MeasurableEquiv.prodAssoc.measurable hA
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hA, Measure.compProd_apply hA',
    lintegral_prod _ (Kernel.measurable_kernel_prodMk_left hA').aemeasurable, Measure.prod_apply hA]
  refine lintegral_congr fun t => ?_
  rw [Measure.compProd_apply (measurable_prodMk_left hA)]
  rfl

/-- **F1(a).** Times, sizes and marks of the jumps form a Poisson process with intensity `dt ⊗ c_p z^{-1-p} dz ⊗ K_z(dy)`. -/
theorem f1_marked_poisson (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    IsPoisson (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω))
      (leb.prod (levyUp p ⊗ₘ K)) P := by
  obtain ⟨Y, hYm, hXY⟩ := exists_modification hX.meas hX.cadlag
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  have hYp : Measurable (path Y) := measurable_pi_iff.2 hYm
  have htot : ∀ᵐ ω ∂P, ∀ j, total (lev j) (path X ω) = ⊤ :=
    ae_all_iff.2 fun j => (ae_total hp hX (lev_pos j)).mono fun ω h => h.2
  have hgood : ∀ᵐ ω ∂P, path X ω = path Y ω ∧ IsCadlag (path Y ω) ∧ (∀ j, total (lev j) (path Y ω) = ⊤) ∧
      N ω = Psi (path Y ω) := by
    filter_upwards [hXY, hae, htot] with ω h1 h2 h3
    refine ⟨h1, h1 ▸ h2.1, h1 ▸ h3, ?_⟩
    rw [← h1, Psi_eq h2.1]
    exact h2.2.2.2
  have h𝓢le : MeasurableSpace.comap (path Y) MeasurableSpace.pi ≤ mΩ := hYp.comap_le
  have hcm : Measurable[MeasurableSpace.comap (path Y) MeasurableSpace.pi] (path Y) := comap_measurable (path Y)
  set E : ℕ × ℕ → Set Ω := fun q => {ω | q ∈ idx (path Y ω)} with hE
  set x : ℕ × ℕ → Ω → ℝ≥0 × ℝ := fun q ω => (tm (lev q.1) q.2 (path Y ω), sz (lev q.1) q.2 (path Y ω)) with hx
  set y : ℕ × ℕ → Ω → 𝓓 := fun q ω => D (tm (lev q.1) q.2 (path Y ω)) ω with hy
  have hEm : ∀ q, MeasurableSet[MeasurableSpace.comap (path Y) MeasurableSpace.pi] (E q) := fun q => ⟨_, measurableSet_idx q, rfl⟩
  have hxm : ∀ q, Measurable[MeasurableSpace.comap (path Y) MeasurableSpace.pi] (x q) := fun q => ((measurable_tm _ _).prodMk (measurable_sz _ _)).comp hcm
  have hym : ∀ q, @Measurable Ω 𝓓 mΩ _ (y q) := fun q => hD.1.comp (((measurable_tm _ _).comp hYp).prodMk measurable_id)
  have hbase : IsPoisson (fun ω => Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (x q ω)) ω)
      (leb.prod (PiSt 1 p)) P :=
    MoT.POIA.of_identDistrib hN (IdentDistrib.of_ae_eq hNm.aemeasurable (hgood.mono fun ω h => h.2.2.2))
  set K' : Kernel (ℝ≥0 × ℝ) 𝓓 := K.comap Prod.snd measurable_snd with hK'
  have hmark := MoT.POIA.marked_aux (K := K') h𝓢le hEm hxm hym hbase (fun F A hA G hG hGE => by
    obtain ⟨B, hB, rfl⟩ := hG
    set e : F ≃ Fin F.card := F.equivFin with he
    set v : Fin F.card → (ℝ≥0 → ℝ) → ℝ≥0 := fun k z =>
      if z ∈ B then tm (lev (e.symm k).1.1) (e.symm k).1.2 z else tm (lev 0) k z with hv
    have hvm : ∀ k, Measurable (v k) := fun k => Measurable.ite hB (measurable_tm _ _) (measurable_tm _ _)
    set V : Fin F.card → Ω → ℝ≥0 := fun k ω => v k (path X ω) with hV
    have hVm : ∀ k, Measurable[MeasurableSpace.comap (path X) MeasurableSpace.pi] (V k) := fun k =>
      (hvm k).comp (comap_measurable (path X))
    have hnth : ∀ᵐ ω ∂P, ∀ k : ℕ, ∃ r, ((lev 0 : ℝ) < jump (path Y ω) r) ∧ (big (lev 0) r (path Y ω)).encard = (k + 1 : ℕ) ∧
        tm (lev 0) k (path Y ω) = r := by
      filter_upwards [hgood] with ω h k
      obtain ⟨r, -, h2, h3, h4⟩ := exists_nth h.2.1 (lev_pos 0) (show ((k + 1 : ℕ) : ℕ∞) ≤ total (lev 0) (path Y ω) by
        rw [h.2.2.1 0]; exact le_top)
      exact ⟨r, h2, h3, h4⟩
    have hmem : ∀ ω, path Y ω ∈ B → ∀ k : Fin F.card, (e.symm k).1 ∈ idx (path Y ω) := fun ω h k => hGE _ (e.symm k).2 h
    have hVJ : ∀ᵐ ω ∂P, ∀ k, V k ω ∈ jumps (path X ω) := by
      filter_upwards [hgood, hnth] with ω h hn k
      simp only [hV, hv, h.1]
      split_ifs with hb
      · exact (idx_jump h.2.1 (hmem ω hb k)).1
      · obtain ⟨r, h1, -, h3⟩ := hn k
        rw [h3]
        exact (lev_pos 0).trans h1
    have hVinj : ∀ᵐ ω ∂P, Function.Injective fun k => V k ω := by
      filter_upwards [hgood, hnth] with ω h hn k k' hkk
      simp only [hV, hv, h.1] at hkk
      split_ifs at hkk with hb
      · exact e.symm.injective (Subtype.ext (idx_inj h.2.1 (hmem ω hb k) (hmem ω hb k') hkk))
      · obtain ⟨r, -, h2, h3⟩ := hn k
        obtain ⟨r', -, h2', h3'⟩ := hn k'
        have hrr : r = r' := by rw [← h3, ← h3']; exact hkk
        subst hrr
        rw [h2] at h2'
        exact Fin.ext (Nat.succ_injective (by exact_mod_cast h2' : (k : ℕ) + 1 = (k' : ℕ) + 1))
    have hmain := hD.2 F.card V hVm hVJ hVinj (path X ⁻¹' B) ⟨B, hB, rfl⟩ (fun k => A (e.symm k).1) (fun k => hA _)
    have hGG : (path X ⁻¹' B : Set Ω) =ᵐ[P] (path Y ⁻¹' B : Set Ω) := by
      filter_upwards [hXY] with ω h
      show (path X ω ∈ B) = (path Y ω ∈ B)
      rw [h]
    have hVY : ∀ᵐ ω ∂P, path X ω ∈ B → ∀ k, V k ω = tm (lev (e.symm k).1.1) (e.symm k).1.2 (path Y ω) := by
      filter_upwards [hgood] with ω h hb k
      simp only [hV, hv]
      rw [ite_eq_left hb, h.1]
    have hL : P (path Y ⁻¹' B ∩ {ω | ∀ q ∈ F, y q ω ∈ A q})
        = P (path X ⁻¹' B ∩ {ω | ∀ k, D (V k ω) ω ∈ A (e.symm k).1}) := by
      refine measure_congr ?_
      filter_upwards [hXY, hVY] with ω h h'
      refine propext ⟨fun ⟨hb, ha⟩ => ?_, fun ⟨hb, ha⟩ => ?_⟩
      · have hb' : path X ω ∈ B := by rw [h]; exact hb
        refine ⟨hb', fun k => ?_⟩
        rw [h' hb' k]
        exact ha _ (e.symm k).2
      · refine ⟨show path Y ω ∈ B from h ▸ hb, fun q hq => ?_⟩
        have := ha (e ⟨q, hq⟩)
        rw [h' hb, e.symm_apply_apply] at this
        exact this
    rw [hL, hmain, setLIntegral_congr hGG]
    refine setLIntegral_congr_fun_ae (hYp hB) ?_
    filter_upwards [hgood, hXY, hVY] with ω h hXY' hV' hb
    have hb' : path X ω ∈ B := by rw [hXY']; exact hb
    rw [← Finset.prod_coe_sort F]
    refine Fintype.prod_equiv e.symm _ _ fun k => ?_
    rw [hK', Kernel.comap_apply, hV' hb' k, hXY', ← (idx_jump h.2.1 (hmem ω hb k)).2])
  have hmap := MoT.POIA.isPoisson_map hmark (MeasurableEquiv.prodAssoc (α := ℝ≥0) (β := ℝ) (γ := 𝓓)).measurable
  rw [map_assoc_intensity, ← levyUp_eq] at hmap
  refine MoT.POIA.of_identDistrib hmap (IdentDistrib.of_ae_eq ?_ ?_)
  · have hm : Measurable fun ω => Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (x q ω, y q ω)) ω := by
      refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
      simp_rw [Measure.sum_apply _ hA]
      refine Measurable.tsum fun q => ?_
      have : (fun ω => (E q).indicator (fun ω => Measure.dirac (x q ω, y q ω)) ω A)
          = (E q).indicator fun ω => Measure.dirac (x q ω, y q ω) A := by
        funext ω
        by_cases h : ω ∈ E q
        · rw [indicator_of_mem h, indicator_of_mem h]
        · rw [indicator_of_notMem h, indicator_of_notMem h, Measure.coe_zero, Pi.zero_apply]
      rw [this]
      exact ((Measure.measurable_coe hA).comp (Measure.measurable_dirac.comp
        (((hxm q).mono h𝓢le le_rfl).prodMk (hym q)))).indicator (h𝓢le _ (hEm q))
    exact ((Measure.measurable_map _ MeasurableEquiv.prodAssoc.measurable).comp hm).aemeasurable
  · filter_upwards [hgood] with ω h
    have hf : Measurable fun w : ℝ≥0 × ℝ => (w.1, w.2, D w.1 ω) :=
      measurable_fst.prodMk (measurable_snd.prodMk (hD.1.comp (measurable_fst.prodMk measurable_const)))
    have h1 : (Measure.sum fun q => (E q).indicator (fun ω => Measure.dirac (x q ω, y q ω)) ω).map MeasurableEquiv.prodAssoc
        = (Psi (path Y ω)).map fun w => (w.1, w.2, D w.1 ω) := by
      rw [Psi, Measure.map_sum MeasurableEquiv.prodAssoc.measurable.aemeasurable, Measure.map_sum hf.aemeasurable]
      refine congrArg _ (funext fun q => ?_)
      by_cases hq : ω ∈ E q
      · rw [indicator_of_mem hq, indicator_of_mem (show path Y ω ∈ {z | q ∈ idx z} from hq),
          Measure.map_dirac' MeasurableEquiv.prodAssoc.measurable, Measure.map_dirac' hf]
        rfl
      · rw [indicator_of_notMem hq, indicator_of_notMem (show path Y ω ∉ {z | q ∈ idx z} from hq)]
        simp
    rw [h1, Psi_eq h.2.1, h.1, markMeasure, markMeasure, Measure.map_sum hf.aemeasurable]
    refine congrArg _ (funext fun s => ?_)
    rw [Measure.map_dirac' hf]

/-! ## F1(c): the large jumps -/

lemma big_ssubset {x : ℝ≥0 → ℝ} {ε : ℝ} {a b : ℝ≥0} (hab : a < b) (hb : 0 < b) (hbj : ε < jump x b) : big ε a x ⊂ big ε b x := by
  refine ⟨fun s hs => ⟨⟨hs.1.1, hs.1.2.trans hab.le⟩, hs.2⟩, fun h => ?_⟩
  exact absurd (h ⟨⟨hb, le_rfl⟩, hbj⟩ : b ∈ big ε a x).1.2 (not_le.2 hab)

lemma bigJump_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {ε : ℝ} (hε : 0 < ε) (htot : total ε x = ⊤) (n : ℕ) :
    ∃ r, bigJump x ε n = r ∧ tm ε n x = r ∧ 0 < r ∧ ε < jump x r ∧ (big ε r x).encard = (n + 1 : ℕ) := by
  have hnth : ∀ n : ℕ, ∃ r, 0 < r ∧ ε < jump x r ∧ (big ε r x).encard = (n + 1 : ℕ) ∧ tm ε n x = r := fun n =>
    exists_nth hx hε (htot ▸ le_top)
  have hlt : ∀ a b : ℝ≥0, a < b → 0 < b → ε < jump x b → (big ε a x).encard < (big ε b x).encard := fun a b hab hb hbj =>
    (finite_big hx hε a).encard_lt_encard (big_ssubset hab hb hbj)
  have hpos : ∀ s, ε < jump x s → 0 < s ∧ s ∈ jumps x := fun s hs =>
    ⟨pos_of_jump (hε.trans hs).ne', show 0 < jump x s from hε.trans hs⟩
  induction n with
  | zero =>
    obtain ⟨r, hr0, hrj, henc, htm⟩ := hnth 0
    refine ⟨r, ?_, htm, hr0, hrj, henc⟩
    refine IsLeast.csInf_eq (s := {r | r ∈ jumps x ∧ ε < jump x r}) ⟨⟨(hpos r hrj).2, hrj⟩, fun s hs => ?_⟩
    by_contra h
    have h1 := hlt s r (not_le.1 h) hr0 hrj
    have h2 : (1 : ℕ∞) ≤ (big ε s x).encard :=
      one_le_encard_iff_nonempty.2 ⟨s, ⟨(hpos s hs.2).1, le_rfl⟩, hs.2⟩
    rw [henc] at h1
    exact absurd (lt_of_le_of_lt h2 h1) (by simp)
  | succ n ih =>
    obtain ⟨r, hbr, -, hr0, hrj, henc⟩ := ih
    obtain ⟨r', hr0', hrj', henc', htm'⟩ := hnth (n + 1)
    have hrr : r < r' := by
      by_contra h
      have h1 : (big ε r' x).encard ≤ (big ε r x).encard :=
        encard_le_encard fun s hs => ⟨⟨hs.1.1, hs.1.2.trans (not_lt.1 h)⟩, hs.2⟩
      rw [henc, henc'] at h1
      have h2 : n + 1 + 1 ≤ n + 1 := by exact_mod_cast h1
      omega
    refine ⟨r', ?_, htm', hr0', hrj', henc'⟩
    change sInf {s | bigJump x ε n < s ∧ s ∈ jumps x ∧ ε < jump x s} = r'
    rw [hbr]
    refine IsLeast.csInf_eq ⟨⟨hrr, (hpos r' hrj').2, hrj'⟩, fun s hs => ?_⟩
    by_contra h
    have h1 := hlt s r' (not_le.1 h) hr0' hrj'
    have h2 := hlt r s hs.1 (hpos s hs.2.2).1 hs.2.2
    rw [henc] at h2
    rw [henc'] at h1
    have h3 : ((n + 1 : ℕ) : ℕ∞) + 1 ≤ (big ε s x).encard := Order.add_one_le_of_lt h2
    have h4 := lt_of_le_of_lt h3 h1
    push_cast at h4
    exact lt_irrefl _ h4

/-- **F1(c).** The `n`-th jump of size larger than `ε` exists and is a stopping time. -/
theorem f1_bigJump_stopping (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {𝓕 : Filtration ℝ≥0 mΩ}
    (h𝓕 : IsIncrFilt 𝓕 X P) (ε : ℝ) (hε : 0 < ε) (n : ℕ) :
    (∀ᵐ ω ∂P, bigJump (path X ω) ε n ∈ jumps (path X ω) ∧ ε < jump (path X ω) (bigJump (path X ω) ε n)) ∧
      ∃ τ : Ω → ℝ≥0, IsStoppingTime 𝓕 (fun ω => (τ ω : WithTop ℝ≥0)) ∧ τ =ᵐ[P] fun ω => bigJump (path X ω) ε n := by
  have hgood := ae_total hp hX hε
  refine ⟨?_, ?_⟩
  · filter_upwards [hgood] with ω h
    obtain ⟨r, h1, -, -, h2, -⟩ := bigJump_eq h.1 hε h.2 n
    rw [h1]
    exact ⟨show 0 < jump (path X ω) r from hε.trans h2, h2⟩
  set Z : Set Ω := toMeasurable P {ω | ¬ (IsCadlag (path X ω) ∧ total ε (path X ω) = ⊤)} with hZ
  have hZm : MeasurableSet Z := measurableSet_toMeasurable _ _
  have hZ0 : P Z = 0 := by rw [hZ, measure_toMeasurable]; exact hgood
  have hZF : ∀ t, MeasurableSet[𝓕 t] Z := fun t => 𝓕.mono zero_le _ (h𝓕.null Z hZm hZ0)
  have hout : ∀ ω ∉ Z, IsCadlag (path X ω) ∧ total ε (path X ω) = ⊤ := by
    intro ω hω
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  refine ⟨fun ω => if ω ∈ Z then 0 else tm ε n (path X ω), fun t => ?_, ?_⟩
  · have hcnt : Measurable[𝓕 t] fun ω => cnt ε t (path X ω) :=
      measurable_cnt (Y := X) fun q hq => (h𝓕.adapted q).mono (𝓕.mono hq) le_rfl
    have heq : {ω | (((if ω ∈ Z then (0 : ℝ≥0) else tm ε n (path X ω)) : ℝ≥0) : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)}
        = Z ∪ Zᶜ ∩ (fun ω => cnt ε t (path X ω)) ⁻¹' Ici ((n + 1 : ℕ) : ℕ∞) := by
      ext ω
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_inter_iff, mem_compl_iff, mem_preimage, mem_Ici]
      by_cases hω : ω ∈ Z
      · simp [hω]
      simp only [hω, ite_false, false_or, not_false_eq_true, true_and]
      obtain ⟨hcad, htot⟩ := hout ω hω
      obtain ⟨r, -, htm, hr0, hrj, henc⟩ := bigJump_eq hcad hε htot n
      rw [htm, cnt_eq hcad hε, ← henc]
      refine ⟨fun h => encard_le_encard fun s hs => ⟨⟨hs.1.1, hs.1.2.trans h⟩, hs.2⟩, fun h => ?_⟩
      by_contra hne
      exact absurd ((finite_big hcad hε t).encard_lt_encard (big_ssubset (not_le.1 hne) hr0 hrj)) (not_lt.2 h)
    change MeasurableSet[𝓕 t] {ω | _}
    rw [heq]
    exact (hZF t).union ((hZF t).compl.inter (hcnt (MeasurableSet.of_discrete (s := Ici ((n + 1 : ℕ) : ℕ∞)))))
  · have : ∀ᵐ ω ∂P, ω ∉ Z := measure_eq_zero_iff_ae_notMem.1 hZ0
    filter_upwards [this] with ω hω
    obtain ⟨hcad, htot⟩ := hout ω hω
    obtain ⟨r, h1, h2, -⟩ := bigJump_eq hcad hε htot n
    rw [ite_eq_right hω, h1, h2]

end MoT.Pf.S27_F1
