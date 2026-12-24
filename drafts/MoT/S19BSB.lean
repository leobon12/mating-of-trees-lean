import MoT.Pf.S19_N5h
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# S19BSB: a Borel function of the bead and the time, without continuity in the time

`borel_reading`: random variables `D a (n, z, w)`, jointly measurable, which for almost every `z` are at almost every local time `w` of the bead `n`
of the list `R a z` a function `F` of the class of the bead and of `w`, **not assumed measurable**, are such a Borel function, the same for all `a`.

`Pf.S19_N5h.walk_reading` proves this for a process with continuous paths; the continuity of the lengths comes there from Item 1.10. Here the
argument is applied to the time integrals of `arctan D`, which are continuous and determine `D` at almost every time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BS

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g MoT.Pf.S19_N5h

lemma measurable_tan : Measurable Real.tan := by
  have h : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
  rw [h]
  exact Real.measurable_sin.div Real.measurable_cos

/-- Lebesgue differentiation along the averages just after a time. -/
lemma ae_avg {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    ∀ᵐ w : ℝ, 0 < w → Tendsto (fun k : ℕ => ((k : ℝ) + 1) * ((∫ v in Ioc 0 (w + 1 / ((k : ℝ) + 1)), f v) - ∫ v in Ioc 0 w, f v))
      atTop (𝓝 (f w)) := by
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hf] with w hw hw0
  have hd := hw 0
  have h1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun k => by
      show (0 : ℝ) < 1 / ((k : ℝ) + 1)
      positivity⟩
  refine (hd.tendsto_slope_zero_right.comp h1).congr fun k => ?_
  have hk : 0 ≤ w + 1 / ((k : ℝ) + 1) := add_nonneg hw0.le (by positivity)
  simp only [Function.comp, smul_eq_mul]
  rw [intervalIntegral.integral_of_le hk, intervalIntegral.integral_of_le hw0.le, one_div, inv_inv]

/-- **One Borel function reads a process which is a function of the bead at almost every time.** -/
theorem borel_reading {γ : ℝ} (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (m0 γ)] (R : ℝ → Z0 → RawChain (Dec hWin 1))
    (hRm : ∀ a, Measurable (R a)) (hRl : ∀ a, (m0 γ).map (fun z => beads γ (R a z)) = halfLaw γ)
    (D : ℝ → ℕ × (Z0 × ℝ) → ℝ) (hDm : ∀ a, Measurable (D a)) (F : DBead γ 1 × ℝ → ℝ)
    (hF : ∀ a, ∀ᵐ z ∂m0 γ, ∀ n l q, R a z n = some (l, q) → ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
      D a (n, (z, w)) = F (DBead.mk γ q, w)) :
    ∃ H : DBead γ 1 × ℝ → ℝ, Measurable H ∧ ∀ a, ∀ᵐ z ∂m0 γ, ∀ n l q, R a z n = some (l, q) →
      ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) → D a (n, (z, w)) = H (DBead.mk γ q, w) := by
  have : StandardBorelSpace (Fld hWin) := anc_5_text_spaces.1 hWin
  have : StandardBorelSpace Curve := anc_5_text_spaces.2
  have : StandardBorelSpace (Dec hWin 1) := by
    change StandardBorelSpace (Fld hWin × (Fin 1 → Curve))
    infer_instance
  have : StandardBorelSpace Z0 := standardBorel_Z0
  -- the integrals in time
  let E : ℝ → ℕ × (Z0 × ℝ) → ℝ := fun a y => ∫ v in Ioc 0 y.2.2, Real.arctan (D a (y.1, (y.2.1, v)))
  let G : DBead γ 1 → ℝ → ℝ := fun d w => ∫ v in Ioc 0 w, Real.arctan (F (d, v))
  have hEm : ∀ a, Measurable (E a) := by
    intro a
    have h1 : Measurable fun p : (ℕ × (Z0 × ℝ)) × ℝ =>
        (Ioc 0 p.1.2.2).indicator (fun v => Real.arctan (D a (p.1.1, (p.1.2.1, v)))) p.2 := by
      have h2 : Measurable fun p : (ℕ × (Z0 × ℝ)) × ℝ => Real.arctan (D a (p.1.1, (p.1.2.1, p.2))) :=
        Real.measurable_arctan.comp ((hDm a).comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd)))
      have h3 : MeasurableSet {p : (ℕ × (Z0 × ℝ)) × ℝ | p.2 ∈ Ioc 0 p.1.2.2} :=
        (measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_le measurable_snd (measurable_snd.comp (measurable_snd.comp measurable_fst)))
      exact h2.indicator h3
    have h4 := (h1.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))).measurable
    have h5 : E a = fun y => ∫ v, (Ioc 0 y.2.2).indicator (fun v => Real.arctan (D a (y.1, (y.2.1, v)))) v :=
      funext fun y => (integral_indicator measurableSet_Ioc).symm
    rw [h5]
    exact h4
  have hint : ∀ a, ∀ᵐ z ∂m0 γ, ∀ n l q, R a z n = some (l, q) → ∀ w : ℝ, 0 < w →
      ENNReal.ofReal w < beadArea γ (DBead.mk γ q) → E a (n, (z, w)) = G (DBead.mk γ q) w := by
    intro a
    filter_upwards [hF a] with z hz n l q hn w _ hw
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [hz n l q hn] with v hv hvw
    show Real.arctan _ = Real.arctan _
    rw [hv hvw.1 ((ENNReal.ofReal_le_ofReal hvw.2).trans_lt hw)]
  have hEG : ∀ a, ∀ᵐ y ∂mh γ (R a), E a y = G (DBead.mk γ (PU (R a) y).1) (PU (R a) y).2 := by
    intro a
    refine ae_mh hγ (hRm a) ?_
    filter_upwards [hint a] with z hz n w hmem
    obtain ⟨hsome, hw0, hw⟩ := hmem
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
    have hp : pn (R a) n z = x.2 := pn_of (l := x.1) hx
    change ENNReal.ofReal w < beadArea γ (DBead.mk γ (pn (R a) n z)) at hw
    rw [hp] at hw
    show E a (n, (z, w)) = G (DBead.mk γ (pn (R a) n z)) w
    rw [hp]
    exact hz n x.1 x.2 hx w hw0 hw
  -- a Borel function at the time zero
  obtain ⟨K, hKm, hK0⟩ : ∃ K : DBead γ 1 × ℝ → ℝ, Measurable K ∧
      ∀ᵐ y ∂mh γ (R 0), E 0 y = K (DBead.mk γ (PU (R 0) y).1, (PU (R 0) y).2) := by
    let μ : Measure (Dec hWin 1) := Measure.sum fun n => (2⁻¹ : ℝ≥0∞) ^ n • (m0 γ).map (pn (R 0) n)
    have hμ : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul]
      have h : ∀ n, (m0 γ).map (pn (R 0) n) univ = 1 := by
        intro n
        rw [Measure.map_apply (measurable_pn (hRm 0) n) MeasurableSet.univ, preimage_univ, measure_univ]
      simp only [h, mul_one]
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      norm_num
    have hac : (mh γ (R 0)).map (PU (R 0)) ≪ μ.prod volume := by
      refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
      rw [Measure.map_apply (measurable_PU (hRm 0)) hB, mh_null (hRm 0) hB]
      intro n
      have h1 : (m0 γ).map (pn (R 0) n) ≪ μ := by
        refine Measure.AbsolutelyContinuous.mk fun C hC h => ?_
        rw [Measure.sum_apply _ hC, ENNReal.tsum_eq_zero] at h
        have h2 := h n
        rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h2
        exact h2.resolve_left (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
      have h2 := (h1.prod (Measure.AbsolutelyContinuous.refl (volume : Measure ℝ))) h0
      have h3 : ((m0 γ).map (pn (R 0) n)).prod (volume : Measure ℝ) =
          ((m0 γ).prod volume).map (Prod.map (pn (R 0) n) id) := by
        have := Measure.map_prod_map (m0 γ) (volume : Measure ℝ) (measurable_pn (hRm 0) n) measurable_id
        rwa [Measure.map_id] at this
      rw [h3, Measure.map_apply ((measurable_pn (hRm 0) n).prodMap measurable_id) hB] at h2
      exact measure_mono_null (fun y hy => hy.1) h2
    exact MoT.Pf.S19_N5b.borel_on_quotient (act := fun x : ℝ × Dec hWin 1 => dil γ x.1 x.2) (measurable_dil γ)
      (R := SameDisk γ) (MoT.Pf.S19_N5c.sameDisk_iff γ) (sameDisk_equivalence γ 1) μ (mh γ (R 0))
      (p := fun y => (PU (R 0) y).1) (u := fun y => (PU (R 0) y).2) (D := E 0)
      (measurable_fst.comp (measurable_PU (hRm 0))) (measurable_snd.comp (measurable_PU (hRm 0))) (hEm 0)
      hac (F := G) (hEG 0)
  -- the same function at the time `a`
  have htr : ∀ a, ∀ᵐ y ∂mh γ (R a), E a y = K (DBead.mk γ (PU (R a) y).1, (PU (R a) y).2) := by
    intro a
    refine MoT.Pf.S19_N5b.transfer (act := fun x : ℝ × Dec hWin 1 => dil γ x.1 x.2) (measurable_dil γ)
      (R := SameDisk γ) (MoT.Pf.S19_N5c.sameDisk_iff γ) (sameDisk_equivalence γ 1) (mh γ (R 0)) (mh γ (R a))
      (p := fun y => (PU (R 0) y).1) (u := fun y => (PU (R 0) y).2) (D := E 0)
      (p' := fun y => (PU (R a) y).1) (u' := fun y => (PU (R a) y).2) (D' := E a)
      (measurable_fst.comp (measurable_PU (hRm 0))) (measurable_snd.comp (measurable_PU (hRm 0))) (hEm 0)
      (measurable_fst.comp (measurable_PU (hRm a))) (measurable_snd.comp (measurable_PU (hRm a))) (hEm a)
      (F := G) (hEG 0) (hEG a) (H := K) hKm hK0 fun B hB hinv h0 => ?_
    have h0' : mh γ (R 0) (PU (R 0) ⁻¹' B) = 0 := h0
    show mh γ (R a) (PU (R a) ⁻¹' B) = 0
    rw [mh_null_iff hγ (hRm _) hB] at h0' ⊢
    have hle : ∀ p q : Dec hWin 1, SameDisk γ p q → phi γ B p = phi γ B q := by
      intro p q h
      obtain ⟨t, rfl⟩ := (MoT.Pf.S19_N5c.sameDisk_iff γ p q).1 h
      change phi γ B p = phi γ B (dil γ t p)
      unfold phi
      rw [mk_dil]
      congr 1
      ext w
      refine and_congr_left' ⟨fun hw => hinv (p, w) t hw, fun hw => ?_⟩
      have h2 := hinv (dil γ t p, w) (-t) hw
      change (dil γ (-t) (dil γ t p), w) ∈ B at h2
      rwa [dil_dil, add_neg_cancel, dil_zero'] at h2
    let Φ : DBead γ 1 → ℝ≥0∞ := Quot.lift (phi γ B) hle
    have hΦ : MeasurableSet {d : DBead γ 1 | Φ d = 0} := measurable_phi hγ hB (measurableSet_singleton 0)
    exact (ae_allD hΦ (hRm a) (hRl a)).2 ((ae_allD hΦ (hRm 0) (hRl 0)).1 h0')
  have hback : ∀ a, ∀ᵐ z ∂m0 γ, ∀ n, ∀ᵐ w : ℝ, (z, w) ∈ Aset γ (R a) n →
      E a (n, (z, w)) = K (DBead.mk γ (pn (R a) n z), w) := by
    intro a
    rw [ae_all_iff]
    intro n
    have h := htr a
    rw [mh, Measure.ae_sum_iff] at h
    have h2 := (measurableEmbedding_prodMk_left n).ae_map_iff.1 (h n)
    rw [ae_restrict_iff' (measurableSet_Aset hγ (hRm a) n)] at h2
    exact Measure.ae_ae_of_ae_prod h2
  -- differentiate in time
  let H : DBead γ 1 × ℝ → ℝ := fun p => Real.tan (liminf (fun k : ℕ =>
    ((k : ℝ) + 1) * (K (p.1, p.2 + 1 / ((k : ℝ) + 1)) - K p)) atTop)
  refine ⟨H, measurable_tan.comp (Measurable.liminf fun k => measurable_const.mul
    ((hKm.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))).sub hKm)), fun a => ?_⟩
  filter_upwards [hback a] with z hz n l q hn
  have hp : pn (R a) n z = q := pn_of hn
  have hmem : ∀ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) → (z, w) ∈ Aset γ (R a) n := by
    intro w hw0 hw
    refine ⟨?_, hw0, ?_⟩
    · show (R a z n).isSome
      rw [hn]
      rfl
    · show ENNReal.ofReal w < beadArea γ (DBead.mk γ (pn (R a) n z))
      rwa [hp]
  have hzn := hz n
  rw [hp] at hzn
  have hfm : Measurable fun v : ℝ => Real.arctan (D a (n, (z, v))) :=
    Real.measurable_arctan.comp ((hDm a).comp (measurable_const.prodMk (measurable_const.prodMk measurable_id)))
  have hfi : LocallyIntegrable (fun v : ℝ => Real.arctan (D a (n, (z, v)))) volume := by
    refine (locallyIntegrable_const (π / 2)).mono hfm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < π / 2)]
    exact (abs_lt.2 ⟨by linarith [Real.neg_pi_div_two_lt_arctan (D a (n, (z, v)))], Real.arctan_lt_pi_div_two _⟩).le
  have hsh : ∀ᵐ w : ℝ, ∀ k : ℕ, (z, w + 1 / ((k : ℝ) + 1)) ∈ Aset γ (R a) n →
      E a (n, (z, w + 1 / ((k : ℝ) + 1))) = K (DBead.mk γ q, w + 1 / ((k : ℝ) + 1)) :=
    ae_all_iff.2 fun k => (measurePreserving_add_right volume (1 / ((k : ℝ) + 1))).quasiMeasurePreserving.ae hzn
  filter_upwards [hzn, hsh, ae_avg hfi] with w h1 h2 h3 hw0 hw
  have ho : ∀ᶠ k : ℕ in atTop, ENNReal.ofReal (w + 1 / ((k : ℝ) + 1)) < beadArea γ (DBead.mk γ q) := by
    have ht : Tendsto (fun k : ℕ => ENNReal.ofReal (w + 1 / ((k : ℝ) + 1))) atTop (𝓝 (ENNReal.ofReal w)) := by
      refine (ENNReal.continuous_ofReal.tendsto w).comp ?_
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add w
    exact ht.eventually_lt_const hw
  have hlim : Tendsto (fun k : ℕ => ((k : ℝ) + 1) * (K (DBead.mk γ q, w + 1 / ((k : ℝ) + 1)) - K (DBead.mk γ q, w))) atTop
      (𝓝 (Real.arctan (D a (n, (z, w))))) := by
    refine (h3 hw0).congr' ?_
    filter_upwards [ho] with k hk
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    rw [← h1 (hmem w hw0 hw), ← h2 k (hmem _ (by linarith) hk)]
  show _ = Real.tan (liminf _ atTop)
  rw [hlim.liminf_eq, Real.tan_arctan]

end MoT.S19BS
