/-
Item 1.12 of Duplantier, Miller and Sheffield without its last sentence: `MoT.Sfc.item1_12_mesh`.

This rests on the typed statement of Theorem 23.3 (`MoT.Sfc.thm23_3`), and on the open statements under Theorem 19.3
(`MoT.Pf.S19_N7.thm19_3`, used for the continuity of `Z`) and the quantum clock (`MoT.Pf.S17_N17_3.quantum_clock`).
-/
import MoT.SfcInverse
import MoT.Pf.S19_N7
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N17_6b
import MoT.Pf.S23_I1v
import Mathlib.MeasureTheory.Function.ContinuousMapDense

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open IGBlueprint.Lib.N32_3Fin (Gd)
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.SfcItem12

/-- A bounded measurable function of a continuous path is, in mean square, a limit of measurable functions of the values
of the path at the times `j / n`. -/
theorem mesh_approx {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → C(ℝ, ℝ × ℝ))
    (hW : Measurable W) (Φ : C(ℝ, ℝ × ℝ) → ℝ) (hΦ : Measurable Φ) (M : ℝ) (hM : ∀ w, |Φ w| ≤ M) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) :
    ∀ᶠ n : ℕ in atTop, ∃ g : (ℤ → ℝ × ℝ) → ℝ, Measurable g ∧
      eLpNorm (fun x => Φ (W x) - g fun j => W x (j / n)) 2 P ≤ ε := by
  -- a path is determined by its values at the rationals
  set R : C(ℝ, ℝ × ℝ) → ℚ → ℝ × ℝ := fun w q => w q with hR
  have hRm : Measurable R :=
    measurable_pi_iff.2 fun q => (continuous_eval_const (q : ℝ)).measurable
  have hRi : Function.Injective R := fun v w e =>
    DFunLike.coe_injective <| Continuous.ext_on Rat.denseRange_cast v.continuous w.continuous <| by
      rintro _ ⟨q, rfl⟩
      exact congrFun e q
  have emb : MeasurableEmbedding R := hRm.measurableEmbedding hRi
  set Ψ : (ℚ → ℝ × ℝ) → ℝ := Function.extend R Φ 0 with hΨ
  have hΨm : Measurable Ψ := emb.measurable_extend hΦ measurable_const
  have hΨR : ∀ w, Ψ (R w) = Φ w := fun w => hRi.extend_apply _ _ w
  have hΨb : ∀ y, ‖Ψ y‖ ≤ M := by
    intro y
    by_cases hy : ∃ w, R w = y
    · obtain ⟨w, rfl⟩ := hy
      rw [hΨR]
      exact hM w
    · rw [hΨ, Function.extend_apply' _ _ _ hy]
      exact (abs_nonneg (Φ 0)).trans (hM 0) |>.trans_eq' (by simp)
  set X : Ω → ℚ → ℝ × ℝ := fun x => R (W x) with hX
  have hXm : Measurable X := hRm.comp hW
  set ν : Measure (ℚ → ℝ × ℝ) := P.map X with hν
  have hΨL : MemLp Ψ 2 ν := MemLp.of_bound hΨm.aestronglyMeasurable M (Eventually.of_forall hΨb)
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨ψ, hψ, -⟩ := hΨL.exists_boundedContinuous_eLpNorm_sub_le (by simp) h2
  have hψm : Measurable ψ := ψ.continuous.measurable
  have first : eLpNorm (fun x => Ψ (X x) - ψ (X x)) 2 P ≤ ε / 2 := by
    rw [hν, eLpNorm_map_measure (hΨm.sub hψm).aestronglyMeasurable hXm.aemeasurable] at hψ
    exact hψ
  -- the mesh values
  set S : ℕ → (ℤ → ℝ × ℝ) → ℚ → ℝ × ℝ := fun n v q => v ⌊(n : ℝ) * q⌋ with hS
  have hSm : ∀ n, Measurable (S n) := fun n => measurable_pi_iff.2 fun q => measurable_pi_apply _
  set Y : ℕ → Ω → ℚ → ℝ × ℝ := fun n x => S n fun j => W x (j / n) with hY
  have hYm : ∀ n, Measurable (Y n) := fun n => by
    have h1 : Measurable fun x => fun j : ℤ => W x (j / n) :=
      measurable_pi_iff.2 fun j => (continuous_eval_const ((j : ℝ) / n)).measurable.comp hW
    exact (hSm n).comp h1
  have lim : ∀ x, Tendsto (fun n => Y n x) atTop (𝓝 (X x)) := by
    intro x
    refine tendsto_pi_nhds.2 fun q => ?_
    have ht : Tendsto (fun n : ℕ => (⌊(n : ℝ) * q⌋ : ℝ) / n) atTop (𝓝 (q : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (q : ℝ) - 1 / n) atTop (𝓝 (q : ℝ)) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hn', sub_mul, div_mul_cancel₀ _ hn'.ne']
        have := Int.sub_one_lt_floor ((n : ℝ) * q)
        linarith [mul_comm (n : ℝ) q]
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_iff₀ hn']
        exact (Int.floor_le _).trans_eq (mul_comm _ _)
    exact ((W x).continuous.tendsto _).comp ht
  have second : Tendsto (fun n => eLpNorm (fun x => ψ (X x) - ψ (Y n x)) 2 P) atTop (𝓝 0) := by
    have hm : ∀ n, Measurable fun x => ψ (X x) - ψ (Y n x) := fun n => (hψm.comp hXm).sub (hψm.comp (hYm n))
    have h0 : Tendsto (fun n => ∫⁻ x, ‖ψ (X x) - ψ (Y n x)‖ₑ ^ (2 : ℝ) ∂P) atTop (𝓝 (∫⁻ _, 0 ∂P)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun _ => ENNReal.ofReal (2 * ‖ψ‖) ^ (2 : ℝ))
        (fun n => (hm n).enorm.pow_const _) (fun n => Eventually.of_forall fun x => ?_) ?_
        (Eventually.of_forall fun x => ?_)
      · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
        rw [← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
        rw [two_mul]
        exact add_le_add (ψ.norm_coe_le_norm _) (ψ.norm_coe_le_norm _)
      · rw [lintegral_const]
        exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
          (measure_ne_top _ _)
      · have h1 : Tendsto (fun n => ψ (X x) - ψ (Y n x)) atTop (𝓝 0) := by
          rw [← sub_self (ψ (X x))]
          exact tendsto_const_nhds.sub ((ψ.continuous.tendsto _).comp (lim x))
        have h3 := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp h1.enorm
        simpa [Function.comp_def] using h3
    rw [lintegral_zero] at h0
    have h4 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp h0
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h4
    refine h4.congr fun n => ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp
  filter_upwards [ENNReal.tendsto_nhds_zero.1 second (ε / 2) (pos_iff_ne_zero.2 h2)] with n hn
  refine ⟨fun v => ψ (S n v), hψm.comp (hSm n), ?_⟩
  have e : (fun x => Φ (W x) - ψ (S n fun j => W x (j / n))) =
      (fun x => Ψ (X x) - ψ (X x)) + fun x => ψ (X x) - ψ (Y n x) := by
    funext x
    simp only [Pi.add_apply, hX, hY, hΨR]
    ring
  rw [e]
  refine (eLpNorm_add_le (((hΨm.comp hXm).sub (hψm.comp hXm)).aestronglyMeasurable)
    (((hψm.comp hXm).sub (hψm.comp (hYm n))).aestronglyMeasurable) (by norm_num)).trans ?_
  exact (add_le_add first hn).trans_eq (ENNReal.add_halves ε)

/-- The same, with one sequence of functions. -/
theorem mesh_limit {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P] (W : Ω → C(ℝ, ℝ × ℝ))
    (hW : Measurable W) (Φ : C(ℝ, ℝ × ℝ) → ℝ) (hΦ : Measurable Φ) (M : ℝ) (hM : ∀ w, |Φ w| ≤ M) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => Φ (W x) - g n fun j => W x (j / n)) 2 P) atTop (𝓝 0) := by
  set E : ℕ → ((ℤ → ℝ × ℝ) → ℝ) → ℝ≥0∞ := fun n g =>
    eLpNorm (fun x => Φ (W x) - g fun j => W x (j / n)) 2 P with hE
  have : Nonempty {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g} := ⟨⟨0, measurable_const⟩⟩
  have pick : ∀ n : ℕ, ∃ g : (ℤ → ℝ × ℝ) → ℝ, Measurable g ∧
      E n g ≤ (⨅ g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g}, E n g.1) + (n : ℝ≥0∞)⁻¹ := by
    intro n
    have h1 : (n : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top n)
    by_cases htop : (⨅ g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g}, E n g.1) = ∞
    · exact ⟨0, measurable_const, by simp [htop]⟩
    obtain ⟨g, hg⟩ := exists_lt_of_ciInf_lt (ENNReal.lt_add_right htop h1)
    exact ⟨g.1, g.2, hg.le⟩
  choose g hgm hg using pick
  refine ⟨g, hgm, ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_⟩
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε.ne').ne'
  filter_upwards [mesh_approx P W hW Φ hΦ M hM h2,
    ENNReal.tendsto_nhds_zero.1 ENNReal.tendsto_inv_nat_nhds_zero (ε / 2) (pos_iff_ne_zero.2 h2)] with n h3 h4
  obtain ⟨g', hg', hle⟩ := h3
  refine (hg n).trans <| (add_le_add ?_ h4).trans_eq (ENNReal.add_halves ε)
  exact (iInf_le (fun g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g} => E n g.1) ⟨g', hg'⟩).trans hle

/-- Dilating a proper surjective curve gives one. -/
theorem gd_dilate {c : Contour} (hc : c ∈ Gd) {b : ℂ} (hb : b ≠ 0) : dilate b c ∈ Gd := by
  obtain ⟨⟨hcont, hbot, htop⟩, hs⟩ := hc
  have hg : Continuous (atInfinity (mulChart b)) := (Homeomorph.mulLeft₀ b hb).onePointCongr.continuous
  refine ⟨⟨continuous_const.mul hcont, (hg.tendsto pole).comp hbot, (hg.tendsto pole).comp htop⟩, fun z => ?_⟩
  obtain ⟨t, ht⟩ := hs (b⁻¹ * z)
  exact ⟨t, show b * c.η t = z by rw [ht, mul_inv_cancel_left₀ hb]⟩

/-- **Item 1.12** without its last sentence, from Theorem 23.3. -/
theorem item1_12_mesh (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (f : DSphere γ 1 → ℝ) (hf : Measurable f) (hb : ∃ M, ∀ y, |f y| ≤ M) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let Z := fun x => lengthPair γ (h x) (η x)
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => f (onSphere₁ γ (h x) (η x)) - g n fun j => Z x (j / n)) 2 P) atTop (𝓝 0) := by
  intro η Z
  have := hC.prob
  obtain ⟨M, hM⟩ := hb
  obtain ⟨σ, r, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  obtain ⟨hB, hpair, -⟩ := H P h ξ hC
  obtain ⟨W, hW, he⟩ := MoT.Pf.S23_I1v.exists_measurable_path (P := P) Z hB.meas (hpair.mono fun x hx => hx.1)
  obtain ⟨⟨G, hG, hrec⟩, -⟩ := thm23_3 γ hγ P h ξ hC
  set Φ : C(ℝ, ℝ × ℝ) → ℝ := fun w =>
    f (DSphere.mk γ ((G w).1, fun _ => MoT.Pf.S17_N17_6b.loopG (G w).2)) with hΦ
  have hGw : Measurable fun w : C(ℝ, ℝ × ℝ) => G w :=
    hG.comp (measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable)
  have hΦm : Measurable Φ :=
    hf.comp ((DSphere.measurable_mk γ 1).comp <| hGw.fst.prodMk
      (measurable_pi_iff.2 fun _ => MoT.Pf.S17_N17_6b.meas_loopG.comp hGw.snd))
  obtain ⟨g, hg, hlim⟩ := mesh_limit P W hW Φ hΦm M fun w => hM _
  refine ⟨g, hg, hlim.congr fun n => eLpNorm_congr_ae ?_⟩
  filter_upwards [he, hrec, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx hx' hq
  have hZW : Z x = ⇑(W x) := hx.symm
  have hgd : η x ∈ Gd := ⟨hq.2.1, hq.2.2.1⟩
  obtain ⟨θ, hθ⟩ := hx'
  have hθ' : (h x, η x) = similar γ (cis θ) (G ⇑(W x)) := by
    rw [← hZW]
    exact hθ
  have ha : cis θ ≠ 0 := Complex.exp_ne_zero _
  have h1 : h x = chg γ ⊤ (fun z => (cis θ)⁻¹ * z) (G ⇑(W x)).1 := congrArg Prod.fst hθ'
  have h2 : η x = dilate (cis θ) (G ⇑(W x)).2 := congrArg Prod.snd hθ'
  have hc : (G ⇑(W x)).2 ∈ Gd := by
    have e : (G ⇑(W x)).2 = dilate (cis θ)⁻¹ (η x) := by
      rw [h2]
      simp only [dilate, inv_mul_cancel_left₀ ha]
    rw [e]
    exact gd_dilate hgd (inv_ne_zero ha)
  have key : DSphere.mk γ ((G ⇑(W x)).1, fun _ => MoT.Pf.S17_N17_6b.loopG (G ⇑(W x)).2) =
      onSphere₁ γ (h x) (η x) := by
    refine Quot.sound ⟨(cis θ)⁻¹, inv_ne_zero ha, ?_⟩
    refine Prod.ext h1 (funext fun _ => ?_)
    show loop (η x) = (MoT.Pf.S17_N17_6b.loopG (G ⇑(W x)).2).map (atInfinity (mulChart ((cis θ)⁻¹)⁻¹))
    rw [inv_inv, ← MoT.Pf.S17_N17_6b.loop_eq hc, ← MoT.Pf.S17_N17_6b.loop_dilate hc ha, ← h2]
  show Φ (W x) - g n (fun j => W x (j / n)) = f (onSphere₁ γ (h x) (η x)) - g n fun j => Z x (j / n)
  rw [hZW, ← key]

end MoT.Pf.SfcItem12
