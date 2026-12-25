import MoT.Num.N23_RootDef

/-! # 1.12: a function of a continuous path is a limit of functions of its values on the meshes

The functions of the form `Φ (y t₁, …, y t_k)`, `Φ` bounded and continuous, are dense in `L²` of the law of the
process. For such a function and a continuous path the values at `⌊tᵢ n⌋ / n` give it in the limit. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical symmDiff BoundedContinuousFunction

namespace MoT.N23.Piece

/-- `f` is a bounded continuous function of finitely many coordinates. -/
def IsCylFun (f : (ℝ → ℝ × ℝ) → ℝ) : Prop :=
  ∃ J : Finset ℝ, ∃ Φ : (J → ℝ × ℝ) →ᵇ ℝ, f = fun y => Φ (J.restrict y)

lemma IsCylFun.add {f g : (ℝ → ℝ × ℝ) → ℝ} (hf : IsCylFun f) (hg : IsCylFun g) : IsCylFun (f + g) := by
  obtain ⟨J₁, Φ₁, rfl⟩ := hf
  obtain ⟨J₂, Φ₂, rfl⟩ := hg
  let r₁ : C(((J₁ ∪ J₂ : Finset ℝ) → ℝ × ℝ), (J₁ → ℝ × ℝ)) :=
    ⟨fun z i => z ⟨i, Finset.mem_union_left _ i.2⟩, by fun_prop⟩
  let r₂ : C(((J₁ ∪ J₂ : Finset ℝ) → ℝ × ℝ), (J₂ → ℝ × ℝ)) :=
    ⟨fun z i => z ⟨i, Finset.mem_union_right _ i.2⟩, by fun_prop⟩
  exact ⟨J₁ ∪ J₂, Φ₁.compContinuous r₁ + Φ₂.compContinuous r₂, rfl⟩

lemma IsCylFun.measurable {f : (ℝ → ℝ × ℝ) → ℝ} (hf : IsCylFun f) : Measurable f := by
  obtain ⟨J, Φ, rfl⟩ := hf
  exact Φ.continuous.measurable.comp (Finset.measurable_restrict J)

/-- The cylinder sets are dense in the measurable sets. -/
lemma exists_cylinder_near (ν : Measure (ℝ → ℝ × ℝ)) [IsFiniteMeasure ν] {s : Set (ℝ → ℝ × ℝ)} (hs : MeasurableSet s)
    {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ J : Finset ℝ, ∃ S : Set (J → ℝ × ℝ), MeasurableSet S ∧ ν (cylinder (α := fun _ : ℝ => ℝ × ℝ) J S ∆ s) < η := by
  have hC : IsSetRing (measurableCylinders fun _ : ℝ => ℝ × ℝ) :=
    { empty_mem := empty_mem_measurableCylinders _
      union_mem := fun _ _ hs ht => union_mem_measurableCylinders hs ht
      sdiff_mem := fun _ _ hs ht => by
        rw [Set.sdiff_eq]
        exact inter_mem_measurableCylinders hs (compl_mem_measurableCylinders ht) }
  have hD : ∃ D : Set (Set (ℝ → ℝ × ℝ)), D.Countable ∧ D ⊆ measurableCylinders (fun _ : ℝ => ℝ × ℝ) ∧ ν (⋃₀ D)ᶜ = 0 :=
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 (univ_mem_measurableCylinders _), by simp⟩
  obtain ⟨t, ht, hts⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := ν) hC hD
    (generateFrom_measurableCylinders (α := fun _ : ℝ => ℝ × ℝ)).symm hs hη
  obtain ⟨J, S, hS, e⟩ := (mem_measurableCylinders _).1 ht
  exact ⟨J, S, hS, e ▸ hts⟩

/-- The indicator of a cylinder set is a limit in `L²` of bounded continuous functions of its coordinates. -/
lemma exists_bcf_cylinder (ν : Measure (ℝ → ℝ × ℝ)) [IsFiniteMeasure ν] (c : ℝ) (J : Finset ℝ) {S : Set (J → ℝ × ℝ)}
    (hS : MeasurableSet S) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ Φ : (J → ℝ × ℝ) →ᵇ ℝ,
      eLpNorm ((fun y => Φ (J.restrict y)) - (cylinder (α := fun _ : ℝ => ℝ × ℝ) J S).indicator fun _ => c) 2 ν ≤ ε := by
  obtain ⟨r, hr⟩ : ∃ r : (ℝ → ℝ × ℝ) → J → ℝ × ℝ, r = fun y (i : J) => y i := ⟨_, rfl⟩
  have hrm : Measurable r := by
    rw [hr]
    exact measurable_pi_iff.2 fun i => measurable_pi_apply _
  have hmem : MemLp (S.indicator fun _ => c) 2 (ν.map r) := (memLp_const c).indicator hS
  obtain ⟨Φ, hΦ, -⟩ := hmem.exists_boundedContinuous_eLpNorm_sub_le (by norm_num) hε
  have hm : AEStronglyMeasurable ((S.indicator fun _ => c) - (Φ : (J → ℝ × ℝ) → ℝ)) (ν.map r) :=
    (aestronglyMeasurable_const.indicator hS).sub Φ.continuous.aestronglyMeasurable
  rw [eLpNorm_map_measure hm hrm.aemeasurable] at hΦ
  refine ⟨Φ, ?_⟩
  have e : ((fun y => Φ (J.restrict y)) - (cylinder (α := fun _ : ℝ => ℝ × ℝ) J S).indicator fun _ => c)
      = -(((S.indicator fun _ => c) - (Φ : (J → ℝ × ℝ) → ℝ)) ∘ r) := by
    funext y
    have h1 : J.restrict y = r y := by rw [hr]; rfl
    have h2 : y ∈ cylinder (α := fun _ : ℝ => ℝ × ℝ) J S ↔ r y ∈ S := by rw [mem_cylinder, hr]; rfl
    have h3 : (cylinder (α := fun _ : ℝ => ℝ × ℝ) J S).indicator (fun _ => c) y = S.indicator (fun _ => c) (r y) := by
      by_cases h : r y ∈ S
      · rw [indicator_of_mem h, indicator_of_mem (h2.2 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt h2.1 h)]
    simp only [Pi.sub_apply, Pi.neg_apply, Function.comp_apply, neg_sub, h1, h3]
  rw [e, eLpNorm_neg]
  exact hΦ

/-- Indicators are limits in `L²` of functions of finitely many coordinates. -/
lemma exists_isCylFun_indicator (ν : Measure (ℝ → ℝ × ℝ)) [IsFiniteMeasure ν] (c : ℝ) {s : Set (ℝ → ℝ × ℝ)}
    (hs : MeasurableSet s) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g, eLpNorm (g - s.indicator fun _ => c) 2 ν ≤ ε ∧ IsCylFun g := by
  have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨η, hη, hsmall⟩ := exists_eLpNorm_indicator_le (μ := ν) (p := 2) (by norm_num) c hε2
  obtain ⟨J, S, hS, hts⟩ := exists_cylinder_near ν hs (η := (η : ℝ≥0∞)) (by exact_mod_cast hη)
  obtain ⟨Φ, h1⟩ := exists_bcf_cylinder ν c J hS hε2
  have hcyl : IsCylFun fun y => Φ (J.restrict y) := ⟨J, Φ, rfl⟩
  refine ⟨_, ?_, hcyl⟩
  have hg : AEStronglyMeasurable (fun y => Φ (J.restrict y)) ν := hcyl.measurable.aestronglyMeasurable
  have hit : AEStronglyMeasurable ((cylinder (α := fun _ : ℝ => ℝ × ℝ) J S).indicator fun _ => c) ν :=
    aestronglyMeasurable_const.indicator (hS.cylinder J)
  have his : AEStronglyMeasurable (s.indicator fun _ => c) ν := aestronglyMeasurable_const.indicator hs
  have h2 : eLpNorm (((cylinder (α := fun _ : ℝ => ℝ × ℝ) J S).indicator fun _ => c) - s.indicator fun _ => c) 2 ν
      ≤ ε / 2 := by
    rw [eLpNorm_indicator_sub_indicator]
    exact hsmall _ hts.le
  have h3 := (eLpNorm_add_le (p := 2) (hg.sub hit) (hit.sub his) (by norm_num)).trans (add_le_add h1 h2)
  rwa [sub_add_sub_cancel, ENNReal.add_halves] at h3

/-- **1.12, mesh.** A bounded Borel function of an almost surely continuous process is a limit in `L²` of functions
of its
values at the multiples of `1/n`. Measure theory only. -/
theorem n23_mesh {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ] (X : α → ℝ → ℝ × ℝ) (hX :
Measurable X)
    (hc : ∀ᵐ x ∂μ, Continuous (X x)) (F : (ℝ → ℝ × ℝ) → ℝ) (hF : Measurable F) (hb : ∃ M, ∀ y, |F y| ≤ M) :
    ∃ g : ℕ → (ℤ → ℝ × ℝ) → ℝ, (∀ n, Measurable (g n)) ∧
      Tendsto (fun n : ℕ => eLpNorm (fun x => F (X x) - g n fun j => X x (j / n)) 2 μ) atTop (𝓝 0) := by
  obtain ⟨M, hM⟩ := hb
  set s : ℕ → α → ℤ → ℝ × ℝ := fun n x j => X x (j / n) with hs
  have hsm : ∀ n, Measurable (s n) := fun n => measurable_pi_iff.2 fun j => (measurable_pi_apply _).comp hX
  have hFX : MemLp (fun x => F (X x)) 2 μ :=
    MemLp.of_bound (hF.comp hX).aestronglyMeasurable M (ae_of_all _ fun x => by simpa using hM (X x))
  -- for large `n` there is a good function of the mesh values
  have key : ∀ ε : ℝ≥0∞, ε ≠ 0 → ∀ᶠ n in atTop, ∃ g : (ℤ → ℝ × ℝ) → ℝ, Measurable g ∧
      eLpNorm (fun x => F (X x) - g (s n x)) 2 μ ≤ ε := by
    intro ε hε
    have hε2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
    have hFν : MemLp F 2 (μ.map X) :=
      MemLp.of_bound hF.aestronglyMeasurable M (ae_of_all _ fun y => by simpa using hM y)
    obtain ⟨G, hG, hGc⟩ := hFν.induction_dense (by norm_num) IsCylFun
      (fun c t ht _ δ hδ => exists_isCylFun_indicator (μ.map X) c ht hδ) (fun f g hf hg => hf.add hg)
      (fun f hf => hf.measurable.aestronglyMeasurable) hε2
    have hGm := hGc.measurable
    have h1 : eLpNorm (fun x => F (X x) - G (X x)) 2 μ ≤ ε / 2 := by
      rw [eLpNorm_map_measure (hF.sub hGm).aestronglyMeasurable hX.aemeasurable] at hG
      exact hG
    obtain ⟨J, Φ, rfl⟩ := hGc
    set g : ℕ → (ℤ → ℝ × ℝ) → ℝ := fun n z => Φ fun t : J => z ⌊(t : ℝ) * n⌋
    have hgm : ∀ n, Measurable (g n) := fun n =>
      Φ.continuous.measurable.comp (measurable_pi_iff.2 fun t => measurable_pi_apply _)
    have hfl : ∀ t : ℝ, Tendsto (fun n : ℕ => (⌊t * n⌋ : ℝ) / n) atTop (𝓝 t) := by
      intro t
      have h0 : Tendsto (fun n : ℕ => t - 1 / (n : ℝ)) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [le_div_iff₀ hn', sub_mul, one_div_mul_cancel hn'.ne']
        exact (Int.sub_one_lt_floor _).le
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        rw [div_le_iff₀ hn']
        exact Int.floor_le _
    have hpt : ∀ᵐ x ∂μ, Tendsto (fun n => g n (s n x)) atTop (𝓝 (Φ (J.restrict (X x)))) := by
      filter_upwards [hc] with x hx
      refine (Φ.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun t => ?_)
      exact (hx.tendsto (t : ℝ)).comp (hfl t)
    have hD : ∀ n, Measurable fun x => Φ (J.restrict (X x)) - g n (s n x) := fun n =>
      (hGm.comp hX).sub ((hgm n).comp (hsm n))
    have hlim : Tendsto (fun n => eLpNorm (fun x => Φ (J.restrict (X x)) - g n (s n x)) 2 μ) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n => ∫⁻ x, ‖Φ (J.restrict (X x)) - g n (s n x)‖ₑ ^ (2 : ℝ) ∂μ) atTop
          (𝓝 (∫⁻ _, 0 ∂μ)) := by
        refine tendsto_lintegral_of_dominated_convergence (fun _ => (ENNReal.ofReal (2 * ‖Φ‖)) ^ (2 : ℝ))
          (fun n => (hD n).enorm.pow_const _) (fun n => ae_of_all _ fun x => ?_) ?_ ?_
        · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
          rw [← ofReal_norm]
          refine ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans ?_)
          rw [two_mul]
          exact add_le_add (Φ.norm_coe_le_norm _) (Φ.norm_coe_le_norm _)
        · rw [lintegral_const]
          exact ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top)
            (measure_ne_top _ _)
        · filter_upwards [hpt] with x hx
          have h4 := (tendsto_const_nhds (x := Φ (J.restrict (X x)))).sub hx
          rw [sub_self] at h4
          have h5 := (ENNReal.continuous_rpow_const (y := 2)).tendsto _ |>.comp h4.enorm
          simpa [Function.comp_def] using h5
      rw [lintegral_zero] at h3
      have h6 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto _ |>.comp h3
      rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h6
      refine h6.congr fun n => ?_
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      simp
    filter_upwards [ENNReal.tendsto_nhds_zero.1 hlim (ε / 2) (pos_iff_ne_zero.2 hε2)] with n hn
    refine ⟨g n, hgm n, ?_⟩
    have e : (fun x => F (X x) - g n (s n x))
        = (fun x => F (X x) - Φ (J.restrict (X x))) + fun x => Φ (J.restrict (X x)) - g n (s n x) := by
      funext x; simp
    rw [e]
    refine (eLpNorm_add_le ((hF.comp hX).sub (hGm.comp hX)).aestronglyMeasurable (hD n).aestronglyMeasurable
      (by norm_num)).trans ?_
    exact (add_le_add h1 hn).trans_eq (ENNReal.add_halves ε)
  -- choose an almost best function for every `n`
  set a : ℕ → ℝ≥0∞ := fun n => ⨅ g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g},
    eLpNorm (fun x => F (X x) - g.1 (s n x)) 2 μ with ha
  have ha0 : Tendsto a atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
    filter_upwards [key ε hε.ne'] with n hn
    obtain ⟨g, hg, hle⟩ := hn
    exact iInf_le_of_le ⟨g, hg⟩ hle
  have hatop : ∀ n, a n ≠ ∞ := fun n => by
    refine ne_top_of_le_ne_top hFX.eLpNorm_ne_top (iInf_le_of_le ⟨fun _ => 0, measurable_const⟩ ?_)
    simp
  have hch : ∀ n : ℕ, ∃ g : {g : (ℤ → ℝ × ℝ) → ℝ // Measurable g},
      eLpNorm (fun x => F (X x) - g.1 (s n x)) 2 μ < a n + ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun n =>
    iInf_lt_iff.1 (ENNReal.lt_add_right (hatop n) (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _)))
  choose g hg using hch
  refine ⟨fun n => (g n).1, fun n => (g n).2, ?_⟩
  have hinv : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  have hsum := ha0.add hinv
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => zero_le) fun n => (hg n).le

end MoT.N23.Piece
