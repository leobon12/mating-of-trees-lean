import MoT.S32L1AA
import MoT.Pf.S27_F3e

/-!
# 32.L1a: the zero set of `R = Y - inf Y` is regenerative with the observed process `Y`

Text: `46-ladder.tex`, lines 43 to 60.
Almost every path is `Nice` (`S32L1AA`), so the next-point function is `nxt (path Y ω)`, a measurable function of the path:
the law of the pair (set, path) is an image of the law of the path. The restart is the strong Markov property `Pf.S27_F3.f3_strong_markov_path`,
unboundedness is `Pf.S27_F3.f3_unbounded` (both 27.F3); the scaling follows from the uniqueness in law of the stable process (27.F1, proved).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L1A

open MoT.Lev

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {Y : ℝ≥0 → Ω → ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

omit [IsProbabilityMeasure P] in
/-- Equality in law does not see null sets. -/
theorem ident_congr {T : Type*} [MeasurableSpace T] {f g f' g' : Ω → T} (h : IdentDistrib f g P P) (hf : f =ᵐ[P] f') (hg : g =ᵐ[P] g') :
    IdentDistrib f' g' P P :=
  ⟨h.aemeasurable_fst.congr hf, h.aemeasurable_snd.congr hg, by rw [← Measure.map_congr hf, ← Measure.map_congr hg, h.map_eq]⟩

/-- Almost every path of `Y` is right continuous without upward jumps. -/
theorem ae_nice (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, Nice (path Y ω) := by
  obtain ⟨N, -, -, h⟩ := Pf.S27_F1.stable_jumps hY hp one_pos
  filter_upwards [h] with ω hω
  exact nice_of_neg hω.1 hω.2.1

/-- Almost surely the zero set is unbounded. -/
theorem ae_unbdd (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) : ∀ᵐ ω ∂P, ¬ BddAbove (infSet (path Y ω)) := by
  filter_upwards [ae_nice hp hY, MoT.Pf.S27_F3.f3_unbounded hp hY] with ω h1 h2
  refine h1.unbdd fun ⟨c, hc⟩ => h2.1 ⟨-c, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact neg_le_neg (hc ⟨t, rfl⟩)

/-- The next-point function is a measurable function of the path. -/
theorem ae_next (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) :
    ∀ᵐ ω ∂P, next (infSet (path Y ω)) = nxt (path Y ω) := by
  filter_upwards [ae_nice hp hY, ae_unbdd hp hY] with ω h1 h2
  exact h1.next_eq h2

/-- The law of the path of `Y` is unique. -/
theorem identDistrib_path {Y' : ℝ≥0 → Ω → ℝ} (hY : IsPosStable p 1 (fun t ω => -Y t ω) P)
    (hY' : IsPosStable p 1 (fun t ω => -Y' t ω) P) : IdentDistrib (path Y) (path Y') P P := by
  have h := (Pf.S27_F1.identDistrib_of_isPosStable hY hY').comp (u := fun (x : ℝ≥0 → ℝ) t => -x t) (by fun_prop)
  refine ident_congr h ?_ ?_ <;> exact .of_forall fun ω => funext fun t => neg_neg _

omit [IsProbabilityMeasure P] in
/-- Self-similarity: `c^{1/p} Y_{t/c}` is again such a process. -/
theorem posStable_scale (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) {c : ℝ≥0} (hc : 0 < c) :
    IsPosStable p 1 (fun t ω => -(((c ^ (1 / p) : ℝ≥0) : ℝ) * Y (c⁻¹ * t) ω)) P := by
  set a : ℝ≥0 := c ^ (1 / p) with ha
  have he : ∀ t ω, -((a : ℝ) * Y (c⁻¹ * t) ω) = a * -Y (c⁻¹ * t) ω := fun t ω => by ring
  simp only [he]
  refine ⟨⟨fun t => (hY.meas _).const_mul _, ?_, ?_, ?_, ?_⟩, ?_⟩
  · filter_upwards [hY.zero] with ω h
    rw [mul_zero, h, mul_zero]
  · intro n s hs
    have h := hY.indep n (fun i => c⁻¹ * s i) fun i j hij => mul_le_mul_right (hs hij) _
    refine (h.comp (fun _ x => (a : ℝ) * x) fun _ => measurable_const_mul _).congr fun i => .of_forall fun ω => ?_
    simp only [Function.comp, mul_sub]
  · intro s t hst
    have h := (hY.stat _ _ (mul_le_mul_right hst c⁻¹)).comp (measurable_const_mul (a : ℝ))
    rw [← mul_tsub] at h
    refine ident_congr h (.of_forall fun ω => ?_) (.of_forall fun ω => rfl)
    simp only [Function.comp, mul_sub]
  · filter_upwards [hY.cadlag] with ω h
    refine ⟨fun t => ?_, fun t => ?_⟩
    · have h1 : Tendsto (fun u : ℝ≥0 => c⁻¹ * u) (𝓝[>] t) (𝓝[>] (c⁻¹ * t)) :=
        tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℝ≥0 => c⁻¹ * u).tendsto t).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun u hu => mul_lt_mul_of_pos_left hu (inv_pos.2 hc)⟩
      exact ((h.isRightContinuous (c⁻¹ * t)).tendsto.comp h1).const_mul (a : ℝ)
    · have h1 : Tendsto (fun u : ℝ≥0 => c⁻¹ * u) (𝓝[<] t) (𝓝[<] (c⁻¹ * t)) :=
        tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun u : ℝ≥0 => c⁻¹ * u).tendsto t).mono_left nhdsWithin_le_nhds,
          eventually_nhdsWithin_of_forall fun u hu => mul_lt_mul_of_pos_left hu (inv_pos.2 hc)⟩
      obtain ⟨l, hl⟩ := h.tendsto_nhdsLT (c⁻¹ * t)
      exact ⟨a * l, (hl.comp h1).const_mul (a : ℝ)⟩
  · intro t l hl
    have h := hY.laplace (c⁻¹ * t) (l * a) (by positivity)
    have h1 : ((l * a : ℝ)) ^ p = l ^ p * c := by
      rw [Real.mul_rpow hl a.coe_nonneg, ha, NNReal.coe_rpow, ← Real.rpow_mul c.coe_nonneg, one_div_mul_cancel (by linarith [hp.1]), Real.rpow_one]
    have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
    rw [h1] at h
    calc _ = _ := integral_congr_ae (.of_forall fun ω => congrArg Real.exp (by ring))
      _ = _ := h
      _ = _ := by congr 1; push_cast; field_simp

omit [IsProbabilityMeasure P] in
/-- The filtration of `Y` is a filtration of `-Y`. -/
theorem isIncrFilt_neg (h : IsIncrFilt 𝓕 Y P) : IsIncrFilt 𝓕 (fun t ω => -Y t ω) P := by
  refine ⟨fun t => (h.adapted t).neg, fun t => ?_, h.null⟩
  refine indep_of_indep_of_le_right (h.indep t) ?_
  have : (fun ω (u : ℝ≥0) => -Y (t + u) ω - -Y t ω) =
      (fun (x : ℝ≥0 → ℝ) u => -x u) ∘ fun ω (u : ℝ≥0) => Y (t + u) ω - Y t ω := by
    funext ω u
    simp only [Function.comp]
    ring
  rw [this, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))

/-- **32.L1a.** The zero set of `R = Y - inf Y` is regenerative with the observed process `Y`; text lines 43 to 60. -/
theorem n32_L1a (hp : 1 < p ∧ p < 2) (hY : IsPosStable p 1 (fun t ω => -Y t ω) P) (h𝓕 : IsIncrFilt 𝓕 Y P) :
    IsRegen 𝓕 (fun ω => infSet (path Y ω)) Y P := by
  have hm : Measurable fun x : ℝ≥0 → ℝ => (nxt x, x) := measurable_nxt.prodMk measurable_id
  refine ⟨h𝓕.null, ?_, ?_, ae_unbdd hp hY, ?_, ?_, h𝓕.adapted, ?_, ?_, ?_⟩
  · exact (ae_nice hp hY).mono fun ω h => h.isClosed
  · exact (ae_nice hp hY).mono fun ω h => h.zero_mem
  · intro c hc
    have ha : 0 < c ^ (1 / p) := NNReal.rpow_pos hc
    have hY' := posStable_scale hp hY hc
    refine ident_congr ((identDistrib_path hY' hY).comp measurable_nxt) ?_ ?_
    · filter_upwards [ae_nice hp hY, ae_next hp hY'] with ω h1 h2
      rw [h1.scale_set ha hc]
      exact h2.symm
    · exact (ae_next hp hY).mono fun ω h => h.symm
  · intro s t hst
    refine ⟨{ω | path Y ω ∈ Meets s t}, ?_, ?_⟩
    · exact @measurableSet_meets Ω (𝓕 t) (path Y) s t hst fun u hu => (h𝓕.adapted u).mono (𝓕.mono hu) le_rfl
    · filter_upwards [ae_nice hp hY] with ω h
      exact propext (h.meets_iff hst).symm
  · filter_upwards [hY.cadlag] with ω h
    have h1 := h.continuous_comp continuous_neg
    have h2 : Neg.neg ∘ path (fun t ω => -Y t ω) ω = path Y ω := funext fun t => neg_neg _
    rwa [h2] at h1
  · filter_upwards [hY.zero] with ω h
    exact neg_eq_zero.1 h
  · intro S hS hSF
    obtain ⟨hid, hind⟩ := MoT.Pf.S27_F3.f3_strong_markov_path hp hY (isIncrFilt_neg h𝓕) S hS
    set Z : Ω → ℝ≥0 → ℝ := fun ω t => Y (S ω + t) ω - Y (S ω) ω with hZ
    have hneg : Measurable fun (x : ℝ≥0 → ℝ) t => -x t := by fun_prop
    have hZe : Z = (fun (x : ℝ≥0 → ℝ) t => -x t) ∘ fun ω u => -Y (S ω + u) ω - -Y (S ω) ω := by
      funext ω u
      simp only [hZ, Function.comp]
      ring
    have hZid : IdentDistrib Z (path Y) P P := by
      rw [hZe]
      exact ident_congr (hid.comp hneg) .rfl (.of_forall fun ω => funext fun t => neg_neg _)
    have hpair : ∀ᵐ ω ∂P, (next (shiftSet (infSet (path Y ω)) (S ω)), Z ω) = (nxt (Z ω), Z ω) := by
      filter_upwards [ae_nice hp hY, ae_unbdd hp hY, hSF] with ω h1 h2 h3
      have h4 : shiftSet (infSet (path Y ω)) (S ω) = infSet (Z ω) := h1.shiftSet_eq h3
      have h5 : ¬ BddAbove (infSet (Z ω)) := by
        rw [← h4]
        rintro ⟨T, hT⟩
        refine h2 ⟨S ω + T, fun u hu => ?_⟩
        rcases le_total (S ω) u with h6 | h6
        · have h7 : u - S ω ∈ shiftSet (infSet (path Y ω)) (S ω) := by
            show S ω + (u - S ω) ∈ infSet (path Y ω)
            rwa [add_tsub_cancel_of_le h6]
          exact tsub_le_iff_left.1 (hT h7)
        · exact h6.trans le_self_add
      rw [h4, show next (infSet (Z ω)) = nxt (Z ω) from (h1.shift (S ω)).next_eq h5]
    refine ⟨ident_congr (hZid.comp hm) (hpair.mono fun ω h => h.symm) ?_, fun G hG A hA => ?_⟩
    · exact (ae_next hp hY).mono fun ω h => Prod.ext h.symm rfl
    · have hB : MeasurableSet[MeasurableSpace.comap (fun ω (u : ℝ≥0) => -Y (S ω + u) ω - -Y (S ω) ω) MeasurableSpace.pi]
          {ω | (nxt (Z ω), Z ω) ∈ A} := ⟨_, (hm.comp hneg) hA, by rw [hZe]; rfl⟩
      have hAe : ({ω | (next (shiftSet (infSet (path Y ω)) (S ω)), Z ω) ∈ A} : Set Ω) =ᵐ[P] {ω | (nxt (Z ω), Z ω) ∈ A} := by
        filter_upwards [hpair] with ω h
        exact propext (by show _ ∈ A ↔ _ ∈ A; rw [h])
      have hAG : (G ∩ {ω | (next (shiftSet (infSet (path Y ω)) (S ω)), Z ω) ∈ A} : Set Ω) =ᵐ[P] (G ∩ {ω | (nxt (Z ω), Z ω) ∈ A} : Set Ω) := by
        filter_upwards [hpair] with ω h
        exact propext (and_congr_right fun _ => by show _ ∈ A ↔ _ ∈ A; rw [h])
      rw [measure_congr hAG, measure_congr hAe]
      exact (Indep_iff _ _ P).1 hind G _ hG hB

end MoT.S32L1A
