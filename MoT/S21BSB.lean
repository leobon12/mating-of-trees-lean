import MoT.S23BR
import MoT.Pf.S21_F4
import MoT.Pf.S23_I1
import MoT.Pf.S23_I1d
import MoT.Pf.S23_I1v
import MoT.Pf.S23_I3
import MoT.Pf.S23_C4
import MoT.Pf.S23_T8
import MoT.SkBJoinBase

/-!
# S21BS, 23.T8 for a fixed interval

It comes from the abstract theorem `Pf.S23_T8.t23_8`, whose hypotheses are checked here for the curve in
quantum time (`decoder_std`): topology 23.T2 (`S23BR.n23_T2`), equal images 21.F4 (`Pf.S21_F4`), independence 23.I1 (`Pf.S23_I1`, `S23_I1d`), removable cuts
23.I3 (`Pf.S23_I3`, with `S12R4.ray_removable`), sums of cubes 23.C4 (`Pf.S23_C4`).

`t23_8` wants a standard Borel sample space and gives a function for one coupling. So it is applied to one coupling on such a space, made of two
plane fields (`exists_std`); its conclusion is a Borel condition on the pair (field, curve), hence it holds for every coupling
(`S21BS.n23_T8_check`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Sec23 MoT.Anc

namespace MoT.S21BS

variable {Ω : Type} [MeasurableSpace Ω]

/-- A coupling on a standard Borel space. -/
theorem exists_std (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ (P : Measure (PlaneField × PlaneField)) (h : PlaneField × PlaneField → PlaneField) (ξ : PlaneField × PlaneField → Contour), Coupled γ P h ξ := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hf := MoT.Pf.S17_N17_2b.contour_preserving hk
  have i1 := MoT.S17BR.cone_prob hγ
  have i2 : IsProbabilityMeasure (IGBlueprint.Lib.N28_4Fin.plaw (IGBlueprint.Lib.N28_4Fin.sd (γ ^ 2))) :=
    IGBlueprint.Lib.N28_4Fin.isProb_plaw (IGBlueprint.Lib.N28_4Fin.good hk)
  exact ⟨_, _, _, ⟨inferInstance, ⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩,
    ⟨(hf.measurable.comp measurable_snd).aemeasurable, (hf.comp measurePreserving_snd).map_eq⟩,
    indepFun_prod measurable_id hf.measurable⟩⟩

/-- A curve which goes to `∞` at both ends is a proper map. -/
theorem tendsto_cocompact {c : Contour} (hp : c.proper) : Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
  have hcoc : Tendsto c.η (atBot ⊔ atTop) (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    exact hp.2.1.sup hp.2.2
  rwa [cocompact_eq_atBot_atTop]

/-- The interior of the image of an interval which is not proper is empty. -/
theorem lt_of_mem_interior {η : ℝ → ℂ} {u v : ℝ} {x : ℂ} (hx : x ∈ interior (η '' Icc u v)) : u < v := by
  by_contra h
  have h1 : (η '' Icc u v).Subsingleton := (subsingleton_Icc_of_ge (not_lt.1 h)).image η
  have h2 : interior (η '' Icc u v) = ∅ :=
    isOpen_interior.eq_empty_of_measure_zero (μ := volume) (measure_mono_null interior_subset (h1.measure_zero _))
  rw [h2] at hx
  exact hx

/-- 23.I3 for the curve in quantum time: past and future meet in a removable set. -/
theorem ae_removable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      LocRemHomeo {η.η t}ᶜ (η.η '' Iic t ∩ η.η '' Ici t) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have h1 := MoT.S12R4.ray_removable hk (ρ := 2 - γ ^ 2) (by linarith [hk.2])
  have h18 : ∀ s : ℝ, ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) {s} := fun s => by
    filter_upwards [(MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => s) 0).1] with x hx
    obtain ⟨w, hw⟩ := hx.exists
    exact MoT.Pf.S21_O3.goodWalks_mono hw (singleton_subset_iff.2 (Or.inl (Or.inr ⟨0, rfl⟩)))
  filter_upwards [MoT.Pf.S23_I3.i23_3 γ hγ P h ξ hC h1 (MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) h18
    (fun s => MoT.Pf.S17_N17_6.n17_6 γ hγ P h ξ hC s) t] with x hx using hx.2.1.homeo

/-- **23.T8 for one coupling on a standard Borel space.** -/
theorem decoder_std (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [StandardBorelSpace Ω] {ι : Type} [Countable ι] (q : ι → ℝ) (hq : DenseRange q) (a b : ℝ)
    (hab : a < b) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ι × ι × ι → OnePoint ℂ), Measurable Φ ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → intervalRec q a b η.η = Φ (incr a b z) := by
  have := hC.prob
  obtain ⟨η, Z, hm, hc, hZ, hη, hpair⟩ := i23_1_versions γ hγ P h ξ hC
  obtain ⟨σ, r, -, -, H⟩ := thm19_3 γ hγ
  have h19 := H P h ξ hC
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have htop := MoT.S23BR.n23_T2 γ hγ P h ξ hC
  have he : DenseRange (TopologicalSpace.denseSeq ℝ) := TopologicalSpace.denseRange_denseSeq ℝ
  have key := MoT.Pf.S23_T8.t23_8 P q hq (TopologicalSpace.denseSeq ℝ) he η hm hc Z hZ ?_ ?_ ?_ ?_ ?_ ?_
    (fun z => MoT.Pf.S21_H4.linkRel z univ) ?_ ?_ ?_ ?_ a b hab
  · obtain ⟨Φ, hΦ, hx⟩ := key
    refine ⟨Φ, hΦ, ?_⟩
    filter_upwards [hx, hη, hpair] with x h1 h2 h3
    dsimp only
    intro z hz
    obtain rfl : z = Z x := DFunLike.coe_injective (hz.trans (lengthPair_eq h3))
    rw [← h2]
    exact h1
  · filter_upwards [h19.1.zero, hpair] with x h1 h2
    have h1 : lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) 0 = 0 := h1
    rwa [lengthPair_eq h2] at h1
  · filter_upwards [hη, hclock] with x h1 h2
    rw [h1]
    exact tendsto_cocompact h2.2.1
  · filter_upwards [hη, hclock] with x h1 h2
    rw [h1]
    exact h2.2.2.1
  · filter_upwards [hη, htop] with x h1 h2 u v huv
    rw [h1]
    exact (h2.1 u v huv).1.symm
  · filter_upwards [hη, MoT.S23BR.ae_clock γ hγ P h ξ hC] with x h1 h2 u v huv
    obtain ⟨hA, -, σ, hσ⟩ := h2
    rw [h1, hσ]
    have e1 : (retime (ξ x) σ.symm).η '' Iic u = (ξ x).η '' Iic (σ.symm u) := MoT.Pf.S17_N17_3a.past_time _ σ u
    have e2 : (retime (ξ x) σ.symm).η '' Ici v = (ξ x).η '' Ici (σ.symm v) := MoT.Pf.S17_N17_3a.future_time _ σ v
    rw [e1, e2]
    exact volume_past_inter_future hA (σ.symm.monotone huv.le)
  · filter_upwards [hη, htop] with x h1 h2 u v w hw
    rw [h1] at hw ⊢
    exact ((h2.1 u v (lt_of_mem_interior hw)).2.2.2.2.2 w hw).1
  · filter_upwards [hη, hpair, MoT.Pf.S21_F4.n21_F4 γ hγ P h ξ hC] with x h1 h2 h3 s s'
    obtain ⟨z, hz, h4, -⟩ := h3
    obtain rfl : z = Z x := DFunLike.coe_injective (Eq.trans hz (lengthPair_eq h2))
    rw [h1]
    exact h4 s s'
  · intro c A B hA hB
    exact i23_1 q γ hγ P h ξ hC (fun c => MoT.SkB.prop19_1 γ hγ P h ξ hC c) h19.2.2.2
      (fun a b c e hab he => i23_1_read q γ hγ P h ξ hC a b c e hab he ((MoT.S03A2M.choice_borel γ).1 hWin).1) η hη Z hpair c A B hA hB
  · intro t
    filter_upwards [hη, ae_removable γ hγ P h ξ hC t] with x h1 h2
    rw [h1]
    exact h2
  · intro T hT N t hmono h0 h1 hmesh
    have hS := MoT.Pf.S23_C4.c4_sum_cubes γ hγ P h ξ hC T hT _ he N t hmono h0 h1 hmesh
    have e : ∀ n, (fun x => ∑ i : Fin (N n), (Metric.diam ((quantumCurve γ (h x) (ξ x)).η '' Icc (t n i.castSucc) (t n i.succ)) /
        capacity (TopologicalSpace.denseSeq ℝ) T (quantumCurve γ (h x) (ξ x)).η) ^ 3) =ᵐ[P] fun x => ∑ i : Fin (N n),
          (Metric.diam (η x '' Icc (t n i.castSucc) (t n i.succ)) / capacity (TopologicalSpace.denseSeq ℝ) T (η x)) ^ 3 := fun n => by
      filter_upwards [hη] with x h2
      rw [h2]
    refine ⟨fun n => (hS.1 n).congr (e n), hS.2.congr fun n => lintegral_congr_ae ?_⟩
    filter_upwards [e n] with x h2
    exact congrArg ENNReal.ofReal h2

/-- **23.T8. -/
theorem n23_T8 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {ι : Type} [Countable ι] (q : ι → ℝ) (hq : DenseRange q) (a b : ℝ) (hab : a < b) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ι × ι × ι → OnePoint ℂ), Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → intervalRec q a b η.η = Φ (incr a b z) := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
  have : StandardBorelSpace (ι × ι × ι → OnePoint ℂ) := StandardBorelSpace.pi_countable
  obtain ⟨P₀, h₀, ξ₀, hC₀⟩ := exists_std γ hγ
  obtain ⟨Φ, hΦ, H₀⟩ := decoder_std γ hγ q hq a b hab P₀ h₀ ξ₀ hC₀
  refine ⟨Φ, hΦ, fun {Ω} _ P h ξ hC => ?_⟩
  -- the conclusion on the pair (field, curve), read through Borel versions
  obtain ⟨η, Z, hm, hc, hZ, hη, hpair⟩ := i23_1_versions γ hγ _ _ _ (MoT.S17BR.coupled_pair hγ)
  have hinc : Measurable fun z : C(ℝ, ℝ × ℝ) => incr a b z := by
    have h1 : Continuous fun z : C(ℝ, ℝ × ℝ) => incr a b z := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      show Continuous fun p : C(ℝ, ℝ × ℝ) × ℝ => p.1 (max a (min p.2 b)) - p.1 a
      fun_prop
    exact h1.measurable
  have hS : MeasurableSet {p : PlaneField × Contour | intervalRec q a b (η p) = Φ (incr a b (Z p))} :=
    measurableSet_eq_fun (MoT.Pf.S23_T1.measurable_intervalRec q a b η hm hc) (hΦ.comp (hinc.comp hZ))
  have hl₀ := MoT.S17BR.pair_law hC₀
  have hver : ∀ᵐ p ∂MoT.S17BR.pairLaw γ, η p = (quantumCurve γ p.1 p.2).η ∧ IsPair γ p.1 (quantumCurve γ p.1 p.2) (Z p) := hη.and hpair
  have hae : ∀ᵐ p ∂MoT.S17BR.pairLaw γ, p ∈ {p : PlaneField × Contour | intervalRec q a b (η p) = Φ (incr a b (Z p))} := by
    rw [← hl₀.2]
    refine (ae_map_iff hl₀.1 hS).2 ?_
    rw [← hl₀.2] at hver
    filter_upwards [H₀, ae_of_ae_map hl₀.1 hver] with x h1 h2
    show intervalRec q a b (η (h₀ x, ξ₀ x)) = _
    rw [h2.1]
    exact h1 _ (lengthPair_eq h2.2).symm
  have hl := MoT.S17BR.pair_law hC
  rw [← hl.2] at hae hver
  filter_upwards [ae_of_ae_map hl.1 hae, ae_of_ae_map hl.1 hver] with x h1 h2
  dsimp only
  intro z hz
  obtain rfl : z = Z (h x, ξ x) := DFunLike.coe_injective (hz.trans (lengthPair_eq h2.2))
  have h3 : intervalRec q a b (η (h x, ξ x)) = Φ (incr a b (Z (h x, ξ x))) := h1
  rwa [h2.1] at h3

end MoT.S21BS
