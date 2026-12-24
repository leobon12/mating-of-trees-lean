import MoT.Pf.S17_N17Wd
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Node 17.N17.W, the radial part as a path, and the independence of the direction

The law of the norm of three-dimensional Brownian motion from `v ≠ 0` up to a time `ℓ` as a law on paths, and: at a time `b > 0` the
direction of three-dimensional Brownian motion from `0` is uniform and independent of its norm up to this time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real symmDiff Classical

namespace MoT.Pf.S17_N17W

open MoT.Pf.S01_E2 (law_incr law_incr3 psum_incr psum steps incr nrm aemeasurable_incr measurable_nrm psum_apply
  measurable_psum γ3)

/-! ### Measures compared on cylinders -/

theorem le_of_cylinders {ι : Type*} (μ ν : Measure (ι → ℝ)) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (I : Finset ι) (A : Set (I → ℝ)), MeasurableSet A → μ (cylinder I A) ≤ ν (cylinder I A)) : μ ≤ ν := by
  refine Measure.le_iff.2 fun s hs => ?_
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hC : IsSetRing (measurableCylinders fun _ : ι => ℝ) := isSetRing_measurableCylinders
  have huniv : (univ : Set (ι → ℝ)) ∈ measurableCylinders fun _ : ι => ℝ :=
    (mem_measurableCylinders _).2 ⟨∅, univ, MeasurableSet.univ, by ext; simp [cylinder]⟩
  have h2 : (0 : ℝ≥0∞) < (ε : ℝ≥0∞) / 2 := ENNReal.half_pos (by exact_mod_cast hε.ne')
  obtain ⟨t, ht, hts⟩ := exists_measure_symmDiff_lt_of_generateFrom_isSetRing (μ := μ + ν) hC
    ⟨{univ}, countable_singleton _, singleton_subset_iff.2 huniv, by simp⟩
    generateFrom_measurableCylinders.symm hs h2
  obtain ⟨I, A, hA, rfl⟩ := (mem_measurableCylinders _).1 ht
  have hμ : μ (cylinder I A ∆ s) ≤ (ε : ℝ≥0∞) / 2 := (Measure.le_add_right le_rfl _).trans hts.le
  have hν : ν (cylinder I A ∆ s) ≤ (ε : ℝ≥0∞) / 2 := (Measure.le_add_left le_rfl _).trans hts.le
  have sub1 : s ⊆ cylinder I A ∪ cylinder I A ∆ s := fun x hx => by
    by_cases hc : x ∈ cylinder I A
    · exact Or.inl hc
    · exact Or.inr (Or.inr ⟨hx, hc⟩)
  have sub2 : cylinder I A ⊆ s ∪ cylinder I A ∆ s := fun x hx => by
    by_cases hc : x ∈ s
    · exact Or.inl hc
    · exact Or.inr (Or.inl ⟨hx, hc⟩)
  calc μ s ≤ μ (cylinder I A) + μ (cylinder I A ∆ s) := (measure_mono sub1).trans (measure_union_le _ _)
    _ ≤ ν (cylinder I A) + (ε : ℝ≥0∞) / 2 := add_le_add (h I A hA) hμ
    _ ≤ (ν s + ν (cylinder I A ∆ s)) + (ε : ℝ≥0∞) / 2 :=
      add_le_add ((measure_mono sub2).trans (measure_union_le _ _)) le_rfl
    _ ≤ ν s + (ε : ℝ≥0∞) / 2 + (ε : ℝ≥0∞) / 2 := add_le_add (add_le_add le_rfl hν) le_rfl
    _ = ν s + ε := by rw [add_assoc, ENNReal.add_halves]

/-! ### The norm process from a point -/

/-- The norm of `v + w`, stopped at `ℓ`. -/
def nrmPath (v : Fin 3 → ℝ) (ℓ : ℝ≥0) (w : Fin 3 → HalfPath) : HalfPath :=
  ⟨fun t => nrm fun i => v i + w i (min t ℓ), by
    unfold nrm
    refine continuous_norm.comp ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    exact continuous_const.add ((w i).continuous.comp (continuous_id.min continuous_const))⟩

/-- `r + b`, stopped at `ℓ`. -/
def radPath (r : ℝ) (ℓ : ℝ≥0) (b : HalfPath) : HalfPath :=
  ⟨fun t => r + b (min t ℓ), continuous_const.add (b.continuous.comp (continuous_id.min continuous_const))⟩

theorem measurable_halfPath {α : Type*} [MeasurableSpace α] (f : α → HalfPath) (h : ∀ t, Measurable fun a => f a t) :
    Measurable f := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  set r : HalfPath → (D → ℝ) := fun b d => b d with hr
  have hrc : Continuous r := continuous_pi fun d => ContinuousEvalConst.continuous_eval_const (d : ℝ≥0)
  have hinj : Function.Injective r := fun b b' hbb => by
    refine DFunLike.coe_injective (Continuous.ext_on hDd b.continuous b'.continuous fun x hx => ?_)
    exact congrFun hbb ⟨x, hx⟩
  have hemb : MeasurableEmbedding r := hrc.measurableEmbedding hinj
  exact hemb.measurable_comp_iff.1 (measurable_pi_iff.2 fun d => h d)

theorem meas_nrmPath (v : Fin 3 → ℝ) (ℓ : ℝ≥0) : Measurable (nrmPath v ℓ) :=
  measurable_halfPath _ fun t => meas_nrm_path v (min t ℓ)

theorem meas_radPath (r : ℝ) (ℓ : ℝ≥0) : Measurable (radPath r ℓ) :=
  measurable_halfPath _ fun t => (meas_eval (min t ℓ)).const_add r

/-- **The norm of Brownian motion from `v ≠ 0`** up to the time `ℓ`. -/
theorem bessel (v : Fin 3 → ℝ) (hv : v ≠ 0) (ℓ : ℝ≥0) :
    W3.map (nrmPath v ℓ) = (wiener.withDensity (dens (nrm v) ℓ)).map (radPath (nrm v) ℓ) := by
  set r := nrm v with hrdef
  have hr : 0 < r := by rw [hrdef, nrm, norm_pos_iff, Ne, WithLp.toLp_eq_zero]; exact hv
  set μ := W3.map (nrmPath v ℓ) with hμ
  set ν := (wiener.withDensity (dens r ℓ)).map (radPath r ℓ) with hν
  have hμp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (meas_nrmPath v ℓ).aemeasurable).2 inferInstance
  have hνf : IsFiniteMeasure (wiener.withDensity (dens r ℓ)) :=
    isFiniteMeasure_withDensity (ne_top_of_le_ne_top ENNReal.one_ne_top (lintegral_dens_le r hr ℓ))
  have hνu : ν univ ≤ 1 := by
    rw [hν, Measure.map_apply (meas_radPath r ℓ) MeasurableSet.univ, preimage_univ,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact lintegral_dens_le r hr ℓ
  set co : HalfPath → (ℝ≥0 → ℝ) := fun b => b with hco
  have mco : Measurable co := measurable_pi_iff.2 meas_eval
  have hle : μ.map co ≤ ν.map co := by
    refine le_of_cylinders _ _ fun I A hA => ?_
    have mc : MeasurableSet (cylinder (α := fun _ : ℝ≥0 => ℝ) I A) := .cylinder I hA
    set d : ℕ → ℝ≥0 := fun k => min (TopologicalSpace.denseSeq ℝ≥0 k) ℓ with hd
    set K : ℕ → Finset ℝ≥0 := fun n => insert ℓ (I.image (fun t => min t ℓ) ∪ (Finset.range n).image d) with hK
    have hℓK : ∀ n, ℓ ∈ K n := fun n => Finset.mem_insert_self _ _
    have hIK : ∀ n, ∀ i : I, min (i : ℝ≥0) ℓ ∈ K n := fun n i =>
      Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2))
    have hKle : ∀ n, ∀ k ∈ K n, k ≤ ℓ := by
      intro n k hk
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact le_rfl
      rcases Finset.mem_union.1 hk with hk | hk
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hk; exact min_le_right _ _
      · obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hk; exact min_le_right _ _
    set ind : HalfPath → ℝ≥0∞ := fun b => A.indicator 1 (fun i : I => r + b (min (i : ℝ≥0) ℓ)) with hind
    have mind : Measurable ind :=
      (measurable_one.indicator hA).comp (measurable_pi_iff.2 fun i => (meas_eval _).const_add r)
    set G : ℕ → HalfPath → ℝ≥0∞ := fun n b =>
      ind b * (if ∀ k ∈ K n, 0 ≤ r + b k then ENNReal.ofReal ((r + b ℓ) / r) else 0) with hG
    have mG : ∀ n, Measurable (G n) := by
      intro n
      refine mind.mul (Measurable.ite ?_ (((meas_eval ℓ).const_add r).div_const r).ennreal_ofReal measurable_const)
      have : {b : HalfPath | ∀ k ∈ K n, 0 ≤ r + b k} = ⋂ k ∈ K n, {b : HalfPath | 0 ≤ r + b k} := by ext b; simp
      rw [this]
      exact Finset.measurableSet_biInter _ fun k _ => measurableSet_le measurable_const ((meas_eval _).const_add r)
    have hbound : ∀ n, μ.map co (cylinder (α := fun _ : ℝ≥0 => ℝ) I A) ≤ ∫⁻ b, G n b ∂wiener := by
      intro n
      set F : (K n → ℝ) → ℝ≥0∞ := fun y => A.indicator 1 (fun i : I => y ⟨min (i : ℝ≥0) ℓ, hIK n i⟩) with hF
      have mF : Measurable F := (measurable_one.indicator hA).comp (measurable_pi_iff.2 fun i => measurable_pi_apply _)
      have e : μ.map co (cylinder (α := fun _ : ℝ≥0 => ℝ) I A)
          = ∫⁻ w, F (fun k => nrm fun j => v j + w j k) ∂W3 := by
        have m1 : MeasurableSet (co ⁻¹' cylinder (α := fun _ : ℝ≥0 => ℝ) I A) := mco mc
        rw [Measure.map_apply mco mc, hμ, Measure.map_apply (meas_nrmPath v ℓ) m1,
          ← lintegral_indicator_one ((meas_nrmPath v ℓ) m1)]
        rfl
      rw [e]
      exact fin_bound v hv ℓ (K n) (hℓK n) (hKle n) F mF
    have hlim : Tendsto (fun n => ∫⁻ b, G n b ∂wiener) atTop (𝓝 (∫⁻ b, ind b * dens r ℓ b ∂wiener)) := by
      refine tendsto_lintegral_of_dominated_convergence (fun b => ENNReal.ofReal ((r + b ℓ) / r)) mG
        (fun n => Eventually.of_forall fun b => ?_) ?_ (Eventually.of_forall fun b => ?_)
      · have h1 : ind b ≤ 1 := by
          simp only [hind]
          exact indicator_le_self' (fun _ _ => zero_le) _
        refine (mul_le_mul' h1 (show _ ≤ ENNReal.ofReal ((r + b ℓ) / r) by split_ifs <;> simp)).trans_eq (one_mul _)
      · have hi : Integrable (fun b : HalfPath => (r + b ℓ) / r) wiener :=
          ((integrable_const r).add (bm1.integrable_eval ℓ)).div_const r
        exact ne_top_of_le_ne_top hi.hasFiniteIntegral.ne (lintegral_mono fun b => Real.ofReal_le_enorm _)
      · refine tendsto_const_nhds.congr' ?_
        by_cases hall : ∀ s ≤ ℓ, 0 ≤ r + b s
        · refine Eventually.of_forall fun n => ?_
          simp only [hG, dens]
          rw [if_pos hall, if_pos fun k hk => hall k (hKle n k hk)]
        · have hex : ∃ k, r + b (d k) < 0 := by
            by_contra hcon
            push Not at hcon
            refine hall fun s hs => ?_
            have hclosed : IsClosed {u : ℝ≥0 | 0 ≤ r + b (min u ℓ)} :=
              isClosed_le continuous_const (continuous_const.add (b.continuous.comp (continuous_id.min continuous_const)))
            have := hclosed.closure_subset_iff.2 (show range (TopologicalSpace.denseSeq ℝ≥0) ⊆ _ by
              rintro _ ⟨k, rfl⟩; exact hcon k)
            rw [(TopologicalSpace.denseRange_denseSeq ℝ≥0).closure_range] at this
            have h := this (mem_univ s)
            rwa [mem_setOf_eq, min_eq_left hs] at h
          obtain ⟨k, hk⟩ := hex
          filter_upwards [eventually_gt_atTop k] with n hn
          have hdk : d k ∈ K n := Finset.mem_insert_of_mem (Finset.mem_union_right _
            (Finset.mem_image_of_mem _ (Finset.mem_range.2 hn)))
          simp only [hG, dens]
          rw [if_neg hall, if_neg fun h => (h _ hdk).not_gt hk]
    have e : ν.map co (cylinder (α := fun _ : ℝ≥0 => ℝ) I A) = ∫⁻ b, ind b * dens r ℓ b ∂wiener := by
      have m1 : MeasurableSet (co ⁻¹' cylinder (α := fun _ : ℝ≥0 => ℝ) I A) := mco mc
      have m2 := (meas_radPath r ℓ) m1
      rw [Measure.map_apply mco mc, hν, Measure.map_apply (meas_radPath r ℓ) m1, withDensity_apply _ m2,
        ← lintegral_indicator m2]
      refine lintegral_congr fun b => ?_
      have h : (b ∈ radPath r ℓ ⁻¹' (co ⁻¹' cylinder (α := fun _ : ℝ≥0 => ℝ) I A))
          ↔ (fun i : I => r + b (min (i : ℝ≥0) ℓ)) ∈ A := Iff.rfl
      simp only [hind, Set.indicator_apply, h, Pi.one_apply]
      split_ifs <;> simp
    rw [e]
    exact ge_of_tendsto' hlim hbound
  have hμc : IsProbabilityMeasure (μ.map co) := (Measure.isProbabilityMeasure_map_iff mco.aemeasurable).2 hμp
  have hνfin : IsFiniteMeasure ν := ⟨hνu.trans_lt ENNReal.one_lt_top⟩
  have heq : μ.map co = ν.map co := by
    refine Measure.eq_of_le_of_measure_univ_eq hle (le_antisymm (hle univ) ?_)
    calc (ν.map co) univ = ν univ := by rw [Measure.map_apply mco MeasurableSet.univ, preimage_univ]
      _ ≤ 1 := hνu
      _ = (μ.map co) univ := measure_univ.symm
  exact halfPath_ext heq

/-! ### Rotations -/

/-- Three-dimensional space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- A linear isometry acting on coordinates. -/
def act (U : E3 ≃ₗᵢ[ℝ] E3) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => U (WithLp.toLp 2 x) i

theorem toLp_act (U : E3 ≃ₗᵢ[ℝ] E3) (x : Fin 3 → ℝ) : WithLp.toLp 2 (act U x) = U (WithLp.toLp 2 x) := by
  ext i; rfl

theorem cont_act (U : E3 ≃ₗᵢ[ℝ] E3) : Continuous (act U) :=
  (PiLp.continuous_ofLp 2 _).comp (U.continuous.comp (PiLp.continuous_toLp 2 _))

theorem nrm_act (U : E3 ≃ₗᵢ[ℝ] E3) (x : Fin 3 → ℝ) : nrm (act U x) = nrm x := by
  unfold nrm
  rw [toLp_act, U.norm_map]

theorem act_add (U : E3 ≃ₗᵢ[ℝ] E3) (x y : Fin 3 → ℝ) : act U (x + y) = act U x + act U y := by
  funext i
  unfold act
  rw [WithLp.toLp_add, map_add]
  rfl

theorem gamma3_act (U : E3 ≃ₗᵢ[ℝ] E3) (s : ℝ≥0) : (γ3 s).map (act U) = γ3 s := by
  have mt : Measurable fun x : Fin 3 → ℝ => WithLp.toLp 2 x := (PiLp.continuous_toLp 2 _).measurable
  have mo : Measurable fun x : E3 => (WithLp.ofLp x : Fin 3 → ℝ) := (PiLp.continuous_ofLp 2 _).measurable
  set c : ℝ := Real.sqrt s with hc
  have h1 : γ3 s = (γ3 1).map (fun x i => c * x i) := by
    unfold γ3
    rw [Measure.pi_map_pi fun _ => (measurable_const_mul c).aemeasurable]
    congr 1
    funext _
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext; simp [hc, Real.sq_sqrt s.coe_nonneg]
  have h2 : (γ3 1).map (act U) = γ3 1 := by
    have e : act U = (fun x : E3 => (WithLp.ofLp x : Fin 3 → ℝ)) ∘ U ∘ (fun x => WithLp.toLp 2 x) := rfl
    have hstd : (γ3 1).map (fun x => WithLp.toLp 2 x) = stdGaussian E3 := map_pi_eq_stdGaussian
    rw [e, ← Measure.map_map mo (U.continuous.measurable.comp mt), ← Measure.map_map U.continuous.measurable mt,
      hstd, stdGaussian_map U, ← hstd, Measure.map_map mo mt]
    exact Measure.map_id
  have mact : Measurable (act U) := (cont_act U).measurable
  have msc : Measurable fun (x : Fin 3 → ℝ) i => c * x i :=
    measurable_pi_iff.2 fun i => measurable_const.mul (measurable_pi_apply i)
  have hcomm : act U ∘ (fun x i => c * x i) = (fun x i => c * x i) ∘ act U := by
    funext x i
    have : (fun j => c * x j) = c • x := rfl
    simp only [Function.comp_apply, this]
    unfold act
    rw [WithLp.toLp_smul, map_smul]
    rfl
  rw [h1, Measure.map_map mact msc, hcomm, ← Measure.map_map msc mact, h2]

/-- The three paths rotated. -/
def rot (U : E3 ≃ₗᵢ[ℝ] E3) (w : Fin 3 → HalfPath) : Fin 3 → HalfPath := fun i =>
  ⟨fun t => act U (fun j => w j t) i,
    (continuous_apply i).comp ((cont_act U).comp (continuous_pi fun j => (w j).continuous))⟩

theorem meas_rot (U : E3 ≃ₗᵢ[ℝ] E3) : Measurable (rot U) := by
  refine measurable_pi_iff.2 fun i => measurable_halfPath _ fun t => ?_
  have : Measurable fun w : Fin 3 → HalfPath => act U fun j => w j t :=
    (cont_act U).measurable.comp (measurable_pi_iff.2 fun j => (meas_eval t).comp (measurable_pi_apply j))
  exact (measurable_pi_apply i).comp this

/-- The values of the three paths, time by time. -/
def tv3 (w : Fin 3 → HalfPath) (t : ℝ≥0) : Fin 3 → ℝ := fun j => w j t

theorem meas_tv3 : Measurable tv3 :=
  measurable_pi_iff.2 fun t => measurable_pi_iff.2 fun j => (meas_eval t).comp (measurable_pi_apply j)

/-- Measures on triples of paths are fixed by the values at the times. -/
theorem w3_ext {μ ν : Measure (Fin 3 → HalfPath)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ.map tv3 = ν.map tv3) : μ = ν := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  set r : (Fin 3 → HalfPath) → (D → Fin 3 → ℝ) := fun w d j => w j d with hr
  have hrc : Continuous r := continuous_pi fun d => continuous_pi fun j =>
    (ContinuousEvalConst.continuous_eval_const (d : ℝ≥0)).comp (continuous_apply j)
  have hinj : Function.Injective r := fun w w' hww => by
    funext j
    refine DFunLike.coe_injective (Continuous.ext_on hDd (w j).continuous (w' j).continuous fun x hx => ?_)
    exact congrFun (congrFun hww ⟨x, hx⟩) j
  have hemb : MeasurableEmbedding r := hrc.measurableEmbedding hinj
  have hres : Measurable fun (f : ℝ≥0 → Fin 3 → ℝ) (d : D) => f d := measurable_pi_iff.2 fun d => measurable_pi_apply _
  have e : μ.map r = ν.map r := by
    have := congrArg (Measure.map fun (f : ℝ≥0 → Fin 3 → ℝ) (d : D) => f d) h
    rwa [Measure.map_map hres meas_tv3, Measure.map_map hres meas_tv3] at this
  rw [← hemb.comap_map μ, ← hemb.comap_map ν, e]

/-- **Rotation invariance** of three-dimensional Brownian motion. -/
theorem map_rot (U : E3 ≃ₗᵢ[ℝ] E3) : W3.map (rot U) = W3 := by
  have hp : IsProbabilityMeasure (W3.map (rot U)) :=
    (Measure.isProbabilityMeasure_map_iff (meas_rot U).aemeasurable).2 inferInstance
  refine w3_ext ?_
  rw [Measure.map_map meas_tv3 (meas_rot U)]
  set P1 : Measure (ℝ≥0 → Fin 3 → ℝ) := W3.map (tv3 ∘ rot U) with hP1
  set P2 : Measure (ℝ≥0 → Fin 3 → ℝ) := W3.map tv3 with hP2
  -- the finite dimensional laws
  have key : ∀ I : Finset ℝ≥0, P1.map I.restrict = P2.map I.restrict := by
    intro I
    set n := I.card with hn
    set e : Fin n ≃o I := I.orderIsoOfFin hn.symm with he
    set t : Fin n → ℝ≥0 := fun i => (e i : ℝ≥0) with ht
    have htm : Monotone t := fun i j hij => e.monotone hij
    set Z : (Fin 3 → HalfPath) → (Fin n → Fin 3 → ℝ) :=
      fun w i j => incr (fun s (w : Fin 3 → HalfPath) => w j s) t w i with hZ
    have mZ : Measurable Z := measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun j =>
      ((meas_eval _).comp (measurable_pi_apply j)).sub ((meas_eval _).comp (measurable_pi_apply j))
    have hlaw : W3.map Z = Measure.pi fun i => γ3 (steps t i) := law_incr3 bm3 indep3 htm
    set slice : (Fin n → Fin 3 → ℝ) → (Fin n → Fin 3 → ℝ) := fun z i => act U (z i) with hslice
    have mslice : Measurable slice := measurable_pi_iff.2 fun i => (cont_act U).measurable.comp (measurable_pi_apply i)
    have hγ : ∀ s : ℝ≥0, IsProbabilityMeasure (γ3 s) := fun s => by unfold γ3; infer_instance
    have hinv : (W3.map Z).map slice = W3.map Z := by
      rw [hlaw]
      have hsf : ∀ i, SigmaFinite ((γ3 (steps t i)).map (act U)) := fun i => by rw [gamma3_act]; infer_instance
      rw [hslice, Measure.pi_map_pi (f := fun _ => act U) fun i => (cont_act U).measurable.aemeasurable]
      simp only [gamma3_act]
    set Ψ : (Fin n → Fin 3 → ℝ) → (I → Fin 3 → ℝ) := fun z i => psum n z (e.symm i) with hΨ
    have mΨ : Measurable Ψ := measurable_pi_iff.2 fun i => (measurable_pi_apply _).comp (measurable_psum n)
    have h0 : ∀ᵐ w ∂W3, ∀ j, w j 0 = 0 := ae_all_iff.2 fun j => (bm3 j).eval_zero_ae_eq_zero
    have hval : ∀ᵐ w ∂W3, Ψ (Z w) = I.restrict (tv3 w) := by
      filter_upwards [h0] with w hw
      funext i j
      have h1 : psum n (Z w) (e.symm i) j = psum n (incr (fun s (w : Fin 3 → HalfPath) => w j s) t w) (e.symm i) := by
        rw [psum_apply]
      have h2 := psum_incr (B := fun s (w : Fin 3 → HalfPath) => w j s) t (hw j)
      simp only [hΨ]
      rw [h1, h2]
      simp only [ht, e.apply_symm_apply]
      rfl
    have hrotval : ∀ᵐ w ∂W3, Ψ (slice (Z w)) = I.restrict (tv3 (rot U w)) := by
      filter_upwards [h0] with w hw
      have hzero : ∀ j, rot U w j 0 = 0 := by
        intro j
        have : (fun k => w k 0) = 0 := funext hw
        show act U (fun k => w k 0) j = 0
        rw [this]
        unfold act
        rw [WithLp.toLp_zero, map_zero]
        rfl
      have hZr : slice (Z w) = Z (rot U w) := by
        funext i
        have hsub : ∀ x y : Fin 3 → ℝ, act U (x - y) = act U x - act U y := fun x y => by
          unfold act; funext k; rw [WithLp.toLp_sub, map_sub]; rfl
        exact hsub _ _
      rw [hZr]
      funext i j
      have h1 : psum n (Z (rot U w)) (e.symm i) j
          = psum n (incr (fun s (w : Fin 3 → HalfPath) => w j s) t (rot U w)) (e.symm i) := by
        rw [psum_apply]
      have h2 := psum_incr (B := fun s (w : Fin 3 → HalfPath) => w j s) t (hzero j)
      simp only [hΨ]
      rw [h1, h2]
      simp only [ht, e.apply_symm_apply]
      rfl
    have mr : Measurable (I.restrict : (ℝ≥0 → Fin 3 → ℝ) → I → Fin 3 → ℝ) := Finset.measurable_restrict _
    have E1 : P1.map I.restrict = ((W3.map Z).map slice).map Ψ := by
      rw [hP1, Measure.map_map mr (meas_tv3.comp (meas_rot U)), Measure.map_map mslice mZ,
        Measure.map_map mΨ (mslice.comp mZ)]
      exact Measure.map_congr (hrotval.mono fun w hw => hw.symm)
    have E2 : P2.map I.restrict = (W3.map Z).map Ψ := by
      rw [hP2, Measure.map_map mr meas_tv3, Measure.map_map mΨ mZ]
      exact Measure.map_congr (hval.mono fun w hw => hw.symm)
    rw [E1, E2, hinv]
  have : IsProbabilityMeasure P1 :=
    (Measure.isProbabilityMeasure_map_iff (meas_tv3.comp (meas_rot U)).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure P2 := (Measure.isProbabilityMeasure_map_iff meas_tv3.aemeasurable).2 inferInstance
  have h1 : IsProjectiveLimit P1 (fun I => P2.map I.restrict) := fun I => key I
  have h2 : IsProjectiveLimit P2 (fun I => P2.map I.restrict) := fun I => rfl
  have : ∀ I : Finset ℝ≥0, IsFiniteMeasure (P2.map (I.restrict : (ℝ≥0 → Fin 3 → ℝ) → I → Fin 3 → ℝ)) :=
    fun I => inferInstance
  exact h1.unique h2

/-! ### The direction is uniform and independent of what rotations do not change -/

/-- The group of rotations and reflections. -/
abbrev O3 : Type := unitary (E3 →L[ℝ] E3)

instance : ContinuousStar (E3 →L[ℝ] E3) :=
  ⟨(ContinuousLinearMap.adjoint : (E3 →L[ℝ] E3) ≃ₗᵢ⋆[ℝ] (E3 →L[ℝ] E3)).continuous⟩

instance : CompactSpace O3 := by
  refine isCompact_iff_compactSpace.1 ?_
  refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
  refine (Metric.isBounded_closedBall (x := (0 : E3 →L[ℝ] E3)) (r := 1)).subset fun U hU => ?_
  rw [mem_closedBall_zero_iff]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul, ContinuousLinearMap.norm_map_of_mem_unitary hU]

instance : MeasurableSpace O3 := borel O3
instance : BorelSpace O3 := ⟨rfl⟩

/-- The Haar probability measure. -/
def haar3 : Measure O3 := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure haar3 := ⟨by
  unfold haar3
  rw [← TopologicalSpace.PositiveCompacts.coe_top]
  exact Measure.haarMeasure_self⟩

instance : Measure.IsHaarMeasure haar3 := by unfold haar3; infer_instance

theorem haar3_mul_right (g : O3) : haar3.map (fun U => U * g) = haar3 := by
  have : IsProbabilityMeasure (haar3.map fun U => U * g) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_mul_const g).aemeasurable).2 inferInstance
  have : Measure.IsHaarMeasure (haar3.map fun U => U * g) :=
    Measure.isHaarMeasure_map_mul_right haar3 g
  exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _

theorem cont_apply : Continuous fun p : O3 × E3 => (p.1 : E3 →L[ℝ] E3) p.2 :=
  (continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd

/-- The first unit vector. -/
def e1 : E3 := EuclideanSpace.single 0 1

theorem norm_e1 : ‖e1‖ = 1 := by simp [e1]

/-- The uniform law of directions. -/
def sphere3 : Measure E3 := haar3.map fun U : O3 => (U : E3 →L[ℝ] E3) e1

theorem meas_apply (x : E3) : Measurable fun U : O3 => (U : E3 →L[ℝ] E3) x :=
  (cont_apply.comp (continuous_id.prodMk continuous_const)).measurable

instance : IsProbabilityMeasure sphere3 :=
  (Measure.isProbabilityMeasure_map_iff (meas_apply e1).aemeasurable).2 inferInstance

theorem haar3_orbit (x : E3) (hx : ‖x‖ = 1) : (haar3.map fun U : O3 => (U : E3 →L[ℝ] E3) x) = sphere3 := by
  set R : E3 ≃ₗᵢ[ℝ] E3 := (ℝ ∙ (e1 - x))ᗮ.reflection with hR
  have hRx : R e1 = x := Submodule.reflection_sub (by rw [norm_e1, hx])
  set g : O3 := Unitary.linearIsometryEquiv.symm R with hg
  have hgx : (g : E3 →L[ℝ] E3) e1 = x := by
    rw [← hRx, hg]
    rfl
  have e : (fun U : O3 => (U : E3 →L[ℝ] E3) x) = (fun U : O3 => (U : E3 →L[ℝ] E3) e1) ∘ fun U => U * g := by
    funext U
    rw [Function.comp_apply, ← hgx]
    rfl
  rw [e, ← Measure.map_map (meas_apply e1) (measurable_mul_const g), haar3_mul_right]
  rfl

theorem indep_direction {α : Type*} [MeasurableSpace α] (X : (Fin 3 → HalfPath) → α) (hX : Measurable X)
    (θ : (Fin 3 → HalfPath) → E3) (hθ : Measurable θ)
    (hXr : ∀ (U : E3 ≃ₗᵢ[ℝ] E3) w, X (rot U w) = X w) (hθr : ∀ (U : E3 ≃ₗᵢ[ℝ] E3) w, θ (rot U w) = U (θ w))
    (hθ1 : ∀ᵐ w ∂W3, ‖θ w‖ = 1) :
    W3.map (fun w => (X w, θ w)) = (W3.map X).prod sphere3 := by
  have : IsProbabilityMeasure (W3.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  refine (Measure.prod_eq fun A B hA hB => ?_).symm
  rw [Measure.map_apply (hX.prodMk hθ) (hA.prod hB), Measure.map_apply hX hA]
  -- invariance, then the average over the group
  have hinv : ∀ U : O3, W3 ((fun w => (X w, θ w)) ⁻¹' A ×ˢ B)
      = W3 {w | X w ∈ A ∧ (U : E3 →L[ℝ] E3) (θ w) ∈ B} := by
    intro U
    set R : E3 ≃ₗᵢ[ℝ] E3 := Unitary.linearIsometryEquiv U with hR
    have hm : MeasurableSet ((fun w => (X w, θ w)) ⁻¹' A ×ˢ B) := (hX.prodMk hθ) (hA.prod hB)
    conv_lhs => rw [← map_rot R, Measure.map_apply (meas_rot R) hm]
    congr 1
    ext w
    simp only [mem_preimage, mem_prod, mem_setOf_eq, hXr, hθr]
    rfl
  set S : Set (O3 × (Fin 3 → HalfPath)) := {p | X p.2 ∈ A ∧ (p.1 : E3 →L[ℝ] E3) (θ p.2) ∈ B} with hS
  have mS : MeasurableSet S := by
    refine ((hX.comp measurable_snd) hA).inter ?_
    exact (cont_apply.measurable.comp (measurable_fst.prodMk (hθ.comp measurable_snd))) hB
  have h1 : (haar3.prod W3) S = W3 ((fun w => (X w, θ w)) ⁻¹' A ×ˢ B) := by
    rw [Measure.prod_apply mS]
    have : ∀ U : O3, W3 (Prod.mk U ⁻¹' S) = W3 ((fun w => (X w, θ w)) ⁻¹' A ×ˢ B) := fun U => (hinv U).symm
    rw [lintegral_congr this, lintegral_const, measure_univ, mul_one]
  have h2 : (haar3.prod W3) S = W3 (X ⁻¹' A) * sphere3 B := by
    rw [Measure.prod_apply_symm mS]
    have : ∀ᵐ w ∂W3, haar3 ((fun U => (U, w)) ⁻¹' S) = (X ⁻¹' A).indicator (fun _ => sphere3 B) w := by
      filter_upwards [hθ1] with w hw
      by_cases hA' : X w ∈ A
      · rw [indicator_of_mem (show w ∈ X ⁻¹' A from hA'), ← haar3_orbit (θ w) hw,
          Measure.map_apply (meas_apply _) hB]
        congr 1
        ext U
        simp [hS, hA']
      · rw [indicator_of_notMem (show w ∉ X ⁻¹' A from hA')]
        have : (fun U => (U, w)) ⁻¹' S = ∅ := by
          ext U; simp [hS, hA']
        rw [this, measure_empty]
    rw [lintegral_congr_ae this, lintegral_indicator_const (hX hA), mul_comm]
  rw [← h1, h2]

end MoT.Pf.S17_N17W
