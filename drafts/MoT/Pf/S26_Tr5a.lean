import MoT.Pf.S24_N1a

/-!
# Number 26.Tr5a: the levels of one coordinate at simultaneous running minima are Lebesgue null

A fixed level `x < 0` of one coordinate is a.s. not taken at any simultaneous running minimum. Let `q` be the
probability that it is; by scaling it does not depend on `x`. Take the strong Markov property at the first time `S` at
which this coordinate is `-1`, and let `X` be the other coordinate at `S`. A simultaneous minimum at level `-2` is, for
the pair from `S`, one at level `-1` at which the other coordinate is at most `-X`. As `X` is independent of the pair
from `S` and unbounded above, `q ≤ P(level -1 is taken with the other coordinate ≤ -K)` for every `K`, so `q = 0`.
Fubini gives that the set of levels is Lebesgue null. No subordinator is used.
-/

set_option autoImplicit false

universe u

noncomputable section

namespace MoT.Pf.S26_Tr5a

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_C5 MoT.Pf.S24_N1

/-! ## Events on the path space -/

/-- The paths with a simultaneous running minimum at which the coordinate `b` is `x`. -/
def atLevel (b : Bool) (x : ℝ) : Set C(ℝ≥0, ℝ × ℝ) := {f | ∃ u ∈ simMin f, cr b (f u) = x}

/-- The same, with the other coordinate at most `-d`. -/
def deepAt (b : Bool) (x d : ℝ) : Set C(ℝ≥0, ℝ × ℝ) := {f | ∃ u ∈ simMin f, cr b (f u) = x ∧ cr (!b) (f u) ≤ -d}

lemma isClosed_ex {Y : Type*} [TopologicalSpace Y] (a b : ℝ≥0) {C : Set (Y × ℝ≥0)} (hC : IsClosed C) :
    IsClosed {y | ∃ t ∈ Icc a b, (y, t) ∈ C} := by
  have : CompactSpace (Icc a b) := isCompact_iff_compactSpace.1 isCompact_Icc
  have h : IsClosed ((fun q : Y × Icc a b => (q.1, (q.2 : ℝ≥0))) ⁻¹' C) :=
    hC.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have e : {y | ∃ t ∈ Icc a b, (y, t) ∈ C} = Prod.fst '' ((fun q : Y × Icc a b => (q.1, (q.2 : ℝ≥0))) ⁻¹' C) := by
    ext y
    constructor
    · rintro ⟨t, ht, h⟩
      exact ⟨(y, ⟨t, ht⟩), h, rfl⟩
    · rintro ⟨⟨y', t⟩, h, rfl⟩
      exact ⟨t, t.2, h⟩
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ h

lemma measurableSet_ex {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {C : Set (Y × ℝ≥0)} (hC : IsClosed C) : MeasurableSet {y | ∃ t, (y, t) ∈ C} := by
  have e : {y | ∃ t, (y, t) ∈ C} = ⋃ n : ℕ, {y | ∃ t ∈ Icc (0 : ℝ≥0) n, (y, t) ∈ C} := by
    ext y
    simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨n, hn⟩ := exists_nat_ge t
      exact ⟨n, t, ⟨zero_le, hn⟩, ht⟩
    · rintro ⟨n, t, -, ht⟩
      exact ⟨t, ht⟩
  rw [e]
  exact MeasurableSet.iUnion fun n => (isClosed_ex 0 n hC).measurableSet

lemma continuous_coord_eval (b : Bool) : Continuous fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => cr b (q.1 q.2) :=
  (cr b).continuous.comp continuous_eval

lemma measurableSet_deepAt (b : Bool) (x d : ℝ) : MeasurableSet (deepAt b x d) := by
  have h : IsClosed {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1 ∧ cr b (q.1 q.2) = x ∧ cr (!b) (q.1 q.2) ≤ -d} :=
    isClosed_record.inter ((isClosed_eq (continuous_coord_eval b) continuous_const).inter
      (isClosed_le (continuous_coord_eval (!b)) continuous_const))
  exact measurableSet_ex h

/-- The levels taken, jointly in the path and the level. -/
lemma measurableSet_levels (b : Bool) : MeasurableSet {p : C(ℝ≥0, ℝ × ℝ) × ℝ | p.2 ∈ Iio 0 ∧ p.1 ∈ atLevel b p.2} := by
  have h : IsClosed {q : (C(ℝ≥0, ℝ × ℝ) × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1.1 ∧ cr b (q.1.1 q.2) = q.1.2} := by
    have hg : Continuous fun q : (C(ℝ≥0, ℝ × ℝ) × ℝ) × ℝ≥0 => (q.1.1, q.2) :=
      (continuous_fst.comp continuous_fst).prodMk continuous_snd
    exact (isClosed_record.preimage hg).inter
      (isClosed_eq ((continuous_coord_eval b).comp hg) (continuous_snd.comp continuous_fst))
  exact (measurable_snd measurableSet_Iio).inter (measurableSet_ex h)

lemma measurableSet_atLevel (b : Bool) (x : ℝ) : MeasurableSet (atLevel b x) := by
  have h : IsClosed {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | q.2 ∈ simMin q.1 ∧ cr b (q.1 q.2) = x} :=
    isClosed_record.inter (isClosed_eq (continuous_coord_eval b) continuous_const)
  exact measurableSet_ex h

/-! ## The first time at which a real path is `-1` -/

def hit (f : C(ℝ≥0, ℝ)) : ℝ≥0 := sInf {t | f t ≤ -1}

lemma hit_le_iff (f : C(ℝ≥0, ℝ)) (t : ℝ≥0) : hit f ≤ t ↔ (∃ s ∈ Icc 0 t, f s ≤ -1) ∨ ∀ s, -1 < f s := by
  have hc : IsClosed {t | f t ≤ -1} := isClosed_le f.continuous continuous_const
  rcases eq_empty_or_nonempty {t | f t ≤ -1} with h | h
  · have h' : ∀ s, -1 < f s := fun s => not_le.1 fun hs => (h ▸ (hs : s ∈ {t | f t ≤ -1}) : s ∈ (∅ : Set ℝ≥0))
    refine ⟨fun _ => Or.inr h', fun _ => ?_⟩
    rw [hit, h, NNReal.sInf_empty]
    exact zero_le
  · constructor
    · intro ht
      exact Or.inl ⟨hit f, ⟨zero_le, ht⟩, hc.csInf_mem h (OrderBot.bddBelow _)⟩
    · rintro (⟨s, hs, hf⟩ | h')
      · exact (csInf_le (OrderBot.bddBelow _) (show s ∈ {t | f t ≤ -1} from hf)).trans hs.2
      · exact absurd h.choose_spec (not_le.2 (h' _))

lemma measurable_hit : Measurable hit := by
  refine measurable_of_Iic fun t => ?_
  have e : hit ⁻¹' Iic t = {f | ∃ s ∈ Icc 0 t, (f, s) ∈ {q : C(ℝ≥0, ℝ) × ℝ≥0 | q.1 q.2 ≤ -1}} ∪
      (⋃ s : ℝ≥0, {f : C(ℝ≥0, ℝ) | f s ≤ -1})ᶜ := by
    ext f
    simp only [mem_preimage, mem_Iic, hit_le_iff, mem_union, mem_ofPred_eq, mem_compl_iff, mem_iUnion,
      not_exists, not_le]
  rw [e]
  refine (isClosed_ex 0 t (isClosed_le continuous_eval continuous_const)).measurableSet.union
    (MeasurableSet.compl ?_)
  have e' : (⋃ s : ℝ≥0, {f : C(ℝ≥0, ℝ) | f s ≤ -1}) = {f | ∃ s, (f, s) ∈ {q : C(ℝ≥0, ℝ) × ℝ≥0 | q.1 q.2 ≤ -1}} := by
    ext f
    simp
  rw [e']
  exact measurableSet_ex (isClosed_le continuous_eval continuous_const)

/-- At the first time the path is exactly `-1`. -/
lemma hit_eq {f : C(ℝ≥0, ℝ)} (h0 : f 0 = 0) (h : ∃ s, f s ≤ -1) : f (hit f) = -1 := by
  have hm : f (hit f) ≤ -1 :=
    (isClosed_le f.continuous continuous_const).csInf_mem (s := {t | f t ≤ -1}) h (OrderBot.bddBelow _)
  refine le_antisymm hm ?_
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' (zero_le : (0 : ℝ≥0) ≤ hit f) f.continuous.continuousOn
    (show (-1 : ℝ) ∈ Icc (f (hit f)) (f 0) from ⟨hm, by rw [h0]; norm_num⟩)
  have : hit f ≤ s := csInf_le (OrderBot.bddBelow _) (show s ∈ {t | f t ≤ -1} from hfs.le)
  rw [le_antisymm this hs.2]
  exact hfs.ge

/-! ## A fixed level -/

variable {Ω : Type u} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {σ ρ : ℝ} {W : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ}

/-- The other coordinate at the first time the coordinate `b` is `-1` is unbounded above. -/
lemma unbounded_at_hit (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P)
    (hWm : ∀ t, Measurable (W t)) (hWc : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) (b : Bool)
    (S : Ω → ℝ≥0) (hS : ∀ ω, S ω = sInf {t | cr b (W t ω) ≤ -1}) (K : ℝ) :
    0 < P {ω | K ≤ cr (!b) (W (S ω) ω)} := by
  set β : ℝ≥0 → Ω → ℝ := fun t ω => cr b (W t ω) with hβ
  set γ : ℝ≥0 → Ω → ℝ := fun t ω => cr (!b) (W t ω) - ρ * cr b (W t ω) with hγ
  have hβm : ∀ t, Measurable (β t) := fun t => (cr b).continuous.measurable.comp (hWm t)
  have hγm : ∀ t, Measurable (γ t) := fun t =>
    ((cr (!b)).continuous.measurable.comp (hWm t)).sub ((hβm t).const_mul ρ)
  have hβc : ∀ ω, Continuous fun t => β t ω := fun ω => (cr b).continuous.comp (hWc ω)
  have hγc : ∀ ω, Continuous fun t => γ t ω := fun ω =>
    ((cr (!b)).continuous.comp (hWc ω)).sub ((hβc ω).const_smul ρ)
  have hL2 : ∀ (c : Bool) t, MemLp (fun ω => cr c (W t ω)) 2 P := fun c t =>
    (hW.gauss.hasGaussianLaw_eval t).memLp_two.continuousLinearMap_comp (cr c)
  have hgauss : IsGaussianProcess (Sum.elim β γ) P := by
    refine hW.gauss.of_isGaussianProcess fun s => ?_
    rcases s with t | t
    · exact ⟨{t}, (cr b).comp (ContinuousLinearMap.proj (R := ℝ) ⟨t, Finset.mem_singleton_self t⟩), fun ω => rfl⟩
    · exact ⟨{t}, (cr (!b) - ρ • cr b).comp
        (ContinuousLinearMap.proj (R := ℝ) ⟨t, Finset.mem_singleton_self t⟩), fun ω => rfl⟩
  have hkb : kc ρ b b = 1 := if_pos rfl
  have hkn : kc ρ b (!b) = ρ := if_neg (by cases b <;> decide)
  have hknn : kc ρ (!b) (!b) = 1 := if_pos rfl
  have hkn' : kc ρ (!b) b = ρ := if_neg (by cases b <;> decide)
  have hcov : ∀ s t, cov[β s, γ t; P] = 0 := fun s t => by
    have h := covariance_sub_right (μ := P) (hL2 b s) (hL2 (!b) t) ((hL2 b t).const_mul ρ)
    refine h.trans ?_
    rw [covariance_const_mul_right, cov_cr hW, cov_cr hW, hkn, hkb]
    ring
  have hind : IndepFun (fun ω t => β t ω) (fun ω t => γ t ω) P :=
    IsGaussianProcess.indepFun_of_covariance_eq_zero hgauss (fun t => (hβm t).aemeasurable)
      (fun t => (hγm t).aemeasurable) hcov
  set Bp : Ω → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => β t ω, hβc ω⟩ with hBp
  set Gp : Ω → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => γ t ω, hγc ω⟩ with hGp
  have hBm : Measurable Bp := ContinuousMap.measurable_iff_eval.2 hβm
  have hGm : Measurable Gp := ContinuousMap.measurable_iff_eval.2 hγm
  have hind' : IndepFun Bp Gp P := by
    have key : ∀ (X : ℝ≥0 → Ω → ℝ) (hc : ∀ ω, Continuous fun t => X t ω),
        MeasurableSpace.comap (fun ω => (⟨fun t => X t ω, hc ω⟩ : C(ℝ≥0, ℝ))) inferInstance ≤
          MeasurableSpace.comap (fun ω t => X t ω) MeasurableSpace.pi := fun X hc => by
      set m' : MeasurableSpace Ω := MeasurableSpace.comap (fun ω t => X t ω) MeasurableSpace.pi
      have h : Measurable[m'] fun ω => (⟨fun t => X t ω, hc ω⟩ : C(ℝ≥0, ℝ)) := by
        refine (ContinuousMap.measurable_iff_eval).2 fun t => ?_
        have h1 : Measurable[m'] fun ω t => X t ω := comap_measurable _
        exact (measurable_pi_apply t).comp h1
      exact h.comap_le
    exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hind (key γ hγc)) (key β hβc)
  have hev : Measurable fun q : C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ) => (q.2, hit q.1) :=
    measurable_snd.prodMk (measurable_hit.comp measurable_fst)
  set E : Set (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) := {q | K + |ρ| ≤ q.2 (hit q.1)} with hE
  have hEm : MeasurableSet E := by
    have h : Measurable fun q : C(ℝ≥0, ℝ) × ℝ≥0 => q.1 q.2 := continuous_eval.measurable
    exact (h.comp hev) measurableSet_Ici
  have hneg : ∀ᵐ ω ∂P, ∃ s, β s ω ≤ -1 := by
    filter_upwards [ae_unbounded_below hσ hW] with ω h
    obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := h (-1)
    cases b
    · exact ⟨s', hs'.le⟩
    · exact ⟨s, hs.le⟩
  have hsub : {ω | (Bp ω, Gp ω) ∈ E} ≤ᵐ[P] {ω | K ≤ cr (!b) (W (S ω) ω)} := by
    filter_upwards [hneg] with ω h hmem
    have h1 : β (S ω) ω = -1 := by
      have := hit_eq (f := Bp ω) (by simp [hBp, hβ, hW0]) h
      have e : hit (Bp ω) = S ω := (hS ω).symm
      rwa [e] at this
    have h2 : K + |ρ| ≤ γ (S ω) ω := by
      have e : hit (Bp ω) = S ω := (hS ω).symm
      have : K + |ρ| ≤ Gp ω (hit (Bp ω)) := hmem
      rwa [e] at this
    change K ≤ cr (!b) (W (S ω) ω)
    have h3 : γ (S ω) ω = cr (!b) (W (S ω) ω) + ρ := by
      have : cr b (W (S ω) ω) = -1 := h1
      simp only [hγ, this]
      ring
    linarith [le_abs_self ρ]
  refine lt_of_lt_of_le ?_ (measure_mono_ae hsub)
  have hprod : P.map (fun ω => (Bp ω, Gp ω)) = (P.map Bp).prod (P.map Gp) :=
    (indepFun_iff_map_prod_eq_prod_map_map hBm.aemeasurable hGm.aemeasurable).1 hind'
  have hP : P {ω | (Bp ω, Gp ω) ∈ E} = ((P.map Bp).prod (P.map Gp)) E := by
    rw [← hprod, Measure.map_apply (hBm.prodMk hGm) hEm]
    rfl
  have : IsProbabilityMeasure (P.map Bp) :=
    ⟨by rw [Measure.map_apply hBm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (P.map Gp) :=
    ⟨by rw [Measure.map_apply hGm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  rw [hP, Measure.prod_apply hEm]
  have hpos : ∀ᵐ f ∂P.map Bp, 0 < P.map Gp (Prod.mk f ⁻¹' E) := by
    have hfm : Measurable fun f => P.map Gp (Prod.mk f ⁻¹' E) := measurable_measure_prodMk_left hEm
    rw [ae_map_iff hBm.aemeasurable (measurableSet_lt measurable_const hfm)]
    filter_upwards [hneg] with ω h
    have ht : 0 < hit (Bp ω) := by
      refine pos_iff_ne_zero.2 fun h0 => ?_
      have := hit_eq (f := Bp ω) (by simp [hBp, hβ, hW0]) h
      rw [h0] at this
      simp [hBp, hβ, hW0] at this
    set t := hit (Bp ω) with htdef
    have e : P.map Gp (Prod.mk (Bp ω) ⁻¹' E) = (P.map (γ t)) (Ici (K + |ρ|)) := by
      rw [Measure.map_apply hGm (measurable_prodMk_left hEm), Measure.map_apply (hγm t) measurableSet_Ici]
      rfl
    have hlaw : HasGaussianLaw (γ t) P := hgauss.hasGaussianLaw_eval (Sum.inr t)
    have hvar : Var[γ t; P] = σ ^ 2 * (1 - ρ ^ 2) * t := by
      have hm : MemLp (γ t) 2 P := hlaw.memLp_two
      have h1 : cov[γ t, γ t; P] = cov[fun ω => cr (!b) (W t ω), γ t; P] - ρ * cov[β t, γ t; P] := by
        have h := covariance_sub_left (μ := P) (hL2 (!b) t) ((hL2 b t).const_mul ρ) hm
        refine h.trans ?_
        rw [covariance_const_mul_left]
      have h2 : cov[fun ω => cr (!b) (W t ω), γ t; P] = σ ^ 2 * (1 - ρ ^ 2) * t := by
        have h := covariance_sub_right (μ := P) (hL2 (!b) t) (hL2 (!b) t) ((hL2 b t).const_mul ρ)
        refine h.trans ?_
        rw [covariance_const_mul_right, cov_cr hW, cov_cr hW, hknn, hkn', min_self]
        ring
      rw [← covariance_self (hγm t).aemeasurable, h1, h2, hcov]
      ring
    have hv : (Var[γ t; P]).toNNReal ≠ 0 := by
      have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
      have h2 : (0 : ℝ) < t := by exact_mod_cast ht
      rw [Ne, Real.toNNReal_eq_zero, not_le, hvar]
      positivity
    rw [e, hlaw.map_eq_gaussianReal]
    refine pos_iff_ne_zero.2 fun h0 => ?_
    have := gaussianReal_absolutelyContinuous' (P[γ t]) hv h0
    rw [Real.volume_Ici] at this
    exact ENNReal.top_ne_zero this
  refine (lintegral_pos_iff_support (measurable_measure_prodMk_left hEm)).2 ?_
  have : (P.map Bp) (Function.support fun f => P.map Gp (Prod.mk f ⁻¹' E)) = 1 := by
    rw [← measure_univ (μ := P.map Bp)]
    refine measure_congr (eventuallyEq_univ.2 ?_)
    filter_upwards [hpos] with f hf
    exact hf.ne'
  rw [this]
  exact one_pos

/-- A fixed negative level is a.s. not taken, for a good version of the motion. -/
lemma level_null (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hW : IsPlanarBM σ ρ W P) (hW𝓕 : IsIncrFilt 𝓕 W P)
    (hWc : ∀ ω, Continuous fun t => W t ω) (hW0 : ∀ ω, W 0 ω = 0) (b : Bool) {x : ℝ} (hx : x < 0) :
    P (pathC W hWc ⁻¹' atLevel b x) = 0 := by
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓕.le t) le_rfl
  have hCm := measurable_pathC hWc hWm
  -- all negative levels have the same probability
  have scale : ∀ y : ℝ, y < 0 → P (pathC W hWc ⁻¹' atLevel b y) = P (pathC W hWc ⁻¹' atLevel b (-1)) := by
    intro y hy
    set c : ℝ≥0 := ⟨y ^ 2, sq_nonneg y⟩ with hc
    have hc0 : 0 < c := by
      rw [← NNReal.coe_pos]
      exact sq_pos_of_neg hy
    have hsq : Real.sqrt c = -y := by
      change Real.sqrt (y ^ 2) = -y
      rw [Real.sqrt_sq_eq_abs, abs_of_neg hy]
    obtain ⟨hm, -, hlaw⟩ := after_law hσ hρ hW hW𝓕 hWc 0 hc0.ne'
    have e : pathC (after W 0 c) (continuous_after hWc 0 c) ⁻¹' atLevel b (-1) = pathC W hWc ⁻¹' atLevel b y := by
      ext ω
      have hy' : 0 < (-y)⁻¹ := inv_pos.2 (neg_pos.2 hy)
      have hfun : (fun u => after W 0 c u ω) = fun u => (-y)⁻¹ • W (c * u) ω := by
        funext u
        simp only [after, zero_add, hW0, sub_zero, hsq]
      have hrec : ∀ u, u ∈ simMin (pathC (after W 0 c) (continuous_after hWc 0 c) ω) ↔
          c * u ∈ simMin (pathC W hWc ω) := fun u => by
        change u ∈ simMin (fun u => after W 0 c u ω) ↔ c * u ∈ simMin (fun t => W t ω)
        rw [hfun]
        exact MoT.Pf.S02_C7.simMin_scale (fun t => W t ω) hy' hc0 u
      have hval : ∀ u, cr b (pathC (after W 0 c) (continuous_after hWc 0 c) ω u) = -1 ↔
          cr b (pathC W hWc ω (c * u)) = y := fun u => by
        change cr b (after W 0 c u ω) = -1 ↔ cr b (W (c * u) ω) = y
        rw [show after W 0 c u ω = (-y)⁻¹ • W (c * u) ω from congrFun hfun u, map_smul, smul_eq_mul,
          inv_mul_eq_iff_eq_mul₀ (neg_ne_zero.2 hy.ne), mul_neg_one, neg_neg]
      constructor
      · rintro ⟨u, hu, h⟩
        exact ⟨c * u, (hrec u).1 hu, (hval u).1 h⟩
      · rintro ⟨u, hu, h⟩
        have e : c * (c⁻¹ * u) = u := by rw [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
        refine ⟨c⁻¹ * u, (hrec _).2 (by rw [e]; exact hu), (hval _).2 (by rw [e]; exact h)⟩
    rw [← e, ← Measure.map_apply hm (measurableSet_atLevel b _), hlaw, Measure.map_apply hCm (measurableSet_atLevel b _)]
  -- the first time the coordinate `b` is `-1`
  set S : Ω → ℝ≥0 := fun ω => sInf {t | cr b (W t ω) ≤ -1} with hSdef
  set path1 : Ω → C(ℝ≥0, ℝ) := fun ω => ⟨fun t => cr b (W t ω), (cr b).continuous.comp (hWc ω)⟩ with hpath1
  have hSh : ∀ ω, S ω = hit (path1 ω) := fun ω => rfl
  have hneg : ∀ᵐ ω ∂P, ∀ a : ℝ, ∃ s, cr b (W s ω) < a := by
    filter_upwards [ae_unbounded_below hσ hW] with ω h a
    obtain ⟨⟨s, hs⟩, ⟨s', hs'⟩⟩ := h a
    cases b
    · exact ⟨s', hs'⟩
    · exact ⟨s, hs⟩
  have hStop : IsStoppingTime 𝓕 fun ω => (S ω : WithTop ℝ≥0) := by
    intro t
    set N : Set Ω := {ω | ∀ s, -1 < cr b (W s ω)} with hN
    have hNm : MeasurableSet N := by
      have e : N = (path1 ⁻¹' {f | ∃ s, (f, s) ∈ {q : C(ℝ≥0, ℝ) × ℝ≥0 | q.1 q.2 ≤ -1}})ᶜ := by
        ext ω
        simp [hN, hpath1]
      rw [e]
      have h1 : Measurable path1 :=
        ContinuousMap.measurable_iff_eval.2 fun s => (cr b).continuous.measurable.comp (hWm s)
      exact (h1 (measurableSet_ex (isClosed_le continuous_eval continuous_const))).compl
    have hN0 : P N = 0 := by
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hneg] with ω h hω
      obtain ⟨s, hs⟩ := h (-1)
      exact absurd (hω s) (not_lt.2 hs.le)
    have e : {ω | (S ω : WithTop ℝ≥0) ≤ (t : WithTop ℝ≥0)} =
        stopC W hWc t ⁻¹' {f | ∃ s ∈ Icc 0 t, (f, s) ∈ {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | cr b (q.1 q.2) ≤ -1}} ∪ N := by
      ext ω
      have hst : ∀ s ∈ Icc (0 : ℝ≥0) t, stopC W hWc t ω s = W s ω := fun s hs => by
        change W (min s t) ω = W s ω
        rw [min_eq_left hs.2]
      simp only [mem_ofPred_eq, WithTop.coe_le_coe, mem_union, mem_preimage, hSh, hit_le_iff]
      refine or_congr (exists_congr fun s => and_congr_right fun hs => ?_) Iff.rfl
      rw [hst s hs]
      rfl
    rw [e]
    refine MeasurableSet.union ?_ (𝓕.mono zero_le _ (hW𝓕.null N hNm hN0))
    exact measurable_stopC hW𝓕 hWc t
      (isClosed_ex 0 t (isClosed_le (continuous_coord_eval b) continuous_const)).measurableSet
  obtain ⟨hW', -, hindS⟩ := isPlanarBM_restart hσ hρ hW hW𝓕 hWc S hStop
  set W' : ℝ≥0 → Ω → ℝ × ℝ := fun u ω => W (S ω + u) ω - W (S ω) ω with hWdef
  have hW'c : ∀ ω, Continuous fun t => W' t ω := fun ω =>
    ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hSm : Measurable S := by
    have h1 : Measurable path1 :=
      ContinuousMap.measurable_iff_eval.2 fun s => (cr b).continuous.measurable.comp (hWm s)
    exact measurable_hit.comp h1
  have hW'm : ∀ t, Measurable (W' t) := fun t => by
    have h : Measurable fun q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 => q.1 q.2 := continuous_eval.measurable
    have h1 : Measurable fun ω => W (S ω + t) ω := h.comp (hCm.prodMk (hSm.add_const t))
    have h2 : Measurable fun ω => W (S ω) ω := h.comp (hCm.prodMk hSm)
    exact h1.sub h2
  have hC'm := measurable_pathC hW'c hW'm
  have hlaw : P.map (pathC W' hW'c) = P.map (pathC W hWc) :=
    (identDistrib_pathC hW' hW hW'm hWm hW'c hWc).map_eq
  have hsame : ∀ {A : Set C(ℝ≥0, ℝ × ℝ)}, MeasurableSet A →
      P (pathC W' hW'c ⁻¹' A) = P (pathC W hWc ⁻¹' A) := fun hA => by
    rw [← Measure.map_apply hC'm hA, hlaw, Measure.map_apply hCm hA]
  set X : Ω → ℝ := fun ω => cr (!b) (W (S ω) ω) with hXdef
  have hXm : Measurable[hStop.measurableSpace] X := by
    have hprog : IsStronglyProgressive 𝓕 (fun t ω => cr (!b) (W t ω)) :=
      StronglyAdapted.isStronglyProgressive_of_continuous
        (fun t => ((cr (!b)).continuous.measurable.comp (hW𝓕.adapted t)).stronglyMeasurable)
        (fun ω => (cr (!b)).continuous.comp (hWc ω))
    exact measurable_stoppedValue hprog hStop
  -- a record at level `-2` is a deep record of the motion from `S`
  set D : Set Ω := pathC W hWc ⁻¹' atLevel b (-2) with hDdef
  have hD : ∀ ω ∈ D, pathC W' hW'c ω ∈ deepAt b (-1) (X ω) := by
    rintro ω ⟨t, ht, h2⟩
    have h2' : cr b (W t ω) = -2 := h2
    have hmem : t ∈ {t | cr b (W t ω) ≤ -1} := by
      change cr b (W t ω) ≤ -1
      rw [h2']
      norm_num
    have hSt : S ω ≤ t := csInf_le (OrderBot.bddBelow _) hmem
    have hS1 : cr b (W (S ω) ω) = -1 :=
      hit_eq (f := path1 ω) (by simp [hpath1, hW0]) ⟨t, hmem⟩
    have htu : S ω + (t - S ω) = t := add_tsub_cancel_of_le hSt
    have ht0 : (W t ω).1 ≤ 0 ∧ (W t ω).2 ≤ 0 := by
      have := ht 0 zero_le
      change (W t ω).1 ≤ (W 0 ω).1 ∧ (W t ω).2 ≤ (W 0 ω).2 at this
      rwa [hW0] at this
    have hval : W' (t - S ω) ω = W t ω - W (S ω) ω := by simp only [hWdef, htu]
    refine ⟨t - S ω, fun r hr => ?_, ?_, ?_⟩
    · have := ht (S ω + r) (htu ▸ add_le_add le_rfl hr)
      change (W t ω).1 ≤ (W (S ω + r) ω).1 ∧ (W t ω).2 ≤ (W (S ω + r) ω).2 at this
      change (W' (t - S ω) ω).1 ≤ (W' r ω).1 ∧ (W' (t - S ω) ω).2 ≤ (W' r ω).2
      rw [hval]
      exact ⟨sub_le_sub_right this.1 _, sub_le_sub_right this.2 _⟩
    · change cr b (W' (t - S ω) ω) = -1
      rw [hval, map_sub, h2', hS1]
      norm_num
    · change cr (!b) (W' (t - S ω) ω) ≤ -X ω
      rw [hval, map_sub]
      have : cr (!b) (W t ω) ≤ 0 := by
        cases b
        · exact ht0.1
        · exact ht0.2
      simp only [hXdef]
      linarith
  have key : ∀ K : ℝ, P (pathC W hWc ⁻¹' atLevel b (-1)) ≤ P (pathC W hWc ⁻¹' deepAt b (-1) K) := by
    intro K
    set U : Set Ω := pathC W' hW'c ⁻¹' atLevel b (-1) with hU
    have hDU : D ⊆ U := fun ω hω => by
      obtain ⟨u, hu, h1, -⟩ := hD ω hω
      exact ⟨u, hu, h1⟩
    have hDm : MeasurableSet D := hCm (measurableSet_atLevel b _)
    have h0 : P (U \ D) = 0 := by
      have e : P U = P D := by
        rw [hsame (measurableSet_atLevel b _), hDdef, scale (-2) (by norm_num)]
      rw [measure_diff hDU hDm.nullMeasurableSet (measure_ne_top _ _), e, tsub_self]
    set B : Set C(ℝ≥0, ℝ × ℝ) := atLevel b (-1) \ deepAt b (-1) K with hB
    have hBm : MeasurableSet B := (measurableSet_atLevel b _).diff (measurableSet_deepAt b _ _)
    set A : Set Ω := {ω | K ≤ X ω} with hA
    have hAm : MeasurableSet[hStop.measurableSpace] A := hXm measurableSet_Ici
    have hAB : P (A ∩ pathC W' hW'c ⁻¹' B) = P A * P (pathC W' hW'c ⁻¹' B) := by
      refine (Indep_iff _ _ _).1 hindS A _ hAm ?_
      set m' : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (u : ℝ≥0) => W' u ω) MeasurableSpace.pi
      have h : Measurable[m'] (pathC W' hW'c) := by
        refine (ContinuousMap.measurable_iff_eval).2 fun t => ?_
        have h1 : Measurable[m'] fun ω (u : ℝ≥0) => W' u ω := comap_measurable _
        exact (measurable_pi_apply t).comp h1
      exact h hBm
    have hsub : A ∩ pathC W' hW'c ⁻¹' B ⊆ U \ D := by
      rintro ω ⟨hK, h1, h2⟩
      refine ⟨h1, fun hω => h2 ?_⟩
      obtain ⟨u, hu, h3, h4⟩ := hD ω hω
      exact ⟨u, hu, h3, h4.trans (neg_le_neg hK)⟩
    have hApos : 0 < P A :=
      unbounded_at_hit hσ hρ hW hWm hWc hW0 b S (fun _ => rfl) K
    have hB0 : P (pathC W' hW'c ⁻¹' B) = 0 := by
      have := measure_mono_null hsub h0
      rw [hAB, mul_eq_zero] at this
      exact this.resolve_left hApos.ne'
    rw [hsame hBm] at hB0
    refine (measure_le_inter_add_diff P _ (pathC W hWc ⁻¹' deepAt b (-1) K)).trans ?_
    have e : pathC W hWc ⁻¹' atLevel b (-1) \ pathC W hWc ⁻¹' deepAt b (-1) K = pathC W hWc ⁻¹' B := by
      rw [hB, preimage_diff]
    rw [e, hB0, add_zero]
    exact measure_mono inter_subset_right
  -- the deep records disappear
  set E : ℕ → Set Ω := fun n => pathC W hWc ⁻¹' deepAt b (-1) n with hE
  have hanti : Antitone E := fun n m hnm ω ⟨u, hu, h1, h2⟩ =>
    ⟨u, hu, h1, h2.trans (neg_le_neg (Nat.cast_le.2 hnm))⟩
  have hinter : P (⋂ n, E n) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [hneg] with ω h hω
    obtain ⟨T, hT⟩ := h (-1)
    have hcont : Continuous fun t => cr (!b) (W t ω) := (cr (!b)).continuous.comp (hWc ω)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := T)).bddBelow_image hcont.continuousOn
    obtain ⟨n, hn⟩ := exists_nat_gt (-C)
    obtain ⟨u, hu, h1, h2⟩ := mem_iInter.1 hω n
    have huT : u ≤ T := by
      refine le_of_lt (lt_of_not_ge fun hTu => ?_)
      have := hu T hTu
      have h3 : cr b (W u ω) ≤ cr b (W T ω) := by
        cases b
        · exact this.2
        · exact this.1
      have h4 : cr b (W u ω) = -1 := h1
      linarith
    have h5 : C ≤ cr (!b) (W u ω) := hC ⟨u, ⟨zero_le, huT⟩, rfl⟩
    have h6 : cr (!b) (W u ω) ≤ -(n : ℝ) := h2
    linarith
  have hlim : Tendsto (fun n => P (E n)) atTop (𝓝 0) := by
    rw [← hinter]
    exact tendsto_measure_iInter_atTop (fun n => (hCm (measurableSet_deepAt b _ _)).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
  rw [scale x hx]
  exact le_antisymm (ge_of_tendsto' hlim fun n => key n) zero_le

/-! ## The theorems -/

variable {Z : ℝ≥0 → Ω → ℝ × ℝ}

/-- A version with continuous paths from zero, with its filtration. -/
lemma good (hZ : IsPlanarBM σ ρ Z P) :
    ∃ (W : ℝ≥0 → Ω → ℝ × ℝ) (𝓖 : Filtration ℝ≥0 mΩ), IsPlanarBM σ ρ W P ∧ IsIncrFilt 𝓖 W P ∧
      ∃ hWc : (∀ ω, Continuous fun t => W t ω), (∀ ω, W 0 ω = 0) ∧ (∀ t, Measurable (W t)) ∧
        ∀ᵐ ω ∂P, path Z ω = path W ω := by
  obtain ⟨W, hm, hc, h0, hae⟩ := exists_cont_version hZ
  have h' := isPlanarBM_congr hZ hae
  obtain ⟨𝓖, h𝓖⟩ := exists_filt h' hm
  refine ⟨W, 𝓖, h', h𝓖, hc, h0, hm, ?_⟩
  filter_upwards [hae] with ω h
  funext t
  exact (h t).symm

theorem levels_miss (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) {x : ℝ} (hx : x < 0) :
    ∀ᵐ ω ∂P, ∀ t ∈ simMin (path Z ω), (Z t ω).1 ≠ x ∧ (Z t ω).2 ≠ x := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨W, 𝓖, hW, hW𝓖, hWc, hW0, -, hae⟩ := good hZ
  have h : ∀ b, ∀ᵐ ω ∂P, pathC W hWc ω ∉ atLevel b x := fun b =>
    measure_eq_zero_iff_ae_notMem.1 (level_null hσ hρ' hW hW𝓖 hWc hW0 b hx)
  filter_upwards [hae, h true, h false] with ω e h1 h2 t ht
  have eZ : ∀ s, Z s ω = W s ω := fun s => congrFun e s
  rw [e] at ht
  rw [eZ]
  exact ⟨fun c => h1 ⟨t, ht, c⟩, fun c => h2 ⟨t, ht, c⟩⟩

theorem levels_null (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, volume ((fun t => (Z t ω).1) '' simMin (path Z ω)) = 0 ∧
      volume ((fun t => (Z t ω).2) '' simMin (path Z ω)) = 0 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨W, 𝓖, hW, hW𝓖, hWc, hW0, hWm, hae⟩ := good hZ
  have hCm := measurable_pathC hWc hWm
  have key : ∀ b, ∀ᵐ ω ∂P, volume ((fun t => cr b (W t ω)) '' simMin (path W ω)) = 0 := by
    intro b
    set M : Set (Ω × ℝ) := {p | p.2 ∈ Iio 0 ∧ pathC W hWc p.1 ∈ atLevel b p.2} with hM
    have hMm : MeasurableSet M := (hCm.prodMap measurable_id) (measurableSet_levels b)
    have h0 : (P.prod volume) M = 0 := by
      rw [Measure.prod_apply_symm hMm]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      by_cases hx : x < 0
      · refine measure_mono_null ?_ (level_null hσ hρ' hW hW𝓖 hWc hW0 b hx)
        exact fun ω h => h.2
      · have e : (fun ω => (ω, x)) ⁻¹' M = ∅ := eq_empty_of_forall_notMem fun ω h => hx h.1
        simp [e]
    filter_upwards [Measure.measure_ae_null_of_prod_null h0] with ω h
    refine measure_mono_null (t := Prod.mk ω ⁻¹' M ∪ {0}) ?_ (measure_union_null h (measure_singleton 0))
    rintro y ⟨t, ht, rfl⟩
    have h1 : cr b (W t ω) ≤ 0 := by
      have := ht 0 zero_le
      change (W t ω).1 ≤ (W 0 ω).1 ∧ (W t ω).2 ≤ (W 0 ω).2 at this
      rw [hW0] at this
      cases b
      · exact this.2
      · exact this.1
    rcases h1.lt_or_eq with h2 | h2
    · exact Or.inl ⟨h2, t, ht, rfl⟩
    · exact Or.inr h2
  filter_upwards [hae, key true, key false] with ω e h1 h2
  have eZ : ∀ s, Z s ω = W s ω := fun s => congrFun e s
  simp only [e, eZ]
  exact ⟨h1, h2⟩

theorem depths_miss {𝓖 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓖 Z P)
    (q : ℝ≥0) {Y : Ω → ℝ} (hY : Measurable[𝓖 q] Y) :
    ∀ᵐ ω ∂P, Y ω < 0 → ∀ t ∈ simMin (fun u => Z (q + u) ω - Z q ω),
      (Z (q + t) ω - Z q ω).1 ≠ Y ω ∧ (Z (q + t) ω - Z q ω).2 ≠ Y ω := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨W, hW, hW𝓕, hWc, hae⟩ := MoT.Pf.S02_C5.exists_good_version hZ h𝓕
  have hWm : ∀ t, Measurable (W t) := fun t => (hW𝓕.adapted t).mono (𝓖.le t) le_rfl
  have hStop : IsStoppingTime 𝓖 fun _ : Ω => (q : WithTop ℝ≥0) := isStoppingTime_const 𝓖 q
  obtain ⟨hW', -, hind⟩ := isPlanarBM_restart hσ hρ' hW hW𝓕 hWc (fun _ => q) hStop
  set W' : ℝ≥0 → Ω → ℝ × ℝ := fun u ω => W (q + u) ω - W q ω with hWdef
  have hW'c : ∀ ω, Continuous fun t => W' t ω := fun ω =>
    ((hWc ω).comp (continuous_const.add continuous_id)).sub continuous_const
  have hW'm : ∀ t, Measurable (W' t) := fun t => (hWm _).sub (hWm _)
  have hC'm := measurable_pathC hW'c hW'm
  have hYm : Measurable Y := hY.mono (𝓖.le q) le_rfl
  have hindY : IndepFun Y (pathC W' hW'c) P := by
    rw [IndepFun_iff_Indep]
    rw [IsStoppingTime.measurableSpace_const] at hind
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) hY.comap_le
    set m' : MeasurableSpace Ω := MeasurableSpace.comap (fun ω (u : ℝ≥0) => W' u ω) MeasurableSpace.pi
    have h : Measurable[m'] (pathC W' hW'c) := by
      refine (ContinuousMap.measurable_iff_eval).2 fun t => ?_
      have h1 : Measurable[m'] fun ω (u : ℝ≥0) => W' u ω := comap_measurable _
      exact (measurable_pi_apply t).comp h1
    exact h.comap_le
  have key : ∀ b, ∀ᵐ ω ∂P, ¬(Y ω < 0 ∧ pathC W' hW'c ω ∈ atLevel b (Y ω)) := by
    intro b
    obtain ⟨V, 𝓖, hV, hV𝓖, hVc, hV0, hVm, hVae⟩ := good hW'
    have hVW : ∀ᵐ ω ∂P, pathC W' hW'c ω = pathC V hVc ω := by
      filter_upwards [hVae] with ω h
      exact ContinuousMap.ext fun t => congrFun h t
    have hlaw : P.map (pathC W' hW'c) = P.map (pathC V hVc) := Measure.map_congr hVW
    set M : Set (ℝ × C(ℝ≥0, ℝ × ℝ)) := {p | p.1 ∈ Iio 0 ∧ p.2 ∈ atLevel b p.1} with hM
    have hMm : MeasurableSet M := measurable_swap (measurableSet_levels b)
    have h0 : P {ω | (Y ω, pathC W' hW'c ω) ∈ M} = 0 := by
      have : IsProbabilityMeasure (P.map Y) :=
        ⟨by rw [Measure.map_apply hYm MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have : IsProbabilityMeasure (P.map (pathC W' hW'c)) :=
        ⟨by rw [Measure.map_apply hC'm MeasurableSet.univ, preimage_univ, measure_univ]⟩
      have e : P {ω | (Y ω, pathC W' hW'c ω) ∈ M} = ((P.map Y).prod (P.map (pathC W' hW'c))) M := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map hYm.aemeasurable hC'm.aemeasurable).1 hindY,
          Measure.map_apply (hYm.prodMk hC'm) hMm]
        rfl
      rw [e, Measure.prod_apply hMm]
      refine lintegral_eq_zero_of_ae_eq_zero (ae_of_all _ fun x => ?_)
      by_cases hx : x < 0
      · refine measure_mono_null (t := atLevel b x) (fun f hf => hf.2) ?_
        rw [hlaw, Measure.map_apply (measurable_pathC hVc hVm) (measurableSet_atLevel b x)]
        exact level_null hσ hρ' hV hV𝓖 hVc hV0 b hx
      · have e' : Prod.mk x ⁻¹' M = ∅ := eq_empty_of_forall_notMem fun f hf => hx hf.1
        simp [e']
    exact measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [hae, key true, key false] with ω e h1 h2 hy t ht
  have eZ : ∀ s, Z s ω = W s ω := fun s => congrFun e s
  simp only [eZ] at ht ⊢
  exact ⟨fun c => h1 ⟨hy, t, ht, c⟩, fun c => h2 ⟨hy, t, ht, c⟩⟩

end MoT.Pf.S26_Tr5a
