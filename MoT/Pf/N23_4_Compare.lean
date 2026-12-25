import MoT.Pf.N23_4_Resample

/-! # Proposition 23.4 (b) and (g): rotation, conditional comparison, Borel inversion

Two curves drawn independently given `E` have the same code.  A quantity which the two share is therefore a function
of the code.  Applied to the curve turned so that its first non-zero value at a rational time is positive, this gives
the comparison and the inversion. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate
open IGBlueprint MoT.N23 MoT.Pf.N23_4_Resample

namespace MoT.Pf.N23_4_Compare

private instance : Countable Side :=
  Function.Injective.countable (f := fun s : Side => decide (s = .left)) (by intro a b; cases a <;> cases b <;> simp)

/-! ### The code determines the relation -/

lemma continuous_coord {A : Contour → ℝ → ℝ × ℝ} (hAc : ∀ c, Continuous (A c)) (i : Side) (c : Contour) :
    Continuous fun u => Sfc.coord i (A c u) := by
  cases i
  · exact continuous_fst.comp (hAc c)
  · exact continuous_snd.comp (hAc c)

lemma relOf_subset {A : Contour → ℝ → ℝ × ℝ} (hAc : ∀ c, Continuous (A c)) {i j : Side} {c c' : Contour}
    (h : ∀ x y : ℚ × ℚ, code A c (i, x, y) → code A c' (j, x, y)) : relOf A i c ⊆ relOf A j c' := by
  intro p hp
  have hz := continuous_coord hAc j c'
  have hcl : IsClosed (relOf A j c') := by
    have e : relOf A j c' = {q | gap (fun u => Sfc.coord j (A c' u)) q = 0} :=
      Set.ext fun q => mem_treeRel_iff hz q
    rw [e]
    exact isClosed_eq (continuous_gap hz) continuous_const
  rw [← hcl.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  have hε' : 0 < ε / 2 := by positivity
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (sub_lt_self p.1 hε')
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (lt_add_of_pos_right p.1 hε')
  obtain ⟨x, hx, hx'⟩ := exists_rat_btwn (sub_lt_self p.2 hε')
  obtain ⟨y, hy, hy'⟩ := exists_rat_btwn (lt_add_of_pos_right p.2 hε')
  obtain ⟨q, hq, h1, h2⟩ := h (a, b) (x, y) ⟨p, hp, ⟨ha'.le, hb.le⟩, ⟨hx'.le, hy.le⟩⟩
  refine ⟨q, hq, ?_⟩
  have d1 : dist p.1 q.1 < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h1.1, h1.2]
  have d2 : dist p.2 q.2 < ε := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [h2.1, h2.2]
  rw [Prod.dist_eq]
  exact max_lt d1 d2

lemma relOf_eq_of_code {A : Contour → ℝ → ℝ × ℝ} (hAc : ∀ c, Continuous (A c)) {c c' : Contour}
    (h : code A c = code A c') (i : Side) : relOf A i c = relOf A i c' :=
  (relOf_subset hAc fun x y hk => h ▸ hk).antisymm (relOf_subset hAc fun x y hk => h.symm ▸ hk)

lemma code_eq_of_relOf {A : Contour → ℝ → ℝ × ℝ} {c c' : Contour} (h : ∀ i, relOf A i c = relOf A i c') :
    code A c = code A c' := by
  funext k
  unfold code
  rw [h k.1]

/-! ### The two copies -/

section
variable {γ : ℝ} {A : Contour → ℝ → ℝ × ℝ} {Q : Measure (Contour × Contour)}

lemma condExp_nonneg_le (μ : Measure Contour) [IsProbabilityMeasure μ] (m : MeasurableSpace Contour)
    {S : Set Contour} (hS : @MeasurableSet Contour Contour.instMeasurableSpace S) :
    ∀ᵐ c ∂μ, 0 ≤ (μ[S.indicator (fun _ => (1 : ℝ)) | m]) c ∧ (μ[S.indicator (fun _ => (1 : ℝ)) | m]) c ≤ 1 := by
  have h0 : 0 ≤ᵐ[μ] μ[S.indicator (fun _ => (1 : ℝ)) | m] :=
    condExp_nonneg (ae_of_all _ fun c => indicator_nonneg (fun _ _ => zero_le_one) c)
  have h1 : ∀ᵐ c ∂μ, ‖(μ[S.indicator (fun _ => (1 : ℝ)) | m]) c‖ ≤ ((1 : ℝ≥0) : ℝ) := by
    refine ae_bdd_norm_condExp_of_ae_bdd_norm (ae_of_all _ fun c => ?_)
    by_cases hc : c ∈ S <;> simp [hc]
  filter_upwards [h0, h1] with c a b
  refine ⟨a, ?_⟩
  exact (le_abs_self _).trans (by simpa using b)

variable (hγ : γ ∈ Ioo 0 2) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c)) (hQ : IsResample γ A Q)
include hγ hAm hAc hQ

lemma map_fst_snd : Q.map Prod.fst = Sfc.curveLaw γ ∧ Q.map Prod.snd = Sfc.curveLaw γ := by
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hQp := hQ.prob
  have hle : MeasurableSpace.comap (code A) inferInstance ≤ (inferInstance : MeasurableSpace Contour) :=
    (measurable_code hAm hAc).comap_le
  have key : ∀ S : Set Contour, MeasurableSet S →
      ∫ c, ((Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance]) c
        ∂Sfc.curveLaw γ = (Sfc.curveLaw γ).real S := by
    intro S hS
    rw [integral_condExp hle, integral_indicator_const _ hS, smul_eq_mul, mul_one]
  have huniv : (Sfc.curveLaw γ)[(univ : Set Contour).indicator (fun _ => (1 : ℝ)) |
      MeasurableSpace.comap (code A) inferInstance] = fun _ => (1 : ℝ) := by
    rw [indicator_univ]
    exact condExp_const hle 1
  constructor
  · refine Measure.ext fun S hS => ?_
    rw [← measureReal_eq_measureReal_iff, map_measureReal_apply measurable_fst hS, ← prod_univ,
      hQ.indep S univ hS MeasurableSet.univ, huniv]
    simp only [mul_one]
    exact key S hS
  · refine Measure.ext fun S hS => ?_
    rw [← measureReal_eq_measureReal_iff, map_measureReal_apply measurable_snd hS, ← univ_prod,
      hQ.indep univ S MeasurableSet.univ hS, huniv]
    simp only [one_mul]
    exact key S hS

lemma ae_fst {P : Contour → Prop} (h : ∀ᵐ c ∂Sfc.curveLaw γ, P c) : ∀ᵐ p ∂Q, P p.1 := by
  rw [← (map_fst_snd hγ hAm hAc hQ).1] at h
  exact ae_of_ae_map measurable_fst.aemeasurable h

lemma ae_snd {P : Contour → Prop} (h : ∀ᵐ c ∂Sfc.curveLaw γ, P c) : ∀ᵐ p ∂Q, P p.2 := by
  rw [← (map_fst_snd hγ hAm hAc hQ).2] at h
  exact ae_of_ae_map measurable_snd.aemeasurable h

lemma ae_code_eq : ∀ᵐ p ∂Q, code A p.1 = code A p.2 := by
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hQp := hQ.prob
  have hc := measurable_code hAm hAc
  have hle : MeasurableSpace.comap (code A) inferInstance ≤ (inferInstance : MeasurableSpace Contour) := hc.comap_le
  have h1 : ∀ k, ∀ᵐ p ∂Q, code A p.1 k → code A p.2 k := by
    intro k
    set S : Set Contour := {c | code A c k} with hSdef
    have hSm : MeasurableSet[MeasurableSpace.comap (code A) inferInstance] S :=
      ⟨{f | f k}, measurableSet_setOf.2 (measurable_pi_apply k), rfl⟩
    have hS : MeasurableSet S := hle _ hSm
    have hind : ∀ T : Set Contour, MeasurableSet[MeasurableSpace.comap (code A) inferInstance] T →
        (Sfc.curveLaw γ)[T.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance] =
          T.indicator (fun _ => (1 : ℝ)) := fun T hT =>
      condExp_of_stronglyMeasurable hle (stronglyMeasurable_const.indicator hT)
        ((integrable_const 1).indicator (hle _ hT))
    have h0 : Q.real (S ×ˢ Sᶜ) = 0 := by
      rw [hQ.indep S Sᶜ hS hS.compl, hind S hSm, hind Sᶜ hSm.compl]
      refine integral_eq_zero_of_ae (ae_of_all _ fun c => ?_)
      by_cases h : c ∈ S <;> simp [h]
    have h2 : Q (S ×ˢ Sᶜ) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h0
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with p hp h
    by_contra hn
    exact hp ⟨h, hn⟩
  have h2 : ∀ k, ∀ᵐ p ∂Q, code A p.1 k ↔ code A p.2 k := by
    intro k
    -- the other direction follows since the two events have the same probability
    have hm := map_fst_snd hγ hAm hAc hQ
    have hk : MeasurableSet {c | code A c k} := measurableSet_setOf.2 ((measurable_pi_apply k).comp hc)
    have e1 : Q (Prod.fst ⁻¹' {c | code A c k}) = Sfc.curveLaw γ {c | code A c k} := by
      rw [← Measure.map_apply measurable_fst hk, hm.1]
    have e2 : Q (Prod.snd ⁻¹' {c | code A c k}) = Sfc.curveLaw γ {c | code A c k} := by
      rw [← Measure.map_apply measurable_snd hk, hm.2]
    have h3 : (Prod.fst ⁻¹' {c | code A c k} : Set (Contour × Contour)) =ᵐ[Q] Prod.snd ⁻¹' {c | code A c k} :=
      ae_eq_of_ae_subset_of_measure_ge (h1 k) (by rw [e1, e2])
        (measurable_fst hk).nullMeasurableSet (measure_ne_top _ _)
    exact h3.mono fun p hp => Iff.of_eq hp
  filter_upwards [ae_all_iff.2 h2] with p hp
  exact funext fun k => propext (hp k)

/-- A quantity which the two copies share is a function of the code. -/
lemma factor {β : Type*} [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β] (e : Contour → β)
    (he : Measurable e) (hpair : ∀ᵐ p ∂Q, e p.1 = e p.2) :
    ∃ F : (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop) → β, Measurable F ∧ ∀ᵐ c ∂Sfc.curveLaw γ, e c = F (code A c) := by
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hQp := hQ.prob
  have hc := measurable_code hAm hAc
  have hle : MeasurableSpace.comap (code A) inferInstance ≤ (inferInstance : MeasurableSpace Contour) := hc.comap_le
  have key : ∀ B : Set β, MeasurableSet B → ∃ T : Set (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop), MeasurableSet T ∧
      ∀ᵐ c ∂Sfc.curveLaw γ, e c ∈ B ↔ code A c ∈ T := by
    intro B hB
    set S := e ⁻¹' B with hSdef
    have hS : MeasurableSet S := he hB
    set f := (Sfc.curveLaw γ)[S.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance] with hf
    have hfm : StronglyMeasurable[MeasurableSpace.comap (code A) inferInstance] f := stronglyMeasurable_condExp
    have hint : Integrable (S.indicator fun _ => (1 : ℝ)) (Sfc.curveLaw γ) := (integrable_const 1).indicator hS
    have h01 : ∀ᵐ c ∂Sfc.curveLaw γ, 0 ≤ f c ∧ f c ≤ 1 := condExp_nonneg_le _ _ hS
    have h0 : Q.real (S ×ˢ Sᶜ) = 0 := by
      have h2 : Q (S ×ˢ Sᶜ) = 0 := by
        refine measure_eq_zero_iff_ae_notMem.2 (hpair.mono fun p hp h => h.2 ?_)
        show e p.2 ∈ B
        rw [← hp]
        exact h.1
      simp [Measure.real, h2]
    have hcompl : (Sfc.curveLaw γ)[Sᶜ.indicator (fun _ => (1 : ℝ)) | MeasurableSpace.comap (code A) inferInstance]
        =ᵐ[Sfc.curveLaw γ] fun c => 1 - f c := by
      have e1 : Sᶜ.indicator (fun _ => (1 : ℝ)) = (fun _ => (1 : ℝ)) - S.indicator fun _ => (1 : ℝ) :=
        Set.indicator_compl _ _
      rw [e1]
      refine (condExp_sub (integrable_const 1) hint _).trans ?_
      rw [condExp_const hle]
      exact Filter.EventuallyEq.rfl
    have hzero : ∫ c, f c * (1 - f c) ∂Sfc.curveLaw γ = 0 := by
      rw [← h0, hQ.indep S Sᶜ hS hS.compl]
      refine integral_congr_ae (hcompl.mono fun c h => ?_)
      simp only [← hf, h]
    have hnn : 0 ≤ᵐ[Sfc.curveLaw γ] fun c => f c * (1 - f c) :=
      h01.mono fun c h => mul_nonneg h.1 (sub_nonneg.2 h.2)
    have hfi : Integrable (fun c => f c * (1 - f c)) (Sfc.curveLaw γ) := by
      refine Integrable.of_bound ?_ 1 (h01.mono fun c h => ?_)
      · exact ((hfm.mono hle).mul (stronglyMeasurable_const.sub (hfm.mono hle))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (mul_nonneg h.1 (sub_nonneg.2 h.2))]
        exact mul_le_one₀ h.2 (sub_nonneg.2 h.2) (by linarith [h.1])
    have hz := (integral_eq_zero_iff_of_nonneg_ae hnn hfi).1 hzero
    set Z := f ⁻¹' {1} with hZ
    have hZm : MeasurableSet[MeasurableSpace.comap (code A) inferInstance] Z :=
      hfm.measurable (measurableSet_singleton 1)
    have hfZ : f =ᵐ[Sfc.curveLaw γ] Z.indicator fun _ => (1 : ℝ) := by
      filter_upwards [hz] with c h
      by_cases h1 : f c = 1
      · rw [indicator_of_mem (show c ∈ Z from h1), h1]
      · rw [indicator_of_notMem (show c ∉ Z from h1)]
        rcases mul_eq_zero.1 h with h2 | h2
        · exact h2
        · exact absurd (by linarith : f c = 1) h1
    have hA1 : (Sfc.curveLaw γ).real Z = (Sfc.curveLaw γ).real (Z ∩ S) := by
      have h := setIntegral_condExp hle hint hZm
      rw [← hf] at h
      have h1 : ∫ c in Z, f c ∂Sfc.curveLaw γ = ∫ _ in Z, (1 : ℝ) ∂Sfc.curveLaw γ :=
        setIntegral_congr_fun (hle _ hZm) fun c hc => hc
      rw [h1, setIntegral_const, smul_eq_mul, mul_one, setIntegral_indicator hS, setIntegral_const, smul_eq_mul,
        mul_one] at h
      exact h
    have hA2 : (Sfc.curveLaw γ).real Z = (Sfc.curveLaw γ).real S := by
      have h : ∫ c, f c ∂Sfc.curveLaw γ = ∫ c, S.indicator (fun _ => (1 : ℝ)) c ∂Sfc.curveLaw γ :=
        integral_condExp hle
      rw [integral_congr_ae hfZ, integral_indicator_const _ (hle _ hZm), integral_indicator_const _ hS, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one] at h
      exact h
    have hZS : Z =ᵐ[Sfc.curveLaw γ] S := by
      have m1 : (Sfc.curveLaw γ) (Z ∩ S) = (Sfc.curveLaw γ) Z :=
        (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 hA1.symm
      have m2 : (Sfc.curveLaw γ) (Z ∩ S) = (Sfc.curveLaw γ) S :=
        (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 (hA1.symm.trans hA2)
      have n := ((hle _ hZm).inter hS).nullMeasurableSet (μ := Sfc.curveLaw γ)
      have q1 : (Z ∩ S : Set Contour) =ᵐ[Sfc.curveLaw γ] Z :=
        ae_eq_of_subset_of_measure_ge inter_subset_left m1.ge n (measure_ne_top _ _)
      have q2 : (Z ∩ S : Set Contour) =ᵐ[Sfc.curveLaw γ] S :=
        ae_eq_of_subset_of_measure_ge inter_subset_right m2.ge n (measure_ne_top _ _)
      exact q1.symm.trans q2
    obtain ⟨T, hT, hTZ⟩ := hZm
    refine ⟨T, hT, ?_⟩
    filter_upwards [hZS] with c h
    have : (c ∈ Z) = (c ∈ S) := h
    rw [← hTZ] at this
    exact (Iff.of_eq this).symm
  set b := MeasurableSpace.mapNatBool β with hb
  have hbe : MeasurableEmbedding b :=
    (MeasurableSpace.measurable_mapNatBool β).measurableEmbedding (MeasurableSpace.injective_mapNatBool β)
  have hB : ∀ n, MeasurableSet {x | b x n = true} := fun n =>
    ((measurable_pi_apply n).comp hbe.measurable) (measurableSet_singleton true)
  choose T hT hTe using fun n => key _ (hB n)
  set Ψ : (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop) → ℕ → Bool := fun a n => decide (a ∈ T n) with hΨ
  have hΨm : Measurable Ψ := by
    refine Measurable.of_eval fun n => ?_
    refine measurable_to_countable' fun v => ?_
    cases v
    · have : (fun a => Ψ a n) ⁻¹' {false} = (T n)ᶜ := by
        ext a; simp [hΨ]
      rw [this]; exact (hT n).compl
    · have : (fun a => Ψ a n) ⁻¹' {true} = T n := by
        ext a; simp [hΨ]
      rw [this]; exact hT n
  obtain ⟨g, hg, hgb⟩ := hbe.exists_measurable_extend measurable_id fun _ => inferInstance
  refine ⟨g ∘ Ψ, hg.comp hΨm, ?_⟩
  filter_upwards [ae_all_iff.2 hTe] with c h
  have e1 : b (e c) = Ψ (code A c) := by
    funext n
    have h1 : (b (e c) n = true) ↔ code A c ∈ T n := h n
    show b (e c) n = decide (code A c ∈ T n)
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    exact h1
  show e c = g (Ψ (code A c))
  rw [← e1]
  exact (congrFun hgb (e c)).symm

end

/-! ### The curve turned to a normal position -/

/-- A sequence of all the rationals. -/
def rq (n : ℕ) : ℚ := (Denumerable.eqv ℚ).symm n

def Hit (c : Contour) (n : ℕ) : Prop := c.η (rq n) ≠ 0 ∨ ∀ m, c.η (rq m) = 0

lemma exists_hit (c : Contour) : ∃ n, Hit c n := by
  by_cases h : ∀ m, c.η (rq m) = 0
  · exact ⟨0, Or.inr h⟩
  · obtain ⟨m, hm⟩ := not_forall.1 h
    exact ⟨m, Or.inl hm⟩

/-- The first non-zero value at a rational time, and `0` if there is none. -/
def first (c : Contour) : ℂ := c.η (rq (Nat.find (exists_hit c)))

/-- The turn which makes that value positive. -/
def phase (c : Contour) : ℂ := if first c = 0 then 1 else conj (first c) / (‖first c‖ : ℂ)

/-- The turned curve at the rational times. -/
def normal (c : Contour) (q : ℚ) : ℂ := phase c * c.η q

lemma norm_phase (c : Contour) : ‖phase c‖ = 1 := by
  unfold phase
  split_ifs with h
  · simp
  · rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)]

lemma phase_ne (c : Contour) : phase c ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_phase]
  exact one_ne_zero

lemma measurable_eta (t : ℝ) : Measurable fun c : Contour => c.η t := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp h)

lemma measurable_phase : Measurable phase := by
  have hfind : Measurable fun c => Nat.find (exists_hit c) := by
    refine measurable_find _ fun k => ?_
    have e : {c : Contour | Hit c k} = {c | c.η (rq k) = 0}ᶜ ∪ ⋂ m, {c | c.η (rq m) = 0} := by
      ext c
      simp [Hit]
    rw [e]
    exact ((measurable_eta _) (measurableSet_singleton 0)).compl.union
      (MeasurableSet.iInter fun m => (measurable_eta _) (measurableSet_singleton 0))
  have hfirst : Measurable first := by
    have h2 : Measurable fun q : ℕ × Contour => q.2.η (rq q.1) :=
      measurable_from_prod_countable_right fun n => measurable_eta (rq n)
    exact h2.comp (hfind.prodMk measurable_id)
  refine Measurable.ite (hfirst (measurableSet_singleton 0)) measurable_const ?_
  exact ((Complex.continuous_conj.measurable.comp hfirst)).div
    (Complex.measurable_ofReal.comp (measurable_norm.comp hfirst))

lemma measurable_normal : Measurable normal :=
  Measurable.of_eval fun q => measurable_phase.mul (measurable_eta _)

lemma cis_ne (θ : ℝ) : cis θ ≠ 0 := Complex.exp_ne_zero _

lemma norm_cis (θ : ℝ) : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

lemma exists_cis {a : ℂ} (ha : ‖a‖ = 1) : ∃ θ : ℝ, cis θ = a := by
  refine ⟨a.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I a
  rw [ha, Complex.ofReal_one, one_mul] at h
  exact h

lemma normal_rotate (θ : ℝ) (c : Contour) : normal (Sfc.rotate θ c) = normal c := by
  have hz : ∀ t, (Sfc.rotate θ c).η t = 0 ↔ c.η t = 0 := fun t => by
    show cis θ * c.η t = 0 ↔ _
    rw [mul_eq_zero, or_iff_right (cis_ne θ)]
  have hfind : Nat.find (exists_hit (Sfc.rotate θ c)) = Nat.find (exists_hit c) := by
    refine Nat.find_congr' fun {n} => ?_
    unfold Hit
    simp only [ne_eq, hz]
  have hfirst : first (Sfc.rotate θ c) = cis θ * first c := by
    unfold first
    rw [hfind]
    rfl
  funext q
  show phase (Sfc.rotate θ c) * (cis θ * c.η q) = phase c * c.η q
  unfold phase
  rw [hfirst]
  by_cases h : first c = 0
  · -- every rational value vanishes
    have hall : ∀ m, c.η (rq m) = 0 := by
      rcases Nat.find_spec (exists_hit c) with h1 | h1
      · exact absurd h h1
      · exact h1
    have hq : c.η q = 0 := by
      have := hall ((Denumerable.eqv ℚ) q)
      rwa [rq, Equiv.symm_apply_apply] at this
    simp [hq]
  · rw [if_neg h, if_neg (mul_ne_zero (cis_ne θ) h), norm_mul, norm_cis, one_mul, map_mul]
    have hc : conj (cis θ) * cis θ = 1 := by
      rw [Complex.conj_mul', norm_cis]
      norm_num
    calc conj (cis θ) * conj (first c) / (‖first c‖ : ℂ) * (cis θ * c.η q)
        = (conj (cis θ) * cis θ) * (conj (first c) / (‖first c‖ : ℂ) * c.η q) := by ring
      _ = conj (first c) / (‖first c‖ : ℂ) * c.η q := by rw [hc, one_mul]

/-- Two continuous curves with the same normal position differ by a rotation. -/
lemma rotate_of_normal {c c' : Contour} (hc : Continuous c.η) (hc' : Continuous c'.η) (h : normal c = normal c') :
    ∃ θ : ℝ, c' = Sfc.rotate θ c := by
  have e : (fun t => phase c * c.η t) = fun t => phase c' * c'.η t :=
    Rat.denseRange_cast.equalizer (continuous_const.mul hc) (continuous_const.mul hc') (funext fun q => congrFun h q)
  obtain ⟨θ, hθ⟩ := exists_cis (a := phase c / phase c') (by rw [norm_div, norm_phase, norm_phase, div_one])
  refine ⟨θ, ?_⟩
  obtain ⟨η'⟩ := c'
  unfold Sfc.rotate
  congr 1
  funext t
  have h1 := congrFun e t
  have hne := phase_ne ⟨η'⟩
  rw [hθ, div_mul_eq_mul_div, eq_div_iff hne, mul_comm]
  exact h1.symm

/-! ### (g) Conditional comparison -/

/-- (g) Equal `E` gives equal curves up to rotation. -/
theorem n23_4_compare (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c))
    (_hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))
    (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q)
    (hrot : ∀ᵐ p ∂Q, ∃ θ : ℝ, p.2 = Sfc.rotate θ p.1) :
    ∃ S : Set Contour, (∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S) ∧ ∀ c ∈ S, ∀ c' ∈ S,
      (∀ i, relOf A i c = relOf A i c') → ∃ θ : ℝ, c' = Sfc.rotate θ c := by
  have hpair : ∀ᵐ p ∂Q, normal p.1 = normal p.2 := hrot.mono fun p ⟨θ, h⟩ => by rw [h, normal_rotate]
  obtain ⟨F, _, hF⟩ := factor hγ hAm hAc hQ normal measurable_normal hpair
  have hcont : ∀ᵐ c ∂Sfc.curveLaw γ, Continuous c.η := (Sfc.curveLaw_good hγ).mono fun c h => h.1.1.1
  refine ⟨{c | normal c = F (code A c) ∧ Continuous c.η}, hF.and hcont, fun c hc c' hc' h => ?_⟩
  exact rotate_of_normal hc.2 hc'.2 (by rw [hc.1, hc'.1, code_eq_of_relOf h])

/-! ### (g) Borel inversion -/

/-- The code of a pair of functions, read at rational times only. -/
def gapQ (z : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  |z p.1 - z p.2| + (z p.1 - ⨅ r : {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1}, z (p.1 + (r.1 : ℝ) * (p.2 - p.1)))

def codeQ (a : ℝ → ℝ × ℝ) : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun k =>
  ∀ n : ℕ, ∃ q : ℚ × ℚ, ((q.1 : ℝ) ∈ Icc (k.2.1.1 : ℝ) k.2.1.2 ∧ (q.2 : ℝ) ∈ Icc (k.2.2.1 : ℝ) k.2.2.2) ∧
    gapQ (fun u => Sfc.coord k.1 (a u)) ((q.1 : ℝ), (q.2 : ℝ)) < 1 / ((n : ℝ) + 1)

lemma gapQ_eq {z : ℝ → ℝ} (hz : Continuous z) (p : ℝ × ℝ) : gapQ z p = gap z p := by
  unfold gapQ gap
  congr 2
  set f := fun θ : ℝ => z (p.1 + θ * (p.2 - p.1)) with hf
  have hfc : Continuous f := hz.comp (continuous_const.add (continuous_id.mul continuous_const))
  have hbd : BddBelow (f '' Icc (0 : ℝ) 1) := (isCompact_Icc.image hfc).bddBelow
  have h0 : Nonempty {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1} := ⟨⟨0, by simp⟩⟩
  have hbd' : BddBelow (range fun r : {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1} => f r.1) :=
    hbd.mono (by rintro _ ⟨r, rfl⟩; exact mem_image_of_mem f r.2)
  show (⨅ r : {r : ℚ // (r : ℝ) ∈ Icc (0 : ℝ) 1}, f r.1) = sInf (f '' Icc (0 : ℝ) 1)
  refine le_antisymm (le_csInf ((nonempty_Icc.2 zero_le_one).image _) ?_)
    (le_ciInf fun r => csInf_le hbd (mem_image_of_mem f r.2))
  rintro _ ⟨θ, hθ, rfl⟩
  by_contra hc
  have hθ' : θ ∈ Icc ((0 : ℚ) : ℝ) ((1 : ℚ) : ℝ) := by simpa using hθ
  obtain ⟨r, hr, hr'⟩ := rat_near hθ' (isOpen_lt hfc continuous_const) (not_le.1 hc)
  have hr'' : (r : ℝ) ∈ Icc (0 : ℝ) 1 := by simpa using hr'
  exact absurd (ciInf_le hbd' ⟨r, hr''⟩) (not_le.2 hr)

lemma code_eq_codeQ {A : Contour → ℝ → ℝ × ℝ} (hAc : ∀ c, Continuous (A c)) (c : Contour) :
    code A c = codeQ (A c) := by
  funext k
  have hz := continuous_coord hAc k.1 c
  unfold code codeQ relOf
  simp only [gapQ_eq hz]
  exact propext (exists_box_iff hz _ _ _ _)

lemma measurable_codeQ : Measurable codeQ := by
  refine Measurable.of_eval fun k => measurableSet_setOf.1 ?_
  have hz : ∀ u, Measurable fun a : ℝ → ℝ × ℝ => Sfc.coord k.1 (a u) := fun u => by
    cases k.1
    · exact measurable_fst.comp (measurable_pi_apply u)
    · exact measurable_snd.comp (measurable_pi_apply u)
  have hg : ∀ s t : ℝ, Measurable fun a : ℝ → ℝ × ℝ => gapQ (fun u => Sfc.coord k.1 (a u)) (s, t) := fun s t => by
    refine (measurable_norm.comp ((hz s).sub (hz t))).add ((hz s).sub ?_)
    exact Measurable.iInf fun r => hz _
  have e : {a | codeQ a k} = ⋂ n : ℕ, ⋃ q : ℚ × ℚ,
      {a | ((q.1 : ℝ) ∈ Icc (k.2.1.1 : ℝ) k.2.1.2 ∧ (q.2 : ℝ) ∈ Icc (k.2.2.1 : ℝ) k.2.2.2) ∧
        gapQ (fun u => Sfc.coord k.1 (a u)) ((q.1 : ℝ), (q.2 : ℝ)) < 1 / ((n : ℝ) + 1)} := by
    ext a
    simp only [mem_iInter, mem_iUnion, mem_ofPred_eq]
    rfl
  rw [e]
  refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun q => ?_
  exact (MeasurableSet.const _).inter (measurableSet_lt (hg _ _) measurable_const)

/-- Uniform continuity on bounded sets of a function of a rational variable. -/
def Good (x : ℚ → ℂ) : Prop :=
  ∀ R n : ℕ, ∃ m : ℕ, ∀ p q : ℚ, |(p : ℝ)| ≤ R → |(q : ℝ)| ≤ R → |(p : ℝ) - q| < 1 / ((m : ℝ) + 1) →
    ‖x p - x q‖ ≤ 1 / ((n : ℝ) + 1)

lemma measurableSet_good : MeasurableSet {x | Good x} := by
  unfold Good
  simp only [ofPred_forall, ofPred_exists]
  refine MeasurableSet.iInter fun R => MeasurableSet.iInter fun n => MeasurableSet.iUnion fun m => ?_
  refine MeasurableSet.iInter fun p => MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ => ?_
  exact measurableSet_le ((measurable_pi_apply p).sub (measurable_pi_apply q)).norm measurable_const

/-- A sequence of rationals tending to a given time. -/
def rs (t : ℝ) (n : ℕ) : ℚ := (exists_rat_btwn (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).choose

lemma tendsto_rs (t : ℝ) : Tendsto (fun n => (rs t n : ℝ)) atTop (𝓝 t) := by
  have h : Tendsto (fun n : ℕ => t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => ?_) fun n => ?_
  · exact (exists_rat_btwn (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).choose_spec.1.le
  · exact (exists_rat_btwn (lt_add_of_pos_right t (Nat.one_div_pos_of_nat (α := ℝ) (n := n)))).choose_spec.2.le

/-- The continuous extension of a good function, and `0` for the others. -/
def ext (x : ℚ → ℂ) (t : ℝ) : ℂ := if Good x then limUnder atTop (fun n => x (rs t n)) else 0

/-- The values at two times which are close are close along the two sequences. -/
lemma good_close {x : ℚ → ℂ} (hx : Good x) (t : ℝ) (n : ℕ) : ∃ δ > 0, ∀ s, |s - t| < δ →
    ∀ᶠ p in atTop ×ˢ atTop, ‖x (rs s p.1) - x (rs t p.2)‖ ≤ 1 / ((n : ℝ) + 1) := by
  obtain ⟨R, hR⟩ := exists_nat_gt (|t| + 2)
  obtain ⟨m, hm⟩ := hx R n
  have hm' : (0 : ℝ) < 1 / ((m : ℝ) + 1) := Nat.one_div_pos_of_nat
  refine ⟨min 1 (1 / ((m : ℝ) + 1) / 2), lt_min one_pos (half_pos hm'), fun s hs => ?_⟩
  have hs1 : |s - t| < 1 := hs.trans_le (min_le_left _ _)
  have hs2 : |s - t| < 1 / ((m : ℝ) + 1) / 2 := hs.trans_le (min_le_right _ _)
  set ε := min 1 (1 / ((m : ℝ) + 1) / 4) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have h1 := (Metric.tendsto_nhds.1 (tendsto_rs s)) ε hε0
  have h2 := (Metric.tendsto_nhds.1 (tendsto_rs t)) ε hε0
  refine (h1.prod_mk h2).mono fun p hp => ?_
  have a1 : |(rs s p.1 : ℝ) - s| < ε := hp.1
  have a2 : |(rs t p.2 : ℝ) - t| < ε := hp.2
  have e1 : ε ≤ 1 := min_le_left _ _
  have e2 : ε ≤ 1 / ((m : ℝ) + 1) / 4 := min_le_right _ _
  rw [abs_lt] at a1 a2 hs1 hs2
  have ht1 := le_abs_self t
  have ht2 := neg_abs_le t
  refine hm _ _ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_le.2 ⟨by linarith, by linarith⟩) (abs_lt.2 ⟨?_, ?_⟩)
  · linarith
  · linarith

lemma good_tendsto {x : ℚ → ℂ} (hx : Good x) (t : ℝ) : Tendsto (fun n => x (rs t n)) atTop (𝓝 (ext x t)) := by
  have hc : CauchySeq fun n => x (rs t n) := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, h⟩ := good_close hx t n
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 (h t (by simpa using hδ))
    obtain ⟨N1, hN1⟩ := eventually_atTop.1 hpa
    obtain ⟨N2, hN2⟩ := eventually_atTop.1 hpb
    refine ⟨max N1 N2, fun i hi j hj => ?_⟩
    rw [dist_eq_norm]
    exact (hab (hN1 i (le_trans (le_max_left _ _) hi)) (hN2 j (le_trans (le_max_right _ _) hj))).trans_lt hn
  unfold ext
  rw [if_pos hx]
  exact hc.tendsto_limUnder

lemma continuous_ext (x : ℚ → ℂ) : Continuous (ext x) := by
  by_cases hx : Good x
  · refine Metric.continuous_iff.2 fun t ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    obtain ⟨δ, hδ, h⟩ := good_close hx t n
    refine ⟨δ, hδ, fun s hs => ?_⟩
    rw [dist_eq_norm]
    have hlim : Tendsto (fun p : ℕ × ℕ => ‖x (rs s p.1) - x (rs t p.2)‖) (atTop ×ˢ atTop)
        (𝓝 ‖ext x s - ext x t‖) :=
      (((good_tendsto hx s).comp tendsto_fst).sub ((good_tendsto hx t).comp tendsto_snd)).norm
    exact (le_of_tendsto hlim (h s (by rwa [Real.dist_eq] at hs))).trans_lt hn
  · have : ext x = fun _ => 0 := funext fun t => if_neg hx
    rw [this]
    exact continuous_const

lemma measurable_ext (t : ℝ) : Measurable fun x => ext x t := by
  refine measurable_of_tendsto_metrizable (f := fun n x => if Good x then x (rs t n) else 0)
    (fun n => Measurable.ite measurableSet_good (measurable_pi_apply _) measurable_const)
    (tendsto_pi_nhds.2 fun x => ?_)
  by_cases hx : Good x
  · simp only [if_pos hx]
    exact good_tendsto hx t
  · have : ext x t = 0 := if_neg hx
    simp only [if_neg hx, this]
    exact tendsto_const_nhds

lemma good_restrict {f : ℝ → ℂ} (hf : Continuous f) : Good fun q => f q := by
  intro R n
  have hu : UniformContinuousOn f (Icc (-(R : ℝ)) R) := isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff_le.1 hu (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun p q hp hq hpq => ?_⟩
  rw [← dist_eq_norm]
  exact h _ (abs_le.1 hp) _ (abs_le.1 hq) (by rw [Real.dist_eq]; exact (hpq.trans hm).le)

lemma ext_restrict {f : ℝ → ℂ} (hf : Continuous f) : ext (fun q => f q) = f := funext fun t =>
  tendsto_nhds_unique (good_tendsto (good_restrict hf) t) ((hf.tendsto t).comp (tendsto_rs t))

/-- The curve with the given values at rational times. -/
def curveOf (x : ℚ → ℂ) : Contour := ⟨ext x⟩


lemma measurable_contour {α : Type*} [MeasurableSpace α] (F : α → Contour)
    (h : ∀ t, Measurable fun a => (F a).η t)
    (hc : MeasurableSet {a | Continuous (F a).η}) : Measurable F := by
  refine measurable_comap_iff.2 ((Measurable.of_eval h).prodMk (measurable_to_countable' fun v => ?_))
  cases v
  · have : (fun a => decide (Continuous (F a).η)) ⁻¹' {false} = {a | Continuous (F a).η}ᶜ := by
      ext a; simp
    show MeasurableSet ((fun a => decide (Continuous (F a).η)) ⁻¹' {false})
    rw [this]; exact hc.compl
  · have : (fun a => decide (Continuous (F a).η)) ⁻¹' {true} = {a | Continuous (F a).η} := by
      ext a; simp
    show MeasurableSet ((fun a => decide (Continuous (F a).η)) ⁻¹' {true})
    rw [this]; exact hc

lemma measurable_curveOf : Measurable curveOf := by
  refine measurable_contour _ measurable_ext ?_
  have e : {x : ℚ → ℂ | Continuous (curveOf x).η} = univ := eq_univ_of_forall fun x => continuous_ext x
  rw [e]
  exact MeasurableSet.univ

/-- (g) Borel inversion. -/
theorem n23_4_inverse (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c))
    (S : Set Contour) (hS : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ S)
    (h : ∀ c ∈ S, ∀ c' ∈ S, (∀ i, relOf A i c = relOf A i c') → ∃ θ : ℝ, c' = Sfc.rotate θ c) :
    ∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧ ∀ᵐ c ∂Sfc.curveLaw γ, ∃ θ : ℝ, c = Sfc.rotate θ (G (A c)) := by
  obtain ⟨Q, hQ⟩ := exists_resample γ hγ A hAm hAc
  have hpair : ∀ᵐ p ∂Q, normal p.1 = normal p.2 := by
    filter_upwards [ae_fst hγ hAm hAc hQ hS, ae_snd hγ hAm hAc hQ hS, ae_code_eq hγ hAm hAc hQ] with p h1 h2 h3
    obtain ⟨θ, hθ⟩ := h p.1 h1 p.2 h2 (relOf_eq_of_code hAc h3)
    rw [hθ, normal_rotate]
  obtain ⟨F, hFm, hF⟩ := factor hγ hAm hAc hQ normal measurable_normal hpair
  refine ⟨fun a => curveOf (F (codeQ a)), measurable_curveOf.comp (hFm.comp measurable_codeQ), ?_⟩
  have hcont : ∀ᵐ c ∂Sfc.curveLaw γ, Continuous c.η := (Sfc.curveLaw_good hγ).mono fun c h => h.1.1.1
  filter_upwards [hF, hcont] with c h1 h2
  have e : curveOf (F (codeQ (A c))) = ⟨fun t => phase c * c.η t⟩ := by
    rw [← code_eq_codeQ hAc c, ← h1]
    unfold curveOf normal
    congr 1
    exact ext_restrict (f := fun t => phase c * c.η t) (continuous_const.mul h2)
  obtain ⟨θ, hθ⟩ := exists_cis (a := (phase c)⁻¹) (by rw [norm_inv, norm_phase, inv_one])
  refine ⟨θ, ?_⟩
  rw [e]
  unfold Sfc.rotate
  obtain ⟨η⟩ := c
  congr 1
  funext t
  show η t = cis θ * (phase ⟨η⟩ * η t)
  rw [hθ, inv_mul_cancel_left₀ (phase_ne _)]

/-! ### (g) A linear isometry between the two copies is a rotation -/

lemma measurableSet_continuous : MeasurableSet {c : Contour | Continuous c.η} := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h2 := (measurable_snd.comp h) (measurableSet_singleton true)
  have e : (Prod.snd ∘ fun c : Contour => (c.η, decide (Continuous c.η))) ⁻¹' {true} = {c | Continuous c.η} := by
    ext c; simp
  rwa [e] at h2

/-- The turn by `θ`, after the reflection if `b` is true. -/
def turn (b : Bool) (θ : ℝ) (c : Contour) : Contour := Sfc.rotate θ (if b then mirror c else c)

lemma continuous_turn (b : Bool) (θ : ℝ) (c : Contour) : Continuous (turn b θ c).η ↔ Continuous c.η := by
  have e : ∀ d : Contour, Continuous (Sfc.rotate θ d).η ↔ Continuous d.η := fun d => by
    refine ⟨fun h => ?_, fun h => continuous_const.mul h⟩
    have h2 := h.const_mul (cis θ)⁻¹
    exact h2.congr fun t => inv_mul_cancel_left₀ (cis_ne θ) _
  unfold turn
  rw [e]
  cases b
  · simp
  · simp only [if_true]
    refine ⟨fun h => ?_, fun h => Complex.continuous_conj.comp h⟩
    exact (Complex.continuous_conj.comp h).congr fun t => Complex.conj_conj _

lemma measurable_turn (b : Bool) : Measurable fun q : Contour × ℝ => turn b q.2 q.1 := by
  have h2 : ∀ t, Measurable fun q : Contour × ℝ => (turn b q.2 q.1).η t := fun t => by
    have hcis : Measurable fun q : Contour × ℝ => cis q.2 :=
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)).measurable.comp measurable_snd
    cases b
    · exact hcis.mul ((measurable_eta t).comp measurable_fst)
    · exact hcis.mul (Complex.continuous_conj.measurable.comp ((measurable_eta t).comp measurable_fst))
  refine measurable_contour _ h2 ?_
  have e : {q : Contour × ℝ | Continuous (turn b q.2 q.1).η} = Prod.fst ⁻¹' {c | Continuous c.η} :=
    Set.ext fun q => continuous_turn b q.2 q.1
  rw [e]
  exact measurable_fst measurableSet_continuous

def flip (a : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop) : Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop := fun k => a (other k.1, k.2)

/-- (g) A linear isometry carrying one copy to the other is a rotation.  The first hypothesis is the statement of the
equivariance of the two relations under rotation and reflection. -/
theorem rotation_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A)
    (hAc : ∀ c, Continuous (A c))
    (heq : ∀ θ : ℝ, ((Sfc.curveLaw γ).map (Sfc.rotate θ) = Sfc.curveLaw γ ∧
        ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate θ c) = relOf A i c) ∧
      ((Sfc.curveLaw γ).map (fun c => Sfc.rotate θ (mirror c)) = Sfc.curveLaw γ ∧
        ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, relOf A i (Sfc.rotate θ (mirror c)) = relOf A (other i) c))
    (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q)
    (hLR : ∀ᵐ c ∂Sfc.curveLaw γ, relOf A .left c ≠ relOf A .right c) :
    ∀ᵐ p ∂Q, ∀ L : ℂ →L[ℝ] ℂ, (∀ t, L (p.1.η t) = p.2.η t) → (∀ z, ‖L z‖ = ‖z‖) →
      ∃ θ : ℝ, p.2 = Sfc.rotate θ p.1 := by
  have hμ : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hc := measurable_code hAm hAc
  have hflip : Measurable flip := Measurable.of_eval fun k => measurable_pi_apply _
  have gen : ∀ (b : Bool) (v : Contour → (Side × (ℚ × ℚ) × (ℚ × ℚ) → Prop)), Measurable v →
      (∀ θ, ∀ᵐ c ∂Sfc.curveLaw γ, code A (turn b θ c) = v c) →
      ∀ᵐ c ∂Sfc.curveLaw γ, ∀ᵐ θ ∂(volume : Measure ℝ), code A (turn b θ c) = v c := by
    intro b v hv h
    have hm : MeasurableSet {q : Contour × ℝ | code A (turn b q.2 q.1) = v q.1} :=
      measurableSet_eq_fun (hc.comp (measurable_turn b)) (hv.comp measurable_fst)
    exact (Measure.ae_ae_comm (μ := Sfc.curveLaw γ) (ν := (volume : Measure ℝ))
      (p := fun c θ => code A (turn b θ c) = v c) hm).2 (ae_of_all _ h)
  have g0 := gen false (code A) hc fun θ => (heq θ).1.2.mono fun c h => code_eq_of_relOf h
  have g1 := gen true (fun c => flip (code A c)) (hflip.comp hc) fun θ => (heq θ).2.2.mono fun c h => by
    funext k
    show (∃ p ∈ relOf A k.1 (Sfc.rotate θ (mirror c)), _) = (∃ p ∈ relOf A (other k.1) c, _)
    rw [h k.1]
  have g := g0.and g1
  filter_upwards [ae_fst hγ hAm hAc hQ g, ae_snd hγ hAm hAc hQ g, ae_code_eq hγ hAm hAc hQ,
    ae_fst hγ hAm hAc hQ hLR] with p h1 h2 hcode hne L hL hnorm
  let li : ℂ →ₗᵢ[ℝ] ℂ := ⟨L.toLinearMap, hnorm⟩
  obtain ⟨a, ha | ha⟩ := linear_isometry_complex (li.toLinearIsometryEquiv rfl)
  all_goals obtain ⟨θ, hθ⟩ := exists_cis (a := (a : ℂ)) (Circle.norm_coe a)
  · refine ⟨θ, ?_⟩
    have e : ∀ t, p.2.η t = cis θ * p.1.η t := fun t => by
      have := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f (p.1.η t)) ha
      change L (p.1.η t) = (a : ℂ) * p.1.η t at this
      rw [hθ, ← this, hL]
    exact congrArg Contour.mk (funext e)
  · exfalso
    have e : ∀ t, p.2.η t = cis θ * conj (p.1.η t) := fun t => by
      have := congrArg (fun f : ℂ ≃ₗᵢ[ℝ] ℂ => f (p.1.η t)) ha
      change L (p.1.η t) = (a : ℂ) * conj (p.1.η t) at this
      rw [hθ, ← this, hL]
    have ecomp : ∀ φ, turn false φ p.2 = turn true (φ + θ) p.1 := fun φ => by
      show (⟨fun t => cis φ * p.2.η t⟩ : Contour) = ⟨fun t => cis (φ + θ) * conj (p.1.η t)⟩
      congr 1
      funext t
      have hadd : cis (φ + θ) = cis φ * cis θ := by
        unfold cis
        rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [e t, hadd, mul_assoc]
    have h3 : ∀ᵐ φ ∂(volume : Measure ℝ), code A (turn true (φ + θ) p.1) = flip (code A p.1) :=
      (measurePreserving_add_right (volume : Measure ℝ) θ).quasiMeasurePreserving.ae h1.2
    obtain ⟨φ, hφ1, hφ2⟩ := (h2.1.and h3).exists
    have key : code A p.1 = flip (code A p.1) := by
      rw [ecomp, hφ2, ← hcode] at hφ1
      exact hφ1.symm
    refine hne (Subset.antisymm ?_ ?_)
    · exact relOf_subset hAc fun x y hk => by
        have := congrFun key (.left, x, y)
        exact this.mp hk
    · exact relOf_subset hAc fun x y hk => by
        have := congrFun key (.right, x, y)
        exact this.mp hk

end MoT.Pf.N23_4_Compare
