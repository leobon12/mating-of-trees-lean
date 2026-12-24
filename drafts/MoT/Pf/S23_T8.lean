/- The record of an interval is a function of the increments of the pair on it.

The normalized curve is a function of the records of a partition and of the exterior. Given the
exterior and the increments the records of the cells are independent, so the Efron-Stein inequality
bounds the conditional variance of the integral of a bump over a past set by the expected sum of the
cubes of the diameters of the cells, which tends to zero. Hence the normalized curve, and with it the
record of an interval, is a function of the exterior and the increments; independence then removes
the exterior. -/
import MoT.Pf.S23_T5b
import MoT.Pf.S23_T6
import MoT.Pf.S23_T7
import MoT.Pf.S23_T8a

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open MoT.Sec23 MoT.Anc
open MoT.Pf.S23_T8a
open scoped ENNReal Pointwise

namespace MoT.Pf.S23_T8

/-! ### Two facts of probability -/

/-- Drawing one factor of a product again does not change the law. -/
theorem map_update {κ : Type*} [Fintype κ] [DecidableEq κ] {S : κ → Type*}
    [∀ i, MeasurableSpace (S i)] (μ : ∀ i, Measure (S i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : κ) : ((Measure.pi μ).prod (μ i)).map (fun p => Function.update p.1 i p.2) =
      Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have hm : Measurable fun p : (∀ j, S j) × S i => Function.update p.1 i p.2 :=
    measurable_update'
  have e : (fun p : (∀ j, S j) × S i => Function.update p.1 i p.2) ⁻¹' univ.pi s =
      (univ.pi (Function.update s i univ)) ×ˢ s i := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs), e, Measure.prod_prod, Measure.pi_pi]
  have e1 : ∀ j, μ j (Function.update s i univ j) =
      Function.update (fun j => μ j (s j)) i 1 j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  rw [Finset.prod_congr rfl fun j _ => e1 j, Finset.prod_update_of_mem (Finset.mem_univ i), one_mul,
    mul_comm, Finset.sdiff_singleton_eq_erase,
    Finset.mul_prod_erase _ (fun j => μ j (s j)) (Finset.mem_univ i)]

/-- Almost every value of `R` is taken at a sample with a property which holds almost surely. -/
theorem ae_exists_good {Ω β : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
    [MeasurableSpace β] (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → β) (hR : Measurable R)
    (hdiag : MeasurableSet {p : β × Ω | R p.2 = p.1}) (G : Ω → Prop) (hG : ∀ᵐ ω ∂P, G ω) :
    ∀ᵐ r ∂P.map R, ∃ ω, R ω = r ∧ G ω := by
  obtain ⟨S, hSG, hSm, hS⟩ : ∃ S : Set Ω, S ⊆ {ω | G ω} ∧ MeasurableSet S ∧ ∀ᵐ ω ∂P, ω ∈ S := by
    refine ⟨(toMeasurable P {ω | ¬G ω})ᶜ, fun ω hω => ?_, (measurableSet_toMeasurable _ _).compl,
      ?_⟩
    · exact not_not.1 fun h => hω (subset_toMeasurable P _ h)
    · refine measure_eq_zero_iff_ae_notMem.1 ?_
      rw [measure_toMeasurable]
      exact ae_iff.1 hG
  set κ := condDistrib id R P with hκ
  have hdis : (P.map R) ⊗ₘ κ = P.map (fun ω => (R ω, ω)) :=
    compProd_map_condDistrib hR.aemeasurable aemeasurable_id
  have h1 : ∀ᵐ r ∂P.map R, ∀ᵐ ω ∂κ r, R ω = r ∧ ω ∈ S := by
    refine Measure.ae_ae_of_ae_compProd (p := fun p : β × Ω => R p.2 = p.1 ∧ p.2 ∈ S) ?_
    rw [hdis]
    refine (ae_map_iff (hR.prodMk measurable_id).aemeasurable
      (hdiag.inter (hSm.preimage measurable_snd))).2 ?_
    filter_upwards [hS] with ω hω
    exact ⟨rfl, hω⟩
  filter_upwards [h1] with r hr
  obtain ⟨ω, h⟩ := hr.exists
  exact ⟨ω, h.1, hSG h.2⟩

/-! ### The values -/

abbrev Rec (ι : Type*) := ι × ι × ι → OnePoint ℂ

/-- The records and increments of the exterior intervals, past and future. -/
abbrev Ext (ι : Type*) := (ℕ → Rec ι × C(ℝ, ℝ × ℝ)) × (ℕ → Rec ι × C(ℝ, ℝ × ℝ))

instance {ι : Type*} [Countable ι] : StandardBorelSpace (Rec ι) := StandardBorelSpace.pi_countable

instance {ι : Type*} [Countable ι] : StandardBorelSpace (ℕ → Rec ι × C(ℝ, ℝ × ℝ)) :=
  StandardBorelSpace.pi_countable

instance {ι : Type*} [Countable ι] (n : ℕ) : StandardBorelSpace (Fin n → Rec ι) :=
  StandardBorelSpace.pi_countable

section

variable {Ω ι : Type*} (q : ι → ℝ) (e : ℕ → ℝ) (η : Ω → ℝ → ℂ) (Z : Ω → C(ℝ, ℝ × ℝ)) (T : ℝ)

/-- What is known before the records of the cells: the exterior and the increments on `[-T, T]`. -/
def known (ω : Ω) : Ext ι × C(ℝ, ℝ × ℝ) :=
  ((fun m : ℕ => xRec q (-T - (m + 1)) (-T) (η ω) (Z ω),
    fun m : ℕ => xRec q T (T + (m + 1)) (η ω) (Z ω)), incr (-T) T (Z ω))

/-- The properties of a sample which are used, for the partition `t`. -/
structure Good (Fib : C(ℝ, ℝ × ℝ) → Set (ℝ × ℝ)) {n : ℕ} (t : Fin (n + 1) → ℝ) (ω : Ω) : Prop where
  zero : Z ω 0 = 0
  filling : Filling (η ω)
  onto : Function.Surjective (η ω)
  simply : ∀ a b, ∀ x ∈ interior (η ω '' Icc a b),
    IsSimplyConnected (connectedComponentIn (interior (η ω '' Icc a b)) x)
  fib : ∀ s s', η ω s = η ω s' ↔ (s, s') ∈ Fib (Z ω)
  rem : ∀ i, LocRemHomeo {η ω (t i)}ᶜ (η ω '' Iic (t i) ∩ η ω '' Ici (t i))

end

/-- The image of an interval of positive length has two points. -/
theorem nontrivial_image {γ : ℝ → ℂ} (h : Filling γ) {u v : ℝ} (huv : u < v) :
    (γ '' Icc u v).Nontrivial := by
  have hne : (γ '' Icc u v).Nonempty := (nonempty_Icc.2 huv.le).image γ
  rw [h.solid u v huv] at hne
  obtain ⟨z, hz⟩ := closure_nonempty_iff.1 hne
  exact ((infinite_of_mem_nhds z (isOpen_interior.mem_nhds hz)).mono interior_subset).nontrivial

/-- The normalization: the curve normalized by the hull of `η [-T, T]` has diameter at most `4`
and stays within `2` of zero on `[-T, T]`. -/
theorem normalized_bound {e : ℕ → ℝ} (he : DenseRange e) {T : ℝ} {η : ℝ → ℂ}
    (hc : Continuous η) (hs : Function.Surjective η) (hn : (η '' Icc (-T) T).Nontrivial) :
    (normPair e T η).1 ≠ 0 ∧
      (∀ u v, -T ≤ u → v ≤ T → Metric.diam (normCurve e T η '' Icc u v) ≤ 4) ∧
      (∀ s ∈ Icc (-T) T, ‖normCurve e T η s‖ ≤ 2) ∧
      ∀ u v, Metric.diam (normCurve e T η '' Icc u v) =
        Metric.diam (η '' Icc u v) / capacity e T η := by
  obtain ⟨F, hF, -⟩ := MoT.Pf.S23_T5a.exists_data he hc hs hn (Homeomorph.refl ℂ) (η' := η)
    (fun _ => rfl) differentiableOn_id
  have hne : (Icc (-T) T).Nonempty := hn.nonempty.of_image
  have hAc : IsCompact (η '' Icc (-T) T) := isCompact_Icc.image hc
  have hAconn : IsConnected (η '' Icc (-T) T) :=
    (isConnected_Icc (nonempty_Icc.1 hne)).image _ hc.continuousOn
  obtain ⟨ha, hd, hi, him, hb⟩ := hF
  obtain ⟨-, h4, h2⟩ := MoT.Pf.S22_G1.exterior_cap_diam hAc hAconn hn hd hi him hb
  set A := (normPair e T η).1 with hA
  set B := (normPair e T η).2 with hB
  have hA0 : 0 < ‖A‖ := norm_pos_iff.2 ha
  have hdist : ∀ s s', dist (normCurve e T η s) (normCurve e T η s') = dist (η s) (η s') / ‖A‖ := by
    intro s s'
    rw [dist_eq_norm, dist_eq_norm, ← norm_div]
    congr 1
    simp only [normCurve, ← hA, ← hB]
    ring
  refine ⟨ha, fun u v hu hv => ?_, fun s hs' => ?_, fun u v => ?_⟩
  · refine diam_le_of_forall_dist_le (by norm_num) ?_
    rintro _ ⟨s, hs', rfl⟩ _ ⟨s', hs'', rfl⟩
    rw [hdist, div_le_iff₀ hA0]
    have hsub := Icc_subset_Icc hu hv
    exact (dist_le_diam_of_mem hAc.isBounded (mem_image_of_mem η (hsub hs'))
      (mem_image_of_mem η (hsub hs''))).trans h4
  · have := h2 _ (mem_image_of_mem η hs')
    rw [normCurve, ← hA, ← hB, norm_div, div_le_iff₀ hA0, norm_sub_rev]
    exact this
  · have e1 : normCurve e T η '' Icc u v = A⁻¹ • ((fun z => z + -B) '' (η '' Icc u v)) := by
      rw [← image_smul, image_image, image_image]
      refine image_congr fun s _ => ?_
      simp only [normCurve, ← hA, ← hB, smul_eq_mul, div_eq_inv_mul, sub_eq_add_neg]
    have e2 : Metric.diam ((fun z => z + -B) '' (η '' Icc u v)) = Metric.diam (η '' Icc u v) :=
      (IsometryEquiv.addRight (-B)).diam_image _
    rw [e1, diam_smul₀, e2, norm_inv, capacity, ← hA, inv_mul_eq_div]

section

variable {Ω ι : Type*} {q : ι → ℝ} {e : ℕ → ℝ} {η : Ω → ℝ → ℂ} {Z : Ω → C(ℝ, ℝ × ℝ)} {T : ℝ}
  {Fib : C(ℝ, ℝ × ℝ) → Set (ℝ × ℝ)} {n : ℕ} {t : Fin (n + 1) → ℝ}

/-- Two samples with the same exterior, increments and records except in one cell: the integrals
of a bump over their normalized past sets differ by the cube of the diameter of that cell. -/
theorem cost (hq : DenseRange q) (he : DenseRange e) (hc : ∀ ω, Continuous (η ω))
    (ht : StrictMono t) (ht0 : t 0 = -T) (ht1 : t (Fin.last n) = T) (k : ℕ × ℕ) (s : ℝ) {C : ℝ}
    (hC : ∀ (E : Set ℂ) (z₀ : ℂ) (r : ℝ) (V : ℂ ≃ₜ ℂ), E ⊆ closedBall z₀ r → ‖z₀‖ ≤ 4 →
      0 < r → r ≤ 4 → DifferentiableOn ℂ V Eᶜ →
      (∃ R K : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z * (V z - z)‖ ≤ K) → ∀ S : Set ℂ, MeasurableSet S →
      ((∫ z in V '' S, bump k z) - ∫ z in S, bump k z) ^ 2 ≤ C * r ^ 3)
    {ω ω' : Ω} (g : Good η Z Fib t ω) (g' : Good η Z Fib t ω')
    (hK : known q η Z T ω = known q η Z T ω') (i : Fin n)
    (hX : ∀ j, j ≠ i → intervalRec q (t j.castSucc) (t j.succ) (η ω) =
      intervalRec q (t j.castSucc) (t j.succ) (η ω')) :
    (pastInt k s (normCurve e T (η ω)) - pastInt k s (normCurve e T (η ω'))) ^ 2 ≤
        C * Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) ^ 3 := by
  have hmem : ∀ j : Fin (n + 1), t j ∈ Icc (-T) T := fun j =>
    ⟨ht0 ▸ ht.monotone (Fin.zero_le _), ht1 ▸ ht.monotone (Fin.le_last _)⟩
  have hcell : ∀ j : Fin n, t j.castSucc < t j.succ := fun j => ht Fin.castSucc_lt_succ
  have hTT : -T < T := (hmem i.castSucc).1.trans_lt ((hcell i).trans_le (hmem i.succ).2)
  have hn : (η ω '' Icc (-T) T).Nontrivial := nontrivial_image g.filling hTT
  have hn' : (η ω' '' Icc (-T) T).Nontrivial := nontrivial_image g'.filling hTT
  -- the two pairs are equal
  have hZ : Z ω = Z ω' := by
    refine MoT.Pf.S23_T5b.eq_of_incr t ht _ _ g.zero g'.zero (fun j => ?_) (fun m => ?_)
      (fun m => ?_)
    · have h : incr (-T) T (Z ω) = incr (-T) T (Z ω') := congrArg Prod.snd hK
      rw [← incr_incr (hmem j.castSucc).1 (hcell j).le (hmem j.succ).2 (Z ω), h,
        incr_incr (hmem j.castSucc).1 (hcell j).le (hmem j.succ).2]
    · rw [ht0]
      exact congrArg Prod.snd (congrFun (congrArg (fun p => p.1.1) hK) m)
    · rw [ht1]
      exact congrArg Prod.snd (congrFun (congrArg (fun p => p.1.2) hK) m)
  obtain ⟨U, hU, hUd⟩ := MoT.Pf.S23_T4.t23_4 q hq (η ω) (η ω') (hc ω) (hc ω') g.filling.proper
    g'.filling.proper g.onto g'.onto (fun s s' => by rw [g.fib, g'.fib, hZ]) g.simply t ht g.rem
  have hd : DifferentiableOn ℂ U (η ω '' Icc (t i.castSucc) (t i.succ))ᶜ := by
    refine (hUd False False {i} (fun _ => ?_) (fun _ => ?_) (fun j hj => ?_)).mono
      fun z hz => ⟨False.elim, False.elim, fun j hj => ?_⟩
    · rw [ht0]
      exact funext fun m => congrArg Prod.fst (congrFun (congrArg (fun p => p.1.1) hK) m)
    · rw [ht1]
      exact funext fun m => congrArg Prod.fst (congrFun (congrArg (fun p => p.1.2) hK) m)
    · exact hX j hj
    · rw [mem_singleton_iff] at hj
      exact hj ▸ hz
  obtain ⟨V, hV, hVd, M, hM⟩ := MoT.Pf.S23_T5a.t23_5a_cell e he T (η ω) (η ω') (hc ω) g.onto hn
    U hU (t i.castSucc) (t i.succ) (hmem _).1 (hmem _).2 hd
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 hM
  obtain ⟨hA, h4, h2, -⟩ := normalized_bound he (hc ω) g.onto hn
  set N := normCurve e T (η ω) with hN
  have hNc : Continuous N := ((hc ω).sub continuous_const).div_const _
  set I := Icc (t i.castSucc) (t i.succ) with hI
  have hbd : Bornology.IsBounded (N '' I) := (isCompact_Icc.image hNc).isBounded
  have hnt : (N '' I).Nontrivial := by
    obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := nontrivial_image g.filling (hcell i)
    refine ⟨N a, mem_image_of_mem _ ha, N b, mem_image_of_mem _ hb, fun h => hab ?_⟩
    simp only [hN, normCurve] at h
    exact sub_left_injective (mul_right_cancel₀ (inv_ne_zero hA)
      (by simpa only [div_eq_mul_inv] using h))
  have hpast : MeasurableSet (N '' Iic s) :=
    (measurableSet_past s).preimage (measurable_prodMk_left (x := (⟨N, hNc⟩ : C(ℝ, ℂ))))
  have hVN : V '' (N '' Iic s) = normCurve e T (η ω') '' Iic s := by
    rw [image_image]
    exact image_congr fun u _ => hV u
  have h := hC (N '' I) (N (t i.castSucc)) (Metric.diam (N '' I)) V
    (fun z hz => dist_le_diam_of_mem hbd hz (mem_image_of_mem _ (left_mem_Icc.2 (hcell i).le)))
    ((h2 _ (hmem _)).trans (by norm_num)) (diam_pos hnt hbd)
    (h4 _ _ (hmem _).1 (hmem _).2) hVd ⟨R, M, fun z hz => hR hz⟩ _ hpast
  rw [hVN] at h
  rw [sub_sq_comm]
  exact h

end

/-! ### One partition -/

section

variable {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Countable ι]
  (P : Measure Ω) [IsProbabilityMeasure P] {q : ι → ℝ} {e : ℕ → ℝ} {η : Ω → ℝ → ℂ}
  {Z : Ω → C(ℝ, ℝ × ℝ)} {T : ℝ} {Fib : C(ℝ, ℝ × ℝ) → Set (ℝ × ℝ)}

omit [StandardBorelSpace Ω] in
theorem measurable_known (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (hZ : Measurable Z) : Measurable (known q η Z T) := by
  have hx := MoT.Pf.S23_T3.measurable_xRec q η hm hc Z hZ
  exact ((measurable_pi_iff.2 fun _ => hx _ _).prodMk (measurable_pi_iff.2 fun _ => hx _ _)).prodMk
    ((MoT.Pf.S23_T3.measurable_incr _ _).comp hZ)

/-- The expected conditional variance of the integral of a bump over a normalized past set, given
the exterior and the increments, is at most the expected sum of the cubes of the cells. -/
theorem variance_le (hq : DenseRange q) (he : DenseRange e)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω)) (hZ : Measurable Z)
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => xRec q (A m).1 (A m).2 (η ω) (Z ω))
        (fun ω m => xRec q (B m).1 (B m).2 (η ω) (Z ω)) P)
    {n : ℕ} {t : Fin (n + 1) → ℝ} (ht : StrictMono t) (ht0 : t 0 = -T) (ht1 : t (Fin.last n) = T)
    (hTT : -T < T) (hg : ∀ᵐ ω ∂P, Good η Z Fib t ω) (k : ℕ × ℕ) (s : ℝ) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (E : Set ℂ) (z₀ : ℂ) (r : ℝ) (V : ℂ ≃ₜ ℂ), E ⊆ closedBall z₀ r → ‖z₀‖ ≤ 4 →
      0 < r → r ≤ 4 → DifferentiableOn ℂ V Eᶜ →
      (∃ R K : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖z * (V z - z)‖ ≤ K) → ∀ S : Set ℂ, MeasurableSet S →
      ((∫ z in V '' S, bump k z) - ∫ z in S, bump k z) ^ 2 ≤ C * r ^ 3) :
    ∫ ω, condVar (MeasurableSpace.comap (known q η Z T) inferInstance)
        (fun ω => pastInt k s (normCurve e T (η ω))) P ω ∂P ≤
      C * ∫ ω, ∑ i : Fin n, (Metric.diam (η ω '' Icc (t i.castSucc) (t i.succ)) /
        capacity e T (η ω)) ^ 3 ∂P := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  have hfill : ∀ᵐ ω ∂P, Good η Z Fib t ω ∧ (normPair e T (η ω)).1 ≠ 0 ∧
      (∀ i : Fin n, Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) ≤ 4) ∧
      ∀ i : Fin n, Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) =
        Metric.diam (η ω '' Icc (t i.castSucc) (t i.succ)) / capacity e T (η ω) := by
    filter_upwards [hg] with ω g
    obtain ⟨hA, h4, -, hd⟩ := normalized_bound he (hc ω) g.onto (nontrivial_image g.filling hTT)
    exact ⟨g, hA, fun i => h4 _ _ (ht0 ▸ ht.monotone (Fin.zero_le _))
      (ht1 ▸ ht.monotone (Fin.le_last _)), fun i => hd _ _⟩
  set G := known q η Z T with hGdef
  have hG : Measurable G := measurable_known hm hc hZ
  set X : Fin n → Ω → Rec ι := fun i ω => intervalRec q (t i.castSucc) (t i.succ) (η ω) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i => MoT.Pf.S23_T1.t23_1_rec q _ _ η hm hc
  have hb : ∀ i : Fin n, Measurable fun ω => incr (t i.castSucc) (t i.succ) (Z ω) :=
    fun i => (MoT.Pf.S23_T3.measurable_incr _ _).comp hZ
  have hproj : ∀ i : Fin n, Measurable fun y : Ext ι × C(ℝ, ℝ × ℝ) =>
      incr (t i.castSucc) (t i.succ) y.2 :=
    fun i => (MoT.Pf.S23_T3.measurable_incr _ _).comp measurable_snd
  have hinc : ∀ (i : Fin n) ω, incr (t i.castSucc) (t i.succ) (G ω).2 =
      incr (t i.castSucc) (t i.succ) (Z ω) := fun i ω =>
    incr_incr (ht0 ▸ ht.monotone (Fin.zero_le _)) (ht.monotone Fin.castSucc_lt_succ.le)
      (ht1 ▸ ht.monotone (Fin.le_last _)) _
  set κ : Fin n → Kernel (Ext ι × C(ℝ, ℝ × ℝ)) (Rec ι) := fun i =>
    (condDistrib (X i) (fun ω => incr (t i.castSucc) (t i.succ) (Z ω)) P).comap _ (hproj i)
    with hκ
  have hκM : ∀ i, IsMarkovKernel (κ i) := fun i => by
    simp only [hκ]
    exact Kernel.IsMarkovKernel.comap _ (hproj i)
  set K := MoT.Pf.S23_T7.piKernel κ with hKdef
  have hK : ∀ y, K y = Measure.pi fun i => κ i y := fun _ => rfl
  set R : Ω → (Ext ι × C(ℝ, ℝ × ℝ)) × (Fin n → Rec ι) := fun ω => (G ω, fun i => X i ω)
    with hRdef
  have hR : Measurable R := hG.prodMk (measurable_pi_iff.2 hXm)
  set ρ := P.map G with hρ
  have : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hG.aemeasurable).2 inferInstance
  have hlaw : P.map R = ρ ⊗ₘ K := by
    have : IsProbabilityMeasure (P.map R) := (Measure.isProbabilityMeasure_map_iff hR.aemeasurable).2 inferInstance
    refine Measure.ext_prod fun {S B} hS hB => ?_
    have key : ∀ μ : Measure ((Ext ι × C(ℝ, ℝ × ℝ)) × (Fin n → Rec ι)),
        ((μ.restrict (S ×ˢ univ)).map Prod.snd) B = μ (S ×ˢ B) := fun μ => by
      rw [Measure.map_apply measurable_snd hB, Measure.restrict_apply (measurable_snd hB)]
      congr 1
      ext p
      simp [and_comm]
    have hbox : ∀ U : Fin n → Set (Rec ι), (∀ i, MeasurableSet (U i)) →
        ((P.map R).restrict (S ×ˢ univ)).map Prod.snd (univ.pi U) =
          ((ρ ⊗ₘ K).restrict (S ×ˢ univ)).map Prod.snd (univ.pi U) := by
      intro U hU
      have key' : ∀ μ : Measure ((Ext ι × C(ℝ, ℝ × ℝ)) × (Fin n → Rec ι)),
          ((μ.restrict (S ×ˢ univ)).map Prod.snd) (univ.pi U) = μ (S ×ˢ univ.pi U) := fun μ => by
        rw [Measure.map_apply measurable_snd (MeasurableSet.univ_pi hU),
          Measure.restrict_apply (measurable_snd (MeasurableSet.univ_pi hU))]
        congr 1
        ext p
        simp [and_comm]
      rw [key', key', Measure.map_apply hR (hS.prod (MeasurableSet.univ_pi hU)),
        Measure.compProd_apply_prod hS (MeasurableSet.univ_pi hU)]
      have h := MoT.Pf.S23_T3.t23_3_cond P q η hm hc Z hZ hI1 t ht _ rfl S hS U hU
      rw [ht0, ht1] at h
      have eR : R ⁻¹' (S ×ˢ univ.pi U) = G ⁻¹' S ∩ {ω | ∀ i,
          intervalRec q (t i.castSucc) (t i.succ) (η ω) ∈ U i} := by
        ext ω
        simp only [hRdef, mem_preimage, mem_prod, mem_univ_pi, mem_inter_iff, mem_ofPred_eq, hXdef]
      rw [eR]
      refine h.trans ?_
      have hf : Measurable fun y => K y (univ.pi U) :=
        Kernel.measurable_coe _ (MeasurableSet.univ_pi hU)
      rw [hρ, setLIntegral_map hS hf hG]
      refine lintegral_congr fun ω => ?_
      rw [hK, Measure.pi_pi]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [hκ, Kernel.comap_apply, hinc]
      rfl
    have : (((P.map R).restrict (S ×ˢ univ)).map Prod.snd) =
        ((ρ ⊗ₘ K).restrict (S ×ˢ univ)).map Prod.snd := by
      have : IsFiniteMeasure (((P.map R).restrict (S ×ˢ univ)).map Prod.snd) :=
        Measure.isFiniteMeasure_map _ _
      refine ext_of_generate_finite _ generateFrom_pi.symm isPiSystem_pi ?_ ?_
      · rintro _ ⟨U, hU, rfl⟩
        exact hbox U fun i => hU i (mem_univ i)
      · have h := hbox (fun _ => univ) fun _ => .univ
        rwa [pi_univ] at h
    rw [← key, ← key, this]
  obtain ⟨Φ, hΦm, hΦ⟩ := MoT.Pf.S23_T5b.t23_5b P q hq e he T η hm hc Z hZ
    (hg.mono fun _ g => g.zero) (hg.mono fun _ g => g.filling.proper) (hg.mono fun _ g => g.onto)
    (hg.mono fun _ g => g.simply) (hg.mono fun _ g => nontrivial_image g.filling hTT) Fib
    (hg.mono fun _ g => g.fib) t ht ht0 ht1 (fun i => hg.mono fun _ g => g.rem i)
  set Ψ : (Ext ι × C(ℝ, ℝ × ℝ)) × (Fin n → Rec ι) → C(ℝ, ℂ) := fun r =>
    Φ (fun i => (r.2 i, incr (t i.castSucc) (t i.succ) r.1.2), r.1.1.1, r.1.1.2) with hΨdef
  have hΨm : Measurable Ψ := by
    refine hΦm.comp (Measurable.prodMk (measurable_pi_iff.2 fun i => ?_)
      ((measurable_fst.comp measurable_fst).fst.prodMk
        (measurable_fst.comp measurable_fst).snd))
    exact ((measurable_pi_apply i).comp measurable_snd).prodMk ((hproj i).comp measurable_fst)
  have hΨ : ∀ᵐ ω ∂P, ⇑(Ψ (R ω)) = normCurve e T (η ω) := by
    filter_upwards [hΦ] with ω h
    rw [ht0, ht1] at h
    have ecell : (fun i => ((R ω).2 i, incr (t i.castSucc) (t i.succ) (R ω).1.2)) =
        fun i => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω) :=
      funext fun i => Prod.ext rfl (hinc i ω)
    simp only [hΨdef, ecell]
    exact h
  have hgood := ae_exists_good P R hR (measurableSet_eq_fun (hR.comp measurable_snd)
    measurable_fst) _ (hfill.and hΨ)
  rw [hlaw] at hgood
  set w : Ext ι × C(ℝ, ℝ × ℝ) → (Fin n → Rec ι) → ℝ := fun y x => pastInt k s (Ψ (y, x))
    with hwdef
  have hw : Measurable (Function.uncurry w) := (measurable_pastInt k s).comp hΨm
  have h7 := MoT.Pf.S23_T7.T7_efronStein P G hG X hXm κ K hK hlaw w hw _
    fun y x => abs_pastInt_le k s (Ψ (y, x))
  have hW : (fun ω => w (G ω) fun i => X i ω) =ᵐ[P]
      fun ω => pastInt k s (normCurve e T (η ω)) := by
    filter_upwards [hΨ] with ω h
    exact congrArg (pastInt k s) h
  rw [integral_congr_ae (condVar_congr_ae hW)] at h7
  refine h7.trans ?_
  set d : Fin n → (Ext ι × C(ℝ, ℝ × ℝ)) × (Fin n → Rec ι) → ℝ := fun i r =>
    C * min (Metric.diam (Ψ r '' Icc (t i.castSucc) (t i.succ))) 4 ^ 3 with hd
  have hdm : ∀ i, Measurable (d i) := fun i =>
    ((((measurable_diam _ _).comp hΨm).min measurable_const).pow_const 3).const_mul C
  have hdb : ∀ i r, ‖d i r‖ ≤ C * 4 ^ 3 := fun i r => by
    have h0 : 0 ≤ min (Metric.diam (Ψ r '' Icc (t i.castSucc) (t i.succ))) 4 :=
      le_min diam_nonneg (by norm_num)
    rw [hd, Real.norm_of_nonneg (mul_nonneg hC0 (pow_nonneg h0 _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 (min_le_right _ _) _) hC0
  have hdi : ∀ i (μ : Measure ((Ext ι × C(ℝ, ℝ × ℝ)) × (Fin n → Rec ι))) [IsFiniteMeasure μ],
      Integrable (d i) μ := fun i μ _ =>
    Integrable.of_bound (hdm i).aestronglyMeasurable _ (ae_of_all _ (hdb i))
  have hstep : ∀ i, ∫ y, ∫ x, ∫ z, (w y x - w y (Function.update x i z)) ^ 2 ∂κ i y ∂K y ∂ρ ≤
      ∫ ω, C * (Metric.diam (η ω '' Icc (t i.castSucc) (t i.succ)) / capacity e T (η ω)) ^ 3 ∂P := by
    intro i
    have h1 := Measure.ae_ae_of_ae_compProd hgood
    have hpt : ∀ᵐ y ∂ρ, ∀ᵐ x ∂K y,
        ∫ z, (w y x - w y (Function.update x i z)) ^ 2 ∂κ i y ≤ d i (y, x) := by
      filter_upwards [h1] with y hy
      have h2 : ∀ᵐ p ∂(K y).prod (κ i y), ∃ ω, R ω = (y, Function.update p.1 i p.2) ∧
          (Good η Z Fib t ω ∧ (normPair e T (η ω)).1 ≠ 0 ∧
            (∀ i : Fin n, Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) ≤ 4) ∧
            ∀ i : Fin n, Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) =
              Metric.diam (η ω '' Icc (t i.castSucc) (t i.succ)) / capacity e T (η ω)) ∧
          ⇑(Ψ (R ω)) = normCurve e T (η ω) := by
        have hmu : Measurable fun p : (Fin n → Rec ι) × Rec ι => Function.update p.1 i p.2 :=
          measurable_update'
        have hmap : ((K y).prod (κ i y)).map (fun p => Function.update p.1 i p.2) = K y := by
          rw [hK]
          exact map_update (fun j => κ j y) i
        have key : ∀ p : (Fin n → Rec ι) → Prop, (∀ᵐ x ∂K y, p x) →
            ∀ᵐ z ∂(K y).prod (κ i y), p (Function.update z.1 i z.2) := fun p hp =>
          ae_of_ae_map hmu.aemeasurable (by rw [hmap]; exact hp)
        exact key _ hy
      filter_upwards [hy, Measure.ae_ae_of_ae_prod h2] with x hx hz
      obtain ⟨ω, hω, ⟨g, -, h4, -⟩, hΨω⟩ := hx
      have hval : ⇑(Ψ (y, x)) = normCurve e T (η ω) := hω ▸ hΨω
      have hd4 : d i (y, x) =
          C * Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) ^ 3 := by
        simp only [hd, hval, min_eq_left (h4 i)]
      have hbound : ∀ᵐ z ∂κ i y, (w y x - w y (Function.update x i z)) ^ 2 ≤ d i (y, x) := by
        filter_upwards [hz] with z hz'
        obtain ⟨ω', hω', ⟨g', -⟩, hΨω'⟩ := hz'
        have hval' : ⇑(Ψ (y, Function.update x i z)) = normCurve e T (η ω') := hω' ▸ hΨω'
        have hG1 : G ω = y := congrArg Prod.fst hω
        have hG2 : G ω' = y := congrArg Prod.fst hω'
        rw [hd4]
        simp only [hwdef, hval, hval']
        refine cost hq he hc ht ht0 ht1 k s hC g g' (hG1.trans hG2.symm) i fun j hj => ?_
        have a1 : X j ω = x j := congrFun (congrArg Prod.snd hω) j
        have a2 : X j ω' = Function.update x i z j := congrFun (congrArg Prod.snd hω') j
        rw [Function.update_of_ne hj] at a2
        exact a1.trans a2.symm
      refine (integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) (integrable_const _)
        hbound).trans ?_
      rw [integral_const, probReal_univ, one_smul]
    have hx : ∀ᵐ y ∂ρ, ∫ x, ∫ z, (w y x - w y (Function.update x i z)) ^ 2 ∂κ i y ∂K y ≤
        ∫ x, d i (y, x) ∂K y := by
      filter_upwards [hpt] with y hy
      exact integral_mono_of_nonneg
        (ae_of_all _ fun _ => integral_nonneg fun _ => sq_nonneg _)
        (Integrable.of_bound ((hdm i).comp measurable_prodMk_left).aestronglyMeasurable _
          (ae_of_all _ fun x => hdb i (y, x))) hy
    have hint : Integrable (fun y => ∫ x, d i (y, x) ∂K y) ρ := by
      refine Integrable.of_bound
        ((hdm i).stronglyMeasurable.integral_kernel_prod_right').aestronglyMeasurable (C * 4 ^ 3)
        (ae_of_all _ fun y => ?_)
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ fun x => hdb i (y, x))).trans_eq ?_
      rw [probReal_univ, mul_one]
    refine (integral_mono_of_nonneg
      (ae_of_all _ fun _ => integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _)
      hint hx).trans_eq ?_
    rw [← Measure.integral_compProd (hdi i _), ← hlaw,
      integral_map hR.aemeasurable (hdm i).aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [hfill, hΨ] with ω h hΨω
    simp only [hd, hΨω]
    rw [min_eq_left (h.2.2.1 i), h.2.2.2 i]
  refine (Finset.sum_le_sum fun i _ => hstep i).trans_eq ?_
  have hint : ∀ i : Fin n, Integrable (fun ω =>
      (Metric.diam (η ω '' Icc (t i.castSucc) (t i.succ)) / capacity e T (η ω)) ^ 3) P := by
    intro i
    have hcont : ∀ ω, Continuous (normCurve e T (η ω)) := fun ω =>
      ((hc ω).sub continuous_const).div_const _
    have hN := MoT.Pf.S23_T1.measurable_path (fun ω => normCurve e T (η ω))
      (MoT.Pf.S23_T1.t23_1_norm e T η hm hc).2.2 hcont
    have hdN := ((measurable_diam (t i.castSucc) (t i.succ)).comp hN).pow_const 3
    have he' : (fun ω => Metric.diam (normCurve e T (η ω) '' Icc (t i.castSucc) (t i.succ)) ^ 3)
        =ᵐ[P] fun ω => (Metric.diam (η ω '' Icc (t i.castSucc) (t i.succ)) /
          capacity e T (η ω)) ^ 3 := by
      filter_upwards [hfill] with ω h
      rw [h.2.2.2 i]
    refine Integrable.of_bound (hdN.aestronglyMeasurable.congr he') (4 ^ 3) ?_
    filter_upwards [hfill] with ω h
    rw [← h.2.2.2 i, Real.norm_of_nonneg (pow_nonneg diam_nonneg _)]
    exact pow_le_pow_left₀ diam_nonneg (h.2.2.1 i) _
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

end

/-! ### The statement -/

theorem t23_8 {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : ι → ℝ) (hq : DenseRange q)
    (e : ℕ → ℝ) (he : DenseRange e) (η : Ω → ℝ → ℂ)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : Measurable Z) (h0 : ∀ᵐ ω ∂P, Z ω 0 = 0)
    (hp : ∀ᵐ ω ∂P, Tendsto (η ω) (cocompact ℝ) (cocompact ℂ))
    (hs : ∀ᵐ ω ∂P, Function.Surjective (η ω))
    (hsol : ∀ᵐ ω ∂P, ∀ u v, u < v → η ω '' Icc u v = closure (interior (η ω '' Icc u v)))
    (hcut : ∀ᵐ ω ∂P, ∀ u v, u < v → volume (η ω '' Iic u ∩ η ω '' Ici v) = 0)
    (hsc : ∀ᵐ ω ∂P, ∀ u v, ∀ x ∈ interior (η ω '' Icc u v),
      IsSimplyConnected (connectedComponentIn (interior (η ω '' Icc u v)) x))
    (Fib : C(ℝ, ℝ × ℝ) → Set (ℝ × ℝ))
    (hF : ∀ᵐ ω ∂P, ∀ s s', η ω s = η ω s' ↔ (s, s') ∈ Fib (Z ω))
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => xRec q (A m).1 (A m).2 (η ω) (Z ω))
        (fun ω m => xRec q (B m).1 (B m).2 (η ω) (Z ω)) P)
    (hrem : ∀ t : ℝ, ∀ᵐ ω ∂P, LocRemHomeo {η ω t}ᶜ (η ω '' Iic t ∩ η ω '' Ici t))
    (hC4 : ∀ T : ℝ, 0 < T → ∀ (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ),
      (∀ n, Monotone (t n)) → (∀ n, t n 0 = -T) → (∀ n, t n (Fin.last (N n)) = T) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) →
      let S : ℕ → Ω → ℝ := fun n ω => ∑ i : Fin (N n),
        (Metric.diam (η ω '' Icc (t n i.castSucc) (t n i.succ)) / capacity e T (η ω)) ^ 3
      (∀ n, AEMeasurable (S n) P) ∧ Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (S n ω) ∂P) atTop (𝓝 0))
    (a b : ℝ) (hab : a < b) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ι × ι × ι → OnePoint ℂ),
      Measurable Φ ∧ ∀ᵐ ω ∂P, intervalRec q a b (η ω) = Φ (incr a b (Z ω)) := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set T : ℝ := max |a| |b| + 1 with hTdef
  have haT : -T < a := by
    have h1 := neg_abs_le a
    have h2 := le_max_left |a| |b|
    linarith
  have hbT : b < T := by
    have h1 := le_abs_self b
    have h2 := le_max_right |a| |b|
    linarith
  have hT : 0 < T := by
    have h1 := abs_nonneg a
    have h2 := le_max_left |a| |b|
    linarith
  have hTT : -T < T := by linarith
  have hbase : ∀ᵐ ω ∂P, Z ω 0 = 0 ∧ Filling (η ω) ∧ Function.Surjective (η ω) ∧
      (∀ u v, ∀ x ∈ interior (η ω '' Icc u v),
        IsSimplyConnected (connectedComponentIn (interior (η ω '' Icc u v)) x)) ∧
      ∀ s s', η ω s = η ω s' ↔ (s, s') ∈ Fib (Z ω) := by
    filter_upwards [h0, hp, hs, hsol, hcut, hsc, hF] with ω a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, ⟨hc ω, a2, a4, a5⟩, a3, a6, a7⟩
  have hgood : ∀ {n : ℕ} (t : Fin (n + 1) → ℝ), ∀ᵐ ω ∂P, Good η Z Fib t ω := by
    intro n t
    filter_upwards [hbase, eventually_all.2 fun i => hrem (t i)] with ω h hr
    exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, hr⟩
  set G := known q η Z T with hGdef
  have hG : Measurable G := measurable_known hm hc hZ
  set N : Ω → C(ℝ, ℂ) := fun ω => ⟨normCurve e T (η ω),
    ((hc ω).sub continuous_const).div_const _⟩ with hNdef
  have hN : Measurable N := MoT.Pf.S23_T1.measurable_path (fun ω => normCurve e T (η ω))
    (MoT.Pf.S23_T1.t23_1_norm e T η hm hc).2.2 fun ω => (N ω).continuous
  -- the partitions into equal cells
  set t : (n : ℕ) → Fin (n + 1 + 1) → ℝ := fun n i => -T + 2 * T / (n + 1) * (i : ℕ) with htdef
  have hstep : ∀ n : ℕ, (0 : ℝ) < 2 * T / (n + 1) := fun n => by positivity
  have htm : ∀ n, StrictMono (t n) := fun n i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have := mul_lt_mul_of_pos_left this (hstep n)
    simp only [htdef]; linarith
  have ht0 : ∀ n, t n 0 = -T := fun n => by simp [htdef]
  have ht1 : ∀ n, t n (Fin.last (n + 1)) = T := fun n => by
    have : ((n : ℝ) + 1) ≠ 0 := by positivity
    simp only [htdef, Fin.val_last, Nat.cast_add, Nat.cast_one]
    field_simp
    ring
  have hmesh : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ i : Fin (n + 1), t n i.succ - t n i.castSucc ≤ ε := by
    intro ε hε
    have h : Tendsto (fun n : ℕ => 2 * T / (n + 1)) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * T)
      simpa only [mul_one_div, mul_zero] using this
    filter_upwards [h.eventually_le_const hε] with n hn i
    refine le_trans (le_of_eq ?_) hn
    simp only [htdef, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  obtain ⟨hSm, hS⟩ := hC4 T hT (fun n => n + 1) t (fun n => (htm n).monotone) ht0 ht1 hmesh
  have hS' : Tendsto (fun n => ∫ ω, ∑ i : Fin (n + 1),
      (Metric.diam (η ω '' Icc (t n i.castSucc) (t n i.succ)) / capacity e T (η ω)) ^ 3 ∂P)
      atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
    refine h.congr fun n => ?_
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω => Finset.sum_nonneg fun i _ =>
      pow_nonneg (div_nonneg diam_nonneg (show 0 ≤ capacity e T (η ω) from norm_nonneg _)) _)
      (hSm n).aestronglyMeasurable]
    rfl
  -- the integrals over the past sets are functions of what is known
  have main : ∀ (k : ℕ × ℕ) (s : ℝ), ∃ h : Ext ι × C(ℝ, ℝ × ℝ) → ℝ, Measurable h ∧
      ∀ᵐ ω ∂P, pastInt k s (N ω) = h (G ω) := by
    intro k s
    obtain ⟨C, hC⟩ := MoT.Pf.S23_T6.cost_bound (ψ := bump k) (bump k).contDiff
      (bump k).hasCompactSupport 4
    set W : Ω → ℝ := fun ω => pastInt k s (N ω) with hWdef
    have hWm : Measurable W := (measurable_pastInt k s).comp hN
    have hle : ∀ n, ∫ ω, condVar (MeasurableSpace.comap G inferInstance) W P ω ∂P ≤ max C 0 * ∫ ω, ∑ i : Fin (n + 1),
        (Metric.diam (η ω '' Icc (t n i.castSucc) (t n i.succ)) / capacity e T (η ω)) ^ 3 ∂P := by
      intro n
      refine variance_le P hq he hm hc hZ hI1 (htm n) (ht0 n) (ht1 n) hTT (hgood (t n)) k s
        (le_max_right C 0) fun E z₀ r V hE hz hr hr4 hV hinf S hSS => ?_
      exact (hC E z₀ r V hE hz hr hr4 hV hinf S hSS).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _))
    have hzero : ∫ ω, condVar (MeasurableSpace.comap G inferInstance) W P ω ∂P ≤ 0 := by
      refine ge_of_tendsto' (x := atTop) ?_ hle
      simpa only [mul_zero] using hS'.const_mul (max C 0)
    set E := P[W | MeasurableSpace.comap G inferInstance] with hE
    have hsq : ∫ ω, (W ω - E ω) ^ 2 ∂P = 0 := by
      have h1 : ∫ ω, condVar (MeasurableSpace.comap G inferInstance) W P ω ∂P = ∫ ω, (W ω - E ω) ^ 2 ∂P := by
        rw [condVar, integral_condExp hG.comap_le]
        rfl
      exact le_antisymm (h1 ▸ hzero) (integral_nonneg fun _ => sq_nonneg _)
    have hWb : ∀ᵐ ω ∂P, ‖W ω‖ ≤ ∫ z, bump k z := ae_of_all _ fun ω => abs_pastInt_le k s _
    have hW2 : MemLp W 2 P := MemLp.of_bound hWm.aestronglyMeasurable _ hWb
    have hi : Integrable (fun ω => (W ω - E ω) ^ 2) P := (hW2.sub (hW2.condExp one_le_two)).integrable_sq
    have hae : W =ᵐ[P] E := by
      filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi).1 hsq] with ω h
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)
    have hEm : Measurable[MeasurableSpace.comap G inferInstance] E := stronglyMeasurable_condExp.measurable
    obtain ⟨h, hhm, hh⟩ := hEm.exists_eq_measurable_comp
    exact ⟨h, hhm, hae.trans (by rw [hh]; rfl)⟩
  choose h hhm hh using main
  -- hence so is the normalized curve
  obtain ⟨Ψ, hΨm, hΨ⟩ := MoT.Pf.S23_T5b.exists_measurable_of_determined P G hG N hN
    (measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst)
    (fun ω => (Filling (η ω) ∧ Function.Surjective (η ω)) ∧
      ∀ (k : ℕ × ℕ) (s : ℚ), pastInt k s (N ω) = h k s (G ω))
    (by
      filter_upwards [hbase, ae_all_iff.2 fun k => ae_all_iff.2 fun s : ℚ => hh k s] with ω a1 a2
      exact ⟨⟨a1.2.1, a1.2.2.1⟩, a2⟩)
    (by
      rintro ω ω' ⟨⟨f, su⟩, v⟩ ⟨⟨f', su'⟩, v'⟩ hGG
      have hfil : ∀ ω, Filling (η ω) → Function.Surjective (η ω) → Filling (N ω) := by
        intro ω f su
        have hA := (normalized_bound he (hc ω) su (nontrivial_image f hTT)).1
        have e1 : ⇑(N ω) = (affineHomeomorph _ (normPair e T (η ω)).2 hA).symm ∘ η ω :=
          funext fun _ => rfl
        rw [e1]
        refine f.image _ ?_
        have h : ∀ A B : ℂ, Differentiable ℝ fun z : ℂ => (z - B) / A := fun A B => by
          simp only [div_eq_mul_inv]
          exact (differentiable_id.sub_const B).mul_const A⁻¹
        exact h _ _
      refine DFunLike.coe_injective (Filling.eq_of_pastInt (hfil ω f su) (hfil ω' f' su')
        fun k s => ?_)
      rw [v, v', hGG])
  -- and the record of `[a, b]`
  set Θ : Ext ι × C(ℝ, ℝ × ℝ) → Rec ι := fun y => intervalRec q a b (Ψ y) with hΘ
  have hΘm : Measurable Θ :=
    (MoT.Pf.S23_T1.measurable_intervalRec q a b (fun γ : C(ℝ, ℂ) => ⇑γ)
      (fun s => (continuous_eval_const s).measurable) fun γ => γ.continuous).comp hΨm
  have hrec : ∀ᵐ ω ∂P, intervalRec q a b (η ω) = Θ (G ω) := by
    filter_upwards [hbase, hΨ] with ω a1 a2
    have hA := (normalized_bound he (hc ω) a1.2.2.1 (nontrivial_image a1.2.1 hTT)).1
    set f := (affineHomeomorph _ (normPair e T (η ω)).2 hA).symm with hf
    have e1 : ⇑(N ω) = f ∘ η ω := funext fun _ => rfl
    have ef : ⇑f = fun z => (z - (normPair e T (η ω)).2) / (normPair e T (η ω)).1 :=
      funext fun _ => rfl
    have ef' : ⇑f.symm = fun z => (normPair e T (η ω)).1 * z + (normPair e T (η ω)).2 :=
      funext fun _ => rfl
    have hfd : Differentiable ℂ f := by
      rw [ef]; exact (differentiable_id.sub_const _).div_const _
    have hfd' : Differentiable ℂ f.symm := by
      rw [ef']; exact (differentiable_id.const_mul _).add_const _
    simp only [hΘ, a2, e1, intervalRec_image q a b f hfd hfd']
  -- independence removes the exterior
  set u : Fin (3 + 1) → ℝ := ![-T, a, b, T] with hu
  have hum : StrictMono u := by
    refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
    fin_cases i
    · exact haT
    · exact hab
    · exact hbT
  set X : Fin 3 → Ω → Rec ι × C(ℝ, ℝ × ℝ) := fun i ω =>
    xRec q (u i.castSucc) (u i.succ) (η ω) (Z ω) with hXdef
  have hXm : ∀ i, Measurable (X i) := fun i => MoT.Pf.S23_T3.measurable_xRec q η hm hc Z hZ _ _
  set V : Ω → Fin 3 → Rec ι × C(ℝ, ℝ × ℝ) := fun ω i => X i ω with hV
  have hVm : Measurable V := measurable_pi_iff.2 hXm
  set Y : Ω → Ext ι := fun ω => (G ω).1 with hY
  have hYm : Measurable Y := hG.fst
  set μ : Fin 3 → Measure (Rec ι × C(ℝ, ℝ × ℝ)) := fun i => P.map (X i) with hμ
  have hμp : ∀ i, IsProbabilityMeasure (μ i) := fun i =>
    (Measure.isProbabilityMeasure_map_iff (hXm i).aemeasurable).2 inferInstance
  set ν := (P.map fun ω => (Y ω).1).prod (P.map fun ω => (Y ω).2) with hν
  have : IsProbabilityMeasure (P.map fun ω => (Y ω).1) :=
    (Measure.isProbabilityMeasure_map_iff hYm.fst.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun ω => (Y ω).2) :=
    (Measure.isProbabilityMeasure_map_iff hYm.snd.aemeasurable).2 inferInstance
  have hind : P.map (fun ω => (V ω, Y ω)) = (Measure.pi μ).prod ν :=
    MoT.Pf.S23_T3.t23_3_indep P q η hm hc Z hZ hI1 u hum
  have hsum : ∀ ω, ∑ j, (V ω j).2 = (G ω).2 := by
    intro ω
    show ∑ j : Fin 3, incr (u j.castSucc) (u j.succ) (Z ω) = incr (-T) T (Z ω)
    rw [Fin.sum_univ_three]
    show incr (-T) a (Z ω) + incr a b (Z ω) + incr b T (Z ω) = incr (-T) T (Z ω)
    rw [MoT.Pf.S23_T3.incr_add haT.le hab.le, MoT.Pf.S23_T3.incr_add (haT.trans hab).le hbT.le]
  set Q : (Fin 3 → Rec ι × C(ℝ, ℝ × ℝ)) × Ext ι → Prop := fun p =>
    (p.1 1).1 = Θ (p.2, ∑ j, (p.1 j).2) with hQdef
  have hQm : MeasurableSet {p | Q p} := by
    have hsm : Measurable fun p : (Fin 3 → Rec ι × C(ℝ, ℝ × ℝ)) × Ext ι => ∑ j, (p.1 j).2 := by
      have hcont : Continuous fun c : Fin 3 → C(ℝ, ℝ × ℝ) => ∑ j, c j :=
        continuous_finsetSum _ fun j _ => continuous_apply j
      exact hcont.measurable.comp
        (measurable_pi_iff.2 fun j => ((measurable_pi_apply j).comp measurable_fst).snd)
    exact measurableSet_eq_fun ((measurable_pi_apply 1).comp measurable_fst).fst
      (hΘm.comp (measurable_snd.prodMk hsm))
  have hQ : ∀ᵐ p ∂(Measure.pi μ).prod ν, Q p := by
    rw [← hind]
    refine (ae_map_iff (hVm.prodMk hYm).aemeasurable hQm).2 ?_
    filter_upwards [hrec] with ω h
    show intervalRec q a b (η ω) = Θ (Y ω, ∑ j, (V ω j).2)
    rw [hsum]
    exact h
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Rec ι × C(ℝ, ℝ × ℝ)) 1 with hE
  set π := Measure.pi fun j : Fin 2 => μ ((1 : Fin 3).succAbove j) with hπ
  have hmp : MeasurePreserving
      (MeasurableEquiv.prodAssoc ∘ Prod.map E (id : Ext ι → Ext ι))
      ((Measure.pi μ).prod ν) ((μ 1).prod (π.prod ν)) :=
    (measurePreserving_prodAssoc _ _ _).comp
      ((measurePreserving_piFinSuccAbove μ 1).prod (MeasurePreserving.id ν))
  set g : (Rec ι × C(ℝ, ℝ × ℝ)) × ((Fin 2 → Rec ι × C(ℝ, ℝ × ℝ)) × Ext ι) →
      (Fin 3 → Rec ι × C(ℝ, ℝ × ℝ)) × Ext ι := fun r => (E.symm (r.1, r.2.1), r.2.2) with hgdef
  have hgm : Measurable g :=
    (E.symm.measurable.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have hg : ((μ 1).prod (π.prod ν)).map g = (Measure.pi μ).prod ν := by
    rw [← hmp.map_eq, Measure.map_map hgm hmp.measurable]
    have : g ∘ (MeasurableEquiv.prodAssoc ∘ Prod.map E (id : Ext ι → Ext ι)) = id := by
      funext p
      exact Prod.ext (E.symm_apply_apply p.1) rfl
    rw [this, Measure.map_id]
  have h1 : ∀ᵐ r ∂(μ 1).prod (π.prod ν), Q (g r) :=
    ae_of_ae_map hgm.aemeasurable (by rw [hg]; exact hQ)
  have h2 : ∀ᵐ r ∂(π.prod ν).prod (μ 1), Q (g r.swap) :=
    ae_of_ae_map (p := fun r => Q (g r)) measurable_swap.aemeasurable
      (by rw [Measure.prod_swap]; exact h1)
  have : IsProbabilityMeasure ν := by rw [hν]; infer_instance
  obtain ⟨w, hw⟩ := (Measure.ae_ae_of_ae_prod h2).exists
  refine ⟨fun z => Θ (w.2, z + ∑ j, (w.1 j).2), hΘm.comp (measurable_const.prodMk
    (continuous_add_const _).measurable), ?_⟩
  filter_upwards [ae_of_ae_map (hXm 1).aemeasurable hw] with ω h
  have hgr : (g (X 1 ω, w)).1 = Fin.insertNth 1 (X 1 ω) w.1 := rfl
  change ((g (X 1 ω, w)).1 1).1 = Θ (w.2, ∑ j, ((g (X 1 ω, w)).1 j).2) at h
  rw [hgr, Fin.insertNth_apply_same, Fin.sum_univ_succAbove _ (1 : Fin 3)] at h
  simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at h
  exact h

end MoT.Pf.S23_T8
