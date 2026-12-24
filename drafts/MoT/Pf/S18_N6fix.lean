import MoT.Pf.S18_N7t
import MoT.Pf.S18_N6d
import MoT.Pf.S17_N7b

/-!
# 18.N18.6 at fixed quantum times

All clauses of `MergeGood` except the matching of the lengths, and the order of the mergers, for the marked times
together with countably many fixed quantum times and almost every finite set of further times. They are known for the
marked times together with almost every finite set of times (`S18_N6d`). To fix one more time the field is changed by a
smooth bump, as for 18.N18.7t, with the bump away from the piece of the curve which carries the times fixed before:
these stay where they are and the new time moves.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Pf.S18_N7 MoT.Pf.S18_N7t MoT.Pf.S18_N6

namespace MoT.Pf.S18_N6fix

/-! ### Change of time -/

theorem through_retime (c : Contour) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (w : ℂ) :
    (retime c τ).through w = τ.symm (c.through w) := by
  have h0' : τ.symm 0 = 0 := by
    conv_lhs => rw [← h0]
    exact τ.symm_apply_apply 0
  have e : (retime c τ).η ⁻¹' {w} = τ.symm '' (c.η ⁻¹' {w}) := by
    show τ ⁻¹' (c.η ⁻¹' {w}) = _
    exact (τ.toEquiv.image_symm_eq_preimage _).symm
  unfold Contour.through
  rw [e]
  rcases (c.η ⁻¹' {w}).eq_empty_or_nonempty with he | hne
  · rw [he, image_empty, Real.sInf_empty, h0']
  by_cases hb : BddBelow (c.η ⁻¹' {w})
  · exact (τ.symm.map_csInf' hne hb).symm
  · have hb' : ¬ BddBelow (τ.symm '' (c.η ⁻¹' {w})) := by
      rintro ⟨m, hm⟩
      refine hb ⟨τ m, fun v hv => ?_⟩
      have := τ.monotone (hm (mem_image_of_mem _ hv))
      rwa [τ.apply_symm_apply] at this
    rw [Real.sInf_of_not_bddBelow hb, Real.sInf_of_not_bddBelow hb', h0']

theorem image_markTimes (c : Contour) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0) (z : ℕ → ℂ) :
    τ '' markTimes (retime c τ) z = markTimes c z := by
  unfold markTimes
  rw [← range_comp]
  congr 1
  funext n
  simp only [Function.comp_apply, through_retime c τ h0, τ.apply_symm_apply]

/-- The clauses are invariant under an increasing change of time which carries the walks along. -/
theorem marks_retime (γ : ℝ) (c : Contour) (τ : ℝ ≃o ℝ) (S : Set ℝ)
    (hw : ∀ s i, walk (γ ^ 2) (retime c τ) s i = walk (γ ^ 2) c (τ s) i) :
    MarksGood γ (retime c τ) S ↔ MarksGood γ c (τ '' S) := by
  have hpast : ∀ t, past (retime c τ) t = past c (τ t) := fun t => by
    show (c.η ∘ τ) '' Iic t = c.η '' Iic (τ t)
    rw [image_comp, τ.image_Iic]
  have hfut : ∀ t, future (retime c τ) t = future c (τ t) := fun t => by
    show (c.η ∘ τ) '' Ici t = c.η '' Ici (τ t)
    rw [image_comp, τ.image_Ici]
  have hcut : ∀ t, Sfc.cut (retime c τ) t = Sfc.cut c (τ t) := fun t => by
    unfold Sfc.cut; rw [hpast, hfut]
  have hint : ∀ s t, (retime c τ).interval s t = c.interval (τ s) (τ t) := fun s t => by
    show (c.η ∘ τ) '' Icc s t = c.η '' Icc (τ s) (τ t)
    rw [image_comp, τ.image_Icc]
  have hsing : ∀ t, (retime c τ).η ⁻¹' {(retime c τ).η t} = {t} ↔ c.η ⁻¹' {c.η (τ t)} = {τ t} := fun t => by
    show τ ⁻¹' (c.η ⁻¹' {c.η (τ t)}) = {t} ↔ _
    constructor
    · intro h
      have := congrArg (image τ) h
      rwa [image_preimage_eq _ τ.surjective, image_singleton] at this
    · intro h
      rw [h]
      ext v
      simp [τ.injective.eq_iff]
  have hne : ∀ s t : ℝ, τ s ≠ τ t ↔ s ≠ t := fun s t => τ.injective.ne_iff
  constructor
  · intro H
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨t, ht, rfl⟩
      exact (hsing t).1 (H.single t ht)
    · rintro _ ⟨t, ht, rfl⟩
      simpa only [hcut, hw] using H.frontier t ht
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h i
      simpa only [hw] using H.merge s hs t ht ((hne s t).1 h) i
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
      simpa only [hint, hw] using H.between s hs t ht (τ.lt_iff_lt.1 h)
    · rintro _ ⟨s, hs, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨t, ht, rfl⟩ h1 h2 i
      simpa only [hw] using H.through s hs u hu t ht (τ.lt_iff_lt.1 h1) (τ.lt_iff_lt.1 h2) i
    · rintro hγ _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ i
      simpa only [hw] using H.low hγ s hs t ht i
    · rintro hγ _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h i
      simpa only [hw] using H.lowMerge hγ s hs t ht ((hne s t).1 h) i
  · intro H
    have m : ∀ {t}, t ∈ S → τ t ∈ τ '' S := fun h => mem_image_of_mem _ h
    refine ⟨fun t ht => (hsing t).2 (H.single _ (m ht)), ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      simpa only [hcut, hw] using H.frontier _ (m ht)
    · intro s hs t ht h i
      simpa only [hw] using H.merge _ (m hs) _ (m ht) ((hne s t).2 h) i
    · intro s hs t ht h
      simpa only [hint, hw] using H.between _ (m hs) _ (m ht) (τ.strictMono h)
    · intro s hs u hu t ht h1 h2 i
      simpa only [hw] using H.through _ (m hs) _ (m hu) _ (m ht) (τ.strictMono h1) (τ.strictMono h2) i
    · intro hγ s hs t ht i
      simpa only [hw] using H.low hγ _ (m hs) _ (m ht) i
    · intro hγ s hs t ht h i
      simpa only [hw] using H.lowMerge hγ _ (m hs) _ (m ht) ((hne s t).2 h) i

/-- The order of the mergers: a walk in between joins the earlier walk no later than the last one does. -/
def Ord (γ : ℝ) (c : Contour) (S : Set ℝ) : Prop :=
  ∀ a ∈ S, ∀ u ∈ S, ∀ t ∈ S, a < u → u < t → ∀ i : Side,
    let A := walk (γ ^ 2) c a i
    let B := walk (γ ^ 2) c t i
    let C := walk (γ ^ 2) c u i
    (A.merger C).1 ≤ (A.merger B).1

/-- The clauses on walks and mergers, with the order of the mergers. -/
def Cls (γ : ℝ) (c : Contour) (S : Set ℝ) : Prop := MarksGood γ c S ∧ Ord γ c S

theorem cls_retime (γ : ℝ) (c : Contour) (τ : ℝ ≃o ℝ) (S : Set ℝ)
    (hw : ∀ s i, walk (γ ^ 2) (retime c τ) s i = walk (γ ^ 2) c (τ s) i) :
    Cls γ (retime c τ) S ↔ Cls γ c (τ '' S) := by
  refine and_congr (marks_retime γ c τ S hw) ⟨fun H => ?_, fun H a ha u hu t ht h1 h2 i => ?_⟩
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨u, hu, rfl⟩ _ ⟨t, ht, rfl⟩ h1 h2 i
    simpa only [hw] using H a ha u hu t ht (τ.lt_iff_lt.1 h1) (τ.lt_iff_lt.1 h2) i
  · simpa only [hw] using H _ (mem_image_of_mem _ ha) _ (mem_image_of_mem _ hu) _ (mem_image_of_mem _ ht)
      (τ.strictMono h1) (τ.strictMono h2) i

theorem null_preimage_pi (τ : ℝ ≃o ℝ) {K : ℝ≥0} (h : LipschitzWith K τ.symm) (n : ℕ) {N : Set (Fin n → ℝ)}
    (hN : volume N = 0) : volume ((fun s : Fin n → ℝ => τ ∘ s) ⁻¹' N) = 0 := by
  have e : (fun s : Fin n → ℝ => τ ∘ s) ⁻¹' N = (fun s : Fin n → ℝ => τ.symm ∘ s) '' N := by
    ext s
    constructor
    · intro hs
      refine ⟨τ ∘ s, hs, ?_⟩
      funext j
      exact τ.symm_apply_apply _
    · rintro ⟨u, hu, rfl⟩
      have : (τ ∘ (τ.symm ∘ u)) = u := funext fun j => τ.apply_symm_apply _
      rwa [mem_preimage, this]
  have hl : LipschitzWith K (fun s : Fin n → ℝ => τ.symm ∘ s) := by
    refine LipschitzWith.of_dist_le_mul fun a b => (dist_pi_le_iff (by positivity)).2 fun j => ?_
    exact (h.dist_le_mul (a j) (b j)).trans (mul_le_mul_of_nonneg_left (dist_le_pi_dist a b j) K.2)
  rw [e, ← hausdorffMeasure_pi_real]
  rw [← hausdorffMeasure_pi_real] at hN
  have := hl.hausdorffMeasure_image_le (d := (Fintype.card (Fin n) : ℝ)) (Nat.cast_nonneg _) N
  rw [hN, mul_zero] at this
  exact le_antisymm this bot_le

/-! ### Room for a bump -/

variable {γ : ℝ} {h : PlaneField} {c : Contour}

theorem away_between (S : Sample γ h c) {m M : ℝ} (hmM : m < M) :
    ∃ r ∈ Ioo m M, (quantumCurve γ h c).η r ∈ Away := by
  by_contra hcon
  push Not at hcon
  obtain ⟨σ, -, e⟩ := S.base
  set η := quantumCurve γ h c with hη
  have e' : η.η '' Icc m M = c.interval (σ.symm m) (σ.symm M) := by
    have : η.η = c.η ∘ σ.symm := by
      funext v
      have := congrFun (congrArg Contour.η e) (σ.symm v)
      simpa [retime] using this.symm
    rw [this, image_comp, σ.symm.image_Icc]
    rfl
  have hpos : volume (η.η '' Icc m M) ≠ 0 := by
    rw [e', S.area _ _ (σ.symm.monotone hmM.le)]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 (σ.symm.strictMono hmM))).ne'
  refine hpos (measure_mono_null (t := ({η.η m, η.η M, 0} : Set ℂ) ∪ Metric.sphere 0 1) ?_ ?_)
  · rintro z ⟨v, hv, rfl⟩
    rcases eq_or_lt_of_le hv.1 with h1 | h1
    · exact Or.inl (Or.inl (by rw [h1]))
    rcases eq_or_lt_of_le hv.2 with h2 | h2
    · exact Or.inl (Or.inr (Or.inl (by rw [h2])))
    have := hcon v ⟨h1, h2⟩
    by_cases h0 : η.η v = 0
    · exact Or.inl (Or.inr (Or.inr h0))
    · refine Or.inr (mem_sphere_zero_iff_norm.2 ?_)
      by_contra h3
      exact this ⟨h0, h3⟩
  · exact measure_union_null (Set.Finite.measure_zero (by simp) _) (Measure.addHaar_sphere _ _ _)

/-- A time beyond `[lo,hi]` has, between it and `0`, a point of the curve off the piece run during `[lo,hi]`. -/
theorem exists_point (S : Sample γ h c) {lo hi t : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (ht : t ∉ Icc lo hi) :
    ∃ r ∈ Ioo (min 0 t) (max 0 t), (quantumCurve γ h c).η r ∈ Away \ (quantumCurve γ h c).η '' Icc lo hi := by
  set η := quantumCurve γ h c with hη
  have hK : IsClosed (η.η '' Icc lo hi) := (isCompact_Icc.image S.cont).isClosed
  -- `[a,b]` is the piece between `t` and `[lo,hi]`
  obtain ⟨a, b, hab, hsub, c0, d, hcd, hun, hlen⟩ : ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Ioo (min 0 t) (max 0 t) ∧
      ∃ c0 d : ℝ, c0 ≤ d ∧ Icc c0 d = Icc lo hi ∪ Icc a b ∧ hi - lo < d - c0 := by
    rcases lt_or_ge hi t with h1 | h1
    · refine ⟨hi, t, h1, Ioo_subset_Ioo ((min_le_left _ _).trans hhi) (le_max_right _ _), lo, t,
        (hlo.trans hhi).trans h1.le, (Icc_union_Icc_eq_Icc (hlo.trans hhi) h1.le).symm, by linarith⟩
    · have h2 : t < lo := by
        by_contra h2
        exact ht ⟨not_lt.1 h2, h1⟩
      refine ⟨t, lo, h2, Ioo_subset_Ioo (min_le_right _ _) (hlo.trans (le_max_left _ _)), t, hi,
        h2.le.trans (hlo.trans hhi), ?_, by linarith⟩
      rw [union_comm, Icc_union_Icc_eq_Icc h2.le (hlo.trans hhi)]
  have hout : ∃ r ∈ Ioo a b, η.η r ∉ η.η '' Icc lo hi := by
    by_contra hcon
    push Not at hcon
    have h1 : η.η '' Icc a b ⊆ η.η '' Icc lo hi := by
      have h2 : Icc a b ⊆ η.η ⁻¹' (η.η '' Icc lo hi) := by
        rw [← closure_Ioo hab.ne]
        exact closure_minimal hcon (hK.preimage S.cont)
      exact image_subset_iff.2 h2
    have h3 : η.interval c0 d = η.interval lo hi := by
      show η.η '' Icc c0 d = η.η '' Icc lo hi
      rw [hun, image_union, union_eq_left.2 h1]
    have h4 := congrArg (planeArea γ h) h3
    rw [S.meas _ _ hcd, S.meas _ _ (hlo.trans hhi), ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.2 hcd)
      (sub_nonneg.2 (hlo.trans hhi))] at h4
    exact hlen.ne' h4
  have ho : IsOpen (Ioo a b ∩ η.η ⁻¹' (η.η '' Icc lo hi)ᶜ) := isOpen_Ioo.inter (hK.isOpen_compl.preimage S.cont)
  obtain ⟨r, hr⟩ := hout
  obtain ⟨p, q, hpq, hI⟩ := ho.exists_Ioo_subset ⟨r, hr⟩
  obtain ⟨v, hv, hva⟩ := away_between S hpq
  exact ⟨v, hsub (hI hv).1, hva, (hI hv).2⟩

theorem exists_bumps_in : ∃ φ : ℕ × ℕ → PlaneTest, (∀ k z, 0 ≤ φ k z) ∧ (∀ k, tsupport (φ k) ⊆ Away) ∧
    ∀ O : Set ℂ, IsOpen O → O ⊆ Away → ∀ z ∈ O, ∃ k, 0 < φ k z ∧ tsupport (φ k) ⊆ O := by
  set q := TopologicalSpace.denseSeq ℂ with hq
  have hr : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  let B : ∀ k : ℕ × ℕ, ContDiffBump (q k.1) := fun k =>
    ⟨1 / (k.2 + 1) / 2, 1 / (k.2 + 1), half_pos (hr _), half_lt_self (hr _)⟩
  let T : ℕ × ℕ → PlaneTest := fun k => ⟨B k, (B k).contDiff, (B k).hasCompactSupport, subset_univ _⟩
  refine ⟨fun k => if Metric.closedBall (q k.1) (1 / (k.2 + 1)) ⊆ Away then T k else 0, fun k z => ?_, fun k => ?_,
    fun O hO hOA z hz => ?_⟩
  · simp only
    split_ifs
    · exact (B k).nonneg
    · exact le_rfl
  · simp only
    split_ifs with hk
    · exact (B k).tsupport_eq.subset.trans hk
    · rw [show ((0 : PlaneTest) : ℂ → ℝ) = 0 from rfl, tsupport_zero]
      exact empty_subset _
  · obtain ⟨δ, δ0, hδ⟩ := Metric.isOpen_iff.1 hO z hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos δ0)
    obtain ⟨j, hj⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_dist_lt z (half_pos (hr n))
    have hsub : Metric.closedBall (q j) (1 / (n + 1)) ⊆ O := fun w hw => by
      refine hδ (Metric.mem_ball.2 ((dist_triangle w (q j) z).trans_lt ?_))
      rw [dist_comm (q j)]
      have h1 := Metric.mem_closedBall.1 hw
      have h2 : dist z (q j) < 1 / (n + 1) / 2 := hj
      have h3 := hr n
      linarith
    refine ⟨(j, n), ?_⟩
    simp only [ite_eq_left (hsub.trans hOA)]
    exact ⟨(B (j, n)).pos_of_mem_ball (Metric.mem_ball.2 (hj.trans (half_lt_self (hr n)))),
      (B (j, n)).tsupport_eq.subset.trans hsub⟩

/-! ### Fixing one more time -/

section Product

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
  [IsProbabilityMeasure (curveLaw γ)] (z : ℕ → ℂ)

/-- The clauses for the sample `x`, at the marked times and the times of `A`. -/
def Cl (x : PlaneField × Contour) (A : Set ℝ) : Prop :=
  Cls γ (quantumCurve γ x.1 x.2) (markTimes (quantumCurve γ x.1 x.2) z ∪ A)

include hγ in
theorem move (G : Finset ℝ) {lo hi t : ℝ} (hlo : lo ≤ 0) (hhi : 0 ≤ hi) (hG : (G : Set ℝ) ⊆ Icc lo hi)
    (ht : t ∉ Icc lo hi) (n : ℕ)
    (H : ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ u : ℝ, ∀ᵐ s : Fin n → ℝ,
      Cl γ z x (insert u ((G : Set ℝ) ∪ range s)))
    (hm : NullMeasurableSet {x | ∀ᵐ s : Fin n → ℝ, Cl γ z x (insert t ((G : Set ℝ) ∪ range s))}
      ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ))) :
    ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ s : Fin n → ℝ,
      Cl γ z x (insert t ((G : Set ℝ) ∪ range s)) := by
  set μ := coneField γ (4 - γ ^ 2) with hμ
  set P := μ.prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := canon γ
  have hsample := ae_sample γ hγ P _ _ hC
  obtain ⟨φs, p0, ps, pc⟩ := exists_bumps_in
  set Q := fun x : PlaneField × Contour => ∀ᵐ s : Fin n → ℝ, Cl γ z x (insert t ((G : Set ℝ) ∪ range s)) with hQ
  set Seen := fun (k : ℕ × ℕ) (b : ℝ) (x : PlaneField × Contour) =>
    ∃ r ∈ Ioo (min 0 b) (max 0 b), 0 < φs k ((quantumCurve γ x.1 x.2).η r) with hSeen
  -- if the bump is not seen before `lo` and `hi`, it vanishes along the whole piece
  have hclear : ∀ k (x : PlaneField × Contour), Continuous (quantumCurve γ x.1 x.2).η →
      (quantumCurve γ x.1 x.2).η 0 = 0 → ¬ Seen k lo x → ¬ Seen k hi x →
      ∀ v ∈ Icc lo hi, φs k ((quantumCurve γ x.1 x.2).η v) = 0 := by
    intro k x Sc S0 h1 h2 v hv
    set f := fun v => φs k ((quantumCurve γ x.1 x.2).η v) with hf
    have hf0 : f 0 = 0 := by
      show φs k ((quantumCurve γ x.1 x.2).η 0) = 0
      rw [S0]
      exact image_eq_zero_of_notMem_tsupport fun h => (ps k h).1 rfl
    have hcl : IsClosed (f ⁻¹' {0}) := isClosed_singleton.preimage ((φs k).continuous.comp Sc)
    have key : ∀ a b : ℝ, a < b → (∀ r ∈ Ioo a b, ¬ 0 < f r) → Icc a b ⊆ f ⁻¹' {0} := fun a b hab h => by
      rw [← closure_Ioo hab.ne]
      exact closure_minimal (fun r hr => le_antisymm (not_lt.1 (h r hr)) (p0 k _)) hcl
    rcases lt_trichotomy v 0 with h | rfl | h
    · have hl : lo < 0 := hv.1.trans_lt h
      refine key lo 0 hl (fun r hr hp => h1 ⟨r, ?_, hp⟩) ⟨hv.1, h.le⟩
      rwa [min_eq_right hl.le, max_eq_left hl.le]
    · exact hf0
    · have hl : 0 < hi := h.trans_le hv.2
      refine key 0 hi hl (fun r hr hp => h2 ⟨r, ?_, hp⟩) ⟨h.le, hv.2⟩
      rwa [min_eq_left hl.le, max_eq_right hl.le]
  have bump : ∀ k, ∀ᵐ x ∂P, Seen k t x → ¬ Seen k lo x → ¬ Seen k hi x → Q x := by
    intro k
    set φ := φs k with hφ
    set W := fun x => Seen k t x ∧ ¬ Seen k lo x ∧ ¬ Seen k hi x with hW
    set E := {x | W x} ∩ {x | Q x}ᶜ with hE
    have hsm : ∀ b, NullMeasurableSet {x | Seen k b x} P := fun b => seen_meas γ hγ P _ _ hC b φ
    have hEm : NullMeasurableSet E P := ((hsm t).inter ((hsm lo).compl.inter (hsm hi).compl)).inter hm.compl
    obtain ⟨E', hsub, hE', heq⟩ := hEm.exists_measurable_subset_ae_eq
    set T := fun (x : PlaneField × Contour) (a : ℝ) => (Sh φ a x.1, x.2) with hT
    have hTm : Measurable fun p : (PlaneField × Contour) × ℝ => T p.1 p.2 :=
      ((meas_Sh φ).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
        (measurable_snd.comp measurable_fst)
    have main : ∀ᵐ x ∂P, ∀ᵐ a ∂volume.restrict (Ioo (0 : ℝ) 1), T x a ∉ E' := by
      filter_upwards [hsample, H] with x S hH
      obtain ⟨τ, t0, ts, te⟩ := clock_shift S φ
      set g := fun v => φ ((quantumCurve γ x.1 x.2).η v) with hg
      have hgc : Continuous g := φ.continuous.comp S.cont
      have hg0 : ∀ v, 0 ≤ g v := fun v => p0 k _
      obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.continuous
      have hgM : ∀ v, g v ≤ M := fun v => (Real.le_norm_self _).trans (hM _)
      -- a time up to which the bump vanishes does not move
      have hfix : ∀ a b : ℝ, (∀ v ∈ uIcc (0 : ℝ) b, g v = 0) → (τ a).symm b = b := fun a b hb => by
        rw [ts a b, intervalIntegral.integral_congr (g := fun _ => (1 : ℝ)) (fun v hv => ?_),
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        show Real.exp (γ * (a * g v)) = 1
        rw [hb v hv, mul_zero, mul_zero, Real.exp_zero]
      have huIcc : ∀ b ∈ Icc lo hi, uIcc (0 : ℝ) b ⊆ Icc lo hi := fun b hb =>
        uIcc_subset_Icc ⟨hlo, hhi⟩ hb
      have hW_of : W x → ∀ v ∈ Icc lo hi, g v = 0 := fun h => hclear k x S.cont S.zero h.2.1 h.2.2
      rw [ae_restrict_iff' measurableSet_Ioo]
      by_cases hWx : W x
      · set N := {u | ¬ ∀ᵐ s : Fin n → ℝ, Cl γ z x (insert u ((G : Set ℝ) ∪ range s))} with hN
        have hN0 : volume N = 0 := ae_iff.1 hH
        have hbad := null_param hγ.1 hgc hg0 hgM t0 ts hWx.1 hN0
        have : ∀ᵐ a : ℝ, ¬ (a ∈ Ioo (0 : ℝ) 1 ∧ τ a t ∈ N) := measure_eq_zero_iff_ae_notMem.1 hbad
        filter_upwards [this] with a ha haI hmem
        have hτ : ∀ b ∈ Icc lo hi, τ a b = b := fun b hb => by
          have := hfix a b fun v hv => hW_of hWx v (huIcc b hb hv)
          conv_lhs => rw [← this]
          exact (τ a).apply_symm_apply b
        have hfa : ∀ᵐ s : Fin n → ℝ, Cl γ z x (insert (τ a t) ((G : Set ℝ) ∪ range s)) :=
          not_not.1 fun h => ha ⟨haI, h⟩
        have hfu : ∀ᵐ s : Fin n → ℝ, Cl γ z x (insert (τ a t) ((G : Set ℝ) ∪ range (τ a ∘ s))) := by
          have hl := lip_symm hγ.1 hgc hg0 hgM ts (Ioo_subset_Icc_self haI)
          exact ae_iff.2 (null_preimage_pi (τ a) hl n (ae_iff.1 hfa))
        refine (hsub hmem).2 ?_
        change Q (T x a)
        simp only [hQ, hT]
        filter_upwards [hfu] with s hs
        unfold Cl at hs ⊢
        rw [te a, cls_retime γ _ (τ a) _ fun s i => walk_shift S _ (τ a) s i, image_union,
          image_markTimes _ (τ a) (t0 a), image_insert_eq, image_union, ← range_comp]
        have hGi : τ a '' (G : Set ℝ) = G := by
          rw [image_congr (g := id) fun b hb => hτ b (hG hb), image_id]
        rwa [hGi]
      · refine Eventually.of_forall fun a haI hmem => hWx ?_
        have hmem' : W (T x a) := (hsub hmem).1
        have Sc : Continuous (quantumCurve γ (Sh φ a x.1) x.2).η := by
          rw [te a]
          exact S.cont.comp (τ a).continuous
        have S0 : (quantumCurve γ (Sh φ a x.1) x.2).η 0 = 0 := by
          rw [te a]
          show (quantumCurve γ x.1 x.2).η (τ a 0) = 0
          rw [t0 a]
          exact S.zero
        have hcl := hclear k (T x a) Sc S0 hmem'.2.1 hmem'.2.2
        simp only [hT] at hcl
        rw [te a] at hcl
        change ∀ v ∈ Icc lo hi, g (τ a v) = 0 at hcl
        have hτ : ∀ b ∈ Icc lo hi, τ a b = b := fun b hb => by
          have h1 : ∀ v ∈ uIcc (0 : ℝ) (τ a b), g v = 0 := fun v hv => by
            have h2 : (τ a).symm v ∈ uIcc (0 : ℝ) b := by
              have h3 : (τ a).symm 0 = 0 := by
                conv_lhs => rw [← t0 a]
                exact (τ a).symm_apply_apply 0
              have h4 := (τ a).symm.monotone.image_uIcc_subset (mem_image_of_mem (τ a).symm hv)
              rwa [h3, (τ a).symm_apply_apply] at h4
            have := hcl _ (huIcc b hb h2)
            rwa [(τ a).apply_symm_apply] at this
          have := hfix a (τ a b) h1
          rw [(τ a).symm_apply_apply] at this
          exact this.symm
        have hcx : ∀ v ∈ Icc lo hi, g v = 0 := fun v hv => by
          have := hcl v hv
          rwa [hτ v hv] at this
        refine ⟨?_, ?_, ?_⟩
        · obtain ⟨r, hr, hp⟩ := hmem'.1
          simp only [hT] at hp
          rw [te a] at hp
          have hb := clock_between hγ.1 hgc hg0 t0 ts haI.1.le t
          refine ⟨τ a r, ⟨?_, ?_⟩, hp⟩
          · refine hb.1.trans_lt ?_
            have := (τ a).strictMono hr.1
            rwa [(τ a).monotone.map_min, t0] at this
          · refine lt_of_lt_of_le ?_ hb.2
            have := (τ a).strictMono hr.2
            rwa [(τ a).monotone.map_max, t0] at this
        · rintro ⟨r, hr, hp⟩
          exact hp.ne' (hcx r (huIcc lo ⟨le_rfl, hlo.trans hhi⟩ (Ioo_subset_Icc_self hr)))
        · rintro ⟨r, hr, hp⟩
          exact hp.ne' (hcx r (huIcc hi ⟨hlo.trans hhi, le_rfl⟩ (Ioo_subset_Icc_self hr)))
    have hDm : MeasurableSet {p : (PlaneField × Contour) × ℝ | T p.1 p.2 ∉ E'} := (hTm hE').compl
    have swap := (Measure.ae_ae_comm (p := fun x a => T x a ∉ E') hDm).1 main
    have : NeZero (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨fun h => by
      have := congrArg (fun m : Measure ℝ => m univ) h
      simp at this⟩
    obtain ⟨a, ha, haI⟩ := (swap.and (ae_restrict_mem measurableSet_Ioo)).exists
    have hTa : Measurable (Prod.map (Sh φ a) (id : Contour → Contour)) := (meas_Sh' φ a).prodMap measurable_id
    have hac : P ≪ P.map (Prod.map (Sh φ a) id) := by
      rw [hP, ← Measure.map_prod_map _ _ (meas_Sh' φ a) measurable_id, Measure.map_id]
      exact (shift_ac γ hγ φ (p0 k) (ps k) haI.1.le).prod Measure.AbsolutelyContinuous.rfl
    have h1 : P.map (Prod.map (Sh φ a) id) E' = 0 := by
      rw [Measure.map_apply hTa hE']
      exact measure_eq_zero_iff_ae_notMem.2 ha
    have h2 : P E = 0 := by
      rw [← measure_congr heq]
      exact hac h1
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with x hx h1 h2 h3
    by_contra h
    exact hx ⟨⟨h1, h2, h3⟩, h⟩
  filter_upwards [hsample, ae_all_iff.2 bump] with x S hx
  set η := quantumCurve γ x.1 x.2 with hη
  obtain ⟨r, hr, ha, hK⟩ := exists_point S hlo hhi ht
  have hKc : IsClosed (η.η '' Icc lo hi) := (isCompact_Icc.image S.cont).isClosed
  have ho : IsOpen Away := isOpen_ne.inter (isOpen_ne_fun continuous_norm continuous_const)
  obtain ⟨k, hk, hks⟩ := pc _ (ho.sdiff hKc) sdiff_subset _ ⟨ha, hK⟩
  have hoff : ∀ b ∈ Icc lo hi, ¬ Seen k b x := by
    rintro b hb ⟨v, hv, hp⟩
    have hv' : v ∈ Icc lo hi := uIcc_subset_Icc ⟨hlo, hhi⟩ hb (Ioo_subset_Icc_self hv)
    exact (hks (subset_tsupport _ hp.ne')).2 (mem_image_of_mem _ hv')
  exact hx k ⟨r, hr, hk⟩ (hoff lo ⟨le_rfl, hlo.trans hhi⟩) (hoff hi ⟨hlo.trans hhi, le_rfl⟩)

end Product

/-! ### The clauses as a Borel set of the space filling curve and countably many points -/

/-- The points visited at two separated times. -/
def Two : Set (Contour × ℂ) :=
  ⋃ (a : ℚ) (b : ℚ) (c : ℚ) (d : ℚ) (_ : a < b ∧ b < c ∧ c < d),
    {x : Contour × ℂ | x.2 ∈ S17_N7.vis (fun t => x.1.η t) a b} ∩ {x | x.2 ∈ S17_N7.vis (fun t => x.1.η t) c d}

theorem measurableSet_Two : MeasurableSet Two :=
  MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b => MeasurableSet.iUnion fun c =>
    MeasurableSet.iUnion fun d => MeasurableSet.iUnion fun _ =>
      (S17_N7.measurableSet_vis (fun (c : Contour) (t : ℚ) => c.η t)
        (fun t => S17_N7.measurable_contour_eval (t : ℝ)) a b).inter
        (S17_N7.measurableSet_vis (fun (c : Contour) (t : ℚ) => c.η t)
          (fun t => S17_N7.measurable_contour_eval (t : ℝ)) c d)

theorem notMem_Two {c : Contour} (hc : Continuous c.η) (w : ℂ) : (c, w) ∉ Two ↔ (c.η ⁻¹' {w}).Subsingleton := by
  constructor
  · intro h u hu v hv
    by_contra hne
    have key : ∀ u v : ℝ, u < v → c.η u = w → c.η v = w → (c, w) ∈ Two := by
      intro u v huv hu hv
      obtain ⟨b, hub, hbv⟩ := exists_rat_btwn huv
      obtain ⟨c', hbc, hcv⟩ := exists_rat_btwn hbv
      obtain ⟨a, -, hau⟩ := exists_rat_btwn (show u - 1 < u by linarith)
      obtain ⟨d, hvd, -⟩ := exists_rat_btwn (show v < v + 1 by linarith)
      have h1 : (a : ℝ) < b := hau.trans hub
      have h2 : (b : ℝ) < c' := hbc
      have h3 : (c' : ℝ) < d := hcv.trans hvd
      simp only [Two, mem_iUnion]
      refine ⟨a, b, c', d, ⟨by exact_mod_cast h1, by exact_mod_cast h2, by exact_mod_cast h3⟩, ?_, ?_⟩
      · show w ∈ S17_N7.vis (fun t => c.η t) a b
        rw [S17_N7.vis_eq hc h1]
        exact ⟨u, ⟨hau.le, hub.le⟩, hu⟩
      · show w ∈ S17_N7.vis (fun t => c.η t) c' d
        rw [S17_N7.vis_eq hc h3]
        exact ⟨v, ⟨hcv.le, hvd.le⟩, hv⟩
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact h (key u v h1 hu hv)
    · exact h (key v u h1 hv hu)
  · intro h hm
    simp only [Two, mem_iUnion] at hm
    obtain ⟨a, b, c', d, ⟨h1, h2, h3⟩, hx, hy⟩ := hm
    change w ∈ S17_N7.vis (fun t => c.η t) a b at hx
    change w ∈ S17_N7.vis (fun t => c.η t) c' d at hy
    rw [S17_N7.vis_eq hc (by exact_mod_cast h1)] at hx
    rw [S17_N7.vis_eq hc (by exact_mod_cast h3)] at hy
    obtain ⟨u, hu, hu'⟩ := hx
    obtain ⟨v, hv, hv'⟩ := hy
    have huv : u < v := hu.2.trans_lt ((show (b : ℝ) < c' by exact_mod_cast h2).trans_le hv.1)
    exact huv.ne (h hu' hv')

theorem eta_through {c : Contour} (hc : c.atArea) (w : ℂ) : c.η (c.through w) = w :=
  (IGBlueprint.Lib.N34_4.Trav.through_spec hc w).1

theorem exists_marksSet (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (I : Type) [Countable I] :
    ∃ B : Set (Contour × (I → ℂ)), MeasurableSet B ∧ ∀ᵐ c ∂curveLaw γ, ∀ w : I → ℂ,
      ((c, w) ∈ B ↔ Cls γ c (range fun i => c.through (w i))) := by
  obtain ⟨Fr, hFr, hfr⟩ := S18_WalkSets.exists_frontierSet γ hγ
  obtain ⟨Bt, hBt, hbt⟩ := S18_WalkSets.exists_betweenSet γ hγ
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  set W := fun (s : Side) (i : I) (p : Contour × (I → ℂ)) => S18_WalkMeas.walkFrom (γ ^ 2) s (p.1, p.2 i) with hW
  set th := fun (i : I) (p : Contour × (I → ℂ)) => IGBlueprint.Lib.N32_3Fin.fst (p.2 i) p.1 with hth
  have hpt : ∀ i, Measurable fun p : Contour × (I → ℂ) => (p.1, p.2 i) := fun i =>
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have mW : ∀ s i, Measurable (W s i) := fun s i => (S18_WalkMeas.measurable_walkFrom hk s).comp (hpt i)
  have mth : ∀ i, Measurable (th i) := fun i => S18_N8.meas_fst_joint.comp (hpt i)
  have mne : ∀ i j, MeasurableSet {p | th i p ≠ th j p} := fun i j =>
    (measurableSet_eq_fun (mth i) (mth j)).compl
  have mlt : ∀ i j, MeasurableSet {p | th i p < th j p} := fun i j => measurableSet_lt (mth i) (mth j)
  have himp : ∀ {S T : Set (Contour × (I → ℂ))}, MeasurableSet S → MeasurableSet T →
      MeasurableSet {p | p ∈ S → p ∈ T} := fun {S T} hS hT => by
    have e : {p | p ∈ S → p ∈ T} = Sᶜ ∪ T := by
      ext p
      exact imp_iff_not_or
    rw [e]
    exact hS.compl.union hT
  have hall : ∀ {J : Type} [Countable J] {S : J → Set (Contour × (I → ℂ))}, (∀ j, MeasurableSet (S j)) →
      MeasurableSet {p | ∀ j, p ∈ S j} := fun {J} _ {S} hS => by
    have e : {p | ∀ j, p ∈ S j} = ⋂ j, S j := by
      ext p
      simp
    rw [e]
    exact MeasurableSet.iInter hS
  have : Countable Side := Finite.to_countable (α := Side)
  set B1 := {p : Contour × (I → ℂ) | ∀ i, p ∈ (fun p : Contour × (I → ℂ) => (p.1, p.2 i)) ⁻¹' Twoᶜ} with hB1
  set B2 := {p : Contour × (I → ℂ) | ∀ i, p ∈ (fun p : Contour × (I → ℂ) => (p.1, p.2 i)) ⁻¹' Fr} with hB2
  set B3 := {p : Contour × (I → ℂ) | ∀ q : I × I × Side, p ∈ {p | p ∈ {p | th q.1 p ≠ th q.2.1 p} →
    p ∈ (fun p => (W q.2.2 q.1 p, W q.2.2 q.2.1 p)) ⁻¹' {r | ∃ x, IsLeast (r.1.tailPairs r.2) x}}} with hB3
  set B4 := {p : Contour × (I → ℂ) | ∀ q : I × I, p ∈ {p | p ∈ {p | th q.1 p < th q.2 p} →
    p ∈ (fun p : Contour × (I → ℂ) => (p.1, p.2 q.1, p.2 q.2)) ⁻¹' Bt}} with hB4
  set B5 := {p : Contour × (I → ℂ) | ∀ q : I × I × I × Side, p ∈ {p | p ∈ {p | th q.1 p < th q.2.1 p} →
    p ∈ {p | p ∈ {p | th q.2.1 p < th q.2.2.1 p} → p ∈ (fun p => (W q.2.2.2 q.1 p, W q.2.2.2 q.2.2.1 p,
      W q.2.2.2 q.2.1 p)) ⁻¹' {r : Curve × Curve × Curve | r.1.run (r.1.merger r.2.1).1 ∈ r.2.2.trace}}}} with hB5
  set B6 := {p : Contour × (I → ℂ) | γ ^ 2 ≤ 2 → p ∈ {p | ∀ q : I × I × Side, p ∈
    (W q.2.2 q.1) ⁻¹' {A : Curve | A.Simple} ∩ (fun p => (W q.2.2 q.1 p, W q.2.2.opp q.2.1 p)) ⁻¹'
      {r : Curve × Curve | Disjoint r.1.openTrace r.2.openTrace}}} with hB6
  set B7 := {p : Contour × (I → ℂ) | γ ^ 2 ≤ 2 → p ∈ {p | ∀ q : I × I × Side, p ∈ {p | p ∈ {p | th q.1 p ≠ th q.2.1 p} →
    p ∈ (fun p => (W q.2.2 q.1 p, W q.2.2 q.2.1 p)) ⁻¹' {r : Curve × Curve |
      Disjoint (r.1.run '' Ico 0 (r.1.merger r.2).1) (r.2.run '' Ico 0 (r.1.merger r.2).2)}}}} with hB7
  have m1 : MeasurableSet B1 := hall fun i => measurableSet_Two.compl.preimage (hpt i)
  have m2 : MeasurableSet B2 := hall fun i => hFr.preimage (hpt i)
  have m3 : MeasurableSet B3 := hall fun q => himp (mne _ _)
    (S18_N6.measurableSet_hasLeast.preimage ((mW _ _).prodMk (mW _ _)))
  have m4 : MeasurableSet B4 := hall fun q => himp (mlt _ _) (hBt.preimage (measurable_fst.prodMk
    (((measurable_pi_apply q.1).comp measurable_snd).prodMk ((measurable_pi_apply q.2).comp measurable_snd))))
  have m5 : MeasurableSet B5 := hall fun q => himp (mlt _ _) (himp (mlt _ _)
    (S18_WalkSets.measurableSet_through.preimage ((mW _ _).prodMk ((mW _ _).prodMk (mW _ _)))))
  have m6 : MeasurableSet B6 := by
    by_cases h2 : γ ^ 2 ≤ 2
    · simp only [hB6, h2, true_implies]
      exact hall fun q => (S18_WalkSets.measurableSet_simple.preimage (mW _ _)).inter
        (S18_WalkSets.measurableSet_disjOpen.preimage ((mW _ _).prodMk (mW _ _)))
    · simp only [hB6, h2, false_implies]
      exact MeasurableSet.const _
  have m7 : MeasurableSet B7 := by
    by_cases h2 : γ ^ 2 ≤ 2
    · simp only [hB7, h2, true_implies]
      exact hall fun q => himp (mne _ _)
        (S18_WalkSets.measurableSet_disjInitial.preimage ((mW _ _).prodMk (mW _ _)))
    · simp only [hB7, h2, false_implies]
      exact MeasurableSet.const _
  have mm : Measurable fun p : Curve × Curve => (p.1.merger p.2).1 :=
    measurable_fst.comp IGBlueprint.Lib.CurveMeas.measurable_merger
  set B8 := {p : Contour × (I → ℂ) | ∀ q : I × I × I × Side, p ∈ {p | p ∈ {p | th q.1 p < th q.2.1 p} →
    p ∈ {p | p ∈ {p | th q.2.1 p < th q.2.2.1 p} → p ∈ {p | ((W q.2.2.2 q.1 p).merger (W q.2.2.2 q.2.1 p)).1 ≤
      ((W q.2.2.2 q.1 p).merger (W q.2.2.2 q.2.2.1 p)).1}}}} with hB8
  have mg : ∀ (s s' : Side) (i j : I), Measurable fun p => ((W s i p).merger (W s' j p)).1 := fun s s' i j => by
    have h := mm.comp ((mW s i).prodMk (mW s' j))
    exact h
  have m8 : MeasurableSet B8 := hall fun q => himp (mlt _ _) (himp (mlt _ _) (by
    have h := measurableSet_le (mg q.2.2.2 q.2.2.2 q.1 q.2.1) (mg q.2.2.2 q.2.2.2 q.1 q.2.2.1)
    exact h))
  refine ⟨B1 ∩ B2 ∩ B3 ∩ B4 ∩ B5 ∩ B6 ∩ B7 ∩ B8,
    ((((((m1.inter m2).inter m3).inter m4).inter m5).inter m6).inter m7).inter m8, ?_⟩
  filter_upwards [hfr, hbt, S18_WalkMeas.walkFrom_eq hγ, S18_WalkSets.ae_good hγ] with c h1 h2 h3 h4 w
  have hat := h4.1
  have e1 : ∀ i, th i (c, w) = c.through (w i) := fun i => S18_WalkSets.fst_eq hat (w i)
  have eW : ∀ s i, W s i (c, w) = walk (γ ^ 2) c (c.through (w i)) s := fun s i => h3 (w i) s
  have hsing : ∀ i, ((c, w i) ∉ Two ↔ c.η ⁻¹' {c.η (c.through (w i))} = {c.through (w i)}) := fun i => by
    rw [notMem_Two hat.1.1, eta_through hat]
    constructor
    · intro h
      exact h.eq_singleton_of_mem (eta_through hat _)
    · intro h
      rw [h]
      exact subsingleton_singleton
  have eord : (c, w) ∈ B8 ↔ Ord γ c (range fun i => c.through (w i)) := by
    constructor
    · intro b8
      refine forall_mem_range.2 fun i => forall_mem_range.2 fun j => forall_mem_range.2 fun k hij hjk s => ?_
      have := b8 (i, j, k, s) (by show th i (c, w) < th j (c, w); rwa [e1, e1])
        (by show th j (c, w) < th k (c, w); rwa [e1, e1])
      change ((W s i (c, w)).merger (W s j (c, w))).1 ≤ ((W s i (c, w)).merger (W s k (c, w))).1 at this
      rwa [eW, eW, eW] at this
    · rintro H ⟨i, j, k, s⟩ hij hjk
      change th i (c, w) < th j (c, w) at hij
      change th j (c, w) < th k (c, w) at hjk
      rw [e1, e1] at hij hjk
      show ((W s i (c, w)).merger (W s j (c, w))).1 ≤ ((W s i (c, w)).merger (W s k (c, w))).1
      rw [eW, eW, eW]
      exact H _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩ hij hjk s
  have emem : ((c, w) ∈ B1 ∩ B2 ∩ B3 ∩ B4 ∩ B5 ∩ B6 ∩ B7 ∩ B8) ↔
      ((c, w) ∈ B1 ∧ (c, w) ∈ B2 ∧ (c, w) ∈ B3 ∧ (c, w) ∈ B4 ∧ (c, w) ∈ B5 ∧ (c, w) ∈ B6 ∧ (c, w) ∈ B7) ∧
        (c, w) ∈ B8 := by
    simp only [mem_inter_iff, and_assoc]
  rw [emem]
  refine and_congr ?_ eord
  constructor
  · rintro ⟨b1, b2, b3, b4, b5, b6, b7⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact forall_mem_range.2 fun i => (hsing i).1 (b1 i)
    · exact forall_mem_range.2 fun i => (h1 (w i)).1 (b2 i)
    · refine forall_mem_range.2 fun i => forall_mem_range.2 fun j hij s => ?_
      have := b3 (i, j, s) (by show th i (c, w) ≠ th j (c, w); rwa [e1, e1])
      change ∃ x, IsLeast ((W s i (c, w)).tailPairs (W s j (c, w))) x at this
      rw [eW, eW] at this
      exact Classical.epsilon_spec this
    · refine forall_mem_range.2 fun i => forall_mem_range.2 fun j hij => ?_
      exact (h2 (w i) (w j) hij).1 (b4 (i, j) (by show th i (c, w) < th j (c, w); rwa [e1, e1]))
    · refine forall_mem_range.2 fun i => forall_mem_range.2 fun j => forall_mem_range.2 fun k hij hjk s => ?_
      have := b5 (i, j, k, s) (by show th i (c, w) < th j (c, w); rwa [e1, e1])
        (by show th j (c, w) < th k (c, w); rwa [e1, e1])
      change (W s i (c, w)).run ((W s i (c, w)).merger (W s k (c, w))).1 ∈ (W s j (c, w)).trace at this
      rwa [eW, eW, eW] at this
    · intro hg
      refine forall_mem_range.2 fun i => forall_mem_range.2 fun j s => ?_
      have := b6 hg (i, j, s)
      change (W s i (c, w)).Simple ∧ Disjoint (W s i (c, w)).openTrace (W s.opp j (c, w)).openTrace at this
      rwa [eW, eW] at this
    · intro hg
      refine forall_mem_range.2 fun i => forall_mem_range.2 fun j hij s => ?_
      have := b7 hg (i, j, s) (by show th i (c, w) ≠ th j (c, w); rwa [e1, e1])
      change Disjoint ((W s i (c, w)).run '' Ico 0 ((W s i (c, w)).merger (W s j (c, w))).1)
        ((W s j (c, w)).run '' Ico 0 ((W s i (c, w)).merger (W s j (c, w))).2) at this
      rwa [eW, eW] at this
  · intro H
    have m : ∀ i, c.through (w i) ∈ range fun i => c.through (w i) := fun i => ⟨i, rfl⟩
    refine ⟨fun i => (hsing i).2 (H.single _ (m i)), fun i => (h1 (w i)).2 (H.frontier _ (m i)), ?_, ?_, ?_, ?_, ?_⟩
    · rintro ⟨i, j, s⟩ hij
      change th i (c, w) ≠ th j (c, w) at hij
      rw [e1, e1] at hij
      show ∃ x, IsLeast ((W s i (c, w)).tailPairs (W s j (c, w))) x
      rw [eW, eW]
      exact ⟨_, H.merge _ (m i) _ (m j) hij s⟩
    · rintro ⟨i, j⟩ hij
      change th i (c, w) < th j (c, w) at hij
      rw [e1, e1] at hij
      exact (h2 (w i) (w j) hij).2 (H.between _ (m i) _ (m j) hij)
    · rintro ⟨i, j, k, s⟩ hij hjk
      change th i (c, w) < th j (c, w) at hij
      change th j (c, w) < th k (c, w) at hjk
      rw [e1, e1] at hij hjk
      show (W s i (c, w)).run ((W s i (c, w)).merger (W s k (c, w))).1 ∈ (W s j (c, w)).trace
      rw [eW, eW, eW]
      exact H.through _ (m i) _ (m j) _ (m k) hij hjk s
    · rintro hg ⟨i, j, s⟩
      show (W s i (c, w)).Simple ∧ Disjoint (W s i (c, w)).openTrace (W s.opp j (c, w)).openTrace
      rw [eW, eW]
      exact H.low hg _ (m i) _ (m j) s
    · rintro hg ⟨i, j, s⟩ hij
      change th i (c, w) ≠ th j (c, w) at hij
      rw [e1, e1] at hij
      show Disjoint ((W s i (c, w)).run '' Ico 0 ((W s i (c, w)).merger (W s j (c, w))).1)
        ((W s j (c, w)).run '' Ico 0 ((W s i (c, w)).merger (W s j (c, w))).2)
      rw [eW, eW]
      exact H.lowMerge hg _ (m i) _ (m j) hij s

/-! ### The induction over the fixed times -/

theorem marks_mono {γ : ℝ} {c : Contour} {S S' : Set ℝ} (h : S' ⊆ S) (H : MarksGood γ c S) : MarksGood γ c S' :=
  ⟨fun t ht => H.single t (h ht), fun t ht => H.frontier t (h ht), fun s hs t ht => H.merge s (h hs) t (h ht),
    fun s hs t ht => H.between s (h hs) t (h ht),
    fun s hs u hu t ht => H.through s (h hs) u (h hu) t (h ht),
    fun g s hs t ht => H.low g s (h hs) t (h ht), fun g s hs t ht => H.lowMerge g s (h hs) t (h ht)⟩

/-- The clauses concern at most three times. -/
theorem marks_of_three {γ : ℝ} {c : Contour} {S : Set ℝ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∃ S', a ∈ S' ∧ b ∈ S' ∧ d ∈ S' ∧ MarksGood γ c S') : MarksGood γ c S := by
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_, fun s hs u hu t ht => ?_,
    fun g s hs t ht => ?_, fun g s hs t ht => ?_⟩
  · obtain ⟨S', a, -, -, H⟩ := h t ht t ht t ht
    exact H.single t a
  · obtain ⟨S', a, -, -, H⟩ := h t ht t ht t ht
    exact H.frontier t a
  · obtain ⟨S', a, b, -, H⟩ := h s hs t ht t ht
    exact H.merge s a t b
  · obtain ⟨S', a, b, -, H⟩ := h s hs t ht t ht
    exact H.between s a t b
  · obtain ⟨S', a, b, d, H⟩ := h s hs u hu t ht
    exact H.through s a u b t d
  · obtain ⟨S', a, b, -, H⟩ := h s hs t ht t ht
    exact H.low g s a t b
  · obtain ⟨S', a, b, -, H⟩ := h s hs t ht t ht
    exact H.lowMerge g s a t b

theorem cls_mono {γ : ℝ} {c : Contour} {S S' : Set ℝ} (h : S' ⊆ S) (H : Cls γ c S) : Cls γ c S' :=
  ⟨marks_mono h H.1, fun a ha u hu t ht => H.2 a (h ha) u (h hu) t (h ht)⟩

theorem cls_of_three {γ : ℝ} {c : Contour} {S : Set ℝ}
    (h : ∀ a ∈ S, ∀ b ∈ S, ∀ d ∈ S, ∃ S', a ∈ S' ∧ b ∈ S' ∧ d ∈ S' ∧ Cls γ c S') : Cls γ c S := by
  refine ⟨marks_of_three fun a ha b hb d hd => ?_, fun a ha u hu t ht => ?_⟩
  · obtain ⟨S', h1, h2, h3, H⟩ := h a ha b hb d hd
    exact ⟨S', h1, h2, h3, H.1⟩
  · obtain ⟨S', h1, h2, h3, H⟩ := h a ha u hu t ht
    exact H.2 a h1 u h2 t h3

section Product2

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2) [IsProbabilityMeasure (coneField γ (4 - γ ^ 2))]
  [IsProbabilityMeasure (curveLaw γ)] (z : ℕ → ℂ)

include hγ in
/-- The clauses at the marked, finitely many fixed and `n` typical times form a null measurable set. -/
theorem cl_meas (A : Finset ℝ) (n : ℕ) :
    NullMeasurableSet {x : PlaneField × Contour | ∀ᵐ s : Fin n → ℝ, Cl γ z x ((A : Set ℝ) ∪ range s)}
      ((coneField γ (4 - γ ^ 2)).prod (curveLaw γ)) := by
  set P := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := canon γ
  obtain ⟨B, hB, hBae⟩ := exists_marksSet γ hγ (ℕ ⊕ A ⊕ Fin n)
  set q := fun x : PlaneField × Contour => S17_N7.qc γ x.1 x.2 with hq
  have mq : ∀ {α : Type} [MeasurableSpace α] (f : α → PlaneField × Contour) (u : α → ℝ), Measurable f →
      Measurable u → Measurable fun a => (q (f a)).η (u a) := fun {α} _ f u hf hu =>
    S17_N7.measurable_qc_eval hγ (fun a => (f a).1) (fun a => (f a).2) (measurable_fst.comp hf)
      (measurable_snd.comp hf) u hu
  set e := fun (p : (PlaneField × Contour) × (Fin n → ℝ)) (i : ℕ ⊕ A ⊕ Fin n) =>
    Sum.elim (fun m => z m) (Sum.elim (fun a : A => (q p.1).η a) (fun j => (q p.1).η (p.2 j))) i with he
  have me : Measurable e := by
    refine measurable_pi_iff.2 fun i => ?_
    rcases i with m | a | j
    · exact measurable_const
    · exact mq _ _ measurable_fst measurable_const
    · exact mq _ _ measurable_fst ((measurable_pi_apply j).comp measurable_snd)
  set Φ := fun p : (PlaneField × Contour) × (Fin n → ℝ) => (p.1.2, e p) with hΦ
  have mΦ : Measurable Φ := (measurable_snd.comp measurable_fst).prodMk me
  have hcurve : ∀ᵐ x ∂P, x.2.atArea ∧ ∀ w : ℕ ⊕ A ⊕ Fin n → ℂ,
      ((x.2, w) ∈ B ↔ Cls γ x.2 (range fun i => x.2.through (w i))) := by
    refine ae_of_ae_map (p := fun c : Contour => c.atArea ∧ ∀ w : ℕ ⊕ A ⊕ Fin n → ℂ,
      ((c, w) ∈ B ↔ Cls γ c (range fun i => c.through (w i)))) hC.curve.1 ?_
    rw [hC.curve.2]
    exact ((S18_WalkSets.ae_good hγ).mono fun _ h => h.1).and hBae
  have key : ∀ᵐ x ∂P, ∀ s : Fin n → ℝ, (Cl γ z x ((A : Set ℝ) ∪ range s) ↔ Φ (x, s) ∈ B) := by
    filter_upwards [hcurve, ae_sample γ hγ P _ _ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P _ _ hC] with x hx S hq s
    obtain ⟨hat, hb⟩ := hx
    have hg : S17_N7.Good γ x.1 x.2 := by
      obtain ⟨-, -, -, -, -, τ, hτ, -, -⟩ := hq
      exact ⟨hat.1, τ, hτ⟩
    obtain ⟨σ, hσ0, hσ⟩ := S.base
    set η := quantumCurve γ x.1 x.2 with hη
    have hηe : η = retime x.2 σ.symm := by
      have : (retime x.2 σ.symm).η = η.η := by
        funext v
        have := congrFun (congrArg Contour.η hσ) (σ.symm v)
        simpa [retime] using this
      calc η = ⟨η.η⟩ := rfl
        _ = ⟨(retime x.2 σ.symm).η⟩ := by rw [this]
        _ = retime x.2 σ.symm := rfl
    set τ := Sum.elim (fun m => η.through (z m)) (Sum.elim (fun a : A => (a : ℝ)) s) with hτ
    have hrange : markTimes η z ∪ ((A : Set ℝ) ∪ range s) = range τ := by
      rw [hτ, Sum.elim_range, Sum.elim_range]
      congr 2
      ext v
      simp
    have hσ0' : σ.symm 0 = 0 := by
      conv_lhs => rw [← hσ0]
      exact σ.symm_apply_apply 0
    have hthr : ∀ m, η.η (η.through (z m)) = z m := fun m => by
      rw [hηe, through_retime x.2 σ.symm hσ0', σ.symm_symm]
      show x.2.η (σ.symm (σ (x.2.through (z m)))) = z m
      rw [σ.symm_apply_apply, eta_through hat]
    have hpt : ∀ i, x.2.η (σ.symm (τ i)) = e (x, s) i := by
      intro i
      have h1 : x.2.η (σ.symm (τ i)) = η.η (τ i) := by
        rw [hηe]
        rfl
      rw [h1]
      have hqe : q x = η := S17_N7.qc_good hg
      rcases i with m | a | j
      · exact hthr m
      · show η.η a = (q x).η a
        rw [hqe]
      · show η.η (s j) = (q x).η (s j)
        rw [hqe]
    have hw : ∀ (t : ℝ) (i : Side), walk (γ ^ 2) (retime x.2 σ.symm) t i = walk (γ ^ 2) x.2 (σ.symm t) i :=
      fun t i => MoT.Sfc.walk_retime _ hat.2.2 σ.symm t i
    have e1 : Cl γ z x ((A : Set ℝ) ∪ range s) ↔ Cls γ x.2 (range fun i => σ.symm (τ i)) := by
      unfold Cl
      rw [← hη, hrange, hηe, cls_retime γ x.2 σ.symm _ hw, ← range_comp]
      rfl
    rw [e1]
    show _ ↔ (x.2, e (x, s)) ∈ B
    rw [hb]
    have e2 : (fun i => x.2.through (e (x, s) i)) = fun i => x.2.through (x.2.η (σ.symm (τ i))) := by
      funext i
      rw [hpt]
    rw [e2]
    have same : (∀ i, x.2.through (x.2.η (σ.symm (τ i))) = σ.symm (τ i)) →
        (range fun i => x.2.through (x.2.η (σ.symm (τ i)))) = range fun i => σ.symm (τ i) :=
      fun h => congrArg range (funext h)
    constructor
    · intro H
      rw [same fun i => ?_]
      · exact H
      have h1 := H.1.single _ (mem_range_self i)
      show sInf (x.2.η ⁻¹' {x.2.η (σ.symm (τ i))}) = _
      rw [h1, csInf_singleton]
    · intro H
      rw [same fun i => ?_] at H
      · exact H
      have h1 := H.1.single _ (mem_range_self i)
      rw [eta_through hat] at h1
      have h2 : σ.symm (τ i) ∈ x.2.η ⁻¹' {x.2.η (σ.symm (τ i))} := rfl
      rw [h1] at h2
      exact (mem_singleton_iff.1 h2).symm
  have hE : NullMeasurableSet {p : (PlaneField × Contour) × (Fin n → ℝ) | Cl γ z p.1 ((A : Set ℝ) ∪ range p.2)}
      (P.prod volume) := by
    refine (hB.preimage mΦ).nullMeasurableSet.congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae key] with p hp
    exact (hp p.2).symm
  obtain ⟨E', -, hE', heq⟩ := hE.exists_measurable_subset_ae_eq
  have hm : MeasurableSet {x : PlaneField × Contour | volume (Prod.mk x ⁻¹' E'ᶜ) = 0} :=
    measurableSet_eq_fun (measurable_measure_prodMk_left hE'.compl) measurable_const
  refine hm.nullMeasurableSet.congr (eventuallyEqSet_iff.2 ?_)
  have h2 := Measure.ae_ae_of_ae_prod (eventuallyEqSet_iff.1 heq)
  filter_upwards [h2] with x hx
  show volume (Prod.mk x ⁻¹' E'ᶜ) = 0 ↔ ∀ᵐ s : Fin n → ℝ, Cl γ z x ((A : Set ℝ) ∪ range s)
  rw [← Filter.eventually_congr hx]
  exact (ae_iff (μ := volume) (p := fun s => (x, s) ∈ E')).symm

include hγ in
/-- The clauses at the marked, finitely many fixed nonzero and almost every `n` further times. -/
theorem fixed (htyp : ∀ n : ℕ, ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ s : Fin n → ℝ,
      Cl γ z x (range s)) (F : Finset ℝ) (h0 : (0 : ℝ) ∉ F) (n : ℕ) :
    ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ s : Fin n → ℝ, Cl γ z x ((F : Set ℝ) ∪ range s) := by
  induction F using Finset.strongInduction generalizing n with
  | _ F IH =>
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simpa only [Finset.coe_empty, empty_union] using htyp n
    -- the time to be fixed is an extreme one, beyond the others and `0`
    obtain ⟨t, htF, hfar⟩ : ∃ t ∈ F, t ∉ Icc ((insert (0 : ℝ) (F.erase t)).min' (Finset.insert_nonempty _ _))
        ((insert (0 : ℝ) (F.erase t)).max' (Finset.insert_nonempty _ _)) := by
      rcases lt_or_ge 0 (F.max' hF) with h | h
      · refine ⟨_, F.max'_mem hF, fun ht => ?_⟩
        refine ht.2.not_gt ((Finset.max'_lt_iff _ _).2 fun v hv => ?_)
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact h
        · obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
          exact lt_of_le_of_ne (F.le_max' v hv) hne
      · refine ⟨_, F.min'_mem hF, fun ht => ?_⟩
        refine ht.1.not_gt ((Finset.lt_min'_iff _ _).2 fun v hv => ?_)
        rcases Finset.mem_insert.1 hv with rfl | hv
        · exact lt_of_le_of_ne ((F.le_max' _ (F.min'_mem hF)).trans h) fun e => h0 (e ▸ F.min'_mem hF)
        · obtain ⟨hne, hv⟩ := Finset.mem_erase.1 hv
          exact lt_of_le_of_ne (F.min'_le v hv) hne.symm
    set G := F.erase t with hG
    set lo := (insert (0 : ℝ) G).min' (Finset.insert_nonempty _ _) with hlo
    set hi := (insert (0 : ℝ) G).max' (Finset.insert_nonempty _ _) with hhi
    have hFG : ∀ s : Set ℝ, (F : Set ℝ) ∪ s = insert t ((G : Set ℝ) ∪ s) := fun s => by
      rw [← insert_union, hG, ← Finset.coe_insert, Finset.insert_erase htF]
    have H := IH G (Finset.erase_ssubset htF) (fun h => h0 (Finset.mem_of_mem_erase h)) (n + 1)
    have H' : ∀ᵐ x ∂(coneField γ (4 - γ ^ 2)).prod (curveLaw γ), ∀ᵐ u : ℝ, ∀ᵐ s : Fin n → ℝ,
        Cl γ z x (insert u ((G : Set ℝ) ∪ range s)) := by
      filter_upwards [H] with x hx
      have hmp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm _
      have h1 := Measure.ae_ae_of_ae_prod (μ := volume) (ν := volume)
        (p := fun p : ℝ × (Fin n → ℝ) => Cl γ z x ((G : Set ℝ) ∪ range (Fin.insertNth 0 p.1 p.2)))
        (hmp.quasiMeasurePreserving.ae hx)
      filter_upwards [h1] with u hu
      filter_upwards [hu] with s hs
      rwa [Fin.insertNth_zero', Fin.range_cons, union_insert] at hs
    have hm := cl_meas γ hγ z F n
    simp only [hFG] at hm ⊢
    refine move γ hγ z G (lo := lo) (hi := hi) (t := t) (Finset.min'_le _ _ (Finset.mem_insert_self _ _))
      (Finset.le_max' _ _ (Finset.mem_insert_self _ _)) (fun v hv => ?_) hfar n H' hm
    exact ⟨Finset.min'_le _ _ (Finset.mem_insert_of_mem hv), Finset.le_max' _ _ (Finset.mem_insert_of_mem hv)⟩

end Product2

/-- **18.N18.6 at countably many fixed times**, except the matching of the lengths, together with the order of the
mergers: at the marked times, the fixed times `T` and almost every `n` further times. -/
theorem n18_6_fixed {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (P : Measure Ω)
    (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, MarksGood γ (η x) (markTimes (η x) z ∪ range T ∪ range s) ∧
      ∀ a ∈ markTimes (η x) z ∪ range T ∪ range s, ∀ u ∈ markTimes (η x) z ∪ range T ∪ range s,
        ∀ t ∈ markTimes (η x) z ∪ range T ∪ range s, a < u → u < t → ∀ i : Side,
          let A := walk (γ ^ 2) (η x) a i
          let B := walk (γ ^ 2) (η x) t i
          let C := walk (γ ^ 2) (η x) u i
          (A.merger C).1 ≤ (A.merger B).1 := by
  intro η
  have := hC.prob
  have hfield : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := ⟨by
    rw [← hC.field.2, Measure.map_apply_of_aemeasurable hC.field.1 .univ, preimage_univ, measure_univ]⟩
  have hcurve : IsProbabilityMeasure (curveLaw γ) := ⟨by
    rw [← hC.curve.2, Measure.map_apply_of_aemeasurable hC.curve.1 .univ, preimage_univ, measure_univ]⟩
  set μ := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hμ
  have hXm : AEMeasurable (fun x => (h x, ξ x)) P := hC.field.1.prodMk hC.curve.1
  have hlaw : P.map (fun x => (h x, ξ x)) = μ := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  have htyp : ∀ (z : ℕ → ℂ) (n : ℕ), ∀ᵐ x ∂μ, ∀ᵐ s : Fin n → ℝ, Cl γ z x (range s) := fun z n => by
    filter_upwards [marks_typical γ hγ μ _ _ (canon γ) z n, merger_order_typical γ hγ μ _ _ (canon γ) z n]
      with x h1 h2
    filter_upwards [h1, h2] with s hs hs'
    exact ⟨hs, hs'⟩
  -- `0` is made a marked time
  set z' : ℕ → ℂ := fun m => Nat.casesOn m 0 z with hz'
  have main : ∀ᵐ x ∂μ, ∀ᵐ s : Fin n → ℝ,
      Cl γ z x (range T ∪ range s) := by
    have H : ∀ᵐ x ∂μ, ∀ q : ℕ × ℕ × ℕ, ∀ᵐ s : Fin n → ℝ,
        Cl γ z' x ((({T q.1, T q.2.1, T q.2.2} : Finset ℝ).erase 0 : Set ℝ) ∪ range s) :=
      ae_all_iff.2 fun q => fixed γ hγ z' (htyp z') _ (Finset.notMem_erase _ _) n
    filter_upwards [H, ae_sample γ hγ μ _ _ (canon γ)] with x hx S
    filter_upwards [ae_all_iff.2 hx] with s hs
    unfold Cl at hs ⊢
    set η₀ := quantumCurve γ x.1 x.2 with hη
    have h0 : (0 : ℝ) ∈ markTimes η₀ z' := by
      refine ⟨0, ?_⟩
      have h1 : (0 : ℝ) ∈ η₀.η ⁻¹' {0} := S.zero
      rw [S.mark] at h1
      exact (mem_singleton_iff.1 h1).symm
    have hsub : markTimes η₀ z ⊆ markTimes η₀ z' := by
      rintro _ ⟨m, rfl⟩
      exact ⟨m + 1, rfl⟩
    have hone : ∀ a ∈ markTimes η₀ z ∪ (range T ∪ range s), ∃ i : ℕ,
        a ∈ markTimes η₀ z ∪ range s ∨ a = T i := by
      rintro a (ha | ⟨i, rfl⟩ | ha)
      · exact ⟨0, Or.inl (Or.inl ha)⟩
      · exact ⟨i, Or.inr rfl⟩
      · exact ⟨0, Or.inl (Or.inr ha)⟩
    refine cls_of_three fun a ha b hb d hd => ?_
    obtain ⟨i, hi⟩ := hone a ha
    obtain ⟨j, hj⟩ := hone b hb
    obtain ⟨k, hk⟩ := hone d hd
    have mem : ∀ v, ∀ l : ℕ, (v ∈ markTimes η₀ z ∪ range s ∨ v = T l) → T l ∈ ({T i, T j, T k} : Finset ℝ) →
        v ∈ markTimes η₀ z' ∪ ((({T i, T j, T k} : Finset ℝ).erase 0 : Set ℝ) ∪ range s) := by
      rintro v l (hv | rfl) hl
      · rcases hv with hv | hv
        · exact Or.inl (hsub hv)
        · exact Or.inr (Or.inr hv)
      · by_cases hv0 : T l = 0
        · rw [hv0]
          exact Or.inl h0
        · exact Or.inr (Or.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hv0, hl⟩)))
    exact ⟨_, mem a i hi (by simp), mem b j hj (by simp), mem d k hk (by simp), hs (i, j, k)⟩
  rw [← hlaw] at main
  filter_upwards [ae_of_ae_map hXm main] with x hx
  filter_upwards [hx] with s hs
  unfold Cl at hs
  rw [← union_assoc] at hs
  exact hs

end MoT.Pf.S18_N6fix
