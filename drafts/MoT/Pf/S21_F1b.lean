import MoT.Pf.S21_F1a
import MoT.Pf.S17_N1a
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N1_1Join
import IGBlueprint.Lib.N30_1ArcSphereChart

/-!
# The finite partition of time: the deterministic part

`partA`: the clauses (a) to (c) from the facts on the contour. `two_of_arc`: the two cells at a point near which the cuts are
one arc. `arc_of_walks`: the cuts are one arc near a regular point, from the facts on the walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S21_F1

/-! ### The cells -/

/-- A proper curve is a closed map. -/
theorem isClosedMap_eta {c : Contour} (h : c.proper) : IsClosedMap c.η := by
  have key : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
    intro l hl
    rw [hasBasis_cocompact.tendsto_right_iff]
    intro K hK
    have hb : ((OnePoint.some '' Kᶜ ∪ {OnePoint.infty}) : Set Sph) ∈ 𝓝 (OnePoint.infty : Sph) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem (i := K) ⟨hK.isClosed, hK⟩
    filter_upwards [hl hb] with x hx
    rcases hx with ⟨y, hy, e⟩ | e
    · rwa [OnePoint.coe_injective (e : (y : Sph) = (c.η x : Sph))] at hy
    · exact absurd e (OnePoint.coe_ne_infty (c.η x))
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨h.1, ?_⟩).isClosedMap
  rw [cocompact_eq_atBot_atTop]
  exact tendsto_sup.2 ⟨key _ h.2.1, key _ h.2.2⟩

variable {m : ℕ} {t : Fin m → ℝ}

theorem isClosed_cellTimes (j : Fin (m + 1)) : IsClosed (cellTimes t j) := by
  simp only [cellTimes, ofPred_forall, ofPred_and]
  exact isClosed_iInter fun i => (isClosed_iInter fun _ => isClosed_le continuous_const continuous_id).inter
    (isClosed_iInter fun _ => isClosed_le continuous_id continuous_const)

theorem exists_cellTimes (ht : Monotone t) (s : ℝ) :
    ∃ j, s ∈ cellTimes t j ∧ ∀ i : Fin m, s ≤ t i → j ≤ i.castSucc := by
  by_cases h : (Finset.univ.filter fun i : Fin m => s ≤ t i).Nonempty
  · set i₀ := (Finset.univ.filter fun i : Fin m => s ≤ t i).min' h with hi₀
    have h₀ : s ≤ t i₀ := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
    have hle : ∀ i, s ≤ t i → i₀ ≤ i := fun i hi =>
      Finset.min'_le _ i (by simp [hi])
    refine ⟨i₀.castSucc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩, fun i hi => Fin.castSucc_le_castSucc_iff.2 (hle i hi)⟩
    · by_contra hc
      exact (Fin.castSucc_lt_castSucc_iff.1 hi).not_ge (hle i (not_le.1 hc).le)
    · exact h₀.trans (ht (Fin.castSucc_le_castSucc_iff.1 hi))
  · have h' : ∀ i, ¬ s ≤ t i := fun i hi => h ⟨i, by simp [hi]⟩
    exact ⟨Fin.last m, fun i => ⟨fun _ => (not_le.1 (h' i)).le, fun hi => absurd hi (Fin.castSucc_lt_last i).not_ge⟩,
      fun i hi => absurd hi (h' i)⟩

theorem cellTimes_shape (ht : StrictMono t) (j : Fin (m + 1)) :
    cellTimes t j = univ ∨ (∃ b, cellTimes t j = Iic b) ∨ (∃ a, cellTimes t j = Ici a) ∨
      ∃ a b, a < b ∧ cellTimes t j = Icc a b := by
  have hj := j.isLt
  have low : ∀ (h : 0 < j.val) (s : ℝ), (∀ i : Fin m, i.castSucc < j → t i ≤ s) ↔ t ⟨j.val - 1, by omega⟩ ≤ s := by
    refine fun h s => ⟨fun H => H _ (show j.val - 1 < j.val by omega), fun H i hi => (ht.monotone ?_).trans H⟩
    have : i.val < j.val := by simpa [Fin.lt_def] using hi
    exact Fin.le_def.2 (by simp; omega)
  have high : ∀ (h : j.val < m) (s : ℝ), (∀ i : Fin m, j ≤ i.castSucc → s ≤ t i) ↔ s ≤ t ⟨j.val, h⟩ := by
    refine fun h s => ⟨fun H => H _ (Fin.le_def.2 (by simp)), fun H i hi => H.trans (ht.monotone ?_)⟩
    have : j.val ≤ i.val := by simpa [Fin.le_def] using hi
    exact Fin.le_def.2 this
  have low0 : j.val = 0 → ∀ (s : ℝ) (i : Fin m), i.castSucc < j → t i ≤ s := fun h s i hi => by
    have : i.val < j.val := by simpa [Fin.lt_def] using hi
    omega
  have high0 : j.val = m → ∀ (s : ℝ) (i : Fin m), j ≤ i.castSucc → s ≤ t i := fun h s i hi => by
    have : j.val ≤ i.val := by simpa [Fin.le_def] using hi
    have := i.isLt
    omega
  have mem : ∀ s, s ∈ cellTimes t j ↔
      (∀ i : Fin m, i.castSucc < j → t i ≤ s) ∧ ∀ i : Fin m, j ≤ i.castSucc → s ≤ t i :=
    fun s => forall_and
  rcases Nat.eq_zero_or_pos j.val with h0 | h0
  · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with hm | hm
    · exact Or.inl (eq_univ_of_forall fun s => (mem s).2 ⟨low0 h0 s, high0 hm s⟩)
    · refine Or.inr (Or.inl ⟨t ⟨j.val, hm⟩, Set.ext fun s => ?_⟩)
      rw [mem, high hm, mem_Iic]
      exact and_iff_right (low0 h0 s)
  · rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with hm | hm
    · refine Or.inr (Or.inr (Or.inl ⟨t ⟨j.val - 1, by omega⟩, Set.ext fun s => ?_⟩))
      rw [mem, low h0, mem_Ici]
      exact and_iff_left (high0 hm s)
    · refine Or.inr (Or.inr (Or.inr ⟨t ⟨j.val - 1, by omega⟩, t ⟨j.val, hm⟩, ht (show j.val - 1 < j.val by omega),
        Set.ext fun s => ?_⟩))
      rw [mem, low h0, high hm, mem_Icc]

theorem cell_past {c : Contour} {j : Fin (m + 1)} {i : Fin m} (h : j ≤ i.castSucc) : cell c t j ⊆ past c (t i) :=
  image_mono fun _ hs => (hs i).2 h

theorem cell_future {c : Contour} {j : Fin (m + 1)} {i : Fin m} (h : i.castSucc < j) : cell c t j ⊆ future c (t i) :=
  image_mono fun _ hs => (hs i).1 h

/-- The clauses (a) to (c). -/
structure PartA (c : Contour) (t : Fin m → ℝ) : Prop where
  closed : ∀ j, IsClosed (cell c t j)
  regular : ∀ j, cell c t j = closure (interior (cell c t j))
  cover : ⋃ j, cell c t j = univ
  disjoint : Pairwise fun j l => Disjoint (interior (cell c t j)) (interior (cell c t l))
  off : ∀ p ∉ allCuts c t, ∃ j, p ∈ interior (cell c t j) ∧ ∀ l, p ∈ cell c t l → l = j
  on : ∀ i : Fin m, ∀ p ∈ cut c (t i),
    (∃ j, j ≤ i.castSucc ∧ p ∈ cell c t j) ∧ ∃ j, i.castSucc < j ∧ p ∈ cell c t j

theorem partA {c : Contour} (hp : c.proper) (hs : Function.Surjective c.η) (hF : MoT.ContourFacts c)
    (ht : StrictMono t) : PartA c t := by
  have closed : ∀ j, IsClosed (cell c t j) := fun j => isClosedMap_eta hp _ (isClosed_cellTimes j)
  have cover : ⋃ j, cell c t j = univ := by
    refine eq_univ_of_forall fun p => ?_
    obtain ⟨s, rfl⟩ := hs p
    obtain ⟨j, hj, -⟩ := exists_cellTimes ht.monotone s
    exact mem_iUnion.2 ⟨j, mem_image_of_mem _ hj⟩
  have sep : ∀ j l : Fin (m + 1), j < l → ∃ i : Fin m, j ≤ i.castSucc ∧ i.castSucc < l := by
    intro j l h
    have h' : j.val < l.val := h
    have := l.isLt
    exact ⟨⟨j.val, by omega⟩, le_of_eq (Fin.ext (by simp)), Fin.lt_def.2 (by simpa using h')⟩
  have disjoint : Pairwise fun j l => Disjoint (interior (cell c t j)) (interior (cell c t l)) := by
    intro j l hjl
    have main : ∀ j l : Fin (m + 1), j < l → Disjoint (interior (cell c t j)) (interior (cell c t l)) := by
      intro j l h
      obtain ⟨i, h1, h2⟩ := sep j l h
      exact (hF.disjoint (t i)).mono (interior_mono (cell_past h1)) (interior_mono (cell_future h2))
    rcases lt_or_gt_of_ne hjl with h | h
    exacts [main j l h, (main l j h).symm]
  have uniq : ∀ p ∉ allCuts c t, ∀ j l, p ∈ cell c t j → p ∈ cell c t l → j = l := by
    intro p hp' j l hj hl
    have main : ∀ j l : Fin (m + 1), j < l → p ∈ cell c t j → p ∈ cell c t l → False := by
      intro j l h hj hl
      obtain ⟨i, h1, h2⟩ := sep j l h
      exact hp' (mem_iUnion.2 ⟨i, cell_past h1 hj, cell_future h2 hl⟩)
    rcases lt_trichotomy j l with h | h | h
    exacts [(main j l h hj hl).elim, h, (main l j h hl hj).elim]
  refine ⟨closed, fun j => ?_, cover, disjoint, fun p hp' => ?_, fun i p hp' => ?_⟩
  · rcases cellTimes_shape ht j with h | ⟨b, h⟩ | ⟨a, h⟩ | ⟨a, b, hab, h⟩ <;> unfold cell <;> rw [h]
    · rw [image_univ, hs.range_eq, interior_univ, closure_univ]
    · exact hF.past_regular b
    · exact hF.future_regular a
    · exact hF.regular a b hab
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (cover.symm ▸ mem_univ p : p ∈ ⋃ j, cell c t j)
    have huniq : ∀ l, p ∈ cell c t l → l = j := fun l hl => uniq p hp' l j hl hj
    have hV : IsOpen (⋂ l ∈ {l : Fin (m + 1) | l ≠ j}, (cell c t l)ᶜ) :=
      (toFinite _).isOpen_biInter fun l _ => (closed l).isOpen_compl
    refine ⟨j, mem_interior.2 ⟨_, fun q hq => ?_, hV, mem_iInter₂.2 fun l hl h => hl (huniq l h)⟩, huniq⟩
    obtain ⟨l, hl⟩ := mem_iUnion.1 (cover.symm ▸ mem_univ q : q ∈ ⋃ j, cell c t j)
    by_cases h : l = j
    · exact h ▸ hl
    · exact absurd hl (mem_iInter₂.1 hq l h)
  · constructor
    · obtain ⟨s, hs', rfl⟩ := hp'.1
      obtain ⟨j, hj, hle⟩ := exists_cellTimes ht.monotone s
      exact ⟨j, hle i hs', mem_image_of_mem _ hj⟩
    · obtain ⟨s, hs', rfl⟩ := hp'.2
      obtain ⟨j, hj, hle⟩ := exists_cellTimes ht.monotone s
      rcases lt_or_ge i.castSucc j with h | h
      · exact ⟨j, h, mem_image_of_mem _ hj⟩
      · have he : s = t i := le_antisymm ((hj i).2 h) hs'
        refine ⟨i.succ, Fin.castSucc_lt_succ, mem_image_of_mem _ fun i' => ⟨fun hi => ?_, fun hi => ?_⟩⟩
        · have : i'.val < i.val + 1 := by simpa [Fin.lt_def] using hi
          exact he ▸ ht.monotone (Fin.le_def.2 (by omega))
        · have : i.val + 1 ≤ i'.val := by simpa [Fin.le_def] using hi
          exact he ▸ ht.monotone (Fin.le_def.2 (by omega))

/-! ### Two cells at a point where the cuts are one arc -/

/-- A disk is the plane, by a positive multiple at each point. -/
theorem exists_ballHomeo {r : ℝ} (hr : 0 < r) :
    ∃ e : ball (0 : ℂ) r ≃ₜ ℂ, ∀ z, ∃ a : ℝ, 0 < a ∧ e z = a • (z : ℂ) := by
  have hmem : ∀ z : ℂ, z ∈ ball (0 : ℂ) r ↔ r⁻¹ • z ∈ ball (0 : ℂ) 1 := fun z => by
    rw [mem_ball_zero_iff, mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le),
      inv_mul_lt_iff₀ hr, mul_one]
  let s : ball (0 : ℂ) r ≃ₜ ball (0 : ℂ) 1 := (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).subtype hmem
  refine ⟨s.trans Homeomorph.unitBall.symm, fun z => ?_⟩
  set y : ℂ := Homeomorph.unitBall.symm (s z) with hy
  have h1 : (√(1 + ‖y‖ ^ 2))⁻¹ • y = r⁻¹ • (z : ℂ) := by
    have := congrArg Subtype.val (Homeomorph.unitBall.apply_symm_apply (s z))
    exact this
  have h2 : (0 : ℝ) < √(1 + ‖y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨√(1 + ‖y‖ ^ 2) * r⁻¹, mul_pos h2 (inv_pos.2 hr), ?_⟩
  show y = _
  rw [mul_smul, ← h1, smul_inv_smul₀ h2.ne']

theorem two_of_arc {c : Contour} (H : PartA c t) {p : ℂ} {n₁ n₂ : Fin (m + 1)} (hn : n₁ ≠ n₂) (h₁ : p ∈ cell c t n₁)
    (h₂ : p ∈ cell c t n₂) {w : ℝ → ℂ} (hwc : ContinuousOn w (Icc 0 1)) (hwi : InjOn w (Icc 0 1))
    (hp : p ∈ w '' Ioo 0 1) {O : Set ℂ} (hO : O ∈ 𝓝 p) (harc : ∀ z ∈ O, (z ∈ allCuts c t ↔ z ∈ w '' Ioo 0 1))
    {W : Set ℂ} (hW : W ∈ 𝓝 p) :
    ∃ U : Set ℂ, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧ ∃ φ : U ≃ₜ ℂ, ∃ j l : Fin (m + 1), j ≠ l ∧
      φ '' (Subtype.val ⁻¹' allCuts c t) = {z : ℂ | z.im = 0} ∧
      Subtype.val ⁻¹' cell c t j = φ ⁻¹' {z : ℂ | 0 ≤ z.im} ∧
      Subtype.val ⁻¹' cell c t l = φ ⁻¹' {z : ℂ | z.im ≤ 0} ∧
      ∀ n, n ≠ j → n ≠ l → Disjoint (cell c t n) U := by
  obtain ⟨F, hF0, hF⟩ := IGBlueprint.Lib.N30_1ArcSphereChart.exists_straighten_simple_arc hwc hwi (p := p) hp
  have hF' : F '' (Complex.ofReal '' Ioo (-1) 1) = w '' Ioo 0 1 := hF
  have hN : F ⁻¹' (O ∩ W) ∈ 𝓝 (0 : ℂ) := F.continuous.continuousAt (hF0.symm ▸ inter_mem hO hW)
  obtain ⟨ρ, hρ, hρs⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨r, hr, hr1, hrs⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ball (0 : ℂ) r ⊆ F ⁻¹' (O ∩ W) :=
    ⟨min ρ 1, lt_min hρ one_pos, min_le_right _ _, (ball_subset_ball (min_le_left _ _)).trans hρs⟩
  set U := F '' ball (0 : ℂ) r with hU
  have hUo : IsOpen U := F.isOpenMap _ isOpen_ball
  have hpU : p ∈ U := ⟨0, mem_ball_self hr, hF0⟩
  have key : ∀ z ∈ ball (0 : ℂ) r, (F z ∈ allCuts c t ↔ z.im = 0) := by
    intro z hz
    rw [harc _ (hrs hz).1, ← hF', F.injective.mem_set_image]
    refine ⟨fun ⟨x, _, e⟩ => e ▸ Complex.ofReal_im x, fun h => ⟨z.re, ?_, Complex.ext (by simp) (by simp [h])⟩⟩
    have := (Complex.abs_re_le_norm z).trans_lt ((mem_ball_zero_iff.1 hz).trans_le hr1)
    exact abs_lt.1 this
  -- a connected piece off the cuts lies inside one cell
  have side : ∀ S : Set ℂ, IsPreconnected S → S.Nonempty → S ⊆ ball 0 r → (∀ z ∈ S, z.im ≠ 0) →
      ∃ j, F '' S ⊆ interior (cell c t j) := by
    intro S hS hne hSb him
    have off : ∀ x ∈ F '' S, x ∉ allCuts c t := by
      rintro x ⟨z, hz, rfl⟩
      exact fun h => him z hz ((key z (hSb hz)).1 h)
    obtain ⟨x₀, hx₀⟩ := hne.image F
    obtain ⟨j, hj, -⟩ := H.off x₀ (off x₀ hx₀)
    refine ⟨j, (hS.image F F.continuous.continuousOn).subset_left_of_subset_union (v := ⋃ l ∈ {l | l ≠ j},
      interior (cell c t l)) isOpen_interior (isOpen_biUnion fun _ _ => isOpen_interior)
      (disjoint_iUnion₂_right.2 fun l hl => H.disjoint (Ne.symm hl)) (fun x hx => ?_) ⟨x₀, hx₀, hj⟩⟩
    obtain ⟨l, hl, -⟩ := H.off x (off x hx)
    by_cases h : l = j
    · exact Or.inl (h ▸ hl)
    · exact Or.inr (mem_iUnion₂.2 ⟨l, h, hl⟩)
  have hconv : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → IsPreconnected (ball (0 : ℂ) r ∩ {z | 0 < ε * z.im}) ∧
      (ball (0 : ℂ) r ∩ {z | 0 < ε * z.im}).Nonempty := by
    intro ε hε
    refine ⟨((convex_ball _ _).inter (convex_halfSpace_gt (f := fun z : ℂ => ε * z.im)
      ⟨fun a b => by simp [mul_add], fun a b => by simp [mul_left_comm]⟩ 0)).isPreconnected, ?_⟩
    refine ⟨(ε * (r / 2) : ℝ) * Complex.I, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      rw [show |ε| = 1 by rcases hε with rfl | rfl <;> norm_num, one_mul, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    · rcases hε with rfl | rfl <;> simp [hr]
  have hsides : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ j, F '' (ball (0 : ℂ) r ∩ {z | 0 < ε * z.im}) ⊆ interior (cell c t j) ∧
      F '' (ball (0 : ℂ) r ∩ {z | 0 ≤ ε * z.im}) ⊆ cell c t j := by
    intro ε hε
    obtain ⟨j, hj⟩ := side _ (hconv ε hε).1 (hconv ε hε).2 inter_subset_left
      (fun z hz h => by simpa [h] using hz.2)
    refine ⟨j, hj, ?_⟩
    rintro x ⟨z, ⟨hz, him⟩, rfl⟩
    have hlim : Tendsto (fun δ : ℝ => z + (ε * δ : ℝ) * Complex.I) (𝓝[>] 0) (𝓝 z) := by
      have : Continuous fun δ : ℝ => z + (ε * δ : ℝ) * Complex.I := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine (H.closed j).mem_of_tendsto ((F.continuous.tendsto z).comp hlim) ?_
    filter_upwards [hlim (isOpen_ball.mem_nhds hz), self_mem_nhdsWithin] with δ h1 (h2 : 0 < δ)
    refine interior_subset (hj (mem_image_of_mem F ⟨h1, ?_⟩))
    have h3 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    have h4 : 0 ≤ ε * z.im := him
    show 0 < ε * (z + (ε * δ : ℝ) * Complex.I).im
    rw [Complex.add_im, Complex.mul_I_im, Complex.ofReal_re, mul_add, ← mul_assoc, h3, one_mul]
    linarith
  obtain ⟨jp, hjp, hjp'⟩ := hsides 1 (Or.inl rfl)
  obtain ⟨jm, hjm, hjm'⟩ := hsides (-1) (Or.inr rfl)
  simp only [one_mul] at hjp hjp'
  simp only [neg_one_mul, neg_pos, neg_nonneg] at hjm hjm'
  have hne : jp ≠ jm := by
    intro e
    have hsub : U ⊆ cell c t jp := by
      rintro x ⟨z, hz, rfl⟩
      rcases le_total 0 z.im with h | h
      · exact hjp' (mem_image_of_mem F ⟨hz, h⟩)
      · exact e ▸ hjm' (mem_image_of_mem F ⟨hz, h⟩)
    have only : ∀ n, p ∈ cell c t n → n = jp := by
      intro n hpn
      by_contra hn'
      rw [H.regular n] at hpn
      obtain ⟨x, hxU, hx⟩ := mem_closure_iff.1 hpn U hUo hpU
      exact (H.disjoint hn').ne_of_mem hx (interior_maximal hsub hUo hxU) rfl
    exact hn ((only n₁ h₁).trans (only n₂ h₂).symm)
  have other : ∀ n, n ≠ jp → n ≠ jm → Disjoint (cell c t n) U := by
    intro n hnp hnm
    rw [disjoint_left]
    intro x hx hxU
    rw [H.regular n] at hx
    obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 hx U hUo hxU
    have hVo : IsOpen (F ⁻¹' (U ∩ interior (cell c t n))) := (hUo.inter isOpen_interior).preimage F.continuous
    obtain ⟨z, hz, hzim⟩ : ∃ z ∈ F ⁻¹' (U ∩ interior (cell c t n)), z.im ≠ 0 := by
      have h0 : F.symm y ∈ F ⁻¹' (U ∩ interior (cell c t n)) := by
        rw [mem_preimage, F.apply_symm_apply]; exact ⟨hyU, hy⟩
      by_cases him : (F.symm y).im = 0
      · have hlim : Tendsto (fun δ : ℝ => F.symm y + (δ : ℝ) * Complex.I) (𝓝[>] 0) (𝓝 (F.symm y)) := by
          have : Continuous fun δ : ℝ => F.symm y + (δ : ℝ) * Complex.I := by fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        obtain ⟨δ, h1, h2⟩ := ((hlim.eventually (hVo.mem_nhds h0)).and self_mem_nhdsWithin).exists
        refine ⟨_, h1, ?_⟩
        simpa [him] using ne_of_gt (show (0 : ℝ) < δ from h2)
      · exact ⟨_, h0, him⟩
    have hzb : z ∈ ball (0 : ℂ) r := F.injective.mem_set_image.1 hz.1
    rcases lt_or_gt_of_ne hzim with h | h
    · exact (H.disjoint hnm).ne_of_mem hz.2 (hjm (mem_image_of_mem F ⟨hzb, h⟩)) rfl
    · exact (H.disjoint hnp).ne_of_mem hz.2 (hjp (mem_image_of_mem F ⟨hzb, h⟩)) rfl
  -- the chart
  obtain ⟨β, hβ⟩ := exists_ballHomeo hr
  set φ : U ≃ₜ ℂ := (F.image (ball (0 : ℂ) r)).symm.trans β with hφ
  have chart : ∀ x : U, ∃ z ∈ ball (0 : ℂ) r, F z = (x : ℂ) ∧ ∃ a : ℝ, 0 < a ∧ (φ x).im = a * z.im := by
    intro x
    obtain ⟨z, hz⟩ := (F.image (ball (0 : ℂ) r)).surjective x
    obtain ⟨a, ha, he⟩ := hβ z
    refine ⟨z, z.2, ?_, a, ha, ?_⟩
    · rw [← hz]; rfl
    · have : φ x = β z := by rw [hφ, ← hz]; simp
      rw [this, he, Complex.smul_im, smul_eq_mul]
  have cuts : ∀ x : U, ((x : ℂ) ∈ allCuts c t ↔ (φ x).im = 0) := by
    intro x
    obtain ⟨z, hz, he, a, ha, him⟩ := chart x
    rw [← he, key z hz, him, mul_eq_zero, or_iff_right ha.ne']
  have half : ∀ (ε : ℝ), ε = 1 ∨ ε = -1 → ∀ j j' : Fin (m + 1), j ≠ j' →
      F '' (ball (0 : ℂ) r ∩ {z | 0 ≤ ε * z.im}) ⊆ cell c t j →
      F '' (ball (0 : ℂ) r ∩ {z | 0 < -ε * z.im}) ⊆ interior (cell c t j') →
      ∀ x : U, ((x : ℂ) ∈ cell c t j ↔ 0 ≤ ε * (φ x).im) := by
    intro ε hε j j' hjj h1 h2 x
    obtain ⟨z, hz, he, a, ha, him⟩ := chart x
    have hsign : 0 ≤ ε * (φ x).im ↔ 0 ≤ ε * z.im := by
      rw [him, mul_left_comm]; exact mul_nonneg_iff_of_pos_left ha
    rw [hsign, ← he]
    refine ⟨fun hx => ?_, fun h => h1 (mem_image_of_mem F ⟨hz, h⟩)⟩
    by_contra hc
    have hneg : 0 < -ε * z.im := by rw [neg_mul]; exact neg_pos.2 (not_le.1 hc)
    have hx' := h2 (mem_image_of_mem F ⟨hz, hneg⟩)
    have hoff : F z ∉ allCuts c t := fun h => by
      rw [(key z hz).1 h, mul_zero] at hc
      exact hc le_rfl
    obtain ⟨n, -, huniq⟩ := H.off _ hoff
    exact hjj ((huniq j hx).trans (huniq j' (interior_subset hx')).symm)
  refine ⟨U, hUo, hpU, ?_, φ, jp, jm, hne, ?_, ?_, ?_, other⟩
  · rintro x ⟨z, hz, rfl⟩; exact (hrs hz).2
  · ext y
    refine ⟨?_, fun hy => ⟨φ.symm y, (cuts _).2 ?_, φ.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩; exact (cuts x).1 hx
    · rw [φ.apply_symm_apply]; exact hy
  · ext x
    have := half 1 (Or.inl rfl) jp jm hne (by simpa only [one_mul] using hjp')
      (by simpa only [neg_one_mul, neg_pos] using hjm) x
    simpa only [one_mul, mem_preimage, mem_ofPred_eq] using this
  · ext x
    have := half (-1) (Or.inr rfl) jm jp hne.symm (by simpa only [neg_one_mul, neg_nonneg] using hjm')
      (by simpa only [neg_neg, one_mul] using hjp) x
    simpa only [neg_one_mul, neg_nonneg, mem_preimage, mem_ofPred_eq] using this

/-! ### The arc at a regular point -/

theorem arc_of_walks {k : ℝ} {c : Contour} (ht : StrictMono t) {p : ℂ} (hreg : IsRegularPoint k c t p)
    (hfront : ∀ j, cut c (t j) = (walk k c (t j) .left).finiteTrace ∪ (walk k c (t j) .right).finiteTrace)
    (hends : ∀ j i, (walk k c (t j) i).start = pt (c.η (t j)) ∧ (walk k c (t j) i).finish = pole)
    (hmerge : ∀ j l, j ≠ l → ∀ i, IsLeast ((walk k c (t j) i).tailPairs (walk k c (t l) i))
      ((walk k c (t j) i).merger (walk k c (t l) i)))
    (hloc : ∀ j i, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk k c (t j) i).run (Icc (a - d) (a + d))) :
    ∃ w : ℝ → ℂ, ContinuousOn w (Icc 0 1) ∧ InjOn w (Icc 0 1) ∧ p ∈ w '' Ioo 0 1 ∧
      ∃ O ∈ 𝓝 p, ∀ z ∈ O, (z ∈ allCuts c t ↔ z ∈ w '' Ioo 0 1) := by
  obtain ⟨i, hopp, hsub, hmer⟩ := hreg.one_vertex
  have hcut : ∀ (j) (z : ℂ), z ∈ cut c (t j) ↔
      pt z ∈ (walk k c (t j) i).trace ∨ pt z ∈ (walk k c (t j) i.opp).trace := by
    intro j z
    rw [hfront j]
    cases i
    · exact Iff.rfl
    · exact Or.comm
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hreg.on_cut
  set A := walk k c (t j₀) i with hA
  have hAc : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  obtain ⟨a₀, ha₀I, ha₀⟩ : pt p ∈ A.trace := ((hcut j₀ p).1 hj₀).resolve_right (hopp j₀)
  have hinj : ∀ {x y : ℂ}, pt x = pt y → x = y := fun h => OnePoint.coe_injective h
  have ha₀0 : a₀ ≠ 0 := by
    intro h
    refine hreg.ne_cut_point j₀ (hinj ?_)
    rw [← ha₀, h]
    exact (hends j₀ i).1
  have ha₀1 : a₀ ≠ 1 := by
    intro h
    have : pt p = pole := by
      rw [← ha₀, h]
      exact (hends j₀ i).2
    exact OnePoint.coe_ne_infty p this
  have ha₀' : a₀ ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne ha₀I.1 ha₀0.symm, lt_of_le_of_ne ha₀I.2 ha₀1⟩
  -- a small parameter arc about the visit
  obtain ⟨d₀, hd₀, hinj₀⟩ := hloc j₀ i a₀ ha₀'
  have hfin : A.run ⁻¹' range (OnePoint.some : ℂ → Sph) ∈ 𝓝 a₀ :=
    (OnePoint.isOpen_range_coe.preimage hAc).mem_nhds ⟨p, ha₀.symm⟩
  obtain ⟨δ, hδ, hδs⟩ := Metric.mem_nhds_iff.1 hfin
  obtain ⟨d, hd, hdd, hdδ, hd0, hd1⟩ : ∃ d : ℝ, 0 < d ∧ d ≤ d₀ ∧ d < δ ∧ d < a₀ ∧ d < 1 - a₀ := by
    have hpos : 0 < min (min d₀ (δ / 2)) (min (a₀ / 2) ((1 - a₀) / 2)) :=
      lt_min (lt_min hd₀ (half_pos hδ)) (lt_min (half_pos ha₀'.1) (half_pos (sub_pos.2 ha₀'.2)))
    refine ⟨_, hpos, (min_le_left _ _).trans (min_le_left _ _), ?_, ?_, ?_⟩
    · exact ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hδ)
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ha₀'.1)
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self (sub_pos.2 ha₀'.2))
  set τ : ℝ → ℝ := fun u => a₀ - d + 2 * d * u with hτ
  have hτm : MapsTo τ (Icc 0 1) (Icc (a₀ - d) (a₀ + d)) := fun u hu => by
    constructor <;> simp only [hτ] <;> nlinarith [hu.1, hu.2]
  have hτi : Function.Injective τ := fun x y h => by
    simp only [hτ] at h
    exact mul_left_cancel₀ (show (2 * d) ≠ 0 by positivity) (add_left_cancel h)
  set w : ℝ → ℂ := fun u => (A.run (τ u)).elim 0 id with hw
  have hwpt : ∀ u ∈ Icc (0 : ℝ) 1, pt (w u) = A.run (τ u) := by
    intro u hu
    have hb : τ u ∈ ball a₀ δ := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      have := hτm hu
      constructor <;> linarith [this.1, this.2]
    obtain ⟨z, hz⟩ := hδs hb
    simp only [hw, ← hz]
    rfl
  have hwc : ContinuousOn w (Icc 0 1) := by
    rw [OnePoint.isOpenEmbedding_coe.isInducing.continuousOn_iff]
    exact (hAc.comp (by fun_prop : Continuous τ)).continuousOn.congr hwpt
  have hwi : InjOn w (Icc 0 1) := by
    intro x hx y hy h
    refine hτi (hinj₀ ?_ ?_ ?_)
    · exact Icc_subset_Icc (by linarith) (by linarith) (hτm hx)
    · exact Icc_subset_Icc (by linarith) (by linarith) (hτm hy)
    · rw [← hwpt x hx, ← hwpt y hy, h]
  have hpar : ∀ b ∈ Ioo (a₀ - d) (a₀ + d), ∀ z : ℂ, A.run b = pt z → z ∈ w '' Ioo 0 1 := by
    intro b hb z hz
    have hu : (b - (a₀ - d)) / (2 * d) ∈ Ioo (0 : ℝ) 1 := by
      have h2d : (0 : ℝ) < 2 * d := by positivity
      exact ⟨div_pos (by linarith [hb.1]) h2d, (div_lt_one h2d).2 (by linarith [hb.2])⟩
    refine ⟨_, hu, hinj ?_⟩
    have : τ ((b - (a₀ - d)) / (2 * d)) = b := by
      simp only [hτ]
      rw [mul_div_cancel₀ _ (by positivity : (2 * d) ≠ 0)]
      ring
    rw [hwpt _ (Ioo_subset_Icc_self hu), this, hz]
  have hp : p ∈ w '' Ioo 0 1 := hpar a₀ ⟨by linarith, by linarith⟩ p ha₀
  -- what stays away from the point
  have hcpt : ∀ (B : Curve) (s : Set ℝ), IsCompact s → pt p ∉ B.run '' s → (B.run '' s)ᶜ ∈ 𝓝 (pt p) :=
    fun B s hs h => (hs.image (IGBlueprint.Lib.N17_2Window.continuous_run B)).isClosed.isOpen_compl.mem_nhds h
  have far : ∀ j, ∀ᶠ q in 𝓝 (pt p), q ∉ (walk k c (t j) i.opp).trace ∧
      (q ∈ (walk k c (t j) i).trace → q ∈ A.run '' Icc 0 1) := by
    intro j
    have h1 : ∀ᶠ q in 𝓝 (pt p), q ∉ (walk k c (t j) i.opp).trace := hcpt _ _ isCompact_Icc (hopp j)
    refine h1.and ?_
    by_cases hj : pt p ∈ (walk k c (t j) i).trace
    swap
    · have h2 : ∀ᶠ q in 𝓝 (pt p), q ∉ (walk k c (t j) i).trace := hcpt _ _ isCompact_Icc hj
      exact h2.mono fun q hq h => absurd h hq
    by_cases hjj : j = j₀
    · subst hjj
      exact Eventually.of_forall fun q h => h
    set B := walk k c (t j) i with hB
    obtain ⟨b, hbI, hb⟩ := hj
    have hM := hmerge j₀ j (Ne.symm hjj) i
    rw [← hA, ← hB] at hM
    obtain ⟨htail, hlt⟩ := hmer j₀ j (Ne.symm hjj) a₀ ⟨ha₀I, ha₀⟩ b ⟨hbI, hb⟩
    rw [← hA, ← hB] at htail hlt
    set M := A.merger B with hMdef
    have hM1 : M.1 ∈ Ioo (0 : ℝ) 1 := hM.1.1
    have hM2 : M.2 ∈ Ioo (0 : ℝ) 1 := hM.1.2.1
    have hMpart : A.part M.1 1 = B.part M.2 1 := hM.1.2.2
    have hnot : pt p ∉ B.run '' Icc 0 M.2 := by
      rintro ⟨b', hb', e⟩
      have hb'I : b' ∈ unitInterval := ⟨hb'.1, hb'.2.trans hM2.2.le⟩
      have hbb : b' = b := hsub j ⟨hb'I, e⟩ ⟨hbI, hb⟩
      have hle : M.2 ≤ b := (hM.2 htail).2
      have hbM : b = M.2 := le_antisymm (hbb ▸ hb'.2) hle
      have hstart : A.run M.1 = B.run M.2 := by
        rw [← IGBlueprint.Lib.N1_1J.part_start A M.1 1, ← IGBlueprint.Lib.N1_1J.part_start B M.2 1, hMpart]
      have hM1p : M.1 ∈ A.times (pt p) := ⟨Ioo_subset_Icc_self hM1, by rw [hstart, ← hbM, hb]⟩
      exact hlt.ne (hsub j₀ hM1p ⟨ha₀I, ha₀⟩)
    have h3 : ∀ᶠ q in 𝓝 (pt p), q ∉ B.run '' Icc 0 M.2 := hcpt _ _ isCompact_Icc hnot
    refine h3.mono fun q hq h => ?_
    obtain ⟨u, hu, rfl⟩ := h
    have hu2 : M.2 ≤ u := le_of_not_ge fun h => hq ⟨u, ⟨hu.1, h⟩, rfl⟩
    have htr : B.run '' Icc M.2 1 = A.run '' Icc M.1 1 := by
      rw [← IGBlueprint.Lib.N15_1.trace_part B hM2.1.le hM2.2.le le_rfl,
        ← IGBlueprint.Lib.N15_1.trace_part A hM1.1.le hM1.2.le le_rfl, hMpart]
    exact image_mono (Icc_subset_Icc_left hM1.1.le) (htr ▸ mem_image_of_mem _ ⟨hu2, hu.2⟩)
  have hrest : ∀ᶠ q in 𝓝 (pt p), q ∉ A.run '' (Icc 0 1 \ Ioo (a₀ - d) (a₀ + d)) := by
    refine hcpt _ _ (isCompact_Icc.diff isOpen_Ioo) ?_
    rintro ⟨b, ⟨hbI, hbn⟩, e⟩
    have hba : b = a₀ := hsub j₀ ⟨hbI, e⟩ ⟨ha₀I, ha₀⟩
    exact hbn (hba ▸ ⟨by linarith, by linarith⟩)
  have hall : ∀ᶠ z in 𝓝 p, (∀ j, pt z ∉ (walk k c (t j) i.opp).trace ∧
      (pt z ∈ (walk k c (t j) i).trace → pt z ∈ A.run '' Icc 0 1)) ∧
      pt z ∉ A.run '' (Icc 0 1 \ Ioo (a₀ - d) (a₀ + d)) :=
    OnePoint.continuous_coe.continuousAt.eventually ((eventually_all.2 far).and hrest)
  refine ⟨w, hwc, hwi, hp, _, hall, fun z hz => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 h
    have hzA : pt z ∈ A.run '' Icc 0 1 := (hz.1 j).2 (((hcut j z).1 hj).resolve_right (hz.1 j).1)
    obtain ⟨b, hbI, e⟩ := hzA
    refine hpar b ?_ z e
    by_contra hbn
    exact hz.2 ⟨b, ⟨hbI, hbn⟩, e⟩
  · rintro ⟨u, hu, rfl⟩
    refine mem_iUnion.2 ⟨j₀, (hcut j₀ _).2 (Or.inl ?_)⟩
    have huI : u ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hu
    rw [hwpt u huI]
    have := hτm huI
    exact mem_image_of_mem _ ⟨by linarith [this.1], by linarith [this.2]⟩

end MoT.Pf.S21_F1
