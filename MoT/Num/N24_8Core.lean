import IGBlueprint.Lib.N65_4FinT8

/-!
# 24.8: the deterministic comparison in one half-plane, with the stop

A *bank* is one of the two curves from a seed whose beginnings are the arms. `core`: two banks in one half-plane which have a common start, which run along rays of one field at
interior points, and which have the local description `RealAt'` at real points, in fields which agree in `U`, are the same up to an exit from `U`. `core_stop`: the same for the
banks stopped at the first real point with the turns `(0, s)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Meet Ahead Loaded)
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N67_1Fin (RealTurn)

namespace MoT.Num.N24_8

local notation "I" => unitInterval

/-- The points of the plane set `U` on the sphere. -/
abbrev sph (U : Set ℂ) : Set Sph := pt '' U

theorem sph_open {U : Set ℂ} (hU : IsOpen U) : IsOpen (sph U) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hU

/-- **What is used about a bank `X`** in the window `U`: the ends, the rays of the word `w` in the field `g`, and the real points with the data `b` in the field `g'`. -/
structure Local (C : Set Sample) (K : ℝ) (w : Word) (b : Steps) (z : ℕ → ℂ) (s : Side) (g g' : HField) (U : Set ℂ) (X : Curve) : Prop where
  len : 0 < N1_1.Lc X
  finish : X.run 1 ∉ sph U
  sub : X.trace ⊆ closure half
  ride : ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ half → X.run t ∈ sph U → Rides K w z s g X t
  real : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, X.run t = realPt y → (y : ℂ) ∈ U → RealAt' C K b s g' X t y

variable {C : Set Sample} {K : ℝ} {w : Word} {b : Steps} {z : ℕ → ℂ} {s : Side} {g g₁ g₂ : HField} {U : Set ℂ} {X Y : Curve}
  {G : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- **The common prefix** goes on up to an exit from `U`. -/
theorem core (hk : flowing (dual K)) (hL : Loaded (dual K) C G Q E) (hR : RayGood K w z g) (hU : IsOpen U) (hs : Same U (centeredOut (dual K) g₁) (centeredOut (dual K) g₂))
    (hX : Local C K w b z s g g₁ U X) (hY : Local C K w b z s g g₂ U Y) {t₀ t₀' : ℝ} (ht₀ : t₀ ∈ I) (ht₀' : t₀' ∈ I) (e0 : X.part 0 t₀ = Y.part 0 t₀') (hne : X.run t₀ ≠ X.run 0) :
    ∃ t ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ioc (0 : ℝ) 1, X.part 0 t = Y.part 0 t' ∧ X.run t ∉ sph U := by
  have hl : ∀ i, ∀ τ ∈ Lv (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g), LocArc (Xr (dual K) s.θ (w.outerSteps K) (z i) (centeredOut (dual K) g)) τ :=
    fun i => locArc_fine (hR.good i s)
  obtain ⟨t, ht, t', ht', -, e1, hend⟩ := go_far (P := fun t => X.run t ∈ sph U) ht₀ ht₀' e0 hne fun t ht t' ht' _ e hP => by
    have hrun : X.run t = Y.run t' := by simpa using (head_iff (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')).1 e 1 ⟨zero_le_one, le_rfl⟩
    rcases N7_3Fin.closed_cases (hX.sub (mem_image_of_mem _ (Ioo_subset_Icc_self ht))) with h1 | h1 | ⟨y, hy⟩
    · exact go_ride hR hl ht ht' h1 e (hX.ride t ht h1 hP) (hY.ride t' ht' (hrun ▸ h1) (hrun ▸ hP))
    · obtain ⟨p, -, hpe⟩ := hP; exact absurd (hpe.trans h1) (OnePoint.coe_ne_infty p)
    · have hyU : (y : ℂ) ∈ U := by obtain ⟨p, hp, hpe⟩ := hP; rw [show (y : ℂ) = p from OnePoint.coe_injective (hy.symm.trans hpe.symm)]; exact hp
      exact real_go hk hL hU hs hyU hX.len hY.len (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')
        ⟨0, ⟨le_rfl, ht.1⟩, 0, ⟨le_rfl, ht'.1⟩, e⟩ (hX.real t ht y hy hyU) (hY.real t' ht' y (hrun ▸ hy) hyU)
  have hrun : X.run t = Y.run t' := by simpa using (head_iff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self ht')).1 e1 1 ⟨zero_le_one, le_rfl⟩
  refine ⟨t, ht, t', ht', e1, ?_⟩
  rcases hend with h1 | h1 | h1
  · rw [h1]; exact hX.finish
  · rw [hrun, h1]; exact hY.finish
  · exact h1

/-- `τ` is the first time at which `X` is a real point in `Q` with no turn on the side `s`, as far as `X` is in `U`. -/
structure Stops (C : Set Sample) (K : ℝ) (b : Steps) (s : Side) (g : HField) (U : Set ℂ) (Q : ℝ → Prop) (X : Curve) (τ : ℝ) : Prop where
  time : τ ∈ Ioo (0 : ℝ) 1
  ex : ∀ t ∈ Ioo (0 : ℝ) 1, t ≤ τ → ∀ y : ℝ, X.run t = realPt y → (y : ℂ) ∈ U → ∃ (m : ℕ) (σ : Side), RealTurn C K b s g X t y m σ ∧ Before C K b s g X t m σ ∧
    (t = τ ↔ (m = 0 ∧ σ = s) ∧ Q y)
  real : X.run τ ∈ sph U → ∃ y : ℝ, X.run τ = realPt y

theorem part_zero_part (X : Curve) {a r : ℝ} (ha : a ∈ I) (hr : r ∈ I) : (X.part 0 a).part 0 r = X.part 0 (a * r) := N47_3Fin.part_part0 X ha hr

/-- A stop of `X` in the common prefix before the exit is a stop of `Y`. -/
theorem stop_same (hk : flowing (dual K)) (hU : IsOpen U) (hs : Same U (centeredOut (dual K) g₁) (centeredOut (dual K) g₂)) (hX : 0 < N1_1.Lc X) (hY : 0 < N1_1.Lc Y)
    {Q : ℝ → Prop} {τ τ' : ℝ} (SX : Stops C K b s g₁ U Q X τ) (SY : Stops C K b s g₂ U Q Y τ') {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (htt : t ≤ τ) (htt' : t' ≤ τ')
    (e : X.part 0 t = Y.part 0 t') {y : ℝ} (hy : X.run t = realPt y) (hyU : (y : ℂ) ∈ U) : t = τ ↔ t' = τ' := by
  have hrun : X.run t = Y.run t' := by simpa using (head_iff (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht')).1 e 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨m, σ, R, P, h⟩ := SX.ex t ht htt y hy hyU
  obtain ⟨m', σ', R', P', h'⟩ := SY.ex t' ht' htt' y (hrun ▸ hy) hyU
  obtain ⟨rfl, rfl⟩ := turns_eq hk hU hs hyU hX hY ht.2.le ht'.2.le ⟨0, ⟨le_rfl, ht.1⟩, 0, ⟨le_rfl, ht'.1⟩, e⟩ R P R' P'
  exact h.trans h'.symm

/-- **The stopped banks are the same** up to the exit from `U`. -/
theorem core_stop (hk : flowing (dual K)) (hU : IsOpen U) (hs : Same U (centeredOut (dual K) g₁) (centeredOut (dual K) g₂)) (hX : 0 < N1_1.Lc X) (hY : 0 < N1_1.Lc Y)
    {Q : ℝ → Prop} {τ τ' : ℝ} (SX : Stops C K b s g₁ U Q X τ) (SY : Stops C K b s g₂ U Q Y τ')
    (h : ∃ t ∈ Ioc (0 : ℝ) 1, ∃ t' ∈ Ioc (0 : ℝ) 1, X.part 0 t = Y.part 0 t' ∧ X.run t ∉ sph U) :
    (X.part 0 τ).through (sph U)ᶜ = (Y.part 0 τ').through (sph U)ᶜ := by
  obtain ⟨t, ht, t', ht', e, hout⟩ := h
  have hF : IsClosed (sph U)ᶜ := (sph_open hU).isClosed_compl
  have h1 := (head_iff (Ioc_subset_Icc_self ht) (Ioc_subset_Icc_self ht')).1 e
  -- the first exit
  obtain ⟨ρ, hρ, hρF, hmin⟩ : ∃ ρ ∈ I, X.run (t * ρ) ∈ (sph U)ᶜ ∧ ∀ r ∈ Ico 0 ρ, X.run (t * r) ∉ (sph U)ᶜ := by
    have hK : IsCompact (I ∩ (fun r => X.run (t * r)) ⁻¹' (sph U)ᶜ) :=
      isCompact_Icc.inter_right (hF.preimage ((N17_2Window.continuous_run X).comp (continuous_const.mul continuous_id)))
    obtain ⟨ρ, h2, h3⟩ := hK.exists_isLeast ⟨1, ⟨zero_le_one, le_rfl⟩, by simpa using hout⟩
    exact ⟨ρ, h2.1, h2.2, fun r hr h4 => absurd (h3 ⟨⟨hr.1, hr.2.le.trans h2.1.2⟩, h4⟩) (not_le.2 hr.2)⟩
  have hpre : ∀ r ∈ I, X.part 0 (t * r) = Y.part 0 (t' * r) := fun r hr => by
    rw [← part_zero_part X (Ioc_subset_Icc_self ht) hr, ← part_zero_part Y (Ioc_subset_Icc_self ht') hr, e]
  -- the stops before the exit
  have swap : ∀ r ∈ Ioo 0 ρ, (t * r ≤ τ → t' * r ≤ τ' → (t * r = τ ∨ t' * r = τ') → t * r = τ ∧ t' * r = τ') := fun r hr h2 h3 h4 => by
    have hr1 : r < 1 := hr.2.trans_le hρ.2
    have a1 : t * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos ht.1 hr.1, (mul_lt_of_lt_one_right ht.1 hr1).trans_le ht.2⟩
    have a2 : t' * r ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos ht'.1 hr.1, (mul_lt_of_lt_one_right ht'.1 hr1).trans_le ht'.2⟩
    have hrI : r ∈ I := ⟨hr.1.le, hr1.le⟩
    have hrun := h1 r hrI
    have hin := not_not.1 (hmin r ⟨hr.1.le, hr.2⟩)
    obtain ⟨y, hy⟩ : ∃ y : ℝ, X.run (t * r) = realPt y := by
      rcases h4 with h4 | h4
      · rw [h4] at hin ⊢; exact SX.real hin
      · rw [hrun, h4] at hin ⊢; exact SY.real hin
    have hyU : (y : ℂ) ∈ U := by
      obtain ⟨p, hp, hpe⟩ := hin
      rw [show (y : ℂ) = p from OnePoint.coe_injective (hy.symm.trans hpe.symm)]; exact hp
    have := stop_same hk hU hs hX hY SX SY a1 a2 h2 h3 (hpre r hrI) hy hyU
    tauto
  have hτ : τ / t * t = τ := div_mul_cancel₀ _ ht.1.ne'
  have hτ' : τ' / t' * t' = τ' := div_mul_cancel₀ _ ht'.1.ne'
  have p1 : 0 < τ / t := div_pos SX.time.1 ht.1
  have p2 : 0 < τ' / t' := div_pos SY.time.1 ht'.1
  by_cases hmn : min (τ / t) (τ' / t') < ρ
  · set r := min (τ / t) (τ' / t') with hr
    have b1 : t * r ≤ τ := by rw [← hτ, mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1.le
    have b2 : t' * r ≤ τ' := by rw [← hτ', mul_comm]; exact mul_le_mul_of_nonneg_right (min_le_right _ _) ht'.1.le
    have b3 : t * r = τ ∨ t' * r = τ' := by
      rcases min_choice (τ / t) (τ' / t') with h | h
      · left; rw [hr, h, mul_comm, hτ]
      · right; rw [hr, h, mul_comm, hτ']
    obtain ⟨c1, c2⟩ := swap r ⟨lt_min p1 p2, hmn⟩ b1 b2 b3
    rw [← c1, ← c2, hpre r ⟨(lt_min p1 p2).le, hmn.le.trans hρ.2⟩]
  · have hmn := not_lt.1 hmn
    have d1 : ρ ≤ τ / t := hmn.trans (min_le_left _ _)
    have d2 : ρ ≤ τ' / t' := hmn.trans (min_le_right _ _)
    have hρ0 : 0 ≤ ρ := hρ.1
    -- both stopped banks contain the common prefix up to the exit
    have q1 : t * ρ / τ ∈ I := ⟨by have := SX.time.1; have := ht.1; positivity, (div_le_one SX.time.1).2 (by rw [mul_comm]; exact (le_div_iff₀ ht.1).1 d1)⟩
    have q2 : t' * ρ / τ' ∈ I := ⟨by have := SY.time.1; have := ht'.1; positivity, (div_le_one SY.time.1).2 (by rw [mul_comm]; exact (le_div_iff₀ ht'.1).1 d2)⟩
    have r1 : τ * (t * ρ / τ) = t * ρ := mul_div_cancel₀ _ SX.time.1.ne'
    have r2 : τ' * (t' * ρ / τ') = t' * ρ := mul_div_cancel₀ _ SY.time.1.ne'
    have hT : τ ∈ I := Ioo_subset_Icc_self SX.time
    have hT' : τ' ∈ I := Ioo_subset_Icc_self SY.time
    have run1 : ∀ r ∈ I, (X.part 0 τ).run r = X.run (τ * r) := fun r hr => N48_3Fin.part_run X hT hr
    have run2 : ∀ r ∈ I, (Y.part 0 τ').run r = Y.run (τ' * r) := fun r hr => N48_3Fin.part_run Y hT' hr
    have low : ∀ {T u ρ' : ℝ} {Z : Curve}, 0 < T → 0 < u → (∀ r ∈ Ico 0 ρ', Z.run (u * r) ∉ (sph U)ᶜ) → T ∈ I → u * ρ' / T ∈ I →
        ∀ r ∈ Ico 0 (u * ρ' / T), (Z.part 0 T).run r ∉ (sph U)ᶜ := fun {T u ρ' Z} hT0 hu hh hTI hq r hr => by
      rw [N48_3Fin.part_run Z hTI ⟨hr.1, hr.2.le.trans hq.2⟩, show T * r = u * (T * r / u) by field_simp]
      refine hh _ ⟨div_nonneg (mul_nonneg hT0.le hr.1) hu.le, (div_lt_iff₀ hu).2 ?_⟩
      have := (lt_div_iff₀ hT0).1 hr.2
      linarith
    have f1 : (X.part 0 τ).firstTime (sph U)ᶜ = t * ρ / τ :=
      N47_4Fin.firstTime_eq q1 (by rw [run1 _ q1, r1]; exact hρF) (low SX.time.1 ht.1 hmin hT q1)
    have f2 : (Y.part 0 τ').firstTime (sph U)ᶜ = t' * ρ / τ' :=
      N47_4Fin.firstTime_eq q2 (by rw [run2 _ q2, r2, ← h1 ρ hρ]; exact hρF)
        (low SY.time.1 ht'.1 (fun r hr => by rw [← h1 r ⟨hr.1, hr.2.le.trans hρ.2⟩]; exact hmin r hr) hT' q2)
    show (X.part 0 τ).part 0 _ = (Y.part 0 τ').part 0 _
    rw [f1, f2, part_zero_part X hT q1, part_zero_part Y hT' q2, r1, r2, hpre ρ hρ]

end MoT.Num.N24_8
