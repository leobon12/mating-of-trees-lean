import MoT.Num.N24_8Pair

/-!
# 24.8: the stopped banks of two hosts, the two cases

`pair_free`: a window without real points, any change of the plane. `pair_aff`: a common end at infinity, where the change of the plane is `z ↦ l z + τ`. There the boundary data of the two
hosts differ, but not in the window; `turn_more`: the data enter only near the point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded clean Restart Near)
open IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N67_1Fin (RealTurn Pic)

namespace MoT.Num.N24_8

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {g g₁ g₂ g₂' : HField} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {m : SphereMap} {U : Set ℂ} {s σ : Side}
  {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

theorem real_not_half (y : ℝ) : realPt y ∉ half := N65_4Fin.half_not_front (N56_9Fin.real_front y)

theorem mem_sph {y : ℝ} : realPt y ∈ sph U ↔ (y : ℂ) ∈ U :=
  ⟨fun ⟨p, hp, e⟩ => (show (y : ℂ) = p from (OnePoint.coe_injective e).symm) ▸ hp, fun h => ⟨_, h, rfl⟩⟩

/-- **The comparison in a window without real points.** -/
theorem pair_free (hK : narrow K) (hL : Loaded (dual K) C J Q E) (T : Change D V F G A m U) (H₁ : Host C K w (fun j => F (z j)) g₁) (H₂ : Host C K w z g₂)
    (hc : ∀ y ∈ (w.outerSteps K).changes, y = 0) (hz : ∀ i, z i ∈ H) (hLk : Links K w D V F G z g₂ g₁) {j : ℕ} (hj : z j ∈ points D) (hU : ∀ y : ℝ, (y : ℂ) ∉ U)
    (s : Side) : ((stoppedArm K w (-(F (z j))⁻¹) g₁ s).map exchange).through (sph U)ᶜ = (((stoppedArm K w (-(z j)⁻¹) g₂ s).map exchange).map m).through (sph U)ᶜ := by
  obtain ⟨L₁, τ₁, S₁, e₁⟩ := (H₁.seat j).main hc s U
  obtain ⟨-, τ₂, S₂, e₂⟩ := (H₂.seat j).main hc s univ
  rw [e₁, e₂]
  refine pair_core hK hL T H₁ H₂ hc hz hLk hj (g₂' := g₁) rfl L₁ S₁ (Ioo_subset_Icc_self S₂.time) fun ψ pX sX => ⟨fun t _ y _ hyU => absurd hyU (hU y), ?_⟩
  refine ⟨pX.inner sX S₂.time, fun t _ _ y _ hyU => absurd hyU (hU y), fun hin => ?_⟩
  exfalso
  have hτ := Ioo_subset_Icc_self S₂.time
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ = realPt y := by
    by_cases hp : (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ ∈ sph univ
    · exact S₂.real hp
    · have : (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ = pole := by
        induction h : (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ using OnePoint.rec with
        | infty => rfl
        | coe p => exact absurd ⟨p, mem_univ _, h.symm⟩ hp
      rw [pX.run τ₂ hτ, this] at hin
      exact absurd hin T.pole
  rw [pX.run τ₂ hτ, hy] at hin
  have hcl : realPt y ∈ closure half := frontier_subset_closure (N56_9Fin.real_front y)
  rcases N7_3Fin.closed_cases (T.maps hcl) with h1 | h1 | ⟨y', h1⟩
  · obtain ⟨p, hp, e⟩ := T.back _ hcl h1 hin
    exact real_not_half y (e ▸ ⟨p, T.low hp, rfl⟩)
  · obtain ⟨p, -, e⟩ := hin; exact OnePoint.coe_ne_infty p (e.trans h1)
  · rw [h1] at hin; exact hU y' (mem_sph.1 hin)

/-! ### The data enter only near the point -/

section

variable {k θ : ℝ}

theorem restart_more {C : Set Sample} {b₁ b₂ : Steps} (hc : b₁.changes ⊆ b₂.changes) {g : HField} {r t y q : ℝ} {S A : Curve} {σ : Side}
    (h : Restart C k b₁ g r S A σ t y q) : Restart C k b₂ g r S A σ t y q := by
  obtain ⟨f, ϑ, w, c, h, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨f, ϑ, w, c, h, F, h1, h2, h3, h4, h5, h6, h7, h8, h9, fun x hx h0 hf => hc (h10 x hx h0 hf)⟩

theorem near_more {b₁ b₂ : Steps} {σ : Side} {y : ℝ} {P : ℝ → Prop} (hv : ∀ᶠ x in 𝓝 y, b₁.value x = b₂.value x) (h : Near b₁ k θ σ y P) : Near b₂ k θ σ y P := by
  filter_upwards [h, nhdsWithin_le_nhds hv] with x h1 h2
  have e : b₂.reading k θ σ x = b₁.reading k θ σ x := by unfold Steps.reading; rw [h2]
  rw [e]; exact h1

theorem turn_more {C : Set Sample} {K : ℝ} {b₁ b₂ : Steps} {s σ : Side} {g : HField} {X : Curve} {t y : ℝ} {m : ℕ} (hc : b₁.changes ⊆ b₂.changes)
    (hv : ∀ᶠ x in 𝓝 y, b₁.value x = b₂.value x) (hy : y ∉ b₂.changes) (h : RealTurn C K b₁ s g X t y m σ) : RealTurn C K b₂ s g X t y m σ := by
  obtain ⟨r, S, A, t', h1, h2, h3, h4, h5⟩ := h
  refine ⟨r, S, A, t', h1, h2, { h3 with go := ?_ }, h4, h5⟩
  rcases h3.go with ⟨g1, g2⟩ | ⟨g1, q, hq, g2, g3⟩
  · exact Or.inl ⟨near_more hv g1, g2⟩
  · refine Or.inr ⟨near_more hv g1, q, hq, fun hl => restart_more hc (g2 hl), fun hl => ⟨hy, ?_⟩⟩
    obtain ⟨-, a, ha, g4⟩ := g3 hl
    exact ⟨a, ha, fun u hu h6 x hx => restart_more hc (g4 u hu h6 x hx)⟩

end

/-! ### Data with a jump at one point -/

/-- The data `b₁` and `b₂` are the same in `U`, without a change there, and `b₂` has the changes of `b₁`. -/
structure Agree (b₁ b₂ : Steps) (U : Set ℂ) : Prop where
  sub : b₁.changes ⊆ b₂.changes
  off : ∀ y : ℝ, (y : ℂ) ∈ U → y ∉ b₂.changes
  val : ∀ y : ℝ, (y : ℂ) ∈ U → b₁.value y = b₂.value y

theorem Agree.near {b₁ b₂ : Steps} (h : Agree b₁ b₂ U) (hU : IsOpen U) {y : ℝ} (hy : (y : ℂ) ∈ U) : ∀ᶠ x in 𝓝 y, b₁.value x = b₂.value x :=
  (Complex.continuous_ofReal.continuousAt.eventually (hU.mem_nhds hy)).mono fun x hx => h.val x hx

theorem Agree.turn {b₁ b₂ : Steps} (h : Agree b₁ b₂ U) (hU : IsOpen U) {X : Curve} {t y : ℝ} {n : ℕ} (hy : (y : ℂ) ∈ U) (H : RealTurn C K b₁ s g X t y n σ) :
    RealTurn C K b₂ s g X t y n σ := turn_more h.sub (h.near hU hy) (h.off y hy) H

theorem Agree.before {b₁ b₂ : Steps} (h : Agree b₁ b₂ U) (hU : IsOpen U) {X : Curve} {t y : ℝ} {n : ℕ} (hX : X.run t = realPt y) (hy : (y : ℂ) ∈ U)
    (H : Before C K b₁ s g X t n σ) : Before C K b₂ s g X t n σ := by
  obtain ⟨a, ha, H⟩ := H
  have h1 : ∀ᶠ r in 𝓝 t, X.run r ∈ sph U := (N17_2Window.continuous_run X).continuousAt.eventually ((sph_open hU).mem_nhds (hX ▸ mem_sph.2 hy))
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨max a (t - δ), max_lt ha (by linarith), fun u hu hu0 x hx => h.turn hU ?_ (H u ⟨(le_max_left _ _).trans_lt hu.1, hu.2⟩ hu0 x hx)⟩
  have h3 := h2 (y := u) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [(le_max_right a (t - δ)).trans_lt hu.1, hu.2])
  rw [hx] at h3; exact mem_sph.1 h3

/-- Valid data without a change off `0` are constant on the two sides. -/
theorem flat_side {b : Steps} (hb : b.valid) (hc : ∀ y ∈ b.changes, y = 0) {x y : ℝ} (hx : x ∈ s.ray) (hy : y ∈ s.ray) : b.value x = b.value y := by
  have ho : IsOpen s.ray := by
    show IsOpen {x : ℝ | 0 < s.sign * x}
    exact isOpen_lt continuous_const (by fun_prop)
  have hcv : Convex ℝ s.ray := by
    intro a (ha : 0 < s.sign * a) c (hc : 0 < s.sign * c) p q hp hq hpq
    show 0 < s.sign * (p * a + q * c)
    rcases hp.eq_or_lt with h | h
    · have : q = 1 := by linarith
      rw [← h, this]; simpa using hc
    · nlinarith [mul_pos h ha, mul_nonneg hq hc.le]
  have hl : ∀ p ∈ s.ray, HasDerivAt b.value 0 p := fun p hp => by
    have h1 : ∀ᶠ q in 𝓝 p, b.value q = b.value p := hb p fun h => N56_9Fin.ray_ne hp (hc p h)
    exact (hasDerivAt_const p (b.value p)).congr_of_eventuallyEq h1
  exact ho.is_const_of_deriv_eq_zero hcv.isPreconnected (fun p hp => (hl p hp).differentiableAt.differentiableWithinAt) (fun p hp => (hl p hp).deriv) hx hy

theorem ray_or {y : ℝ} (hy : y ≠ 0) : ∃ s : Side, y ∈ s.ray := by
  rcases hy.lt_or_gt with h | h
  · exact ⟨.left, by show 0 < Side.left.sign * y; simp only [Side.sign]; linarith⟩
  · exact ⟨.right, by show 0 < Side.right.sign * y; simp only [Side.sign]; linarith⟩

/-- **The comparison for a common end** `a = ∞`. -/
theorem pair_aff (hK : narrow K) (hL : Loaded (dual K) C J Q E) {l τ : ℝ} (hl : 0 < l) (T : Change D V (mv l τ) G A (mvS l τ) U)
    (H₁ : Host C K w (fun j => mv l τ (z j)) g₁) (H₂ : Host C K w z g₂) (hc : ∀ y ∈ (w.outerSteps K).changes, y = 0) (hz : ∀ i, z i ∈ H)
    (hLk : Links K w D V (mv l τ) G z g₂ g₁) {j : ℕ} (hj : z j ∈ points D) (hs : Same U (centeredOut (dual K) g₁) (centeredOut (dual K) g₂'))
    (hF : Fit l τ (centeredOut (dual K) g₂) (centeredOut (dual K) g₂')) (h0 : ((0 : ℝ) : ℂ) ∉ U) (hτ : ((τ : ℝ) : ℂ) ∉ U)
    (hq : ∀ (s : Side) (x : ℝ), ((l * x + τ : ℝ) : ℂ) ∈ U → (l * x + τ ∈ s.ray ↔ x ∈ s.ray)) (s : Side) :
    ((stoppedArm K w (-(mv l τ (z j))⁻¹) g₁ s).map exchange).through (sph U)ᶜ = (((stoppedArm K w (-(z j)⁻¹) g₂ s).map exchange).map (mvS l τ)).through (sph U)ᶜ := by
  obtain ⟨L₁, τ₁, S₁, e₁⟩ := (H₁.seat j).main hc s U
  obtain ⟨-, τ₂, S₂, e₂⟩ := (H₂.seat j).main hc s univ
  rw [e₁, e₂]
  have hbv := N47_2Fin.outerSteps_valid K w
  set b₁ := clean (w.outerSteps K) with hb₁
  have hv₁ : b₁.valid := N59_1Fin.clean_valid hbv
  have hc₁ : ∀ y ∈ b₁.changes, y = 0 := fun y hy => by
    by_contra hn
    have h1 : y ∉ (w.outerSteps K).changes := fun h => hn (hc y h)
    have h2 := (N47_2Fin.Wal.mem_jump hbv).1 hy
    obtain ⟨h3, h4⟩ := N5_2Fin.lim_eq_of_notMem hbv h1
    exact h2 (h3.trans h4.symm)
  set b : Steps := ⟨b₁.value, b₁.changes ∪ (mvB l τ b₁).changes⟩ with hb
  have hoff : ∀ y : ℝ, (y : ℂ) ∈ U → y ∉ b.changes := fun y hy h => by
    rcases Finset.mem_union.1 h with h | h
    · rw [hc₁ y h] at hy; exact h0 hy
    · obtain ⟨x, rfl⟩ := fold_side hl τ y
      have := hc₁ x ((mvB_mem hl b₁ x).1 h)
      rw [this, mul_zero, zero_add] at hy; exact hτ hy
  have a₁ : Agree b₁ b U := ⟨Finset.subset_union_left, hoff, fun _ _ => rfl⟩
  have a₂ : Agree (mvB l τ b₁) b U := ⟨Finset.subset_union_right, hoff, fun y hy => by
    obtain ⟨x, rfl⟩ := fold_side hl τ y
    rw [mvB_value hl]
    have hy0 : l * x + τ ≠ 0 := fun h => h0 (by rw [← h]; exact hy)
    obtain ⟨σ, hσ⟩ := ray_or hy0
    exact flat_side hv₁ hc₁ ((hq σ x hy).1 hσ) hσ⟩
  have hUo := T.opn
  refine pair_core hK hL T H₁ H₂ hc hz hLk hj (g₂' := g₂') (b := b) (q := (· ∈ s.ray)) hs
    { L₁ with real := fun t ht y hy hyU => ?_ } { S₁ with ex := fun t ht hle y hy hyU => ?_ } (Ioo_subset_Icc_self S₂.time) fun ψ pX sX => ?_
  · obtain ⟨n, σ, R, P⟩ := L₁.real t ht y hy hyU
    exact ⟨n, σ, a₁.turn hUo hyU R, a₁.before hUo hy hyU P⟩
  · obtain ⟨n, σ, R, P, h⟩ := S₁.ex t ht hle y hy hyU
    exact ⟨n, σ, a₁.turn hUo hyU R, a₁.before hUo hy hyU P, h⟩
  have L₂ := ((H₂.seat j).main hc s univ).1
  have pre : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : ℝ, ((outBank K w (-(z j)⁻¹) g₂ s).map (mvS l τ)).run (ψ t) = realPt y →
      ∃ x : ℝ, y = l * x + τ ∧ (outBank K w (-(z j)⁻¹) g₂ s).run t = realPt x := fun t ht y hy => by
    obtain ⟨x, rfl⟩ := fold_side hl τ y
    rw [pX.run t ht, ← mvS_real] at hy
    exact ⟨x, rfl, mvS_inj hl hy⟩
  refine ⟨fun t ht y hy hyU => ?_, ⟨pX.inner sX S₂.time, fun t' ht' hle y hy hyU => ?_, fun _ => ?_⟩⟩
  · obtain ⟨x, rfl, hx⟩ := pre t (Ioo_subset_Icc_self ht) y hy
    obtain ⟨n, σ, R, P⟩ := L₂.real t ht x hx (mem_univ _)
    exact ⟨n, σ, a₂.turn hUo hyU (turn_mv hl hF pX sX (Ioo_subset_Icc_self ht) R), a₂.before hUo hy hyU (before_mv hl hF pX sX ht P)⟩
  · obtain ⟨t, htI, rfl⟩ := pX.surj le_rfl zero_le_one le_rfl (x := t') (by rw [pX.zero, pX.one]; exact Ioo_subset_Icc_self ht')
    have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne htI.1 fun h => ht'.1.ne (by rw [← h, pX.zero]), lt_of_le_of_ne htI.2 fun h => ht'.2.ne (by rw [h, pX.one])⟩
    have hτI := Ioo_subset_Icc_self S₂.time
    obtain ⟨x, rfl, hx⟩ := pre t htI y hy
    obtain ⟨n, σ, R, P, h⟩ := S₂.ex t ht ((sX.le_iff_le htI hτI).1 hle) x hx (mem_univ _)
    refine ⟨n, σ, a₂.turn hUo hyU (turn_mv hl hF pX sX htI R), a₂.before hUo hy hyU (before_mv hl hF pX sX ht P), ?_⟩
    rw [sX.injOn.eq_iff htI hτI, h]
    exact and_congr_right fun _ => (hq s x hyU).symm
  · have hτI := Ioo_subset_Icc_self S₂.time
    by_cases hp : (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ ∈ sph univ
    · obtain ⟨x, hx⟩ := S₂.real hp
      exact ⟨l * x + τ, by rw [pX.run τ₂ hτI, hx, mvS_real]⟩
    · rename_i hin
      have : (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ = pole := by
        induction h : (outBank K w (-(z j)⁻¹) g₂ s).run τ₂ using OnePoint.rec with
        | infty => rfl
        | coe p => exact absurd ⟨p, mem_univ _, h.symm⟩ hp
      rw [pX.run τ₂ hτI, this] at hin
      exact absurd hin T.pole

end MoT.Num.N24_8
