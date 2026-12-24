import QuantumZipper.Proofs.Complex.BasicsCayley

/-!
# 24.L3, auxiliaries

The automorphisms of the disk (continuity, a lower bound for distances, surjectivity), the disk minus a closed disk around a point of
the circle is connected, and a map with finitely many cluster values along connected sets has a limit.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ComplexConjugate

namespace MoT.Pf.S24_L3

/-- The automorphism `z ↦ c (z - a) / (1 - ā z)` of the disk. -/
def mob (a c z : ℂ) : ℂ := c * ((z - a) / (1 - conj a * z))

/-! ### The automorphisms of the disk -/

theorem mob_den {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have h1 : ‖conj a * z‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h1
  have := mul_le_of_le_one_right (norm_nonneg a) hz
  linarith

theorem continuousOn_mob {a c : ℂ} (ha : ‖a‖ < 1) : ContinuousOn (mob a c) (closedBall 0 1) := by
  unfold mob
  refine continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => ?_)
  exact mob_den ha (mem_closedBall_zero_iff.1 hz)

theorem dist_mob_ge {a c z x : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hz : ‖z‖ ≤ 1) (hx : ‖x‖ ≤ 1) :
    (1 - ‖a‖ ^ 2) / 4 * dist z x ≤ dist (mob a c z) (mob a c x) := by
  have h1 := mob_den ha hz
  have h2 := mob_den ha hx
  have hcc : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.conj_mul']; push_cast; ring
  have e : mob a c z - mob a c x
      = c * ((1 - ((‖a‖ ^ 2 : ℝ) : ℂ)) * (z - x)) / ((1 - conj a * z) * (1 - conj a * x)) := by
    unfold mob
    rw [← hcc, ← mul_sub, div_sub_div _ _ h1 h2, ← mul_div_assoc]
    congr 2
    ring
  have hb : ∀ y : ℂ, ‖y‖ ≤ 1 → ‖1 - conj a * y‖ ≤ 2 := fun y hy => by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one, norm_mul, RCLike.norm_conj]
    have := mul_le_of_le_one_right (norm_nonneg a) hy
    linarith
  have ha2 : 0 ≤ 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hn : ‖1 - ((‖a‖ ^ 2 : ℝ) : ℂ)‖ = 1 - ‖a‖ ^ 2 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg ha2]
  have hpos : 0 < ‖1 - conj a * z‖ * ‖1 - conj a * x‖ := mul_pos (norm_pos_iff.2 h1) (norm_pos_iff.2 h2)
  rw [dist_eq_norm, dist_eq_norm, e, norm_div, norm_mul, norm_mul, norm_mul, hc, one_mul, hn, le_div_iff₀ hpos]
  have h4 : ‖1 - conj a * z‖ * ‖1 - conj a * x‖ ≤ 4 := by
    nlinarith [hb z hz, hb x hx, norm_nonneg (1 - conj a * z), norm_nonneg (1 - conj a * x)]
  have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg ha2 (norm_nonneg (z - x)))
  linarith

theorem mob_surj {a c w : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (hw : ‖w‖ ≤ 1) : ∃ x : ℂ, ‖x‖ ≤ 1 ∧ mob a c x = w := by
  have hcc : c * conj c = 1 := by rw [Complex.mul_conj', hc]; norm_num
  have hc0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ one_pos)
  set v := conj c * w with hv
  have hv1 : ‖v‖ ≤ 1 := by rwa [hv, norm_mul, RCLike.norm_conj, hc, one_mul]
  have hna : ‖-a‖ < 1 := by rwa [norm_neg]
  set x := QuantumZipper.CA.diskMobius (-a) v with hx
  have h1 := QuantumZipper.CA.one_sub_sq_norm_diskMobius hna hv1
  have h2 : 0 ≤ 1 - ‖x‖ ^ 2 := by
    rw [hx, h1]
    refine div_nonneg (mul_nonneg ?_ ?_) (Complex.normSq_nonneg _)
    · rw [norm_neg]; nlinarith [norm_nonneg a]
    · nlinarith [norm_nonneg v]
  refine ⟨x, (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith), ?_⟩
  have h3 := QuantumZipper.CA.diskMobius_neg_diskMobius hna hv1
  rw [neg_neg, ← hx] at h3
  have e : mob a c x = c * QuantumZipper.CA.diskMobius a x := rfl
  rw [e, h3, hv, ← mul_assoc, hcc, one_mul]

/-! ### Topology of the domains -/

/-- The disk minus a closed disk around a point of the circle is connected. -/
theorem isPreconnected_cap {ρ : ℂ} (hρ : ‖ρ‖ = 1) {ε : ℝ} (hε : ε < 1) :
    IsPreconnected (ball (0 : ℂ) 1 \ closedBall ρ ε) := by
  set S := ball (0 : ℂ) 1 \ closedBall ρ ε with hS
  set B := ball (0 : ℂ) 1 ∩ ball (-ρ) 1 with hB
  have hBS : B ⊆ S := by
    rintro z ⟨hz, hz'⟩
    refine ⟨hz, fun h => ?_⟩
    rw [mem_closedBall] at h
    rw [mem_ball] at hz'
    have h1 := dist_triangle_left ρ (-ρ) z
    rw [dist_eq_norm ρ (-ρ), sub_neg_eq_add, ← two_mul, norm_mul, RCLike.norm_ofNat, hρ] at h1
    linarith
  have hBc : Convex ℝ B := (convex_ball _ _).inter (convex_ball _ _)
  have hBne : (-(1 / 2 : ℂ) * ρ) ∈ B := by
    have e1 : -(1 / 2 : ℂ) * ρ - -ρ = (1 / 2 : ℂ) * ρ := by ring
    constructor
    · rw [mem_ball_zero_iff, norm_mul, norm_neg, hρ]; norm_num
    · rw [mem_ball, dist_eq_norm, e1, norm_mul, hρ]; norm_num
  have hseg : ∀ z ∈ S, ∃ w ∈ B, segment ℝ z w ⊆ S := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz.1
    refine ⟨(1 / 4 : ℝ) • z + (3 / 4 : ℝ) • (-ρ), ⟨?_, ?_⟩, ?_⟩
    · rw [mem_ball_zero_iff]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, norm_smul, norm_neg, hρ, Real.norm_of_nonneg (by norm_num), Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [mem_ball, dist_eq_norm]
      have e : (1 / 4 : ℝ) • z + (3 / 4 : ℝ) • (-ρ) - -ρ = (1 / 4 : ℂ) * (z + ρ) := by
        simp only [Complex.real_smul]; push_cast; ring
      rw [e, norm_mul]
      have h1 : ‖z + ρ‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hρ]; linarith)
      have h2 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h2]; linarith
    · rw [segment_eq_image]
      rintro _ ⟨s, ⟨hs0, hs1⟩, rfl⟩
      set θ := s * (3 / 4) with hθ
      have hθ0 : 0 ≤ θ := by positivity
      have hθ1 : θ ≤ 3 / 4 := by nlinarith
      have e : (1 - s) • z + s • ((1 / 4 : ℝ) • z + (3 / 4 : ℝ) • (-ρ)) = z - (θ : ℂ) * (z + ρ) := by
        simp only [Complex.real_smul, hθ]
        push_cast
        ring
      change (1 - s) • z + s • ((1 / 4 : ℝ) • z + (3 / 4 : ℝ) • (-ρ)) ∈ S
      rw [e]
      have h1θ : ‖(1 : ℂ) - θ‖ = 1 - θ := by
        rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      constructor
      · rw [mem_ball_zero_iff]
        have e2 : z - θ * (z + ρ) = (1 - θ) * z - θ * ρ := by ring
        rw [e2]
        refine (norm_sub_le _ _).trans_lt ?_
        rw [norm_mul, norm_mul, h1θ, Complex.norm_real, Real.norm_of_nonneg hθ0, hρ]
        nlinarith
      · intro h
        rw [mem_closedBall, dist_eq_norm] at h
        have h0 : ε < ‖z - ρ‖ := by
          have := hz.2
          rw [mem_closedBall, dist_eq_norm, not_le] at this
          exact this
        -- the distance from `ρ` does not decrease towards `-ρ`
        have key : ‖z - ρ‖ ^ 2 ≤ ‖z - θ * (z + ρ) - ρ‖ ^ 2 := by
          have hρ2 : Complex.normSq ρ = 1 := by rw [Complex.normSq_eq_norm_sq, hρ, one_pow]
          have hz2 : Complex.normSq z ≤ 1 := by
            rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
          have e3 : Complex.normSq (z - θ * (z + ρ) - ρ)
              = Complex.normSq (z - ρ) + 2 * θ * (Complex.normSq ρ - Complex.normSq z)
                + θ ^ 2 * Complex.normSq (z + ρ) := by
            simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
              Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
            ring
          rw [e3, hρ2]
          nlinarith [Complex.normSq_nonneg (z + ρ), sq_nonneg θ]
        have := abs_le_abs_of_nonneg (norm_nonneg _) (show ‖z - ρ‖ ≤ ‖z - θ * (z + ρ) - ρ‖ from
          (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 key)
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at this
        linarith
  have e : S = ⋃₀ {t | ∃ z ∈ S, ∃ w ∈ B, segment ℝ z w ⊆ S ∧ t = segment ℝ z w ∪ B} := by
    refine Subset.antisymm (fun z hz => ?_) (sUnion_subset ?_)
    · obtain ⟨w, hw, hzw⟩ := hseg z hz
      exact ⟨_, ⟨z, hz, w, hw, hzw, rfl⟩, Or.inl (left_mem_segment ℝ z w)⟩
    · rintro _ ⟨z, _, w, _, hzw, rfl⟩
      exact union_subset hzw hBS
  rw [e]
  refine isPreconnected_sUnion (-(1 / 2 : ℂ) * ρ) _ ?_ ?_
  · rintro _ ⟨z, _, w, _, _, rfl⟩
    exact Or.inr hBne
  · rintro _ ⟨z, _, w, hw, _, rfl⟩
    exact IsPreconnected.union w (right_mem_segment ℝ z w) hw (convex_segment z w).isPreconnected hBc.isPreconnected

/-- A point of an open set in the closure of one of its components lies in it. -/
theorem mem_component_of_closure {O : Set ℂ} (hO : IsOpen O) {z y : ℂ} (hy : y ∈ O)
    (hcl : y ∈ closure (connectedComponentIn O z)) : y ∈ connectedComponentIn O z := by
  obtain ⟨v, hvy, hvz⟩ := mem_closure_iff.1 hcl _ (hO.connectedComponentIn (x := y)) (mem_connectedComponentIn hy)
  rw [connectedComponentIn_eq hvz, ← connectedComponentIn_eq hvy]
  exact mem_connectedComponentIn hy

/-- A connected set covered by finitely many disjoint small disks lies in one of them: so a map with finitely many cluster values
along a filter with connected basic sets has a limit. -/
theorem exists_tendsto_of_finite_cluster {f : ℂ → ℂ} {D : Set ℂ} {x : ℂ} (hx : x ∈ closure D)
    (hcon : ∀ r > 0, IsPreconnected (f '' (D ∩ ball x r))) (P : Set ℂ) (hP : P.Finite)
    (hcl : ∀ e > 0, ∃ r > 0, ∀ z ∈ D ∩ ball x r, ∃ p ∈ P, dist (f z) p < e) :
    ∃ y, Tendsto f (𝓝[D] x) (𝓝 y) := by
  have hne : (𝓝[D] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hx
  refine CompleteSpace.complete (f := map f (𝓝[D] x)) (Metric.cauchy_iff.2 ⟨inferInstance, fun e he => ?_⟩)
  obtain ⟨d, hd, hsep⟩ : ∃ d > 0, ∀ p ∈ P, ∀ q ∈ P, p ≠ q → d ≤ dist p q := by
    have h1 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ p ∈ P, ∀ q ∈ P, p ≠ q → d ≤ dist p q := by
      refine (hP.eventually_all).2 fun p _ => (hP.eventually_all).2 fun q _ => ?_
      by_cases h : p = q
      · exact Eventually.of_forall fun _ hc => (hc h).elim
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (eventually_le_nhds (dist_pos.2 h))] with d hd _ using hd
    obtain ⟨d, hd, hd0⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨d, hd0, hd⟩
  set η := min (d / 2) (e / 3) with hη
  have hη0 : 0 < η := lt_min (half_pos hd) (by linarith)
  obtain ⟨r, hr, hrs⟩ := hcl η hη0
  have hDr : (D ∩ ball x r).Nonempty := by
    obtain ⟨y, hy, hyD⟩ := mem_closure_iff.1 hx _ isOpen_ball (mem_ball_self hr)
    exact ⟨y, hyD, hy⟩
  obtain ⟨z₀, hz₀⟩ := hDr
  obtain ⟨p, hp, hz₀p⟩ := hrs z₀ hz₀
  have hsub : f '' (D ∩ ball x r) ⊆ ball p η := by
    have hdisj : Disjoint (ball p η) (⋃ q ∈ P \ {p}, ball q η) := by
      rw [disjoint_iUnion₂_right]
      intro q hq
      refine ball_disjoint_ball ?_
      have h1 := hsep p hp q hq.1 (Ne.symm hq.2)
      have h2 : η ≤ d / 2 := min_le_left _ _
      linarith
    refine (hcon r hr).subset_left_of_subset_union isOpen_ball (isOpen_biUnion fun _ _ => isOpen_ball) hdisj ?_
      ⟨f z₀, mem_image_of_mem _ hz₀, mem_ball.2 hz₀p⟩
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨q, hq, hzq⟩ := hrs z hz
    by_cases h : q = p
    · exact Or.inl (mem_ball.2 (h ▸ hzq))
    · exact Or.inr (mem_iUnion₂.2 ⟨q, ⟨hq, h⟩, mem_ball.2 hzq⟩)
  refine ⟨f '' (D ∩ ball x r), image_mem_map (inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x hr))), fun a ha b hb => ?_⟩
  have h1 := mem_ball.1 (hsub ha)
  have h2 := mem_ball.1 (hsub hb)
  have h3 := dist_triangle_right a b p
  have h4 : η ≤ e / 3 := min_le_right _ _
  linarith

end MoT.Pf.S24_L3
