import MoT.Num.N23_C4SineA
import InteractingSLE.Foundations.Topology.Jordan.Crossing

/-! # A path from `0` to the circle keeps a component of the half disc away from one side -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Complex
open scoped Topology

namespace MoT.N23.C4Sine

open QuantumZipper InteractingSLE.Foundations.Jordan

/-- A path across a rectangle from left to right meets a path from bottom to top. -/
theorem crossing_of_joinedIn {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) {S T : Set ℂ} {x x' y y' : ℂ}
    (hS : JoinedIn S x x') (hT : JoinedIn T y y') (hSr : ∀ z ∈ S, z.re ∈ Icc a b ∧ z.im ∈ Icc c d)
    (hTr : ∀ z ∈ T, z.re ∈ Icc a b ∧ z.im ∈ Icc c d) (hx : x.re = a) (hx' : x'.re = b) (hy : y.im = c)
    (hy' : y'.im = d) : (S ∩ T).Nonempty := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq⟩ := hT
  set P : ℂ → Plane := fun z => !₂[z.re, z.im] with hP
  have hPc : Continuous P := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_re
    · exact continuous_im
  set r : ℝ → ℝ := fun t => (t + 1) / 2 with hr
  have hrc : Continuous r := by fun_prop
  have hmem : ∀ {u v : ℂ} (w : Path u v) {U : Set ℂ}, (∀ t, w t ∈ U) → ∀ t, w.extend t ∈ U := by
    intro u v w U hw t
    exact hw _
  have key := crossing (InteractingSLE.Foundations.Jordan.Brouwer.brouwerFPT) hab hcd
    (fun t => P (p.extend (r t))) (fun t => P (q.extend (r t)))
    (hPc.comp (p.continuous_extend.comp hrc)).continuousOn
    (hPc.comp (q.continuous_extend.comp hrc)).continuousOn
    (fun t _ => by simpa [hP] using hSr _ (hmem p hp (r t)))
    (fun t _ => by simpa [hP] using hTr _ (hmem q hq (r t)))
    (by simp [hP, hr, hx]) (by simp [hP, hr, hx']) (by simp [hP, hr, hy]) (by simp [hP, hr, hy'])
  obtain ⟨s, -, t, -, h⟩ := key
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  simp [hP] at h0 h1
  have e : p.extend (r s) = q.extend (r t) := Complex.ext h0 h1
  exact ⟨_, hmem p hp (r s), e ▸ hmem q hq (r t)⟩

theorem joinedIn_segment {S : Set ℂ} {x y : ℂ} (h : segment ℝ x y ⊆ S) : JoinedIn S x y :=
  (((convex_segment x y).isPathConnected ⟨x, left_mem_segment _ _ _⟩).joinedIn x (left_mem_segment _ _ _) y
    (right_mem_segment _ _ _)).mono h

theorem mem_segment_coords {x y z : ℂ} (hz : z ∈ segment ℝ x y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ z.re = a * x.re + b * y.re ∧ z.im = a * x.im + b * y.im := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  exact ⟨a, b, ha, hb, hab, by simp, by simp⟩

/-- A path from `0` to the outside of the half disc keeps the component of `q` away from one of the two sides. -/
theorem half_disc_side {γ : ℝ → ℂ} {ρ : ℝ} (hρ : 0 < ρ) (hγ : ContinuousOn γ (Icc 0 1)) (h0 : γ 0 = 0)
    (h1 : ρ ≤ ‖γ 1‖) (hH : ∀ x ∈ Ioc (0 : ℝ) 1, γ x ∈ H) {q : ℂ} (hq : q ∈ H) (hqρ : ‖q‖ < ρ)
    (hqγ : q ∉ γ '' Icc 0 1) :
    (∀ x ∈ Ioc 0 ρ, (x : ℂ) ∉ closure (connectedComponentIn ((H ∩ ball 0 ρ) \ γ '' Icc 0 1) q)) ∨
      (∀ x ∈ Ioc 0 ρ, ((-x : ℝ) : ℂ) ∉ closure (connectedComponentIn ((H ∩ ball 0 ρ) \ γ '' Icc 0 1) q)) := by
  set O := (H ∩ ball 0 ρ) \ γ '' Icc 0 1 with hO
  set V := connectedComponentIn O q with hV
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  obtain ⟨⟨x₁, hx₁, hc₁⟩, x₂, hx₂, hc₂⟩ := hcon
  have hOo : IsOpen O := (isOpen_H.inter isOpen_ball).sdiff (isCompact_Icc.image_of_continuousOn hγ).isClosed
  have hqO : q ∈ O := ⟨⟨hq, by rwa [mem_ball_zero_iff]⟩, hqγ⟩
  have hVo : IsOpen V := hOo.connectedComponentIn
  have hVp : IsPathConnected V := hVo.isConnected_iff_isPathConnected.1 (isConnected_connectedComponentIn_iff.2 hqO)
  have hVO : V ⊆ O := connectedComponentIn_subset _ _
  -- the first time the path reaches the circle
  set A := Icc (0 : ℝ) 1 ∩ (fun x => ‖γ x‖) ⁻¹' Ici ρ with hA
  have hAc : IsClosed A := hγ.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hAne : A.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩
  have hAb : BddBelow A := ⟨0, fun x hx => hx.1.1⟩
  set T := sInf A with hT
  have hTA : T ∈ A := hAc.csInf_mem hAne hAb
  have hTρ : ρ ≤ ‖γ T‖ := hTA.2
  have hT0 : 0 < T := by
    refine lt_of_le_of_ne hTA.1.1 fun h => ?_
    rw [← h, h0, norm_zero] at hTρ
    linarith
  have hTle : ∀ x ∈ Icc 0 T, ‖γ x‖ ≤ ρ := by
    intro x hx
    rcases hx.2.lt_or_eq with h | h
    · refine le_of_lt (not_le.1 fun h' => ?_)
      exact absurd (csInf_le hAb ⟨⟨hx.1, hx.2.trans hTA.1.2⟩, h'⟩) (not_le.2 h)
    · obtain ⟨u, hu, e⟩ : ρ ∈ (fun x => ‖γ x‖) '' Icc 0 T :=
        intermediate_value_Icc hT0.le (hγ.norm.mono (Icc_subset_Icc_right hTA.1.2))
          ⟨by simp [h0, hρ.le], hTρ⟩
      replace e : ‖γ u‖ = ρ := e
      have : T ≤ u := csInf_le hAb ⟨⟨hu.1, hu.2.trans hTA.1.2⟩, e.ge⟩
      rw [h, ← le_antisymm hu.2 this, e]
  have hTn : ‖γ T‖ = ρ := le_antisymm (hTle T ⟨hT0.le, le_rfl⟩) hTρ
  set g := γ T with hg
  have hgH : 0 < g.im := hH T ⟨hT0, hTA.1.2⟩
  have hgre : |g.re| ≤ ρ := hTn ▸ abs_re_le_norm g
  have hgim : g.im ≤ ρ := hTn ▸ (le_abs_self _).trans (abs_im_le_norm g)
  set bot : ℂ := ⟨0, -ρ⟩ with hbot
  set top : ℂ := ⟨g.re, 2 * ρ⟩ with htop
  set SP : Set ℂ := segment ℝ bot 0 ∪ γ '' Icc 0 T ∪ segment ℝ g top with hSP
  have hSPc : IsCompact SP := by
    have seg : ∀ a b : ℂ, IsCompact (segment ℝ a b) := by
      intro a b
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
    exact ((seg _ _).union (isCompact_Icc.image_of_continuousOn (hγ.mono (Icc_subset_Icc_right hTA.1.2)))).union
      (seg _ _)
  -- the three parts of the first path
  have hP : ∀ z ∈ SP, (z.re = 0 ∧ -ρ ≤ z.im ∧ z.im ≤ 0) ∨ (z ∈ γ '' Icc 0 1 ∧ ‖z‖ ≤ ρ ∧ (z = 0 ∨ 0 < z.im)) ∨
      (0 < z.im ∧ ρ ≤ ‖z‖ ∧ |z.re| ≤ ρ ∧ z.im ≤ 2 * ρ) := by
    rintro z ((hz | hz) | hz)
    · obtain ⟨a, b, ha, hb, hab, hre, him⟩ := mem_segment_coords hz
      refine Or.inl ⟨by simpa [hbot] using hre, ?_⟩
      have him' : z.im = -(a * ρ) := by simpa [hbot] using him
      rw [him']
      constructor <;> nlinarith
    · obtain ⟨u, hu, rfl⟩ := hz
      refine Or.inr (Or.inl ⟨mem_image_of_mem _ ⟨hu.1, hu.2.trans hTA.1.2⟩, hTle u hu, ?_⟩)
      rcases hu.1.lt_or_eq with h | h
      · exact Or.inr (hH u ⟨h, hu.2.trans hTA.1.2⟩)
      · exact Or.inl (h ▸ h0)
    · obtain ⟨a, b, ha, hb, hab, hre, him⟩ := mem_segment_coords hz
      have hre' : z.re = g.re := by
        rw [hre]; simp only [htop]; rw [← add_mul, hab, one_mul]
      have him' : z.im = a * g.im + b * (2 * ρ) := by simpa [htop] using him
      have hle : g.im ≤ z.im := by rw [him']; nlinarith
      refine Or.inr (Or.inr ⟨hgH.trans_le hle, ?_, hre' ▸ hgre, by rw [him']; nlinarith⟩)
      rw [← hTn]
      refine le_of_sq_le_sq ?_ (norm_nonneg z)
      rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply, hre']
      nlinarith
  have hreal : ∀ x : ℝ, x ≠ 0 → (x : ℂ) ∉ SP := by
    intro x hx h
    rcases hP _ h with ⟨h, -⟩ | ⟨-, -, h | h⟩ | ⟨h, -⟩
    · exact hx (by simpa using h)
    · exact hx (by exact_mod_cast h)
    · simp at h
    · simp at h
  have hVP : ∀ z ∈ V, z ∉ SP := by
    intro z hz h
    have hzO := hVO hz
    have hzim : 0 < z.im := hzO.1.1
    have hzn : ‖z‖ < ρ := mem_ball_zero_iff.1 hzO.1.2
    rcases hP _ h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨-, h, -⟩
    · linarith
    · exact hzO.2 h
    · linarith
  -- short segments from the two boundary points into `V`
  have hshort : ∀ x : ℝ, x ≠ 0 → |x| ≤ ρ → (x : ℂ) ∈ closure V →
      ∃ v ∈ V, ∀ z ∈ segment ℝ (x : ℂ) v, z ∉ SP ∧ |z.re| ≤ 2 * ρ ∧ -ρ ≤ z.im ∧ z.im ≤ 2 * ρ := by
    intro x hx hxρ hcl
    obtain ⟨ε, hε, hεs⟩ := Metric.isOpen_iff.1 hSPc.isClosed.isOpen_compl _ (hreal x hx)
    have hδ : 0 < min ε (ρ / 2) := lt_min hε (by linarith)
    obtain ⟨v, hv, hvd⟩ := Metric.mem_closure_iff.1 hcl _ hδ
    refine ⟨v, hv, fun z hz => ?_⟩
    have hzb : z ∈ ball (x : ℂ) (min ε (ρ / 2)) :=
      (convex_ball _ _).segment_subset (mem_ball_self hδ) (by rwa [mem_ball, dist_comm]) hz
    refine ⟨hεs (ball_subset_ball (min_le_left _ _) hzb), ?_⟩
    have hzd : ‖z - x‖ < ρ / 2 := by
      rw [← dist_eq_norm]; exact (mem_ball.1 hzb).trans_le (min_le_right _ _)
    have hre := (abs_re_le_norm (z - x)).trans_lt hzd
    have him := (abs_im_le_norm (z - x)).trans_lt hzd
    rw [sub_re, ofReal_re, abs_lt] at hre
    rw [sub_im, ofReal_im, sub_zero, abs_lt] at him
    rw [abs_le] at hxρ ⊢
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hx₁0 : x₁ ≠ 0 := hx₁.1.ne'
  have hx₂0 : -x₂ ≠ 0 := neg_ne_zero.2 hx₂.1.ne'
  have hx₁a : |x₁| ≤ ρ := by rw [abs_of_pos hx₁.1]; exact hx₁.2
  have hx₂a : |-x₂| ≤ ρ := by rw [abs_neg, abs_of_pos hx₂.1]; exact hx₂.2
  obtain ⟨v₁, hv₁, hs₁⟩ := hshort x₁ hx₁0 hx₁a hc₁
  obtain ⟨v₂, hv₂, hs₂⟩ := hshort (-x₂) hx₂0 hx₂a hc₂
  -- the second path
  set SQ : Set ℂ := {z | z ∉ SP ∧ |z.re| ≤ 2 * ρ ∧ -ρ ≤ z.im ∧ z.im ≤ 2 * ρ} with hSQ
  have hrealseg : ∀ u v : ℝ, (∀ t ∈ uIcc u v, t ≠ 0 ∧ |t| ≤ 2 * ρ) → segment ℝ (u : ℂ) v ⊆ SQ := by
    intro u v h z hz
    obtain ⟨a, b, ha, hb, hab, hre, him⟩ := mem_segment_coords hz
    have hzim : z.im = 0 := by simpa using him
    have hmem : z.re ∈ uIcc u v := by
      rw [← segment_eq_uIcc]
      exact ⟨a, b, ha, hb, hab, by simpa using hre.symm⟩
    have hz' : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [hzim])
    refine ⟨hz' ▸ hreal _ (h _ hmem).1, (h _ hmem).2, ?_, ?_⟩ <;> rw [hzim] <;> linarith
  have hQ : JoinedIn SQ ((-(2 * ρ) : ℝ) : ℂ) ((2 * ρ : ℝ) : ℂ) := by
    have j1 : JoinedIn SQ ((-(2 * ρ) : ℝ) : ℂ) ((-x₂ : ℝ) : ℂ) := by
      refine joinedIn_segment (hrealseg _ _ fun t ht => ?_)
      rw [uIcc_of_le (by linarith [hx₂.2])] at ht
      refine ⟨by linarith [ht.2, hx₂.1], abs_le.2 ⟨ht.1, by linarith [ht.2, hx₂.1]⟩⟩
    have j2 : JoinedIn SQ ((-x₂ : ℝ) : ℂ) v₂ := joinedIn_segment fun z hz => hs₂ z hz
    have j3 : JoinedIn SQ v₂ v₁ := by
      refine (hVp.joinedIn _ hv₂ _ hv₁).mono fun z hz => ?_
      have hzO := hVO hz
      have hzn : ‖z‖ < ρ := mem_ball_zero_iff.1 hzO.1.2
      have hre := abs_le.1 ((abs_re_le_norm z).trans hzn.le)
      have hzim : 0 < z.im := hzO.1.1
      have him := (le_abs_self _).trans (abs_im_le_norm z)
      exact ⟨hVP z hz, abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    have j4 : JoinedIn SQ v₁ (x₁ : ℂ) := (joinedIn_segment (S := SQ) fun z hz => hs₁ z hz).symm
    have j5 : JoinedIn SQ (x₁ : ℂ) ((2 * ρ : ℝ) : ℂ) := by
      refine joinedIn_segment (hrealseg _ _ fun t ht => ?_)
      rw [uIcc_of_le (by linarith [hx₁.2])] at ht
      refine ⟨by linarith [ht.1, hx₁.1], abs_le.2 ⟨by linarith [ht.1, hx₁.1], ht.2⟩⟩
    exact (((j1.trans j2).trans j3).trans j4).trans j5
  have hPj : JoinedIn SP bot top := by
    have j1 : JoinedIn SP bot 0 := joinedIn_segment fun z hz => Or.inl (Or.inl hz)
    have j2 : JoinedIn SP 0 g := by
      refine JoinedIn.ofLine (f := fun t => γ (t * T)) ?_ (by simp [h0]) (by simp [hg]) ?_
      · refine hγ.comp (by fun_prop) fun t ht => ?_
        exact ⟨mul_nonneg ht.1 hT0.le, (mul_le_of_le_one_left hT0.le ht.2).trans hTA.1.2⟩
      · rintro _ ⟨t, ht, rfl⟩
        exact Or.inl (Or.inr ⟨t * T, ⟨mul_nonneg ht.1 hT0.le, mul_le_of_le_one_left hT0.le ht.2⟩, rfl⟩)
    have j3 : JoinedIn SP g top := joinedIn_segment fun z hz => Or.inr hz
    exact (j1.trans j2).trans j3
  have hPr : ∀ z ∈ SP, z.re ∈ Icc (-(2 * ρ)) (2 * ρ) ∧ z.im ∈ Icc (-ρ) (2 * ρ) := by
    intro z hz
    rcases hP z hz with ⟨h1, h2, h3⟩ | ⟨-, h2, h3⟩ | ⟨h1, -, h3, h4⟩
    · exact ⟨⟨by linarith, by linarith⟩, h2, by linarith⟩
    · have hre := abs_le.1 ((abs_re_le_norm z).trans h2)
      have him := abs_le.1 ((abs_im_le_norm z).trans h2)
      exact ⟨⟨by linarith, by linarith⟩, him.1, by linarith⟩
    · have hre := abs_le.1 h3
      exact ⟨⟨by linarith, by linarith⟩, by linarith, h4⟩
  obtain ⟨z, hz1, hz2⟩ := crossing_of_joinedIn (a := -(2 * ρ)) (b := 2 * ρ) (c := -ρ) (d := 2 * ρ) (by linarith)
    (by linarith) hQ hPj (fun z hz => ⟨abs_le.1 hz.2.1, hz.2.2⟩) hPr (by simp) (by simp) (by simp [hbot])
    (by simp [htop])
  exact hz1.1 hz2

end MoT.N23.C4Sine
