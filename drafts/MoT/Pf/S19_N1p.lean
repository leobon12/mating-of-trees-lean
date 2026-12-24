import MoT.Pf.S19_N1o
import InteractingSLE.Foundations.Topology.ThetaCurve

/-!
# 19.N19.1: the pieces of a half carry all the length of the walls

At a time `t` of a wall which is visited once, near which the wall is an arc, and which does not lie
on the other wall, the wall has two sides: a small disk minus the arc is covered by two connected
sets off the arc (crosscuts of a disk). The point is in the closure of the interior of the half, so
one of the two sides meets this interior; its component is a piece of the half, and the point is on
the boundary of this piece. The only place on the boundary of the chart which can give this point is
on the bank of the wall, so `t` is in the time interval of the piece. The times which are left out
have no length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint Metric
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1p

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N1 MoT.Pf.S19_N1o QuantumZipper.CA
open InteractingSLE.Foundations.ThetaCurve

local notation "QH" => QuantumZipper.H

/-! ## Arcs of a circle -/

lemma eq_of_exp_I {x y : ℝ} (h : Complex.exp ((x : ℂ) * Complex.I) = Complex.exp ((y : ℂ) * Complex.I))
    (hxy : |x - y| < 2 * π) : x = y := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have h1 : x = y + n * (2 * π) := by simpa using congrArg Complex.im hn
  have h2 : |(n : ℝ)| * (2 * π) < 1 * (2 * π) := by
    rw [h1, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hxy
    rwa [one_mul]
  have h3 : |(n : ℝ)| < 1 := lt_of_mul_lt_mul_right h2 Real.two_pi_pos.le
  have h4 : |n| < 1 := by exact_mod_cast h3
  have h5 : n = 0 := Int.abs_lt_one_iff.1 h4
  simp [h1, h5]

/-- The arc of the circle about `z` which starts at `a` and turns by the angle `p`. -/
def circArc (z a : ℂ) (p : ℝ) : ℝ → ℂ := fun s => z + (a - z) * Complex.exp (((s * p : ℝ) : ℂ) * Complex.I)

lemma norm_circArc (z a : ℂ) (p s : ℝ) : ‖circArc z a p s - z‖ = ‖a - z‖ := by
  rw [circArc, add_sub_cancel_left, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma isArcFrom_circArc {z a b : ℂ} {p : ℝ} (ha : a ≠ z) (hp : p ≠ 0) (hp' : |p| < 2 * π)
    (hb : circArc z a p 1 = b) : IsArcFrom (circArc z a p) a b := by
  refine ⟨?_, ?_, by simp [circArc], hb⟩
  · unfold circArc; fun_prop
  · intro s hs s' hs' h
    have h1 := mul_left_cancel₀ (sub_ne_zero.2 ha) (add_left_cancel h)
    refine mul_right_cancel₀ hp (eq_of_exp_I h1 ?_)
    rw [← sub_mul, abs_mul]
    have : |s - s'| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hs.2, hs'.1], by linarith [hs'.2, hs.1]⟩
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg p) this) hp'

/-- Two points of a circle cut it into two arcs. -/
lemma circle_split {z a b : ℂ} {r : ℝ} (hr : 0 < r) (ha : ‖a - z‖ = r) (hb : ‖b - z‖ = r) (hab : a ≠ b) :
    ∃ u v : ℝ → ℂ, IsArcFrom u a b ∧ IsArcFrom v a b ∧ arc u ∩ arc v ⊆ {a, b} ∧
      arc u ∪ arc v = sphere z r := by
  have haz : a ≠ z := fun e => by rw [e, sub_self, norm_zero] at ha; exact hr.ne ha
  have haz' : a - z ≠ 0 := sub_ne_zero.2 haz
  have hunit : ∀ x : ℂ, ‖x - z‖ = r → ∃ ψ : ℝ, 0 ≤ ψ ∧ ψ < 2 * π ∧
      x = z + (a - z) * Complex.exp ((ψ : ℂ) * Complex.I) := by
    intro x hx
    set w := (x - z) / (a - z) with hw
    have hn : ‖w‖ = 1 := by rw [hw, norm_div, hx, ha, div_self hr.ne']
    have he : Complex.exp ((w.arg : ℂ) * Complex.I) = w := by
      have := Complex.norm_mul_exp_arg_mul_I w
      rwa [hn, Complex.ofReal_one, one_mul] at this
    have hx' : x = z + (a - z) * w := by rw [hw, mul_div_cancel₀ _ haz']; ring
    have h1 := Complex.neg_pi_lt_arg w
    have h2 := Complex.arg_le_pi w
    have hπ := Real.pi_pos
    by_cases h0 : 0 ≤ w.arg
    · exact ⟨w.arg, h0, by linarith, by rw [he]; exact hx'⟩
    · refine ⟨w.arg + 2 * π, by linarith, by linarith [not_le.1 h0], ?_⟩
      rw [Complex.ofReal_add, add_mul, Complex.exp_add, he]
      push_cast
      rw [Complex.exp_two_pi_mul_I, mul_one]
      exact hx'
  obtain ⟨φ, hφ0, hφ1, hφ⟩ := hunit b hb
  have hφ0' : 0 < φ := by
    refine hφ0.lt_of_ne fun e => hab ?_
    rw [hφ, ← e]
    simp
  have hper : ∀ θ : ℝ, Complex.exp (((θ - 2 * π : ℝ) : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
    intro θ
    have h2 : Complex.exp (((2 * π : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I]
    rw [Complex.ofReal_sub, sub_mul (θ : ℂ), Complex.exp_sub, h2, div_one]
  have hu : IsArcFrom (circArc z a φ) a b := by
    refine isArcFrom_circArc haz hφ0'.ne' (by rwa [abs_of_pos hφ0']) ?_
    rw [circArc, one_mul, ← hφ]
  have hv : IsArcFrom (circArc z a (φ - 2 * π)) a b := by
    have hneg : φ - 2 * π < 0 := by linarith
    refine isArcFrom_circArc haz hneg.ne (by rw [abs_of_neg hneg]; linarith) ?_
    rw [circArc, one_mul, hper φ, ← hφ]
  have hmem : ∀ (p s : ℝ), circArc z a p s ∈ sphere z r := fun p s => by
    rw [mem_sphere_iff_norm, norm_circArc, ha]
  refine ⟨_, _, hu, hv, ?_, Subset.antisymm ?_ ?_⟩
  · rintro x ⟨⟨s, hs, rfl⟩, s', hs', h⟩
    have h1 := (mul_left_cancel₀ haz' (add_left_cancel h)).symm
    have h2 : 0 ≤ s * φ := mul_nonneg hs.1 hφ0
    have h3 : s' * (φ - 2 * π) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs'.1 (by linarith)
    have h4 : s * φ ≤ φ := mul_le_of_le_one_left hφ0 hs.2
    have h5 : φ - 2 * π ≤ s' * (φ - 2 * π) := by
      have := mul_le_mul_of_nonpos_right hs'.2 (show φ - 2 * π ≤ 0 by linarith)
      rwa [one_mul] at this
    rcases (show s * φ - s' * (φ - 2 * π) ≤ 2 * π by linarith).lt_or_eq with hlt | he
    · have h6 := eq_of_exp_I h1 (by rw [abs_of_nonneg (by linarith)]; exact hlt)
      have h7 : s * φ = 0 := by linarith
      have h8 : s = 0 := (mul_eq_zero.1 h7).resolve_right hφ0'.ne'
      exact Or.inl (by rw [h8]; exact hu.2.2.1)
    · have h7 : s * φ = φ := by linarith
      have h8 : s = 1 := mul_right_cancel₀ hφ0'.ne' (by rw [h7, one_mul])
      exact Or.inr (mem_singleton_iff.2 (by rw [h8]; exact hu.2.2.2))
  · rintro x (⟨s, -, rfl⟩ | ⟨s, -, rfl⟩) <;> exact hmem _ _
  · intro x hx
    obtain ⟨ψ, h0, h1, he⟩ := hunit x (mem_sphere_iff_norm.1 hx)
    by_cases h : ψ ≤ φ
    · refine Or.inl ⟨ψ / φ, ⟨div_nonneg h0 hφ0, (div_le_one hφ0').2 h⟩, ?_⟩
      rw [circArc, div_mul_cancel₀ _ hφ0'.ne', ← he]
    · have hd : 0 < 2 * π - φ := by linarith
      refine Or.inr ⟨(2 * π - ψ) / (2 * π - φ), ⟨div_nonneg (by linarith) hd.le,
        (div_le_one hd).2 (by linarith [not_le.1 h])⟩, ?_⟩
      have e : (2 * π - ψ) / (2 * π - φ) * (φ - 2 * π) = ψ - 2 * π := by
        rw [show φ - 2 * π = -(2 * π - φ) by ring, mul_neg, div_mul_cancel₀ _ hd.ne']
        ring
      rw [circArc, e, hper ψ, ← he]

/-- A preconnected set off the circle which meets the open disk lies in it. -/
lemma subset_ball_of_disjoint {z : ℂ} {r : ℝ} {K : Set ℂ} (hK : IsPreconnected K) (hd : Disjoint K (sphere z r))
    {x : ℂ} (hx : x ∈ K) (hxr : x ∈ ball z r) : K ⊆ ball z r := by
  intro y hy
  by_contra hc
  rw [mem_ball, not_lt] at hc
  rw [mem_ball] at hxr
  obtain ⟨w, hw, e⟩ := hK.intermediate_value hx hy (continuous_id.dist continuous_const).continuousOn
    (show r ∈ Icc (dist x z) (dist y z) from ⟨hxr.le, hc⟩)
  exact disjoint_left.1 hd hw e

lemma jordanIn_sphere {z : ℂ} {r : ℝ} (hr : 0 < r) : InteractingSLE.WangWu.jordanIn (sphere z r) = ball z r := by
  apply Subset.antisymm
  · rintro x ⟨hx, hb⟩
    by_contra hc
    rw [mem_ball, not_lt] at hc
    have hlt : r < dist x z := hc.lt_of_ne fun e => hx e.symm
    have hxz : 0 < ‖x - z‖ := by rw [← dist_eq_norm]; exact hr.trans hlt
    set ρ : ℝ → ℂ := fun t => z + (t : ℂ) * (x - z) with hρ
    have hd : ∀ t : ℝ, 1 ≤ t → dist (ρ t) z = t * ‖x - z‖ := by
      intro t ht
      rw [dist_eq_norm, hρ]
      simp only [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (zero_le_one.trans ht)]
    have hsub : ρ '' Ici 1 ⊆ connectedComponentIn (sphere z r)ᶜ x := by
      refine (isPreconnected_Ici.image ρ (by rw [hρ]; fun_prop)).subset_connectedComponentIn
        ⟨1, self_mem_Ici, by simp [hρ]⟩ ?_
      rintro _ ⟨t, ht, rfl⟩ h
      rw [mem_sphere, hd t ht] at h
      have := le_mul_of_one_le_left hxz.le (mem_Ici.1 ht)
      rw [← dist_eq_norm] at this h
      linarith
    obtain ⟨M, hM⟩ := (hb.subset hsub).subset_closedBall z
    have ht : 1 ≤ max 1 ((M + 1) / ‖x - z‖) := le_max_left _ _
    have h1 := hM ⟨_, ht, rfl⟩
    rw [mem_closedBall, hd _ ht] at h1
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 ((M + 1) / ‖x - z‖)) hxz.le
    rw [div_mul_cancel₀ _ hxz.ne'] at h2
    linarith
  · intro x hx
    have hxs : x ∉ sphere z r := fun h => (mem_ball.1 hx).ne h
    exact ⟨hxs, isBounded_ball.subset (subset_ball_of_disjoint isPreconnected_connectedComponentIn
      (disjoint_left.2 fun w hw => connectedComponentIn_subset _ _ hw)
      (mem_connectedComponentIn hxs) hx)⟩

/-! ## The two sides of an arc -/

/-- Near an inner point of an arc, the complement of the arc in a small disk lies in two connected subsets of a
larger disk without the arc. -/
lemma two_sides {g : ℝ → ℂ} {c d t R : ℝ} (hg : ContinuousOn g (Icc c d)) (hi : InjOn g (Icc c d))
    (ht : t ∈ Ioo c d) (hR : 0 < R) :
    ∃ δ > 0, ∃ W1 W2 : Set ℂ, IsPreconnected W1 ∧ IsPreconnected W2 ∧ W1 ⊆ ball (g t) R \ g '' Icc c d ∧
      W2 ⊆ ball (g t) R \ g '' Icc c d ∧ ball (g t) δ \ g '' Icc c d ⊆ W1 ∪ W2 := by
  set z := g t with hz
  have htI : t ∈ Icc c d := Ioo_subset_Icc_self ht
  have hcI : c ∈ Icc c d := left_mem_Icc.2 (ht.1.trans ht.2).le
  have hdI : d ∈ Icc c d := right_mem_Icc.2 (ht.1.trans ht.2).le
  set f : ℝ → ℝ := fun s => ‖g s - z‖ with hf
  have hfc : ContinuousOn f (Icc c d) := (hg.sub continuousOn_const).norm
  have hft : f t = 0 := by simp [hf, hz]
  have hfpos : ∀ s ∈ Icc c d, s ≠ t → 0 < f s := fun s hs hne =>
    norm_pos_iff.2 (sub_ne_zero.2 fun e => hne (hi hs htI e))
  set r : ℝ := min R (min (f c) (f d)) / 2 with hr
  have hm : 0 < min R (min (f c) (f d)) :=
    lt_min hR (lt_min (hfpos c hcI ht.1.ne) (hfpos d hdI ht.2.ne'))
  have hr0 : 0 < r := by rw [hr]; linarith
  have hrR : r ≤ R := by have := min_le_left R (min (f c) (f d)); rw [hr]; linarith
  have hrc : r ≤ f c := by
    have := (min_le_right R (min (f c) (f d))).trans (min_le_left _ _); rw [hr]; linarith
  have hrd : r ≤ f d := by
    have := (min_le_right R (min (f c) (f d))).trans (min_le_right _ _); rw [hr]; linarith
  -- the last time before `t` and the first time after `t` on the circle
  have hsub1 : Icc c t ⊆ Icc c d := Icc_subset_Icc le_rfl ht.2.le
  have hsub2 : Icc t d ⊆ Icc c d := Icc_subset_Icc ht.1.le le_rfl
  obtain ⟨α, hα, hαmax⟩ : ∃ α, IsGreatest (Icc c t ∩ f ⁻¹' Ici r) α := by
    have hcl := (hfc.mono hsub1).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := r))
    exact (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isGreatest
      ⟨c, left_mem_Icc.2 ht.1.le, hrc⟩
  obtain ⟨β, hβ, hβmin⟩ : ∃ β, IsLeast (Icc t d ∩ f ⁻¹' Ici r) β := by
    have hcl := (hfc.mono hsub2).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := r))
    exact (isCompact_Icc.of_isClosed_subset hcl inter_subset_left).exists_isLeast
      ⟨d, right_mem_Icc.2 ht.2.le, hrd⟩
  have hαt : α < t := hα.1.2.lt_of_ne fun e => by
    have h1 : r ≤ f α := hα.2
    rw [e, hft] at h1
    exact absurd h1 (not_le.2 hr0)
  have htβ : t < β := hβ.1.1.lt_of_ne' fun e => by
    have h1 : r ≤ f β := hβ.2
    rw [e, hft] at h1
    exact absurd h1 (not_le.2 hr0)
  have hfα : f α = r := by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc' hαt.le
      (hfc.mono (Icc_subset_Icc hα.1.1 ht.2.le)) (show r ∈ Icc (f t) (f α) from ⟨hft ▸ hr0.le, hα.2⟩)
    have : s ≤ α := hαmax ⟨⟨hα.1.1.trans hs.1, hs.2⟩, e.ge⟩
    rwa [le_antisymm this hs.1] at e
  have hfβ : f β = r := by
    obtain ⟨s, hs, e⟩ := intermediate_value_Icc htβ.le
      (hfc.mono (Icc_subset_Icc ht.1.le hβ.1.2)) (show r ∈ Icc (f t) (f β) from ⟨hft ▸ hr0.le, hβ.2⟩)
    have : β ≤ s := hβmin ⟨⟨hs.1, hs.2.trans hβ.1.2⟩, e.ge⟩
    rwa [le_antisymm hs.2 this] at e
  have hin : ∀ s ∈ Ioo α β, f s < r := by
    intro s hs
    by_contra h
    rw [not_lt] at h
    rcases le_total s t with hst | hst
    · exact not_lt.2 (hαmax ⟨⟨hα.1.1.trans hs.1.le, hst⟩, h⟩) hs.1
    · exact not_lt.2 (hβmin ⟨⟨hst, hs.2.le.trans hβ.1.2⟩, h⟩) hs.2
  have hαβ : α < β := hαt.trans htβ
  have hJ : Icc α β ⊆ Icc c d := Icc_subset_Icc hα.1.1 hβ.1.2
  have hαI : α ∈ Icc c d := hJ (left_mem_Icc.2 hαβ.le)
  have hβI : β ∈ Icc c d := hJ (right_mem_Icc.2 hαβ.le)
  have hne : g α ≠ g β := fun e => hαβ.ne (hi hαI hβI e)
  -- the crosscut and the two arcs of the circle
  set w : ℝ → ℂ := fun s => g (α + s * (β - α)) with hw'
  have haff : ∀ s ∈ Icc (0 : ℝ) 1, α + s * (β - α) ∈ Icc α β := by
    intro s hs
    have h1 := mul_nonneg hs.1 (sub_nonneg.2 hαβ.le)
    have h2 := mul_le_of_le_one_left (sub_nonneg.2 hαβ.le) hs.2
    exact ⟨by linarith, by linarith⟩
  have hw : IsArcFrom w (g α) (g β) := by
    refine ⟨hg.comp (by fun_prop) fun s hs => hJ (haff s hs), fun s hs s' hs' e => ?_, by simp [hw'],
      by simp [hw']⟩
    have := hi (hJ (haff s hs)) (hJ (haff s' hs')) e
    exact mul_right_cancel₀ (sub_ne_zero.2 hαβ.ne') (add_left_cancel this)
  have harcw : arc w = g '' Icc α β := by
    apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, haff s hs, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      have h1 : 0 < β - α := sub_pos.2 hαβ
      refine ⟨(s - α) / (β - α), ⟨div_nonneg (by linarith [hs.1]) h1.le,
        (div_le_one h1).2 (by linarith [hs.2])⟩, ?_⟩
      show g (α + (s - α) / (β - α) * (β - α)) = g s
      rw [div_mul_cancel₀ _ h1.ne']
      congr 1
      ring
  obtain ⟨u, v, hu, hv, huv, hsph⟩ := circle_split (z := z) hr0 hfα hfβ hne
  have hus : arc u ⊆ sphere z r := hsph ▸ subset_union_left
  have hvs : arc v ⊆ sphere z r := hsph ▸ subset_union_right
  have hwsph : arc w ∩ sphere z r ⊆ {g α, g β} := by
    rw [harcw]
    rintro _ ⟨⟨s, hs, rfl⟩, h⟩
    have hfs : f s = r := mem_sphere_iff_norm.1 h
    rcases hs.1.lt_or_eq with h1 | h1
    · rcases hs.2.lt_or_eq with h2 | h2
      · exact absurd hfs (hin s ⟨h1, h2⟩).ne
      · exact Or.inr (mem_singleton_iff.2 (by rw [h2]))
    · exact Or.inl (by rw [← h1])
  have huw : arc u ∩ arc w ⊆ {g α, g β} := fun x hx => hwsph ⟨hx.2, hus hx.1⟩
  have hvw : arc v ∩ arc w ⊆ {g α, g β} := fun x hx => hwsph ⟨hx.2, hvs hx.1⟩
  have hjord : InteractingSLE.WangWu.jordanIn (arc u ∪ arc v) = ball z r := by
    rw [hsph, jordanIn_sphere hr0]
  have hinw : arcInt w ⊆ InteractingSLE.WangWu.jordanIn (arc u ∪ arc v) := by
    rw [hjord]
    rintro _ ⟨s, hs, rfl⟩
    rw [mem_ball_iff_norm]
    refine hin _ ⟨?_, ?_⟩
    · have := mul_pos hs.1 (sub_pos.2 hαβ)
      linarith
    · have := mul_lt_of_lt_one_left (sub_pos.2 hαβ) hs.2
      linarith
  have hcross := jordanIn_diff_arc hu hv hw huv huw hvw hinw
  rw [hjord] at hcross
  -- the rest of the arc stays away from `z`
  set F : Set ℂ := g '' (Icc c α ∪ Icc β d) with hF
  have hFsub : Icc c α ∪ Icc β d ⊆ Icc c d :=
    union_subset (Icc_subset_Icc le_rfl hαI.2) (Icc_subset_Icc hβI.1 le_rfl)
  have hFc : IsCompact F := (isCompact_Icc.union isCompact_Icc).image_of_continuousOn (hg.mono hFsub)
  have hzF : z ∉ F := by
    rintro ⟨s, hs, e⟩
    have := hi (hFsub hs) htI e
    rcases hs with h | h
    exacts [absurd (this ▸ h.2) (not_le.2 hαt), absurd (this ▸ h.1) (not_le.2 htβ)]
  obtain ⟨δ0, hδ0, hball⟩ := Metric.isOpen_iff.1 (hFc.isClosed.inter (isClosed_closedBall (x := z) (ε := r))).isOpen_compl
    z fun h => hzF h.1
  set δ := min δ0 r with hδ
  have hδ0' : 0 < δ := lt_min hδ0 hr0
  set A : Set ℂ := sphere z r ∪ arc w with hA
  set B : Set ℂ := sphere z r ∪ (F ∩ closedBall z r) with hB
  have hAc : IsCompact A := (isCompact_sphere z r).union hw.isCompact
  have hBc : IsCompact B := (isCompact_sphere z r).union (hFc.inter_right isClosed_closedBall)
  have hsplit : ∀ s ∈ Icc c d, g s ∈ arc w ∨ g s ∈ F := by
    intro s hs
    rcases le_total s α with h1 | h1
    · exact Or.inr ⟨s, Or.inl ⟨hs.1, h1⟩, rfl⟩
    rcases le_total s β with h2 | h2
    · exact Or.inl (harcw ▸ ⟨s, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inr ⟨s, Or.inr ⟨h2, hs.2⟩, rfl⟩
  have hAB : A ∩ B = sphere z r := by
    refine Subset.antisymm ?_ (subset_inter subset_union_left subset_union_left)
    rintro x ⟨h1 | h1, h2 | h2⟩
    · exact h1
    · exact h1
    · exact h2
    · rw [harcw] at h1
      obtain ⟨s, hs, rfl⟩ := h1
      obtain ⟨s', hs', e⟩ := h2.1
      have he := hi (hFsub hs') (hJ hs) e
      subst he
      rcases hs' with h | h
      · rw [le_antisymm h.2 hs.1]; exact hfα ▸ mem_sphere_iff_norm.2 rfl
      · rw [le_antisymm hs.2 h.1]; exact hfβ ▸ mem_sphere_iff_norm.2 rfl
  have hABp : IsPreconnected (A ∩ B) := by
    rw [hAB]
    exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) z r
  -- each face of the crosscut gives one connected side
  have key : ∀ J : Set ℂ, IsPreconnected J → J ⊆ ball z r \ arc w → ∃ W : Set ℂ, IsPreconnected W ∧
      W ⊆ ball z R \ g '' Icc c d ∧ ∀ x ∈ ball z δ \ g '' Icc c d, x ∈ J → x ∈ W := by
    intro J hJc hJs
    by_cases h : ∃ x1 ∈ ball z δ \ g '' Icc c d, x1 ∈ J
    swap
    · exact ⟨∅, isPreconnected_empty, empty_subset _, fun x hx hxJ => (h ⟨x, hx, hxJ⟩).elim⟩
    obtain ⟨x1, hx1, hx1J⟩ := h
    have hJA : J ⊆ Aᶜ := by
      intro x hx h
      rcases h with h | h
      · exact (mem_ball.1 (hJs hx).1).ne h
      · exact (hJs hx).2 h
    have hBball : ball z δ ⊆ Bᶜ := by
      intro x hx h
      have hx' : dist x z < δ := mem_ball.1 hx
      rcases h with h | h
      · exact (hx'.trans_le (min_le_right _ _)).ne h
      · exact hball (mem_ball.2 (hx'.trans_le (min_le_left _ _))) h
    have hnot : ∀ x ∈ ball z δ \ g '' Icc c d, x ∈ J → x ∉ A ∪ B := by
      intro x hx hxJ h
      rcases h with h | h
      exacts [hJA hxJ h, hBball hx.1 h]
    have hx1AB := hnot x1 hx1 hx1J
    have hx1r : x1 ∈ ball z r := (hJs hx1J).1
    refine ⟨connectedComponentIn (A ∪ B)ᶜ x1, isPreconnected_connectedComponentIn, ?_, fun x hx hxJ => ?_⟩
    · have hW : connectedComponentIn (A ∪ B)ᶜ x1 ⊆ ball z r :=
        subset_ball_of_disjoint isPreconnected_connectedComponentIn
          (disjoint_left.2 fun y hy h => connectedComponentIn_subset _ _ hy (Or.inl (Or.inl h)))
          (mem_connectedComponentIn hx1AB) hx1r
      intro y hy
      refine ⟨ball_subset_ball hrR (hW hy), ?_⟩
      rintro ⟨s, hs, e⟩
      have hyAB := connectedComponentIn_subset _ _ hy
      rcases hsplit s hs with h | h
      · exact hyAB (Or.inl (Or.inr (e ▸ h)))
      · exact hyAB (Or.inr (Or.inr ⟨e ▸ h, ball_subset_closedBall (hW hy)⟩))
    · exact Topo.janiszewski hAc hBc hABp hx1AB (hnot x hx hxJ)
        (hJc.subset_connectedComponentIn hx1J hJA hxJ)
        ((convex_ball z δ).isPreconnected.subset_connectedComponentIn hx1.1 hBball hx.1)
  have hface : ∀ u' : ℝ → ℂ, IsArcFrom u' (g α) (g β) → arc u' ∩ arc w ⊆ {g α, g β} →
      IsPreconnected (InteractingSLE.WangWu.jordanIn (arc u' ∪ arc w)) := fun u' h h' =>
    InteractingSLE.WangWu.isPreconnected_jordanIn (isJordanCurve_arc_union h hw h')
  have hsubf : ∀ J : Set ℂ, J ⊆ InteractingSLE.WangWu.jordanIn (arc u ∪ arc w) ∪
      InteractingSLE.WangWu.jordanIn (arc v ∪ arc w) → J ⊆ ball z r \ arc w := fun J h => hcross ▸ h
  obtain ⟨W1, p1, s1, c1⟩ := key _ (hface u hu huw) (hsubf _ subset_union_left)
  obtain ⟨W2, p2, s2, c2⟩ := key _ (hface v hv hvw) (hsubf _ subset_union_right)
  refine ⟨δ, hδ0', W1, W2, p1, p2, s1, s2, fun x hx => ?_⟩
  have h1 : x ∈ ball z r \ arc w :=
    ⟨ball_subset_ball (min_le_right _ _) hx.1, fun h => hx.2 (image_mono hJ (harcw ▸ h))⟩
  rw [hcross] at h1
  rcases h1 with h1 | h1
  exacts [Or.inl (c1 x hx h1), Or.inr (c2 x hx h1)]

/-! ## The pieces carry all the length -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- Both halves at time `0` are the closures of their interiors (17.N17.1, carried to the quantum clock). -/
def HalvesRegular (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ e : Side, halfImage η 0 e = closure (interior (halfImage η 0 e))

/-- The two walls at time `0` are locally injective inside `(0, 1)` (18.N18.8). -/
def WallsLocal (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ i : Side, ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) η 0 i).run (Icc (a - d) (a + d))

/-- **The time intervals of the pieces carry all the length of each wall.** -/
theorem fullLength_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hgood : RootGood γ P h ξ) (hclock : RootClock γ P h ξ) (hA : PieceCharts γ P h ξ)
    (hreg : HalvesRegular γ P h ξ) (hloc : WallsLocal γ P h ξ) : FullLength γ P h ξ := by
  filter_upwards [hgood, hclock, hA, hreg, hloc] with x hg hk hP hr hl
  intro η q e d hd s
  obtain ⟨S, h0, hG⟩ := hg
  change GoodWalks γ (h x) η S at hG
  change MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η at hk
  obtain ⟨hm, hp, hs⟩ := hk
  set A : Side → Curve := halfWalls e q.2 with hAdef
  have hAw : A = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
    funext s
    rw [hAdef]
    cases e <;> cases s <;> rfl
  set i := e.select s.opp s with hi
  set C := walk (γ ^ 2) η 0 i with hC
  set B := walk (γ ^ 2) η 0 i.opp with hB
  have hAs : A s = C := by rw [hAw]
  have hAo : A s.opp = B := by
    rw [hAw, hB, hi]
    cases e <;> cases s <;> rfl
  have hpole : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, (walk (γ ^ 2) η 0 j).run t ≠ pole := by
    intro j t ht hc
    have hends := (hG.ends 0 h0 j).2.2
    have : t ∈ (walk (γ ^ 2) η 0 j).times pole := ⟨Ioo_subset_Icc_self ht, hc⟩
    rw [hends] at this
    exact ht.2.ne this
  have hν1 : wallLen γ (h x) C (Ioo 0 1)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.2 (seen_subset _ _)) ((hG.common 0 h0 i).1 .left).1
  have hν2 := hG.simple 0 h0 i
  have hν3 := hG.other 0 h0 0 h0 i
  show wallLen γ (h x) (A s) (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0
  rw [hAs]
  refine measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ ∪ {a ∈ unitInterval | C.run a ∈ C.multiple} ∪
    {a ∈ Ioo (0 : ℝ) 1 | C.run a ∈ B.trace}) ?_ (measure_union_null (measure_union_null hν1 hν2) hν3)
  intro t ht
  by_contra hc
  have ht01 : t ∈ Ioo (0 : ℝ) 1 := by
    by_contra h'
    exact hc (Or.inl (Or.inl h'))
  have htI : t ∈ unitInterval := Ioo_subset_Icc_self ht01
  have honce : ∀ u ∈ unitInterval, C.run u = C.run t → u = t := by
    intro u hu e'
    by_contra hne
    exact hc (Or.inl (Or.inr ⟨htI, Set.one_lt_encard_iff.2 ⟨u, t, ⟨hu, e'⟩, ⟨htI, rfl⟩, hne⟩⟩))
  have hoff : C.run t ∉ B.trace := fun h' => hc (Or.inr ⟨ht01, h'⟩)
  refine ht ?_
  set z : ℂ := value (C.run t) with hz
  have hzt : pt z = C.run t := pt_value (hpole i t ht01)
  -- an arc of the wall around `t` and a disk which meets nothing else of the two walls
  obtain ⟨dt, hdt, hinj⟩ := hl i t ht01
  set c := max (t - dt) (t / 2) with hcdef
  set d' := min (t + dt) ((t + 1) / 2) with hddef
  have hc0 : 0 < c := lt_max_of_lt_right (by linarith [ht01.1])
  have hct : c < t := max_lt (by linarith) (by linarith [ht01.1])
  have htd : t < d' := lt_min (by linarith) (by linarith [ht01.2])
  have hd1 : d' < 1 := min_lt_of_right_lt (by linarith [ht01.2])
  have hcd : Icc c d' ⊆ Icc (t - dt) (t + dt) := Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hI01 : Icc c d' ⊆ Ioo (0 : ℝ) 1 := fun u hu => ⟨hc0.trans_le hu.1, hu.2.trans_lt hd1⟩
  set g : ℝ → ℂ := fun u => value (C.run u) with hgdef
  have hgc : ContinuousOn g (Icc c d') := fun u hu =>
    (continuousAt_value (hpole i u (hI01 hu))).comp_continuousWithinAt
      ((continuousOn_run C u (Ioo_subset_Icc_self (hI01 hu))).mono
        fun v hv => Ioo_subset_Icc_self (hI01 hv))
  have hptg : ∀ u ∈ Icc c d', pt (g u) = C.run u := fun u hu => pt_value (hpole i u (hI01 hu))
  have hgi : InjOn g (Icc c d') := by
    intro u hu v hv e'
    refine hinj (hcd hu) (hcd hv) ?_
    rw [← hptg u hu, ← hptg v hv, e']
  set K : Set Sph := C.run '' (Icc 0 c ∪ Icc d' 1) ∪ B.trace with hK
  have hKI : Icc 0 c ∪ Icc d' 1 ⊆ unitInterval :=
    union_subset (Icc_subset_Icc le_rfl (by linarith [ht01.2]))
      (Icc_subset_Icc (by linarith [ht01.1]) le_rfl)
  have hKc : IsClosed K :=
    (((isCompact_Icc.union isCompact_Icc).image_of_continuousOn ((continuousOn_run C).mono hKI)).union
      (isCompact_Icc.image_of_continuousOn (continuousOn_run B))).isClosed
  have hzK : pt z ∉ K := by
    rw [hzt]
    rintro (⟨u, hu, e'⟩ | h')
    · have := honce u (hKI hu) e'
      rcases hu with h' | h'
      exacts [absurd (this ▸ h'.2) (not_le.2 hct), absurd (this ▸ h'.1) (not_le.2 htd)]
    · exact hoff h'
  obtain ⟨R, hR, hRK⟩ := Metric.isOpen_iff.1 (hKc.isOpen_compl.preimage OnePoint.continuous_coe) z hzK
  obtain ⟨δ, hδ, W1, W2, p1, p2, s1, s2, hcov⟩ := two_sides hgc hgi ⟨hct, htd⟩ hR
  have hgt : g t = z := rfl
  rw [hgt] at s1 s2 hcov
  -- the two walls and the half
  have hcut : ∀ y : ℂ, y ∈ MoT.Sfc.cut η 0 ↔ pt y ∈ (walk (γ ^ 2) η 0 .left).trace ∨
      pt y ∈ (walk (γ ^ 2) η 0 .right).trace := by
    intro y
    rw [hG.frontier 0 h0]
    rfl
  have hcutC : ∀ y : ℂ, pt y ∈ C.trace → y ∈ MoT.Sfc.cut η 0 := by
    intro y hy
    rw [hcut]
    rw [hC] at hy
    cases hi' : i
    · rw [hi'] at hy; exact Or.inl hy
    · rw [hi'] at hy; exact Or.inr hy
  have hcutCB : ∀ y : ℂ, y ∈ MoT.Sfc.cut η 0 → pt y ∈ C.trace ∨ pt y ∈ B.trace := by
    intro y hy
    rw [hcut] at hy
    rw [hC, hB]
    cases i
    exacts [hy, hy.symm]
  have hzcut : z ∈ MoT.Sfc.cut η 0 := hcutC z ⟨t, htI, hzt.symm⟩
  have hzhalf : z ∈ halfImage η 0 e := by
    cases e
    exacts [hzcut.1, hzcut.2]
  have hint : interior (halfImage η 0 e) ⊆ (MoT.Sfc.cut η 0)ᶜ := by
    intro y hy hyc
    refine disjoint_left.1 (disjoint_interior_past hm hp.1 e) hy ?_
    cases e
    exacts [hyc.2, hyc.1]
  have hzcl : z ∈ closure (ball z δ ∩ interior (halfImage η 0 e)) :=
    isOpen_ball.inter_closure ⟨mem_ball_self hδ, (hr e).subset hzhalf⟩
  have hsub : ball z δ ∩ interior (halfImage η 0 e) ⊆
      W1 ∩ interior (halfImage η 0 e) ∪ W2 ∩ interior (halfImage η 0 e) := by
    rintro y ⟨hy, hyi⟩
    have hyg : y ∉ g '' Icc c d' := by
      rintro ⟨u, hu, e'⟩
      exact hint hyi (hcutC y ⟨u, Ioo_subset_Icc_self (hI01 hu), by rw [← e', hptg u hu]⟩)
    rcases hcov ⟨hy, hyg⟩ with h' | h'
    exacts [Or.inl ⟨h', hyi⟩, Or.inr ⟨h', hyi⟩]
  obtain ⟨W, hWp, hWs, hzW⟩ : ∃ W : Set ℂ, IsPreconnected W ∧ W ⊆ ball z R \ g '' Icc c d' ∧
      z ∈ closure (W ∩ interior (halfImage η 0 e)) := by
    have h' := closure_mono hsub hzcl
    rw [closure_union] at h'
    rcases h' with h' | h'
    exacts [⟨W1, p1, s1, h'⟩, ⟨W2, p2, s2, h'⟩]
  obtain ⟨y, hyW, hyi⟩ := closure_nonempty_iff.1 ⟨z, hzW⟩
  have hWcut : W ⊆ (MoT.Sfc.cut η 0)ᶜ := by
    intro y' hy' hyc
    have hyK : pt y' ∉ K := hRK (hWs hy').1
    rcases hcutCB y' hyc with h' | h'
    swap
    · exact hyK (Or.inr h')
    obtain ⟨u, hu, e'⟩ := h'
    by_cases hcase : u ∈ Icc c d'
    · refine (hWs hy').2 ⟨u, hcase, ?_⟩
      show value (C.run u) = y'
      rw [e']
      rfl
    · refine hyK (Or.inl ⟨u, ?_, e'⟩)
      rcases le_total u c with h1 | h1
      · exact Or.inl ⟨hu.1, h1⟩
      rcases le_total d' u with h2 | h2
      · exact Or.inr ⟨h2, hu.2⟩
      exact (hcase ⟨h1, h2⟩).elim
  -- the component of the complement of the walls which contains this side
  set V := connectedComponentIn (MoT.Sfc.cut η 0)ᶜ y with hV
  have hyc : y ∈ (MoT.Sfc.cut η 0)ᶜ := hWcut hyW
  have hWV : W ⊆ V := hWp.subset_connectedComponentIn hyW hWcut
  have hyV : y ∈ V := mem_connectedComponentIn hyc
  have hVc : IsComp (pt '' (MoT.Sfc.cut η 0)ᶜ) (pt '' V) := isComp_image_pt.2 ⟨y, hyc, rfl⟩
  obtain ⟨e', he', -⟩ := existsUnique_half hm hp hs hVc
  have hee : e' = e := by
    have h1 : IsComp (interior (halfImage η 0 e')) V := isComp_image_pt.1 he'
    obtain ⟨w, -, hVw⟩ := h1
    have hyi' : y ∈ interior (halfImage η 0 e') := by
      rw [hVw] at hyV
      exact connectedComponentIn_subset _ _ hyV
    by_contra hne
    have hopp : e' = e.opp := by
      cases e' <;> cases e
      exacts [(hne rfl).elim, rfl, rfl, (hne rfl).elim]
    rw [hopp] at hyi'
    exact disjoint_left.1 (disjoint_interior_past hm hp.1 e) hyi (interior_subset hyi')
  rw [hee] at he'
  obtain ⟨p, hpp, hpU⟩ := (hP e _).1 he'
  have hbead : ∀ k, (d.out k).isSome → IsPiece planeRegion A (d.piece k) := by
    intro k hk
    obtain ⟨⟨l, g'⟩, hg'⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨l', h', c', hr', hp', -⟩ := hd.1 k l g' hg'
    unfold RawChain.single at hr'
    split_ifs at hr' with h1
    have hq : (h', c') = q := (Prod.mk.inj (Option.some.inj hr')).2.symm
    have hc' : c' = q.2 := congrArg Prod.snd hq
    subst hc'
    exact hp'
  obtain ⟨m, hmo, -, hmU⟩ := hd.2.2.1 0 0 q.1 q.2 (by simp [RawChain.single]) p hpp
  refine mem_iUnion₂.2 ⟨m, hmo, ?_⟩
  have hPm := hbead m hmo
  set P' := d.piece m with hP'
  -- the point is on the boundary of the piece, hence on the bank of the wall
  have hzU : pt z ∈ closure P'.U := by
    rw [hmU, hpU]
    refine image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ?_)
    exact closure_mono (inter_subset_left.trans hWV) hzW
  have hUsub : P'.U ⊆ planeRegion \ ((A .left).trace ∪ (A .right).trace) := by
    obtain ⟨w, -, hw⟩ := hPm.1
    rw [hw]
    exact connectedComponentIn_subset _ _
  have hUoff : ∀ w ∈ P'.U, ∀ j : Side, w ∉ (A j).trace := by
    intro w hw j hj
    refine (hUsub hw).2 ?_
    cases j
    exacts [Or.inl hj, Or.inr hj]
  have hzB : pt z ∉ B.trace := fun h' => hzK (Or.inr h')
  have hF := (hPm.2 s).1
  have hbij : BijOn P'.F half P'.U := hF.1.1.2.2.1
  have hcont : ContinuousOn P'.F (closure half) := hF.1.2
  have himg : closure P'.U ⊆ P'.F '' closure half := by
    have hcpt : IsCompact (P'.F '' closure half) := isClosed_closure.isCompact.image_of_continuousOn hcont
    exact closure_minimal (hbij.image_eq ▸ image_mono subset_closure) hcpt.isClosed
  obtain ⟨w, hw, hFw⟩ := himg hzU
  have hbmem : ∀ j : Side, P'.b j ∈ unitInterval := by
    intro j
    obtain ⟨ha, hab, hb, -⟩ := (hPm.2 j).2
    exact ⟨(ha.trans_lt hab).le, hb⟩
  by_cases hwp : w = pole
  · refine (hzB ?_).elim
    rw [← hFw, hwp, ((hPm.2 s.opp).1).2.2, hAo]
    exact ⟨_, hbmem _, rfl⟩
  obtain ⟨v, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hwp
  have hvcl : v ∈ closure QH := by
    have h1 := (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.closure_eq_preimage_closure_image QH
    rw [h1]
    exact hw
  have hvim : 0 ≤ v.im := by
    have : QH = {z : ℂ | (0 : ℝ) < z.im} := rfl
    rwa [this, Complex.closure_setOfPred_lt_im] at hvcl
  rcases hvim.lt_or_eq with him | him
  · have h1 : P'.F (pt v) ∈ P'.U := hbij.mapsTo (mem_image_of_mem pt (show v ∈ QH from him))
    change P'.F (pt v) = pt z at hFw
    rw [hFw] at h1
    have h2 := hUoff _ h1 s
    rw [hAs] at h2
    exact (h2 ⟨t, htI, hzt.symm⟩).elim
  have hvr : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [← him])
  change P'.F (pt v) = pt z at hFw
  rw [hvr] at hFw
  set y0 := v.re with hy0
  rcases lt_trichotomy y0 0 with hneg | hzero | hpos
  on_goal 2 =>
    refine (hzB ?_).elim
    have h1 := ((hPm.2 s.opp).1).2.1
    rw [hzero, Complex.ofReal_zero] at hFw
    rw [← hFw, h1, hAo]
    obtain ⟨ha, hab, hb, -⟩ := (hPm.2 s.opp).2
    exact ⟨_, ⟨ha, (hab.trans_le hb).le⟩, rfl⟩
  all_goals
    obtain ⟨j, v', hv', e'⟩ : ∃ j : Side, ∃ v' > 0, j.sign * v' = y0 := by
      first
        | exact ⟨.left, -y0, neg_pos.2 ‹y0 < 0›, by simp [Side.sign]⟩
        | exact ⟨.right, y0, ‹0 < y0›, by simp [Side.sign]⟩
    obtain ⟨-, -, -, -, -, hum, hrun⟩ := (hPm.2 j).2
    have h1 := hrun v' hv'
    rw [e'] at h1
    change P'.F (pt (y0 : ℂ)) = _ at h1
    rw [hFw] at h1
    have humem : P'.u j v' ∈ Ioo (P'.a j) (P'.b j) := hum ▸ mem_image_of_mem _ hv'
    have huI : P'.u j v' ∈ unitInterval := by
      obtain ⟨ha, -, hb, -⟩ := (hPm.2 j).2
      exact ⟨ha.trans humem.1.le, humem.2.le.trans hb⟩
    have hjs : j = s := by
      by_contra hne
      have hj : j = s.opp := by
        cases j <;> cases s
        exacts [(hne rfl).elim, rfl, rfl, (hne rfl).elim]
      refine hzB ?_
      rw [h1, hj, hAo]
      exact ⟨_, hj ▸ huI, rfl⟩
    subst hjs
    rw [hAs, hzt] at h1
    rwa [honce _ huI h1.symm] at humem

end MoT.Pf.S19_N1p
