import IGBlueprint.Lib.N62_7FinCrv

/-!
# Piece 28.C5, part A: a curve is determined by its parts in a dense family of time intervals (deterministic)

* `run_moves`: the run of a curve which is not one point is constant on no interval.
* `join`: two functions on `[0,1]` whose parts in the intervals `(s j, t j)` and `(s' j, t' j)` are the same curves, for families of
  intervals which are dense and in the same order, give the same curve ("continuity on their dense time union").
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real NNReal

namespace MoT.S28C5

/-- **The run of a curve is constant on no interval.** -/
theorem run_moves {c : Curve} {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (hne : c.run z ≠ c.run 0) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ x ∈ Icc a b, c.run x ≠ c.run a := by
  by_contra! H
  set p := c.rep with hp
  have hcl : ∀ t, Curve.clock p t = (t : ℝ) * Curve.clock p 1 := (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  let A : unitInterval := ⟨a, ha, hab.le.trans hb⟩
  let B : unitInterval := ⟨b, ha.trans hab.le, hb⟩
  have hAB : A ≤ B := hab.le
  have hc : ∀ x : unitInterval, A ≤ x → x ≤ B → p x = p A := fun x h1 h2 => by
    have := H x ⟨h1, h2⟩
    rwa [N1_2.run_eq_rep c x, show c.run a = c.rep A from N1_2.run_eq_rep c A] at this
  have h0 : ∀ y, sdist y y = 0 := fun y => N1_2.sdist_self y
  have htv : ∀ n, N4_3Rep.tv p B n ≤ N4_3Rep.tv p A n := fun n => by
    refine (N4_3Rep.tv_le_add p hAB (N4_3Rep.dn_pos n) le_rfl (fun x y h1 h2 h3 h4 => ?_) fun y h1 h2 => ?_).trans (add_zero _).le
    · rw [hc x h1 h2, hc y h3 h4, h0]; exact N4_3Rep.dn_pos n
    · rw [hc y h1 h2, h0]
  have h1 : Curve.clock p B ≤ Curve.clock p A := by
    rw [N4_3Rep.clock_eq, N4_3Rep.clock_eq]
    refine Summable.tsum_le_tsum (fun n => ?_) (N4_3Rep.summable_term p B) (N4_3Rep.summable_term p A)
    exact mul_le_mul_of_nonneg_left (N4_3Rep.ratio_le (N4_3Rep.tv_nonneg p B (N4_3Rep.dn_pos n)) (htv n)) (N4_3Rep.dn_pos n).le
  rw [hcl B, hcl A] at h1
  have h2 := N4_3Rep.clock_nonneg p 1
  have h3 : Curve.clock p 1 = 0 := by
    have h4 : b * Curve.clock p 1 ≤ a * Curve.clock p 1 := h1
    nlinarith
  refine hne ?_
  have h4 : Curve.clock p 0 = Curve.clock p ⟨z, hz⟩ := by rw [hcl 0, hcl ⟨z, hz⟩, h3]; simp
  have := N4_3Rep.eq_of_clock_eq p (show (0 : unitInterval) ≤ ⟨z, hz⟩ from hz.1) h4
  rw [show c.run z = c.rep ⟨z, hz⟩ from N1_2.run_eq_rep c ⟨z, hz⟩, show c.run 0 = c.rep 0 from N1_2.run_eq_rep c 0]
  exact this.symm

variable {f g : ℝ → Sph}

/-- One block: the change of clock from a function to another one which gives the same curve and is constant on no interval. -/
theorem block_clock {F G : ℝ → Sph} (hF : Continuous F) (hG : Continuous G)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, G x ≠ G a) (e : Curve.ofFun F = Curve.ofFun G) :
    ∃ θ : ℝ → ℝ, N62_7Fin.Clk θ ∧ ∀ u ∈ Icc (0 : ℝ) 1, G (θ u) = F u := by
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hF.continuousOn
  obtain ⟨ψ, hψ⟩ := N62_7Fin.exists_clocked hG.continuousOn
  have hs : StrictMonoOn ψ (Icc 0 1) := hψ.strict hn
  choose! θ h1 h2 using fun u (hu : u ∈ Icc (0 : ℝ) 1) => hψ.surj (hφ.maps hu)
  refine ⟨θ, ⟨fun u hu v hv huv => ?_, h1, fun v hv => ?_⟩, fun u hu => ?_⟩
  · refine (hs.le_iff_le (h1 u hu) (h1 v hv)).1 ?_
    rw [h2 u hu, h2 v hv]; exact hφ.mono hu hv huv
  · obtain ⟨u, hu, hu'⟩ := hφ.surj (hψ.maps hv)
    exact ⟨u, hu, hs.injOn (h1 u hu) hv ((h2 u hu).trans hu')⟩
  · rw [← hψ.run _ (h1 u hu), h2 u hu, ← e, hφ.run u hu]

/-- The same for the parts of two functions in two intervals. -/
theorem part_clock (hf : Continuous f) (hg : Continuous g) {s t s' t' : ℝ} (h1 : s < t) (h0' : 0 ≤ s') (h1' : s' < t') (h2' : t' ≤ 1)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, g x ≠ g a)
    (e : Curve.ofFun (fun u => f (s + (t - s) * u)) = Curve.ofFun fun u => g (s' + (t' - s') * u)) :
    ∃ θ : ℝ → ℝ, MonotoneOn θ (Icc s t) ∧ MapsTo θ (Icc s t) (Icc s' t') ∧ SurjOn θ (Icc s t) (Icc s' t') ∧ ∀ x ∈ Icc s t, g (θ x) = f x := by
  have d : 0 < t - s := sub_pos.2 h1
  have d' : 0 < t' - s' := sub_pos.2 h1'
  obtain ⟨θ, hθ, h⟩ := block_clock (hf.comp (by fun_prop : Continuous fun u => s + (t - s) * u))
    (hg.comp (by fun_prop : Continuous fun u => s' + (t' - s') * u)) (fun a b ha hab hb => by
      obtain ⟨x, hx, hx'⟩ := hn (s' + (t' - s') * a) (s' + (t' - s') * b) (by positivity) (by nlinarith) (by nlinarith)
      refine ⟨(x - s') / (t' - s'), ⟨(le_div_iff₀ d').2 (by linarith [hx.1]), (div_le_iff₀ d').2 (by linarith [hx.2])⟩, ?_⟩
      show g (s' + (t' - s') * ((x - s') / (t' - s'))) ≠ _
      rw [mul_div_cancel₀ _ d'.ne', add_sub_cancel]; exact hx') e
  have hm : ∀ {x}, x ∈ Icc s t → (x - s) / (t - s) ∈ Icc (0 : ℝ) 1 := fun hx =>
    ⟨div_nonneg (by linarith [hx.1]) d.le, (div_le_one d).2 (by linarith [hx.2])⟩
  refine ⟨fun x => s' + (t' - s') * θ ((x - s) / (t - s)), fun x hx y hy hxy => ?_, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_⟩
  · have := hθ.mono (hm hx) (hm hy) (div_le_div_of_nonneg_right (by linarith) d.le)
    simp only; nlinarith
  · have := hθ.maps (hm hx)
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  · obtain ⟨u, hu, hu'⟩ := hθ.surj (show (y - s') / (t' - s') ∈ Icc (0 : ℝ) 1 from
      ⟨div_nonneg (by linarith [hy.1]) d'.le, (div_le_one d').2 (by linarith [hy.2])⟩)
    refine ⟨s + (t - s) * u, ⟨by nlinarith [hu.1], by nlinarith [hu.2]⟩, ?_⟩
    simp only
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ d.ne', hu', mul_div_cancel₀ _ d'.ne', add_sub_cancel]
  · have := h _ (hm hx)
    simp only [Function.comp_apply] at this
    rwa [mul_div_cancel₀ _ d.ne', add_sub_cancel] at this

/-- **Two curves with the same parts in the same order, on a dense union of times, are the same.** -/
theorem join {J : Type} (hf : Continuous f) (hg : Continuous g) {s t s' t' : J → ℝ} (h0 : ∀ j, 0 ≤ s j) (h1 : ∀ j, s j < t j)
    (h2 : ∀ j, t j ≤ 1) (h0' : ∀ j, 0 ≤ s' j) (h1' : ∀ j, s' j < t' j) (h2' : ∀ j, t' j ≤ 1)
    (ord : ∀ i j, i ≠ j → (t i ≤ s j ∧ t' i ≤ s' j) ∨ (t j ≤ s i ∧ t' j ≤ s' i))
    (dense : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j, (Ioo a b ∩ Ioo (s j) (t j)).Nonempty)
    (dense' : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ j, (Ioo a b ∩ Ioo (s' j) (t' j)).Nonempty)
    (hn : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → ∃ x ∈ Icc a b, g x ≠ g a)
    (e : ∀ j, Curve.ofFun (fun u => f (s j + (t j - s j) * u)) = Curve.ofFun fun u => g (s' j + (t' j - s' j) * u)) :
    Curve.ofFun f = Curve.ofFun g := by
  choose θ m1 m2 m3 m4 using fun j => part_clock hf hg (h1 j) (h0' j) (h1' j) (h2' j) hn (e j)
  let S : ℝ → Set ℝ := fun x => insert 0 {y | ∃ j, ∃ x' ∈ Ioo (s j) (t j), x' ≤ x ∧ y = θ j x'}
  have hS : ∀ x, ∀ y ∈ S x, 0 ≤ y ∧ y ≤ 1 := by
    rintro x y (rfl | ⟨j, x', hx', -, rfl⟩)
    · exact ⟨le_rfl, zero_le_one⟩
    · have := m2 j (Ioo_subset_Icc_self hx')
      exact ⟨(h0' j).trans this.1, this.2.trans (h2' j)⟩
  have hb : ∀ x, BddAbove (S x) := fun x => ⟨1, fun y hy => (hS x y hy).2⟩
  let Φ : ℝ → ℝ := fun x => sSup (S x)
  have hΦm : Monotone Φ := fun x y hxy => csSup_le_csSup (hb y) ⟨0, mem_insert _ _⟩
    (insert_subset_insert fun z ⟨j, x', hx', hl, hz⟩ => ⟨j, x', hx', hl.trans hxy, hz⟩)
  have hΦI : ∀ x, Φ x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨le_csSup (hb x) (mem_insert _ _), csSup_le ⟨0, mem_insert _ _⟩ fun y hy => (hS x y hy).2⟩
  have hΦ : ∀ j, ∀ x ∈ Ioo (s j) (t j), Φ x = θ j x := by
    intro j x hx
    have hx1 := m2 j (Ioo_subset_Icc_self hx)
    refine le_antisymm (csSup_le ⟨0, mem_insert _ _⟩ ?_) (le_csSup (hb x) (Or.inr ⟨j, x, hx, le_rfl, rfl⟩))
    rintro y (rfl | ⟨i, x', hx', hl, rfl⟩)
    · exact (h0' j).trans hx1.1
    · by_cases hij : i = j
      · subst hij; exact m1 i (Ioo_subset_Icc_self hx') (Ioo_subset_Icc_self hx) hl
      · rcases ord i j hij with ⟨-, h⟩ | ⟨h, -⟩
        · exact ((m2 i (Ioo_subset_Icc_self hx')).2.trans h).trans hx1.1
        · exact absurd (hl.trans_lt hx.2) (h.trans_lt hx'.1).not_gt
  let ψ : unitInterval → unitInterval := fun x => ⟨Φ x, hΦI x⟩
  have hψm : Monotone ψ := fun x y h => hΦm h
  have hψd : DenseRange ψ := by
    refine dense_of_exists_between fun a b hab => ?_
    obtain ⟨j, y, hy, hy'⟩ := dense' a b a.2.1 hab b.2.2
    obtain ⟨x, hx, rfl⟩ := m3 j (Ioo_subset_Icc_self hy')
    have hx' : x ∈ Ioo (s j) (t j) := by
      refine ⟨lt_of_le_of_ne hx.1 fun h => ?_, lt_of_le_of_ne hx.2 fun h => ?_⟩
      · obtain ⟨z, hz, hz'⟩ := m3 j ⟨le_rfl, (h1' j).le⟩
        have := m1 j hx hz (h ▸ hz.1)
        rw [hz'] at this; exact absurd hy'.1 this.not_gt
      · obtain ⟨z, hz, hz'⟩ := m3 j ⟨(h1' j).le, le_rfl⟩
        have := m1 j hz hx (h ▸ hz.2)
        rw [hz'] at this; exact absurd hy'.2 this.not_gt
    refine ⟨ψ ⟨x, (h0 j).trans hx.1, hx.2.trans (h2 j)⟩, mem_range_self _, ?_, ?_⟩
    · show (a : ℝ) < Φ x; rw [hΦ j x hx']; exact hy.1
    · show Φ x < (b : ℝ); rw [hΦ j x hx']; exact hy.2
  have hψc : Continuous ψ := hψm.continuous_of_denseRange hψd
  have hψs : Function.Surjective ψ := range_eq_univ.1 ((isCompact_range hψc).isClosed.closure_eq ▸ hψd.closure_range)
  have he : ∀ x : unitInterval, g (ψ x) = f x := by
    have hcl : IsClosed {x : unitInterval | g (ψ x) = f x} :=
      isClosed_eq (hg.comp (continuous_subtype_val.comp hψc)) (hf.comp continuous_subtype_val)
    have hd : Dense {x : unitInterval | g (ψ x) = f x} := by
      refine dense_of_exists_between fun a b hab => ?_
      obtain ⟨j, x, hx, hx'⟩ := dense a b a.2.1 hab b.2.2
      refine ⟨⟨x, (h0 j).trans hx'.1.le, hx'.2.le.trans (h2 j)⟩, ?_, hx.1, hx.2⟩
      show g (Φ x) = f x
      rw [hΦ j x hx', m4 j x (Ioo_subset_Icc_self hx')]
    exact fun x => (hcl.closure_eq ▸ hd.closure_eq ▸ mem_univ x : x ∈ {x : unitInterval | g (ψ x) = f x})
  refine N62_7Fin.ofFun_reparam hg.continuousOn (φ := Φ) ⟨hΦm.monotoneOn _, fun x _ => hΦI x, fun y hy => ?_⟩ fun u hu => he ⟨u, hu⟩
  obtain ⟨x, hx⟩ := hψs ⟨y, hy⟩
  exact ⟨x, x.2, congrArg Subtype.val hx⟩

end MoT.S28C5
