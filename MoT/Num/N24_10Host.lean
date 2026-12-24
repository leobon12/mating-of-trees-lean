import MoT.Num.N24_10Far
import IGBlueprint.Lib.N36_3Change
import IGBlueprint.Lib.N49_1Fin

/-!
# 24.10: a disk with two ends is a turned round disk

`host_round`: the chart of a valid `DiskHost` is the round chart with some centre `u` of the half-plane, turned. `piece`: a path in the plane with a large image has
a piece with a large image which stays away from a given point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal

namespace MoT.Num.N24_10

/-- The round chart with values in the plane. -/
def rd (u : ℂ) (x : Sph) : ℂ := value (roundIn u x)

variable {u : ℂ}

theorem rd_spec (hu : u ∈ H) {x : Sph} (hx : x ∈ closure half) : roundIn u x = pt (rd u x) ∧ ‖rd u x‖ ≤ 1 ∧ diskToHalf u (pt (rd u x)) = x := by
  obtain ⟨h, h'⟩ := N47_2Fin.dth_roundIn hu hx
  rw [N47_2Fin.cdisc_eq] at h
  obtain ⟨z, hz, e⟩ := h
  have e' : rd u x = z := by unfold rd; rw [← e]; rfl
  rw [e']
  exact ⟨e.symm, mem_closedBall_zero_iff.1 hz, by rw [e]; exact h'⟩

theorem rd_cont (hu : u ∈ H) : ContinuousOn (rd u) (closure half) := by
  intro x hx
  have h4 : ContinuousAt value (roundIn u x) := by
    rw [(rd_spec hu hx).1]
    exact OnePoint.continuousAt_coe.2 continuousAt_id
  exact h4.comp_continuousWithinAt (N47_2Fin.continuousOn_roundIn hu x hx)

theorem rd_D (hu : u ∈ H) {x : Sph} (hx : x ∈ half) : rd u x ∈ D := by
  have h := (N47_2Fin.bijOn_roundIn hu).mapsTo hx
  rw [(rd_spec hu (subset_closure hx)).1] at h
  obtain ⟨z, hz, e⟩ := h
  rwa [← OnePoint.coe_injective e]

theorem rd_pole (hu : u ∈ H) : rd u pole = 1 := by
  unfold rd; rw [N47_2Fin.roundIn_pole hu]; rfl

theorem dth_half (hu : u ∈ H) {y : ℂ} (hy : y ∈ D) : diskToHalf u (pt y) ∈ half ∧ rd u (diskToHalf u (pt y)) = y := by
  obtain ⟨x, hx, e⟩ := (N47_2Fin.bijOn_roundIn hu).surjOn (show pt y ∈ disc from ⟨y, hy, rfl⟩)
  have h := (N47_2Fin.dth_roundIn hu (subset_closure hx)).2
  rw [e] at h
  rw [h]
  exact ⟨hx, by unfold rd; rw [e]; rfl⟩

/-- **The chart of a disk with two ends is a turned round chart.** -/
theorem host_round (E : DiskHost) (hE : E.Valid) : ∃ u ∈ H, ∃ κ : ℂ, ‖κ‖ = 1 ∧ ∀ x ∈ closure half, E.f x = pt (κ * rd u x) := by
  obtain ⟨⟨⟨⟨hu1, hcl⟩, -, -⟩, -⟩, -⟩ := hE
  obtain ⟨-, -, hb, -, hdiff⟩ := hu1
  have eD : onSphere dWin = pt '' D := by unfold onSphere; rw [show points dWin = D from isOpen_ball.interior_eq]
  rw [eD] at hb
  obtain ⟨x₀, ⟨u, hu, rfl⟩, hu0⟩ := hb.surjOn (show pt 0 ∈ pt '' D from ⟨0, mem_ball_self one_pos, rfl⟩)
  set N : ℂ → ℂ := fun y => value (E.f (diskToHalf u (pt y))) with hN
  have hval : ∀ x ∈ half, E.f x = pt (value (E.f x)) ∧ value (E.f x) ∈ D := fun x hx => by
    obtain ⟨z, hz, e⟩ := hb.mapsTo hx
    rw [← e]; exact ⟨rfl, hz⟩
  have hNb : BijOn N D D := by
    refine ⟨fun y hy => (hval _ (dth_half hu hy).1).2, fun y hy z hz e => ?_, fun w hw => ?_⟩
    · have h1 : E.f (diskToHalf u (pt y)) = E.f (diskToHalf u (pt z)) := by
        rw [(hval _ (dth_half hu hy).1).1, (hval _ (dth_half hu hz).1).1]; exact congrArg pt e
      have h2 := hb.injOn (dth_half hu hy).1 (dth_half hu hz).1 h1
      rw [← (dth_half hu hy).2, h2, (dth_half hu hz).2]
    · obtain ⟨x, hx, e⟩ := hb.surjOn (show pt w ∈ pt '' D from ⟨w, hw, rfl⟩)
      refine ⟨rd u x, rd_D hu hx, ?_⟩
      show value (E.f (diskToHalf u (pt (rd u x)))) = w
      rw [(rd_spec hu (subset_closure hx)).2.2, e]; rfl
  have hNd : DifferentiableOn ℂ N D := by
    intro y hy
    have hy1 : (1 : ℂ) - y ≠ 0 := fun h => by
      have := mem_ball_zero_iff.1 hy
      rw [← sub_eq_zero.1 h, norm_one] at this; exact lt_irrefl _ this
    have hform : ∀ z ∈ D, diskToHalf u (pt z) = pt ((u - z * star u) / (1 - z)) := fun z hz => by
      have hz1 : z ≠ 1 := fun h => by
        have := mem_ball_zero_iff.1 hz
        rw [h, norm_one] at this; exact lt_irrefl _ this
      show (if z = 1 then pole else pt ((u - z * star u) / (1 - z))) = _
      rw [ite_eq_right hz1]
    have h1 := (dth_half hu hy).1
    rw [hform y hy] at h1
    have h2 : DifferentiableAt ℂ (localCoord E.f) ((u - y * star u) / (1 - y)) := hdiff _ h1 (by
      rw [(hval _ h1).1]; exact OnePoint.coe_ne_infty _)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => (u - z * star u) / (1 - z)) y :=
      ((differentiableAt_const _).sub (differentiableAt_id.mul_const _)).div ((differentiableAt_const _).sub differentiableAt_id) hy1
    refine (h2.comp y h3).differentiableWithinAt.congr (fun z hz => ?_) ?_
    · show value (E.f (diskToHalf u (pt z))) = _; rw [hform z hz]; rfl
    · show value (E.f (diskToHalf u (pt y))) = _; rw [hform y hy]; rfl
  have hD0 : (0 : ℂ) ∈ D := mem_ball_self one_pos
  have hN0 : N 0 = 0 := by
    show value (E.f (diskToHalf u (pt 0))) = 0
    have : diskToHalf u (pt 0) = pt u := by
      have h := (N47_2Fin.dth_roundIn hu (subset_closure (show pt u ∈ half from ⟨u, hu, rfl⟩))).2
      rwa [N47_2Fin.roundIn_self hu] at h
    rw [this, hu0]; rfl
  obtain ⟨κ, hκ, hk⟩ := IGBlueprint.Lib.N36_3.disk_automorphism hNd hNb hD0 hN0
  have hk' : ∀ y ∈ D, N y = κ * y := fun y hy => by rw [hk y hy]; unfold IGBlueprint.Lib.N36_3.diskMob; simp
  have hin : EqOn E.f (fun x => pt (κ * rd u x)) half := fun x hx => by
    have h1 := hk' _ (rd_D hu hx)
    simp only [hN] at h1
    rw [(rd_spec hu (subset_closure hx)).2.2] at h1
    rw [(hval x hx).1, h1]
  have hall : EqOn E.f (fun x => pt (κ * rd u x)) (closure half) := by
    refine hin.of_subset_closure hcl ?_ subset_closure subset_rfl
    exact OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (rd_cont hu))
  exact ⟨u, hu, κ, hκ, hall⟩

/-! ### A large piece away from a point -/

/-- The last time at which a function has the value `k` before it stays above. -/
theorem sub_level {e : ℝ → ℝ} {a b k : ℝ} (he : Continuous e) (hab : a ≤ b) (ha : e a ≤ k) (hb : k ≤ e b) :
    ∃ m ∈ Icc a b, e m = k ∧ ∀ t ∈ Icc m b, k ≤ e t := by
  have hS : IsCompact (Icc a b ∩ e ⁻¹' Iic k) := isCompact_Icc.inter_right (isClosed_Iic.preimage he)
  obtain ⟨m, hm, hmax⟩ := hS.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hmk : e m = k := by
    refine le_antisymm hm.2 ?_
    obtain ⟨x, hx, e1⟩ := intermediate_value_Icc hm.1.2 he.continuousOn (show k ∈ Icc (e m) (e b) from ⟨hm.2, hb⟩)
    have h1 : x ≤ m := hmax ⟨⟨hm.1.1.trans hx.1, hx.2⟩, e1.le⟩
    rw [← e1, le_antisymm h1 hx.1]
  refine ⟨m, hm.1, hmk, fun t ht => ?_⟩
  by_contra! h
  have h1 : t ≤ m := hmax ⟨⟨hm.1.1.trans ht.1, ht.2⟩, h.le⟩
  rw [le_antisymm h1 ht.1, hmk] at h
  exact lt_irrefl _ h

/-- A path in the plane with two points at distance `δ / 2` has a piece away from the point `w` with two points at distance `δ / 8`. -/
theorem piece {f : ℝ → ℂ} (hf : Continuous f) (w : ℂ) {δ p q : ℝ} (hδ : 0 < δ) {x y : ℝ} (hx : x ∈ Icc p q) (hy : y ∈ Icc p q) (hd : δ / 2 ≤ ‖f x - f y‖) :
    ∃ p' q', p ≤ p' ∧ p' ≤ q' ∧ q' ≤ q ∧ (∀ t ∈ Icc p' q', δ / 8 ≤ ‖f t - w‖) ∧ ∃ x' ∈ Icc p' q', ∃ y' ∈ Icc p' q', δ / 8 ≤ ‖f x' - f y'‖ := by
  by_cases h : ∀ t ∈ Icc p q, δ / 8 ≤ ‖f t - w‖
  · exact ⟨p, q, le_rfl, hx.1.trans hx.2, le_rfl, h, x, hx, y, hy, by linarith⟩
  push Not at h
  obtain ⟨m, hm, hmlt⟩ := h
  obtain ⟨x, hx, hxd⟩ : ∃ x ∈ Icc p q, δ / 4 ≤ ‖f x - w‖ := by
    by_contra! h
    have := norm_sub_le_norm_sub_add_norm_sub (f x) w (f y)
    rw [norm_sub_rev w] at this
    linarith [h x hx, h y hy]
  have key : ∀ m', ‖f m' - w‖ = δ / 8 → δ / 8 ≤ ‖f x - f m'‖ := fun m' h => by
    have := norm_sub_le_norm_sub_add_norm_sub (f x) (f m') w
    linarith
  rcases le_total m x with hmx | hmx
  · obtain ⟨m', h1, h2, h3⟩ := sub_level (e := fun t => ‖f t - w‖) (hf.sub continuous_const).norm hmx hmlt.le (by show δ / 8 ≤ _; linarith)
    exact ⟨m', x, hm.1.trans h1.1, h1.2, hx.2, h3, x, ⟨h1.2, le_rfl⟩, m', ⟨le_rfl, h1.2⟩, key m' h2⟩
  · obtain ⟨m', h1, h2, h3⟩ := sub_level (e := fun t => ‖f (-t) - w‖) (k := δ / 8) ((hf.comp continuous_neg).sub continuous_const).norm (neg_le_neg hmx)
      (by simpa using hmlt.le) (by show δ / 8 ≤ ‖f (- -x) - w‖; rw [neg_neg]; linarith)
    refine ⟨x, -m', hx.1, by linarith [h1.2], by linarith [h1.1, hm.2], fun t ht => ?_, x, ⟨le_rfl, by linarith [h1.2]⟩, -m', ⟨by linarith [h1.2], le_rfl⟩, key _ h2⟩
    have := h3 (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa using this

end MoT.Num.N24_10
