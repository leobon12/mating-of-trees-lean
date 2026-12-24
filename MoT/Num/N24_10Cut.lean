import MoT.Num.N24_10Host
import MoT.Num.N24_10Stop
import IGBlueprint.Lib.N49_2FinCut

/-!
# 24.10: a thin interval survives a short cut

`thin_cut`: after a short piece of a branch the rest of the filling is one block, and it is the image of a filling of a disk with ends far apart. A thin interval
of the filling has a piece away from the first tip, and there the chart of the cut is near to a rotation. So the filling after the cut has a thin
interval too, with slightly worse numbers.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

open IGBlueprint.Lib.N49_1Fin (Fine)

local notation "I" => unitInterval

/-- The cut of the half-plane by the branch `r` towards `u` up to the time `T`. -/
abbrev cc (u : ℂ) (r : Radial) (T : ℝ≥0) : OneCut := ⟨u, r, 1, T⟩

/-- The centre of a disk of radius `r` in the unit disk. -/
theorem norm_of_ball {z : ℂ} {r : ℝ} (hr : 0 < r) (h : closedBall z r ⊆ closedBall 0 1) : ‖z‖ ≤ 1 - r := by
  by_cases hz : z = 0
  · have h1 := h (show ((r : ℝ) : ℂ) ∈ closedBall z r by rw [hz, mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr])
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr] at h1
    rw [hz, norm_zero]; linarith
  · have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
    have h1 := h (show z + ((r / ‖z‖ : ℝ) : ℂ) * z ∈ closedBall z r by
      rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), div_mul_cancel₀ _ hn.ne'])
    rw [mem_closedBall_zero_iff, show z + ((r / ‖z‖ : ℝ) : ℂ) * z = ((1 + r / ‖z‖ : ℝ) : ℂ) * z by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by positivity), add_mul, div_mul_cancel₀ _ hn.ne'] at h1
    linarith

/-- The times in the half-plane are dense. -/
theorem fat_time {A : Curve} (hf : Fat A.rep) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I) (h : a < b) : ∃ t ∈ Icc a b, A.run t ∈ half := by
  obtain ⟨E, -, ⟨y, hy⟩, hEH, hc⟩ := hf ⟨a, ha⟩ ⟨b, hb⟩ h
  obtain ⟨x, hx, e⟩ := hc y hy
  rw [rep_run] at e
  exact ⟨x, hx, by rw [e]; exact ⟨y, hEH hy, rfl⟩⟩

variable {A A' : Curve} {u κ : ℂ} {r : Radial} {T : ℝ≥0} {s δ : ℝ}

/-- An interval of times away from the tip is in the block. -/
theorem in_block (hu : u ∈ H) (hS : Short r.W T s) (h0 : r.W 0 = 2 * u.arg) (hfat : Fat A.rep)
    (hbl : A.singleBlock (cc u r T).U) {p q : ℝ} (hp : p ∈ I) (hq : q ∈ I) (hpq : p < q)
    (haway : ∀ t ∈ Icc p q, s ≤ ‖rd u (A.run t) - cis (2 * u.arg)‖) :
    A.firstIn (cc u r T).U ≤ p ∧ q ≤ A.lastIn (cc u r T).U := by
  have hin : ∀ t ∈ Icc p q, A.run t ∈ half → t ∈ A.inRegion (cc u r T).U := fun t ht hh => by
    refine ⟨⟨hp.1.trans ht.1, ht.2.trans hq.2⟩, ?_⟩
    have h1 := (hS.near_id (rd_D hu hh) (by rw [h0]; exact haway t ht)).1
    exact ⟨pt (rd u (A.run t)), ⟨_, h1, rfl⟩, (rd_spec hu (subset_closure hh)).2.2⟩
  have hcl := hbl.2.1
  have h1 : p ∈ closure (A.inRegion (cc u r T).U) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h2 : p < min q (p + ε / 2) := lt_min hpq (by linarith)
    obtain ⟨t, ht, hh⟩ := fat_time hfat hp ⟨hp.1.trans h2.le, (min_le_left _ _).trans hq.2⟩ h2
    refine ⟨t, hin t ⟨ht.1, ht.2.trans (min_le_left _ _)⟩ hh, ?_⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith [ht.1])]
    linarith [ht.2, min_le_right q (p + ε / 2)]
  have h2 : q ∈ closure (A.inRegion (cc u r T).U) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    have h2 : max p (q - ε / 2) < q := max_lt hpq (by linarith)
    obtain ⟨t, ht, hh⟩ := fat_time hfat ⟨hp.1.trans (le_max_left _ _), h2.le.trans hq.2⟩ hq h2
    refine ⟨t, hin t ⟨(le_max_left _ _).trans ht.1, ht.2⟩ hh, ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (by linarith [ht.2])]
    linarith [ht.1, le_max_right p (q - ε / 2)]
  rw [hcl] at h1 h2
  exact ⟨h1.1, h2.2⟩

/-- **A thin interval survives the cut.** `A` is the filling, `A'` the filling after the cut, `f` the chart of the disk. If `A` has in the chart `f` a thin interval for `δ`, `ρ`, then `A'` has one
for `δ / 9`, `r₁` in the round chart of the cut. -/
theorem thin_cut {r₁ ρ : ℝ} (hu : u ∈ H) (hκ : ‖κ‖ = 1) (hF : Fine u r) (hS : Short r.W T s) (hsep : (cc u r T).separated) (hA : A.trace = closure half)
    (hfat : Fat A.rep) (hA' : A'.trace = closure half) (hbl : A.singleBlock (cc u r T).U) (hin : A.inBlock (cc u r T).U = A'.map (cc u r T).f)
    (hδ : 100 * s ≤ δ) (hr0 : 0 < r₁) (hr1 : r₁ ≤ s) (hρ : ρ ≤ r₁ ^ 2 / 3) {f : SphereMap} (hf : ∀ x ∈ closure half, f x = pt (κ * rd u x))
    (h : ThinInterval (A.map f) δ ρ) : ThinInterval (A'.map (roundIn (cc u r T).v)) (δ / 9) r₁ := by
  have hs := hS.pos
  have hδ0 : 0 < δ := by linarith
  have hcu := Fine.cu hu hF hsep
  have hg := hcu.gen
  have hv := hcu.v_mem
  have hκ0 : κ ≠ 0 := norm_pos_iff.1 (by rw [hκ]; exact one_pos)
  have hrun : ∀ t ∈ I, A.run t ∈ closure half := fun t ht => hA ▸ ⟨t, ht, rfl⟩
  have hfc : ContinuousOn f A.trace := by
    rw [hA]
    exact (OnePoint.continuous_coe.comp_continuousOn (continuousOn_const.mul (rd_cont hu))).congr hf
  -- the path in the disk
  let φ : ℝ → ℂ := fun t => rd u (A.run (projIcc 0 1 zero_le_one t))
  have hφc : Continuous φ := (rd_cont hu).comp_continuous ((N17_2Window.continuous_run A).comp (continuous_subtype_val.comp continuous_projIcc)) fun t =>
    hrun _ (projIcc 0 1 zero_le_one t).2
  have hφ : ∀ t ∈ I, φ t = rd u (A.run t) := fun t ht => by simp only [φ]; rw [projIcc_of_mem zero_le_one ht]
  obtain ⟨S, hSa, hd, hb⟩ := thin_iff.1 h
  obtain ⟨S', ⟨p, hp, q, hq, hpq, rfl⟩, rfl⟩ := (arc_map hfc).1 hSa
  have e : pt ⁻¹' (f '' (A.run '' Icc p q)) = (fun t => κ * φ t) '' Icc p q := by
    ext y
    constructor
    · rintro ⟨_, ⟨t, ht, rfl⟩, e⟩
      have htI : t ∈ I := ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
      rw [hf _ (hrun t htI)] at e
      exact ⟨t, ht, by show κ * φ t = y; rw [hφ t htI]; exact OnePoint.coe_injective e⟩
    · rintro ⟨t, ht, rfl⟩
      have htI : t ∈ I := ⟨hp.1.trans ht.1, ht.2.trans hq.2⟩
      exact ⟨_, ⟨t, ht, rfl⟩, by rw [hf _ (hrun t htI)]; show _ = pt (κ * φ t); rw [hφ t htI]⟩
  rw [e] at hd
  obtain ⟨x, hx, y, hy, hxy⟩ : ∃ x ∈ Icc p q, ∃ y ∈ Icc p q, δ / 2 ≤ ‖φ x - φ y‖ := by
    by_contra! hn
    have : diam ((fun t => κ * φ t) '' Icc p q) ≤ δ / 2 := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
      show dist (κ * φ x) (κ * φ y) ≤ _
      rw [dist_eq_norm, ← mul_sub, norm_mul, hκ, one_mul]
      exact (hn x hx y hy).le
    linarith
  -- the piece away from the tip
  obtain ⟨p', q', h1, h2, h3, haway, x', hx', y', hy', hxy'⟩ := piece hφc (cis (2 * u.arg)) hδ0 hx hy hxy
  have hp' : p' ∈ I := ⟨hp.1.trans h1, (h2.trans h3).trans hq.2⟩
  have hq' : q' ∈ I := ⟨hp'.1.trans h2, h3.trans hq.2⟩
  have hJ : ∀ t ∈ Icc p' q', t ∈ I := fun t ht => ⟨hp'.1.trans ht.1, ht.2.trans hq'.2⟩
  have hlt : p' < q' := by
    refine lt_of_le_of_ne h2 fun h => ?_
    subst h
    rw [le_antisymm hx'.2 hx'.1, le_antisymm hy'.2 hy'.1, sub_self, norm_zero] at hxy'
    linarith
  obtain ⟨h4, h5⟩ := in_block hu hS hF.start hfat hbl hp' hq' hlt fun t ht => by
    rw [← hφ t (hJ t ht)]; exact le_trans (by linarith) (haway t ht)
  have harc : IsArc (A'.map (cc u r T).f) (A.run '' Icc p' q') := by
    rw [← hin]; exact arc_part h4 h2 h5
  have hcf : ContinuousOn (cc u r T).f A'.trace := by rw [hA']; exact hcu.extended.2
  obtain ⟨S₁, hS₁, eS⟩ := (arc_map hcf).1 harc
  have hS₁c : S₁ ⊆ closure half := (arc_sub hS₁).trans hA'.le
  -- the chart of the cut
  set V := (cc u r T).V with hV
  let G : ℂ → ℂ := fun y => radialInv r.W T (cis V * y)
  have hrot : ∀ y : ℂ, ‖y‖ ≤ 1 → cis V * y ∈ closure D := fun y hy => by
    rw [N49_2Fin.closD, mem_closedBall_zero_iff, norm_mul, norm_cis, one_mul]; exact hy
  have hG : ∀ x ∈ S₁, rd u ((cc u r T).f x) = G (rd (cc u r T).v x) := fun x hx => by
    obtain ⟨-, a2, a3⟩ := rd_spec hv (hS₁c hx)
    have a4 : rd (cc u r T).v x ∈ closure D := by rw [N49_2Fin.closD, mem_closedBall_zero_iff]; exact a2
    have a5 := N49_2Fin.f_disk hcu a4
    rw [a3] at a5
    rw [a5]
    have a6 : radialInv r.W T (cis V * rd (cc u r T).v x) ∈ closure D := N49_2Fin.inv_clos hF.cW hg (hrot _ a2)
    have a7 := N47_2Fin.roundIn_dth hu (N47_2Fin.mem_cdisc.2 (by rwa [N49_2Fin.closD, mem_closedBall_zero_iff] at a6))
    show value (roundIn u (diskToHalf u (pt (radialInv r.W T (cis V * rd (cc u r T).v x))))) = _
    rw [a7]; rfl
  set P : Set ℂ := pt ⁻¹' (roundIn (cc u r T).v '' S₁) with hP
  have hPe : P = rd (cc u r T).v '' S₁ := by
    ext y
    constructor
    · rintro ⟨x, hx, e⟩
      rw [(rd_spec hv (hS₁c hx)).1] at e
      exact ⟨x, hx, OnePoint.coe_injective e⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, (rd_spec hv (hS₁c hx)).1⟩
  have hP1 : P ⊆ closedBall 0 1 := by
    rw [hPe]; rintro _ ⟨x, hx, rfl⟩
    exact mem_closedBall_zero_iff.2 (rd_spec hv (hS₁c hx)).2.1
  have hφG : φ '' Icc p' q' = G '' P := by
    have : φ '' Icc p' q' = rd u '' (A.run '' Icc p' q') := by
      rw [image_image]; exact image_congr fun t ht => hφ t (hJ t ht)
    rw [this, eS, hPe, image_image, image_image]
    exact image_congr hG
  have hGaway : ∀ y ∈ P, δ / 8 ≤ ‖G y - cis (r.W 0)‖ := fun y hy => by
    have : G y ∈ φ '' Icc p' q' := hφG ▸ mem_image_of_mem _ hy
    obtain ⟨t, ht, e⟩ := this
    rw [← e, hF.start]; exact haway t ht
  have hnear : ∀ y ∈ P, ‖G y - cis V * y‖ ≤ s / 4 := fun y hy => by
    refine (hS.inv_near hg (hrot y (mem_closedBall_zero_iff.1 (hP1 hy))) (lt_of_lt_of_le (by linarith) (hGaway y hy))).trans ?_
    rw [div_le_iff₀ hs]; nlinarith [hS.time]
  refine thin_iff.2 ⟨_, (arc_map ((N47_2Fin.continuousOn_roundIn hv).mono hA'.le)).2 ⟨S₁, hS₁, rfl⟩, ?_, fun z hz => ?_⟩
  · obtain ⟨y₁, hy₁, e₁⟩ : φ x' ∈ G '' P := hφG ▸ mem_image_of_mem _ hx'
    obtain ⟨y₂, hy₂, e₂⟩ : φ y' ∈ G '' P := hφG ▸ mem_image_of_mem _ hy'
    refine le_trans ?_ (dist_le_diam_of_mem (isBounded_closedBall.subset hP1) hy₁ hy₂)
    rw [← e₁, ← e₂] at hxy'
    have h6 : ‖G y₁ - G y₂‖ ≤ ‖G y₁ - cis V * y₁‖ + ‖G y₂ - cis V * y₂‖ + ‖y₁ - y₂‖ := by
      have : G y₁ - G y₂ = (G y₁ - cis V * y₁) - (G y₂ - cis V * y₂) + cis V * (y₁ - y₂) := by ring
      rw [this]
      refine (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (le_of_eq ?_))
      rw [norm_mul, norm_cis, one_mul]
    rw [dist_eq_norm]
    linarith [hnear y₁ hy₁, hnear y₂ hy₂]
  · have hz' : closedBall z r₁ ⊆ P := hz
    have hzP : z ∈ P := hz' (mem_closedBall_self hr0.le)
    have h6 := norm_of_ball hr0 (hz'.trans hP1)
    have h7 := hS.ball_inv hg hr0 hr1 (p := cis V * z) (by rwa [norm_mul, norm_cis, one_mul]) (le_trans (by linarith) (hGaway z hzP))
    refine hb (κ * G z) ?_
    rw [e]
    intro w hw
    have h8 : κ⁻¹ * w ∈ closedBall (radialInv r.W T (cis V * z)) (r₁ ^ 2 / 3) := by
      rw [mem_closedBall_iff_norm] at hw ⊢
      have : κ⁻¹ * w - radialInv r.W T (cis V * z) = κ⁻¹ * (w - κ * G z) := by
        rw [mul_sub, inv_mul_cancel_left₀ hκ0]
      rw [this, norm_mul, norm_inv, hκ, inv_one, one_mul]
      exact hw.trans hρ
    obtain ⟨y, hy, ey⟩ := h7 h8
    have h9 : cis (-V) * y ∈ P := hz' (by
      rw [mem_closedBall_iff_norm] at hy ⊢
      have : cis (-V) * y - z = cis (-V) * (y - cis V * z) := by
        rw [mul_sub, ← mul_assoc, cis_mul_cis, neg_add_cancel, show cis 0 = 1 by unfold cis; simp, one_mul]
      rwa [this, norm_mul, norm_cis, one_mul])
    have h10 : G (cis (-V) * y) = κ⁻¹ * w := by
      show radialInv r.W T (cis V * (cis (-V) * y)) = _
      rw [← mul_assoc, cis_mul_cis, add_neg_cancel, show cis 0 = 1 by unfold cis; simp, one_mul]; exact ey
    obtain ⟨t, ht, et⟩ : G (cis (-V) * y) ∈ φ '' Icc p' q' := hφG ▸ mem_image_of_mem _ h9
    refine ⟨t, ⟨h1.trans ht.1, ht.2.trans h3⟩, ?_⟩
    show κ * φ t = w
    rw [et, h10, mul_inv_cancel_left₀ hκ0]

end MoT.Num.N24_10
