import MoT.S27GCE

/-!
# Piece 27.G4, part F: two weldings into one chain (deterministic)

`Two`: the pair `F` is as in `Typ`, the pair `F'` is only good. The boundary points of one component which are visited once are visited in the same order by
both contours; this order gives the side and the root (`Two.aff`), so the disks agree (`Two.same`). The common contours differ by a change of time `σ`
(`Two.clock`), the root has two visits, so the sizes agree and `σ` maps labels to labels (`Two.label`); the natural time gives `σ = id`; then the paths
agree (`Two.eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S27F6 MoT.S34J1 QuantumZipper.CA

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {F F' : (s : Side) → Forest γ s} {φ φ' : Side → Pos → Pos} {s s' : Side} {v v' : ℝ≥0} {i j : ℕ}
  {h : HField} {U : Region} {G G' : SphereMap} {A B : Sph} {p q r t x y a b : ℝ}

structure Two (γ : ℝ) (m : RawChain (Dec hWin 1)) (F F' : (s : Side) → Forest γ s) (φ φ' : Side → Pos → Pos) : Prop where
  range : γ ∈ Ioo (0 : ℝ) 2
  W : Welding γ m F φ
  W' : Welding γ m F' φ'
  T : Typ F φ
  good' : ∀ s, (F' s).Good

theorem Two.R (H : Two γ m F F' φ φ') : Run γ m (cc F φ) := run_of H.W fun s => (H.T.reg s).path
theorem Two.R' (H : Two γ m F F' φ φ') : Run γ m (cc F' φ') := run_of H.W' fun s => (H.good' s).1

theorem Two.ord (H : Two γ m F F' φ φ') {t t' u u' : ℝ≥0} (a : GP m (cc F φ) i A t) (a' : GP m (cc F' φ') i A t') (b : GP m (cc F φ) j B u)
    (b' : GP m (cc F' φ') j B u') : t < u ↔ t' < u' :=
  have hN := noLoop H.W H.T
  ⟨order H.R H.R' hN a a' b b', order H.R' H.R (hN.other H.R H.R') a' a b' b⟩

theorem Two.fill (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) : closedDisk (F s) v ⊆ filled (F s) := reg_sub (H.T.reg s) D.jump

theorem Two.cell (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) : Cell m (cc F φ) (F s) v i G (jump (F s).path v) :=
  D.cell H.W (H.T.reg s).path (H.fill D) ((H.T.reg s).disk v D.jump)

theorem Two.cell' (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') :
    Cell m (cc F' φ') (F' s') v' i G' (jump (F s).path v) := by
  obtain ⟨p, q, r, t, hdet, -, -, -, hrep⟩ := D.mob D'
  refine D'.cell H.W' (H.good' s').1 (D.fill D' H.W H.W' (H.fill D)) ?_
  rw [hrep]
  exact loop_mob H.range (H.T.full s v D.jump) ((H.T.reg s).disk v D.jump) hdet

/-! ## Signs -/

theorem same_sign (hab : 0 < (r * a + t) * (r * b + t)) (hx : x ∈ Icc a b) : 0 < (r * a + t) * (r * x + t) := by
  obtain ⟨h1, h2⟩ := hx
  rcases mul_pos_iff.1 hab with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · refine mul_pos k1 ?_
    rcases le_total 0 r with hr | hr <;> nlinarith
  · refine mul_pos_of_neg_of_neg k1 ?_
    rcases le_total 0 r with hr | hr <;> nlinarith

theorem sign_right (hdet : 0 < p * t - q * r) (hx : -t / r < x) (hy : -t / r < y) : 0 < (r * x + t) * (r * y + t) := by
  by_cases hr : r = 0
  · subst hr
    have : t ≠ 0 := fun e => by rw [e] at hdet; simp at hdet
    simpa using mul_self_pos.2 this
  · have e : (r * x + t) * (r * y + t) = r ^ 2 * ((x - -t / r) * (y - -t / r)) := by field_simp; ring
    rw [e]
    exact mul_pos (by positivity) (mul_pos (sub_pos.2 hx) (sub_pos.2 hy))

theorem sign_left (hdet : 0 < p * t - q * r) (hx : x < -t / r) (hy : y < -t / r) : 0 < (r * x + t) * (r * y + t) := by
  by_cases hr : r = 0
  · subst hr
    have : t ≠ 0 := fun e => by rw [e] at hdet; simp at hdet
    simpa using mul_self_pos.2 this
  · have e : (r * x + t) * (r * y + t) = r ^ 2 * ((-t / r - x) * (-t / r - y)) := by field_simp; ring
    rw [e]
    exact mul_pos (by positivity) (mul_pos (sub_pos.2 hx) (sub_pos.2 hy))

theorem sign_cross (hr : r ≠ 0) (hx : x < -t / r) (hy : -t / r < y) : (r * x + t) * (r * y + t) < 0 := by
  have e : (r * x + t) * (r * y + t) = -(r ^ 2 * ((-t / r - x) * (y - -t / r))) := by field_simp; ring
  rw [e]
  exact neg_neg_of_pos (mul_pos (by positivity) (mul_pos (sub_pos.2 hx) (sub_pos.2 hy)))

theorem mob_lt (hdet : 0 < p * t - q * r) (h : 0 < (r * x + t) * (r * y + t)) (hxy : x < y) : lineMob p q r t x < lineMob p q r t y := by
  have h0 := (mul_ne_zero_iff.1 h.ne')
  rw [← sub_pos, mob_diff h0.1 h0.2]
  exact div_pos (mul_pos hdet (sub_pos.2 hxy)) h

/-! ## The points visited once, in the chart of the second pair -/

/-- What the two charts of one component have to do with each other. -/
structure Mob (p q r t : ℝ) (G G' : SphereMap) : Prop where
  det : 0 < p * t - q * r
  line : ∀ x : ℝ, r * x + t ≠ 0 → G' (realPt x) = G (realPt (lineMob p q r t x))

theorem mob_of (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') : ∃ p q r t, Mob p q r t G G' ∧
    ((F' s').disk v').rep = chg γ hWin (realMobius p q r t) ((F s).disk v).rep := by
  obtain ⟨p, q, r, t, hdet, hE, e1, e2, hrep⟩ := D.mob D'
  refine ⟨p, q, r, t, ⟨hdet, fun x hx => mob_line hdet D.ext.2 D'.ext.2 (fun z hz => ?_) hx⟩, hrep⟩
  rw [e2 z hz, hE hz, e1 _ (realMobius_mem_H hdet hz)]; rfl

theorem Two.pts (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') (M : Mob p q r t G G')
    (hs : 0 < (r * a + t) * (r * b + t)) (hab : a < b) : ∃ x ∈ Ioo a b, GP m (cc F φ) i (G' (realPt x)) (tm (F s) v (lineMob p q r t x)) ∧
      GP m (cc F' φ') i (G' (realPt x)) (tm (F' s') v' x) := by
  have hne : ∀ x ∈ Icc a b, r * x + t ≠ 0 := fun x hx => (mul_ne_zero_iff.1 (same_sign hs hx).ne').2
  have hc : ContinuousOn (lineMob p q r t) (Icc a b) := by
    unfold lineMob
    exact ContinuousOn.div (by fun_prop) (by fun_prop) hne
  obtain ⟨y, hy, hG⟩ := (H.cell D).dense (H.T.circ s v D.jump) (mob_lt M.det hs hab)
  obtain ⟨x, hx, rfl⟩ := intermediate_value_Ioo hab.le hc hy
  rw [← M.line x (hne x (Ioo_subset_Icc_self hx))] at hG
  refine ⟨x, hx, hG, ?_⟩
  obtain ⟨t', ht'⟩ := hG.other H.R H.R'
  have := ht'.of_coord H.R' (t' := tm (F' s') v' x) (by rw [(H.cell' D D').tm_at, beadPt_self])
  rwa [this]

theorem Two.cmp (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G')
    (hx : GP m (cc F φ) i (G' (realPt x)) (tm (F s) v (lineMob p q r t x)) ∧ GP m (cc F' φ') i (G' (realPt x)) (tm (F' s') v' x))
    (hy : GP m (cc F φ) i (G' (realPt y)) (tm (F s) v (lineMob p q r t y)) ∧ GP m (cc F' φ') i (G' (realPt y)) (tm (F' s') v' y))
    (hl : s.sign * lineMob p q r t y < s.sign * lineMob p q r t x) : s'.sign * y < s'.sign * x := by
  have h1 := (H.ord hx.1 hx.2 hy.1 hy.2).1 ((H.cell D).tm_lt hl)
  rcases lt_trichotomy (s'.sign * y) (s'.sign * x) with h2 | h2 | h2
  · exact h2
  · have : y = x := by cases s' <;> simpa [Side.sign] using h2
    rw [this] at h1; exact absurd h1 (lt_irrefl _)
  · exact absurd ((H.cell' D D').tm_lt h2) h1.not_gt

/-- **The side and the root.** The two charts of one component differ by an affine map, and the sides are the same. -/
theorem Two.aff (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') : s' = s ∧ ∃ a b : ℝ, 0 < a ∧
    (∀ x : ℝ, G' (realPt x) = G (realPt (a * x + b))) ∧ ((F' s').disk v').rep = chg γ hWin (affChart a b) ((F s).disk v).rep := by
  obtain ⟨p, q, r, t, M, hrep⟩ := mob_of D D'
  set X := -t / r with hX
  obtain ⟨x1, h1, P1⟩ := H.pts D D' M (a := X + 1) (b := X + 2) (sign_right M.det (by linarith) (by linarith)) (by linarith)
  obtain ⟨x2, h2, P2⟩ := H.pts D D' M (a := X + 3) (b := X + 4) (sign_right M.det (by linarith) (by linarith)) (by linarith)
  have h12 : x1 < x2 := by linarith [h1.2, h2.1]
  have k12 := mob_lt M.det (sign_right M.det (by linarith [h1.1]) (by linarith [h2.1])) h12
  have hs : s' = s := by
    cases s <;> cases s'
    · rfl
    · have := H.cmp D D' P1 P2 (by show (-1 : ℝ) * _ < -1 * _; linarith)
      exact absurd this (by show ¬ (1 : ℝ) * x2 < 1 * x1; linarith)
    · have := H.cmp D D' P2 P1 (by show (1 : ℝ) * _ < 1 * _; linarith)
      exact absurd this (by show ¬ (-1 : ℝ) * x1 < -1 * x2; linarith)
    · rfl
  have hr : r = 0 := by
    by_contra hr
    obtain ⟨x0, h0, P0⟩ := H.pts D D' M (a := X - 2) (b := X - 1) (sign_left M.det (by linarith) (by linarith)) (by linarith)
    have hc := sign_cross (x := x0) (y := x1) hr (by linarith [h0.2]) (by linarith [h1.1])
    have h01 : x0 < x1 := by linarith [h0.2, h1.1]
    have hne := mul_ne_zero_iff.1 hc.ne
    have k01 : lineMob p q r t x1 < lineMob p q r t x0 := by
      rw [← sub_neg, mob_diff hne.1 hne.2]
      exact div_neg_of_pos_of_neg (mul_pos M.det (sub_pos.2 h01)) hc
    subst hs
    cases s'
    · have := H.cmp D D' P1 P0 (by show (-1 : ℝ) * _ < -1 * _; linarith)
      exact absurd this (by show ¬ (-1 : ℝ) * x0 < -1 * x1; linarith)
    · have := H.cmp D D' P0 P1 (by show (1 : ℝ) * _ < 1 * _; linarith)
      exact absurd this (by show ¬ (1 : ℝ) * x1 < 1 * x0; linarith)
  have hpt : 0 < p * t := by have := M.det; rw [hr] at this; linarith
  have ht : t ≠ 0 := (mul_ne_zero_iff.1 hpt.ne').2
  have e : p / t = p * t / t ^ 2 := by field_simp
  have e2 : 0 < p / t := by rw [e]; exact div_pos hpt (by positivity)
  refine ⟨hs, p / t, q / t, e2, fun x => ?_, ?_⟩
  · rw [M.line x (by rw [hr]; simpa using ht)]
    congr 2
    unfold lineMob; rw [hr, zero_mul, zero_add, add_div, div_mul_eq_mul_div]
  · rw [hrep]
    congr 1
    funext z
    unfold realMobius affChart; rw [hr]; push_cast; rw [zero_mul, zero_add, add_div, div_mul_eq_mul_div]

/-- **The disks agree**, and so do the charts on the circle. -/
theorem Two.same (H : Two γ m F F' φ φ') (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') : s' = s ∧
    (F' s').disk v' = (F s).disk v ∧ G' pole = G pole ∧ ∀ x, G' (realPt x) = G (realPt x) := by
  obtain ⟨hs, a, b, ha, hG, hrep⟩ := H.aff D D'
  have hd : (F' s').disk v' = (F s).disk v := by
    rw [← RDisk.mk_rep ((F' s').disk v'), ← RDisk.mk_rep ((F s).disk v)]
    exact (Quot.sound ⟨a, b, ha, hrep⟩).symm
  refine ⟨hs, hd, aff_pole ha D.ext.2 D'.ext.2 hG, fun x => ?_⟩
  rw [hd] at hrep
  rw [hG, aff_fix ((H.T.full s v D.jump).nice H.range) ((H.T.reg s).disk v D.jump) ha hrep.symm]

/-! ## The change of time -/

theorem Two.clock (H : Two γ m F F' φ φ') : ∃ σ : ℝ≥0 → ℝ≥0, StrictMono σ ∧ Function.Surjective σ ∧ ∀ t, cc F' φ' (σ t) = cc F φ t := by
  have d1 : ∀ a b : ℝ≥0, a < b → ∃ t t', (∃ i A, GP m (cc F φ) i A t ∧ GP m (cc F' φ') i A t') ∧ a < t ∧ t < b := fun a b hab => by
    obtain ⟨v, hv, h1, h2⟩ := dense_jumps (H.T.timed .left) hab
    obtain ⟨i, h, U, G, D⟩ := H.W.dat hv
    obtain ⟨X, hX⟩ := (H.cell D).near h2
    obtain ⟨x, hx, P⟩ := (H.cell D).dense (H.T.circ _ v hv) (show X - 1 < X by linarith)
    obtain ⟨t', P'⟩ := P.other H.R H.R'
    exact ⟨_, t', ⟨_, _, P, P'⟩, h1.trans_le (hX x hx.2).1, (hX x hx.2).2⟩
  have d2 : ∀ a b : ℝ≥0, a < b → ∃ t t', (∃ i A, GP m (cc F φ) i A t ∧ GP m (cc F' φ') i A t') ∧ a < t' ∧ t' < b := fun a b hab => by
    obtain ⟨v', hv', h1, h2⟩ := dense_jumps (H.good' .left).2 hab
    obtain ⟨i, h, U, G', D'⟩ := H.W'.dat hv'
    obtain ⟨s, v, G, D⟩ := D'.other H.W
    obtain ⟨X, hX⟩ := (H.cell' D D').near h2
    obtain ⟨p, q, r, t, M, -⟩ := mob_of D D'
    set Y := min X (-t / r) with hY
    have k1 := min_le_left X (-t / r)
    have k2 := min_le_right X (-t / r)
    obtain ⟨x, hx, P, P'⟩ := H.pts D D' M (a := Y - 2) (b := Y - 1) (sign_left M.det (by linarith) (by linarith)) (by linarith)
    have k3 := hX x (by linarith [hx.2])
    exact ⟨_, _, ⟨_, _, P, P'⟩, h1.trans_le k3.1, k3.2⟩
  obtain ⟨σ, h1, h2, h3, h4⟩ := exists_clock (D := fun t t' => ∃ i A, GP m (cc F φ) i A t ∧ GP m (cc F' φ') i A t')
    (fun a a' b b' ⟨i, A, P, P'⟩ ⟨j, B, Q, Q'⟩ => H.ord P P' Q Q') d1 d2
  have hd : Dense {t | cc F' φ' (σ t) = cc F φ t} := dense_of_exists_between fun a b hab => by
    obtain ⟨t, t', ⟨i, A, P, P'⟩, k1, k2⟩ := d1 a b hab
    refine ⟨t, ?_, k1, k2⟩
    show cc F' φ' (σ t) = _
    rw [h4 t t' ⟨i, A, P, P'⟩, P.at_, P'.at_]
  have he := Continuous.ext_on hd (H.R'.cont.comp h2) H.R.cont fun t ht => ht
  exact ⟨σ, h1, h3, fun t => congrFun he t⟩

/-- **Sizes and labels.** The root is visited twice by the common contour. -/
theorem Two.label (H : Two γ m F F' φ φ') {σ : ℝ≥0 → ℝ≥0} (h1 : StrictMono σ) (h2 : Function.Surjective σ)
    (h3 : ∀ t, cc F' φ' (σ t) = cc F φ t) (D : Dat m φ F s v i h U G) (D' : Dat m φ' F' s' v' i h U G') :
    v' = σ v ∧ jump (F' s').path v' = jump (F s).path v := by
  have K := H.cell D
  have K' := H.cell' D D'
  have hJ : 0 < jump (F s).path v := D.jump
  have hJ' : 0 < jump (F' s').path v' := D'.jump
  have hle := K'.le
  have e0 : cc F φ v = beadPt (forget m) i (G pole) := by
    have := K.circ _ ⟨hJ.le, le_rfl⟩
    rw [circleTime_top K.good D.jump, K.pole (by
      cases s
      · exact Or.inl (sub_self _).le
      · exact Or.inr le_rfl)] at this
    exact this
  have key : ∀ u ∈ Icc 0 (jump (F' s').path v'), (s'.select (jump (F' s').path v' - u) u ≤ 0 ∨
      jump (F s).path v ≤ s'.select (jump (F' s').path v' - u) u) →
      circleTime (F' s').path v' u = σ v ∨ circleTime (F' s').path v' u = σ (circleTime (F s).path v 0) := fun u hu hp => by
    obtain ⟨w, hw⟩ := h2 (circleTime (F' s').path v' u)
    have e1 := K'.circ u hu
    rw [K'.pole hp, (H.same D D').2.2.1, ← e0, ← hw, h3] at e1
    rcases H.T.root s v D.jump w e1 with e | e
    · exact Or.inl (by rw [← hw, e])
    · exact Or.inr (by rw [← hw, e])
  have hanti := circleTime_anti (v := v') K'.good
  have m0 : (0 : ℝ) ∈ Icc 0 (jump (F' s').path v') := ⟨le_rfl, hJ'.le⟩
  have m1 : jump (F' s').path v' ∈ Icc 0 (jump (F' s').path v') := ⟨hJ'.le, le_rfl⟩
  have k0 := key 0 m0 (by
    cases s'
    · exact Or.inr (by show _ ≤ jump (F' .left).path v' - 0; rw [sub_zero]; exact hle)
    · exact Or.inl le_rfl)
  have k1 := key _ m1 (by
    cases s'
    · exact Or.inl (sub_self _).le
    · exact Or.inr hle)
  have hv := hanti m0 m1 hJ'
  rw [circleTime_top K'.good D'.jump] at k1 hv
  have hw : v < circleTime (F s).path v 0 := by
    have := circleTime_anti (v := v) K.good ⟨le_rfl, hJ.le⟩ ⟨hJ.le, le_rfl⟩ hJ
    rwa [circleTime_top K.good D.jump] at this
  have hσ := h1 hw
  have hv' : v' = σ v ∧ circleTime (F' s').path v' 0 = σ (circleTime (F s).path v 0) := by
    rcases k1 with k1 | k1 <;> rcases k0 with k0 | k0
    · rw [k0] at hv; exact absurd (k1 ▸ hv) (lt_irrefl _)
    · exact ⟨k1, k0⟩
    · rw [k0, k1] at hv; exact absurd hv hσ.not_gt
    · rw [k0] at hv; exact absurd (k1 ▸ hv) (lt_irrefl _)
  refine ⟨hv'.1, le_antisymm ?_ hle⟩
  by_contra! hlt
  obtain ⟨u, hu0, hu1, hu⟩ : ∃ u, 0 < u ∧ u < jump (F' s').path v' ∧ jump (F s).path v ≤ s'.select (jump (F' s').path v' - u) u := by
    cases s'
    · exact ⟨jump (F' .left).path v' - jump (F s).path v, by linarith, by linarith, by
        show _ ≤ jump (F' .left).path v' - (jump (F' .left).path v' - jump (F s).path v); linarith⟩
    · exact ⟨jump (F s).path v, hJ, hlt, le_rfl⟩
  have mu : u ∈ Icc 0 (jump (F' s').path v') := ⟨hu0.le, hu1.le⟩
  have l0 := hanti m0 mu hu0
  have l1 := hanti mu m1 hu1
  rw [circleTime_top K'.good D'.jump] at l1
  rcases key u mu (Or.inr hu) with k | k
  · rw [k, ← hv'.1] at l1; exact lt_irrefl _ l1
  · rw [k, hv'.2] at l0; exact lt_irrefl _ l0

/-- **The two pairs are equal.** -/
theorem Two.eq (H : Two γ m F F' φ φ') : F' = F := by
  obtain ⟨σ, h1, h2, h3⟩ := H.clock
  -- the jumps of the two pairs
  have b1 : ∀ s, ∀ v' ∈ jumps (F' s).path, ∃ v ∈ jumps (F s).path, v' = σ v ∧ jump (F' s).path v' = jump (F s).path v := fun s v' hv' => by
    obtain ⟨i, h, U, G', D'⟩ := H.W'.dat hv'
    obtain ⟨s2, v, G, D⟩ := D'.other H.W
    obtain rfl := (H.same D D').1
    exact ⟨v, D.jump, H.label h1 h2 h3 D D'⟩
  have b2 : ∀ s, ∀ v ∈ jumps (F s).path, σ v ∈ jumps (F' s).path ∧ jump (F' s).path (σ v) = jump (F s).path v := fun s v hv => by
    obtain ⟨i, h, U, G, D⟩ := H.W.dat hv
    obtain ⟨s2, v', G', D'⟩ := D.other H.W'
    obtain rfl := (H.same D D').1
    obtain ⟨rfl, e⟩ := H.label h1 h2 h3 D D'
    exact ⟨D'.jump, e⟩
  -- the change of time is the identity
  have hid : ∀ t, σ t = t := fun t => by
    have k1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (F' .left).count δ (σ t) = (F .left).count δ t := by
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have hδ : 0 < δ := hδ
      unfold Forest.count
      have e : {r | r ≤ σ t ∧ δ < jump (F' .left).path r} = σ '' {r | r ≤ t ∧ δ < jump (F .left).path r} := by
        ext r'
        constructor
        · rintro ⟨g1, g2⟩
          obtain ⟨r, hr, rfl, e⟩ := b1 .left r' (hδ.trans g2)
          exact ⟨r, ⟨h1.le_iff_le.1 g1, e ▸ g2⟩, rfl⟩
        · rintro ⟨r, ⟨g1, g2⟩, rfl⟩
          exact ⟨h1.monotone g1, by rw [(b2 .left r (hδ.trans g2)).2]; exact g2⟩
      rw [e, ncard_image_of_injective _ h1.injective]
    exact NNReal.coe_injective (tendsto_nhds_unique (((H.good' .left).2 (σ t)).congr' k1) (H.T.timed .left t))
  have hcc : ∀ t, cc F' φ' t = cc F φ t := fun t => by rw [← h3 t, hid t]
  funext s
  have hx := (H.T.reg s).path
  have hx' := (H.good' s).1
  have hj : jumps (F' s).path = jumps (F s).path := by
    ext v
    refine ⟨fun hv => ?_, fun hv => by have := (b2 s v hv).1; rwa [hid] at this⟩
    obtain ⟨w, hw, e, -⟩ := b1 s v hv
    rw [e, hid]; exact hw
  have hJ : ∀ v ∈ jumps (F s).path, jump (F' s).path v = jump (F s).path v := fun v hv => by have := (b2 s v hv).2; rwa [hid] at this
  -- the disks
  have hD : ∀ v ∈ jumps (F s).path, ∃ i h U G G', Dat m φ F s v i h U G ∧ Dat m φ' F' s v i h U G' := fun v hv => by
    obtain ⟨i, h, U, G, D⟩ := H.W.dat hv
    obtain ⟨s2, v', G', D'⟩ := D.other H.W'
    obtain rfl := (H.same D D').1
    obtain ⟨e, -⟩ := H.label h1 h2 h3 D D'
    rw [hid] at e; subst e
    exact ⟨i, h, U, G, G', D, D'⟩
  have hdisk : ∀ v ∈ jumps (F s).path, (F' s).disk v = (F s).disk v := fun v hv => by
    obtain ⟨i, h, U, G, G', D, D'⟩ := hD v hv
    exact (H.same D D').2.1
  refine forest_ext (path_eq hx hx' hj hJ (fun v hv => ?_) ?_) hdisk
  · obtain ⟨i, h, U, G, G', D, D'⟩ := hD v hv
    filter_upwards [H.T.circ s v hv, ae_restrict_mem measurableSet_Ioo] with u hu hu'
    have hu' := Ioo_subset_Icc_self hu'
    refine hu _ ?_
    rw [← hcc, (H.cell' D D').circ u (by rw [hJ v hv]; exact hu'), (H.cell D).circ u hu']
    have e : (F' s).onCircle v u = (F s).onCircle v u := by
      unfold Forest.onCircle
      rw [ite_eq_left hv, ite_eq_left (by rw [hj]; exact hv), hdisk v hv, hJ v hv]
    rw [e]
    congr 1
    obtain ⟨-, -, g1, g2⟩ := H.same D D'
    unfold Forest.onCircle bdryPt
    split_ifs
    · exact g2 _
    · exact g1
  · filter_upwards [H.T.line s, ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hy' : (0 : ℝ) < y := hy'
    refine hy _ ?_
    rw [← hcc, ← cc_side H.W' s, ← cc_side H.W s]
    exact (H.W'.line s y hy'.le).trans (H.W.line s y hy'.le).symm

end MoT.S27GC
