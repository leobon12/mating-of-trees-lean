import MoT.Sk27Def
import MoT.S27F6H

/-!
# Piece 27.G3: the fibres of the gluing map (deterministic)

Text `40-forest.tex` 759 to 791. Main theorem: `S27GB.n27_G3`, of.

`Over F ℓ α u p`: the point `p` of one of the two filled forests is a lift of the time `u`: a contour point if `u` is an end of the level `t`,
a point of a closed disk if `u` is inside a gap. Every point is a lift of a time (`exists_time`), every time has a lift (`exists_over`), the
gluing map is the curve on lifts (`over_map`), and two lifts of linked times are joined by identifications of equal contour times (`linked_same`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal Classical

namespace MoT.S27GB

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.S27F6 MoT.Pf.S27_G1
open MoT.Sec27G1 (Linked recPath IsCut)

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {z : ℝ≥0 → ℝ × ℝ} {ℓ : ℝ≥0 → ℝ≥0} {b : ℝ≥0 → Pos}
  {α : ℝ≥0 → ℝ≥0 → Sph} {idx : ℝ≥0 → ℕ} {emb : ℝ≥0 → SphereMap}

/-! ## Two facts of 27.F6, from the proved form of 27.F5 -/

/-- The circle in the disk is the circle of the looptree. -/
theorem disk_circle_pt {s : Side} {G : Forest γ s} (R : Reg G) {v : ℝ≥0} (hv : v ∈ jumps G.path) {y : ℝ} (hy : y ∈ Icc 0 (jump G.path v)) :
    diskPt γ bare G v (G.onCircle v y) = contourPt γ bare G (circleTime G.path v y) := by
  obtain ⟨h1, h2, h3, h4⟩ := MoT.Pf.S27_F5.f5_at_circleTime R.path hv hy
  rw [diskPt_eq, contourPt_eq, pos_ext]
  refine ⟨h2.symm, fun r => ?_⟩
  by_cases h : r = v
  · subst h
    rw [Function.update_self]
    show _ = G.onCircle r _
    rw [h1]
  · rw [Function.update_of_ne h, vec_eq R]
    intro hr
    rcases lt_or_gt_of_ne h with h5 | h5
    · rw [h3 r hr h5, cd_self (R.path.up r)]
    · rw [h4 r hr h5, height_before h5, cd_self (R.path.up r)]

/-- A point of the filled forest is a contour point or lies in a closed disk. -/
theorem filled_cases {s : Side} {G : Forest γ s} (R : Reg G) {p : Pos} (hp : p ∈ filled G) :
    (∃ t, contourPt γ bare G t = p) ∨ ∃ v ∈ jumps G.path, p ∈ closedDisk G v := by
  rcases hp with rfl | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨e, G', t, hG, rfl⟩) | ⟨e, G', v, z, hG, hv, hz, rfl⟩
  · exact Or.inl ⟨0, (origin_eq R).symm⟩
  · exact absurd hi (by simp [bare])
  · obtain ⟨i, hi, -⟩ := hS.2
    exact absurd hi (by simp [bare])
  · by_cases h : e = s
    · subst h
      have : G = G' := by simpa [only] using hG
      subst this; exact Or.inl ⟨t, rfl⟩
    · simp [only, noForest, Function.update_of_ne h] at hG
  · by_cases h : e = s
    · subst h
      have : G = G' := by simpa [only] using hG
      subst this
      exact Or.inr ⟨v, hv, mem_image_of_mem _ (subset_closure (mem_image_of_mem _ hz))⟩
    · simp [only, noForest, Function.update_of_ne h] at hG

/-! ## Lifts of times -/

/-- Finitely many identifications of equal contour times join the two points. -/
abbrev Same (F : (s : Side) → Forest γ s) : Side × Pos → Side × Pos → Prop := Relation.EqvGen (EqualTime F)

/-- `u` is an end of the level `t`. -/
def Ends (ℓ : ℝ≥0 → ℝ≥0) (u t : ℝ≥0) : Prop := u = invL ℓ t ∨ u = invR ℓ t

/-- `p` is a lift of the time `u`. -/
def Over (F : (s : Side) → Forest γ s) (ℓ : ℝ≥0 → ℝ≥0) (α : ℝ≥0 → ℝ≥0 → Sph) (u : ℝ≥0) (p : Side × Pos) : Prop :=
  (∃ s t, Ends ℓ u t ∧ p = (s, contourPt γ bare (F s) t)) ∨
    ∃ s, ∃ v ∈ jumps (F s).path, u ∈ Ioo (invL ℓ v) (invR ℓ v) ∧ p = (s, diskPt γ bare (F s) v (α v u))

theorem same_contour (F : (s : Side) → Forest γ s) (s s' : Side) (t : ℝ≥0) :
    Same F (s, contourPt γ bare (F s) t) (s', contourPt γ bare (F s') t) := by
  have h : Same F (.left, contourPt γ bare (F .left) t) (.right, contourPt γ bare (F .right) t) := .rel _ _ ⟨t, rfl, rfl⟩
  cases s <;> cases s'
  exacts [.refl _, h, .symm _ _ h, .refl _]

theorem ends_clock (H : HalfCut γ m F z ℓ b α idx emb) {u t : ℝ≥0} (h : Ends ℓ u t) : ℓ u = t := by
  rcases h with rfl | rfl
  exacts [clock_invL H.cut.clock t, clock_invR H.cut.clock t]

theorem ends_not_inside (H : HalfCut γ m F z ℓ b α idx emb) {u t v : ℝ≥0} (h : Ends ℓ u t) : u ∉ Ioo (invL ℓ v) (invR ℓ v) := by
  intro hu
  obtain rfl : t = v := (ends_clock H h).symm.trans (clock_of_mem_Ioo H.cut.clock hu)
  rcases h with rfl | rfl
  exacts [lt_irrefl _ hu.1, lt_irrefl _ hu.2]

/-- Every time is an end of its level, or inside a gap. -/
theorem ends_or_inside (H : HalfCut γ m F z ℓ b α idx emb) (u : ℝ≥0) : Ends ℓ u (ℓ u) ∨ u ∈ Ioo (invL ℓ (ℓ u)) (invR ℓ (ℓ u)) := by
  obtain ⟨h1, h2⟩ := mem_level H.cut.clock u
  rcases h1.eq_or_lt with e | e
  · exact Or.inl (Or.inl e.symm)
  rcases h2.eq_or_lt with e' | e'
  · exact Or.inl (Or.inr e')
  · exact Or.inr ⟨e, e'⟩

theorem jumps_iff (H : HalfCut γ m F z ℓ b α idx emb) {s : Side} {v : ℝ≥0} :
    v ∈ jumps (F s).path ↔ v ∈ jumps (recPath (sidePath z) ℓ s) := by rw [H.path s]

theorem gap (H : HalfCut γ m F z ℓ b α idx emb) {s : Side} {v : ℝ≥0} (hv : v ∈ jumps (F s).path) : v ∈ gapLabels ℓ :=
  gap_of_jump H.cut ((jumps_iff H).1 hv)

/-- Every gap is a jump of one colour. -/
theorem exists_jump (H : HalfCut γ m F z ℓ b α idx emb) {v : ℝ≥0} (hv : v ∈ gapLabels ℓ) : ∃ s, v ∈ jumps (F s).path := by
  obtain ⟨i, -, h⟩ := H.cut.ends v hv
  refine ⟨i.opp, (jumps_iff H).2 ?_⟩
  change 0 < Lev.jump (recPath (sidePath z) ℓ i.opp) v
  rw [jump_rec H.cut]
  exact sub_pos.2 h

theorem jump_unique (H : HalfCut γ m F z ℓ b α idx emb) {s s' : Side} {v : ℝ≥0} (h : v ∈ jumps (F s).path) (h' : v ∈ jumps (F s').path) :
    s = s' := by
  have key := (g1_record H.cut).2.2 v
  rw [jumps_iff H] at h h'
  cases s <;> cases s'
  exacts [rfl, absurd h' (key h), absurd h (key h'), rfl]

theorem exists_over (H : HalfCut γ m F z ℓ b α idx emb) (u : ℝ≥0) : ∃ p, Over F ℓ α u p := by
  rcases ends_or_inside H u with h | h
  · exact ⟨_, Or.inl ⟨.left, _, h, rfl⟩⟩
  · obtain ⟨s, hs⟩ := exists_jump H (h.1.trans h.2)
    exact ⟨_, Or.inr ⟨s, _, hs, h, rfl⟩⟩

/-- Two lifts of one time are identified. -/
theorem over_same (H : HalfCut γ m F z ℓ b α idx emb) {u : ℝ≥0} {p q : Side × Pos} (hp : Over F ℓ α u p) (hq : Over F ℓ α u q) :
    Same F p q := by
  rcases hp with ⟨s, t, ht, rfl⟩ | ⟨s, v, hv, hu, rfl⟩ <;> rcases hq with ⟨s', t', ht', rfl⟩ | ⟨s', v', hv', hu', rfl⟩
  · obtain rfl : t = t' := (ends_clock H ht).symm.trans (ends_clock H ht')
    exact same_contour F s s' t
  · exact absurd hu' (ends_not_inside H ht)
  · exact absurd hu (ends_not_inside H ht')
  · obtain rfl : v = v' := (clock_of_mem_Ioo H.cut.clock hu).symm.trans (clock_of_mem_Ioo H.cut.clock hu')
    obtain rfl := jump_unique H hv hv'
    exact .refl _

/-- The root of the closed disk is the contour point of the jump. -/
theorem diskPt_pole (H : HalfCut γ m F z ℓ b α idx emb) {s : Side} {v : ℝ≥0} (hv : v ∈ jumps (F s).path) :
    diskPt γ bare (F s) v pole = contourPt γ bare (F s) v := by
  have R := H.reg s
  have h0 : (0 : ℝ) ≤ jump (F s).path v := R.path.up v
  have h1 : (F s).onCircle v 0 = pole ∨ (F s).onCircle v (jump (F s).path v) = pole := by
    unfold Forest.onCircle
    rw [ite_eq_left hv, ite_eq_left hv, bdryPt_eq]
    cases s
    · right
      show bp _ (_ - _) = pole
      rw [sub_self]; exact bp_zero
    · left; exact bp_zero
  have h2 : (F s).onCircle v 0 = (F s).onCircle v (jump (F s).path v) :=
    (onCircle_eq R hv ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩).2 ((cd_zero ⟨le_rfl, h0⟩ ⟨h0, le_rfl⟩).2 (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have h3 : (F s).vec v v = pole := by
    show (F s).onCircle v (height (F s).path v v) = pole
    rw [height_self R.path]
    exact h1.elim (fun h => h2.symm.trans h) id
  rw [← diskPt_vec, h3]

/-- Every point of the filled forests is a lift of a time. -/
theorem exists_time (H : HalfCut γ m F z ℓ b α idx emb) {p : Side × Pos} (hp : p.2 ∈ filled (F p.1)) : ∃ u, Over F ℓ α u p := by
  obtain ⟨s, p⟩ := p
  change p ∈ filled (F s) at hp
  rcases filled_cases (H.reg s) hp with ⟨t, rfl⟩ | ⟨v, hv, w, hw, rfl⟩
  · exact ⟨invR ℓ t, Or.inl ⟨s, t, Or.inr rfl, rfl⟩⟩
  have hg := gap H hv
  obtain ⟨r1, r2⟩ := H.disks.root v hg
  obtain ⟨u, hu, rfl⟩ : w ∈ α v '' Icc (invL ℓ v) (invR ℓ v) := by rw [H.disks.onto v hg]; exact hw
  rcases hu.1.eq_or_lt with e | e
  · exact ⟨u, Or.inl ⟨s, v, Or.inl e.symm, by rw [← e, r1, diskPt_pole H hv]⟩⟩
  rcases hu.2.eq_or_lt with e' | e'
  · exact ⟨u, Or.inl ⟨s, v, Or.inr e', by rw [e', r2, diskPt_pole H hv]⟩⟩
  · exact ⟨u, Or.inr ⟨s, v, hv, ⟨e, e'⟩, rfl⟩⟩

/-- The two ends of a level are linked, so they are one point of the wedge. -/
theorem ends_point (H : HalfCut γ m F z ℓ b α idx emb) (t : ℝ≥0) : b (invL ℓ t) = b (invR ℓ t) := by
  rcases (invL_le_invR H.cut.clock t).eq_or_lt with e | e
  · rw [e]
  obtain ⟨i, hi, -⟩ := H.cut.ends t e
  refine (H.trace.links _ _).2 (.rel _ _ ⟨i, (linked_of_le e.le).2 ⟨hi.symm, fun u hu => ?_⟩⟩)
  rcases hu.1.eq_or_lt with e1 | e1
  · rw [e1]
  rcases hu.2.eq_or_lt with e2 | e2
  · rw [e2, hi]
  · exact (H.cut.above t i u ⟨e1, e2⟩).le

/-- On a lift of `u` the gluing map is the curve at the time `u`. -/
theorem over_map (H : HalfCut γ m F z ℓ b α idx emb) {φ : Side → Pos → Pos} (hφ : Glues γ F ℓ b α φ) {u : ℝ≥0} {p : Side × Pos}
    (hp : Over F ℓ α u p) : φ p.1 p.2 = b u := by
  rcases hp with ⟨s, t, rfl | rfl, rfl⟩ | ⟨s, v, hv, hu, rfl⟩
  · exact (hφ.contour s t).trans (ends_point H t).symm
  · exact hφ.contour s t
  · exact hφ.disk s v hv u ⟨hu.1.le, hu.2.le⟩

/-- Retained times: linked ends of two levels have the same contour point of this colour. -/
theorem retained (H : HalfCut γ m F z ℓ b α idx emb) {j : Side} {a c s t : ℝ≥0} (ha : Ends ℓ a s) (hc : Ends ℓ c t)
    (h : Linked (sidePath z j) a c) : contourPt γ bare (F j) s = contourPt γ bare (F j) t := by
  have key : ∀ {a c s t : ℝ≥0}, s < t → Ends ℓ a s → Ends ℓ c t → Linked (sidePath z j) a c →
      contourPt γ bare (F j) s = contourPt γ bare (F j) t := by
    intro a c s t hst ha hc h
    refine (contourPt_inj (H.reg j)).2 ((contour_eq_iff (H.reg j).path).2 ?_)
    rw [H.path j]
    exact g1_retained H.cut j hst ha hc h
  rcases lt_trichotomy s t with e | rfl | e
  · exact key e ha hc h
  · rfl
  · exact (key e hc ha (Linked.symm' h)).symm

/-- A link which leaves a gap. -/
theorem link_out (H : HalfCut γ m F z ℓ b α idx emb) {j : Side} {r a c : ℝ≥0} (ha : a ∈ Ioo (invL ℓ r) (invR ℓ r))
    (hc : c ∉ Ioo (invL ℓ r) (invR ℓ r)) (h : Linked (sidePath z j) a c) :
    ∃ p q, Over F ℓ α a p ∧ Over F ℓ α c q ∧ Same F p q := by
  obtain ⟨hr, hRc, -, ⟨h0, h1⟩, -, hcτ, -⟩ := g1_out H.cut j (H.suffix j r) ha hc h
  have hmin := ((linked_of_le (ha.2.trans hRc).le).1 h).2
  have hcirc := H.disks.circle j r ((jumps_iff H).2 hr) a ha fun w hw => hmin w ⟨hw.1, hw.2.trans hRc.le⟩
  have hr' := (jumps_iff H).2 hr
  set y := sidePath z j a - sidePath z j (invL ℓ r) with hy
  rw [← H.path j] at h1 hcτ
  have hpt : diskPt γ bare (F j) r (α r a) = contourPt γ bare (F j) (circleTime (F j).path r y) := by
    rw [hcirc]
    exact disk_circle_pt (H.reg j) hr' ⟨h0.le, h1.le⟩
  rcases ends_or_inside H c with e | e
  · refine ⟨_, _, Or.inr ⟨j, r, hr', ha, rfl⟩, Or.inl ⟨j, ℓ c, e, rfl⟩, ?_⟩
    rw [hpt, retained H e (Or.inl rfl) hcτ]
    exact .refl _
  · -- the other end is retained: from inside its own gap it could not link backwards
    exfalso
    have hac : r < ℓ c := lt_of_not_ge fun h' => ((le_invR_iff H.cut.clock).2 h').not_gt hRc
    have h2 := H.cut.above _ j c e
    rw [← ((linked_of_le (ha.2.trans hRc).le).1 h).1] at h2
    exact (hmin _ ⟨ha.2.le.trans (invR_lt_invL H.cut.clock hac).le, e.1.le⟩).not_gt h2

/-- Lifts of linked times are identified. -/
theorem linked_same (H : HalfCut γ m F z ℓ b α idx emb) {j : Side} {a c : ℝ≥0} (h : Linked (sidePath z j) a c) :
    ∃ p q, Over F ℓ α a p ∧ Over F ℓ α c q ∧ Same F p q := by
  rcases ends_or_inside H a with ha | ha
  · rcases ends_or_inside H c with hc | hc
    · refine ⟨_, _, Or.inl ⟨j, _, ha, rfl⟩, Or.inl ⟨j, _, hc, rfl⟩, ?_⟩
      rw [retained H ha hc h]
      exact .refl _
    · obtain ⟨p, q, hp, hq, hpq⟩ := link_out H hc (ends_not_inside H ha) (Linked.symm' h)
      exact ⟨q, p, hq, hp, .symm _ _ hpq⟩
  · by_cases hc : c ∈ Ioo (invL ℓ (ℓ a)) (invR ℓ (ℓ a))
    · obtain ⟨s, hs⟩ := exists_jump H (ha.1.trans ha.2)
      refine ⟨_, _, Or.inr ⟨s, _, hs, ha, rfl⟩, Or.inr ⟨s, _, hs, hc, rfl⟩, ?_⟩
      rw [H.disks.links _ (gap H hs) j a ha c hc h]
      exact .refl _
    · exact link_out H ha hc h

/-- A chain of links is carried over link by link. -/
theorem chain_same (H : HalfCut γ m F z ℓ b α idx emb) {a c : ℝ≥0}
    (h : Relation.EqvGen (fun a c => ∃ j, Linked (sidePath z j) a c) a c) :
    ∀ p q, Over F ℓ α a p → Over F ℓ α c q → Same F p q := by
  induction h with
  | rel a c h =>
    intro p q hp hq
    obtain ⟨j, hj⟩ := h
    obtain ⟨p', q', hp', hq', h'⟩ := linked_same H hj
    exact ((over_same H hp hp').trans _ _ _ h').trans _ _ _ (over_same H hq' hq)
  | refl a => exact fun p q hp hq => over_same H hp hq
  | symm a c _ ih => exact fun p q hp hq => .symm _ _ (ih q p hq hp)
  | trans a c d _ _ ih ih' =>
    intro p q hp hq
    obtain ⟨o, ho⟩ := exists_over H c
    exact (ih p o hp ho).trans _ _ _ (ih' o q ho hq)

/-- Identified points have the same image. -/
theorem same_map {φ : Side → Pos → Pos} (hφ : Glues γ F ℓ b α φ) {p q : Side × Pos} (h : Same F p q) : φ p.1 p.2 = φ q.1 q.2 := by
  induction h with
  | rel p q h =>
    obtain ⟨v, rfl, rfl⟩ := h
    exact (hφ.contour .left v).trans (hφ.contour .right v).symm
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

/-- **27.G3, the fibres** (`40-forest` 759-791), deterministic. Two points of the filled forests have the same image exactly when finitely
many identifications of equal contour times join them. -/
theorem n27_G3 (H : HalfCut γ m F z ℓ b α idx emb) {φ : Side → Pos → Pos} (hφ : Glues γ F ℓ b α φ) : Fibres γ F φ := by
  intro p q hp hq
  refine ⟨fun h => ?_, same_map hφ⟩
  obtain ⟨u, hu⟩ := exists_time H hp
  obtain ⟨u', hu'⟩ := exists_time H hq
  rw [over_map H hφ hu, over_map H hφ hu'] at h
  exact chain_same H ((H.trace.links u u').1 h) p q hu hu'

end MoT.S27GB
