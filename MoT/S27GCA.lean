import IGBlueprint.Lib.N79_1FseCrv
import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.ForSurf

/-!
# Piece 27.G4, part A: a curve through a chain of beads, and its points which are visited once

`Run m c`: `c` runs through the closed chain `m` and in every bead through the curve of this bead. `GP m c i A t`: the point `A` of the bead `i`,
which is not one of the two ends, is visited by `c` at the time `t` only. Two such curves visit these points in the same order (`order`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {c c' : ℝ≥0 → Pos} {i j : ℕ} {A B : Sph} {t t' u u' : ℝ≥0}

/-! ## Points of the chain -/

theorem beadPt_coord (r : RawChain HField) (i j : ℕ) (w : Sph) :
    (beadPt r i w).2.1 j = if j = i then w else if (r j).isSome ∧ lab r j < lab r i then pole else pt 0 := rfl

theorem beadPt_self (r : RawChain HField) (i : ℕ) (w : Sph) : (beadPt r i w).2.1 i = w := by rw [beadPt_coord, ite_eq_left rfl]

theorem beadPt_inj {r : RawChain HField} {i : ℕ} {w w' : Sph} (h : beadPt r i w = beadPt r i w') : w = w' := by
  rw [← beadPt_self r i w, h, beadPt_self]

theorem beadPt_ends (r : RawChain HField) (h : j ≠ i) (w : Sph) : (beadPt r i w).2.1 j = pt 0 ∨ (beadPt r i w).2.1 j = pole := by
  rw [beadPt_coord, ite_eq_right h]; split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem beadPt_cont (r : RawChain HField) (i : ℕ) : Continuous (beadPt r i) := by
  refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) continuous_const)
  by_cases h : j = i
  · simp only [h, ite_true]; exact continuous_id
  · simp only [h, ite_false]; exact continuous_const

/-- A point of the chain which is inside a bead in one coordinate is the point of this bead. -/
theorem mem_bead {r : RawChain HField} {P : Pos} (h : P ∈ pts γ r (noForest γ)) (h0 : P.2.1 i ≠ pt 0) (h1 : P.2.1 i ≠ pole) :
    P = beadPt r i (P.2.1 i) := by
  rcases h with rfl | ((⟨j, z, hj, -, rfl⟩ | ⟨S, -, rfl⟩) | ⟨s, G, t, hG, -⟩) | ⟨s, G, v, z, hG, -⟩
  · exact absurd rfl h0
  · by_cases hij : i = j
    · subst hij; rw [beadPt_self]
    · rcases beadPt_ends r hij (pt z) with h | h
      · exact absurd h h0
      · exact absurd h h1
  · exfalso
    have : (cutPt r S).2.1 i = if (r i).isSome ∧ i ∈ S then pole else pt 0 := rfl
    split_ifs at this
    · exact h1 this
    · exact h0 this
  · exact absurd hG (by simp [noForest])
  · exact absurd hG (by simp [noForest])

/-! ## The curve of a bead -/

/-- The curve of the bead `i`, on the whole line; constant if there is no bead. -/
def Rn (m : RawChain (Dec hWin 1)) (i : ℕ) : ℝ → Sph := (m i).elim (fun _ => pt 0) fun q => (q.2.2 0).run

theorem Rn_some {l : ℝ} {h : HField} {k : Fin 1 → Curve} (H : m i = some (l, h, k)) : Rn m i = (k 0).run := by unfold Rn; rw [H]; rfl

theorem Rn_cont (m : RawChain (Dec hWin 1)) (i : ℕ) : Continuous (Rn m i) := by
  unfold Rn
  cases m i with
  | none => exact continuous_const
  | some q => exact Lib.N17_2Window.continuous_run _

/-- The curve of a bead rests nowhere, if it is not constant. -/
theorem Rn_moves (h : ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, Rn m i a ≠ Rn m i b) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ s ∈ Icc a b, Rn m i s ≠ Rn m i a := by
  cases hm : m i with
  | none =>
    obtain ⟨x, -, y, -, hxy⟩ := h
    exact absurd (by unfold Rn; rw [hm]; rfl) hxy
  | some q =>
    obtain ⟨l, g, k⟩ := q
    rw [Rn_some hm] at h ⊢
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact Lib.N79_1Fse.run_moves ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ ha hab hb

/-- The curve `c` runs through the closed chain, and in every bead through the curve of the bead without stops. -/
structure Run (γ : ℝ) (m : RawChain (Dec hWin 1)) (c : ℝ≥0 → Pos) : Prop where
  maps : ∀ t, c t ∈ pts γ (forget m) (noForest γ)
  cont : Continuous c
  zero : c 0 = origin
  chord : ∀ i, ∃ θ : ℝ≥0 → ℝ, Continuous θ ∧ Monotone θ ∧ θ 0 = 0 ∧ (∀ v, θ v ≤ 1) ∧ ((m i).isSome → ∃ v, θ v = 1) ∧
    (∀ v w, v < w → 0 < θ v → θ v < 1 → θ v < θ w) ∧ ∀ v, (c v).2.1 i = Rn m i (θ v)

/-- The point `A` of the bead `i` is visited by `c` at the time `t` only. -/
structure GP (m : RawChain (Dec hWin 1)) (c : ℝ≥0 → Pos) (i : ℕ) (A : Sph) (t : ℝ≥0) : Prop where
  some : (m i).isSome
  at_ : c t = beadPt (forget m) i A
  ne0 : A ≠ pt 0
  neP : A ≠ pole
  pos : 0 < t
  once : ∀ t', c t' = c t → t' = t

theorem GP.coord (H : GP m c i A t) : (c t).2.1 i = A := by rw [H.at_, beadPt_self]

theorem GP.of_coord (H : GP m c i A t) (R : Run γ m c) (h : (c t').2.1 i = A) : t' = t := by
  refine H.once t' ?_
  rw [mem_bead (R.maps t') (i := i) (by rw [h]; exact H.ne0) (by rw [h]; exact H.neP), h, H.at_]

/-- The curve of a bead with such a point is not constant. -/
theorem GP.moves (H : GP m c i A t) (R : Run γ m c) : ∃ a ∈ Icc (0 : ℝ) 1, ∃ b ∈ Icc (0 : ℝ) 1, Rn m i a ≠ Rn m i b := by
  obtain ⟨θ, -, hm, h0, h1, -, -, h3⟩ := R.chord i
  have hn : ∀ v, 0 ≤ θ v := fun v => h0 ▸ hm (zero_le (a := v))
  by_contra! hne
  have := H.of_coord R (t' := 0) (by rw [h3, hne _ ⟨hn 0, h1 0⟩ _ ⟨hn t, h1 t⟩, ← h3, H.coord])
  exact H.pos.ne this

theorem GP.par (H : GP m c i A t) (R : Run γ m c) {θ : ℝ≥0 → ℝ} (hc : Continuous θ) (hm : Monotone θ) (h0 : θ 0 = 0) (h1 : ∀ v, θ v ≤ 1)
    (h2 : (m i).isSome → ∃ v, θ v = 1) (h3 : ∀ v, (c v).2.1 i = Rn m i (θ v)) :
    0 < θ t ∧ θ t < 1 ∧ ∀ q ∈ Icc (0 : ℝ) 1, Rn m i q = A → q = θ t := by
  have hn : ∀ v, 0 ≤ θ v := fun v => h0 ▸ hm (zero_le (a := v))
  refine ⟨lt_of_le_of_ne (hn t) fun h => ?_, lt_of_le_of_ne (h1 t) fun h => ?_, fun q hq h => ?_⟩
  · exact H.pos.ne (H.of_coord R (t' := 0) (by rw [h3, h0, h, ← h3, H.coord]))
  · have h4 : θ (t + 1) = 1 := le_antisymm (h1 _) (h ▸ hm (le_add_of_nonneg_right zero_le_one))
    exact (lt_add_of_pos_right t one_pos).ne' (H.of_coord R (t' := t + 1) (by rw [h3, h4, ← h, ← h3, H.coord]))
  · obtain ⟨v, hv⟩ := h2 H.some
    obtain ⟨w, -, hw⟩ := intermediate_value_Icc (zero_le (a := v)) hc.continuousOn (show q ∈ Icc (θ 0) (θ v) by rw [h0, hv]; exact hq)
    rw [← hw, H.of_coord R (t' := w) (by rw [h3, hw, h])]

/-- A second curve through the chain visits the same points once. -/
theorem GP.other (H : GP m c i A t) (R : Run γ m c) (R' : Run γ m c') : ∃ t', GP m c' i A t' := by
  obtain ⟨θ, hc, hm, h0, h1, h2, -, h3⟩ := R.chord i
  obtain ⟨θ', hc', hm', h0', h1', h2', h4', h3'⟩ := R'.chord i
  have hn' : ∀ v, 0 ≤ θ' v := fun v => h0' ▸ hm' (zero_le (a := v))
  obtain ⟨p0, p1, p2⟩ := H.par R hc hm h0 h1 h2 h3
  obtain ⟨v, hv⟩ := h2' H.some
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc (zero_le (a := v)) hc'.continuousOn (show θ t ∈ Icc (θ' 0) (θ' v) by rw [h0', hv]; exact ⟨p0.le, p1.le⟩)
  have hA : (c' w).2.1 i = A := by rw [h3', hw, ← h3, H.coord]
  have hb : c' w = beadPt (forget m) i A := by
    rw [mem_bead (R'.maps w) (i := i) (by rw [hA]; exact H.ne0) (by rw [hA]; exact H.neP), hA]
  refine ⟨w, H.some, hb, H.ne0, H.neP, pos_iff_ne_zero.2 fun h => ?_, fun w' h => ?_⟩
  · rw [h, h0'] at hw; exact p0.ne hw
  · have h5 : θ' w' = θ t := p2 _ ⟨hn' _, h1' _⟩ (by rw [← h3', h, hA])
    rcases lt_trichotomy w' w with h6 | h6 | h6
    · exact absurd (h4' w' w h6 (by rw [h5]; exact p0) (by rw [h5]; exact p1)) (by rw [h5, hw]; exact lt_irrefl _)
    · exact h6
    · exact absurd (h4' w w' h6 (by rw [hw]; exact p0) (by rw [hw]; exact p1)) (by rw [h5, hw]; exact lt_irrefl _)

/-! ## The order of the visits -/

theorem order_same (R : Run γ m c) (R' : Run γ m c') (H : GP m c i A t) (H' : GP m c' i A t') (K : GP m c i B u) (K' : GP m c' i B u') (h : t < u) :
    t' < u' := by
  obtain ⟨θ, hc, hm, h0, h1, h2, -, h3⟩ := R.chord i
  obtain ⟨θ', hc', hm', h0', h1', h2', -, h3'⟩ := R'.chord i
  have hn' : ∀ v, 0 ≤ θ' v := fun v => h0' ▸ hm' (zero_le (a := v))
  have e1 := (H.par R hc hm h0 h1 h2 h3).2.2 _ ⟨hn' t', h1' t'⟩ (by rw [← h3', H'.coord])
  have e2 := (K.par R hc hm h0 h1 h2 h3).2.2 _ ⟨hn' u', h1' u'⟩ (by rw [← h3', K'.coord])
  by_contra! hle
  have h5 : θ t = θ u := le_antisymm (hm h.le) (by rw [← e1, ← e2]; exact hm' hle)
  exact h.ne (H.of_coord R (t' := u) (by rw [h3, ← h5, ← h3, H.coord])).symm

/-- After a point of the bead `i` has been left for a point of another bead, the bead `i` is done, and its last point is seen from there. -/
theorem order_cross (R : Run γ m c) (hij : i ≠ j) (H : GP m c i A t) (K : GP m c j B u) (h : t < u) :
    Rn m i 1 = if ((forget m) i).isSome ∧ lab (forget m) i < lab (forget m) j then pole else pt 0 := by
  obtain ⟨θ, hc, hm, h0, h1, h2, h4, h3⟩ := R.chord i
  obtain ⟨p0, p1, -⟩ := H.par R hc hm h0 h1 h2 h3
  have q0 : 0 < θ u := p0.trans_le (hm h.le)
  have hco : ∀ v, (c v).2.1 j ≠ pt 0 → (c v).2.1 j ≠ pole →
      Rn m i (θ v) = if ((forget m) i).isSome ∧ lab (forget m) i < lab (forget m) j then pole else pt 0 := fun v a b => by
    rw [← h3, mem_bead (R.maps v) a b, beadPt_coord, ite_eq_right hij]
  have hu := hco u (by rw [K.coord]; exact K.ne0) (by rw [K.coord]; exact K.neP)
  rcases (h1 u).eq_or_lt with h5 | h5
  · rwa [h5] at hu
  exfalso
  have hcj : Continuous fun v => (c v).2.1 j := (continuous_apply j).comp ((continuous_fst.comp continuous_snd).comp R.cont)
  have hev : ∀ᶠ v in 𝓝 u, (c v).2.1 j ≠ pt 0 ∧ (c v).2.1 j ≠ pole :=
    (hcj.continuousAt.eventually_ne (by rw [K.coord]; exact K.ne0)).and (hcj.continuousAt.eventually_ne (by rw [K.coord]; exact K.neP))
  obtain ⟨w, hw, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (show {v | (c v).2.1 j ≠ pt 0 ∧ (c v).2.1 j ≠ pole} ∈ 𝓝[≥] u from mem_nhdsWithin_of_mem_nhds hev)
  have h6 := h4 u w hw q0 h5
  obtain ⟨s, hs, hne⟩ := Rn_moves (H.moves R) q0.le h6 (h1 w)
  obtain ⟨v, hv, rfl⟩ := intermediate_value_Icc (le_of_lt hw) hc.continuousOn hs
  have h7 := hsub hv
  exact hne ((hco v h7.1 h7.2).trans hu.symm)

/-- No bead with such points is a loop at its opening point. -/
def NoLoop (m : RawChain (Dec hWin 1)) (c : ℝ≥0 → Pos) : Prop := ∀ i A t, GP m c i A t → Rn m i 1 ≠ pt 0

theorem NoLoop.other (h : NoLoop m c) (R : Run γ m c) (R' : Run γ m c') : NoLoop m c' := fun _ _ _ H => by
  obtain ⟨t', H'⟩ := H.other R' R
  exact h _ _ _ H'

theorem order_lab (R : Run γ m c) (hN : NoLoop m c) (hij : i ≠ j) (H : GP m c i A t) (K : GP m c j B u) (h : t < u) :
    lab (forget m) i < lab (forget m) j := by
  by_contra hl
  have := order_cross R hij H K h
  rw [ite_eq_right fun h => hl h.2] at this
  exact hN i A t H this

/-- **The two curves visit these points in the same order.** -/
theorem order (R : Run γ m c) (R' : Run γ m c') (hN : NoLoop m c) (H : GP m c i A t) (H' : GP m c' i A t') (K : GP m c j B u) (K' : GP m c' j B u')
    (h : t < u) : t' < u' := by
  by_cases hij : i = j
  · subst hij; exact order_same R R' H H' K K' h
  have h1 := order_lab R hN hij H K h
  rcases lt_trichotomy t' u' with h2 | h2 | h2
  · exact h2
  · exfalso
    have h3 := H'.coord
    rw [h2, K'.at_] at h3
    rcases beadPt_ends (forget m) hij B with h4 | h4
    · exact H.ne0 (h3.symm.trans h4)
    · exact H.neP (h3.symm.trans h4)
  · exact absurd (order_lab R' (hN.other R R') (Ne.symm hij) K' H' h2) h1.not_gt

/-- An increasing correspondence between two dense sets of times is a change of time. -/
theorem exists_clock {D : ℝ≥0 → ℝ≥0 → Prop} (h : ∀ a a' b b', D a a' → D b b' → (a < b ↔ a' < b'))
    (d1 : ∀ a b, a < b → ∃ t t', D t t' ∧ a < t ∧ t < b) (d2 : ∀ a b, a < b → ∃ t t', D t t' ∧ a < t' ∧ t' < b) :
    ∃ σ : ℝ≥0 → ℝ≥0, StrictMono σ ∧ Continuous σ ∧ Function.Surjective σ ∧ ∀ t t', D t t' → σ t = t' := by
  have hle : ∀ a a' b b', D a a' → D b b' → a ≤ b → a' ≤ b' := fun a a' b b' ha hb hab => not_lt.1 fun h1 => ((h b b' a a' hb ha).2 h1).not_ge hab
  let S : ℝ≥0 → Set ℝ≥0 := fun t => {t' | ∃ u, u ≤ t ∧ D u t'}
  have hb : ∀ t, BddAbove (S t) := fun t => by
    obtain ⟨a, a', ha, h1, -⟩ := d1 t (t + 1) (lt_add_of_pos_right t one_pos)
    exact ⟨a', fun b' ⟨b, hb, hD⟩ => hle _ _ _ _ hD ha (hb.trans h1.le)⟩
  let σ : ℝ≥0 → ℝ≥0 := fun t => sSup (S t)
  have hσ : ∀ t t', D t t' → σ t = t' := fun t t' hD =>
    le_antisymm (csSup_le' fun b' ⟨b, hb, hb'⟩ => hle _ _ _ _ hb' hD hb) (le_csSup (hb t) ⟨t, le_rfl, hD⟩)
  have hmono : Monotone σ := fun a b hab => csSup_le' fun x ⟨u, hu, hD⟩ => le_csSup (hb b) ⟨u, hu.trans hab, hD⟩
  have hs : StrictMono σ := fun a b hab => by
    obtain ⟨x, x', hx, h1, h2⟩ := d1 a b hab
    obtain ⟨y, y', hy, h3, h4⟩ := d1 x b h2
    calc σ a ≤ σ x := hmono h1.le
      _ = x' := hσ _ _ hx
      _ < y' := (h _ _ _ _ hx hy).1 h3
      _ = σ y := (hσ _ _ hy).symm
      _ ≤ σ b := hmono h4.le
  have hc : Continuous σ := hmono.continuous_of_denseRange (dense_of_exists_between fun a b hab => by
    obtain ⟨x, x', hx, h1, h2⟩ := d2 a b hab
    exact ⟨x', ⟨x, hσ _ _ hx⟩, h1, h2⟩)
  have h0 : σ 0 = 0 := by
    by_contra hne
    obtain ⟨x, x', hx, -, h2⟩ := d2 0 (σ 0) (pos_iff_ne_zero.2 hne)
    exact (h2.trans_le (hmono (zero_le (a := x)))).ne' (hσ _ _ hx)
  refine ⟨σ, hs, hc, fun y => ?_, hσ⟩
  obtain ⟨x, x', hx, h1, -⟩ := d2 y (y + 1) (lt_add_of_pos_right y one_pos)
  obtain ⟨w, -, hw⟩ := intermediate_value_Icc (zero_le (a := x)) hc.continuousOn (show y ∈ Icc (σ 0) (σ x) by
    rw [h0, hσ _ _ hx]; exact ⟨zero_le, h1.le⟩)
  exact ⟨w, hw⟩

end MoT.S27GC
