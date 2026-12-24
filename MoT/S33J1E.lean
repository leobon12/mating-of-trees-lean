import MoT.S33J1D
import MoT.LevGood
import MoT.S33J1C
import MoT.S33P4C

/-!
# Pieces 29.N3c, 33.J1, part E: every surrounded disk has the sweep of 29.N3a; a disk has one side (deterministic)

`Smp`: what 28.C1, 29.N1, 29.N3a and the facts on one forest give on one sample. `Idx.self`: the disk which 29.N3a gives for the jump `v` is the disk of
`v` in the gluing. `exists_nice`, `one_side_det`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1

/-- One sample. -/
structure Smp (γ : ℝ) (x : HField × Curve) (t N : ℝ≥0 → ℝ≥0) (d : CutData) (φ : Side → Pos → Pos) : Prop where
  glue : Glue γ x t d φ
  left : ∀ u, N (t u) = u
  right : ∀ q, t (N q) = q
  mono : StrictMono N
  path : ∀ e, Lev.IsGoodPath (forestOf γ x e).path
  core : ∀ e, Lev.IsLooptreeCore (forestOf γ x e).path
  /-- 27.2, third clause: the root of a circle has two contour times -/
  root : ∀ e, ∀ v ∈ Lev.jumps (forestOf γ x e).path, ∀ u, Lev.contour (forestOf γ x e).path u = Lev.contour (forestOf γ x e).path v →
    u = v ∨ u = Lev.circleTime (forestOf γ x e).path v 0
  circ : ∀ e, CircleSweepBy γ N x e

variable {γ : ℝ} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {e e' s : Side} {v v' : ℝ≥0} {U U' : Set ℂ}
  {b b' : Sweep} {n : ℕ} {l : ℝ} {g : HField} {B : Fin 1 → Curve} {G : SphereMap}

theorem Smp.nice (S : Smp γ x t N d φ) {v : ℝ≥0} (hv : v ∈ Lev.jumps (forestOf γ x e).path) : ∃ U b, Nice γ x N e v U b := by
  obtain ⟨U, b, h1, h2, h3, h4, h5, h6⟩ := (S.circ e).1 v hv
  exact ⟨U, b, hv, h1, h2, h3, h4, h5, h6⟩

/-- The chart of a bubble with its two marks. -/
theorem bub_chart (h : IsBubble (capOf x.2) e U b) : ChordChart b.F (pt '' U) (b.F (pt 0)) (b.F pole) := ⟨h.chart, rfl, rfl⟩

theorem no_pole : pole ∉ pt '' U := fun ⟨z, _, hz⟩ => OnePoint.coe_ne_infty z hz

/-! ## Two kinds -/

/-- A disk whose whole circle is swept is not outside. -/
theorem circle_inner (hd : Drives (capOf x.2) x.2) (h : IsBubble (capOf x.2) e U b) (ho : b.op = ⊥) (s : Side) : ¬ Outer x.2 s (pt '' U) := by
  rintro ⟨-, X, Y, hXY, -, h2⟩
  obtain ⟨r, hr⟩ := nonempty_Ioo.2 hXY
  obtain ⟨h3, h4⟩ := h2 (mem_image_of_mem _ hr)
  rw [h.chart.1.2.1.1.frontier_eq] at h3
  obtain ⟨p, hp, rfl | ⟨y, rfl⟩⟩ := N77_3Fin.over_real h.chart h3
  · exact h4 ((S33P4.real_trace hd).2 ⟨_, pt_inj (h.root.symm.trans hp)⟩)
  · exact h4 ((S33P4.real_trace hd).2 ⟨_, pt_inj ((h.swept y (op_lt ho y)).symm.trans hp)⟩)

/-- A disk with an open bank is outside. -/
theorem open_outer (hd : Drives (capOf x.2) x.2) (h : IsBubble (capOf x.2) e U b) (ho : b.op ≠ ⊥) : Outer x.2 e (pt '' U) := by
  obtain ⟨o, ho'⟩ : ∃ o : ℝ, b.op = o := ⟨b.op.toReal, (EReal.coe_toReal h.op_lt.ne ho).symm⟩
  have hs : e.sign * e.sign = 1 := S29N0.sign_sq e
  obtain ⟨y, hy, hy', hn⟩ := h.bank (-e.sign * (o - 1)) (ho' ▸ S33P4.along_lt.2.2 (by
    have : -e.sign * (-e.sign * (o - 1)) = o - 1 := by linear_combination (o - 1) * hs
    linarith))
  refine S33P4.outer_of (S33P4.comp_sphere hd h.comp) hy (fun h2 => hn ((S33P4.real_trace hd).1 h2)) ?_
  rw [← hy', N77_3Fin.closure_eq h.chart]
  exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half _)

/-! ## The index of the disk of a jump -/

/-- **The disk of 29.N3a for the jump `v` is the disk of `v` in the gluing.** -/
theorem Idx.self (S : Smp γ x t N d φ) (I : Idx γ x d φ (pt '' U) s v' n l g B G) (h : Nice γ x N e v U b) : s = e ∧ v' = v := by
  have hU : IsRegion (pt '' U) := h.bub.chart.1.2.1
  have hC : ChordChart ((d.piece n).F ∘ G) (pt '' U) _ _ := ⟨I.extended S.glue hU, rfl, rfl⟩
  obtain ⟨m, k, p, q, hdet, -, key⟩ := S13C0.exists_mobius (bub_chart h.bub) hC no_pole
  have key : ∀ y : ℝ, p * y + q ≠ 0 → b.F (realPt y) = (d.piece n).F (G (realPt (mob m k p q y))) := key
  let P : Side → Sph := fun s' => (φ s' origin).2.1 n
  let F₀ : Set Sph := {(d.piece n).F (pt 0), (d.piece n).F pole, (d.piece n).F (P .left), (d.piece n).F (P .right), (d.piece n).F (G (realPt 0)),
    (d.piece n).F (G ((forestOf γ x s).onCircle v' 0))}
  have hF₀ : F₀.Finite := toFinite _
  have hinf := h.avoid S.mono.injective hF₀ hdet
  set D := {y ∈ good γ x N e v b | p * y + q ≠ 0 ∧ b.F (realPt y) ∉ F₀} with hD
  -- at a good point the contour is on the circle of `v'`
  have hT : ∀ y ∈ D, mob m k p q y ≠ 0 ∧ ∃ H ∈ Icc 0 (Lev.jump (forestOf γ x s).path v'), 0 < H ∧ H = Lev.height (forestOf γ x s).path v' (N (b.T y)) ∧
      (forestOf γ x s).onCircle v' H = realPt (mob m k p q y) ∧ Lev.circleTime (forestOf γ x s).path v' H = N (b.T y) := by
    rintro y ⟨hy, hne, hy0⟩
    have e1 := key y hne
    rw [e1] at hy0
    simp only [F₀, mem_insert_iff, mem_singleton_iff, not_or] at hy0
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hy0
    have hsw : (d.piece n).F (G (realPt (mob m k p q y))) = pt ((capOf x.2).η (t (N (b.T y)))) := by
      rw [← e1, S.right]; exact h.bub.swept y (op_lt h.op y)
    obtain ⟨H, hH, h1, h2, h3⟩ := I.touch S.glue (S.path s).cadlag (S.core s) (y := mob m k p q y) (u₀ := N (b.T y))
      (fun h0 => a1 (by rw [h0])) (fun h0 => a2 (by rw [h0]))
      (fun s' h0 => by
        have h4 : P s' = G (realPt (mob m k p q y)) := by show (φ s' origin).2.1 n = _; rw [h0]; simp [beadPt]
        cases s'
        · exact a3 (by rw [h4])
        · exact a4 (by rw [h4]))
      hsw (by rw [S.right]; exact hy.1.2)
    refine ⟨fun h0 => a5 (by rw [h0]), H, hH, lt_of_le_of_ne hH.1 fun h0 => a6 (by rw [h0, h2]), h1, h2, h3⟩
  have hside : e = s := by
    refine side_of hdet hinf (fun y hy => hy.2.1) (f := b.T) (fun y _ y' _ hlt => h.mono hlt) fun y hy y' hy' hlt => ?_
    obtain ⟨a0, H, hH, hpos, a1, a2, a3⟩ := hT y hy
    obtain ⟨a0', H', hH', hpos', a1', a2', a3'⟩ := hT y' hy'
    have hHH : H' < H := by
      have hv' : v' ∈ Lev.jumps (forestOf γ x s).path := I.jump
      cases s
      · rw [along_left, along_left] at hlt
        rw [Forest.onCircle, ite_eq_left hv'] at a2 a2'
        have : Lev.jump (forestOf γ x .left).path v' - H < Lev.jump (forestOf γ x .left).path v' - H' := bdry_mono a2 a2' a0' hlt
        linarith
      · rw [along_right, along_right] at hlt
        rw [Forest.onCircle, ite_eq_left hv'] at a2 a2'
        exact bdry_mono a2' a2 a0 (neg_lt_neg_iff.1 hlt)
    by_contra hle
    have h1 := height_anti (S.path s).cadlag (t := N (b.T y')) (t' := N (b.T y)) (a1' ▸ hpos') (S.mono.monotone (not_lt.1 hle))
    rw [← a1, ← a1'] at h1
    exact not_lt.2 h1 hHH
  subst hside
  refine ⟨rfl, ?_⟩
  obtain ⟨y, hy⟩ := hinf.nonempty
  obtain ⟨-, H, hH, -, -, -, a3⟩ := hT y hy
  by_contra hne
  refine ((S.path e).disjoint h.jump (h.z_mem y)).1 v' I.jump hne H hH ?_
  show Lev.contour _ _ = Lev.contour _ _
  rw [a3, hy.1.2]

/-- **Every surrounded disk has the sweep of 29.N3a**, and it is the disk of its jump in the gluing. -/
theorem exists_nice (S : Smp γ x t N d φ) (hU : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) (hO : ∀ s, ¬ Outer x.2 s (pt '' U)) :
    ∃ e v b, Nice γ x N e v U b ∧ ∀ U' b', Nice γ x N e v U' b' → U' = U := by
  have hd := S.glue.drives
  obtain ⟨e, v, n, l, g, B, G, I⟩ := exists_idx S.glue (S33P4.comp_sphere hd hU) hO
  have key : ∀ U' b', Nice γ x N e v U' b' → U' = U := fun U' b' h => by
    obtain ⟨s', v', n', l', g', B', G', I'⟩ := exists_idx S.glue (S33P4.comp_sphere hd h.bub.comp) (circle_inner hd h.bub h.op)
    obtain ⟨rfl, rfl⟩ := I'.self S h
    exact (image_injective.2 fun _ _ => pt_inj) (I'.unique S.glue I)
  obtain ⟨U', b', h⟩ := S.nice I.jump
  obtain rfl := key U' b' h
  exact ⟨e, v, b', h, key⟩

/-! ## A disk has one side -/

/-- Two sweeps of one circle disk, one of them that of 29.N3a: they have the same times at the good points. -/
theorem Nice.compare (h : Nice γ x N e v U b) (h' : IsBubble (capOf x.2) e' U b') : ∃ m k p q : ℝ, 0 < m * q - k * p ∧
    (∀ z ∈ IGBlueprint.H, b.F (pt z) = b'.F (pt ((m * z + k) / (p * z + q)))) ∧
    (∀ y : ℝ, p * y + q ≠ 0 → b.F (realPt y) = b'.F (realPt (mob m k p q y))) ∧
    ∀ y ∈ good γ x N e v b, p * y + q ≠ 0 → b'.op < (along e' (mob m k p q y) : ℝ) → b'.T (mob m k p q y) = b.T y := by
  obtain ⟨m, k, p, q, hdet, k1, k2⟩ := S13C0.exists_mobius (bub_chart h.bub) (bub_chart h') no_pole
  refine ⟨m, k, p, q, hdet, k1, k2, fun y hy hne hop => ?_⟩
  refine hy.1.2 _ (pt_inj ?_)
  rw [← h'.swept _ hop, ← h.bub.swept y (op_lt h.op y)]
  exact (k2 y hne).symm

theorem Nice.side (h : Nice γ x N e v U b) (hN : Function.Injective N) (h' : IsBubble (capOf x.2) e' U b') (ho : b'.op = ⊥) : e = e' := by
  obtain ⟨m, k, p, q, hdet, -, -, k3⟩ := h.compare h'
  have hinf := h.avoid hN finite_empty hdet
  refine side_of hdet hinf (fun y hy => hy.2.1) (f := b.T) (fun y _ y' _ hlt => h.mono hlt) fun y hy y' hy' hlt => ?_
  rw [← k3 y hy.1 hy.2.1 (op_lt ho _), ← k3 y' hy'.1 hy'.2.1 (op_lt ho _)]
  exact h'.mono _ _ (op_lt ho _) hlt

/-- **29.N3c on one sample.** -/
theorem one_side_det (S : Smp γ x t N d φ) (h : IsBubble (capOf x.2) e U b) (h' : IsBubble (capOf x.2) e' U b') : e = e' := by
  have hd := S.glue.drives
  by_cases ho : b.op = ⊥
  · have hO := circle_inner hd h ho
    have ho' : b'.op = ⊥ := by by_contra h1; exact hO e' (open_outer hd h' h1)
    obtain ⟨e₀, v, b₀, h0, -⟩ := exists_nice S h.comp hO
    exact (h0.side S.mono.injective h ho).symm.trans (h0.side S.mono.injective h' ho')
  · have h1 := open_outer hd h ho
    have ho' : b'.op ≠ ⊥ := fun h2 => circle_inner hd h' h2 e h1
    have h2 := open_outer hd h' ho'
    have h3 := (S28C3.kinds S.glue.shape (S33P4.comp_sphere hd h.comp)).2.1
    cases e <;> cases e'
    · rfl
    · exact absurd ⟨h1, h2⟩ h3
    · exact absurd ⟨h2, h1⟩ h3
    · rfl

end MoT.S33J1
