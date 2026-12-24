import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N72_9FinTch
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_7Fin
import IGBlueprint.Lib.N8_2ArcCloseSet
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S53Dual
import IGBlueprint.S60Lap
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import LQGMetric
import MoT.S28C3B

/-!
# Supplements to the list of Section 1 (`Items.lean`): the components inside the middle are the disks of the two forests

Used for 1.16, 1.17 and 1.18. `Sup.IsDisk` says that the disk of one loop of one of the two forests is the component `U` of the complement of the
curve. `Sup.disk_of_comp`: each component between the two outer boundaries is the disk of exactly one loop. `Sup.comp_of_disk`: each disk is such a
component. `Sup.Fills` collects this with the uniqueness of the two forests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items.Sup

open MoT.For IGBlueprint.Lib

/-- The disk of the loop `k = (s, v)`, that is of the jump `v` of the forest `F s`, is the component `U` in the bead `i`. Here `m` is the middle (the
pieces between the two outer boundaries, each with its part of the curve), `d` lists these pieces with their charts, and `φ` is the gluing of the two
forests to `m`: in the piece `n` the disk is glued onto `G`, and the chart of the piece maps `G` onto `U`. -/
def IsDisk {γ : ℝ} (d : CutData) (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos) (i : ℕ) (U : Region)
    (k : Side × ℝ≥0) : Prop :=
  k.2 ∈ Lev.jumps (F k.1).path ∧ ∃ (n : ℕ) (G : Region), (m n).isSome ∧ d.idx n = i ∧ G ⊆ half ∧ (d.piece n).F '' G = U ∧
    (fun z => φ k.1 (diskPt γ bare (F k.1) k.2 (pt z))) '' IGBlueprint.H = beadPt (forget m) n '' G

variable {F : SphereMap} {V U K : Region} {b c : Curve}

theorem inv_mem (hF : Extended F half V) {y : Sph} (hy : y ∈ V) : InverseOn F half y ∈ half ∧ F (InverseOn F half y) = y := by
  obtain ⟨x, hx, e⟩ := hF.1.2.2.1.surjOn hy
  exact Classical.epsilon_spec (p := fun x => x ∈ half ∧ F x = y) ⟨x, hx, e⟩

theorem half_of (hF : Extended F half V) {x : Sph} (hx : x ∈ closure half) (h : F x ∈ V) : x ∈ half := by
  by_contra hn; exact N77_3Fin.Sup.ext_out hF hx hn h

/-- The inverse of a chart is continuous. -/
theorem inv_cont (hF : Extended F half V) : ContinuousOn (InverseOn F half) V := by
  rw [continuousOn_iff_isClosed]
  intro C hC
  refine ⟨F '' (closure half ∩ C), ((isClosed_closure.inter hC).isCompact.image_of_continuousOn (hF.2.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨_, ⟨subset_closure (inv_mem hF h2).1, h1⟩, (inv_mem hF h2).2⟩, h2⟩
  · rintro ⟨⟨w, ⟨h1, h2⟩, rfl⟩, h3⟩
    refine ⟨?_, h3⟩
    show InverseOn F half (F w) ∈ C
    rw [hF.1.2.2.1.injOn (inv_mem hF h3).1 (half_of hF h1 h3) (inv_mem hF h3).2]; exact h2

theorem mem_read (hF : Extended F half V) (hb : IsChord half (pt 0) pole b) (hbc : b.map F = c.inBlock V) {z : Sph} (hz : z ∈ half) :
    z ∈ b.trace ↔ F z ∈ c.trace := by
  have hV : F z ∈ V := hF.1.2.2.1.mapsTo hz
  have ht : F '' b.trace = (c.inBlock V).trace := by rw [← hbc]; exact (N53_2Fin.trace_map_on (hF.2.mono hb.2.2)).symm
  have hbd : BddBelow (c.inRegion V) ∧ BddAbove (c.inRegion V) := ⟨⟨0, fun r hr => hr.1.1⟩, ⟨1, fun r hr => hr.1.2⟩⟩
  have hi : (c.inBlock V).trace = c.run '' Icc (c.firstIn V) (c.lastIn V) := by
    rcases (c.inRegion V).eq_empty_or_nonempty with he | hne
    · refine N15_1.trace_part c ?_ ?_ ?_ <;> simp [Curve.firstIn, Curve.lastIn, he]
    · obtain ⟨r, hr⟩ := id hne
      exact N15_1.trace_part c (le_csInf hne fun r hr => hr.1.1) ((csInf_le hbd.1 hr).trans (le_csSup hbd.2 hr)) (csSup_le hne fun r hr => hr.1.2)
  constructor
  · intro h
    have : F z ∈ (c.inBlock V).trace := ht ▸ mem_image_of_mem F h
    rw [hi] at this
    obtain ⟨r, -, e⟩ := this
    rw [← e]; exact N9_8.run_mem_trace c r
  · rintro ⟨r, hr, e⟩
    have hr' : r ∈ c.inRegion V := ⟨hr, by rw [e]; exact hV⟩
    have : F z ∈ F '' b.trace := by rw [ht, hi]; exact ⟨r, ⟨csInf_le hbd.1 hr', le_csSup hbd.2 hr'⟩, e⟩
    obtain ⟨w, h1, h2⟩ := this
    have := hF.1.2.2.1.injOn (half_of hF (hb.2.2 h1) (h2 ▸ hV)) hz h2
    exact this ▸ h1

/-- **Components in the chart of a piece**: a component `G` in the chart is mapped onto one of the piece. -/
theorem move (hF : Extended F half V) (hb : IsChord half (pt 0) pole b) (hbc : b.map F = c.inBlock V) :
    (∀ q ∈ V \ c.trace, InverseOn F half '' connectedComponentIn (V \ c.trace) q = connectedComponentIn (half \ b.trace) (InverseOn F half q)) ∧
    ∀ z ∈ half \ b.trace, F '' connectedComponentIn (half \ b.trace) z = connectedComponentIn (V \ c.trace) (F z) := by
  have hB := hF.1.2.2.1
  have m1 : MapsTo F (half \ b.trace) (V \ c.trace) := fun x hx => ⟨hB.mapsTo hx.1, fun hn => hx.2 ((mem_read hF hb hbc hx.1).2 hn)⟩
  have m2 : MapsTo (InverseOn F half) (V \ c.trace) (half \ b.trace) := fun y hy =>
    ⟨(inv_mem hF hy.1).1, fun hn => hy.2 ((inv_mem hF hy.1).2 ▸ (mem_read hF hb hbc (inv_mem hF hy.1).1).1 hn)⟩
  have i1 : ∀ x ∈ half \ b.trace, InverseOn F half (F x) = x := fun x hx =>
    hB.injOn (inv_mem hF (hB.mapsTo hx.1)).1 hx.1 (inv_mem hF (hB.mapsTo hx.1)).2
  have i2 : ∀ y ∈ V \ c.trace, F (InverseOn F half y) = y := fun y hy => (inv_mem hF hy.1).2
  have c1 := (inv_cont hF).mono (sdiff_subset (s := V) (t := c.trace))
  have c2 : ContinuousOn F (half \ b.trace) := hF.2.mono (sdiff_subset.trans subset_closure)
  exact ⟨fun q hq => S28C3.comp_move c1 c2 m2 m1 i2 i1 hq, fun z hz => S28C3.comp_move c2 c1 m1 m2 i1 i2 hz⟩

variable {γ : ℝ} {W : Window} {A : (Fin 1 → Curve) → Side → Curve} {r : RawChain (Dec W 1)} {d : CutData} {m : RawChain (Dec hWin 1)}
  {E : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} {i : ℕ} {l : ℝ} {h : Fld W} {a : Fin 1 → Curve}

/-- What is used of the list `d` of the middle `m`: it is one of the lists in `IsMiddle`. -/
def Lists (γ : ℝ) (K : Region) (A : (Fin 1 → Curve) → Side → Curve) (r : RawChain (Dec W 1)) (m : RawChain (Dec hWin 1)) (d : CutData) : Prop :=
  d.Of γ K A r ∧ forget m = d.out ∧ ∀ n l g b l' h c, m n = some (l, g, b) → r (d.idx n) = some (l', h, c) →
    IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece n).F = (c 0).inBlock (d.piece n).U

theorem middle_lists (H : ∃ m, IsMiddle γ K A r m) : ∃ d, Lists γ K A r (middle γ K A r) d := by
  unfold middle; rw [dite_eq_left H]; exact H.choose_spec

/-- The bead `n` of the middle: its curve, its chart, and the curve of the bead of `r` in which it lies. -/
theorem Lists.at (L : Lists γ K A r m d) (n : ℕ) (hn : (m n).isSome) : ∃ l g b l' h a, m n = some (l, g, b) ∧ r (d.idx n) = some (l', h, a) ∧
    IsPiece K (A a) (d.piece n) ∧ IsChord half (pt 0) pole (b 0) ∧ (b 0).map (d.piece n).F = (a 0).inBlock (d.piece n).U := by
  obtain ⟨⟨l, g, b⟩, e⟩ := Option.isSome_iff_exists.1 hn
  have e1 : d.out n = some (l, g) := by rw [← L.2.1]; simp [forget, RawChain.map, e]
  obtain ⟨l', h, a, e2, e3, -⟩ := L.1.1 n l g e1
  obtain ⟨e4, e5⟩ := L.2.2 n l g b l' h a e e2
  exact ⟨l, g, b, l', h, a, e, e2, e3, e4, e5⟩

theorem piece_sub {B : Side → Curve} {p : Piece} (hp : IsPiece K B p) : p.U ⊆ K := by
  obtain ⟨z, -, e⟩ := hp.1; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem some_iff (L : Lists γ K A r m d) (n : ℕ) : (d.out n).isSome ↔ (m n).isSome := by
  rw [← L.2.1]; simp [forget, RawChain.map]

/-- **Each component between the outer boundaries is the disk of exactly one loop of exactly one of the two forests.** -/
theorem disk_of_comp (L : Lists γ K A r m d) (G : Welding γ m E φ) (hi : r i = some (l, h, a)) (hU : IsComp (K \ (a 0).trace) U)
    {p : Piece} (hp : IsPiece K (A a) p) (hUp : U ⊆ p.U) : ∃! k, IsDisk d m E φ i U k := by
  obtain ⟨n, n1, n2, n3⟩ := L.1.2.2.1 i l h a hi p hp
  have n1' := (some_iff L n).1 n1
  obtain ⟨l₁, g, b, l₂, h', a', e1, e2, e3, e4, e5⟩ := L.at n n1'
  rw [n2, hi] at e2
  obtain ⟨rfl, rfl, rfl⟩ : l = l₂ ∧ h = h' ∧ a = a' := by simpa using e2
  have hF : Extended (d.piece n).F half (d.piece n).U := (e3.2 .left).1.1
  rw [← n3] at hUp
  obtain ⟨q, hq, eU⟩ := id hU
  have hqU : q ∈ U := eU ▸ mem_connectedComponentIn hq
  have hq' : q ∈ (d.piece n).U \ (a 0).trace := ⟨hUp hqU, hq.2⟩
  have hUV : U = connectedComponentIn ((d.piece n).U \ (a 0).trace) q :=
    S28C3.comp_sub (sdiff_subset_sdiff_left (piece_sub e3)) hU hqU fun x hx => ⟨hUp hx, by
      rw [eU] at hx; exact (connectedComponentIn_subset _ _ hx).2⟩
  obtain ⟨v1, v2⟩ := move hF e4 e5
  set z := InverseOn (d.piece n).F half q with hz
  obtain ⟨z1, z2⟩ := inv_mem hF hq'.1
  have hz' : z ∈ half \ (b 0).trace := ⟨z1, fun hn => hq'.2 (z2 ▸ (mem_read hF e4 e5 z1).1 hn)⟩
  have hGU : (d.piece n).F '' connectedComponentIn (half \ (b 0).trace) z = U := by rw [v2 z hz', z2, hUV]
  obtain ⟨k, ⟨k1, k2⟩, k3⟩ := G.once n l₁ g b e1 _ ⟨z, hz', rfl⟩
  have hsub : connectedComponentIn (half \ (b 0).trace) z ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
  refine ⟨k, ⟨k1, n, _, n1', n2, hsub, hGU, k2⟩, ?_⟩
  rintro k' ⟨j1, n', G', w1, w2, w3, w4, w5⟩
  refine k3 k' ⟨j1, ?_⟩
  obtain ⟨-, -, -, l₃, h₃, a₃, -, f2, f3, -, -⟩ := L.at n' w1
  have hF' : Extended (d.piece n').F half (d.piece n').U := (f3.2 .left).1.1
  rw [w2, hi] at f2
  obtain ⟨rfl, rfl, rfl⟩ : l = l₃ ∧ h = h₃ ∧ a = a₃ := by simpa using f2
  have hqn : q ∈ (d.piece n').U := by
    rw [← w4] at hqU
    obtain ⟨x, hx, rfl⟩ := hqU
    exact hF'.1.2.2.1.mapsTo (w3 hx)
  obtain rfl : n' = n := L.1.2.1 n' n ((some_iff L n').2 w1) n1 (w2.trans n2.symm) (S28C3.comp_meet f3.1 e3.1 hqn hq'.1)
  have : G' = connectedComponentIn (half \ (b 0).trace) z :=
    (hF.1.2.2.1.injOn.image_eq_image_iff w3 hsub).1 (w4.trans hGU.symm)
  rw [w5, this]

/-- **Each disk of the two forests is a component of the complement of the curve, between the outer boundaries.** `hw`: inside `K` the outer boundaries
are parts of the curve. -/
theorem comp_of_disk (L : Lists γ K A r m d) (G : Welding γ m E φ)
    (hw : ∀ i l h a, r i = some (l, h, a) → ∀ s, K ∩ (A a s).trace ⊆ (a 0).trace) (s : Side) (v : ℝ≥0) (hv : v ∈ Lev.jumps (E s).path) :
    ∃ i l h a U, r i = some (l, h, a) ∧ IsComp (K \ (a 0).trace) U ∧ (∃ p, IsPiece K (A a) p ∧ U ⊆ p.U) ∧ IsDisk d m E φ i U (s, v) := by
  obtain ⟨n, l₁, g, b, e1, G₁, T, t1, t2, -, t4⟩ := G.disks s v hv
  obtain ⟨l₂, g₂, b₂, l', h, a, e6, e2, e3, e4, e5⟩ := L.at n (by simp [e1])
  rw [e1] at e6
  obtain ⟨rfl, rfl, rfl⟩ : l₁ = l₂ ∧ g = g₂ ∧ b = b₂ := by simpa using e6
  have hF : Extended (d.piece n).F half (d.piece n).U := (e3.2 .left).1.1
  obtain ⟨z, hz, rfl⟩ := t1
  have hsub : connectedComponentIn (half \ (b 0).trace) z ⊆ half := (connectedComponentIn_subset _ _).trans sdiff_subset
  have hFz : (d.piece n).F z ∈ (d.piece n).U \ (a 0).trace :=
    ⟨hF.1.2.2.1.mapsTo hz.1, fun hn => hz.2 ((mem_read hF e4 e5 hz.1).2 hn)⟩
  have hK := piece_sub e3
  have e := (move hF e4 e5).2 z hz
  -- the component in `K` stays in the piece
  have hc : connectedComponentIn (K \ (a 0).trace) ((d.piece n).F z) = connectedComponentIn ((d.piece n).U \ (a 0).trace) ((d.piece n).F z) := by
    refine S28C3.comp_sub (sdiff_subset_sdiff_left hK) ⟨_, ⟨hK hFz.1, hFz.2⟩, rfl⟩ (mem_connectedComponentIn ⟨hK hFz.1, hFz.2⟩) fun x hx =>
      ⟨?_, (connectedComponentIn_subset _ _ hx).2⟩
    obtain ⟨q, -, eq⟩ := e3.1
    have h2 := hFz.1
    rw [eq] at h2 ⊢
    rw [connectedComponentIn_eq h2]
    have hs : K \ (a 0).trace ⊆ K \ ((A a .left).trace ∪ (A a .right).trace) := fun y hy =>
      ⟨hy.1, fun h3 => h3.elim (fun h3 => hy.2 (hw _ _ _ _ e2 _ ⟨hy.1, h3⟩)) fun h3 => hy.2 (hw _ _ _ _ e2 _ ⟨hy.1, h3⟩)⟩
    exact connectedComponentIn_mono _ hs hx
  refine ⟨d.idx n, l', h, a, connectedComponentIn (K \ (a 0).trace) ((d.piece n).F z), e2, ⟨_, ⟨hK hFz.1, hFz.2⟩, rfl⟩,
    ⟨d.piece n, e3, ?_⟩, hv, n, _, by simp [e1], rfl, hsub, by rw [e, hc], ?_⟩
  · rw [hc]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  · have hT := t2.1.2.2.1
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨T (pt x), hT.mapsTo ⟨x, hx, rfl⟩, (t4 x hx).symm⟩
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨-, ⟨x, hx, rfl⟩, rfl⟩ := hT.surjOn hy
      exact ⟨x, hx, t4 x hx⟩

/-! ## The two forests fill the middle -/

/-- **The forests `F` are the gluing data of the actual curves of `r`** between the outer boundaries `A`, inside `K`.
1. `F` is the only pair of forested lines whose gluing at equal natural times is the middle with its part of the curves.
2. There are a list `d` of the pieces of the middle and a gluing `φ` with: in every bead, each component of the complement of the curve which lies in a
   piece between the two outer boundaries is the disk of exactly one loop of exactly one of the two forests; and each disk is such a component. -/
structure Fills (γ : ℝ) (K : Region) (A : (Fin 1 → Curve) → Side → Curve) (r : RawChain (Dec W 1)) (F : (s : Side) → Forest γ s) : Prop where
  unique : ∀ G : (s : Side) → Forest γ s, IsWelded γ (middle γ K A r) G ↔ G = F
  disks : ∃ d φ, Lists γ K A r (middle γ K A r) d ∧ Welding γ (middle γ K A r) F φ ∧
    (∀ i l h c, r i = some (l, h, c) → ∀ U, IsComp (K \ (c 0).trace) U → (∃ p, IsPiece K (A c) p ∧ U ⊆ p.U) →
      ∃! k, IsDisk d (middle γ K A r) F φ i U k) ∧
    ∀ s, ∀ v ∈ Lev.jumps (F s).path, ∃ i l h c U, r i = some (l, h, c) ∧ IsComp (K \ (c 0).trace) U ∧ (∃ p, IsPiece K (A c) p ∧ U ⊆ p.U) ∧
      IsDisk d (middle γ K A r) F φ i U (s, v)

theorem fills_of (hm : ∃ m, IsMiddle γ K A r m) (hu : ∃! F, IsWelded γ (middle γ K A r) F)
    (hw : ∀ i l h a, r i = some (l, h, a) → ∀ s, K ∩ (A a s).trace ⊆ (a 0).trace) : Fills γ K A r (forestsOf γ (middle γ K A r)) := by
  obtain ⟨F, a, b⟩ := hu
  have e : forestsOf γ (middle γ K A r) = F := forestsOf_eq a b
  obtain ⟨d, L⟩ := middle_lists hm
  rw [e]
  obtain ⟨-, φ, G⟩ := id a
  exact ⟨fun G => ⟨fun h => b G h, fun h => h ▸ a⟩, d, φ, L, G, fun i l h c hi U hU ⟨p, hp, hUp⟩ => disk_of_comp L G hi hU hp hUp,
    fun s v hv => comp_of_disk L G hw s v hv⟩

end MoT.Items.Sup
