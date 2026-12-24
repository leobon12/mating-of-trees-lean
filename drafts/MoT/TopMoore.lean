import MoT.TopStatements
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Logic.Relation

/-!
# Proof map of Proposition 1.1 (Moore): nodes M1 to M11 (all open)

The whole proof runs in the class `SphereLike` of spaces which have Janiszewski's property. The sphere
and Moore's quotient are both in it (M1, M2), and any two members are homeomorphic (M10): refine tilings
by crosscuts in one space, copy every crosscut to the other, alternate, and pass to the limit.
Proofs in words: `docs/reading/section-01-lean.md`.
-/

open Set Function Topology

namespace MoT.Top.Moore

section Words

variable {X : Type*} [TopologicalSpace X]

/-- `a` and `b` lie in one component of the complement of `A`. -/
def Off (A : Set X) (a b : X) : Prop := b ∈ connectedComponentIn Aᶜ a

/-- `A` is an arc from `p` to `q`. -/
def IsArc (A : Set X) (p q : X) : Prop :=
  ∃ γ : unitInterval → X, Continuous γ ∧ Injective γ ∧ γ 0 = p ∧ γ 1 = q ∧ range γ = A

/-- `J` is a simple closed curve. -/
def IsSCC (J : Set X) : Prop := ∃ e : Circle → X, Continuous e ∧ Injective e ∧ range e = J

/-- `W` is a face: a connected open set whose frontier is a simple closed curve. -/
def IsFace (W : Set X) : Prop := IsOpen W ∧ IsConnected W ∧ IsSCC (frontier W)

/-- `c` is a crosscut of `W` from `p` to `q`. -/
def IsCrosscut (W c : Set X) (p q : X) : Prop :=
  p ≠ q ∧ IsArc c p q ∧ p ∈ frontier W ∧ q ∈ frontier W ∧ c \ {p, q} ⊆ W

/-- The spaces in which the proof runs. -/
structure SphereLike (X : Type*) [TopologicalSpace X] : Prop where
  compact : CompactSpace X
  metrizable : TopologicalSpace.MetrizableSpace X
  connected : ConnectedSpace X
  locPath : LocallyPathConnectedSpace X
  nontrivial : Nontrivial X
  /-- no point cuts the space -/
  noCut : ∀ x : X, IsPreconnected ({x}ᶜ : Set X)
  /-- Janiszewski's property -/
  jan : ∀ A B : Set X, IsClosed A → IsClosed B → IsPreconnected (A ∩ B) →
    ∀ a b, Off A a b → Off B a b → Off (A ∪ B) a b
  /-- simple closed curves separate -/
  sep : ∀ J : Set X, IsSCC J → ¬ IsPreconnected Jᶜ

/-- A finite tiling by faces. -/
structure Tiling (X : Type*) [TopologicalSpace X] where
  faces : Set (Set X)
  finite : faces.Finite
  face : ∀ W ∈ faces, IsFace W
  disj : faces.PairwiseDisjoint id
  cover : ⋃ W ∈ faces, closure W = univ
  two : faces.Nontrivial

/-- The graph of a tiling. -/
def Tiling.graph (𝒯 : Tiling X) : Set X := ⋃ W ∈ 𝒯.faces, frontier W

/-- One face is cut in two by a crosscut. -/
def Step (𝒯 𝒯' : Tiling X) : Prop := ∃ W ∈ 𝒯.faces, ∃ c p q U₁ U₂, IsCrosscut W c p q ∧
  U₁ ≠ U₂ ∧ W \ c = U₁ ∪ U₂ ∧ 𝒯'.faces = 𝒯.faces \ {W} ∪ {U₁, U₂}

/-- The arc `c` meets `Γ` in finitely many pieces. -/
def Tame (Γ c : Set X) : Prop := ∃ γ : unitInterval → X, Continuous γ ∧ Injective γ ∧ range γ = c ∧
  ∃ S : Finset unitInterval, ∀ s t, s < t → (∀ u ∈ S, u ∉ Ioo s t) →
    γ '' Ioo s t ⊆ Γ ∨ Disjoint (γ '' Ioo s t) Γ

end Words

/-- Corresponding tilings of two spaces, with a homeomorphism `g` of the graphs. -/
structure Match {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (𝒯 : Tiling X)
    (𝒮 : Tiling Y) where
  σ : Set X → Set Y
  bij : BijOn σ 𝒯.faces 𝒮.faces
  g : X → Y
  cont : ContinuousOn g 𝒯.graph
  inj : InjOn g 𝒯.graph
  bdry : ∀ W ∈ 𝒯.faces, g '' frontier W = frontier (σ W)

/-! ## The two members -/

/-- **M2** (unicoherence of the sphere): if two closed connected sets have a disconnected intersection,
their union separates. (The complement of the union may be empty: then this says that the sphere is not
such a union.) -/
theorem union_separates {A B : Set S2} (hA : IsClosed A) (hB : IsClosed B) (hAc : IsConnected A)
    (hBc : IsConnected B) (hAB : ¬ IsPreconnected (A ∩ B)) : ¬ IsPreconnected (A ∪ B)ᶜ := by
  sorry

/-- **M1.** Moore's quotient is sphere-like (uses M2 for the clause `sep`). -/
theorem sphereLike_quotient (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (hcompl : ∀ a, IsConnected {b | r a b}ᶜ) :
    SphereLike (Quotient r) := by
  sorry

/-! ## Plane topology in a sphere-like space -/

section Topology

variable {X : Type*} [TopologicalSpace X]

/-- **M3.** In a Hausdorff space every path between different points contains an arc between them. -/
theorem exists_arc_of_path [T2Space X] {x y : X} (hxy : x ≠ y) (γ : Path x y) :
    ∃ A, IsArc A x y ∧ A ⊆ range γ := by
  sorry

/-- **M4a.** Arcs do not separate. -/
theorem SphereLike.arc_off (h : SphereLike X) {A : Set X} {p q a b : X} (hA : IsArc A p q)
    (ha : a ∉ A) (hb : b ∉ A) : Off A a b := by
  sorry

/-- **M4b.** Near a point of its frontier a face is connected inside any given neighbourhood. -/
theorem SphereLike.local_access (h : SphereLike X) {W O : Set X} (hW : IsFace W) {x : X}
    (hx : x ∈ frontier W) (hO : O ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x, ∀ y ∈ N ∩ W, ∀ z ∈ N ∩ W, z ∈ connectedComponentIn (O ∩ W) y := by
  sorry

/-- **M4c.** Jordan's theorem: two faces, each with the whole curve as frontier. -/
theorem SphereLike.jordan (h : SphereLike X) {J : Set X} (hJ : IsSCC J) :
    ∃ U V, IsFace U ∧ IsFace V ∧ frontier U = J ∧ frontier V = J ∧ Disjoint U V ∧ Jᶜ = U ∪ V := by
  sorry

/-- **M4d.** Two frontier points of a face are joined by a crosscut. -/
theorem SphereLike.exists_crosscut (h : SphereLike X) {W : Set X} (hW : IsFace W) {p q : X}
    (hp : p ∈ frontier W) (hq : q ∈ frontier W) (hpq : p ≠ q) : ∃ c, IsCrosscut W c p q := by
  sorry

/-- **M4e.** A crosscut cuts a face into exactly two faces, bounded by the crosscut and the two arcs of
the frontier. -/
theorem SphereLike.theta (h : SphereLike X) {W c : Set X} {p q : X} (hW : IsFace W)
    (hc : IsCrosscut W c p q) : ∃ U₁ U₂ J₁ J₂, IsFace U₁ ∧ IsFace U₂ ∧ Disjoint U₁ U₂ ∧
      W \ c = U₁ ∪ U₂ ∧ IsArc J₁ p q ∧ IsArc J₂ p q ∧ J₁ ∪ J₂ = frontier W ∧ J₁ ∩ J₂ = {p, q} ∧
      frontier U₁ = J₁ ∪ c ∧ frontier U₂ = J₂ ∪ c := by
  sorry

/-- **M6.** General position: arcs in connected open sets can be taken tame for a given tiling. -/
theorem SphereLike.exists_tame_arc (h : SphereLike X) (𝒯 : Tiling X) {O : Set X} (hO : IsOpen O)
    (hOc : IsConnected O) {p q : X} (hp : p ∈ O) (hq : q ∈ O) (hpq : p ≠ q) :
    ∃ c, IsArc c p q ∧ c ⊆ O ∧ Tame 𝒯.graph c := by
  sorry

/-- **M7.** After finitely many steps the graph contains a given tame crosscut of a face of an earlier
tiling. -/
theorem SphereLike.absorb (h : SphereLike X) (𝒯 : Tiling X) {W c : Set X} {p q : X}
    (hc : IsCrosscut W c p q) (hW : frontier W ⊆ 𝒯.graph) (ht : Tame 𝒯.graph c) :
    ∃ 𝒯', Relation.ReflTransGen Step 𝒯 𝒯' ∧ c ⊆ 𝒯'.graph := by
  sorry

/-- **M7'.** There is a tiling. -/
theorem SphereLike.exists_tiling (h : SphereLike X) : ∃ 𝒯 : Tiling X, 𝒯.faces.ncard = 2 := by
  sorry

end Topology

section Mesh

variable {X : Type*} [MetricSpace X]

/-- **M5.** Two small connected subsets of a closed face, not too near to each other, lie on different
sides of a crosscut, which can be taken tame for a given finer tiling. -/
theorem SphereLike.separate (h : SphereLike X) {W : Set X} (hW : IsFace W) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ η > 0, ∀ (𝒯 : Tiling X) (A B : Set X), frontier W ⊆ 𝒯.graph →
      IsClosed A → IsClosed B → IsConnected A → IsConnected B → A ⊆ closure W → B ⊆ closure W →
      Metric.diam A ≤ η → Metric.diam B ≤ η → (∀ a ∈ A, ∀ b ∈ B, ρ ≤ dist a b) →
      ∃ c p q, IsCrosscut W c p q ∧ Tame 𝒯.graph c ∧
        ∀ D ⊆ W \ c, IsConnected D → ¬ ((closure D ∩ A).Nonempty ∧ (closure D ∩ B).Nonempty) := by
  sorry

/-- **M8.** Every tiling has a refinement with small faces. -/
theorem SphereLike.exists_small (h : SphereLike X) (𝒯 : Tiling X) {ε : ℝ} (hε : 0 < ε) :
    ∃ 𝒯', Relation.ReflTransGen Step 𝒯 𝒯' ∧ ∀ W ∈ 𝒯'.faces, Metric.diam W < ε := by
  sorry

end Mesh

/-! ## Two spaces -/

section Two

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **M9.** A step in `X` is copied in `Y`. -/
theorem SphereLike.copy (hX : SphereLike X) (hY : SphereLike Y) {𝒯 𝒯' : Tiling X} {𝒮 : Tiling Y}
    (m : Match 𝒯 𝒮) (hs : Step 𝒯 𝒯') : ∃ (𝒮' : Tiling Y) (m' : Match 𝒯' 𝒮'), Step 𝒮 𝒮' ∧
      EqOn m'.g m.g 𝒯.graph ∧ ∀ W ∈ 𝒯.faces, ∀ W' ∈ 𝒯'.faces, W' ⊆ W → m'.σ W' ⊆ m.σ W := by
  sorry

/-- **M9'.** Tilings with two faces correspond to each other. -/
theorem SphereLike.match_two (hX : SphereLike X) (hY : SphereLike Y) (𝒯 : Tiling X) (𝒮 : Tiling Y)
    (h₁ : 𝒯.faces.ncard = 2) (h₂ : 𝒮.faces.ncard = 2) : Nonempty (Match 𝒯 𝒮) := by
  sorry

/-- **M10.** Any two sphere-like spaces are homeomorphic. -/
theorem SphereLike.homeomorph (hX : SphereLike X) (hY : SphereLike Y) : Nonempty (X ≃ₜ Y) := by
  sorry

end Two

/-- **M11.** Necessity: if the quotient is a sphere, no class separates. -/
theorem compl_connected_of_sphere (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) (h : IsTopSphere (Quotient r)) (a : S2) :
    IsConnected {b | r a b}ᶜ := by
  sorry

/-- The complement of a point of the sphere is connected (part of M1: it makes the equality relation an
example, so that `S2` is sphere-like). -/
theorem isConnected_compl_point (a : S2) : IsConnected ({a}ᶜ : Set S2) := by
  sorry

/-- **The nodes fit:** 1.1 follows from M1, M10, M11 and the last remark. -/
theorem prop_1_1_of_nodes (r : Setoid S2) (hclosed : IsClosed {p : S2 × S2 | r p.1 p.2})
    (hconn : ∀ a, IsConnected {b | r a b}) :
    IsTopSphere (Quotient r) ↔ ∀ a, IsConnected {b | r a b}ᶜ := by
  refine ⟨fun h a => compl_connected_of_sphere r hclosed hconn h a, fun h => ?_⟩
  have hs : ∀ a : S2, {b | (⊥ : Setoid S2) a b} = {a} := fun a => by
    ext b; exact ⟨fun h => (Eq.symm h : b = a), fun h => (Eq.symm h : a = b)⟩
  have h₀ : SphereLike (Quotient (⊥ : Setoid S2)) := sphereLike_quotient ⊥ isClosed_diagonal
    (fun a => hs a ▸ isConnected_singleton) (fun a => hs a ▸ isConnected_compl_point a)
  let e : S2 ≃ Quotient (⊥ : Setoid S2) :=
    Equiv.ofBijective (Quotient.mk _) ⟨fun a b h => Quotient.exact h, Quotient.mk_surjective⟩
  have he : IsInducing e := ⟨by
    refine le_antisymm (continuous_quotient_mk').le_induced fun U hU => ?_
    refine ⟨Quotient.mk _ '' U, ?_, e.injective.preimage_image U⟩
    change IsOpen (Quotient.mk _ ⁻¹' (Quotient.mk _ '' U))
    exact (e.injective.preimage_image U).symm ▸ hU⟩
  obtain ⟨f⟩ := (sphereLike_quotient r hclosed hconn h).homeomorph h₀
  exact ⟨f.trans (e.toHomeomorphOfIsInducing he).symm⟩

end MoT.Top.Moore
