import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N72_8FinMirGeo
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N79_1RingUnique
import IGBlueprint.Lib.N79_1Standard
import IGBlueprint.Lib.N9_3_OneLaunch
import LQGMetric.Papers.DFGPS.L2_1Cont
import MoT.ForSurf

/-!
# DMS 1.14, reflection, part B: a map between glued spaces from maps of the coordinates (deterministic)

`Link`: a bijection `e` of the beads of two chains which keeps the order, a homeomorphism `β i` of the sphere for each bead, an exchange `σ` of the sides (or none)
and a homeomorphism `δ s v` for each disk, which fit the banks and the circles. Then the glued spaces are homeomorphic (`Link.homeo`): each coordinate is moved
by its homeomorphism. Used twice: for the mirror (`σ` exchanges the sides), and for two lists of the same chain of beads (`σ` is the identity).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For

variable {γ : ℝ} {r r' : RawChain HField} {F F' : Forests γ}

/-- The numbers of the beads. -/
abbrev Occ (r : RawChain HField) : Type := {i // (r i).isSome}

/-- A homeomorphism of the sphere which maps the open half-plane onto itself, and the closed one, and keeps `0`. -/
structure Half (β : Sph ≃ₜ Sph) : Prop where
  pole : β pole = pole
  pos : ∀ z : ℂ, 0 < z.im → ∃ w : ℂ, 0 < w.im ∧ β (pt z) = pt w
  nonneg : ∀ z : ℂ, 0 ≤ z.im → ∃ w : ℂ, 0 ≤ w.im ∧ β (pt z) = pt w

/-- Maps of the coordinates which fit. -/
structure Link (γ : ℝ) (r r' : RawChain HField) (F F' : Forests γ) (e : Occ r ≃ Occ r') (β : Occ r → Sph ≃ₜ Sph) (σ : Side → Side)
    (δ : Side → ℝ≥0 → Sph ≃ₜ Sph) : Prop where
  half : ∀ i, Half (β i) ∧ Half (β i).symm
  zero : ∀ i, β i (pt 0) = pt 0
  ord : ∀ i j, lab r i.1 < lab r j.1 ↔ lab r' (e i).1 < lab r' (e j).1
  bank : ∀ t y i, bankVec γ r' (σ t) y (e i).1 = β i (bankVec γ r t y i.1)
  invol : ∀ s, σ (σ s) = s
  opp : ∀ s, σ s.opp = (σ s).opp
  disk : ∀ s v, Half (δ s v) ∧ Half (δ s v).symm
  some : ∀ s, (F' (σ s)).isSome = (F s).isSome
  forest : ∀ s s' (G : Forest γ s) (G' : Forest γ s'), s' = σ s → F s = Option.some G → F' s' = Option.some G' →
    G'.path = G.path ∧ ∀ v u, G'.onCircle v u = δ s' v (G.onCircle v u)

variable {e : Occ r ≃ Occ r'} {β : Occ r → Sph ≃ₜ Sph} {σ : Side → Side} {δ : Side → ℝ≥0 → Sph ≃ₜ Sph}

theorem Link.symm (L : Link γ r r' F F' e β σ δ) : Link γ r' r F' F e.symm (fun i => (β (e.symm i)).symm) σ fun s v => (δ (σ s) v).symm where
  half i := (L.half _).symm
  zero i := by rw [Homeomorph.symm_apply_eq, L.zero]
  ord i j := by rw [L.ord, e.apply_symm_apply, e.apply_symm_apply]
  bank t y i := by
    have h := L.bank (σ t) y (e.symm i)
    rw [L.invol, e.apply_symm_apply] at h
    rw [h, Homeomorph.symm_apply_apply]
  invol := L.invol
  opp := L.opp
  disk s v := (L.disk _ _).symm
  some s := by have h := L.some (σ s); rw [L.invol] at h; exact h.symm
  forest s s' G G' hs h h' := by
    obtain ⟨h1, h2⟩ := L.forest s' s G' G (by rw [hs, L.invol]) h' h
    refine ⟨h1.symm, fun v u => ?_⟩
    rw [h2, show σ s' = s by rw [hs, L.invol], Homeomorph.symm_apply_apply]

/-- The map of the coordinates. -/
def mv (e : Occ r ≃ Occ r') (β : Occ r → Sph ≃ₜ Sph) (σ : Side → Side) (δ : Side → ℝ≥0 → Sph ≃ₜ Sph) (x : Pos) : Pos :=
  (x.1, fun j => if h : (r' j).isSome then β (e.symm ⟨j, h⟩) (x.2.1 (e.symm ⟨j, h⟩).1) else pt 0, fun s v => δ s v (x.2.2 (σ s) v))

theorem mv_cont : Continuous (mv e β σ δ) := by
  refine continuous_fst.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) (continuous_pi fun s => continuous_pi fun v => ?_))
  · by_cases h : (r' j).isSome
    · simp only [h, dite_true]
      exact (β _).continuous.comp ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
    · simp only [h]; exact continuous_const
  · exact (δ s v).continuous.comp ((continuous_apply v).comp ((continuous_apply (σ s)).comp (continuous_snd.comp continuous_snd)))

theorem pos_ext {x y : Pos} (h1 : x.1 = y.1) (h2 : ∀ j, x.2.1 j = y.2.1 j) (h3 : ∀ s v, x.2.2 s v = y.2.2 s v) : x = y :=
  Prod.ext h1 (Prod.ext (funext h2) (funext fun s => funext (h3 s)))

theorem mv_at (x : Pos) (i : Occ r) : (mv e β σ δ x).2.1 (e i).1 = β i (x.2.1 i.1) := by
  show (if h : (r' (e i).1).isSome then _ else _) = _
  rw [dite_eq_left (e i).2, Subtype.coe_eta, e.symm_apply_apply]

theorem mv_off (x : Pos) {j : ℕ} (h : ¬ (r' j).isSome) : (mv e β σ δ x).2.1 j = pt 0 := dite_eq_right h

/-- A coordinate vector on the beads. -/
theorem mv_vec {x : Pos} {c : ℕ → Sph} (h : ∀ i : Occ r, β i (x.2.1 i.1) = c (e i).1) (h' : ∀ j, ¬ (r' j).isSome → c j = pt 0) (j : ℕ) :
    (mv e β σ δ x).2.1 j = c j := by
  by_cases hj : (r' j).isSome
  · obtain ⟨i, hi⟩ := e.surjective ⟨j, hj⟩
    have h1 := (mv_at (e := e) (β := β) (σ := σ) (δ := δ) x i).trans (h i)
    rwa [hi] at h1
  · rw [mv_off x hj, h' j hj]

section
variable (L : Link γ r r' F F' e β σ δ)
include L

theorem Link.flat (s : Side) (v : ℝ≥0) : δ s v pole = pole := (L.disk s v).1.pole

theorem Link.origin : mv e β σ δ origin = origin :=
  pos_ext rfl (mv_vec (fun i => L.zero i) fun _ _ => rfl) fun s v => L.flat s v

theorem Link.beadPt (i : Occ r) (w : Sph) : mv e β σ δ (beadPt r i.1 w) = beadPt r' (e i).1 (β i w) := by
  refine pos_ext rfl (mv_vec (fun j => ?_) fun j hj => ?_) fun s v => L.flat s v
  · show β j (if j.1 = i.1 then w else if (r j.1).isSome ∧ lab r j.1 < lab r i.1 then pole else pt 0) =
      if (e j).1 = (e i).1 then β i w else if (r' (e j).1).isSome ∧ lab r' (e j).1 < lab r' (e i).1 then pole else pt 0
    by_cases h : j = i
    · subst h; simp only [ite_true]
    · rw [ite_eq_right fun h' => h (Subtype.ext h'), ite_eq_right fun h' => h (e.injective (Subtype.ext h'))]
      simp only [j.2, (e j).2, true_and, L.ord j i]
      split_ifs
      · exact (L.half j).1.pole
      · exact L.zero j
  · show (if j = (e i).1 then _ else if (r' j).isSome ∧ _ then _ else _) = pt 0
    rw [ite_eq_right fun h => hj (by rw [h]; exact (e i).2), ite_eq_right fun h => hj h.1]

theorem Link.cutPt {S : Set ℕ} (hS : IsPrefix r S) :
    ∃ S', IsPrefix r' S' ∧ mv e β σ δ (cutPt r S) = cutPt r' S' := by
  obtain ⟨S', hm⟩ : ∃ S' : Set ℕ, ∀ j, j ∈ S' ↔ ∃ h : (r' j).isSome, (e.symm ⟨j, h⟩).1 ∈ S := ⟨{j | _}, fun j => Iff.rfl⟩
  have hS' : ∀ i : Occ r, (r' (e i).1).isSome ∧ (e i).1 ∈ S' ↔ (r i.1).isSome ∧ i.1 ∈ S := fun i => by
    rw [hm]
    constructor
    · rintro ⟨-, h, h'⟩; rw [Subtype.coe_eta, e.symm_apply_apply] at h'; exact ⟨i.2, h'⟩
    · rintro ⟨-, h⟩; exact ⟨(e i).2, (e i).2, by rw [Subtype.coe_eta, e.symm_apply_apply]; exact h⟩
  refine ⟨S', ⟨fun i j hi hj => ?_, ?_⟩, ?_⟩
  · rw [hm, hm]
    rintro ⟨h, h1⟩ h2
    refine ⟨hj, hS.1 _ _ (e.symm ⟨i, hi⟩).2 (e.symm ⟨j, hj⟩).2 h1 ?_⟩
    rw [L.ord, e.apply_symm_apply, e.apply_symm_apply]; exact h2
  · obtain ⟨i, hi, h⟩ := hS.2
    refine ⟨(e ⟨i, hi⟩).1, (e ⟨i, hi⟩).2, ?_⟩
    rw [hm]
    rintro ⟨h1, h2⟩
    rw [Subtype.coe_eta, e.symm_apply_apply] at h2
    exact h h2
  · refine pos_ext rfl (mv_vec (fun i => ?_) fun j hj => ite_eq_right fun h => hj h.1) fun s v => L.flat s v
    show β i (if (r i.1).isSome ∧ i.1 ∈ S then pole else pt 0) = if (r' (e i).1).isSome ∧ (e i).1 ∈ S' then pole else pt 0
    simp only [hS' i]
    split_ifs
    · exact (L.half i).1.pole
    · exact L.zero i

omit L in
theorem bankVec_off (r : RawChain HField) (t : Side) (y : ℝ) {j : ℕ} (h : ¬ (r j).isSome) : bankVec γ r t y j = pt 0 := ite_eq_right h

omit L in
theorem none_iff (e : Occ r ≃ Occ r') : (∀ j, r j = none) ↔ ∀ j, r' j = none := by
  have key : ∀ {r r' : RawChain HField} (_ : Occ r ≃ Occ r'), (∀ j, r j = none) → ∀ j, r' j = none := fun {r r'} e h j => by
    by_contra hj
    have h1 := (e.symm ⟨j, Option.isSome_iff_ne_none.2 hj⟩).2
    rw [h] at h1; exact absurd h1 (by simp)
  exact ⟨key e, key e.symm⟩

/-- A point over the place `y` of a bank. -/
theorem Link.over (s : Side) (y : ℝ) (g g' : ℝ≥0 → Sph) (hg : ∀ v, g' v = δ (σ s) v (g v)) :
    mv e β σ δ ((onBank γ r s.opp y).1, (onBank γ r s.opp y).2, Function.update (fun _ _ => pole) s g) =
      ((onBank γ r' (σ s).opp y).1, (onBank γ r' (σ s).opp y).2, Function.update (fun _ _ => pole) (σ s) g') := by
  refine pos_ext ?_ (mv_vec (fun i => ?_) fun j hj => ?_) fun s' v => ?_
  · show (onBank γ r s.opp y).1 = (onBank γ r' (σ s).opp y).1
    unfold onBank; simp only [none_iff e]; split_ifs <;> rfl
  · have h1 : ¬ ∀ j, r j = none := fun h => absurd i.2 (by simp [h])
    have h2 : ¬ ∀ j, r' j = none := fun h => h1 ((none_iff e).2 h)
    show β i ((onBank γ r s.opp y).2 i.1) = (onBank γ r' (σ s).opp y).2 (e i).1
    unfold onBank
    rw [ite_eq_right h1, ite_eq_right h2, ← L.opp]
    exact (L.bank s.opp y i).symm
  · show (onBank γ r' (σ s).opp y).2 j = pt 0
    unfold onBank; split_ifs
    · rfl
    · exact bankVec_off r' _ y hj
  · show δ s' v (Function.update (fun _ _ => pole) s g (σ s') v) = Function.update (fun _ _ => pole) (σ s) g' s' v
    by_cases h : s' = σ s
    · subst h; rw [L.invol, Function.update_self, Function.update_self, hg]
    · rw [Function.update_of_ne h, Function.update_of_ne fun h' => h (by rw [← h', L.invol])]
      exact L.flat s' v

theorem Link.contourPt {s : Side} {G : Forest γ s} {G' : Forest γ (σ s)} (h : F s = Option.some G) (h' : F' (σ s) = Option.some G') (t : ℝ≥0) :
    mv e β σ δ (contourPt γ r G t) = contourPt γ r' G' t := by
  obtain ⟨h1, h2⟩ := L.forest s _ G G' rfl h h'
  have h3 := L.over s (Lev.lineCoord G.path t) (G.vec t) (G'.vec t) fun v => by
    show G'.onCircle v _ = _
    rw [h2, h1]; rfl
  unfold For.contourPt
  rw [h1]; exact h3

theorem Link.diskPt {s : Side} {G : Forest γ s} {G' : Forest γ (σ s)} (h : F s = Option.some G) (h' : F' (σ s) = Option.some G') (v : ℝ≥0) (w : Sph) :
    mv e β σ δ (diskPt γ r G v w) = diskPt γ r' G' v (δ (σ s) v w) := by
  obtain ⟨h1, h2⟩ := L.forest s _ G G' rfl h h'
  have h3 := L.over s (Lev.lineCoord G.path v) (Function.update (G.vec v) v w) (Function.update (G'.vec v) v (δ (σ s) v w)) fun u => by
    by_cases hu : u = v
    · subst hu; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hu, Function.update_of_ne hu]
      show G'.onCircle u _ = _
      rw [h2, h1]; rfl
  unfold For.diskPt
  rw [h1]; exact h3

theorem Link.exists_forest {s : Side} {G : Forest γ s} (h : F s = Option.some G) : ∃ G' : Forest γ (σ s), F' (σ s) = Option.some G' :=
  Option.isSome_iff_exists.1 (by rw [L.some, h]; rfl)

/-- Points of the glued space go to points of the glued space. -/
theorem Link.maps {x : Pos} (hx : x ∈ pts γ r F) : mv e β σ δ x ∈ pts γ r' F' := by
  rcases hx with rfl | ((⟨i, z, hi, hz, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨s, G, t, hG, rfl⟩) | ⟨s, G, v, z, hG, hv, hz, rfl⟩
  · exact .inl L.origin
  · obtain ⟨w, hw, e1⟩ := (L.half ⟨i, hi⟩).1.nonneg z hz
    exact .inr (.inl (.inl (.inl ⟨_, w, (e ⟨i, hi⟩).2, hw, by rw [L.beadPt ⟨i, hi⟩, e1]⟩)))
  · obtain ⟨S', h1, h2⟩ := L.cutPt hS
    exact .inr (.inl (.inl (.inr ⟨S', h1, h2⟩)))
  · obtain ⟨G', hG'⟩ := L.exists_forest hG
    exact .inr (.inl (.inr ⟨_, G', t, hG', L.contourPt hG hG' t⟩))
  · obtain ⟨G', hG'⟩ := L.exists_forest hG
    obtain ⟨w, hw, e1⟩ := (L.disk (σ s) v).1.pos z hz
    refine .inr (.inr ⟨_, G', v, w, hG', ?_, hw, by rw [L.diskPt hG hG', e1]⟩)
    rw [(L.forest s _ G G' rfl hG hG').1]; exact hv

omit L in
/-- Off the beads the coordinates of a point of the glued space are `0`. -/
theorem pts_off {x : Pos} (hx : x ∈ pts γ r F) {j : ℕ} (hj : ¬ (r j).isSome) : x.2.1 j = pt 0 := by
  have hb : ∀ (t : Side) (y : ℝ), (onBank γ r t y).2 j = pt 0 := fun t y => by
    unfold onBank; split_ifs
    · rfl
    · exact bankVec_off r _ y hj
  rcases hx with rfl | ((⟨i, z, hi, -, rfl⟩ | ⟨S, -, rfl⟩) | ⟨s, G, t, -, rfl⟩) | ⟨s, G, v, z, -, -, -, rfl⟩
  · rfl
  · show (if j = i then _ else if (r j).isSome ∧ _ then _ else _) = pt 0
    rw [ite_eq_right fun h => hj (by rw [h]; exact hi), ite_eq_right fun h => hj h.1]
  · exact ite_eq_right fun h => hj h.1
  · exact hb _ _
  · exact hb _ _

theorem Link.back {x : Pos} (hx : x ∈ pts γ r F) :
    mv e.symm (fun i => (β (e.symm i)).symm) σ (fun s v => (δ (σ s) v).symm) (mv e β σ δ x) = x := by
  refine pos_ext rfl (mv_vec (fun i => ?_) fun j hj => pts_off hx hj) fun s v => ?_
  · obtain ⟨i, rfl⟩ := e.surjective i
    rw [mv_at, e.symm_apply_apply, Homeomorph.symm_apply_apply]
  · show (δ (σ s) v).symm (δ (σ s) v (x.2.2 (σ (σ s)) v)) = _
    rw [Homeomorph.symm_apply_apply, L.invol]

/-- **The glued spaces are homeomorphic**, and each coordinate is moved by its homeomorphism. -/
theorem Link.homeo : ∃ Φ : pts γ r F ≃ₜ pts γ r' F', ∀ x, (Φ x).1 = mv e β σ δ x.1 := by
  have h1 := fun x : pts γ r F => L.back x.2
  have h2 := fun x : pts γ r' F' => L.symm.back x.2
  have e1 : (fun i : Occ r => ((β (e.symm (e.symm.symm i))).symm.symm : Sph ≃ₜ Sph)) = β := funext fun i => by
    rw [Equiv.symm_symm, e.symm_apply_apply]; rfl
  have e2 : (fun s v => ((δ (σ (σ s)) v).symm.symm : Sph ≃ₜ Sph)) = δ := funext fun s => funext fun v => by rw [L.invol]; rfl
  rw [e1, e2] at h2
  exact ⟨{ toFun := fun x => ⟨_, L.maps x.2⟩
           invFun := fun x => ⟨_, L.symm.maps x.2⟩
           left_inv := fun x => Subtype.ext (h1 x)
           right_inv := fun x => Subtype.ext (h2 x)
           continuous_toFun := (mv_cont.comp continuous_subtype_val).subtype_mk _
           continuous_invFun := (mv_cont.comp continuous_subtype_val).subtype_mk _ }, fun _ => rfl⟩

end

end MoT.S14LR
