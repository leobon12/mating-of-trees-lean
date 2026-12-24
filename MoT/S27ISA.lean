import MoT.S27ISDef
import MoT.S27O3S
import MoT.S27OAF

/-!
# S27IS, part A: a realization between two typical forested lines is the identity (deterministic)

`iso_of`: the map of `S27OA.iso_of_same` for a GIVEN homeomorphism. `Iso.time`: the times of the disks are kept (the argument of `S27OA.record_eq`).
`rigid`: so contour points at jump times are fixed, by density the contour is, hence the circles, and an affine map which fixes the real line is the
identity: every realization is the identity in the coordinates of `Pos`. There is no symmetry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27IS

open MoT.Lev MoT.For MoT.S27F6 MoT.S27OA

variable {γ p : ℝ} {s : Side} {F F' : Forest γ s} {φ φ' : Pos → Pos} {E : ℝ≥0 → ℝ≥0} {Θ : Looptree F.path ≃ₜ Looptree F'.path}

theorem iso_of {Φ : pts γ bare (only s F) ≃ₜ pts γ bare (only s F')} {e : Name γ bare (only s F) ≃ Name γ bare (only s F')}
    (h : Realizes γ (glued γ bare (only s F)) (glued γ bare (only s F')) Φ e) :
    ∃ φ φ' E, Iso F F' φ φ' E ∧ (∀ x, (Φ x : Pos) = φ x.1) ∧ ∀ v (hv : v ∈ jumps F.path) (hv' : E v ∈ jumps F'.path),
      e (S27O3.ix F ⟨v, hv⟩) = S27O3.ix F' ⟨E v, hv'⟩ := by
  obtain ⟨hm, hc⟩ := h
  choose T hT using fun v => (S27O3.ix_bij F').2 (e (S27O3.ix F v))
  let φ : Pos → Pos := fun p => if h : p ∈ filled F then Φ ⟨p, h⟩ else p
  let φ' : Pos → Pos := fun p => if h : p ∈ filled F' then Φ.symm ⟨p, h⟩ else p
  let E : ℝ≥0 → ℝ≥0 := fun v => if h : v ∈ jumps F.path then (T ⟨v, h⟩).1 else v
  have e1 : ∀ p (h : p ∈ filled F), φ p = Φ ⟨p, h⟩ := fun p h => dite_eq_left h
  have e2 : ∀ p (h : p ∈ filled F'), φ' p = Φ.symm ⟨p, h⟩ := fun p h => dite_eq_left h
  have e3 : ∀ v (h : v ∈ jumps F.path), E v = (T ⟨v, h⟩).1 := fun v h => dite_eq_left h
  refine ⟨φ, φ', E, ?_, fun x => (e1 x.1 x.2).symm, fun v hv hv' => ?_⟩
  swap
  · rw [← hT]; exact congrArg _ (Subtype.ext (e3 v hv).symm)
  constructor
  · intro p hp; rw [e1 p hp]; exact (Φ _).2
  · intro p hp; rw [e2 p hp]; exact (Φ.symm _).2
  · intro p hp; rw [e1 p hp, e2 _ (Φ _).2]; exact congrArg Subtype.val (Φ.symm_apply_apply ⟨p, hp⟩)
  · intro p hp; rw [e2 p hp, e1 _ (Φ.symm _).2]; exact congrArg Subtype.val (Φ.apply_symm_apply ⟨p, hp⟩)
  · exact continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp Φ.continuous).congr fun p => (e1 p.1 p.2).symm)
  · exact continuousOn_iff_continuous_domRestrict.2 ((continuous_subtype_val.comp Φ.symm.continuous).congr fun p => (e2 p.1 p.2).symm)
  · rw [e1 origin (mem_insert _ _)]
    exact congrArg Subtype.val hm
  · refine ⟨fun v hv => ?_, fun v hv v' hv' he => ?_, fun v' hv' => ?_⟩
    · rw [e3 v hv]; exact (T ⟨v, hv⟩).2
    · rw [e3 v hv, e3 v' hv'] at he
      have h1 : e (S27O3.ix F ⟨v, hv⟩) = e (S27O3.ix F ⟨v', hv'⟩) := by rw [← hT, ← hT, Subtype.ext he]
      exact congrArg Subtype.val ((S27O3.ix_bij F).1 (e.injective h1))
    · obtain ⟨v, hv⟩ := (S27O3.ix_bij F).2 (e.symm (S27O3.ix F' ⟨v', hv'⟩))
      refine ⟨v.1, v.2, ?_⟩
      rw [e3 v.1 v.2]
      have h1 : S27O3.ix F' (T v) = S27O3.ix F' ⟨v', hv'⟩ := by rw [hT, hv]; exact e.apply_symm_apply _
      exact congrArg Subtype.val ((S27O3.ix_bij F').1 h1)
  · intro v hv
    obtain ⟨ψ, h1, h2, h3⟩ := hc (S27O3.ix F ⟨v, hv⟩)
    refine ⟨ψ, h1, ?_, fun z hz => ?_⟩
    · rw [e3 v hv]
      exact (S27O3.ix_field F ⟨v, hv⟩).symm.trans (h2.trans ((congrArg (fun j => chg γ hWin ψ ((glued γ bare (only s F')).field j)) (hT ⟨v, hv⟩).symm).trans
        (congrArg (chg γ hWin ψ) (S27O3.ix_field F' (T ⟨v, hv⟩)))))
    · rw [e3 v hv, e1 _ (S27O3.disk_mem F hv hz)]
      have h4 := (h3 z hz).trans (congrArg (fun j => (glued γ bare (only s F')).chart j (ψ z)) (hT ⟨v, hv⟩).symm)
      have h5 := (congrArg Φ (S27O3.ix_chart F ⟨v, hv⟩ hz)).symm.trans (h4.trans (S27O3.ix_chart F' _ (h1.2.mapsTo hz)))
      exact congrArg Subtype.val h5

/-- **The times of the disks are kept.** -/
theorem Iso.time (I : Iso F F' φ φ' E) (H : Reg F) (H' : Reg F') (hS : Stack F.path) (hC : Clocked p F.path) (hC' : Clocked p F'.path)
    (P : Pre F.path F'.path Θ E)
    (hΘ : ∀ t t', Θ (Lev.contour F.path t) = Lev.contour F'.path t' ↔ φ (contourPt γ bare F t) = contourPt γ bare F' t') :
    ∀ r ∈ jumps F.path, E r = r := by
  have hd : ∀ v ∈ jumps F.path, F.disk v = F'.disk (E v) := fun v hv => by
    obtain ⟨a, b, ha, h1, -⟩ := I.affine H H' P hΘ hv
    rw [← RDisk.mk_rep (F.disk v), ← RDisk.mk_rep (F'.disk (E v))]
    exact (Quot.sound ⟨a, b, ha, h1⟩ : RDisk.mk γ (F'.disk (E v)).rep = RDisk.mk γ (F.disk v).rep).symm
  have hj : ∀ v ∈ jumps F.path, jump F.path v = jump F'.path (E v) := fun v hv => by
    have h1 := (H.disk v hv).mass
    have h2 := (H'.disk _ (I.bij.mapsTo hv)).mass
    rw [← hd v hv, h1] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (H.path.up v) (H'.path.up _)).1 h2
  have M : Match F.path F'.path Θ E := { P with
    dir := fun v hv u u' h0 h1 h2 w hw w' hw' e e' => by
      obtain ⟨a, b, ha, -, h3⟩ := I.affine H H' P hΘ hv
      have hv' := I.bij.mapsTo hv
      have key : ∀ {u w : ℝ}, u ∈ Icc 0 (jump F.path v) → w ∈ Icc 0 (jump F'.path (E v)) → Θ (circlePt F.path v u) = circlePt F'.path (E v) w →
          atInfinity (affChart a b) (bp (rootLen γ (F.disk v).rep) (s.select (jump F.path v - u) u)) =
            bp (rootLen γ (F.disk v).rep) (s.select (jump F.path v - w) w) := fun {u w} hu hw e => by
        have k := (hΘ _ _).1 e
        rw [← diskPt_circle H hv hu, ← diskPt_circle H' hv' hw, h3 _ (onCircle_closure H hv hu)] at k
        have k2 := diskPt_inj k
        unfold Forest.onCircle at k2
        rwa [ite_eq_left hv, ite_eq_left hv', bdryPt_eq, bdryPt_eq, ← hd v hv, ← hj v hv] at k2
      have hw2 := hw
      have hw2' := hw'
      rw [← hj v hv] at hw2 hw2'
      exact dir_of (H.disk v hv) ha s h0 h1 h2 hw2 hw2' (key ⟨h0.le, (h1.trans h2).le⟩ hw e) (key ⟨(h0.trans h1).le, h2.le⟩ hw' e') }
  have hmono : ∀ r ∈ jumps F.path, ∀ t ∈ jumps F.path, r ≤ t ↔ E r ≤ E t := fun r hr t ht => by
    constructor
    · intro h
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (M.order H.path H'.path hS hr ht h).le
    · intro h
      by_contra h1
      exact (M.order H.path H'.path hS ht hr (not_le.1 h1)).not_ge h
  intro r hr
  refine NNReal.coe_injective (tendsto_nhds_unique (hC'.1 (E r)) ((hC.1 r).congr' ?_))
  filter_upwards [self_mem_nhdsWithin] with δ hδ
  have hδ' : (0 : ℝ) < δ := hδ
  have h1 : {q | q ≤ E r ∧ δ < jump F'.path q} = E '' {q | q ≤ r ∧ δ < jump F.path q} := by
    ext q
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨q, hq, rfl⟩ := I.bij.surjOn (show q ∈ jumps F'.path from hδ'.trans h2)
      exact ⟨q, ⟨(hmono q hq r hr).2 h1, by rwa [hj q hq]⟩, rfl⟩
    · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
      have hq : q ∈ jumps F.path := hδ'.trans h2
      exact ⟨(hmono q hq r hr).1 h1, by rwa [← hj q hq]⟩
  rw [h1, InjOn.ncard_image (I.bij.injOn.mono fun q hq => hδ'.trans hq.2)]

/-- An affine map which fixes the points `0` and `1` of the real line is the identity. -/
theorem aff_id {a b : ℝ} (h : ∀ x : ℝ, atInfinity (affChart a b) (realPt x) = realPt x) (w : Sph) : atInfinity (affChart a b) w = w := by
  have k : ∀ x : ℝ, a * x + b = x := fun x => by
    have h1 := h x
    rw [S31B3.aff_pt] at h1
    exact realPt_inj h1
  have hb : b = 0 := by simpa using k 0
  have ha : a = 1 := by have := k 1; rw [hb] at this; linarith
  subst hb ha
  have e : affChart 1 0 = id := funext fun z => by simp [affChart]
  rw [e]
  exact congrFun OnePoint.map_id w

theorem Typical.reg (T : Typical F) : Reg F := ⟨T.proper.path, fun v hv => ⟨hv, T.proper.mass v hv, T.proper.diffuse v hv⟩⟩

theorem Typical.dense (T : Typical F) (t : ℝ≥0) : t ∈ closure (jumps F.path) := by
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨u, hu, hu'⟩ := exists_Ico_subset_of_mem_nhds hU ⟨t + 1, lt_add_one t⟩
  obtain ⟨v, hv, h1, h2⟩ := T.proper.dense t u hu
  exact ⟨v, hu' ⟨h1, h2⟩, hv⟩

/-- **No symmetry**: two typical forests are the same if their spaces are, and every realization is the identity. -/
theorem rigid (T : Typical F) (T' : Typical F') {Φ : pts γ bare (only s F) ≃ₜ pts γ bare (only s F')}
    {e : Name γ bare (only s F) ≃ Name γ bare (only s F')} (h : Realizes γ (glued γ bare (only s F)) (glued γ bare (only s F')) Φ e) :
    F = F' ∧ (∀ x, (Φ x : Pos) = x.1) ∧ ∀ v ∈ jumps F.path, ∃ h h', e (.inr ⟨(s, v), h⟩) = .inr ⟨(s, v), h'⟩ := by
  have H := T.reg
  obtain rfl : F = F' := record_eq H T'.reg T.stack T.clock T'.clock (sameBeaded_iff.2 ⟨Φ, e, h⟩)
  obtain ⟨φ, φ', E, I, hφ, hE⟩ := iso_of h
  obtain ⟨Θ, hΘ⟩ := I.loop H H
  have P := I.pre H H hΘ
  have hT := Iso.time I H H T.stack T.clock T.clock P hΘ
  have h1 : ∀ v ∈ jumps F.path, φ (contourPt γ bare F v) = contourPt γ bare F v := fun v hv =>
    (hΘ v v).1 (by rw [P.point H.path H.path hv, hT v hv])
  have h2 : ∀ t, φ (contourPt γ bare F t) = contourPt γ bare F t := fun t => by
    have hd : Dense (jumps F.path) := T.dense
    exact congrFun (Continuous.ext_on hd (I.cont.comp_continuous (contourPt_cont H) (contour_sub H)) (contourPt_cont H) h1) t
  have h3 : ∀ v ∈ jumps F.path, ∀ w ∈ closure (pt '' {z : ℂ | 0 < z.im}), φ (diskPt γ bare F v w) = diskPt γ bare F v w := fun v hv w hw => by
    obtain ⟨a, b, -, -, h4⟩ := I.affine H H P hΘ hv
    rw [hT v hv] at h4
    rw [h4 w hw, aff_id fun x => ?_]
    have hx : realPt x ∈ F.onCircle v '' Icc 0 (jump F.path v) := by rw [onCircle_image H hv]; exact Or.inr ⟨x, rfl⟩
    obtain ⟨u, hu, hx⟩ := hx
    have h5 := h4 _ (onCircle_closure H hv hu)
    rw [diskPt_circle H hv hu, h2, ← diskPt_circle H hv hu, hx] at h5
    exact (diskPt_inj h5).symm
  refine ⟨rfl, fun x => ?_, fun v hv => ?_⟩
  · rw [hφ]
    have hx : x.1 ∈ filled F := x.2
    rw [filled_eq H] at hx
    rcases hx with ⟨t, ht⟩ | hx
    · rw [← ht]; exact h2 t
    · obtain ⟨v, hv, w, hw, hx⟩ := mem_iUnion₂.1 hx
      rw [← hx]; exact h3 v hv w hw
  · have h6 := hE v hv (by rw [hT v hv]; exact hv)
    refine ⟨by rw [S27O3.only_self]; exact hv, by rw [S27O3.only_self]; exact hv, h6.trans ?_⟩
    exact congrArg (S27O3.ix F) (Subtype.ext (hT v hv) : (⟨E v, _⟩ : {v // v ∈ jumps F.path}) = ⟨v, hv⟩)

end MoT.S27IS
