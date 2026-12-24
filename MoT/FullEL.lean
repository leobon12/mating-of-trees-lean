import MoT.S13R1G
import MoT.FullEG

/-!
# Every embedding, part L: the lists of pieces of two presentations of one chain, for any walls and complex factors

`Lnk γ r r'`: a bijection of the entries which keeps the order, and a complex factor for each entry. `moveL L B d`: the list `d` of the pieces between the
walls `B`, read in `r'`. `moveL_of`: it is a list for `r'`. `matched_moveL`: matching does not change. `isMiddle_moveL`: the middle is the same list of beads.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.S16RB MoT.S13R1

variable {γ : ℝ} {V : Window} {n : ℕ}

/-- The change of the clock of `c` under `z ↦ b z`. -/
def tmC (b : ℂ) (c : Curve) : ℝ ≃o ℝ := if h : b ≠ 0 then (exists_time h c).choose else OrderIso.refl ℝ

theorem tmC_moved {b : ℂ} (hb : b ≠ 0) (c : Curve) : S16RB.Moved b (tmC b c) c (c.map (mul b)) := by
  unfold tmC; rw [dite_eq_left hb]; exact (exists_time hb c).choose_spec

theorem map_cancel {b : ℂ} (hb : b ≠ 0) (c : Curve) : (c.map (mul b)).map (mul b⁻¹) = c :=
  Lib.N78_Mxd.map_cancel (continuous_mulSph hb) (continuous_mulSph (inv_ne_zero hb)) (mul_inv_left hb) c

theorem im_cancel {b : ℂ} (hb : b ≠ 0) (U : Region) : mul b '' (mul b⁻¹ '' U) = U := by
  rw [image_image]; simp only [mul_inv_right hb, image_id']

/-- The piece in the chart multiplied by `b`. -/
def mvPc (b : ℂ) (A : Side → Curve) (p : Piece) : Piece :=
  ⟨mul b '' p.U, mul b ∘ p.F, fun s => tmC b (A s) (p.a s), fun s => tmC b (A s) (p.b s), fun s x => tmC b (A s) (p.u s x)⟩

theorem isPiece_mv {b : ℂ} (hb : b ≠ 0) {K K' : Region} (hK : mul b '' K = K') {A A' : Side → Curve} (hA : ∀ s, A' s = (A s).map (mul b)) {p : Piece}
    (hp : IsPiece K A p) : IsPiece K' A' (mvPc b A p) := by
  have h := fun s => tmC_moved hb (A s)
  refine ⟨?_, fun s => ?_⟩
  · have h1 := isComp_mul hb hp.1
    rw [mul_sdiff hb, hK, image_union, ← (h .left).trace, ← (h .right).trace, ← hA, ← hA] at h1
    exact h1
  · have h2 := runs_move (h s) (hp.2 s).2
    rw [← hA s] at h2
    refine ⟨⟨extended_mul hb (hp.2 s).1.1, ?_, ?_⟩, h2⟩
    · show mul b (p.F (pt 0)) = (A' s).run (tmC b (A s) (p.a s))
      rw [hA, (h s).run, (hp.2 s).1.2.1]
    · show mul b (p.F pole) = (A' s).run (tmC b (A s) (p.b s))
      rw [hA, (h s).run, (hp.2 s).1.2.2]

/-- `r` and `r'` present the same ordered chain: a bijection of the entries and a factor for each. -/
structure Lnk (γ : ℝ) (r r' : RawChain (Dec V n)) where
  e : Oc r ≃ Oc r'
  a : Oc r → ℂ
  ne : ∀ m, a m ≠ 0
  conf : ∀ m, Conf (mulChart (a m)) V V
  obj : ∀ m l x, r m.1 = some (l, x) → ∃ l', r' (e m).1 = some (l', mulDec γ (a m) x)
  ord : ∀ m k, lab r m.1 < lab r k.1 ↔ lab r' (e m).1 < lab r' (e k).1

variable {r r' : RawChain (Dec V n)} {B B₁ : (Fin n → Curve) → Side → Curve} {K K' K₁ : Region} {d d₁ : CutData}

/-- The walls go along with the factors. -/
def Lnk.Cv (L : Lnk γ r r') (B : (Fin n → Curve) → Side → Curve) : Prop :=
  ∀ m l x, r m.1 = some (l, x) → ∀ s, B (mulDec γ (L.a m) x).2 s = (B x.2 s).map (mul (L.a m)⁻¹)

/-- The curves of the entry `j`. -/
def cvsC (r : RawChain (Dec V n)) (j : ℕ) : Fin n → Curve := (r j).elim (fun _ => default) fun p => p.2.2

theorem cvsC_eq {j : ℕ} {l : ℝ} {x : Dec V n} (e : r j = some (l, x)) : cvsC r j = x.2 := by unfold cvsC; rw [e]; rfl

/-- **The list `d` read in the other presentation.** -/
def moveL (L : Lnk γ r r') (B : (Fin n → Curve) → Side → Curve) (d : CutData) : CutData where
  idx m := if h : (r (d.idx m)).isSome then (L.e ⟨_, h⟩).1 else 0
  piece m := if h : (r (d.idx m)).isSome then mvPc (L.a ⟨_, h⟩)⁻¹ (B (cvsC r (d.idx m))) (d.piece m) else d.piece m
  out := d.out

variable (L : Lnk γ r r')

theorem moveL_idx {m : ℕ} (h : (r (d.idx m)).isSome) : (moveL L B d).idx m = (L.e ⟨_, h⟩).1 := dite_eq_left h

theorem moveL_piece {m : ℕ} (h : (r (d.idx m)).isSome) :
    (moveL L B d).piece m = mvPc (L.a ⟨_, h⟩)⁻¹ (B (cvsC r (d.idx m))) (d.piece m) := dite_eq_left h

theorem occ (hd : d.Of γ K B r) {m : ℕ} (hm : (d.out m).isSome) : (r (d.idx m)).isSome := by
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h, c, e, -⟩ := hd.1 m l' g hg
  rw [e]; rfl

theorem moveL_idx_iff {m m' : ℕ} (hm : (r (d.idx m)).isSome) (hm' : (r (d₁.idx m')).isSome) :
    (moveL L B d).idx m = (moveL L B₁ d₁).idx m' ↔ d.idx m = d₁.idx m' := by
  rw [moveL_idx L hm, moveL_idx L hm']
  exact ⟨fun e => congrArg Subtype.val (L.e.injective (Subtype.ext e)), fun e => by simp only [e]⟩

/-- **A list of the pieces goes to a list of the pieces.** -/
theorem moveL_of (hB : L.Cv B) (hV : K' ⊆ onSphere V) (hK : ∀ m, mul (L.a m)⁻¹ '' K = K') (hd : d.Of γ K B r) : (moveL L B d).Of γ K' B r' := by
  have hocc := fun {m : ℕ} => occ (m := m) hd
  obtain ⟨h1, h2, h3, h4⟩ := hd
  refine ⟨fun m l' g hm => ?_, fun m m' hm hm' hi hU => ?_, fun j l h' c' hj p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l, h, c, e, hp, rfl⟩ := h1 m l' g hm
    have ho : (r (d.idx m)).isSome := by rw [e]; rfl
    have ha := L.ne ⟨_, ho⟩
    obtain ⟨l'', e'⟩ := L.obj ⟨_, ho⟩ l _ e
    refine ⟨l'', (mulDec γ (L.a ⟨_, ho⟩) (h, c)).1, (mulDec γ (L.a ⟨_, ho⟩) (h, c)).2, by rw [moveL_idx L ho]; exact e', ?_, ?_⟩
    · rw [moveL_piece L ho, cvsC_eq e]
      exact isPiece_mv (inv_ne_zero ha) (hK _) (hB ⟨_, ho⟩ _ _ e) hp
    · rw [moveL_piece L ho]
      have hsub : mul (L.a ⟨_, ho⟩)⁻¹ '' (d.piece m).U ⊆ onSphere V := by
        have h5 : (d.piece m).U ⊆ K := by
          obtain ⟨z, -, e⟩ := hp.1
          rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
        exact (image_mono h5).trans ((hK _).subset.trans hV)
      exact (chg_mul γ ha (L.conf _) (hp.2 .left).1.1 hsub h).symm
  · have hi' := (moveL_idx_iff L (hocc hm) (hocc hm')).1 hi
    refine h2 m m' hm hm' hi' ?_
    rw [moveL_piece L (hocc hm), moveL_piece L (hocc hm')] at hU
    simp only [hi'] at hU
    exact (mul_inj (inv_ne_zero (L.ne _))).image_injective hU
  · obtain ⟨k, hk⟩ := L.e.surjective ⟨j, by rw [hj]; rfl⟩
    obtain ⟨⟨l₀, x⟩, ex⟩ := Option.isSome_iff_exists.1 k.2
    obtain ⟨l₁, e1⟩ := L.obj k l₀ x ex
    have hk' : (L.e k).1 = j := congrArg Subtype.val hk
    rw [hk', hj] at e1
    have e2 : (h', c') = mulDec γ (L.a k) x := (Prod.mk.inj (Option.some.inj e1)).2
    have ha := inv_ne_zero (L.ne k)
    have hq : IsPiece K (B x.2) (mvPc (L.a k)⁻¹⁻¹ (B c') p) :=
      isPiece_mv (inv_ne_zero ha) (by rw [← hK k]; simpa using im_cancel (inv_ne_zero ha) K)
        (fun s => by rw [show c' = (mulDec γ (L.a k) x).2 from congrArg Prod.snd e2, hB k _ _ ex, map_cancel ha]) hp
    obtain ⟨m, hm, hi, hU⟩ := h3 k.1 l₀ x.1 x.2 ex _ hq
    refine ⟨m, hm, ?_, ?_⟩
    · rw [moveL_idx L (hocc hm), ← hk']
      congr 2; exact Subtype.ext hi
    · rw [moveL_piece L (hocc hm)]
      show mul (L.a ⟨d.idx m, _⟩)⁻¹ '' (d.piece m).U = p.U
      have hk2 : (⟨d.idx m, hocc hm⟩ : Oc r) = k := Subtype.ext hi
      rw [hk2, hU]
      exact im_cancel ha p.U
  · have hl : ∀ {m m'} (hm : (d.out m).isSome) (hm' : (d.out m').isSome),
        lab r' ((moveL L B d).idx m) < lab r' ((moveL L B d).idx m') ↔ lab r (d.idx m) < lab r (d.idx m') := fun hm hm' => by
      rw [moveL_idx L (hocc hm), moveL_idx L (hocc hm')]; exact (L.ord ⟨_, _⟩ ⟨_, _⟩).symm
    rw [show lab (moveL L B d).out m < lab (moveL L B d).out m' ↔ lab d.out m < lab d.out m' from Iff.rfl, h4 m m' hm hm', hl hm hm',
      moveL_idx_iff L (hocc hm) (hocc hm')]
    refine or_congr Iff.rfl (and_congr_right fun hi => ?_)
    rw [moveL_piece L (hocc hm), moveL_piece L (hocc hm')]
    simp only [hi]
    exact (OrderIso.lt_iff_lt (tmC _ _)).symm

/-- **Matching does not depend on the presentation.** The two banks lie on the same walls. -/
theorem matched_moveL {s t : Side} (hd : d.Of γ K B r) (hd₁ : d₁.Of γ K₁ B₁ r) (hs : ∀ j, (r j).isSome → B (cvsC r j) s = B₁ (cvsC r j) t) :
    Matched γ (moveL L B d) s (moveL L B₁ d₁) t ↔ Matched γ d s d₁ t := by
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun m => forall_congr' fun m' => forall₂_congr fun x y => ?_))
  refine imp_congr_right fun hm => imp_congr_right fun hm' => imp_congr_right fun _ => imp_congr_right fun _ => iff_congr ?_ Iff.rfl
  have o := occ hd hm
  have o' := occ hd₁ hm'
  rw [moveL_idx_iff L o o']
  refine and_congr_right fun hi => ?_
  rw [moveL_piece L o, moveL_piece L o']
  show tmC _ (B (cvsC r (d.idx m)) s) _ = tmC _ (B₁ (cvsC r (d₁.idx m')) t) _ ↔ _
  rw [hs _ o]
  simp only [hi]
  exact (tmC _ _).injective.eq_iff

theorem inBlock_mv {b : ℂ} (hb : b ≠ 0) (A : Curve) (U : Region) : (A.map (mul b)).inBlock (mul b '' U) = (A.inBlock U).map (mul b) := by
  have h := tmC_moved hb A
  have e : S19BRB.af b 0 = mul b := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (b * z + 0) = pt (b * z); rw [add_zero]
  have H : S19BRB.Sim b 0 (tmC b A) A (A.map (mul b)) := ⟨hb, h.zero, h.one, fun u _ => by rw [h.run, e]⟩
  rw [← e]; rw [← e] at H; exact inBlock_af H U

end MoT.Full
