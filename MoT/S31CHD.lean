import MoT.S31CHB
import MoT.S31CHC

/-!
# 31.B1c, part D: the half at `a` and the half at zero seen from `a` have the same chain with chords

`HalfAt.abs`: every entry of a list is a bead in absolute time. `chain_eq`: if `(h', c')` is `(h, c)` seen from the time `a`, a list of the half of
`(h', c')` at zero and a list of the half of `(h, c)` at `a` have the same chain with outward critical chords: the components, their intervals and the
order agree, the blocks by `AbsBead.dil`. The labels need not agree (they are capacities of the clock of `Curve.run`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Sfc MoT.S22C1 MoT.S27UB

variable {γ : ℝ}

/-- An equivalence of subtypes from a relation which is one to one. -/
theorem exists_equiv {X Y : Type} {p : X → Prop} {q : Y → Prop} (R : X → Y → Prop) (h1 : ∀ x, p x → ∃! y, q y ∧ R x y)
    (h2 : ∀ y, q y → ∃! x, p x ∧ R x y) : ∃ e : {x // p x} ≃ {y // q y}, ∀ x, R x.1 (e x).1 := by
  choose f hf hf' using fun x : {x // p x} => h1 x.1 x.2
  choose g hg hg' using fun y : {y // q y} => h2 y.1 y.2
  exact ⟨⟨fun x => ⟨f x, (hf x).1⟩, fun y => ⟨g y, (hg y).1⟩, fun x => Subtype.ext (hg' _ _ ⟨x.2, (hf x).2⟩).symm,
    fun y => Subtype.ext (hf' _ _ ⟨y.2, (hg y).2⟩).symm⟩, fun x => (hf x).2⟩

/-- Two lists with a one to one relation of the entries which keeps the surfaces and the order have the same chain. -/
theorem beads_of_rel {r r' : RawChain (Dec hWin 1)} (R : ℕ → ℕ → Prop) (h1 : ∀ n, (r n).isSome → ∃! m, (r' m).isSome ∧ R n m)
    (h2 : ∀ m, (r' m).isSome → ∃! n, (r n).isSome ∧ R n m)
    (obj : ∀ n m l l' p p', R n m → r n = some (l, p) → r' m = some (l', p') → DBead.mk γ p = DBead.mk γ p')
    (ord : ∀ n m n' m', (r n).isSome → (r' m).isSome → (r n').isSome → (r' m').isSome → R n m → R n' m' →
      (lab r n < lab r n' ↔ lab r' m < lab r' m')) : beads γ r = beads γ r' := by
  have hs : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ), (u.map (DBead.mk γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hv : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome), ∃ l x, u m = some (l, x) ∧
      (u.map (DBead.mk γ) m).get hm = (l, DBead.mk γ x) ∧ lab u m = l := fun u m hm => by
    obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    exact ⟨l, x, hx, by simp [RawChain.map, hx], by simp [lab, hx]⟩
  obtain ⟨e, he⟩ := exists_equiv (p := fun n => (r.map (DBead.mk γ) n).isSome) (q := fun n => (r'.map (DBead.mk γ) n).isSome) R
    (fun n hn => by simpa only [hs] using h1 n ((hs r n).1 hn)) (fun n hn => by simpa only [hs] using h2 n ((hs r' n).1 hn))
  refine Quotient.sound ⟨e, fun n => ?_, fun n m => ?_⟩
  · obtain ⟨l, x, hx, e1, -⟩ := hv r n.1 n.2
    obtain ⟨l', x', hx', e2, -⟩ := hv r' (e n).1 (e n).2
    rw [e1, e2]
    exact obj _ _ _ _ _ _ (he n) hx hx'
  · obtain ⟨_, _, -, e1, i1⟩ := hv r n.1 n.2
    obtain ⟨_, _, -, e2, i2⟩ := hv r m.1 m.2
    obtain ⟨_, _, -, e3, i3⟩ := hv r' (e n).1 (e n).2
    obtain ⟨_, _, -, e4, i4⟩ := hv r' (e m).1 (e m).2
    rw [e1, e2, e3, e4]
    show _ < _ ↔ _ < _
    rw [← i1, ← i2, ← i3, ← i4]
    exact ord _ _ _ _ ((hs _ _).1 n.2) ((hs _ _).1 (e n).2) ((hs _ _).1 m.2) ((hs _ _).1 (e m).2) (he n) (he m)

theorem halfChain_isSome (r : RawChain (Dec hWin 1)) (n : ℕ) : (Sk27.halfChain r n).isSome ↔ (r n).isSome := by
  rcases hn : r n with _ | ⟨l, p⟩
  · rw [halfChain_none hn]
  · rw [halfChain_some hn]; simp

theorem halfChain_lab (r : RawChain (Dec hWin 1)) (n : ℕ) : lab (Sk27.halfChain r) n = lab r n := by
  rcases hn : r n with _ | ⟨l, p⟩
  · simp [lab, halfChain_none hn, hn]
  · simp [lab, halfChain_some hn, hn]

namespace HalfAt

variable {h : PlaneField} {c : Contour} {Z : ℝ → ℝ × ℝ} {a : ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph}

theorem op_eq (S : HalfAt γ h c Z a r V F o e β) {n : ℕ} (hn : (r n).isSome) : op c a .right V n = o n ∧ cl c a .right V n = e n := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  have H := S.path n l p hp
  have hle : (o n : ℝ) ≤ e n := NNReal.coe_le_coe.2 H.lt.le
  rw [op, cl, H.times, csInf_Icc hle, csSup_Icc hle]
  exact ⟨rfl, rfl⟩

theorem pos (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) {n : ℕ} (hn : (r n).isSome) : 0 < o n := by
  have := (read_times S.core.read hk (show n ∈ occ r from hn)).1
  rw [(S.op_eq hn).1] at this
  exact NNReal.coe_pos.1 this

theorem order (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) {n m : ℕ} (hn : (r n).isSome) (hm : (r m).isSome) :
    lab r n < lab r m ↔ e n < o m := by
  rw [read_order S.core.read hk (show n ∈ occ r from hn) (show m ∈ occ r from hm), (S.op_eq hn).2, (S.op_eq hm).1, NNReal.coe_lt_coe]

/-- Every entry is a bead in absolute time. -/
theorem abs (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) {n : ℕ} {l : ℝ} {p : Dec hWin 1} (hn : r n = some (l, p)) :
    AbsBead γ h c (a + o n) (a + e n) (V n) p (F n) fun t => β n (t - a) :=
  AbsBead.of_path (S.path n l p hn) (S.pos hk (by simp [hn])) (S.chord n l p hn)

end HalfAt

/-- **The half at `a` and the half at zero seen from `a`** have the same chain with chords. -/
theorem chain_eq {h h' : PlaneField} {c c' : Contour} {Z Z' : ℝ → ℝ × ℝ} {a : ℝ} {s : ℂ} {r r' : RawChain (Dec hWin 1)} {V V' : ℕ → Region}
    {F F' : ℕ → SphereMap} {o e o' e' : ℕ → ℝ≥0} {β β' : ℕ → ℝ → Sph} (hk : 2 < γ ^ 2) (H : Seen γ h c a s h' c')
    (S : HalfAt γ h c Z a r V F o e β) (S' : HalfAt γ h' c' Z' 0 r' V' F' o' e' β') :
    beads γ (Sk27.halfChain r') = beads γ (Sk27.halfChain r) := by
  set M := ah s (c.η a) H.ne with hM
  have hO : Sk25.openHalf c' 0 = M '' Sk25.openHalf c a := by rw [← seen_openHalf H a, sub_self]
  have hs1 : ∀ E, M.symm '' (M '' E) = E := fun E => by rw [image_image]; simp only [M.symm_apply_apply, image_id']
  have hs2 : ∀ E, M '' (M.symm '' E) = E := fun E => by rw [image_image]; simp only [M.apply_symm_apply, image_id']
  have hcomp' : ∀ {n}, (r' n).isSome → IsComp (Sk25.openHalf c' 0) (V' n) := fun {n} hn => by
    obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
    exact (S'.path n l p hp).bead.comp
  have hcomp : ∀ {n}, (r n).isSome → IsComp (Sk25.openHalf c a) (V n) := fun {n} hn => by
    obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
    exact (S.path n l p hp).bead.comp
  -- the two beads of related entries
  have key : ∀ {n m l l' p p'}, M '' V m = V' n → r' n = some (l, p) → r m = some (l', p') → o' n = o m ∧ e' n = e m ∧
      DBead.mk γ (outBead p) = DBead.mk γ (outBead p') := fun {n m l l' p p'} hR hn hm => by
    have T' := S'.abs hk hn
    have T := seen_abs H (S.abs hk hm)
    rw [← hM, hR, add_sub_cancel_left, add_sub_cancel_left] at T
    rw [zero_add, zero_add] at T'
    have hI := (Icc_eq_Icc_iff T'.lt.le).1 (T'.times.symm.trans T.times)
    have ho : o' n = o m := NNReal.coe_injective hI.1
    have he : e' n = e m := NNReal.coe_injective hI.2
    rw [ho, he] at T'
    obtain ⟨v, hv, h1, -⟩ := T.dil T'
    exact ⟨ho, he, (DBead.mk_eq_iff γ _ _).2 ⟨v, hv, h1⟩⟩
  refine beads_of_rel (fun n m => M '' V m = V' n) (fun n hn => ?_) (fun m hm => ?_) (fun n m l l' p p' hR hn hm => ?_)
    (fun n m n' m' hn hm hn' hm' hR hR' => ?_)
  · have hU : IsComp (Sk25.openHalf c a) (M.symm '' V' n) := by
      have := comp_image M.symm (hcomp' ((halfChain_isSome r' n).1 hn))
      rwa [hO, hs1] at this
    obtain ⟨m, ⟨h1, h2⟩, h3⟩ := S.core.lift.all _ hU
    exact ⟨m, ⟨(halfChain_isSome r m).2 h1, by rw [h2, hs2]⟩,
      fun m' hm' => h3 m' ⟨(halfChain_isSome r m').1 hm'.1, by rw [← hm'.2, hs1]⟩⟩
  · have hU : IsComp (Sk25.openHalf c' 0) (M '' V m) := by
      rw [hO]; exact comp_image M (hcomp ((halfChain_isSome r m).1 hm))
    obtain ⟨n, ⟨h1, h2⟩, h3⟩ := S'.core.lift.all _ hU
    exact ⟨n, ⟨(halfChain_isSome r' n).2 h1, h2.symm⟩, fun n' hn' => h3 n' ⟨(halfChain_isSome r' n').1 hn'.1, hn'.2.symm⟩⟩
  · obtain ⟨⟨l₁, p₁⟩, hp₁⟩ := Option.isSome_iff_exists.1 ((halfChain_isSome r' n).1 (by simp [hn]))
    obtain ⟨⟨l₂, p₂⟩, hp₂⟩ := Option.isSome_iff_exists.1 ((halfChain_isSome r m).1 (by simp [hm]))
    rw [halfChain_some hp₁] at hn
    rw [halfChain_some hp₂] at hm
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hn)
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hm)
    exact (key hR hp₁ hp₂).2.2
  · rw [halfChain_isSome] at hn hm hn' hm'
    obtain ⟨⟨l₁, p₁⟩, hp₁⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨⟨l₂, p₂⟩, hp₂⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨⟨l₃, p₃⟩, hp₃⟩ := Option.isSome_iff_exists.1 hn'
    obtain ⟨⟨l₄, p₄⟩, hp₄⟩ := Option.isSome_iff_exists.1 hm'
    rw [halfChain_lab, halfChain_lab, halfChain_lab, halfChain_lab, S'.order hk hn hn', S.order hk hm hm', (key hR hp₁ hp₂).2.1,
      (key hR' hp₃ hp₄).1]

end MoT.S31CH
