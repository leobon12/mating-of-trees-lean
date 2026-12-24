import MoT.S16RBC
import MoT.ForCut

/-!
# 28.J2, part 2: the banks go to the banks, and the gluing of 27.3 goes to a gluing
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.For
open scoped NNReal ENNReal Real Classical Pointwise

namespace MoT.S16RB

variable {γ : ℝ} {r r' : RawChain (Dec hWin 1)}

/-- The length of every bead follows every dilation. -/
def Lens (γ : ℝ) (r : RawChain (Dec hWin 1)) : Prop := ∀ i l x, r i = some (l, x) → Len γ x.1

theorem Lens.occ (hr : Lens γ r) (n : Occ r) : Len γ (fieldAt (forget r) n.1) := by
  obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 n.2
  rw [field_forget hx]; exact hr _ _ _ hx

namespace Link

variable (K : Link γ r r')

theorem field_eq (n : Occ r) : fieldAt (forget r') (K.e n).1 = chg γ hWin (mulChart (K.a n : ℂ)) (fieldAt (forget r) n.1) := by
  obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 n.2
  obtain ⟨l', hx'⟩ := K.obj n l x hx
  rw [field_forget hx, field_forget hx']; rfl

include K in
theorem lens (hr : Lens γ r) : Lens γ r' := fun i l x hx => by
  obtain ⟨n, hn⟩ := K.e.surjective ⟨i, by rw [hx]; rfl⟩
  have h1 := (hr.occ n).chg (K.pos n)
  rw [← K.field_eq, hn, field_forget hx] at h1
  exact h1

/-- A sum over the occupied entries. -/
theorem tsum_occ (u : RawChain (Dec hWin 1)) (f : ℕ → ℝ≥0∞) (hf : ∀ j, ¬ (u j).isSome → f j = 0) : ∑' j, f j = ∑' n : Occ u, f n.1 :=
  (tsum_subtype_eq_of_support_subset (s := {n | (u n).isSome}) fun j hj => by_contra fun h => hj (hf j h)).symm

/-- **The position on the bank, by length, is the same in both presentations.** -/
theorem bankPos_eq (hr : Lens γ r) (s : Side) (n : Occ r) (x : ℝ) :
    bankPos γ (forget r') s (K.e n).1 x = bankPos γ (forget r) s n.1 (K.a n * x) := by
  unfold bankPos
  rw [K.field_eq, (hr.occ n).initial (K.pos n)]
  congr 1
  refine (tsum_occ r' _ fun j hj => ite_eq_right fun h => hj ((occ_forget r' j).1 h.1)).trans
    (Eq.trans ?_ (tsum_occ r _ fun j hj => ite_eq_right fun h => hj ((occ_forget r j).1 h.1)).symm)
  refine (K.e.tsum_eq _).symm.trans ?_
  refine tsum_congr fun m => ?_
  rw [K.field_eq, (hr.occ m).total (K.pos m)]
  simp only [occ_forget, lab_forget, m.2, (K.e m).2, true_and, K.ord]

theorem mul_inv_real (n : Occ r) (x : ℝ) : mul (K.a n : ℂ)⁻¹ (realPt x) = realPt ((K.a n)⁻¹ * x) := by
  rw [← Complex.ofReal_inv, mul_real]

/-- **The bank goes to the bank.** -/
theorem move_bank (hr : Lens γ r) (s : Side) (y : ℝ) :
    K.move (0, bankVec γ (forget r) s y, fun _ _ => pole) = (0, bankVec γ (forget r') s y, fun _ _ => pole) := by
  refine K.move_eq rfl rfl (fun n => ?_) fun j hj => ite_eq_right fun h => hj ((occ_forget r' j).1 h)
  have ha := K.pos n
  show mul _ (bankVec γ (forget r) s y n.1) = bankVec γ (forget r') s y (K.e n).1
  unfold bankVec
  rw [ite_eq_left ((occ_forget r _).2 n.2), ite_eq_left ((occ_forget r' _).2 (K.e n).2)]
  simp only [K.bankPos_eq hr, mul_zero]
  have h1 : (∃ x > 0, ENNReal.ofReal y ≤ bankPos γ (forget r) s n.1 (K.a n * x)) ↔ ∃ x > 0, ENNReal.ofReal y ≤ bankPos γ (forget r) s n.1 x :=
    ⟨fun ⟨x, hx, h⟩ => ⟨_, mul_pos ha hx, h⟩, fun ⟨x, hx, h⟩ => ⟨(K.a n)⁻¹ * x, mul_pos (inv_pos.2 ha) hx, by rwa [mul_inv_cancel_left₀ ha.ne']⟩⟩
  have h2 : {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ (forget r) s n.1 (K.a n * x)} =
      (K.a n)⁻¹ • {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ (forget r) s n.1 x} := by
    ext x
    rw [Set.mem_inv_smul_set_iff₀ ha.ne']
    show _ ↔ 0 < K.a n * x ∧ _
    rw [mul_pos_iff_of_pos_left ha]; rfl
  simp only [h1]
  split_ifs
  · exact mul_zero' _
  · rw [h2, Real.sInf_smul_of_nonneg (inv_pos.2 ha).le, K.mul_inv_real, smul_eq_mul, mul_left_comm]
  · exact mul_pole _

theorem half_inv (n : Occ r) : mul (K.a n : ℂ)⁻¹ '' half = half := by
  rw [← Complex.ofReal_inv]; exact half_mul (inv_pos.2 (K.pos n))

/-- The components of the complement of the curve of a bead. -/
theorem comp_move (n : Occ r) {c c' : Curve} (hc : c' = c.map (mul (K.a n : ℂ)⁻¹)) {U : Region} (hU : IsComp (half \ c.trace) U) :
    IsComp (half \ c'.trace) (mul (K.a n : ℂ)⁻¹ '' U) := by
  have hb := inv_ne_zero (K.ne n)
  obtain ⟨τ, hτ⟩ := exists_time hb c
  have h := isComp_mul hb hU
  rwa [mul_sdiff hb, K.half_inv, ← hτ.trace, ← hc] at h

end Link

theorem comp_half {A U : Region} (h : IsComp (half \ A) U) : U ⊆ half := by
  obtain ⟨z, -, rfl⟩ := h
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

theorem disk_filled {s : Side} {F : Forest γ s} {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) {z : ℂ} (hz : z ∈ H) :
    diskPt γ bare F v (pt z) ∈ filled F :=
  Or.inr (Or.inr ⟨s, F, v, z, by simp [only], hv, hz, rfl⟩)

theorem bead_chain (n : Occ r) {U : Region} (hU : U ⊆ half) : beadPt (forget r) n.1 '' U ⊆ pts γ (forget r) (noForest γ) := by
  rintro _ ⟨w, hw, rfl⟩
  obtain ⟨z, hz, rfl⟩ := hU hw
  exact mem_chain.2 (Or.inr (Or.inl ⟨n.1, z, (occ_forget r _).2 n.2, le_of_lt hz, rfl⟩))

/-- **A gluing to one presentation is, moved, a gluing to every other presentation.** -/
theorem welding_move (K : Link γ r r') (hr : Lens γ r) {F : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} (W : Welding γ r F φ) :
    Welding γ r' F fun s x => K.move (φ s x) := by
  have hinj : InjOn K.move (pts γ (forget r) (noForest γ)) := fun x hx y hy h => by
    rw [← K.symm_move (chain_zer hx), h, K.symm_move (chain_zer hy)]
  have occ : ∀ {i l' h' c'}, r' i = some (l', h', c') → ∃ (n : Occ r) (l : ℝ) (h : HField) (c : Fin 1 → Curve), (K.e n).1 = i ∧
      r n.1 = some (l, h, c) ∧ c' 0 = (c 0).map (mul (K.a n : ℂ)⁻¹) := fun {i l' h' c'} hi => by
    obtain ⟨n, hn⟩ := K.e.surjective ⟨i, by rw [hi]; rfl⟩
    obtain ⟨⟨l, h, c⟩, hx⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨l₁, hx'⟩ := K.obj n _ _ hx
    have e : (K.e n).1 = i := by rw [hn]
    rw [e, hi] at hx'
    obtain ⟨-, h2⟩ := Prod.mk.inj (Option.some.inj hx')
    exact ⟨n, l, h, c, e, hx, congrFun (congrArg Prod.snd h2) 0⟩
  refine ⟨fun s x hx => K.move_chain (W.maps s hx), fun s => K.continuous_move.comp_continuousOn (W.cont s), fun s A hA hc => ?_,
    fun w hw => ?_, fun p q hp hq => ?_, fun s y hy => ?_, fun s v hv => ?_, fun i l' h' c' hi U' hU' => ?_, fun i l' h' c' hi => ?_⟩
  · have h1 : filled (F s) ∩ (fun x => K.move (φ s x)) ⁻¹' A = filled (F s) ∩ φ s ⁻¹' (K.symm.move '' A) := by
      ext x
      refine and_congr_right fun hx => ⟨fun h => ⟨_, h, K.symm_move (chain_zer (W.maps s hx))⟩, ?_⟩
      rintro ⟨y, hy, e⟩
      show K.move (φ s x) ∈ A
      rw [← e, K.move_symm (chain_zer (hA hy))]; exact hy
    rw [h1]
    refine W.proper s _ ?_ (hc.image K.symm.continuous_move)
    rintro _ ⟨y, hy, rfl⟩
    exact K.symm.move_chain (hA hy)
  · obtain ⟨s, x, hx, e⟩ := W.onto _ (K.symm.move_chain hw)
    exact ⟨s, x, hx, by show K.move (φ s x) = w; rw [e, K.move_symm (chain_zer hw)]⟩
  · rw [← W.fibres p q hp hq]
    exact ⟨fun h => hinj (W.maps _ hp) (W.maps _ hq) h, fun h => congrArg K.move h⟩
  · show K.move (φ s _) = _
    rw [W.line s y hy, K.move_bank hr]
  · obtain ⟨i, l, h, c, hi, U, G, h1, h2, h3, h4⟩ := W.disks s v hv
    let n : Occ r := ⟨i, by rw [hi]; rfl⟩
    obtain ⟨l', hi'⟩ := K.obj n _ _ hi
    have hcomp := K.comp_move n (c := c 0) rfl h1
    refine ⟨(K.e n).1, l', _, _, hi', _, mul (K.a n : ℂ)⁻¹ ∘ G, hcomp, extended_mul (inv_ne_zero (K.ne n)) h2, ?_, fun z hz => ?_⟩
    · rw [h3]
      exact (chg_mul γ (K.ne n) (conf_mul_half (K.pos n)) h2 (comp_half hcomp) h).symm
    · show K.move (φ s _) = _
      rw [h4 z hz]; exact K.move_bead n _
  · obtain ⟨n, l, h, c, rfl, hn, hc⟩ := occ hi
    -- the component in the old chart
    have hb := inv_ne_zero (K.ne n)
    obtain ⟨τ, hτ⟩ := exists_time hb (c 0)
    rw [← hc] at hτ
    have hU : IsComp (half \ (c 0).trace) (mul (K.a n : ℂ) '' U') := by
      have h1 := isComp_mul (K.ne n) hU'
      have h2 : mul (K.a n : ℂ) '' (c' 0).trace = (c 0).trace := by
        rw [hτ.trace, image_image]; simp only [mul_inv_right (K.ne n), image_id']
      rwa [mul_sdiff (K.ne n), half_mul (K.pos n), h2] at h1
    have hUU : beadPt (forget r') (K.e n).1 '' U' = K.move '' (beadPt (forget r) n.1 '' (mul (K.a n : ℂ) '' U')) := by
      rw [image_image, image_image]
      simp only [K.move_bead, mul_inv_left (K.ne n)]
    have key : ∀ q : Side × ℝ≥0, q.2 ∈ Lev.jumps (F q.1).path →
        ((fun z => K.move (φ q.1 (diskPt γ bare (F q.1) q.2 (pt z)))) '' H = beadPt (forget r') (K.e n).1 '' U' ↔
          (fun z => φ q.1 (diskPt γ bare (F q.1) q.2 (pt z))) '' H = beadPt (forget r) n.1 '' (mul (K.a n : ℂ) '' U')) := fun q hq => by
      rw [hUU, ← image_image K.move]
      refine hinj.image_eq_image_iff ?_ (bead_chain n (comp_half hU))
      rintro _ ⟨z, hz, rfl⟩
      exact W.maps _ (disk_filled hq hz)
    obtain ⟨q, ⟨h1, h2⟩, h3⟩ := W.once _ _ _ _ hn _ hU
    exact ⟨q, ⟨h1, (key q h1).2 h2⟩, fun q' ⟨h1', h2'⟩ => h3 q' ⟨h1', (key q' h1').1 h2'⟩⟩
  · obtain ⟨n, l, h, c, rfl, hn, hc⟩ := occ hi
    obtain ⟨τ, hτ⟩ := exists_time (inv_ne_zero (K.ne n)) (c 0)
    rw [← hc] at hτ
    obtain ⟨θ, h1, h2, h3, ⟨v, hv⟩, h4, h5⟩ := W.chord _ _ _ _ hn
    refine ⟨fun v => τ (θ v), τ.continuous.comp h1, τ.monotone.comp h2, by show τ (θ 0) = 0; rw [h3, hτ.zero],
      ⟨v, by show τ (θ v) = 1; rw [hv, hτ.one]⟩, fun v w hvw h0 h0' => ?_, fun v => ?_⟩
    · have := hτ.mem_Ioo.1 ⟨h0, h0'⟩
      exact τ.strictMono (h4 v w hvw this.1 this.2)
    · rw [K.move_at, h5, hτ.run]

theorem welded_move (K : Link γ r r') (hr : Lens γ r) {F : (s : Side) → Forest γ s} (h : IsWelded γ r F) : IsWelded γ r' F := by
  obtain ⟨h1, φ, W⟩ := h
  exact ⟨h1, _, welding_move K hr W⟩

end MoT.S16RB
