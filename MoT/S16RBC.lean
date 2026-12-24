import MoT.S16RBA
import MoT.SrfOpen
import MoT.ForSurf

/-!
# 28.J2, part 1: two presentations of one ordered chain, and the map between their closed chains

`Link r r'`: a bijection of the occupied entries and a dilation for each bead. `Link.move`: permute the coordinates of `Pos` and dilate each.
`Len γ h`: the length of the one field `h` follows every dilation; then `move` carries the banks to the banks, by length.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT.For
open scoped NNReal ENNReal Real Classical

namespace MoT.S16RB

variable {γ : ℝ}

/-! ## The length under dilations -/

/-- The length of the one field `h` follows every dilation. -/
def Len (γ : ℝ) (h : HField) : Prop := ∀ a : ℝ, 0 < a → ∀ B : Set ℝ, B ⊆ {0}ᶜ → MeasurableSet B →
  qLen γ (chg γ hWin (mulChart (a : ℂ)) h) B = qLen γ h ((fun x => a * x) '' B)

theorem len_of_readings {h : HField} (H : LengthReadings γ h) : Len γ h := fun a ha B hB hm => by
  refine H.chart (mulChart (a : ℂ)) (conf_mul_half ha) {0}ᶜ isOpen_compl_singleton (fun x => a * x) (fun x hx => ⟨mul_ne_zero ha.ne' hx, ?_⟩) B hB hm
  have h1 : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
  have h2 := (h1.tendsto (x : ℂ)).mono_left (nhdsWithin_le_nhds (s := points hWin))
  rwa [show mulChart (a : ℂ) (x : ℂ) = ((a * x : ℝ) : ℂ) by rw [Complex.ofReal_mul]; rfl] at h2

theorem Len.chg {h : HField} (H : Len γ h) {b : ℝ} (hb : 0 < b) : Len γ (chg γ hWin (mulChart (b : ℂ)) h) := fun a ha B hB hm => by
  have e : MoT.chg γ hWin (mulChart (a : ℂ)) (MoT.chg γ hWin (mulChart (b : ℂ)) h) = MoT.chg γ hWin (mulChart ((b * a : ℝ) : ℂ)) h := by
    rw [chg_comp γ (conf_mul_half hb) (conf_mul_half ha)]
    congr 1
    funext z
    show (b : ℂ) * ((a : ℂ) * z) = ((b * a : ℝ) : ℂ) * z
    rw [Complex.ofReal_mul, mul_assoc]
  have hm' : MeasurableSet ((fun x => a * x) '' B) := (measurableEmbedding_mulLeft₀ ha.ne').measurableSet_image.2 hm
  have hB' : (fun x => a * x) '' B ⊆ {0}ᶜ := by
    rintro _ ⟨x, hx, rfl⟩; exact mul_ne_zero ha.ne' (hB hx)
  rw [e, H _ (mul_pos hb ha) B hB hm, H b hb _ hB' hm', image_image]
  simp only [mul_assoc]

theorem bankLen_apply (h : HField) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ h s B = qLen γ h ((fun x => s.sign * x) ⁻¹' B) := by
  unfold bankLen
  rw [Measure.restrict_apply hm, inter_eq_left.2 hB, Measure.map_apply (measurable_const_mul _) hm]

theorem Len.bank {h : HField} (H : Len γ h) {a : ℝ} (ha : 0 < a) (s : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hm : MeasurableSet B) :
    bankLen γ (MoT.chg γ hWin (mulChart (a : ℂ)) h) s B = bankLen γ h s ((fun x => a * x) '' B) := by
  have hm' : MeasurableSet ((fun x => a * x) '' B) := (measurableEmbedding_mulLeft₀ ha.ne').measurableSet_image.2 hm
  have hB' : (fun x => a * x) '' B ⊆ Ioi 0 := by
    rintro _ ⟨x, hx, rfl⟩; exact mul_pos ha (hB hx)
  rw [bankLen_apply _ s hB hm, bankLen_apply _ s hB' hm', H a ha _ (fun x hx h0 => ?_) (measurable_const_mul _ hm)]
  · congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨s.sign * y, hy, by ring⟩
    · rintro ⟨y, hy, e⟩
      refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha.ne' x⟩
      show s.sign * (a⁻¹ * x) ∈ B
      have : s.sign * (a⁻¹ * x) = y := by
        rw [mul_left_comm, show s.sign * x = a * y from e.symm, inv_mul_cancel_left₀ ha.ne']
      rw [this]; exact hy
  · have h1 : (0 : ℝ) < s.sign * x := hB hx
    rw [show x = 0 from h0, mul_zero] at h1
    exact lt_irrefl _ h1

theorem Len.total {h : HField} (H : Len γ h) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankTotal γ (MoT.chg γ hWin (mulChart (a : ℂ)) h) s = bankTotal γ h s := by
  have e : ∀ h : HField, bankTotal γ h s = bankLen γ h s (Ioi 0) := fun h => by
    unfold bankTotal bankLen
    rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, Measure.restrict_apply_self]
  rw [e, e, H.bank ha s Subset.rfl measurableSet_Ioi, image_mul_left_Ioi ha, mul_zero]

theorem Len.initial {h : HField} (H : Len γ h) {a : ℝ} (ha : 0 < a) (s : Side) (x : ℝ) :
    bankLen γ (MoT.chg γ hWin (mulChart (a : ℂ)) h) s (Ioc 0 x) = bankLen γ h s (Ioc 0 (a * x)) := by
  rw [H.bank ha s (fun y hy => hy.1) measurableSet_Ioc, image_mul_left_Ioc ha, mul_zero]

/-! ## Two presentations -/

abbrev Occ {X : Type} (r : RawChain X) : Type := {n // (r n).isSome}

/-- `r` and `r'` present the same ordered chain of decorated surfaces: bijection of the beads and a dilation for each. -/
structure Link (γ : ℝ) (r r' : RawChain (Dec hWin 1)) where
  e : Occ r ≃ Occ r'
  a : Occ r → ℝ
  pos : ∀ n, 0 < a n
  obj : ∀ n l x, r n.1 = some (l, x) → ∃ l', r' (e n).1 = some (l', mulDec γ (a n : ℂ) x)
  ord : ∀ n m, lab r n.1 < lab r m.1 ↔ lab r' (e n).1 < lab r' (e m).1

variable {r r' : RawChain (Dec hWin 1)}

theorem occ_forget (r : RawChain (Dec hWin 1)) (n : ℕ) : (forget r n).isSome ↔ (r n).isSome := by simp [forget, RawChain.map]

theorem lab_forget (r : RawChain (Dec hWin 1)) (n : ℕ) : lab (forget r) n = lab r n := by
  simp [lab, forget, RawChain.map, Function.comp_def]

theorem field_forget {n : ℕ} {l : ℝ} {x : Dec hWin 1} (h : r n = some (l, x)) : fieldAt (forget r) n = x.1 := by
  simp [fieldAt, forget, RawChain.map, h]

/-- Equal chains are linked. -/
theorem exists_link (h : beads γ r' = beads γ r) : Nonempty (Link γ r r') := by
  obtain ⟨e, h1, h2⟩ := Quotient.exact h.symm
  have hs : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ), (u.map (DBead.mk γ) m).isSome ↔ (u m).isSome := fun u m => by simp [RawChain.map]
  have hv : ∀ (u : RawChain (Dec hWin 1)) (m : ℕ) (hm : (u.map (DBead.mk γ) m).isSome), ∃ l x, u m = some (l, x) ∧
      (u.map (DBead.mk γ) m).get hm = (l, DBead.mk γ x) ∧ lab u m = l := fun u m hm => by
    obtain ⟨⟨l, x⟩, hx⟩ := Option.isSome_iff_exists.1 ((hs u m).1 hm)
    exact ⟨l, x, hx, by simp [RawChain.map, hx], by simp [lab, hx]⟩
  let f : Occ r ≃ Occ r' := (Equiv.subtypeEquivRight (hs r)).symm.trans (e.trans (Equiv.subtypeEquivRight (hs r')))
  have key : ∀ n : Occ r, ∃ a : ℝ, 0 < a ∧ ∀ l x, r n.1 = some (l, x) → ∃ l', r' (f n).1 = some (l', mulDec γ (a : ℂ) x) := fun n => by
    have hn := (hs r n.1).2 n.2
    obtain ⟨l, x, hx, e1, -⟩ := hv r n.1 hn
    obtain ⟨l', x', hx', e2, -⟩ := hv r' (e ⟨n.1, hn⟩).1 (e ⟨n.1, hn⟩).2
    have h3 := h1 ⟨n.1, hn⟩
    rw [e1, e2] at h3
    obtain ⟨a, ha, h4⟩ := (DBead.mk_eq_iff γ _ _).1 h3
    refine ⟨a, ha, fun l₁ x₁ hx₁ => ⟨l', ?_⟩⟩
    rw [hx] at hx₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hx₁)
    exact hx'.trans (by rw [h4])
  choose a ha hobj using key
  refine ⟨⟨f, a, ha, hobj, fun n m => ?_⟩⟩
  have hn := (hs r n.1).2 n.2
  have hm := (hs r m.1).2 m.2
  obtain ⟨_, _, -, e1, i1⟩ := hv r n.1 hn
  obtain ⟨_, _, -, e2, i2⟩ := hv r m.1 hm
  obtain ⟨_, _, -, e3, i3⟩ := hv r' (e ⟨n.1, hn⟩).1 (e ⟨n.1, hn⟩).2
  obtain ⟨_, _, -, e4, i4⟩ := hv r' (e ⟨m.1, hm⟩).1 (e ⟨m.1, hm⟩).2
  have h3 := h2 ⟨n.1, hn⟩ ⟨m.1, hm⟩
  rw [e1, e2, e3, e4] at h3
  show _ ↔ lab r' (e ⟨n.1, hn⟩).1 < lab r' (e ⟨m.1, hm⟩).1
  rw [i1, i2, i3, i4]; exact h3

namespace Link

variable (K : Link γ r r')

theorem ne (n : Occ r) : (K.a n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (K.pos n).ne'

def symm : Link γ r' r where
  e := K.e.symm
  a n := (K.a (K.e.symm n))⁻¹
  pos n := inv_pos.2 (K.pos _)
  obj n l x hx := by
    obtain ⟨⟨l₀, x₀⟩, h0⟩ := Option.isSome_iff_exists.1 (K.e.symm n).2
    obtain ⟨l', h1⟩ := K.obj _ _ _ h0
    rw [K.e.apply_symm_apply, hx] at h1
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h1)
    refine ⟨l₀, h0.trans ?_⟩
    rw [mulDec_mul γ (K.ne _) (Complex.ofReal_ne_zero.2 (inv_pos.2 (K.pos _)).ne') (conf_mul_half (K.pos _)) (conf_mul_half (inv_pos.2 (K.pos _))),
      Complex.ofReal_inv, mul_inv_cancel₀ (K.ne _), mulDec_one]
  ord n m := by rw [K.ord, K.e.apply_symm_apply, K.e.apply_symm_apply]

/-- Permute the coordinates and dilate each. -/
def move (x : Pos) : Pos :=
  (x.1, fun j => if hj : (r' j).isSome then mul (K.a (K.e.symm ⟨j, hj⟩) : ℂ)⁻¹ (x.2.1 (K.e.symm ⟨j, hj⟩).1) else pt 0, x.2.2)

theorem move_at (x : Pos) (n : Occ r) : (K.move x).2.1 (K.e n).1 = mul (K.a n : ℂ)⁻¹ (x.2.1 n.1) := by
  show (if hj : (r' (K.e n).1).isSome then _ else _) = _
  rw [dite_eq_left (K.e n).2]
  simp only [Subtype.coe_eta, K.e.symm_apply_apply]

theorem move_off (x : Pos) {j : ℕ} (hj : ¬ (r' j).isSome) : (K.move x).2.1 j = pt 0 := dite_eq_right hj

/-- Equality of points is tested on the occupied coordinates. -/
theorem move_eq {x y : Pos} (h1 : x.1 = y.1) (h2 : x.2.2 = y.2.2) (h3 : ∀ n : Occ r, mul (K.a n : ℂ)⁻¹ (x.2.1 n.1) = y.2.1 (K.e n).1)
    (h4 : ∀ j, ¬ (r' j).isSome → y.2.1 j = pt 0) : K.move x = y := by
  refine Prod.ext h1 (Prod.ext (funext fun j => ?_) h2)
  by_cases hj : (r' j).isSome
  · obtain ⟨n, hn⟩ := K.e.surjective ⟨j, hj⟩
    have e : j = (K.e n).1 := by rw [hn]
    rw [e, K.move_at]; exact h3 n
  · rw [K.move_off x hj, h4 j hj]

theorem continuous_move : Continuous K.move := by
  refine continuous_fst.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) (continuous_snd.comp continuous_snd))
  by_cases hj : (r' j).isSome
  · simp only [hj, dite_true]
    exact (continuous_mulSph (inv_ne_zero (K.ne _))).comp ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
  · simp only [hj]
    exact continuous_const

/-- The unoccupied coordinates are zero. -/
def Zer (r : RawChain (Dec hWin 1)) : Set Pos := {x | ∀ j, ¬ (r j).isSome → x.2.1 j = pt 0}

theorem symm_move {x : Pos} (hx : x ∈ Zer r) : K.symm.move (K.move x) = x := by
  refine K.symm.move_eq rfl rfl (fun n => ?_) hx
  obtain ⟨m, rfl⟩ := K.e.surjective n
  show mul (((K.a (K.e.symm (K.e m)))⁻¹ : ℝ) : ℂ)⁻¹ ((K.move x).2.1 (K.e m).1) = x.2.1 (K.e.symm (K.e m)).1
  rw [K.move_at, K.e.symm_apply_apply, mul_mul, Complex.ofReal_inv, inv_inv, mul_inv_cancel₀ (K.ne m), mul_one']

theorem move_symm {x : Pos} (hx : x ∈ Zer r') : K.move (K.symm.move x) = x := by
  refine K.move_eq rfl rfl (fun n => ?_) hx
  have h := K.symm.move_at x (K.e n)
  have h1 : K.symm.e (K.e n) = n := K.e.symm_apply_apply n
  have h2 : K.symm.a (K.e n) = (K.a n)⁻¹ := by show (K.a (K.e.symm (K.e n)))⁻¹ = _; rw [K.e.symm_apply_apply]
  rw [h1, h2] at h
  rw [h, mul_mul, Complex.ofReal_inv, inv_inv, inv_mul_cancel₀ (K.ne n), mul_one']

theorem move_origin : K.move origin = origin := K.move_eq rfl rfl (fun _ => mul_zero' _) fun _ _ => rfl

theorem move_bead (n : Occ r) (w : Sph) : K.move (beadPt (forget r) n.1 w) = beadPt (forget r') (K.e n).1 (mul (K.a n : ℂ)⁻¹ w) := by
  refine K.move_eq rfl rfl (fun m => ?_) fun j hj => ?_
  · show mul _ (if m.1 = n.1 then w else if (forget r m.1).isSome ∧ lab (forget r) m.1 < lab (forget r) n.1 then pole else pt 0) =
      if (K.e m).1 = (K.e n).1 then _ else if (forget r' (K.e m).1).isSome ∧ lab (forget r') (K.e m).1 < lab (forget r') (K.e n).1 then pole else pt 0
    by_cases h : m = n
    · subst h; simp
    · have h1 : m.1 ≠ n.1 := fun e => h (Subtype.ext e)
      have h2 : (K.e m).1 ≠ (K.e n).1 := fun e => h (K.e.injective (Subtype.ext e))
      simp only [h1, h2, occ_forget, lab_forget, m.2, (K.e m).2, true_and, K.ord, ite_false]
      split_ifs
      exacts [mul_pole _, mul_zero' _]
  · have h1 : j ≠ (K.e n).1 := fun e => hj (e ▸ (K.e n).2)
    show (if j = (K.e n).1 then _ else if (forget r' j).isSome ∧ _ then pole else pt 0) = pt 0
    rw [ite_eq_right h1, ite_eq_right fun h => hj ((occ_forget r' j).1 h.1)]

theorem move_cut (S : Set ℕ) : K.move (cutPt (forget r) S) = cutPt (forget r') {j | ∃ n : Occ r, (K.e n).1 = j ∧ n.1 ∈ S} := by
  refine K.move_eq rfl rfl (fun m => ?_) fun j hj => ?_
  · show mul _ (if (forget r m.1).isSome ∧ m.1 ∈ S then pole else pt 0) =
      if (forget r' (K.e m).1).isSome ∧ (∃ n : Occ r, (K.e n).1 = (K.e m).1 ∧ n.1 ∈ S) then pole else pt 0
    have h : (∃ n : Occ r, (K.e n).1 = (K.e m).1 ∧ n.1 ∈ S) ↔ m.1 ∈ S :=
      ⟨fun ⟨n, e, hn⟩ => by rwa [← K.e.injective (Subtype.ext e)], fun h => ⟨m, rfl, h⟩⟩
    simp only [occ_forget, m.2, (K.e m).2, true_and, h]
    split_ifs
    exacts [mul_pole _, mul_zero' _]
  · show (if (forget r' j).isSome ∧ _ then pole else pt 0) = pt 0
    exact ite_eq_right fun h => hj ((occ_forget r' j).1 h.1)

theorem prefix_move {S : Set ℕ} (hS : IsPrefix (forget r) S) : IsPrefix (forget r') {j | ∃ n : Occ r, (K.e n).1 = j ∧ n.1 ∈ S} := by
  obtain ⟨h1, i, hi, hn⟩ := hS
  refine ⟨?_, (K.e ⟨i, (occ_forget r i).1 hi⟩).1, (occ_forget r' _).2 (K.e _).2, ?_⟩
  · rintro _ j - hj ⟨n, rfl, hnS⟩ hl
    obtain ⟨m, hm⟩ := K.e.surjective ⟨j, (occ_forget r' j).1 hj⟩
    have e : j = (K.e m).1 := by rw [hm]
    subst e
    rw [lab_forget, lab_forget, ← K.ord] at hl
    exact ⟨m, rfl, h1 n.1 m.1 ((occ_forget r _).2 n.2) ((occ_forget r _).2 m.2) hnS (by rwa [lab_forget, lab_forget])⟩
  · rintro ⟨n, e, hnS⟩
    have := K.e.injective (Subtype.ext e)
    subst this; exact hn hnS

end Link

/-- The closed chain without forests. -/
theorem mem_chain {u : RawChain HField} {x : Pos} : x ∈ pts γ u (noForest γ) ↔ x = origin ∨
    (∃ i, ∃ z : ℂ, (u i).isSome ∧ 0 ≤ z.im ∧ x = beadPt u i (pt z)) ∨ ∃ S, IsPrefix u S ∧ x = cutPt u S := by
  simp [pts, noForest]

theorem chain_zer : pts γ (forget r) (noForest γ) ⊆ Link.Zer r := by
  intro x hx j hj
  have hj' : ¬ (forget r j).isSome := fun h => hj ((occ_forget r j).1 h)
  rcases mem_chain.1 hx with rfl | ⟨i, z, hi, -, rfl⟩ | ⟨S, -, rfl⟩
  · rfl
  · have h1 : j ≠ i := fun e => hj' (e ▸ hi)
    show (if j = i then _ else if (forget r j).isSome ∧ _ then pole else pt 0) = pt 0
    rw [ite_eq_right h1, ite_eq_right fun h => hj' h.1]
  · show (if (forget r j).isSome ∧ _ then pole else pt 0) = pt 0
    exact ite_eq_right fun h => hj' h.1

theorem Link.move_chain (K : Link γ r r') : MapsTo K.move (pts γ (forget r) (noForest γ)) (pts γ (forget r') (noForest γ)) := by
  intro x hx
  rcases mem_chain.1 hx with rfl | ⟨i, z, hi, hz, rfl⟩ | ⟨S, hS, rfl⟩
  · rw [K.move_origin]; exact mem_insert _ _
  · have hi' := (occ_forget r i).1 hi
    rw [K.move_bead ⟨i, hi'⟩]
    refine mem_chain.2 (Or.inr (Or.inl ⟨_, ((K.a ⟨i, hi'⟩ : ℂ))⁻¹ * z, (occ_forget r' _).2 (K.e _).2, ?_, rfl⟩))
    rw [← Complex.ofReal_inv, Complex.im_ofReal_mul]
    exact mul_nonneg (inv_pos.2 (K.pos _)).le hz
  · rw [K.move_cut]
    exact mem_chain.2 (Or.inr (Or.inr ⟨_, K.prefix_move hS, rfl⟩))

end MoT.S16RB
