import MoT.FullEK
import MoT.FullEL
import MoT.S35J3C

/-!
# Every embedding, part N: the walls of a dilated counterflow line

`wallsAll_dl`: all clauses of 1.16 on one curve pass to the dilated curve. `cv_mid`, `cv_ext`: the walls go along with the dilations of the beads.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB MoT.S13R1

variable {γ : ℝ} {c : Curve} {b : ℝ} {U : Region} {e : Side}

/-- The multiplication by a positive number is the dilation. -/
theorem mul_dl (hb : 0 < b) : mul (b : ℂ) = dilation ((⟨b, hb.le⟩ : ℝ≥0) : ℝ) := rfl

theorem inv_cast (b : ℝ) : ((b : ℂ))⁻¹ = ((b⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv b).symm

theorem half_mv (hb : 0 < b) : mul (b : ℂ) '' half = half := half_mul hb

theorem isWall_mv (hb : 0 < b) {w : Curve} (h : IsWall c e w) : IsWall (c.map (mul (b : ℂ))) e (w.map (mul (b : ℂ))) :=
  S35J3.isWall_dl (s := ⟨b, hb.le⟩) hb h

theorem wall_mv (hb : 0 < b) (h : ∃ w, IsWall c e w) : wall (c.map (mul (b : ℂ))) e = (wall c e).map (mul (b : ℂ)) :=
  S35J3.wall_dl (s := ⟨b, hb.le⟩) hb h

theorem ray_mv (hb : 0 < b) (e : Side) : (rayCurve e).map (mul (b : ℂ)) = rayCurve e := S35J3.ray_dl (s := ⟨b, hb.le⟩) hb e

theorem outer_mv (hb : 0 < b) (h : Outer c e U) : Outer (c.map (mul (b : ℂ))) e (mul (b : ℂ) '' U) := S35J3.outer_dl (s := ⟨b, hb.le⟩) hb h

theorem back_mv (hb : 0 < b) (c : Curve) : (c.map (mul (b : ℂ))).map (mul ((b⁻¹ : ℝ) : ℂ)) = c := by
  rw [← inv_cast]; exact map_cancel (Complex.ofReal_ne_zero.2 hb.ne') c

theorem im_back (hb : 0 < b) (U : Region) : mul (b : ℂ) '' (mul ((b⁻¹ : ℝ) : ℂ) '' U) = U := by
  rw [← inv_cast]; exact im_cancel (Complex.ofReal_ne_zero.2 hb.ne') U

theorem outer_iff (hb : 0 < b) : Outer (c.map (mul (b : ℂ))) e U ↔ Outer c e (mul ((b⁻¹ : ℝ) : ℂ) '' U) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := outer_mv (inv_pos.2 hb) h
    rwa [back_mv hb] at this
  · have := outer_mv hb h
    rwa [im_back hb] at this

theorem ext_mv (hb : 0 < b) (h : ∃ w, IsWall c e w) (t : Side) :
    extWalls e (fun _ => c.map (mul (b : ℂ))) t = (extWalls e (fun _ => c) t).map (mul (b : ℂ)) := by
  unfold extWalls
  split_ifs
  exacts [(ray_mv hb e).symm, wall_mv hb h]

/-- The pieces between the dilated walls. -/
theorem piece_iff (hb : 0 < b) {A A' : Side → Curve} (hA : ∀ s, A' s = (A s).map (mul (b : ℂ))) :
    (∃ p, IsPiece half A' p ∧ p.U = U) ↔ ∃ p, IsPiece half A p ∧ p.U = mul ((b⁻¹ : ℝ) : ℂ) '' U := by
  have hn := Complex.ofReal_ne_zero.2 hb.ne'
  have hb' := inv_pos.2 hb
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨_, isPiece_mv (Complex.ofReal_ne_zero.2 hb'.ne') (half_mv hb') (fun s => by rw [hA, back_mv hb]) hp, rfl⟩
  · rintro ⟨p, hp, e⟩
    exact ⟨_, isPiece_mv hn (half_mv hb) hA hp, by show mul (b : ℂ) '' p.U = U; rw [e, im_back hb]⟩

theorem comp_iff (hb : 0 < b) : IsComp (half \ (c.map (mul (b : ℂ))).trace) U ↔ IsComp (half \ c.trace) (mul ((b⁻¹ : ℝ) : ℂ) '' U) := by
  have key : ∀ {b : ℝ} (hb : 0 < b) {c : Curve} {U : Region}, IsComp (half \ c.trace) U →
      IsComp (half \ (c.map (mul (b : ℂ))).trace) (mul (b : ℂ) '' U) := fun {b} hb {c U} h => by
    have hn := Complex.ofReal_ne_zero.2 hb.ne'
    have h1 := isComp_mul hn h
    rwa [mul_sdiff hn, half_mv hb, ← (tmC_moved hn c).trace] at h1
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have := key (inv_pos.2 hb) h
    rwa [back_mv hb] at this
  · have := key hb h
    rwa [im_back hb] at this

/-- **All clauses of 1.16 on one curve pass to the dilated curve.** -/
theorem wallsAll_dl (hb : 0 < b) (h : WallsAll c) : WallsAll (c.map (mul (b : ℂ))) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hb' := inv_pos.2 hb
  have hn' : ((b⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb'.ne'
  have hw : ∀ s, wall (c.map (mul (b : ℂ))) s = (wall c s).map (mul (b : ℂ)) := fun s => wall_mv hb (h1 s).exists
  have hq : ∀ {p}, IsPiece half (wall (c.map (mul (b : ℂ)))) p → ∃ q, IsPiece half (wall c) q ∧ q.U = mul ((b⁻¹ : ℝ) : ℂ) '' p.U :=
    fun {p} hp => (piece_iff hb hw).1 ⟨p, hp, rfl⟩
  refine ⟨fun s => ?_, fun s U => ?_, fun U hU => ?_⟩
  · obtain ⟨w, hw, hu⟩ := h1 s
    refine ⟨_, isWall_mv hb hw, fun w' hw' => ?_⟩
    have := isWall_mv hb' hw'
    rw [back_mv hb] at this
    rw [← hu _ this]
    have h4 := back_mv hb' w'
    rw [inv_inv] at h4; exact h4.symm
  · rw [outer_iff hb, h2, piece_iff hb (ext_mv hb (h1 s).exists)]
  · obtain ⟨a1, a2, a3⟩ := h3 _ ((comp_iff hb).1 hU)
    simp only [outer_iff hb]
    refine ⟨a1.imp_right (Or.imp_right ?_), a2, fun p hp hUp => ?_⟩
    · rintro ⟨q, hq, hs⟩
      obtain ⟨p, hp, e⟩ := (piece_iff (U := mul (b : ℂ) '' q.U) hb hw).2 ⟨q, hq, by rw [← inv_cast]; exact (by
        rw [image_image]; simp only [mul_inv_left (Complex.ofReal_ne_zero.2 hb.ne'), image_id'])⟩
      refine ⟨p, hp, ?_⟩
      rw [e, ← im_back hb U]; exact image_mono hs
    · obtain ⟨q, k1, k2⟩ := hq hp
      obtain ⟨k3, k4⟩ := a3 q k1 (by rw [k2]; exact image_mono hUp)
      refine ⟨k3, fun p' hp' hUp' => ?_⟩
      obtain ⟨q', k5, k6⟩ := hq hp'
      have := k4 q' k5 (by rw [k6]; exact image_mono hUp')
      rw [k6, k2] at this
      exact (mul_inj hn').image_injective this

/-! ## The walls of the beads -/

/-- Every curve of the chain has its two walls. -/
def Walled (r : RawChain (Dec hWin 1)) : Prop := ∀ i l h c, r i = some (l, h, c) → ∀ s, ∃ w, IsWall (c 0) s w

variable {r r' : RawChain (Dec hWin 1)}

theorem cv_mid (L : Lnk γ r r') (hL : ∀ m, ∃ a : ℝ, 0 < a ∧ L.a m = a) (h : Walled r) : L.Cv midWalls := by
  rintro m l ⟨g, c⟩ e s
  obtain ⟨a, ha, e1⟩ := hL m
  show wall ((c 0).map (mul (L.a m)⁻¹)) s = _
  rw [e1, inv_cast]; exact wall_mv (inv_pos.2 ha) (h _ _ _ _ e s)

theorem cv_ext (L : Lnk γ r r') (hL : ∀ m, ∃ a : ℝ, 0 < a ∧ L.a m = a) (h : Walled r) (t : Side) : L.Cv (extWalls t) := by
  rintro m l ⟨g, c⟩ e s
  obtain ⟨a, ha, e1⟩ := hL m
  show (if s = t then rayCurve t else wall ((c 0).map (mul (L.a m)⁻¹)) t) = (if s = t then rayCurve t else wall (c 0) t).map (mul (L.a m)⁻¹)
  rw [e1, inv_cast]
  split_ifs
  exacts [(ray_mv (inv_pos.2 ha) t).symm, wall_mv (inv_pos.2 ha) (h _ _ _ _ e t)]

/-- What holds for the curves of a chain and passes to dilated curves holds in every presentation. -/
theorem curves_back {q : Curve → Prop} (hq : ∀ c b, 0 < b → q c → q (c.map (mul ((b : ℝ) : ℂ)))) (L : Lnk γ r r')
    (hL : ∀ m, ∃ a : ℝ, 0 < a ∧ L.a m = a) (h : ∀ i l g c, r i = some (l, g, c) → q (c 0)) : ∀ i l g c, r' i = some (l, g, c) → q (c 0) := by
  intro i l g c hi
  obtain ⟨k, hk⟩ := L.e.surjective ⟨i, by rw [hi]; rfl⟩
  obtain ⟨⟨l₀, g₀, c₀⟩, ex⟩ := Option.isSome_iff_exists.1 k.2
  obtain ⟨l₁, e1⟩ := L.obj k l₀ _ ex
  rw [show (L.e k).1 = i from congrArg Subtype.val hk, hi] at e1
  have e2 : c = (mulDec γ (L.a k) (g₀, c₀)).2 := congrArg Prod.snd (Prod.mk.inj (Option.some.inj e1)).2
  obtain ⟨a, ha, e3⟩ := hL k
  rw [e2]
  show q ((c₀ 0).map (mul (L.a k)⁻¹))
  rw [e3, inv_cast]; exact hq _ _ (inv_pos.2 ha) (h _ _ _ _ ex)

end MoT.Full
