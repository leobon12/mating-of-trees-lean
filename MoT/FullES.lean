import MoT.FullER
import MoT.S28K1Def

/-!
# Every embedding, part S: one lift with its two walls, under a complex factor

`oneLift_mv`: the lift, the walls, the band between them and its components all move by the translation `log b`. `ConeAll`, `coneAll_mv`: the clauses of 1.17 on
one curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.For MoT.S16RB MoT.S28K1

variable {b : ℂ} {c : Curve} {ℓ : ℝ → ℂ} {v : Side → ℝ → ℂ}

/-- The translation by `log b`. -/
def sh (b : ℂ) (z : ℂ) : ℂ := z + Complex.log b

theorem sh_inj (b : ℂ) : Function.Injective (sh b) := fun _ _ h => add_right_cancel h

theorem proj_sh (hb : b ≠ 0) (z : ℂ) : proj (sh b z) = mul b (proj z) := by
  show pt (Complex.exp (z + Complex.log b)) = pt (b * Complex.exp z)
  rw [Complex.exp_add, Complex.exp_log hb, mul_comm]

theorem proj_im (hb : b ≠ 0) (U : Set ℂ) : proj '' (sh b '' U) = mul b '' (proj '' U) := by
  rw [image_image, image_image]; exact image_congr fun z _ => proj_sh hb z

theorem comp_sh {A U : Set ℂ} (h : IsComp (sh b '' A) U) : ∃ U₀, IsComp A U₀ ∧ U = sh b '' U₀ := by
  obtain ⟨_, ⟨z, hz, rfl⟩, rfl⟩ := h
  exact ⟨_, ⟨z, hz, rfl⟩, comp_add A z _⟩

theorem compl_sh (A : Set ℂ) : (sh b '' A)ᶜ = sh b '' Aᶜ := (image_compl_eq (Equiv.addRight (Complex.log b)).bijective).symm

theorem bounded_sh {U : Set ℂ} (h : Bornology.IsBounded U) : Bornology.IsBounded (sh b '' U) :=
  (IsometryEquiv.addRight (Complex.log b)).isometry.lipschitzWith.isBounded_image h

/-- The walls exist, are unique, and the curve goes from `0` to `∞`. -/
structure ConeRun (c : Curve) : Prop where
  walls : ∀ s, ∃! w, IsConeWall c s w
  zero : c.run 0 = pt 0
  one : c.run 1 = pole

theorem ConeRun.mv (h : ConeRun c) (hb : b ≠ 0) : ConeRun (c.map (mul b)) :=
  ⟨fun s => ⟨_, coneWall_unique hb h.zero h.one h.walls s⟩, (run_ends hb h.zero h.one).1, (run_ends hb h.zero h.one).2⟩

theorem ConeRun.wall (h : ConeRun c) (hb : b ≠ 0) (s : Side) : coneWall (c.map (mul b)) s = (coneWall c s).map (mul b) :=
  coneWall_mv hb h.zero h.one h.walls s

theorem plane_mv (hb : b ≠ 0) : mul b '' planeRegion = planeRegion := plane_mul hb

theorem trace_mv (hb : b ≠ 0) (c : Curve) : (c.map (mul b)).trace = mul b '' c.trace := (tmC_moved hb c).trace

theorem off_mv (hb : b ≠ 0) (c : Curve) : mul b '' (planeRegion \ c.trace) = planeRegion \ (c.map (mul b)).trace := by
  rw [mul_sdiff hb, plane_mv hb, trace_mv hb]

/-- The pieces of the moved sector. -/
theorem piece_iffC (hb : b ≠ 0) {K K' U : Region} (hK : mul b '' K = K') {A A' : Side → Curve} (hA : ∀ s, A' s = (A s).map (mul b)) :
    (∃ p, IsPiece K' A' p ∧ p.U = U) ↔ ∃ p, IsPiece K A p ∧ p.U = mul b⁻¹ '' U := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨_, isPiece_mv (inv_ne_zero hb) ?_ (fun s => by rw [hA, map_cancel hb]) hp, rfl⟩
    rw [← hK]; have := im_cancel (inv_ne_zero hb) K; rwa [inv_inv] at this
  · rintro ⟨p, hp, e⟩
    exact ⟨_, isPiece_mv hb hK hA hp, by show mul b '' p.U = U; rw [e, im_cancel hb]⟩

/-- The lifts of the moved walls. -/
def upV (b : ℂ) (c : Curve) (v : Side → ℝ → ℂ) (s : Side) : ℝ → ℂ := upL b (tmC b (coneWall c s)) (v s)

theorem image_upV (hb : b ≠ 0) (s : Side) : upV b c v s '' Ioo 0 1 = sh b '' (v s '' Ioo 0 1) := image_upL (tmC_moved hb (coneWall c s))

theorem image_up (hb : b ≠ 0) : upL b (tmC b c) ℓ '' Ioo 0 1 = sh b '' (ℓ '' Ioo 0 1) := image_upL (tmC_moved hb c)

theorem band_up (hb : b ≠ 0) (hℓ : LowOver ℓ) : band (upL b (tmC b c) ℓ) (upV b c v) = sh b '' band ℓ v := by
  have e : ∀ s, beyond (upL b (tmC b c) ℓ) s = sh b '' beyond ℓ s := fun s => beyond_upL (tmC_moved hb c) hℓ s
  ext z
  obtain ⟨x, rfl⟩ : ∃ x, sh b x = z := ⟨z - Complex.log b, sub_add_cancel z _⟩
  rw [(sh_inj b).mem_set_image]
  refine forall_congr' fun s => ?_
  rw [e, image_upV hb, (sh_inj b).mem_set_image, (sh_inj b).mem_set_image]

/-- **The lift with its walls goes along with the factor.** -/
theorem oneLift_mv (hb : b ≠ 0) (h : ConeRun c) (H : OneLift c ℓ v) : OneLift (c.map (mul b)) (upL b (tmC b c) ℓ) (upV b c v) := by
  have hℓ := lowOver H.lift h.zero h.one
  have hT := tmC_moved hb c
  have P := fun s => upL_props (tmC_moved hb (coneWall c s)) (H.wall s) (H.simple s) (H.start s) (H.finish s)
  have hw := h.wall hb
  have hc : (upL b (tmC b c) ℓ '' Ioo 0 1)ᶜ = sh b '' (ℓ '' Ioo 0 1)ᶜ := by rw [image_up hb, compl_sh]
  have hB := band_up (c := c) (v := v) hb hℓ
  refine ⟨lift_move hT H.lift, fun s => by rw [hw]; exact (P s).1, fun s => (P s).2.1, fun s => (P s).2.2.1, fun s => (P s).2.2.2, fun s => ?_,
    fun U hU hne => ?_, ?_, fun U hU => ?_, fun p hp => ?_⟩
  · rw [frontier_upL hT hℓ, H.frontier, image_upV hb]; rfl
  · rw [hc] at hU
    obtain ⟨U₀, h1, rfl⟩ := comp_sh hU
    obtain ⟨h2, h3⟩ := H.bounded U₀ h1 fun s e => hne s (by rw [beyond_upL hT hℓ, e]; rfl)
    exact ⟨bounded_sh h2, by rw [hB]; exact image_mono h3⟩
  · rw [hB]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ e
    rw [proj_sh hb, proj_sh hb] at e
    rw [H.inj hx hy (mul_inj hb e)]
  · rw [hB] at hU
    obtain ⟨U₀, h1, rfl⟩ := comp_sh hU
    obtain ⟨h2, h3⟩ := H.comp U₀ h1
    refine ⟨bounded_sh h2, (piece_iffC hb (plane_mv hb) hw).2 ?_⟩
    obtain ⟨p, hp, e⟩ := h3
    refine ⟨p, hp, ?_⟩
    rw [proj_im hb, e]
    have := im_cancel (inv_ne_zero hb) (proj '' U₀)
    rw [inv_inv] at this; exact this.symm
  · obtain ⟨q, hq, e⟩ := (piece_iffC hb (plane_mv hb) hw).1 ⟨p, hp, rfl⟩
    obtain ⟨U₀, h1, h2⟩ := H.piece q hq
    refine ⟨sh b '' U₀, ?_, ?_⟩
    · rw [hB]
      obtain ⟨z, hz, rfl⟩ := h1
      exact ⟨sh b z, mem_image_of_mem _ hz, (comp_add _ z _).symm⟩
    · rw [proj_im hb, ← h2, e, im_cancel hb]

/-- The clauses of 1.17 on one curve: the walls come from one lift, and the pieces are all components of their complement. -/
def ConeAll (c : Curve) : Prop := (∃ ℓ v, OneLift c ℓ v) ∧
  ∀ U, IsComp (planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace)) U →
    (∃ p, IsPiece planeRegion (coneWall c) p ∧ p.U = U) ∨ ∃ p, IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p ∧ p.U = U

theorem coneAll_mv (hb : b ≠ 0) (h : ConeRun c) (H : ConeAll c) : ConeAll (c.map (mul b)) := by
  obtain ⟨⟨ℓ, v, h1⟩, h2⟩ := H
  have hw := h.wall hb
  refine ⟨⟨_, _, oneLift_mv hb h h1⟩, fun U hU => ?_⟩
  rw [piece_iffC hb (plane_mv hb) hw, piece_iffC hb (off_mv hb c) (A := fun t => coneWall c t.opp) fun s => hw _]
  refine h2 _ ?_
  have h3 := isComp_mul (inv_ne_zero hb) hU
  have e : planeRegion \ ((coneWall (c.map (mul b)) .left).trace ∪ (coneWall (c.map (mul b)) .right).trace) =
      mul b '' (planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace)) := by
    rw [mul_sdiff hb, plane_mv hb, image_union, hw, hw, trace_mv hb, trace_mv hb]
  have h4 := im_cancel (inv_ne_zero hb) (planeRegion \ ((coneWall c .left).trace ∪ (coneWall c .right).trace))
  rw [inv_inv] at h4
  rwa [e, h4] at h3

end MoT.Full
