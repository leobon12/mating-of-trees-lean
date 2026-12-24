import MoT.S28K1Q

/-!
# Piece 28.K1, proof, part 19: the threshold `W = w`

At the threshold the left wall is the next sheet of the right wall (`Dat.touch`); then clause 4 of `banks_and_middle`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N77_2Fin (proper_deck)

variable {a c : Passage} {T : Set Lens} {B : Lens → Curve} {φ : Lens → ℝ → ℝ} {S : ℝ → ℂ} {e i ec ic ea ia : ℝ → ℝ}

/-- The image of a wall of one lift is a line of the same sheet. -/
theorem Dat.wall_range (D : Dat a c T B φ S e i ec ic ea ia) {ℓ : ℝ → ℂ} {v : Side → ℝ → ℂ} (h : OneLift (out S) ℓ v) :
    ∃ n : ℤ, ∀ s, v s '' Ioo 0 1 = range (deck n ∘ (lin a c s).pos) := by
  have H := D.run
  have hO := D.ock
  obtain ⟨n, hn⟩ := lift_deck (hO.isLift H.cS) h.lift
  have H' := H.deck (m := n) (a' := a.translate n) (c' := c.translate n) ⟨rfl, rfl, rfl⟩ ⟨rfl, rfl, rfl⟩
    (B' := fun l => B (N36_2Fin.dl l (-n))) fun l _ => by rw [dl_neg]
  refine ⟨n, fun s => ?_⟩
  have h2 := beyond_run H' (image_deck hn hO.image_olift) s
  rw [← h.frontier s, h2.1, h2.2, lin_deck]

/-- **The two walls at the threshold.** -/
theorem Dat.touch (D : Dat a c T B φ S e i ec ic ea ia) (h : c.pos = deck 1 ∘ a.pos) : coneWall (out S) .left = coneWall (out S) .right ∧
    (∀ ℓ v, OneLift (out S) ℓ v → ∀ t ∈ Ioo (0 : ℝ) 1, v .left t = v .right t + 2 * π * Complex.I) ∧
    ∀ p, ¬ IsPiece (planeRegion \ (out S).trace) (fun t => coneWall (out S) t.opp) p := by
  have la := D.run.str.la
  have hw := coneWall_out D.run
  have e1 : pj c = pj a := by
    refine Eq.trans ?_ (pj_deck la 1)
    show (Passage.packedLine c).map expPacked = (Passage.packedLine (a.translate 1)).map expPacked
    unfold Passage.packedLine
    rw [h]; rfl
  have e2 : coneWall (out S) .left = coneWall (out S) .right := by rw [hw]; exact e1
  refine ⟨e2, fun ℓ v H t ht => ?_, fun p hp => ?_⟩
  · obtain ⟨m, hm⟩ := D.wall_range H
    have h1 := H.wall .right
    rw [← e2] at h1
    obtain ⟨n, hn⟩ := lift_deck h1 (H.wall .left)
    have r1 : v .left '' Ioo 0 1 = range (deck (m + 1) ∘ a.pos) := by
      rw [hm .left]; show range (deck m ∘ c.pos) = _; rw [h, deck_deck]
    have r2 : v .left '' Ioo 0 1 = range (deck (n + m) ∘ a.pos) := by
      rw [image_congr hn, ← image_image (deck n) (v .right), hm .right, ← range_comp]
      show range (deck n ∘ deck m ∘ a.pos) = _; rw [deck_deck]
    have h3 : Shr a.pos (deck (n - 1) ∘ a.pos) := by
      have h4 : Shr (deck (m + 1) ∘ a.pos) (deck (n + m) ∘ a.pos) := ⟨0, 1, zero_lt_one, by rw [← r2, r1]; exact image_subset_range _ _⟩
      have h5 := h4.deck (-(m + 1))
      rw [deck_deck, deck_deck, neg_add_cancel, N29_5Fin.deck_zero_comp, show -(m + 1) + (n + m) = n - 1 by ring] at h5
      exact h5
    have h4 : n = 1 := by
      by_contra h0
      exact D.sec.na (n - 1) (fun h => h0 (by omega)) h3
    rw [hn t ht, h4]
    simp only [IGBlueprint.deck, fullTurn]; push_cast; ring
  · rw [hw] at hp
    obtain ⟨U, ⟨z, hz, -⟩, -⟩ := D.rest_comp hp
    rw [band2_empty D.sec (o := OrderIso.refl ℝ) h] at hz
    exact hz

variable {γ W : ℝ} {p : Seed}

/-- **Clause 4.** -/
theorem clause4 (H : Prm γ W p) (hW : W = midW γ) : ∀ᵐ c ∂curveLaw γ W, coneWall c .left = coneWall c .right ∧
    (∀ ℓ v, OneLift c ℓ v → ∀ t ∈ Ioo (0 : ℝ) 1, v .left t = v .right t + 2 * π * Complex.I) ∧
    ∀ p, ¬ IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p := by
  have := N40_4Fin.prob_wp H.sec
  have hE := eta_law H
  rw [← hE.2]
  refine N26_1Fin.ae_push (N40_4Fin.stdAe_wp (N21_2.seed_r_pos H.sec.2.2.1)) hE.1 (q := fun c => coneWall c .left = coneWall c .right ∧
    (∀ ℓ v, OneLift c ℓ v → ∀ t ∈ Ioo (0 : ℝ) 1, v .left t = v .right t + 2 * π * Complex.I) ∧
    ∀ p, ¬ IsPiece (planeRegion \ c.trace) (fun t => coneWall c t.opp) p) ?_
  filter_upwards [real_ae H.nar H.sec, sec_ae H.sec] with x ⟨T, φ, S, e, i, ec, ic, ea, ia, R⟩ hx
  rw [R.eta_eq]
  exact R.dat.touch (hx.2.2 (by rw [H.r, H.s, hW]))

end MoT.S28K1
