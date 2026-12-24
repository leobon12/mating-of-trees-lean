import MoT.S31B1O
import MoT.S31B1G
import MoT.S31B1N

/-!
# Piece 31.B1, part P: the forests after `T` are the shifted forests (deterministic)

`Restart.times`: the clock after `T`. `Restart.pair`: a bead of the chain at `T` and its twin in a later half, with the times of the two contours.
`Restart.forests`: the forests of the chain at `T` are the shifted forests of the chain at `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc (coord)
open MoT.For MoT.Lev MoT.Sk28 MoT.Sk31 MoT.Pf.S02_B6b

variable {γ β : ℝ} {κ : ℝ≥0} {B : FSurf γ × FSurf γ → Chain (DBead γ 1)} {R : Pth → Chain (DBead γ 1)} {u : ℝ≥0} {h : PlaneField} {η : ℝ → ℂ}
  {block : ℝ → ℝ → Dec hWin 1} {emb : ℝ → ℝ → ℂ → ℂ} {mark : Side → ℝ → ℝ → RDisk γ} {z : Pth} {ℓ : ℝ≥0 → ℝ≥0} {T : ℝ≥0}
  {m₀ m' : RawChain (Dec hWin 1)} {φ : Side → Pos → Pos} {k : ℕ} {g d v : ℝ≥0} {s : Side}

theorem after_zero (h : z 0 = 0) : after z 0 = z ∧ afterC 0 z = z := by
  have e : after z 0 = z := by funext t; unfold after; rw [h, zero_add, sub_zero]
  exact ⟨e, ContinuousMap.ext fun t => congrFun e t⟩

theorem invR_mem {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (hl : IsClock F l) (x : ℝ≥0) : invR l x ∈ F := (hl.supp _).2 fun ε hε => by
  rcases (zero_le : 0 ≤ invR l x).eq_or_lt with e | e
  · obtain ⟨q, h2, h3⟩ := exists_lt_of_csInf_lt (hl.top.eventually_gt_atTop _).exists (show sInf {t | x < l t} < invR l x + ε from lt_add_of_pos_right _ hε)
    rw [show invR l x - ε = 0 from by rw [← e, zero_tsub], hl.zero]
    exact (zero_le.trans_lt h2).trans_le (hl.mono h3.le)
  · obtain ⟨q, h2, h3⟩ := exists_lt_of_csInf_lt (hl.top.eventually_gt_atTop _).exists (show sInf {t | x < l t} < invR l x + ε from lt_add_of_pos_right _ hε)
    exact (le_of_lt_invR' (tsub_lt_self e hε)).trans_lt (lt_of_lt_of_le h2 (hl.mono h3.le))

theorem not_bdd {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (hl : IsClock F l) : ¬ BddAbove F := fun ⟨M, hM⟩ => by
  have h1 := hl.mono (hM (invR_mem hl (l M + 1)))
  rw [l_invR hl] at h1
  exact not_lt.2 h1 (lt_add_one _)

/-- The clock after `T`. -/
theorem Restart.times (H : Restart γ β κ B R u h η block emb mark z ℓ T) : ∃ l, IsClock (ancFree (after z T)) l ∧ GapClock β (ancFree (after z T)) l ∧
    (∀ v, T + invR l (κ * v) = invR ℓ (κ * (u + v))) ∧ ∀ v, 0 < κ * v → T + invL l (κ * v) = invL ℓ (κ * (u + v)) := by
  have hT : T ∈ ancFree z := H.time ▸ invR_mem H.clock _
  have hlT : ℓ T = κ * u := by rw [H.time, l_invR H.clock]
  obtain ⟨l, h1, h2, -⟩ := H.canT.laid
  have h3 := gapClock_shift H.gaps H.clock.mono hT
  rw [free_restart hT H.canT.acc] at h3
  have e : l = fun t => ℓ (T + t) - ℓ T := gapClock_unique h2 h3
  refine ⟨l, h1, h2, fun v => ?_, fun v hv => ?_⟩
  · rw [invR_split H.clock.mono H.clock.top (a := T) (w := κ * (u + v)) (by rw [hlT]; gcongr; exact le_self_add), e, hlT, mul_add, add_tsub_cancel_left]
  · rw [invL_split H.clock.mono H.clock.top (a := T) (w := κ * (u + v)) (by rw [hlT, mul_add]; exact lt_add_of_pos_right _ hv), e, hlT, mul_add,
      add_tsub_cancel_left]

/-- A bead of the chain at `T`, and its twin in the half which begins at `a > T`. -/
structure Pair (γ : ℝ) (κ : ℝ≥0) (R : Pth → Chain (DBead γ 1)) (h : PlaneField) (η : ℝ → ℂ) (block : ℝ → ℝ → Dec hWin 1) (emb : ℝ → ℝ → ℂ → ℂ)
    (mark : Side → ℝ → ℝ → RDisk γ) (z : Pth) (T a g d : ℝ≥0) (l l' : ℝ≥0 → ℝ≥0) (m m' : RawChain (Dec hWin 1)) (φ φ' : Side → Pos → Pos) (k k' : ℕ)
    (p : Dec hWin 1) (n c : ℝ) (b : ℝ≥0) (θ θ' : ℝ≥0 → ℝ) (S : ℝ≥0 → ℝ≥0 → Prop) : Prop where
  later : Later γ κ R h η block emb mark z a (T + g) (T + d) l' m' φ' k' n c
  le : a ≤ T + g
  bpos : 0 < b
  dec : mulDec γ (c : ℂ) (block (T + g : ℝ≥0) (T + d : ℝ≥0)) = mulDec γ ((b : ℝ) : ℂ) p
  twin : Twin γ m (forestsOf γ m) φ k m' (forestsOf γ m') φ' k' b⁻¹ p.1 (mulDec γ ((b : ℝ) : ℂ) p).1 (p.2 0) ((mulDec γ ((b : ℝ) : ℂ) p).2 0) θ θ' S
  right : ∀ v v', S v v' → T + invR l (κ * v) = a + invR l' (κ * v')
  left : ∀ v v', S v v' → T + invL l (κ * v) = a + invL l' (κ * v')

theorem Restart.pair (hκ : 0 < κ) (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (H : Restart γ β κ B R u h η block emb mark z ℓ T) {l : ℝ≥0 → ℝ≥0}
    (hm : beads γ m' = R (afterC T z)) (hl : IsClock (ancFree (after z T)) l) (hl' : GapClock β (ancFree (after z T)) l)
    (L : Laid γ κ (after z T) l m' φ) {n : ℝ} {p : Dec hWin 1} (hp : m' k = some (n, p))
    (b : BeadOf γ (after z T) (fun v => invR l (κ * v)) m' φ k g d) :
    ∃ a l' m φ' k' n' c b θ θ' S, T < a ∧ Pair γ κ R h η block emb mark z T a g d l l' m' m φ φ' k k' p n' c b θ θ' S := by
  have hg0 : 0 < g := pos_iff_ne_zero.2 fun e => by
    obtain ⟨v, hv, h4, h5⟩ := H.canT.acc d (e ▸ b.gap.lt)
    exact b.gap.empty v ⟨e ▸ h4, h5⟩ hv
  obtain ⟨N, h1, h2⟩ := (ae_later H b.gap hg0).exists
  have hgd : T + g ≤ T + d := add_le_add_right b.gap.lt.le _
  obtain ⟨l', φ', k', n', c, c1, c2, W⟩ := exists_later H (.inr ⟨N, rfl⟩) (H.canN N) h2.le hgd (gap_after h1.le h2.le b.gap)
    (S05M5.psi_spec (H.canN N).neat).1
  have h3 := (H.bead_class hm hl hl' L hp b).trans ((DBead.mk_eq_iff γ _ _).2 ⟨c, W.pos, rfl⟩)
  obtain ⟨b', hb, h4⟩ := (DBead.mk_eq_iff γ _ _).1 h3
  lift b' to ℝ≥0 using hb.le
  have hb' : 0 < b' := NNReal.coe_pos.1 hb
  obtain ⟨θ, θ', S, tw⟩ := exists_twin L W.laid hb' hp (h4 ▸ W.dec)
  have r1 : T + g - T ∈ simMin (after z T) := by rw [add_tsub_cancel_left]; exact b.gap.left
  have A := agree_free (z := z) (lt_add_of_pos_right T hg0) h2 r1 (record_later h1.le h2.le r1)
  have hst : ∀ v v', S v v' → κ * v + l' (T + g - dy N T) = κ * v' + l g := fun v v' hS => tw.start hκ hγ L W.laid b W.bead hS
  refine ⟨dy N T, l', _, φ', k', n', c, b', θ, θ', S, h1, W, h2.le, hb', h4, tw, fun v v' hS => ?_, fun v v' hS => ?_⟩
  · have h5 := start_low L b tw.run₁ (tw.link.mem _ _ hS).1
    have h6 := A.invR hl' hl c2 c1 (w := κ * v) (by rwa [add_tsub_cancel_left])
    rw [add_tsub_cancel_left] at h6
    rw [h6]
    congr 2
    rw [tsub_add_eq_add_tsub h5, hst v v' hS, add_tsub_cancel_right]
  · have hv := (tw.link.mem _ _ hS).1
    have h5 : l g < κ * v := by
      obtain ⟨x, h7, h8⟩ := exists_between hv.1
      obtain ⟨v₀, rfl⟩ := tw.run₁.surj ⟨h7.le, (h8.trans hv.2).le⟩
      exact (start_low L b tw.run₁ ⟨h7, h8.trans hv.2⟩).trans_lt (mul_lt_mul_of_pos_left (tw.run₁.mono.reflect_lt h8) hκ)
    have h6 := A.invL hl' hl c2 c1 (w := κ * v) (by rwa [add_tsub_cancel_left])
    rw [add_tsub_cancel_left] at h6
    rw [h6]
    congr 2
    rw [tsub_add_eq_add_tsub h5.le, hst v v' hS, add_tsub_cancel_right]

/-- **The forests after `T` are the shifted forests.** -/
theorem Restart.forests (hκ : 0 < κ) (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (H : Restart γ β κ B R u h η block emb mark z ℓ T)
    (hm₀ : beads γ m₀ = R z) (hm : beads γ m' = R (afterC T z)) (s : Side) : forestsOf γ m' s = shiftForest u (forestsOf γ m₀ s) := by
  obtain ⟨l, h1, h2, h3, h4⟩ := H.times
  obtain ⟨l₁, k1, k2, k3⟩ := H.canT.laid
  obtain rfl : l₁ = l := gapClock_unique k2 h2
  obtain ⟨hP, φ, L, -⟩ := k3 m' hm
  obtain ⟨z0, z0'⟩ := after_zero H.can.zero
  have K₀ := H.half 0 (.inl rfl) ℓ (by rw [z0]; exact H.clock) (by rw [z0]; exact H.gaps) m₀ (by rw [z0']; exact hm₀)
  have hP₀ : ∀ s v, (forestsOf γ m₀ s).path v = coord s (z (invR ℓ (κ * v))) := fun s v => by rw [K₀.path, z0]
  have hz : Continuous z := z.continuous
  have hzT : Continuous (after z T) := (afterC T z).continuous
  have hpath : ∀ s v, (forestsOf γ m' s).path v = (forestsOf γ m₀ s).path (u + v) - (forestsOf γ m₀ s).path u := fun s v => by
    rw [hP, hP₀, hP₀, ← h3, ← H.time]; exact coord_sub s _ _
  have hfun : (forestsOf γ m' s).path = fun v => (forestsOf γ m₀ s).path (u + v) - (forestsOf γ m₀ s).path u := funext (hpath s)
  have hdisk : ∀ v ∈ Lev.jumps (forestsOf γ m' s).path, (forestsOf γ m' s).disk v = (forestsOf γ m₀ s).disk (u + v) := fun v hv => by
    obtain ⟨g1, g2, hv0⟩ := jump_gap hzT h1 hκ (hP s) hv
    have hκv : 0 < κ * v := mul_pos hκ hv0
    -- the jump of the first forest
    have hv₀ : u + v ∈ Lev.jumps (forestsOf γ m₀ s).path := by
      show 0 < Lev.jump (forestsOf γ m₀ s).path (u + v)
      unfold Lev.jump
      rw [left_path hz H.clock hκ (show 0 < u + v from add_pos_of_nonneg_of_pos zero_le hv0) (hP₀ s), hP₀, ← h3, ← h4 v hκv]
      have g1' : coord s (z (T + invL l₁ (κ * v)) - z T) < coord s (z (T + invR l₁ (κ * v)) - z T) := g1
      rw [coord_sub, coord_sub] at g1'; linarith
    -- the bead of the jump and its twin
    obtain ⟨k, U, G, J⟩ := exists_jm L.weld L.fair hv
    obtain ⟨n, hf, c, hp, -⟩ := id J.bead
    have hk : (m' k).isSome := by rw [hp]; rfl
    obtain ⟨g, d, b⟩ := L.bead k hk
    obtain ⟨a, l', m, φ', k', n', c', b', θ, θ', S, ha, Q⟩ := H.pair hκ hγ hm h1 h2 L hp b
    have hin := jump_inside hκ hzT L hP hk b Q.twin.run₁ J
    obtain ⟨s', v', U', G₁, G₂, J₁, J₂, hS⟩ := jump_match Q.twin hv hin
    have hd := Q.twin.disk J₁ J₂ hS
    have hR := Q.right v v' hS
    have hL := Q.left v v' hS
    have hza : Continuous (after z a) := (afterC a z).continuous
    have hPa := Q.later.crit.path
    obtain ⟨g3, -, -⟩ := jump_gap hza Q.later.laid.clock hκ (hPa s') J₂.jump
    -- the same side
    obtain rfl : s = s' := by
      refine one_side hzT (not_bdd h1) g2 ?_ g1 ?_
      · refine pos_iff_ne_zero.2 fun e => hκv.ne' ?_
        rw [← l_invL h1 (κ * v), e, h1.zero]
      · have g3' : coord s' (z (a + invL l' (κ * v')) - z a) < coord s' (z (a + invR l' (κ * v')) - z a) := g3
        rw [← hR, ← hL, coord_sub, coord_sub] at g3'
        show coord s' (z (T + invL l₁ (κ * v)) - z T) < coord s' (z (T + invR l₁ (κ * v)) - z T)
        rw [coord_sub, coord_sub]; linarith
    rw [← hd, Q.later.crit.disk s v' J₂.jump, K₀.disk s _ hv₀, ← NNReal.coe_add, ← NNReal.coe_add, ← hR, ← hL, h3, h4 v hκv]
    simp
  have key : ∀ F F' : Forest γ s, F.path = F'.path → (∀ v ∈ Lev.jumps F.path, F.disk v = F'.disk v) → F = F' := fun F F' e e' => by
    obtain ⟨x, D, o⟩ := F
    obtain ⟨x', D', o'⟩ := F'
    obtain rfl : x = x' := e
    congr 1; funext v
    by_cases hv : v ∈ Lev.jumps x
    · exact e' v hv
    · rw [o v hv, o' v hv]
  refine key _ _ hfun fun v hv => ?_
  rw [hdisk v hv]
  rw [hfun] at hv
  exact (ite_eq_left hv).symm

end MoT.S31B1
