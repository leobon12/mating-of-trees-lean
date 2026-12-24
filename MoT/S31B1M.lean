import MoT.S35S4AB
import MoT.Pf.S02_B6b
import MoT.S31B1F
import MoT.S31B1JDef

/-!
# Piece 31.B1, part M: the times of a bead (deterministic)

`start_low`, `start_near`: the open interval of times at which the contour is inside the bead of the gap `(g, d)` begins at the time `v` with
`κ v = ℓ g`. `Twin.start`: at related times of twin beads the times since the starts of the beads are the same.
`exists_twin`: two beads with the same decorated surface are twins.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc (coord)
open MoT.For MoT.Lev MoT.Sk28 MoT.Pf.S02_B6b

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {φ : Side → Pos → Pos} {k : ℕ} {z : ℝ≥0 → ℝ × ℝ} {T : ℝ≥0 → ℝ≥0} {g d : ℝ≥0}

/-! ## Records -/

theorem simMin_anti {a b : ℝ≥0} (ha : b ∈ simMin z) (h : a ≤ b) (s : Side) : coord s (z b) ≤ coord s (z a) := by
  cases s
  · exact (ha a h).1
  · exact (ha a h).2

theorem gap_order {F : Set ℝ≥0} {g' d' : ℝ≥0} (h : IsGap F g d) (h' : IsGap F g' d') : g = g' ∧ d = d' ∨ d ≤ g' ∨ d' ≤ g := by
  rcases lt_trichotomy g g' with h1 | h1 | h1
  · refine .inr (.inl (not_lt.1 fun h2 => h.empty g' ⟨h1, h2⟩ h'.left))
  · subst h1
    refine .inl ⟨rfl, le_antisymm ?_ ?_⟩
    · exact not_lt.1 fun h2 => h.empty d' ⟨h'.lt, h2⟩ h'.right
    · exact not_lt.1 fun h2 => h'.empty d ⟨h.lt, h2⟩ h.right
  · exact .inr (.inr (not_lt.1 fun h2 => h'.empty g ⟨h1, h2⟩ h.left))

/-! ## The site is known from its coordinates -/

theorem site_ext {F : (s : Side) → Forest γ s} (W : Welding γ m F φ) {v w : ℝ≥0} (h : ∀ j, (m j).isSome → spot γ F φ j v = spot γ F φ j w) :
    site γ F φ v = site γ F φ w := by
  have key : ∀ x ∈ pts γ (forget m) (noForest γ), x.1 = 0 ∧ x.2.2 = (fun _ _ => pole) ∧ ∀ j, ¬ (m j).isSome → x.2.1 j = pt 0 := by
    have ho : ∀ {i j}, (forget m i).isSome → ¬ (m j).isSome → j ≠ i := fun h h' e => h' (e ▸ (S16RB.occ_forget m _).1 h)
    rintro x (rfl | ((⟨i, z, hi, -, rfl⟩ | ⟨S, -, rfl⟩) | ⟨s, G, t, h1, -⟩) | ⟨s, G, t, z, h1, -⟩)
    · exact ⟨rfl, rfl, fun j _ => rfl⟩
    · refine ⟨rfl, rfl, fun j hj => ?_⟩
      show (if j = i then _ else if _ then _ else _) = _
      rw [ite_eq_right (ho hi hj), ite_eq_right fun h' => hj ((S16RB.occ_forget m j).1 h'.1)]
    · refine ⟨rfl, rfl, fun j hj => ?_⟩
      show (if _ then _ else _) = _
      rw [ite_eq_right fun h' => hj ((S16RB.occ_forget m j).1 h'.1)]
    · exact absurd h1 (by simp [noForest])
    · exact absurd h1 (by simp [noForest])
  obtain ⟨a1, a2, a3⟩ := key _ (site_mem W v)
  obtain ⟨b1, b2, b3⟩ := key _ (site_mem W w)
  refine Prod.ext (a1.trans b1.symm) (Prod.ext (funext fun j => ?_) (a2.trans b2.symm))
  by_cases hj : (m j).isSome
  · exact h j hj
  · rw [a3 j hj, b3 j hj]

/-! ## The start of a bead -/

section
variable {l : ℝ≥0 → ℝ≥0} {κ : ℝ≥0}

/-- The welding of a chain whose beads are the gaps of `z`, and its clock. -/
structure Laid (γ : ℝ) (κ : ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (l : ℝ≥0 → ℝ≥0) (m : RawChain (Dec hWin 1)) (φ : Side → Pos → Pos) : Prop where
  clock : IsClock (ancFree z) l
  fair : Fair (forestsOf γ m)
  weld : Welding γ m (forestsOf γ m) φ
  ends : Ends m
  bead : ∀ k, (m k).isSome → ∃ g d, BeadOf γ z (fun v => invR l (κ * v)) m φ k g d
  long : ∀ k, (m k).isSome → Anc.prefixLen γ (forget m) .left k < Anc.endLen γ (forget m) .left k
  labs : ∀ j k, (m j).isSome → (m k).isSome → lab m j = lab m k → j = k

theorem Laid.run (L : Laid γ κ z l m φ) {n : ℝ} {p : Dec hWin 1} (hk : m k = some (n, p)) : ∃ θ, Run (spot γ (forestsOf γ m) φ k) (p.2 0) θ := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := L.weld.chord k n p.1 p.2 hk
  exact ⟨θ, h1, h2, h3, h4, h5, h6, (L.ends k n p hk).1, (L.ends k n p hk).2⟩

variable {c : Curve} {θ : ℝ≥0 → ℝ}

theorem start_low (hL : Laid γ κ z l m φ) (B : BeadOf γ z (fun v => invR l (κ * v)) m φ k g d) (H : Run (spot γ (forestsOf γ m) φ k) c θ) {v : ℝ≥0}
    (hv : θ v ∈ Ioo (0 : ℝ) 1) : l g ≤ κ * v := by
  by_contra hc
  have hz : ∀ q ≤ v, spot γ (forestsOf γ m) φ k q = pt 0 := fun q hq =>
    B.before q (csInf_le (OrderBot.bddBelow _) (show κ * q < l g from (mul_le_mul_right hq κ).trans_lt (not_le.1 hc)))
  obtain ⟨s, h1, h2⟩ := exists_between hv.1
  obtain ⟨v₀, rfl⟩ := H.surj ⟨h1.le, (h2.trans hv.2).le⟩
  obtain ⟨q, hq, h3, -⟩ := H.mark ⟨h1, h2.trans hv.2⟩ (H.mono.reflect_lt h2)
  exact h3 (hz q hq.2.le)

/-- Two beads have different gaps. -/
theorem Laid.inj (hL : Laid γ κ z l m φ) {j : ℕ} (hj : (m j).isSome) (hk : (m k).isSome) (B : BeadOf γ z (fun v => invR l (κ * v)) m φ k g d)
    (B' : BeadOf γ z (fun v => invR l (κ * v)) m φ j g d) : j = k := by
  have h1 : ∀ s, Anc.prefixLen γ (forget m) s j = Anc.prefixLen γ (forget m) s k := fun s => (B'.start s).trans (B.start s).symm
  have ho := S16RB.occ_forget m
  rcases lt_trichotomy (lab m j) (lab m k) with h | h | h
  · have := S35S4A.end_step (γ := γ) (t := .left) (i := j) (j := k) ((ho j).2 hj) (by rwa [S16RB.lab_forget, S16RB.lab_forget])
    exact absurd (hL.long j hj) (not_lt.2 (this.trans (h1 _).ge))
  · exact hL.labs j k hj hk h
  · have := S35S4A.end_step (γ := γ) (t := .left) (i := k) (j := j) ((ho k).2 hk) (by rwa [S16RB.lab_forget, S16RB.lab_forget])
    exact absurd (hL.long k hk) (not_lt.2 (this.trans (h1 _).le))

/-- Just after its start the contour is inside the bead. -/
theorem start_near (hκ : 0 < κ) (hL : Laid γ κ z l m φ) (hk : (m k).isSome) (B : BeadOf γ z (fun v => invR l (κ * v)) m φ k g d)
    (H : Run (spot γ (forestsOf γ m) φ k) c θ) {ε : ℝ≥0} (hε : 0 < ε) : ∃ v, θ v ∈ Ioo (0 : ℝ) 1 ∧ v < l g / κ + ε := by
  by_contra! hc
  set s := l g / κ with hs
  have hκs : κ * s = l g := by rw [hs, mul_div_cancel₀ _ hκ.ne']
  have h0 : ∀ v < s + ε, spot γ (forestsOf γ m) φ k v = pt 0 := fun v hv => H.low (by
    by_contra h1
    obtain ⟨q, hq, e⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ v) H.cont.continuousOn
      (show min (θ v) (1 / 2) ∈ Icc (θ 0) (θ v) from ⟨by rw [H.zero]; exact le_min (not_le.1 h1).le (by norm_num), min_le_left _ _⟩)
    exact not_lt.2 (hc q (by rw [e]; exact ⟨lt_min (not_le.1 h1) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩)) (hq.2.trans_lt hv))
  have hin : ∀ v ∈ Ioo s (s + ε), g < invR l (κ * v) ∧ invR l (κ * v) < d := fun v hv => by
    constructor
    · refine hL.clock.mono.reflect_lt ?_
      rw [l_invR hL.clock, ← hκs]; exact mul_lt_mul_of_pos_left hv.1 hκ
    · by_contra h1
      have := (B.after v (not_lt.1 h1)).symm.trans (h0 v hv.2)
      exact OnePoint.infty_ne_coe _ this
  have hsame : ∀ v ∈ Ioo s (s + ε), ∀ w ∈ Ioo s (s + ε), site γ (forestsOf γ m) φ v = site γ (forestsOf γ m) φ w := fun v hv w hw => by
    refine site_ext hL.weld fun j hj => ?_
    obtain ⟨g', d', B'⟩ := hL.bead j hj
    rcases gap_order B.gap B'.gap with ⟨rfl, rfl⟩ | h | h
    · obtain rfl := hL.inj hj hk B B'
      rw [h0 v hv.2, h0 w hw.2]
    · rw [B'.before v ((hin v hv).2.le.trans h), B'.before w ((hin w hw).2.le.trans h)]
    · rw [B'.after v (h.trans (hin v hv).1.le), B'.after w (h.trans (hin w hw).1.le)]
  obtain ⟨q, hq, h1⟩ := hL.fair.dense s (s + ε) (lt_add_of_pos_right _ hε)
  obtain ⟨w, hw1, hw2⟩ := exists_between hq.1
  exact hw2.ne (site_once hL.weld h1 (hsame w ⟨hw1, hw2.trans hq.2⟩ q hq))

end

/-! ## Twins -/

section
variable {κ : ℝ≥0} {z₁ z₂ : ℝ≥0 → ℝ × ℝ} {l₁ l₂ : ℝ≥0 → ℝ≥0} {m₁ m₂ : RawChain (Dec hWin 1)} {φ₁ φ₂ : Side → Pos → Pos} {k₁ k₂ : ℕ} {a : ℝ≥0}
  {h₁ h₂ : HField} {c₁ c₂ : Curve} {θ₁ θ₂ : ℝ≥0 → ℝ} {R : ℝ≥0 → ℝ≥0 → Prop} {g₁ d₁ g₂ d₂ v v' : ℝ≥0}

/-- **At related times the times since the starts of the beads are the same.** -/
theorem Twin.start (hκ : 0 < κ) (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (L₁ : Laid γ κ z₁ l₁ m₁ φ₁) (L₂ : Laid γ κ z₂ l₂ m₂ φ₂)
    (B₁ : BeadOf γ z₁ (fun v => invR l₁ (κ * v)) m₁ φ₁ k₁ g₁ d₁) (B₂ : BeadOf γ z₂ (fun v => invR l₂ (κ * v)) m₂ φ₂ k₂ g₂ d₂)
    (T : Twin γ m₁ (forestsOf γ m₁) φ₁ k₁ m₂ (forestsOf γ m₂) φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (hR : R v v') :
    κ * v + l₂ g₂ = κ * v' + l₁ g₁ := by
  have o₁ : (m₁ k₁).isSome := by obtain ⟨l, c, h, -⟩ := T.bead₁; rw [h]; rfl
  have o₂ : (m₂ k₂).isSome := by obtain ⟨l, c, h, -⟩ := T.bead₂; rw [h]; rfl
  have k1 : v + l₂ g₂ / κ ≤ v' + l₁ g₁ / κ := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨w, hw, h1⟩ := start_near hκ L₁ o₁ B₁ T.run₁ hε
    obtain ⟨w', hw'⟩ := T.link.dom w hw
    have h2 := start_low L₂ B₂ T.run₂ (T.link.mem _ _ hw').2
    have h3 := T.clock hγ hw' hR
    have h4 : l₂ g₂ / κ ≤ w' := by rw [div_le_iff₀ hκ, mul_comm]; exact h2
    calc v + l₂ g₂ / κ ≤ v + w' := by gcongr
      _ = v' + w := h3
      _ ≤ v' + (l₁ g₁ / κ + ε) := by gcongr
      _ = _ := (add_assoc _ _ _).symm
  have k2 : v' + l₁ g₁ / κ ≤ v + l₂ g₂ / κ := le_of_forall_pos_le_add fun ε hε => by
    obtain ⟨w', hw, h1⟩ := start_near hκ L₂ o₂ B₂ T.run₂ hε
    obtain ⟨w, hw'⟩ := T.link.cod w' hw
    have h2 := start_low L₁ B₁ T.run₁ (T.link.mem _ _ hw').1
    have h3 := T.clock hγ hw' hR
    have h4 : l₁ g₁ / κ ≤ w := by rw [div_le_iff₀ hκ, mul_comm]; exact h2
    calc v' + l₁ g₁ / κ ≤ v' + w := by gcongr
      _ = v + w' := h3.symm
      _ ≤ v + (l₂ g₂ / κ + ε) := by gcongr
      _ = _ := (add_assoc _ _ _).symm
  have h := congrArg (κ * ·) (le_antisymm k1 k2)
  simpa only [mul_add, mul_div_cancel₀ _ hκ.ne'] using h

/-- Two beads with the same decorated surface are twins. -/
theorem exists_twin (L₁ : Laid γ κ z₁ l₁ m₁ φ₁) (L₂ : Laid γ κ z₂ l₂ m₂ φ₂) {n₁ n₂ : ℝ} {p : Dec hWin 1} {b : ℝ≥0} (hb : 0 < b)
    (e₁ : m₁ k₁ = some (n₁, p)) (e₂ : m₂ k₂ = some (n₂, mulDec γ ((b : ℝ) : ℂ) p)) :
    ∃ θ₁ θ₂ R, Twin γ m₁ (forestsOf γ m₁) φ₁ k₁ m₂ (forestsOf γ m₂) φ₂ k₂ b⁻¹ p.1 (mulDec γ ((b : ℝ) : ℂ) p).1 (p.2 0)
      ((mulDec γ ((b : ℝ) : ℂ) p).2 0) θ₁ θ₂ R := by
  obtain ⟨θ₁, r₁⟩ := L₁.run e₁
  obtain ⟨θ₂, r₂⟩ := L₂.run e₂
  have hc : (mulDec γ ((b : ℝ) : ℂ) p).2 0 = (p.2 0).map (dilation (b⁻¹ : ℝ≥0)) := by rw [mulDec_curve]; push_cast; rfl
  have r₂' := r₂
  rw [hc] at r₂'
  obtain ⟨R, hR⟩ := exists_link (inv_pos.2 hb) r₁ r₂'
  have hr : ∀ {m φ} {z : ℝ≥0 → ℝ × ℝ} {l}, Laid γ κ z l m φ → ∀ j, (m j).isSome → ∃ c θ, Run (spot γ (forestsOf γ m) φ j) c θ := fun L j hj => by
    obtain ⟨⟨n, q⟩, hq⟩ := Option.isSome_iff_exists.1 hj
    obtain ⟨θ, h⟩ := L.run hq
    exact ⟨_, θ, h⟩
  exact ⟨θ₁, θ₂, R, inv_pos.2 hb, L₁.weld, L₂.weld, L₁.fair, L₂.fair, ⟨n₁, p.2, e₁, rfl⟩, ⟨n₂, _, e₂, rfl⟩, by rw [inv_inv]; rfl, hc, hr L₁, hr L₂,
    r₁, r₂, hR⟩

end

end MoT.S31B1
