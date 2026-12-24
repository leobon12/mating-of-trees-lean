import MoT.S31B1P

/-!
# Piece 31.B1, part Q: the beads after `T` inside the beads of the whole half (deterministic)

`Restart.bead_map`: every bead `k'` of the chain at `T` has a conformal map `ρ` into a bead `k` of the chain at `0` which carries the field, and which
sends the contour point of time `v` of `k'` to the one of time `u + v`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc (coord)
open MoT.For MoT.Lev MoT.Sk28 MoT.Pf.S02_B6b

variable {γ β : ℝ} {κ : ℝ≥0} {B : FSurf γ × FSurf γ → Chain (DBead γ 1)} {R : Pth → Chain (DBead γ 1)} {u : ℝ≥0} {h : PlaneField} {η : ℝ → ℂ}
  {block : ℝ → ℝ → Dec hWin 1} {emb : ℝ → ℝ → ℂ → ℂ} {mark : Side → ℝ → ℝ → RDisk γ} {z : Pth} {ℓ : ℝ≥0 → ℝ≥0} {T : ℝ≥0}
  {m₀ m' : RawChain (Dec hWin 1)} {φ : Side → Pos → Pos} {k : ℕ} {g d v : ℝ≥0} {s : Side}

/-- Two charts of the half-plane, the image of the first inside the image of the second. -/
theorem conf_into {f f₀ : ℂ → ℂ} (hf : Conf f hWin ⊤) (hf₀ : Conf f₀ hWin ⊤) (ho : IsOpen (f₀ '' points hWin)) (hs : f '' points hWin ⊆ f₀ '' points hWin) :
    ∃ r, Conf r hWin hWin ∧ ∀ w ∈ points hWin, f₀ (r w) = f w := by
  let W : Window := ⟨f₀ '' points hWin, ho⟩
  have h1 : ConfOnto f₀ hWin W := ⟨hf₀.diff, mapsTo_image _ _, hf₀.inj, Subset.rfl⟩
  have h2 : Conf f hWin W := ⟨hf.diff, hf.inj, fun w hw => hs ⟨w, hw, rfl⟩⟩
  refine ⟨_, (S03S1.confOnto_inv h1).conf.comp h2, fun w hw => ?_⟩
  exact Function.invFunOn_eq (hs ⟨w, hw, rfl⟩)

/-- The bead `k'` of `m'` lies in the bead `k` of `m`, by the map `ρ`; the contours differ by the time `u`. -/
def Inside (γ : ℝ) (u : ℝ≥0) (m m' : RawChain (Dec hWin 1)) (φ φ' : Side → Pos → Pos) (k' : ℕ) : Prop :=
  ∃ k n n' p p' ρ, m k = some (n, p) ∧ m' k' = some (n', p') ∧ Conf ρ hWin hWin ∧ p'.1 = chg γ hWin ρ p.1 ∧
    ∀ v, ∀ w ∈ points hWin, spot γ (forestsOf γ m') φ' k' v = pt w → spot γ (forestsOf γ m) φ k (u + v) = pt (ρ w)

theorem Restart.bead_map (hκ : 0 < κ) (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (H : Restart γ β κ B R u h η block emb mark z ℓ T)
    (hm₀ : beads γ m₀ = R z) (hm : beads γ m' = R (afterC T z)) : ∃ φ φ', Welding γ m₀ (forestsOf γ m₀) φ ∧ Welding γ m' (forestsOf γ m') φ' ∧
      ∀ k', (m' k').isSome → Inside γ u m₀ m' φ φ' k' := by
  obtain ⟨l, h1, h2, h3, -⟩ := H.times
  obtain ⟨l₁, k1, k2, k3⟩ := H.canT.laid
  obtain rfl : l₁ = l := gapClock_unique k2 h2
  obtain ⟨-, φ', L, -⟩ := k3 m' hm
  obtain ⟨z0, z0'⟩ := after_zero H.can.zero
  have K₀ := H.half 0 (.inl rfl) ℓ (by rw [z0]; exact H.clock) (by rw [z0]; exact H.gaps) m₀ (by rw [z0']; exact hm₀)
  obtain ⟨φ, W, w1, w2⟩ := K₀.weld
  refine ⟨φ, φ', W, L.weld, fun k' hk' => ?_⟩
  obtain ⟨⟨n', p'⟩, hp'⟩ := Option.isSome_iff_exists.1 hk'
  obtain ⟨g, d, b⟩ := L.bead k' hk'
  obtain ⟨a, l', m, ψ, j, i, c, b', θ, θ', S, ha, Q⟩ := H.pair hκ hγ hm h1 h2 L hp' b
  set s := T + g with hs
  set t := T + d with ht
  -- the chart of the bead in the later half
  have has : a ≤ s := Q.le
  have hst : s ≤ t := add_le_add_right b.gap.lt.le _
  have e1 : (a : ℝ) + ((s - a : ℝ≥0) : ℝ) = s := by rw [NNReal.coe_sub has]; ring
  have e2 : (a : ℝ) + ((t - a : ℝ≥0) : ℝ) = t := by rw [NNReal.coe_sub (has.trans hst)]; ring
  obtain ⟨c1, c2, c3⟩ := Q.later.crit.chart _ _ Q.later.gapc
  rw [e1, e2] at c1 c2 c3
  -- it lies in a component of the open half at zero
  have hsub : interior (η '' Ici (a : ℝ)) ⊆ interior (η '' Ici ((0 : ℝ≥0) : ℝ)) := interior_mono (image_mono (Ici_subset_Ici.2 (by simp)))
  obtain ⟨V, hV, hVs⟩ : ∃ V, IsComp (interior (η '' Ici ((0 : ℝ≥0) : ℝ))) V ∧ emb s t '' points hWin ⊆ V := by
    obtain ⟨x, hx, e⟩ := c3
    refine ⟨_, ⟨x, hsub hx, rfl⟩, ?_⟩
    rw [e]
    exact connectedComponentIn_mono _ hsub
  obtain ⟨g₀, d₀, hg₀, rfl⟩ := K₀.all V hV
  obtain ⟨k, hk, b₀⟩ := w2 _ _ hg₀
  obtain ⟨⟨n, p⟩, hp⟩ := Option.isSome_iff_exists.1 hk
  obtain ⟨g₁, d₁, b₁, c₀, hc₀, w3, w4⟩ := w1 k n p hp
  obtain ⟨rfl, rfl⟩ : g₀ = g₁ ∧ d₀ = d₁ := by
    obtain ⟨l₂, -, -, k4⟩ := H.can.laid
    obtain ⟨-, φ₁, L₀, -⟩ := k4 m₀ hm₀
    have h5 := L₀.long k hk
    refine gap_eq hg₀ b₁.gap _ ⟨le_rfl, ?_⟩ ⟨(?_ : _ = _).le, ?_⟩
    · unfold lev; rw [← b₀.start .left, ← b₀.stop .left]; exact h5
    · unfold lev; rw [← b₀.start .left, ← b₁.start .left]
    · unfold lev; rw [← b₀.start .left, ← b₁.stop .left]; exact h5
  obtain ⟨a1, a2, -⟩ := K₀.chart _ _ hg₀
  simp only [NNReal.coe_zero, zero_add] at hV hVs a1 a2 w3 w4
  obtain ⟨r, hr, hr'⟩ := conf_into c1 a1 (N79_1RulHld.isOpen_comp isOpen_interior hV) hVs
  -- the map in the charts of the two chains
  have hb : (0 : ℝ) < b' := NNReal.coe_pos.2 Q.bpos
  have hc := Q.later.pos
  have m1 : Conf (mulChart ((c * (b' : ℝ)⁻¹ : ℝ) : ℂ)) hWin hWin := conf_mul_half (mul_pos hc (inv_pos.2 hb))
  have m2 : Conf (mulChart ((c₀⁻¹ : ℝ) : ℂ)) hWin hWin := conf_mul_half (inv_pos.2 hc₀)
  refine ⟨k, n, n', p, p', mulChart ((c₀⁻¹ : ℝ) : ℂ) ∘ r ∘ mulChart ((c * (b' : ℝ)⁻¹ : ℝ) : ℂ), hp, hp', m2.comp (hr.comp m1), ?_, fun v w hw hv => ?_⟩
  · have e3 := congrArg (mulDec γ ((((b' : ℝ)⁻¹ : ℝ)) : ℂ)) Q.dec
    have hbc : ((b' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    rw [mulDec_mul γ hbc (Complex.ofReal_ne_zero.2 (inv_pos.2 hb).ne') (conf_mul_half hb) (conf_mul_half (inv_pos.2 hb)), ← Complex.ofReal_mul,
      mul_inv_cancel₀ hb.ne', Complex.ofReal_one, mulDec_one] at e3
    rw [← e3, w3]
    show chg γ hWin (mulChart _) (chg γ hWin (mulChart _) _) = chg γ hWin _ (chg γ hWin (mulChart _) _)
    rw [c2, a2, chg_comp γ c1 (conf_mul_half hc), chg_comp γ (c1.comp (conf_mul_half hc)) (conf_mul_half (inv_pos.2 hb)),
      chg_comp γ a1 (conf_mul_half hc₀), chg_comp γ (a1.comp (conf_mul_half hc₀)) (m2.comp (hr.comp m1))]
    refine S13C0.chg_congr _ fun w hw => ?_
    have h9 : (c : ℂ) * ((((b' : ℝ)⁻¹ : ℝ) : ℂ) * w) = mulChart ((c * (b' : ℝ)⁻¹ : ℝ) : ℂ) w := by unfold mulChart; push_cast; ring
    show emb s t ((c : ℂ) * ((((b' : ℝ)⁻¹ : ℝ) : ℂ) * w)) = emb g₀ d₀ ((c₀ : ℂ) * (((c₀⁻¹ : ℝ) : ℂ) * r _))
    rw [h9, ← hr' _ (m1.maps hw), ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc₀.ne', Complex.ofReal_one, one_mul]
  · have h4 : θ v ∈ Ioo (0 : ℝ) 1 := Q.twin.run₁.mem (by
      rw [hv]; intro e
      rw [OnePoint.coe_injective e] at hw
      exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hw)) (by rw [hv]; exact OnePoint.coe_ne_infty _)
    obtain ⟨v', hS⟩ := Q.twin.link.dom v h4
    have h5 := Q.twin.link.val v v' hS
    rw [hv] at h5
    have h6 : spot γ (forestsOf γ m) ψ j v' = pt (((b' : ℝ)⁻¹ : ℝ) * w) := h5.trans (by show pt _ = _; push_cast; rfl)
    have hw' : (((b' : ℝ)⁻¹ : ℝ) : ℂ) * w ∈ points hWin := (conf_mul_half (inv_pos.2 hb)).maps hw
    have h7 := (Q.later.spot v' _ hw').1 h6
    have h8 : (a : ℝ) + (invR l' (κ * v') : ℝ≥0) = (invR ℓ (κ * (u + v)) : ℝ≥0) := by
      rw [← NNReal.coe_add, ← Q.right v v' hS, h3]
    rw [h8] at h7
    refine (w4 (u + v) _ ((m2.comp (hr.comp m1)).maps hw)).2 (h7.trans ?_)
    have h9 : (c : ℂ) * ((((b' : ℝ)⁻¹ : ℝ) : ℂ) * w) = mulChart ((c * (b' : ℝ)⁻¹ : ℝ) : ℂ) w := by unfold mulChart; push_cast; ring
    rw [h9, ← hr' _ (m1.maps hw)]
    congr 1
    show _ = (c₀ : ℂ) * (((c₀⁻¹ : ℝ) : ℂ) * r _)
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hc₀.ne', Complex.ofReal_one, one_mul]

end MoT.S31B1
