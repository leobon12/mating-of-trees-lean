import MoT.S31B1E
import MoT.S32L6CA

/-!
# Piece 31.B1, part F: twin beads have the same clock (deterministic)

`Twin.clock`: between two related pairs of times the two contours need the same time, as the jumps in between match one to one with their sizes and
the clock of a forest is the normalized number of the jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.For MoT.Sk28 MoT.S33J1 MoT.S29N3A

variable {γ : ℝ} {m m₁ m₂ : RawChain (Dec hWin 1)} {F F₁ F₂ : (s : Side) → Forest γ s} {φ φ₁ φ₂ : Side → Pos → Pos} {k k₁ k₂ : ℕ}
  {a : ℝ≥0} {h₁ h₂ : HField} {c₁ c₂ : Curve} {θ₁ θ₂ : ℝ≥0 → ℝ} {R : ℝ≥0 → ℝ≥0 → Prop} {s s' : Side} {v v' w w' : ℝ≥0} {U U' : Region} {G G' : SphereMap}

theorem Jm.img (J : Jm γ m F φ s v k U G) : (fun z => φ s (diskPt γ bare (F s) v (pt z))) '' IGBlueprint.H = beadPt (forget m) k '' U := by
  rw [← J.chart.1.2.2.1.image_eq, half, image_image, image_image]
  exact image_congr fun z hz => J.inner z hz

theorem Jm.jump_eq (W : Welding γ m F φ) (J : Jm γ m F φ s v k U G) (J' : Jm γ m F φ s' v' k U G') : (⟨s, v⟩ : Side × ℝ≥0) = ⟨s', v'⟩ := by
  obtain ⟨l, h, c, e, hU, -⟩ := J.bead
  exact (W.once k l h c e U hU).unique ⟨J.jump, J.img⟩ ⟨J'.jump, J'.img⟩

theorem bead_img_sub {r : RawChain HField} (hU : U ⊆ half) (h : beadPt r k '' U ⊆ beadPt r k '' U') : U ⊆ U' := fun q hq => by
  obtain ⟨q', hq', e⟩ := h (mem_image_of_mem _ hq)
  rw [(beadPt_inj e.symm (half_ne (hU hq)).1 (half_ne (hU hq)).2).2]; exact hq'

theorem Jm.comp_eq (J : Jm γ m F φ s v k U G) (J' : Jm γ m F φ s v k U' G') : U = U' := by
  have e := J.img.symm.trans J'.img
  exact Subset.antisymm (bead_img_sub J.sub e.subset) (bead_img_sub J'.sub e.superset)

/-- The jumps between two times above a size. -/
def big (F : (s : Side) → Forest γ s) (w v : ℝ≥0) (δ : ℝ) : Set (Side × ℝ≥0) := {q | w < q.2 ∧ q.2 ≤ v ∧ δ < Lev.jump (F q.1).path q.2}

theorem big_finite (hF : Fair F) (v : ℝ≥0) {δ : ℝ} (hδ : 0 < δ) (s : Side) : {r | r ≤ v ∧ δ < Lev.jump (F s).path r}.Finite :=
  (Pf.S27_F1.finite_big (hF.good s).1.cadlag hδ v).subset fun r hr => ⟨⟨S32L6C.pos_of_jump (ne_of_gt (hδ.trans hr.2)), hr.1⟩, hr.2⟩

theorem count_big (hF : Fair F) (hwv : w ≤ v) {δ : ℝ} (hδ : 0 < δ) :
    ((F .left).count δ v - (F .left).count δ w) + ((F .right).count δ v - (F .right).count δ w) = 4 / γ ^ 2 / Lev.cStable (4 / γ ^ 2) * δ ^ (4 / γ ^ 2) * ((big F w v δ).ncard : ℝ) := by
  have h1 : ∀ s, (({r | r ≤ v ∧ δ < Lev.jump (F s).path r}.ncard : ℕ) : ℝ) - ({r | r ≤ w ∧ δ < Lev.jump (F s).path r}.ncard : ℕ) =
      ({r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F s).path r}.ncard : ℕ) := fun s => by
    have hs : {r | r ≤ w ∧ δ < Lev.jump (F s).path r} ⊆ {r | r ≤ v ∧ δ < Lev.jump (F s).path r} := fun r hr => ⟨hr.1.trans hwv, hr.2⟩
    have e : {r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F s).path r} = {r | r ≤ v ∧ δ < Lev.jump (F s).path r} \ {r | r ≤ w ∧ δ < Lev.jump (F s).path r} := by
      ext r; simp only [mem_ofPred_eq, Set.mem_sdiff]
      exact ⟨fun h => ⟨⟨h.2.1, h.2.2⟩, fun h' => absurd h.1 (not_lt.2 h'.1)⟩, fun h => ⟨not_le.1 fun h' => h.2 ⟨h', h.1.2⟩, h.1.1, h.1.2⟩⟩
    rw [e, Set.ncard_sdiff hs (big_finite hF w hδ s), Nat.cast_sub (Set.ncard_le_ncard hs (big_finite hF v hδ s))]
  have h2 : (big F w v δ).ncard = {r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F .left).path r}.ncard +
      {r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F .right).path r}.ncard := by
    have e : big F w v δ = Prod.mk Side.left '' {r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F .left).path r} ∪
        Prod.mk Side.right '' {r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F .right).path r} := by
      ext ⟨s, r⟩; cases s <;> simp [big]
    have hf : ∀ s, {r | w < r ∧ r ≤ v ∧ δ < Lev.jump (F s).path r}.Finite := fun s => (big_finite hF v hδ s).subset fun r hr => ⟨hr.2.1, hr.2.2⟩
    rw [e, Set.ncard_union_eq (by rw [Set.disjoint_left]; rintro _ ⟨r, -, rfl⟩ ⟨r', -, h⟩; simp at h) ((hf _).image _) ((hf _).image _),
      Set.ncard_image_of_injective _ (Prod.mk_right_injective _), Set.ncard_image_of_injective _ (Prod.mk_right_injective _)]
  rw [h2, Nat.cast_add, mul_add, ← h1 .left, ← h1 .right]
  unfold Forest.count; ring

theorem Twin.count_le (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (hw : R w w') (hv : R v v') {δ : ℝ} (hδ : 0 < δ) :
    (big F₁ w v δ).ncard ≤ (big F₂ w' v' δ).ncard := by
  have hin : ∀ q ∈ big F₁ w v δ, ∃ q' : Side × ℝ≥0, q' ∈ big F₂ w' v' δ ∧ ∃ U G G', Jm γ m₁ F₁ φ₁ q.1 q.2 k₁ U G ∧
      Jm γ m₂ F₂ φ₂ q'.1 q'.2 k₂ (dilation a '' U) G' := by
    rintro ⟨s, r⟩ ⟨h1, h2, h3⟩
    have hr : θ₁ r ∈ Ioo (0 : ℝ) 1 := ((ordConnected_Ioo.preimage_mono T.run₁.mono).out (T.link.mem _ _ hw).1 (T.link.mem _ _ hv).1) ⟨h1.le, h2⟩
    obtain ⟨s', r', U, G, G', J, J', hR⟩ := jump_match T (s := s) (show r ∈ Lev.jumps _ from hδ.trans h3) hr
    refine ⟨⟨s', r'⟩, ⟨(T.link.lt _ _ _ _ hw hR).1 h1, not_lt.1 fun h => not_lt.2 h2 ((T.link.lt _ _ _ _ hv hR).2 h), ?_⟩, U, G, G', J, J'⟩
    show δ < Lev.jump (F₂ s').path r'
    rw [(size_match T J J').2.2.2]; exact h3
  choose! g g1 U G G' g2 g3 using hin
  refine Set.ncard_le_ncard_of_injOn g g1 (fun q hq p hp e => ?_) ?_
  · have h1 := g3 q hq
    rw [e] at h1
    have h2 := h1.comp_eq (g3 p hp)
    have h3 : U q = U p := (S35J3.dinj T.pos).image_injective h2
    have h4 := g2 q hq
    rw [h3] at h4
    exact h4.jump_eq T.weld₁ (g2 p hp)
  · have hf : ∀ s, ({r | r ≤ v' ∧ δ < Lev.jump (F₂ s).path r}).Finite := big_finite T.fair₂ v' hδ
    refine (((hf .left).image (Prod.mk Side.left)).union ((hf .right).image (Prod.mk Side.right))).subset ?_
    rintro ⟨s, r⟩ h
    cases s
    · exact .inl ⟨r, ⟨h.2.1, h.2.2⟩, rfl⟩
    · exact .inr ⟨r, ⟨h.2.1, h.2.2⟩, rfl⟩

theorem Twin.clock_le (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (hw : R w w') (hv : R v v')
    (hwv : w ≤ v) : (v : ℝ) - w ≤ v' - w' := by
  have hwv' : w' ≤ v' := not_lt.1 fun h => not_lt.2 hwv ((T.link.lt _ _ _ _ hv hw).2 h)
  have lim : ∀ {F : (s : Side) → Forest γ s}, Fair F → ∀ w v : ℝ≥0, Tendsto (fun δ => ((F .left).count δ v - (F .left).count δ w) + ((F .right).count δ v - (F .right).count δ w))
      (𝓝[>] 0) (𝓝 (((v : ℝ) - w) + (v - w))) := fun hF w v =>
    (((hF.good _).2 v).sub ((hF.good _).2 w)).add (((hF.good _).2 v).sub ((hF.good _).2 w))
  have h := le_of_tendsto_of_tendsto (lim T.fair₁ w v) (lim T.fair₂ w' v') (by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ : 0 < δ := hδ
    rw [count_big T.fair₁ hwv hδ, count_big T.fair₂ hwv' hδ]
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (T.count_le hw hv hδ)) (by positivity))
  linarith

/-- **Twin beads have the same clock.** -/
theorem Twin.clock (T : Twin γ m₁ F₁ φ₁ k₁ m₂ F₂ φ₂ k₂ a h₁ h₂ c₁ c₂ θ₁ θ₂ R) (hγ : 0 < Lev.cStable (4 / γ ^ 2)) (hw : R w w') (hv : R v v') :
    v + w' = v' + w := by
  have key : ∀ {v v' w w'}, R w w' → R v v' → w ≤ v → v + w' = v' + w := fun {v v' w w'} hw hv h => by
    have hwv' : w' ≤ v' := not_lt.1 fun h' => not_lt.2 h ((T.link.lt _ _ _ _ hv hw).2 h')
    have h1 := T.clock_le hγ hw hv h
    have h2 := T.symm.clock_le hγ hw hv hwv'
    apply NNReal.coe_injective; push_cast; linarith
  rcases le_total w v with h | h
  · exact key hw hv h
  · have := key hv hw h
    rw [add_comm v, add_comm v', this]

end MoT.S31B1
