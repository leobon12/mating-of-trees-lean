import MoT.S31B1N252
import MoT.S31CHE
import MoT.S27CAA

/-!
# 31.B1c, part F: the clauses of `CritHalf` for one sample

`Good`: one sample `(h, c)`, the sample `(h', c')` seen from the time `a`, a list of its half at zero with the map of 27.3, and a presentation `m` of the
chain with chords. `Good.crit`: then `CritHalf` holds with the choices `block`, `emb`, `mark` of the absolute intervals. Deterministic.
Only the definitions of `S31B1N252` are used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Sfc MoT.Lev MoT.Sk27 MoT.S16RB MoT.S27UB

/-- One sample with everything 31.B1c needs. `M` is the chain with chords of the list `r` of the half seen from `a`. -/
structure Good (γ : ℝ) (κ : ℝ≥0) (h h' : PlaneField) (c c' : Contour) (Z Z' : ℝ → ℝ × ℝ) (a : ℝ) (s : ℂ) (ℓ : ℝ≥0 → ℝ≥0)
    (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (F : ℕ → SphereMap) (o e : ℕ → ℝ≥0) (β : ℕ → ℝ → Sph) (b : ℝ≥0 → Pos)
    (α : ℝ≥0 → ℝ≥0 → Sph) (φ : Side → Pos → Pos) (m : RawChain (Dec hWin 1)) (K : Link γ (halfChain r) m) : Prop where
  thin : 2 < γ ^ 2
  pos : 0 < κ
  facts : ContourFacts c
  cont : Continuous c.η
  zero : c.η 0 = 0
  seen : Seen γ h c a s h' c'
  half : HalfAt γ h' c' Z' 0 r V F o e β
  path : ∀ u, Z' u = Z (a + u) - Z a
  fut : ∀ u : ℝ≥0, Sk26.futPath γ h' c' u = Z' u
  curve : ∀ n, (r n).isSome → ∀ u : ℝ≥0, (b u).2.1 n = exchange (β n u)
  good : ∀ j, (halfForest γ h' c' (slow κ ℓ) j).Good
  glue : Glues γ (halfForest γ h' c' (slow κ ℓ)) (slow κ ℓ) b α φ
  weld : Welding γ (halfChain r) (halfForest γ h' c' (slow κ ℓ)) φ
  lens : Lens γ (halfChain r)
  uniq : forestsOf γ m = halfForest γ h' c' (slow κ ℓ)

namespace Good

variable {γ : ℝ} {κ : ℝ≥0} {h h' : PlaneField} {c c' : Contour} {Z Z' : ℝ → ℝ × ℝ} {a : ℝ} {s : ℂ} {ℓ : ℝ≥0 → ℝ≥0}
  {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap} {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph} {b : ℝ≥0 → Pos}
  {α : ℝ≥0 → ℝ≥0 → Sph} {φ : Side → Pos → Pos} {m : RawChain (Dec hWin 1)} {K : Link γ (halfChain r) m}

theorem incr_eq (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) : S31B1.incr Z a = S22C1.half Z' 0 .right := by
  funext u
  have h1 : (0 : ℝ) + Side.sign .right * (u : ℝ) = u := by simp [Side.sign]
  show Z (a + u) - Z a = Z' (0 + Side.sign .right * u) - Z' 0
  rw [h1, G.path, G.path, add_zero, sub_self, sub_zero]

theorem fut_eq (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) : Sk26.futPath γ h' c' = S31B1.incr Z a :=
  funext fun u => by rw [G.fut, G.path]; rfl

/-- The bead of an entry, in the time of the sample `(h, c)`. -/
theorem bead (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) {n : ℕ} {l : ℝ} {p : Dec hWin 1} (hn : r n = some (l, p)) :
    ∃ D F₁ β₁, AbsBead γ h c (a + o n) (a + e n) D p F₁ β₁ ∧ (∀ u : ℝ, β₁ (a + u) = β n u) ∧
      D = ah s⁻¹ (c'.η (-a)) (seen_back G.seen G.zero).ne '' V n := by
  have T := seen_abs (seen_back G.seen G.zero) (G.half.abs G.thin hn)
  rw [zero_add, zero_add, sub_neg_eq_add, sub_neg_eq_add, add_comm _ a, add_comm _ a] at T
  exact ⟨_, _, _, T, fun u => congrArg (β n) (by ring), rfl⟩

theorem open_eq (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) :
    Sk25.openHalf c a = ah s⁻¹ (c'.η (-a)) (seen_back G.seen G.zero).ne '' Sk25.openHalf c' 0 := by
  rw [← seen_openHalf (seen_back G.seen G.zero) 0, sub_neg_eq_add, zero_add]

/-- The coordinate of the contour point in a bead. -/
theorem spot_eq (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) (n : Occ (halfChain r)) (v : ℝ≥0) :
    S31B1.spot γ (forestsOf γ m) (fun s x => K.move (φ s x)) (K.e n).1 v = mul (K.a n : ℂ)⁻¹ (exchange (β n.1 (invR ℓ (κ * v)))) := by
  unfold S31B1.spot
  rw [K.move_at, G.uniq, G.glue.contour, invR_slow G.pos, G.curve _ ((halfChain_isSome r n.1).1 n.2)]

/-- **The bead of an entry of `m`**, with its marks, its block and its chart. -/
theorem entry (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) (n : Occ (halfChain r)) :
    S31B1.BeadOf γ (S31B1.incr Z a) (fun v => invR ℓ (κ * v)) m (fun s x => K.move (φ s x)) (K.e n).1 (o n.1) (e n.1) := by
  have hn := (halfChain_isSome r n.1).1 n.2
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  have P := G.half.path _ l p hp
  have hf : forget (halfChain r) = forget r := S27CA.forget_halfChain r
  refine ⟨by rw [G.incr_eq]; exact G.half.gap G.thin hn, fun j => ?_, fun j => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rw [(link_len K G.lens j n).1, hf, (G.half.prefixLen_eq G.thin j hn).1, G.incr_eq]
  · rw [(link_len K G.lens j n).2, hf, (G.half.prefixLen_eq G.thin j hn).2, G.incr_eq]
  · rw [G.spot_eq, P.before _ (NNReal.coe_le_coe.2 hv), N6_3.exchange_pole, mul_zero']
  · rw [G.spot_eq, P.after _ (NNReal.coe_le_coe.2 hv), N17_2Ends.exchange_pt_zero, mul_pole]

/-- The block of an entry is the chosen block of its interval, and the contour is read by the chosen chart. -/
theorem read (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) (n : Occ (halfChain r)) {l : ℝ} {p : Dec hWin 1}
    (hm : m (K.e n).1 = some (l, p)) : ∃ v : ℝ, 0 < v ∧ p = mulDec γ (v : ℂ) (block γ h c (a + o n.1) (a + e n.1)) ∧
      ∀ t, ∀ w ∈ points hWin, S31B1.spot γ (forestsOf γ m) (fun s x => K.move (φ s x)) (K.e n).1 t = pt w ↔
        c.η (a + invR ℓ (κ * t)) = emb γ h c (a + o n.1) (a + e n.1) (v * w) := by
  have hn := (halfChain_isSome r n.1).1 n.2
  obtain ⟨⟨l₀, p₀⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨D, F₁, β₁, T, hβ, -⟩ := G.bead hp
  obtain ⟨⟨v, hv, h1, h2⟩, -⟩ := T.chosen G.facts G.cont
  have ha := K.pos n
  obtain ⟨l', h3⟩ := K.obj n _ _ (halfChain_some hp)
  rw [hm] at h3
  obtain ⟨-, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h3)
  refine ⟨v * K.a n, mul_pos hv ha, ?_, fun t w hw => ?_⟩
  · show mulDec γ _ (outBead p₀) = _
    rw [h1, mulDec_mul γ (Complex.ofReal_ne_zero.2 hv.ne') (K.ne n) (conf_mul_half hv) (conf_mul_half ha), Complex.ofReal_mul]
  · have hw' : (K.a n : ℂ) * w ∈ points hWin := (conf_mul_half ha).maps hw
    rw [G.spot_eq, Complex.ofReal_mul, mul_assoc, ← h2 _ hw', ← T.spot _ hw', hβ]
    constructor
    · intro h4
      have h5 := congrArg (mul (K.a n : ℂ)) h4
      rwa [mul_inv_right (K.ne n), mul_pt] at h5
    · intro h4
      rw [h4, mul_pt, inv_mul_cancel_left₀ (K.ne n)]

/-- **The clauses of `CritHalf`.** -/
theorem crit (G : Good γ κ h h' c c' Z Z' a s ℓ r V F o e β b α φ m K) :
    S31B1.CritHalf γ κ h c.η a (S31B1.incr Z a) ℓ (block γ h c) (emb γ h c) (fun _ => mark γ h c) m := by
  have hpath : ∀ j v, (forestsOf γ m j).path v = coord j (S31B1.incr Z a (invR ℓ (κ * v))) := fun j v => by
    rw [G.uniq, ← G.fut_eq, ← invR_slow G.pos]; rfl
  have hgap : ∀ g d, IsGap (simMin (S31B1.incr Z a)) g d → ∃ n : Occ (halfChain r), g = o n.1 ∧ d = e n.1 := fun g d hg => by
    rw [G.incr_eq] at hg
    obtain ⟨n, hn, h1⟩ := G.half.of_gap G.thin hg
    exact ⟨⟨n, (halfChain_isSome r n).2 hn⟩, h1⟩
  have hchart : ∀ n : Occ (halfChain r), Conf (emb γ h c (a + o n.1) (a + e n.1)) hWin ⊤ ∧
      (block γ h c (a + o n.1) (a + e n.1)).1 = chg γ hWin (emb γ h c (a + o n.1) (a + e n.1)) h ∧
      pt '' (emb γ h c (a + o n.1) (a + e n.1) '' points hWin) = ah s⁻¹ (c'.η (-a)) (seen_back G.seen G.zero).ne '' V n.1 := fun n => by
    obtain ⟨⟨l₀, p₀⟩, hp⟩ := Option.isSome_iff_exists.1 ((halfChain_isSome r n.1).1 n.2)
    obtain ⟨D, F₁, β₁, T, -, hD⟩ := G.bead hp
    rw [← hD]
    exact (T.chosen G.facts G.cont).2
  refine ⟨fun j => by rw [G.uniq]; exact G.good j, hpath, fun j v hv => ?_, ?_, fun g d hg => ?_, fun U hU => ?_⟩
  · rw [G.uniq] at hv ⊢
    show (if v ∈ jumps _ then _ else _) = _
    rw [ite_eq_left (show v ∈ jumps (Sec27G1.recPath (sidePath (Sk26.futPath γ h' c')) (slow κ ℓ) j) from hv)]
    show mark γ h' c' (invL (slow κ ℓ) v) (invR (slow κ ℓ) v) = _
    rw [mark_seen G.seen G.zero, invL_slow G.pos, invR_slow G.pos]
  · refine ⟨fun s x => K.move (φ s x), by rw [G.uniq]; exact welding_move K G.lens G.weld, fun k l p hk => ?_, fun g d hg => ?_⟩
    · obtain ⟨n, hn⟩ := K.e.surjective ⟨k, by rw [hk]; rfl⟩
      obtain rfl : (K.e n).1 = k := by rw [hn]
      exact ⟨o n.1, e n.1, G.entry n, G.read n hk⟩
    · obtain ⟨n, rfl, rfl⟩ := hgap g d hg
      exact ⟨(K.e n).1, (K.e n).2, G.entry n⟩
  · obtain ⟨n, rfl, rfl⟩ := hgap g d hg
    obtain ⟨h1, h2, h3⟩ := hchart n
    obtain ⟨⟨l₀, p₀⟩, hp⟩ := Option.isSome_iff_exists.1 ((halfChain_isSome r n.1).1 n.2)
    exact ⟨h1, h2, comp_plane.2 (by rw [h3, G.open_eq]; exact comp_image _ (G.half.path _ l₀ p₀ hp).bead.comp)⟩
  · have hU' := comp_plane.1 hU
    set M := ah s⁻¹ (c'.η (-a)) (seen_back G.seen G.zero).ne with hM
    have hs1 : ∀ E, M.symm '' (M '' E) = E := fun E => by rw [image_image]; simp only [M.symm_apply_apply, image_id']
    have hs2 : ∀ E, M '' (M.symm '' E) = E := fun E => by rw [image_image]; simp only [M.apply_symm_apply, image_id']
    have h1 := comp_image M.symm hU'
    rw [G.open_eq, ← hM, hs1] at h1
    obtain ⟨n, ⟨hn, h2⟩, -⟩ := G.half.core.lift.all _ h1
    refine ⟨o n, e n, by rw [G.incr_eq]; exact G.half.gap G.thin hn, ?_⟩
    have h3 := (hchart ⟨n, (halfChain_isSome r n).2 hn⟩).2.2
    rw [show V (⟨n, (halfChain_isSome r n).2 hn⟩ : Occ (halfChain r)).1 = V n from rfl, h2, hs2] at h3
    exact (OnePoint.coe_injective.image_injective h3).symm

end Good

end MoT.S31CH
