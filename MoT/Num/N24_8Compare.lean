import MoT.Num.N24_8Change

/-!
# 24.8: the comparison of two views of one cap

`TwoV`: two views of the cap `V` with one word `w`, the two hosts of a list of seeds, and one field `x` read by both. `view_free`: the stopped arms agree up to the exit from `V` if `V` does not
meet the circle. `view_aff`: the same if the two views have a common point at infinity (the change of the plane is `z ↦ l z + τ`), the same lift, and the same sides on the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded)

namespace MoT.Num.N24_8

variable {C : Set Sample} {K : ℝ} {w : Word} {V : Set ℂ} {ζ : ℕ → ℂ} {Φ₁ Φ₂ : SphereMap} {Ψ₁ Ψ₂ : ℂ → ℂ} {β₁ β₂ : ℂ → ℝ} {c : ℝ} {g₁ g₂ : HField} {x : Fld (win V)}
  {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

structure TwoV (C : Set Sample) (K : ℝ) (w : Word) (V : Set ℂ) (ζ : ℕ → ℂ) (Φ₁ Φ₂ : SphereMap) (Ψ₁ Ψ₂ : ℂ → ℂ) (β₁ β₂ : ℂ → ℝ) (c : ℝ) (g₁ g₂ : HField) (x : Fld (win V)) :
    Prop where
  v₁ : Vw Φ₁ Ψ₁ β₁ c
  v₂ : Vw Φ₂ Ψ₂ β₂ c
  cap : RoundCap V
  p₁ : Φ₁ pole ∉ pt '' V
  p₂ : Φ₂ pole ∉ pt '' V
  hc : ∀ y ∈ (w.outerSteps K).changes, y = 0
  seed : ∀ j, ζ j ∈ points dWin
  H₁ : Host C K w (fun j => Ψ₁ (ζ j)) g₁
  H₂ : Host C K w (fun j => Ψ₂ (ζ j)) g₂
  r₁ : Rd (dual K) (win V) Ψ₁ β₁ (centeredOut (dual K) g₁) x
  r₂ : Rd (dual K) (win V) Ψ₂ β₂ (centeredOut (dual K) g₂) x

/-- The rays in the second plane have their links with every field which is related to `h₂` by the change `F` of the plane. -/
def LinkOK (K : ℝ) (w : Word) (D V : Window) (F G : ℂ → ℂ) (A : ℂ → ℝ) (z : ℕ → ℂ) (h₂ : HField) : Prop :=
  ∀ h₁, Corr (dual K) D F A h₂ h₁ → ∀ s : Side, ∀ j, z j ∈ points D → Link (dual K) s.θ (w.outerSteps K) D V F G (z j) h₂ h₁

/-- The relation of `Change` for two views of `V`. -/
abbrev ViewLink (K : ℝ) (w : Word) (V : Set ℂ) (ζ : ℕ → ℂ) (Φ₁ Φ₂ : SphereMap) (Ψ₂ : ℂ → ℂ) (β₁ β₂ : ℂ → ℝ) (F : ℂ → ℂ) (h₂ : HField) : Prop :=
  LinkOK K w (low Φ₂ (win V)) (low Φ₁ (win V)) F (Ψ₂ ∘ localCoord Φ₁) (fun v => β₁ (localCoord Φ₂ v) - β₂ (localCoord Φ₂ v)) (fun j => Ψ₂ (ζ j)) h₂

theorem TwoV.links (T : TwoV C K w V ζ Φ₁ Φ₂ Ψ₁ Ψ₂ β₁ β₂ c g₁ g₂ x) {F : ℂ → ℂ} (hF : EqOn F (Ψ₁ ∘ localCoord Φ₂) H)
    (hL : ViewLink K w V ζ Φ₁ Φ₂ Ψ₂ β₁ β₂ F (centeredOut (dual K) g₂)) :
    Links K w (low Φ₂ (win V)) (low Φ₁ (win V)) F (Ψ₂ ∘ localCoord Φ₁) (fun j => Ψ₂ (ζ j)) g₂ g₁ := fun s j hj =>
  hL _ (fun _ _ hO => T.v₁.corr T.v₂ (cap_le T.cap) hF T.r₁ T.r₂ fun _ hz => hO (subset_closure hz)) s j hj

theorem seat_sub {z : ℕ → ℂ} {u : ℂ} {g : HField} (h : Seat C K w z u g) (hc : ∀ y ∈ (w.outerSteps K).changes, y = 0) (s : Side) :
    ((stoppedArm K w u g s).map exchange).trace ⊆ closure half := by
  obtain ⟨L, τ, S, e⟩ := h.main hc s ∅
  rw [e]; exact (N67_1Fin.part_sub le_rfl S.time.1.le S.time.2.le).trans L.sub

/-- **A cap which does not meet the circle.** -/
theorem view_free (hK : narrow K) (hLd : Loaded (dual K) C J Q E) (T : TwoV C K w V ζ Φ₁ Φ₂ Ψ₁ Ψ₂ β₁ β₂ c g₁ g₂ x)
    (hL : ViewLink K w V ζ Φ₁ Φ₂ Ψ₂ β₁ β₂ (Ψ₁ ∘ localCoord Φ₂) (centeredOut (dual K) g₂)) (hV : V ∩ Metric.sphere 0 1 = ∅) {j : ℕ} (hj : ζ j ∈ V) (s : Side) :
    (((stoppedArm K w (-(Ψ₁ (ζ j))⁻¹) g₁ s).map exchange).map Φ₁).through (pt '' V)ᶜ = (((stoppedArm K w (-(Ψ₂ (ζ j))⁻¹) g₂ s).map exchange).map Φ₂).through (pt '' V)ᶜ := by
  obtain ⟨m, m1, m2, m3, m4⟩ := exists_m T.v₁ T.v₂
  obtain ⟨U, hUo, hU⟩ := exists_U T.v₁ T.cap T.p₁
  have hjW : ζ j ∈ points (win V) := by rw [cap_pts T.cap, ← dpts]; exact ⟨hj, T.seed j⟩
  have Ch := change T.v₁ T.v₂ T.cap ⟨_, hj, dpts ▸ T.seed j⟩ (F := Ψ₁ ∘ localCoord Φ₂) (fun _ _ => rfl) m1 m2 m3 m4 T.p₂ hUo hU
  have e : ∀ i, (Ψ₁ ∘ localCoord Φ₂) (Ψ₂ (ζ i)) = Ψ₁ (ζ i) := fun i => congrArg Ψ₁ (T.v₂.back (T.seed i))
  have H₁ : Host C K w (fun i => (Ψ₁ ∘ localCoord Φ₂) (Ψ₂ (ζ i))) g₁ := by simp only [e]; exact T.H₁
  have key := pair_free hK hLd Ch H₁ T.H₂ T.hc (fun i => T.v₂.gb.mapsTo (T.seed i)) (T.links (fun _ _ => rfl) hL) (low_mem T.v₂ (cap_le T.cap) hjW) (fun y hy => by
    obtain ⟨p, hp, e'⟩ := (hU _ (frontier_subset_closure (N56_9Fin.real_front y))).1 (mem_sph.2 hy)
    exact (hV ▸ (⟨hp, T.v₁.rim e'.symm⟩ : p ∈ V ∩ Metric.sphere 0 1) : p ∈ (∅ : Set ℂ))) s
  simp only [e] at key
  exact to_disk T.v₁ m1 m2 m3 hUo hU (seat_sub (T.H₁.seat j) T.hc s) (seat_sub (T.H₂.seat j) T.hc s) key

/-- **Two views with a common point at infinity.** -/
theorem view_aff (hK : narrow K) (hLd : Loaded (dual K) C J Q E) (T : TwoV C K w V ζ Φ₁ Φ₂ Ψ₁ Ψ₂ β₁ β₂ c g₁ g₂ x) {l τ : ℝ} (hl : 0 < l)
    (hΦ : ∀ q ∈ closure half, Φ₁ (mvS l τ q) = Φ₂ q) (hL : ViewLink K w V ζ Φ₁ Φ₂ Ψ₂ β₁ β₂ (mv l τ) (centeredOut (dual K) g₂))
    (hβ : ∀ v ∈ points (win V), β₁ v = β₂ v) (z₁ : Φ₁ (pt 0) ∉ pt '' V) (z₂ : Φ₂ (pt 0) ∉ pt '' V)
    (hs : ∀ v ∈ V ∩ Metric.sphere 0 1, ∃ (σ : Side) (y₁ y₂ : ℝ), y₁ ∈ σ.ray ∧ y₂ ∈ σ.ray ∧ Φ₁ (realPt y₁) = pt v ∧ Φ₂ (realPt y₂) = pt v) {j : ℕ} (hj : ζ j ∈ V) (s : Side) :
    (((stoppedArm K w (-(Ψ₁ (ζ j))⁻¹) g₁ s).map exchange).map Φ₁).through (pt '' V)ᶜ = (((stoppedArm K w (-(Ψ₂ (ζ j))⁻¹) g₂ s).map exchange).map Φ₂).through (pt '' V)ᶜ := by
  have v₁ := T.v₁; have v₂ := T.v₂
  have hW := cap_le T.cap
  have rc : ∀ y : ℝ, realPt y ∈ closure half := fun y => frontier_subset_closure (N56_9Fin.real_front y)
  obtain ⟨U, hUo, hU⟩ := exists_U v₁ T.cap T.p₁
  have hjW : ζ j ∈ points (win V) := by rw [cap_pts T.cap, ← dpts]; exact ⟨hj, T.seed j⟩
  have hF : EqOn (mv l τ) (Ψ₁ ∘ localCoord Φ₂) H := fun z hz => by
    have h1 : localCoord Φ₂ z = localCoord Φ₁ (mv l τ z) := by
      show value (Φ₂ (pt z)) = value (Φ₁ (pt (mv l τ z))); rw [← hΦ _ (subset_closure ⟨z, hz, rfl⟩)]; rfl
    show _ = Ψ₁ (localCoord Φ₂ z)
    rw [h1, v₁.inv _ ((mv_up hl).2 hz)]
  have mm : MapsTo (mvS l τ) (closure half) (closure half) := by
    have h1 : MapsTo (mvS l τ) half half := fun q hq => (mvS_half hl).2 hq
    exact h1.closure (mvS_cont hl)
  have Ch := change v₁ v₂ T.cap ⟨_, hj, dpts ▸ T.seed j⟩ hF (mvS_cont hl).continuousOn mm hΦ (fun _ _ => rfl) T.p₂ hUo hU
  have e : ∀ i, mv l τ (Ψ₂ (ζ i)) = Ψ₁ (ζ i) := fun i => by
    rw [hF (v₂.gb.mapsTo (T.seed i))]; exact congrArg Ψ₁ (v₂.back (T.seed i))
  have H₁ : Host C K w (fun i => mv l τ (Ψ₂ (ζ i))) g₁ := by simp only [e]; exact T.H₁
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  set h₂ := centeredOut (dual K) g₂ with hh₂
  set h' : HField := pullAdd hWin (mv l⁻¹ (-(l⁻¹ * τ))) (fun _ => 0) h₂ with hh'
  have fit : pullAdd hWin (mv l τ) (fun _ => 0) h' = h₂ := by
    rw [hh', N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (a := fun _ => 0) (b := fun _ => 0) mv_diff.differentiableOn (mv_inj hl').injOn
      (fun z (hz : z ∈ H) => (mv_up hl').2 hz) continuousOn_const mv_diff.differentiableOn (mv_inj hl).injOn (fun z (hz : z ∈ H) => (mv_up hl).2 hz) continuousOn_const]
    exact (N14_1.pullAdd_congrOn (fun z _ => mv_left hl z) (fun _ _ => add_zero 0) h₂).trans (N27_1Q9.pull_id h₂)
  have r' : Rd (dual K) (win V) Ψ₁ β₁ h' x := by
    have h1 := T.r₂
    unfold Rd at h1 ⊢
    rw [h1, ← hh₂, ← fit, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (a := fun _ => 0) (b := fun v => -chi (dual K) * β₂ v) mv_diff.differentiableOn (mv_inj hl).injOn
      (fun z (hz : z ∈ H) => (mv_up hl).2 hz) continuousOn_const (v₂.gd.mono hW) (v₂.gb.injOn.mono hW) (v₂.gb.mapsTo.mono_left hW) (continuousOn_const.mul (v₂.cont.mono hW))]
    refine N14_1.pullAdd_congrOn (fun v hv => ?_) (fun v hv => ?_) h'
    · show mv l τ (Ψ₂ v) = Ψ₁ v
      rw [hF (v₂.gb.mapsTo (hW hv))]; exact congrArg Ψ₁ (v₂.back (hW hv))
    · show 0 + -chi (dual K) * β₂ v = _
      rw [hβ v hv, zero_add]
  have hwin : win (H ∩ U) = low Φ₁ (win V) := by
    have h1 : points (win (H ∩ U)) = points (low Φ₁ (win V)) := by
      rw [low_U v₁ T.cap hU]; exact (hWin.isOpen.inter hUo).interior_eq
    exact TopologicalSpace.Opens.ext h1
  have hsame : N65_4Fin.Same U (centeredOut (dual K) g₁) (centeredOut (dual K) (signedIn (dual K) h')) := by
    unfold N65_4Fin.Same
    rw [N42_2.centered_signed422, hwin, T.r₁.back v₁ hW le_rfl, r'.back v₁ hW le_rfl]
  have h0 : ((0 : ℝ) : ℂ) ∉ U := fun h => z₁ (by
    have := (hU _ (rc 0)).1 (mem_sph.2 h); rwa [show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero] at this)
  have hτ : ((τ : ℝ) : ℂ) ∉ U := fun h => z₂ (by
    have := (hU _ (rc τ)).1 (mem_sph.2 h)
    rwa [show realPt τ = mvS l τ (pt 0) by rw [show (pt 0 : Sph) = realPt 0 from (congrArg pt Complex.ofReal_zero).symm, mvS_real, mul_zero, zero_add],
      hΦ _ (by rw [show (pt 0 : Sph) = realPt 0 from (congrArg pt Complex.ofReal_zero).symm]; exact rc 0)] at this)
  have hq : ∀ (s : Side) (y : ℝ), ((l * y + τ : ℝ) : ℂ) ∈ U → (l * y + τ ∈ s.ray ↔ y ∈ s.ray) := fun s y hy => by
    obtain ⟨p, hp, e'⟩ := (hU _ (rc _)).1 (mem_sph.2 hy)
    obtain ⟨σ, y₁, y₂, a1, a2, a3, a4⟩ := hs p ⟨hp, v₁.rim e'.symm⟩
    have b1 : y₁ = l * y + τ := N7_3Fin.realPt_inj (v₁.inj (rc _) (rc _) (a3.trans e'))
    have b2 : y₂ = y := N7_3Fin.realPt_inj (v₂.inj (rc _) (rc _) (a4.trans (e'.trans (by rw [← mvS_real, hΦ _ (rc y)]))))
    rw [b1] at a1; rw [b2] at a2
    have hn : ∀ {a : ℝ}, a ∈ σ.ray → (a ∈ s.ray ↔ σ = s) := fun {a} ha => by
      constructor
      · intro ha'
        have h1 : 0 < σ.sign * a := ha
        have h2 : 0 < s.sign * a := ha'
        cases σ <;> cases s <;> simp only [Side.sign] at h1 h2 <;> first | rfl | (exfalso; linarith)
      · rintro rfl; exact ha
    rw [hn a1, hn a2]
  have key := pair_aff hK hLd hl Ch H₁ T.H₂ T.hc (fun i => v₂.gb.mapsTo (T.seed i)) (T.links hF hL) (low_mem v₂ hW hjW) (g₂' := signedIn (dual K) h') hsame
    (by unfold Fit; rw [N42_2.centered_signed422]; exact fit) h0 hτ hq s
  simp only [e] at key
  exact to_disk v₁ (mvS_cont hl).continuousOn mm hΦ hUo hU (seat_sub (T.H₁.seat j) T.hc s) (seat_sub (T.H₂.seat j) T.hc s) key

end MoT.Num.N24_8
