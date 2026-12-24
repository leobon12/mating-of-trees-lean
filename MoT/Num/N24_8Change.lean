import MoT.Num.N24_8View
import MoT.Num.N24_8Turns

/-!
# 24.8: from two views of a cap to the change of the plane

`exists_U`: the round cap `V` of the disk is, in the closed half-plane of a view, the trace of an open set `U`. `change`: two views of one cap give the structure `Change` of `N24_8Pair`.
`to_disk`: the comparison up to the exit from `U` in the half-plane gives the comparison up to the exit from `V` in the disk. `exists_m`: the change of the plane on the closed half-plane.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_8

variable {Φ Φ₁ Φ₂ : SphereMap} {Ψ Ψ₁ Ψ₂ : ℂ → ℂ} {β β₁ β₂ : ℂ → ℝ} {c k : ℝ} {V U : Set ℂ} {m : SphereMap} {F : ℂ → ℂ}

theorem dpts : points dWin = Metric.ball (0 : ℂ) 1 := N72_0Fin.Loj.points_dWin'

theorem cap_pts (hV : RoundCap V) : points (win V) = V ∩ Metric.ball 0 1 := by
  obtain ⟨c, r, -, rfl⟩ := hV
  show interior _ = _
  rw [interior_inter, Metric.isOpen_ball.interior_eq, interior_closedBall (0 : ℂ) one_ne_zero, inter_assoc,
    inter_eq_self_of_subset_right Metric.ball_subset_closedBall]

theorem cap_le (hV : RoundCap V) : win V ≤ dWin := fun z hz => by
  have h : z ∈ points (win V) := hz
  rw [cap_pts hV] at h
  show z ∈ points dWin
  rw [dpts]; exact h.2

theorem cap_sc (hV : RoundCap V) (hne : (V ∩ Metric.ball 0 1).Nonempty) : N24_3Fin.SC (points (win V)) := by
  have h := cap_pts hV
  refine N43_1Fin.sc_convex ?_ (by rw [h]; exact hne) fun e => ?_
  · obtain ⟨c, r, -, rfl⟩ := hV
    rw [h]; exact ((convex_ball _ _).inter (convex_closedBall _ _)).inter (convex_ball _ _)
  · have h1 : (2 : ℂ) ∈ points (win V) := e ▸ mem_univ _
    rw [h] at h1
    have := h1.2
    rw [mem_ball_zero_iff] at this
    norm_num at this

/-- The closed half-plane is mapped into the closed disk. -/
theorem Vw.disk (h : Vw Φ Ψ β c) {x : Sph} (hx : x ∈ closure half) : Φ x ∈ pt '' Metric.closedBall (0 : ℂ) 1 := by
  have h1 : IsClosed (pt '' Metric.closedBall (0 : ℂ) 1) := ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  refine closure_minimal ?_ h1 (h.ext.2.image_closure (mem_image_of_mem _ hx))
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨p, hp, e⟩ := h.ext.1.2.2.1.mapsTo hy
  rw [dpts] at hp
  exact ⟨p, Metric.ball_subset_closedBall hp, e⟩

/-- A real point is on the circle. -/
theorem Vw.rim (h : Vw Φ Ψ β c) {y : ℝ} {w : ℂ} (e : Φ (realPt y) = pt w) : w ∈ Metric.sphere (0 : ℂ) 1 := by
  have hc : realPt y ∈ closure half := frontier_subset_closure (N56_9Fin.real_front y)
  obtain ⟨p, hp, e1⟩ := h.disk hc
  obtain rfl : p = w := OnePoint.coe_injective (e1.trans e)
  rw [mem_closedBall_zero_iff] at hp
  rw [mem_sphere_zero_iff_norm]
  refine le_antisymm hp (not_lt.1 fun hlt => ?_)
  have hd : p ∈ points dWin := by rw [dpts, mem_ball_zero_iff]; exact hlt
  have h1 := h.inj hc (subset_closure ⟨_, h.gb.mapsTo hd, rfl⟩) (e.trans (h.up hd).symm)
  exact real_not_half y (h1 ▸ ⟨_, h.gb.mapsTo hd, rfl⟩)

theorem exists_U (h : Vw Φ Ψ β c) (hV : RoundCap V) (hp : Φ pole ∉ pt '' V) : ∃ U : Set ℂ, IsOpen U ∧ ∀ q ∈ closure half, (q ∈ sph U ↔ Φ q ∈ pt '' V) := by
  obtain ⟨a, r, -, rfl⟩ := hV
  obtain ⟨G, hG, e⟩ := continuousOn_iff'.1 h.ext.2 (pt '' Metric.ball a r) (OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball)
  have key : ∀ q ∈ closure half, (q ∈ G ↔ Φ q ∈ pt '' (Metric.ball a r ∩ Metric.closedBall 0 1)) := fun q hq => by
    have h1 : q ∈ Φ ⁻¹' (pt '' Metric.ball a r) ∩ closure half ↔ q ∈ G ∩ closure half := by rw [e]
    constructor
    · intro h2
      obtain ⟨⟨p, h3, h4⟩, -⟩ := h1.2 ⟨h2, hq⟩
      obtain ⟨p', h5, h6⟩ := h.disk hq
      obtain rfl : p = p' := OnePoint.coe_injective (h4.trans h6.symm)
      exact ⟨p, ⟨h3, h5⟩, h4⟩
    · rintro ⟨p, h3, h4⟩; exact (h1.1 ⟨⟨p, h3.1, h4⟩, hq⟩).1
  refine ⟨pt ⁻¹' G, hG.preimage OnePoint.continuous_coe, fun q hq => ?_⟩
  rw [← key q hq]
  constructor
  · rintro ⟨p, hp', rfl⟩; exact hp'
  · intro h2
    induction q using OnePoint.rec with
    | infty => exact absurd ((key _ hq).1 h2) hp
    | coe p => exact ⟨p, h2, rfl⟩

/-- The window of the cap in the half-plane. -/
theorem low_U (h : Vw Φ Ψ β c) (hV : RoundCap V) (hU : ∀ q ∈ closure half, (q ∈ sph U ↔ Φ q ∈ pt '' V)) : points (low Φ (win V)) = H ∩ U := by
  rw [low_pts h, cap_pts hV]
  ext z
  refine and_congr_right fun hz => ?_
  have h1 := hU (pt z) (subset_closure ⟨z, hz, rfl⟩)
  have h2 : pt z ∈ sph U ↔ z ∈ U := ⟨fun ⟨p, hp, e⟩ => (show p = z from OnePoint.coe_injective e) ▸ hp, fun h => ⟨z, h, rfl⟩⟩
  rw [h2, h.val hz] at h1
  rw [h1]
  constructor
  · intro h3; exact ⟨_, h3.1, rfl⟩
  · rintro ⟨p, hp, e⟩
    rw [show p = localCoord Φ z from OnePoint.coe_injective e] at hp
    exact ⟨hp, by rw [← dpts]; exact h.fb.mapsTo hz⟩

/-- **The change of the plane between two views of a cap.** -/
theorem change (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) (hV : RoundCap V) (hne : (V ∩ Metric.ball 0 1).Nonempty) (hF : EqOn F (Ψ₁ ∘ localCoord Φ₂) H)
    (hm : ContinuousOn m (closure half)) (hmm : MapsTo m (closure half) (closure half)) (hΦ : ∀ x ∈ closure half, Φ₁ (m x) = Φ₂ x)
    (hmF : ∀ z ∈ H, m (pt z) = pt (F z)) (hp : Φ₂ pole ∉ pt '' V) (hUo : IsOpen U) (hU : ∀ q ∈ closure half, (q ∈ sph U ↔ Φ₁ q ∈ pt '' V)) :
    Change (low Φ₂ (win V)) (low Φ₁ (win V)) F (Ψ₂ ∘ localCoord Φ₁) (fun v => β₁ (localCoord Φ₂ v) - β₂ (localCoord Φ₂ v)) m U where
  conf := h₁.conf h₂ (cap_le hV) (cap_sc hV hne) hF
  low := low_le h₂ _
  up := low_le h₁ _
  opn := hUo
  eq := fun z hz => hmF z (low_le h₂ _ hz)
  cont := hm
  inj := fun x hx y hy e => h₂.inj hx hy (by rw [← hΦ x hx, ← hΦ y hy, e])
  maps := hmm
  back := fun x hx hh hUx => by
    have h1 := (hU _ (hmm hx)).1 hUx
    rw [hΦ x hx] at h1
    obtain ⟨p, hp, e⟩ := h1
    obtain ⟨q, hq, e'⟩ := hh
    have hpd : p ∈ points dWin := by
      have h2 := h₁.val hq
      rw [e', hΦ x hx, ← e] at h2
      rw [show p = localCoord Φ₁ q from OnePoint.coe_injective h2]; exact h₁.fb.mapsTo hq
    have hpW : p ∈ points (win V) := by rw [cap_pts hV, ← dpts]; exact ⟨hp, hpd⟩
    exact ⟨Ψ₂ p, low_mem h₂ (cap_le hV) hpW, h₂.inj (subset_closure ⟨_, h₂.gb.mapsTo hpd, rfl⟩) hx ((h₂.up hpd).trans e)⟩
  pole := fun h => hp (by rw [← hΦ pole N17_2Chart.pole_mem]; exact (hU _ (hmm N17_2Chart.pole_mem)).1 h)

/-- **Back to the disk.** -/
theorem to_disk (h₁ : Vw Φ₁ Ψ₁ β₁ c) (hm : ContinuousOn m (closure half)) (hmm : MapsTo m (closure half) (closure half)) (hΦ : ∀ x ∈ closure half, Φ₁ (m x) = Φ₂ x)
    (hUo : IsOpen U) (hU : ∀ q ∈ closure half, (q ∈ sph U ↔ Φ₁ q ∈ pt '' V)) {X Y : Curve} (hX : X.trace ⊆ closure half) (hY : Y.trace ⊆ closure half)
    (h : X.through (sph U)ᶜ = (Y.map m).through (sph U)ᶜ) : (X.map Φ₁).through (pt '' V)ᶜ = (Y.map Φ₂).through (pt '' V)ᶜ := by
  have hA : IsClosed (sph U)ᶜ := (sph_open hUo).isClosed_compl
  have hq : ∀ q ∈ closure half, (q ∈ (sph U)ᶜ ↔ Φ₁ q ∈ (pt '' V)ᶜ) := fun q hq => not_congr (hU q hq)
  have hmY : ContinuousOn m Y.trace := hm.mono hY
  have hs : (Y.map m).trace ⊆ closure half := by
    rw [N67_1Fin.trace_map' hmY]; rintro _ ⟨x, hx, rfl⟩; exact hmm (hY hx)
  have e : Y.map Φ₂ = (Y.map m).map Φ₁ := by
    rw [N67_1Fin.map_map' hmY (h₁.ext.2.mono (by rw [← N67_1Fin.trace_map' hmY]; exact hs))]
    exact N17_2Chart.map_congr hY fun x hx => (hΦ x hx).symm
  rw [e, N7_4Fin.map_through hX h₁.ext.2 hA hq, h, N7_4Fin.map_through hs h₁.ext.2 hA hq]

/-- The change of the plane on the closed half-plane. -/
theorem exists_m (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) : ∃ m : SphereMap, ContinuousOn m (closure half) ∧ MapsTo m (closure half) (closure half) ∧
    (∀ x ∈ closure half, Φ₁ (m x) = Φ₂ x) ∧ ∀ z ∈ H, m (pt z) = pt ((Ψ₁ ∘ localCoord Φ₂) z) := by
  have hc : IsCompact (closure half) := isClosed_closure.isCompact
  have hs : ∀ x ∈ closure half, ∃ y ∈ closure half, Φ₁ y = Φ₂ x := fun x hx => by
    have h1 : Φ₂ x ∈ closure (onSphere dWin) := by
      have := h₂.ext.2.image_closure (mem_image_of_mem _ hx)
      rwa [h₂.ext.1.2.2.1.image_eq] at this
    refine closure_minimal ?_ (hc.image_of_continuousOn h₁.ext.2).isClosed h1
    rw [← h₁.ext.1.2.2.1.image_eq]; exact image_mono subset_closure
  choose! m hm1 hm2 using hs
  refine ⟨m, ?_, hm1, hm2, fun z hz => ?_⟩
  · refine continuousOn_iff_isClosed.2 fun A hA => ?_
    have h3 : IsClosed (Φ₁ '' (A ∩ closure half)) := ((hc.inter_left hA).image_of_continuousOn (h₁.ext.2.mono inter_subset_right)).isClosed
    obtain ⟨B, hB, e⟩ := continuousOn_iff_isClosed.1 h₂.ext.2 _ h3
    refine ⟨B, hB, ?_⟩
    rw [← e]
    ext x
    refine and_congr_left fun hx => ⟨fun h => ⟨m x, ⟨h, hm1 x hx⟩, hm2 x hx⟩, ?_⟩
    rintro ⟨y, ⟨hy, hy'⟩, e'⟩
    show m x ∈ A
    rwa [h₁.inj (hm1 x hx) hy' ((hm2 x hx).trans e'.symm)]
  · have hx : pt z ∈ closure half := subset_closure ⟨z, hz, rfl⟩
    have hw := h₂.fb.mapsTo hz
    exact h₁.inj (hm1 _ hx) (subset_closure ⟨_, h₁.gb.mapsTo hw, rfl⟩) (by rw [hm2 _ hx, h₂.val hz]; exact (h₁.up hw).symm)

end MoT.Num.N24_8
