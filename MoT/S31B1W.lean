import MoT.S31B1V
import MoT.S31B3F

/-!
# Piece 31.B1, part W: the circle disks (deterministic)

`Both.circle`: every circle disk `U'` of `x'` has a circle disk `U` of `x`, which is disconnected `u` later, and a map `ψ` which is continuous on the
closure of `U'`, conformal from `U'` onto `U`, carries the field, and is `onChord` on the chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31 MoT.S28C1 MoT.S33J1 MoT.S31B3

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {d d' : CutData} {φ φ' : Side → Pos → Pos} {e : Side} {U' : Set ℂ} {b' : Sweep}

/-- The point `p` is on the boundary of the half-plane, `∞` included. -/
def OnEdge (p : Sph) : Prop := p = pole ∨ ∃ y : ℝ, p = realPt y

theorem OnEdge.mem {p : Sph} (hp : OnEdge p) : p ∈ closure half := by
  rcases hp with rfl | ⟨y, rfl⟩
  · exact N1_1.pole_mem_closure_half
  · exact N9_8.realPt_mem_closure_half y

/-- The boundary of a circle disk is on the chord. -/
theorem edge_chord (h : IsBubble (capOf x.2) e U' b') (ho : b'.op = ⊥) {p : Sph} (hp : OnEdge p) : ∃ t, b'.F p = pt ((capOf x.2).η t) := by
  rcases hp with rfl | ⟨y, rfl⟩
  · exact ⟨_, h.root⟩
  · exact ⟨_, h.swept y (op_lt ho y)⟩

/-- A disk of `x'` and its partner: the circle disk `U` of `x`, and the identification `ψ`. -/
structure Partner (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (e : Side) (U' U : Set ℂ) (ψ : ℂ → ℂ) : Prop where
  bub : ∃ b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥
  time : closeNat γ x U = u + closeNat γ x' U'
  cont : ContinuousOn ψ (closure U')
  agree : ∀ z ∈ closure U', z ∈ range (capOf x'.2).η → ψ z = onChord γ x x' u z
  diff : DifferentiableOn ℂ ψ U'
  bij : BijOn ψ U' U
  field : restrictField (win U') x'.1 = chg γ (win U') ψ x.1

theorem Both.circle (B : Both γ x x' u d d' φ φ') (hb' : IsBubble (capOf x'.2) e U' b') (ho : b'.op = ⊥) : ∃ U ψ, Partner γ x x' u e U' U ψ := by
  have R := B.ready
  have R' := B.ready'
  -- the jump of the disk, and the disk of the shifted jump
  obtain ⟨e₀, v', b₁, hN', -⟩ := exists_nice B.smp' hb'.comp (circle_inner R'.drives hb' ho)
  obtain rfl := one_side_det B.smp' hN'.bub hb'
  have hgF : Lev.IsGoodPath (forestOf γ x e₀).path := (B.fine.good e₀).1
  have hj' := hN'.jump
  rw [B.shift] at hj'
  have hv0 : 0 < v' := shift_pos hj'
  have hj := (shift_jumps hgF hv0).1 hj'
  obtain ⟨U, b, hN⟩ := B.smp.nice hj
  have hjump : Lev.jump (forestOf γ x' e₀).path v' = Lev.jump (forestOf γ x e₀).path (u + v') := by rw [B.shift]; exact shift_jump hgF hv0
  have hct : ∀ H ∈ Icc 0 (Lev.jump (forestOf γ x e₀).path (u + v')), Lev.circleTime (forestOf γ x e₀).path (u + v') H = u + Lev.circleTime (forestOf γ x' e₀).path v' H := fun H hH => by
    rw [B.shift]
    exact shift_circle hgF hv0 H ((B.fine.core e₀).circle_passage _ hj H hH).1
  have hmk : RDisk.mk γ (bubbleField γ x'.1 b₁) = RDisk.mk γ (bubbleField γ x.1 b) := by rw [hN'.disk, hN.disk, B.shift, shift_disk hj']
  obtain ⟨α, β, hα, hf⟩ := affine_of hmk
  obtain ⟨len, hz⟩ := pair_len R hN.bub hα hf
  -- the times at the boundary points
  have times : ∀ᵐ y ∂rootLen γ (bubbleField γ x'.1 b₁), natClock γ x (b.T (α * y + β)) = u + natClock γ x' (b₁.T y) := by
    have h3 := hN.ae
    rw [len] at h3
    have h4 := ae_of_ae_map (by fun_prop : Measurable fun y : ℝ => α * y + β).aemeasurable h3
    filter_upwards [hN'.ae, h4] with y k1 k2
    rw [k2.2, hct _ (hN.z_mem _), k1.2, hz y, hjump]
  -- the two charts on the boundary
  have bdry : ∀ p, OnEdge p → ∀ z, pt z = b₁.F p → b.F (atInfinity (affChart α β) p) = pt (onChord γ x x' u z) := fun p hp z hpz => by
    have hzr : z ∈ range (capOf x'.2).η := by
      obtain ⟨t, ht⟩ := edge_chord hN'.bub hN'.op hp
      exact ⟨t, S33P4.pt_inj (ht.symm.trans hpz.symm)⟩
    set G : Set ℝ := {y | b₁.op < (along e₀ y : ℝ) ∧ natClock γ x (b.T (α * y + β)) = u + natClock γ x' (b₁.T y)} with hG
    have h1 : p ∈ closure (realPt '' G) := arc_dense R' hN'.bub times (hp.imp id fun ⟨y, h⟩ => ⟨y, h, by rw [hN'.op]; exact bot_le⟩)
    have hne : (𝓝[realPt '' G] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
    have hsub : realPt '' G ⊆ closure half := by rintro _ ⟨y, -, rfl⟩; exact N9_8.realPt_mem_closure_half y
    have t1 : Tendsto (fun q => b.F (atInfinity (affChart α β) q)) (𝓝[realPt '' G] p) (𝓝 (b.F (atInfinity (affChart α β) p))) := by
      have hc : ContinuousOn (fun q => b.F (atInfinity (affChart α β) q)) (closure half) :=
        hN.bub.chart.2.comp (S35S4B.continuous_affSph β hα).continuousOn (S35S4B.affSph_closed β hα)
      exact (hc p hp.mem).mono hsub
    have t2 : Tendsto (fun q => value (b₁.F q)) (𝓝[realPt '' G] p) (𝓝[range (capOf x'.2).η] z) := by
      have h2 : Tendsto (fun q => pt (value (b₁.F q))) (𝓝[realPt '' G] p) (𝓝 (pt z)) := by
        rw [hpz]
        refine ((hN'.bub.chart.2 p hp.mem).mono hsub : Tendsto _ _ _).congr' (eventually_nhdsWithin_of_forall ?_)
        rintro _ ⟨y, hy, rfl⟩
        show b₁.F (realPt y) = pt (value (b₁.F (realPt y)))
        rw [hN'.bub.swept y hy.1]; rfl
      refine tendsto_nhdsWithin_iff.2 ⟨OnePoint.isOpenEmbedding_coe.isInducing.tendsto_nhds_iff.2 h2, eventually_nhdsWithin_of_forall ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      rw [hN'.bub.swept y hy.1]; exact ⟨_, rfl⟩
    have t3 : Tendsto (fun q => pt (onChord γ x x' u (value (b₁.F q)))) (𝓝[realPt '' G] p) (𝓝 (pt (onChord γ x x' u z))) :=
      (OnePoint.continuous_coe.tendsto _).comp (Tendsto.comp (B.chord_cont z hzr) t2)
    refine tendsto_nhds_unique (t1.congr' (eventually_nhdsWithin_of_forall ?_)) t3
    rintro _ ⟨y, hy, rfl⟩
    rw [hN'.bub.swept y hy.1, aff_pt, hN.bub.swept _ (op_lt hN.op _)]
    show pt _ = pt (onChord γ x x' u ((capOf x'.2).η (b₁.T y)))
    rw [B.at_cap, ← hy.2, R.clock.2.2.2]
  -- the first chart glues no more than the second
  have inner : ∀ w ∈ IGBlueprint.H, b₁.F (pt w) ∈ pt '' U' := fun w hw => hN'.bub.chart.1.2.2.1.mapsTo (mem_image_of_mem _ hw)
  have outer : ∀ p, OnEdge p → b₁.F p ∉ pt '' U' := fun p hp h => by
    obtain ⟨t, ht⟩ := edge_chord hN'.bub hN'.op hp
    obtain ⟨z, hz, e⟩ := h
    rw [ht] at e
    exact (S29N0.comp_sub hb'.comp hz).2 ⟨t, (S33P4.pt_inj e).symm⟩
  have cases : ∀ p ∈ closure half, (∃ w ∈ IGBlueprint.H, p = pt w) ∨ OnEdge p := fun p hp => by
    rcases S35S4B.closed_cases hp with h | h | h
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  have hi : ∀ p ∈ closure half, ∀ q ∈ closure half, b₁.F p = b₁.F q → b.F (atInfinity (affChart α β) p) = b.F (atInfinity (affChart α β) q) := by
    intro p hp q hq h
    rcases cases p hp with ⟨w, hw, rfl⟩ | hp' <;> rcases cases q hq with ⟨w', hw', rfl⟩ | hq'
    · rw [hN'.bub.chart.1.2.2.1.injOn (mem_image_of_mem _ hw) (mem_image_of_mem _ hw') h]
    · exact absurd (h ▸ inner w hw) (outer q hq')
    · exact absurd (h ▸ inner w' hw') (outer p hp')
    · obtain ⟨t, ht⟩ := edge_chord hN'.bub hN'.op hp'
      rw [bdry p hp' _ ht.symm, bdry q hq' _ (ht.symm.trans h)]
  obtain ⟨ψ, hc, hs, g, g1, g2, g3, g4⟩ := exists_shut (β := β) hN'.bub.chart hN.bub.chart hi (bub_bounded R hN.bub) hα
  obtain ⟨k1, k2, k3⟩ := bead_conf (γ := γ) (h := x.1) (h' := x'.1) hN'.bub.chart hN.bub.chart (S34J1.bubble_sub hN'.bub) (S34J1.bubble_sub hN.bub) hα g1 g2 g3 g4 hf
  refine ⟨U, ψ, ⟨b, hN.bub, hN.op⟩, ?_, hc, fun z hz hzr => ?_, k1, k2, k3⟩
  · show natClock γ x (closeCap (capOf x.2) U) = u + natClock γ x' (closeCap (capOf x'.2) U')
    rw [hN.close, hN'.close, hct 0 ⟨le_rfl, le_of_lt hj⟩]
  · have h1 := mem_shut hz
    rw [N77_3Fin.closure_eq hN'.bub.chart] at h1
    obtain ⟨p, hp, hpz⟩ := h1
    rcases cases p hp with ⟨w, hw, rfl⟩ | hp'
    · obtain ⟨z', hz', e⟩ := inner w hw
      obtain rfl := S33P4.pt_inj (e.trans hpz)
      exact absurd hzr (S29N0.comp_sub hb'.comp hz').2
    · exact S33P4.pt_inj ((hs p hp z hpz.symm).trans (bdry p hp' z hpz.symm))

end MoT.S31B1
