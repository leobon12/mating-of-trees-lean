import MoT.S31B1Y2
import MoT.S35J2B
import MoT.S31B3G

/-!
# Piece 31.B1, part Z: the map is injective and goes into the remaining domain (deterministic)

`Both.disk_near`: circle disks are dense at the chord.
`Both.mid_map`: the pasted map is as in `Sk31.MidMap`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31 MoT.S28C1 MoT.S33J1 MoT.S31B3 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {d d' : CutData} {φ φ' : Side → Pos → Pos} {q : ℂ → ℂ}

/-- A map as `Both.exists_paste` gives it. -/
structure Pasted (γ : ℝ) (x x' : HField × Curve) (u : ℝ≥0) (q : ℂ → ℂ) : Prop where
  cont : ContinuousOn q (closure (midOpen x'.2))
  chord : EqOn q (onChord γ x x' u) (range (capOf x'.2).η)
  disk : ∀ e U' b', IsBubble (capOf x'.2) e U' b' → b'.op = ⊥ → ∃ U ψ, Partner γ x x' u e U' U ψ ∧ EqOn q ψ (closure U')

/-- **Circle disks are dense at the chord.** -/
theorem Both.disk_near (B : Both γ x x' u d d' φ φ') (K : Fair (forestOf γ x')) {z : ℂ} (hz : z ∈ range (capOf x'.2).η) {N : Set ℂ} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ e U b, IsBubble (capOf x'.2) e U b ∧ b.op = ⊥ ∧ (N ∩ U).Nonempty := by
  have W := B.smp'.glue
  have R := B.ready'
  obtain ⟨s, rfl⟩ := hz
  obtain ⟨v, rfl⟩ : ∃ v, Zip.qnt γ x' v = s := ⟨_, R.clock.2.2.2 s⟩
  have h1 : (fun v => (capOf x'.2).η (Zip.qnt γ x' v)) ⁻¹' N ∈ 𝓝 v := ((S29N0.eta_cont R.drives).comp W.time.cont).continuousAt.preimage_mem_nhds (hN.mem_nhds hzN)
  obtain ⟨c, hc, h2⟩ := exists_Ico_subset_of_mem_nhds h1 ⟨v + 1, lt_add_of_pos_right v one_pos⟩
  obtain ⟨e, w, hw, hw'⟩ := K.jumps v c hc
  obtain ⟨U, b, hb⟩ := B.smp'.nice hw
  have hS : S35J2.Sized (forestOf γ x' e) := K.per e
  have h3 : (capOf x'.2).η (Zip.qnt γ x' w) = (capOf x'.2).η (Zip.qnt γ x' (Lev.circleTime (forestOf γ x' e).path w 0)) :=
    (same_iff W B.fine').2 (.rel _ _ ⟨e, (S35J2.low_root bare hS hw).symm.trans (S35J2.circle_root bare hS (K.good e).1.cadlag (K.core e) hw)⟩)
  rw [← hb.close, R.clock.2.2.2] at h3
  have h4 : (capOf x'.2).η (Zip.qnt γ x' w) ∈ closure U := by
    refine S33P4.closure_plane ?_
    rw [h3, ← hb.bub.root, N77_3Fin.closure_eq hb.bub.chart]
    exact mem_image_of_mem _ (OnEdge.mem (.inl rfl))
  exact ⟨e, U, b, hb.bub, hb.op, mem_closure_iff.1 h4 N hN (h2 ⟨hw'.1.le, hw'.2⟩)⟩

/-- An open part of the middle contains a point of a circle disk. -/
theorem Both.disk_in (B : Both γ x x' u d d' φ φ') (K : Fair (forestOf γ x')) {O : Set ℂ} (hO : IsOpen O) (hne : O.Nonempty) (hOm : O ⊆ midOpen x'.2) :
    ∃ e U b, IsBubble (capOf x'.2) e U b ∧ b.op = ⊥ ∧ (O ∩ U).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  by_cases hn : z ∈ range (capOf x'.2).η
  · exact B.disk_near K hn hO hz
  have R' := B.ready'
  obtain ⟨V, hV, -, ⟨ρ, hρ, k1, -, -⟩, -⟩ := near R' (mid_H (hOm hz)).le hn
  have hzV : z ∈ V := k1 ⟨Metric.mem_ball_self hρ, mid_H (hOm hz)⟩
  rcases kinds R' hV with ⟨e, b, hb, ho, -⟩ | ⟨e, b, hb⟩
  · exact ⟨e, V, b, hb, ho, z, hz, hzV⟩
  · exact absurd (hOm hz) (disjoint_left.1 (bead_mid R' hb) hzV)

variable (B : Both γ x x' u d d' φ φ') (M : Pasted γ x x' u q)
include B M

theorem Pasted.image {e : Side} {U' : Set ℂ} {b' : Sweep} (hb : IsBubble (capOf x'.2) e U' b') (ho : b'.op = ⊥) :
    (∃ b, IsBubble (capOf x.2) e (q '' U') b ∧ b.op = ⊥) ∧ closeNat γ x (q '' U') = u + closeNat γ x' U' ∧ q '' U' ⊆ remains γ x u := by
  obtain ⟨U, ψ, hP, h1⟩ := M.disk e U' b' hb ho
  have h2 : q '' U' = U := (image_congr fun z hz => h1 (subset_closure hz)).trans hP.bij.image_eq
  rw [h2]
  obtain ⟨b, hb₁, ho₁⟩ := hP.bub
  refine ⟨⟨b, hb₁, ho₁⟩, hP.time, (late B.ready hb₁).2 ?_⟩
  rw [hP.time]
  refine lt_add_of_pos_right _ ?_
  have h3 := S31B3.Ready.close_pos B.ready' hb
  exact h3

theorem Pasted.piece {p' : Piece} (hp' : IsPiece half (wall x'.2) p') : DifferentiableOn ℂ q (pt ⁻¹' p'.U) ∧ InjOn q (pt ⁻¹' p'.U) ∧
    MapsTo q (pt ⁻¹' p'.U) IGBlueprint.H ∧ restrictField (win (pt ⁻¹' p'.U)) x'.1 = chg γ (win (pt ⁻¹' p'.U)) q x.1 :=
  B.eq_piece M.cont M.chord M.disk hp'

theorem Pasted.open_image {p' : Piece} (hp' : IsPiece half (wall x'.2) p') {O : Set ℂ} (hO : IsOpen O) (h : O ⊆ pt ⁻¹' p'.U) : IsOpen (q '' O) :=
  QuantumZipper.CA.isOpen_image_of_injOn' hO ((M.piece B hp').1.mono h) ((M.piece B hp').2.1.mono h)

theorem Pasted.off_track {p' : Piece} (hp' : IsPiece half (wall x'.2) p') : Disjoint (q '' (pt ⁻¹' p'.U)) ((capOf x.2).track (Zip.qnt γ x u)) := by
  have R := B.ready
  have R' := B.ready'
  refine disjoint_left.2 ?_
  rintro w hw ⟨s, hs, e⟩
  have hsu : s ≤ Zip.qnt γ x u := hs.2
  have hwH : w ∈ IGBlueprint.H := by obtain ⟨z, hz, rfl⟩ := hw; exact (M.piece B hp').2.2.1 hz
  have hs0 : 0 < s := pos_iff_ne_zero.2 fun h => by
    rw [h, S29N0.eta_zero R.drives] at e
    rw [← e] at hwH
    exact lt_irrefl _ (show (0 : ℝ) < (0 : ℂ).im from hwH)
  obtain ⟨v, rfl⟩ : ∃ v, Zip.qnt γ x v = s := ⟨_, R.clock.2.2.2 s⟩
  have hO := M.open_image B hp' (piece_isOpen hp') Subset.rfl
  have hv0 : 0 < v := pos_iff_ne_zero.2 fun h => by
    rw [h, B.smp.glue.time.zero] at hs0; exact lt_irrefl _ hs0
  have hvu : v ≤ u := B.smp.glue.time.mono.le_iff_le.1 hsu
  have h1 : (fun v => (capOf x.2).η (Zip.qnt γ x v)) ⁻¹' (q '' (pt ⁻¹' p'.U)) ∈ 𝓝 v :=
    ((S29N0.eta_cont R.drives).comp B.smp.glue.time.cont).continuousAt.preimage_mem_nhds (hO.mem_nhds (by show (capOf x.2).η _ ∈ _; rw [e]; exact hw))
  obtain ⟨c, hc, h2⟩ := exists_Ioc_subset_of_mem_nhds h1 ⟨0, hv0⟩
  obtain ⟨r, hr, h3⟩ := B.fine.dense c v hc
  obtain ⟨z, hz, hqz⟩ := h2 ⟨hr.1, hr.2.le⟩
  have hzr : z ∈ range (capOf x'.2).η := by
    by_contra hn
    have hzm : z ∈ midOpen x'.2 := mem_iUnion₂.2 ⟨p', hp', hz⟩
    obtain ⟨V, hV, -, ⟨ρ, hρ, k1, -, -⟩, -⟩ := near R' (mid_H hzm).le hn
    have hzV : z ∈ V := k1 ⟨Metric.mem_ball_self hρ, mid_H hzm⟩
    rcases kinds R' hV with ⟨e, b, hb, ho, -⟩ | ⟨e, b, hb⟩
    · obtain ⟨⟨b₁, h4, -⟩, -, -⟩ := M.image B hb ho
      exact (S29N0.comp_sub h4.comp (mem_image_of_mem q hzV)).2 (hqz ▸ mem_range_self _)
    · exact absurd hzm (disjoint_left.1 (bead_mid R' hb) hzV)
  have h5 := M.chord hzr
  obtain ⟨s', rfl⟩ := hzr
  rw [B.at_cap, hqz] at h5
  have h6 := h3 _ ((same_iff B.smp.glue B.fine).1 h5)
  exact absurd (h6 ▸ le_self_add : u ≤ r) (not_le.2 (hr.2.trans_le hvu))

theorem Pasted.maps (K : Fair (forestOf γ x')) : MapsTo q (midOpen x'.2) (remains γ x u) := by
  intro z hz
  obtain ⟨p', hp', hz'⟩ := mem_iUnion₂.1 hz
  have hA : pt ⁻¹' p'.U ⊆ midOpen x'.2 := fun z hz => mem_iUnion₂.2 ⟨p', hp', hz⟩
  obtain ⟨⟨hL, hB⟩, -⟩ := piece_chart hp'
  have hAc : IsPreconnected (pt ⁻¹' p'.U) := by
    rw [← hB.image_eq]; exact (convex_halfSpace_im_gt 0).isPreconnected.image _ hL.continuousOn
  obtain ⟨e, U, b, hb, ho, w, hw, hwU⟩ := B.disk_in K (piece_isOpen hp') ⟨z, hz'⟩ hA
  exact S29N0.conn_subset B.ready.drives (hAc.image q (M.piece B hp').1.continuousOn)
    (fun y hy => ⟨(M.piece B hp').2.2.1.image_subset hy, disjoint_left.1 (M.off_track B hp') hy⟩)
    (mem_image_of_mem q hw) ((M.image B hb ho).2.2 (mem_image_of_mem q hwU)) (mem_image_of_mem q hz')

theorem Pasted.inj (K : Fair (forestOf γ x')) : InjOn q (midOpen x'.2) := by
  intro z₁ hz₁ z₂ hz₂ h
  obtain ⟨p₁, hp₁, h₁⟩ := mem_iUnion₂.1 hz₁
  obtain ⟨p₂, hp₂, h₂⟩ := mem_iUnion₂.1 hz₂
  have hA₁ : pt ⁻¹' p₁.U ⊆ midOpen x'.2 := fun z hz => mem_iUnion₂.2 ⟨p₁, hp₁, hz⟩
  have hA₂ : pt ⁻¹' p₂.U ⊆ midOpen x'.2 := fun z hz => mem_iUnion₂.2 ⟨p₂, hp₂, hz⟩
  have R := B.ready
  have R' := B.ready'
  have hO₂ := M.open_image B hp₂ (piece_isOpen hp₂) Subset.rfl
  have hO : IsOpen (pt ⁻¹' p₁.U ∩ q ⁻¹' (q '' (pt ⁻¹' p₂.U))) := (M.piece B hp₁).1.continuousOn.isOpen_inter_preimage (piece_isOpen hp₁) hO₂
  obtain ⟨e, U, b, hb, ho, w, ⟨hw, w', hw', hqw⟩, hwU⟩ := B.disk_in K hO ⟨z₁, h₁, by show q z₁ ∈ q '' (pt ⁻¹' p₂.U); rw [h]; exact mem_image_of_mem q h₂⟩
    (inter_subset_left.trans hA₁)
  obtain ⟨⟨c, k1, -⟩, k2, -⟩ := M.image B hb ho
  have hqU : q w ∈ q '' U := mem_image_of_mem q hwU
  have hw'r : w' ∉ range (capOf x'.2).η := fun hn => by
    have h5 := M.chord hn
    obtain ⟨s', rfl⟩ := hn
    rw [B.at_cap, hqw] at h5
    exact (S29N0.comp_sub k1.comp hqU).2 (h5 ▸ mem_range_self _)
  obtain ⟨V, hV, -, ⟨ρ, hρ, l1, -, -⟩, -⟩ := near R' (mid_H (hA₂ hw')).le hw'r
  have hwV : w' ∈ V := l1 ⟨Metric.mem_ball_self hρ, mid_H (hA₂ hw')⟩
  rcases kinds R' hV with ⟨e', b', hb', ho', -⟩ | ⟨e', b', hb'⟩
  swap
  · exact absurd (hA₂ hw') (disjoint_left.1 (bead_mid R' hb') hwV)
  obtain ⟨⟨c', m1, -⟩, m2, -⟩ := M.image B hb' ho'
  have e1 : q '' U = q '' V := S31B3.comp_meet k1.comp m1.comp hqU (hqw ▸ mem_image_of_mem q hwV)
  have e2 : closeNat γ x (q '' U) = closeNat γ x (q '' V) := by rw [e1]
  have e3 := R.sides.apart _ _ _ _ _ _ k1 m1 e2
  rw [k2, m2] at e2
  obtain rfl : U = V := R'.fine.one e _ _ _ _ hb (e3 ▸ hb') (add_left_cancel e2)
  have h6 := image_subset_iff.1 (comp_piece R' hp₂ hV hwV hw')
  have h7 : p₁.U = p₂.U := S28C3.comp_meet hp₁.1 hp₂.1 (show pt w ∈ p₁.U from hw) (show pt w ∈ p₂.U from h6 hwU)
  exact (M.piece B hp₁).2.1 h₁ (by show pt z₂ ∈ p₁.U; rw [h7]; exact h₂) h

/-- **The map of the closed middle.** -/
theorem Pasted.mid_map (K : Fair (forestOf γ x')) : MidMap γ x x' u q := by
  have hd : DifferentiableOn ℂ q (midOpen x'.2) := fun z hz => by
    obtain ⟨p', hp', hz'⟩ := mem_iUnion₂.1 hz
    exact (((M.piece B hp').1 z hz').differentiableAt ((piece_isOpen hp').mem_nhds hz')).differentiableWithinAt
  have hi := M.inj B K
  have hm := M.maps B K
  refine ⟨M.cont, fun v => (M.chord (mem_range_self _)).trans (B.at_time v), ⟨hd, hi, hm, field_local fun z hz => ?_⟩, fun e U' b' hb ho => ?_⟩
  · have hsub : ∀ A, points (win A) ⊆ A := fun A => interior_subset
    obtain ⟨p', hp', hz'⟩ := mem_iUnion₂.1 (hsub _ hz)
    set A := pt ⁻¹' p'.U with hAd
    have hA : A ⊆ midOpen x'.2 := fun z hz => mem_iUnion₂.2 ⟨p', hp', hz⟩
    have hle : win A ≤ win (midOpen x'.2) := fun w hw => interior_mono hA hw
    refine ⟨win A, hle, by show z ∈ interior _; rw [(piece_isOpen hp').interior_eq]; exact hz', ?_⟩
    have hQc : Conf q (win (midOpen x'.2)) hWin :=
      ⟨hd.mono (hsub _), hi.mono (hsub _), fun w hw => S29N0.rest_subset _ _ (hm (hsub _ hw))⟩
    have hid : Conf id (win A) (win (midOpen x'.2)) := ⟨differentiableOn_id, injOn_id _, fun w hw => hle hw⟩
    have hle' : win (midOpen x'.2) ≤ hWin := fun w hw => mid_H (hsub _ hw)
    have e1 : restrictField (win A) (restrictField (win (midOpen x'.2)) x'.1) = restrictField (win A) x'.1 := S03S2.rest_rest hle hle' x'.1
    rw [e1, (M.piece B hp').2.2.2, ← S03S2.chg_incl γ hle, chg_comp γ hQc hid]
    rfl
  · obtain ⟨⟨b, h1, h2⟩, h3, -⟩ := M.image B hb ho
    exact ⟨b, h1, h2, h3⟩

end MoT.S31B1
