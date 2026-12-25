import MoT.Num.N23_5e_BankLength
import IGBlueprint.Lib.N25_6LandExt
import IGBlueprint.Lib.N46_2FinMeaA

/-! # 23.5, step e: a chart beside the second chord, followed by the move, is a chart beside the first chord

A move `ψ` carries `ℍ` off the second chord onto `ℍ` off the first one (`move_off`), and each side onto a component (`move_comp`). So the
chart of a piece beside the second chord, followed by `ψ`, extends to a chart beside the first chord, and the field in it is the same
(`moved_chart`). `ψ` may exchange the two sides; nothing depends on it, because both sides of the chord have the same length. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib MoT.N23.Piece MoT.Sk11
open QuantumZipper.CA (univalentOPH)

namespace MoT.N23.ChordChaos

variable {γ : ℝ} {x x' : HField × Curve} {ψ : ℂ → ℂ} {t lam : ℝ≥0} {S S' : ℝ≥0 → ℝ}

theorem isOpen_H : IsOpen IGBlueprint.H := hWin.isOpen

/-- The move carries what is off the second chord onto what is off the first chord. -/
theorem move_off (hM : Move γ x x' ψ t lam) (hn : S13K.Nice x.2) (hn' : S13K.Nice x'.2) (hS : CurveTime x.2 S) (hS' : CurveTime x'.2 S') :
    (∀ z ∈ IGBlueprint.H, pt z ∉ x'.2.trace → ψ z ∈ IGBlueprint.H ∧ pt (ψ z) ∉ x.2.trace) ∧
      ∀ w ∈ IGBlueprint.H, pt w ∉ x.2.trace → ∃ z ∈ IGBlueprint.H, pt z ∉ x'.2.trace ∧ ψ z = w := by
  constructor
  · intro z hz hzt
    have h1 : ψ z ∈ IGBlueprint.H \ tip x.2 '' Icc 0 t := hM.onto ▸ mem_image_of_mem ψ hz
    refine ⟨h1.1, fun h => hzt ?_⟩
    obtain ⟨v, hv, e⟩ := (hS.trace hn h1.1).1 h
    have htv : t < v := lt_of_not_ge fun hle => h1.2 ⟨v, ⟨zero_le, hle⟩, e⟩
    obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ v = t + lam * u := by
      refine ⟨lam⁻¹ * (v - t), mul_pos (inv_pos.2 hM.pos) (tsub_pos_of_lt htv), ?_⟩
      rw [mul_inv_cancel_left₀ hM.pos.ne', add_tsub_cancel_of_le htv.le]
    obtain ⟨h2, h3⟩ := hM.run u hu
    exact (hS'.trace hn' hz).2 ⟨u, hu, hM.conf.inj h2 hz (h3.trans e)⟩
  · intro w hw hwt
    have h1 : w ∈ ψ '' IGBlueprint.H := hM.onto ▸ ⟨hw, by
      rintro ⟨v, -, e⟩
      have hv : 0 < v := pos_iff_ne_zero.2 fun h0 => by
        have h2 : pt (tip x.2 0) = pt 0 := by
          rw [← hS.run, hS.zero]; exact hn.good.2.1
        rw [← e, h0, OnePoint.coe_injective h2] at hw
        exact lt_irrefl (0 : ℝ) hw
      exact hwt ((hS.trace hn hw).2 ⟨v, hv, e⟩)⟩
    obtain ⟨z, hz, rfl⟩ := h1
    refine ⟨z, hz, fun h => hwt ?_, rfl⟩
    obtain ⟨u, hu, rfl⟩ := (hS'.trace hn' hz).1 h
    refine (hS.trace hn hw).2 ⟨t + lam * u, add_pos_of_nonneg_of_pos zero_le (mul_pos hM.pos hu), (hM.run u hu).2.symm⟩

/-- The image of a part of the second chord is a component off the first chord. -/
theorem move_comp (hM : Move γ x x' ψ t lam) (hn : S13K.Nice x.2) (hn' : S13K.Nice x'.2) (hS : CurveTime x.2 S) (hS' : CurveTime x'.2 S') (e : Side) :
    pt '' (ψ '' (pt ⁻¹' S13K.part x'.2 e)) ∈ componentsOf (half \ x.2.trace) := by
  obtain ⟨m1, m2⟩ := move_off hM hn hn' hS hS'
  have hoff : ∀ s, ∀ z ∈ pt ⁻¹' S13K.part x'.2 s, z ∈ IGBlueprint.H ∧ pt z ∉ x'.2.trace := fun s z hz =>
    ⟨S13C0.pt_mem.1 (S13K.part_sub x'.2 s hz).1, (S13K.part_sub x'.2 s hz).2⟩
  set U : Side → Region := fun s => pt '' (ψ '' (pt ⁻¹' S13K.part x'.2 s)) with hU
  have hsub : ∀ s, U s ⊆ half \ x.2.trace := by
    rintro s _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨h1, h2⟩ := m1 z (hoff s z hz).1 (hoff s z hz).2
    exact ⟨S13C0.pt_mem.2 h1, h2⟩
  have hopen : ∀ s, IsOpen (U s) := fun s => by
    have h1 : IsOpen (pt ⁻¹' S13K.part x'.2 s) := (hn'.region s).1.preimage OnePoint.continuous_coe
    have hss : pt ⁻¹' S13K.part x'.2 s ⊆ IGBlueprint.H := fun z hz => (hoff s z hz).1
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _
      (univalentOPH h1 (hM.conf.diff.mono hss) (hM.conf.inj.mono hss)).open_target
  have hconn : ∀ s, IsConnected (U s) := fun s => by
    have hr := hn'.region s
    have h1 : U s = (fun p => pt (ψ (value p))) '' S13K.part x'.2 s := by
      ext p
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨pt z, hz, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨z, -, rfl⟩ := (S13K.part_sub x'.2 s hp).1
        exact ⟨_, ⟨z, hp, rfl⟩, rfl⟩
    rw [h1]
    refine hr.2.image _ fun p hp => ?_
    obtain ⟨z, hz, rfl⟩ := (S13K.part_sub x'.2 s hp).1
    have h2 : ContinuousAt ψ (value (pt z)) := (hM.conf.diff.differentiableAt (isOpen_H.mem_nhds hz)).continuousAt
    exact (OnePoint.continuous_coe.continuousAt.comp (h2.comp (N4_5.continuousAt_value (OnePoint.coe_ne_infty z)))).continuousWithinAt
  have hdisj : Disjoint (U e) (U e.opp) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ ⟨_, ⟨w, hw, rfl⟩, h⟩
    have h1 : w = z := hM.conf.inj (hoff _ w hw).1 (hoff _ z hz).1 (OnePoint.coe_injective h)
    exact Set.disjoint_left.1 (hn'.disjoint' e) (h1 ▸ hw) hz
  obtain ⟨p, hp⟩ := (hconn e).nonempty
  refine ⟨p, hsub e hp, Subset.antisymm ((hconn e).isPreconnected.subset_connectedComponentIn hp (hsub e)) ?_⟩
  refine isPreconnected_connectedComponentIn.subset_left_of_subset_union (hopen e) (hopen e.opp) hdisj (fun y hy => ?_)
    ⟨p, mem_connectedComponentIn (hsub e hp), hp⟩
  obtain ⟨⟨w, hw, rfl⟩, h2⟩ := connectedComponentIn_subset _ _ hy
  obtain ⟨z, hz, hzt, rfl⟩ := m2 w hw h2
  obtain ⟨s, hs⟩ := hn'.cover ⟨S13C0.pt_mem.2 hz, hzt⟩
  have : s = e ∨ s = e.opp := by cases s <;> cases e <;> simp [Side.opp]
  rcases this with rfl | rfl
  · exact Or.inl ⟨_, ⟨z, hs, rfl⟩, rfl⟩
  · exact Or.inr ⟨_, ⟨z, hs, rfl⟩, rfl⟩

/-- A time read by continuous points of a simple curve is continuous. -/
theorem time_cont {c : Curve} (hn : S13K.Nice c) {J : Set ℝ} {u : ℝ → ℝ} (hu : MapsTo u J (Icc 0 1)) (h : ContinuousOn (fun y => c.run (u y)) J) :
    ContinuousOn u J := by
  have hc : Continuous ((Icc (0 : ℝ) 1).domRestrict c.run) := (N17_2Window.continuous_run c).comp continuous_subtype_val
  have hi : Function.Injective ((Icc (0 : ℝ) 1).domRestrict c.run) := fun a b hab => Subtype.ext (hn.good.1 a.2 b.2 hab)
  have he := (hc.isClosedEmbedding hi).isInducing
  rw [continuousOn_iff_continuous_domRestrict]
  have h1 : Continuous fun y : J => (⟨u y, hu y.2⟩ : Icc (0 : ℝ) 1) := he.continuous_iff.2 (continuousOn_iff_continuous_domRestrict.1 h)
  exact continuous_subtype_val.comp h1

/-- **The moved chart.** -/
theorem moved_chart (hM : Move γ x x' ψ t lam) (hn : S13K.Nice x.2) (hn' : S13K.Nice x'.2) (hS : CurveTime x.2 S) (hS' : CurveTime x'.2 S')
    {q' : Side → Piece} (hq' : PiecesOf x'.2 q') (e : Side) {w : ℝ → ℝ≥0} (hw : ∀ y > 0, S' (w y) = (q' e).u e.opp y) :
    ∃ F : SphereMap, HalfChart x.2 e F e.opp.ray (fun z => S (t + lam * w (e.opp.sign * z))) ∧
      chg γ hWin (localCoord F) x.1 = pieceField γ x'.1 (q' e) := by
  have hB := bank_of_piece hn' (hq' e)
  have hnp : pole ∉ S13K.part x'.2 e := fun h => pole_notMem_half (S13K.part_sub _ e h).1
  obtain ⟨hG1, hG2, hG3, hG4⟩ := Pf.S18_N4e.chart_plane hB.chart hnp
  set G := localCoord (q' e).F with hGdef
  have hGH : ∀ z ∈ IGBlueprint.H, G z ∈ IGBlueprint.H := fun z hz =>
    S13C0.pt_mem.1 (S13K.part_sub _ e (hG1 z hz).2).1
  have hcG : Conf G hWin hWin := ⟨hG2, hG3, hGH⟩
  have hcomp := move_comp hM hn hn' hS hS' e
  set U : Region := pt '' (ψ '' (pt ⁻¹' S13K.part x'.2 e)) with hU
  have hUp : pole ∉ U := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h
  have hbij : BijOn (ψ ∘ G) IGBlueprint.H (pt ⁻¹' U) := by
    refine ⟨fun z hz => ⟨_, ⟨G z, (hG1 z hz).2, rfl⟩, rfl⟩, (hM.conf.comp hcG).inj, ?_⟩
    rintro w ⟨_, ⟨z, hz, rfl⟩, h⟩
    obtain ⟨y, hy, rfl⟩ : z ∈ G '' QuantumZipper.H := hG4 ▸ hz
    exact ⟨y, hy, OnePoint.coe_injective h⟩
  -- a component of the complement of the first chord has a chart; so every conformal map onto it extends
  obtain ⟨E, hE⟩ : ∃ E, Extended E disc U := by
    obtain ⟨p, hp⟩ := exists_pieces hn
    obtain ⟨z, hz, hUz⟩ := id hcomp
    obtain ⟨s, hs⟩ := hn.cover hz
    rw [hUz, comp_part hn hs]
    exact ⟨_, N46_2Fin.disc_ext (bank_of_piece hn (hp s)).chart⟩
  obtain ⟨F, hF, hFv⟩ := N25_6Land.extend_chart hE hUp (hM.conf.comp hcG).diff hbij
  have hw0 : ∀ y > 0, 0 < w y := fun y hy => pos_iff_ne_zero.2 fun h => by
    have h1 : (q' e).u e.opp y ∈ Ioo (0 : ℝ) 1 := hB.image ▸ mem_image_of_mem _ hy
    rw [← hw y hy, h, hS'.zero] at h1
    exact lt_irrefl _ h1.1
  have hwm : StrictMonoOn w (Ioi 0) := fun y hy z hz hyz => hS'.mono.lt_iff_lt.1 (by
    rw [hw y hy, hw z hz]; exact hB.mono hy hz hyz)
  have hum : StrictMonoOn (fun y => S (t + lam * w y)) (Ioi 0) := fun y hy z hz hyz =>
    hS.mono (by have := mul_lt_mul_of_pos_left (hwm hy hz hyz) hM.pos; gcongr)
  have hval : ∀ z ∈ e.opp.ray, F (realPt z) = x.2.run (S (t + lam * w (e.opp.sign * z))) := by
    intro z hz
    have hz' : 0 < e.opp.sign * z := hz
    have hv := hB.run _ hz'
    rw [sign_mul_sign, ← hw _ hz', hS'.run] at hv
    obtain ⟨h1, h2⟩ := hM.run _ (hw0 _ hz')
    rw [hS.run, ← h2]
    have := N6_6.neBot_real z
    have l1 : Tendsto (fun y : ℂ => F (pt y)) (𝓝[QuantumZipper.H] (z : ℂ)) (𝓝 (F (realPt z))) :=
      N6_6.tendsto_chart hF.2 (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin
    have l2 : Tendsto (fun y : ℂ => (q' e).F (pt y)) (𝓝[QuantumZipper.H] (z : ℂ)) (𝓝 ((q' e).F (realPt z))) :=
      N6_6.tendsto_chart hB.chart.2 (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) self_mem_nhdsWithin
    rw [hv] at l2
    have l3 : Tendsto G (𝓝[QuantumZipper.H] (z : ℂ)) (𝓝 (tip x'.2 (w (e.opp.sign * z)))) :=
      (N4_5.continuousAt_value (OnePoint.coe_ne_infty _)).tendsto.comp l2
    have l4 : ContinuousAt ψ (tip x'.2 (w (e.opp.sign * z))) := (hM.conf.diff.differentiableAt (isOpen_H.mem_nhds h1)).continuousAt
    refine tendsto_nhds_unique l1 (((OnePoint.continuous_coe.tendsto _).comp (l4.tendsto.comp l3)).congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with y hy using (hFv y hy).symm
  have hmaps : ∀ z ∈ e.opp.ray, S (t + lam * w (e.opp.sign * z)) ∈ Ioo (0 : ℝ) 1 := fun z hz =>
    hS.pos (add_pos_of_nonneg_of_pos zero_le (mul_pos hM.pos (hw0 _ hz)))
  refine ⟨F, ⟨⟨U, hcomp, hF⟩, (ray_props _).1, (piece_half hn' hq' e).conn, ?_, ?_, hmaps, hval⟩, ?_⟩
  · refine time_cont hn (fun z hz => Ioo_subset_Icc_self (hmaps z hz)) (ContinuousOn.congr ?_ fun z hz => (hval z hz).symm)
    exact hF.2.comp (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousOn fun z _ => N9_8.realPt_mem_closure_half z
  · cases e
    · show StrictMonoOn _ _
      intro y hy z hz hyz
      exact hum hy hz (by simpa [Side.opp, Side.sign] using hyz)
    · show StrictAntiOn _ _
      intro y hy z hz hyz
      exact hum hz hy (by simpa [Side.opp, Side.sign] using hyz)
  · unfold pieceField
    rw [hM.field, MoT.chg_comp γ hM.conf hcG]
    refine Pf.S18_N4g.chg_congr γ (fun z hz => ?_) x.1
    exact congrArg value (hFv z hz)

end MoT.N23.ChordChaos
