import MoT.Pf.S21_H2bo
import MoT.Pf.S19_AtTime
import MoT.Pf.S19_N19_3o
import MoT.Pf.S19_N19_8f
import MoT.Pf.S19_N19_8fill
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.Lib.PocketExist

/-!
# The filled cut at every fixed time

`FilledCut` asks for the pieces of each half, cut along the two walks, with their fillings. At time `0` the pieces come
from 19.N19.1 (`hcut`), the filling of each piece from 19.N19.2, the agreement of the two charts of a piece up to a
dilation from 19.N19.8 (`hmarks`), and the fact that the filling is at infinity only at its end from the same node. To
time `t`: the field and the curve seen from `t` are again a coupling, and everything is carried by `z ↦ a z + η(t)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.S19
open scoped unitInterval

namespace MoT.Pf.S21_H2cut

open MoT.Sec21H MoT.Pf.S19_AtTime

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Dilations -/

theorem moveMap_dil {a : ℝ} (ha : 0 < a) : ⇑(moveMap a 0) = dilation a := by
  funext x
  induction x using OnePoint.rec with
  | infty => exact moveMap_pole ha 0
  | coe z =>
    refine (moveMap_pt ha 0 z).trans ?_
    rw [add_zero]
    rfl

theorem dil_closure_half {a : ℝ} (ha : 0 < a) : dilation a '' closure half = closure half := by
  refine Subset.antisymm (IGBlueprint.Lib.PocketExist.mapsTo_dil_closure ha).image_subset fun x hx => ?_
  refine ⟨dilation a⁻¹ x, IGBlueprint.Lib.PocketExist.mapsTo_dil_closure (inv_pos.2 ha) hx, ?_⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    change pt ((a : ℂ) * (((a⁻¹ : ℝ) : ℂ) * z)) = pt z
    rw [Complex.ofReal_inv, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 ha.ne')]

/-- A filling read in one chart of a piece, read in a second chart which differs by a dilation. -/
theorem blockChart_dil {A b : Curve} {U : Region} {f F : SphereMap} {x y : Sph} (hF : ChordChart F U x y)
    (hbc : MoT.Sec21H.BlockChart A U f b) {a : ℝ} (ha : 0 < a) (heq : EqOn f (F ∘ dilation a) (closure half))
    (hpole : ∀ u ∈ unitInterval, b.run u = pole → u = 1) :
    ∃ b' : Curve, MoT.Sec21H.BlockChart A U F b' ∧ ∀ u ∈ unitInterval, b'.run u = pole → u = 1 := by
  obtain ⟨-, hs, hfin, htr, hm⟩ := hbc
  have hne : b.start ≠ b.finish := by
    rw [hs, hfin]
    exact OnePoint.coe_ne_infty _
  obtain ⟨e, he⟩ := exists_timed hne (moveMap a 0)
  have htr' : (b.map (moveMap a 0)).trace = closure half := by
    rw [he.trace, htr, moveMap_dil ha, dil_closure_half ha]
  refine ⟨b.map (moveMap a 0), ⟨⟨x, y, hF⟩, ?_, ?_, htr', ?_⟩, fun u hu h => ?_⟩
  · have h1 := he.run 0
    rw [he.zero] at h1
    refine h1.trans ?_
    rw [show b.run 0 = pt 0 from hs, moveMap_pt ha, mul_zero, add_zero]
  · have h1 := he.run 1
    rw [he.one] at h1
    refine h1.trans ?_
    rw [show b.run 1 = pole from hfin, moveMap_pole ha]
  · have hF' : ContinuousOn F ((moveMap a 0) '' b.trace) := by
      rw [htr, moveMap_dil ha, dil_closure_half ha]
      exact hF.1.2
    rw [IGBlueprint.Lib.N67_1Fin.map_map' (moveMap a 0).continuous.continuousOn hF', ← hm]
    refine IGBlueprint.Lib.N9_3.map_congr_on fun z hz => ?_
    rw [htr] at hz
    rw [moveMap_dil ha]
    exact (heq hz).symm
  · have h1 := he.run (e.symm u)
    rw [e.apply_symm_apply] at h1
    rw [h1] at h
    have h2 : b.run (e.symm u) = pole := (moveMap a 0).injective (h.trans (moveMap_pole ha 0).symm)
    have h3 := hpole (e.symm u) ((he.mem_iff _).1 (by rwa [e.apply_symm_apply])) h2
    rw [← e.apply_symm_apply u, h3, he.one]

/-! ### Time `0` -/

/-- The claim of `FilledCut` for one pair of a field and a curve at one time. -/
def Cut (γ : ℝ) (h : PlaneField) (η : Contour) (t : ℝ) : Prop :=
  let q : Dec ⊤ 2 := (h, ![walk (γ ^ 2) η t .left, walk (γ ^ 2) η t .right])
  ∀ e : Side, ∃ d : CutData, IsHalfCut γ q e d ∧ ∀ m, (d.out m).isSome →
    ∃ b : Curve, MoT.Sec21H.BlockChart (outward η t e) (d.piece m).U (d.piece m).F b ∧
      ∀ u ∈ unitInterval, b.run u = pole → u = 1

/-- **The filled cut at time `0`**, from the pieces (19.N19.1) and the agreement of charts (19.N19.8). -/
theorem cut_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ)
    (hcut : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ e : Side, ∃ d, IsHalfCut γ (rootWalls γ (h x) η) e d ∧
        ∀ m, (d.out m).isSome → IsComp (onSphere (win (halfImage η 0 e))) (d.piece m).U)
    (hmarks : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → MoT.Sec21H.BlockChart (outward η 0 e) p.U f b →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half)) :
    ∀ᵐ x ∂P, Cut γ (h x) (quantumCurve γ (h x) (ξ x)) 0 := by
  obtain ⟨r, -, hr, -⟩ := MoT.Pf.S19_N19_2.fillings γ hγ P h ξ hC
  filter_upwards [hcut, hmarks, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hr,
    MoT.Pf.S19_N19_8fill.n19_8_filling γ hγ P h ξ hC] with x hx hmx hqx hrx hfx e
  obtain ⟨-, hp, -, -, -, τ, -, hτ0, hξ⟩ := hqx
  obtain ⟨d, hd, hcomp⟩ := hx e
  refine ⟨d, hd, fun m hm => ?_⟩
  have hU := hcomp m hm
  have h4 := hrx e
  rw [hξ] at h4
  obtain ⟨f, b, hbc⟩ := MoT.Pf.S19_N19_3o.blockChart_of_isHalf hp hτ0 h4 hU
  obtain ⟨⟨l', g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, h₀, c, hrc, hpc, -⟩ := hd.1 m l' g hg
  have hc : c = (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))).2 := by
    unfold RawChain.single at hrc
    split_ifs at hrc
    exact (congrArg (fun z => z.2.2) (Option.some.inj hrc)).symm
  have hpc' : IsPiece planeRegion (fun s => walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 (e.select s.opp s))
      (d.piece m) := by
    have : (fun s => walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) 0 (e.select s.opp s)) = halfWalls e c := by
      funext s
      rw [hc]
      show _ = (rootWalls γ (h x) (quantumCurve γ (h x) (ξ x))).2 (sideOf (e.select s.opp s))
      cases e <;> cases s <;> rfl
    rw [this]
    exact hpc
  obtain ⟨a, ha, heq⟩ := hmx e (d.piece m) f b hpc' hU hbc
  have h1 : b.times pole = {1} := (hfx e (d.piece m).U f b hU hbc).1
  have hF := (hpc.2 .left).1
  exact blockChart_dil hF hbc ha heq fun u hu h => by
    have : u ∈ b.times pole := ⟨hu, h⟩
    rwa [h1] at this

/-! ### Time `t` -/

/-- The filled cut moves with `z ↦ a z + η(t)`. -/
theorem cut_move {γ : ℝ} {h h' : PlaneField} {c c' : Contour} {t a : ℝ} (M : Moved γ h h' c c' t a)
    (hc : c.proper)
    (hw : ∀ i, walk (γ ^ 2) c t i = (walk (γ ^ 2) c' 0 i).map (moveMap a (c.η t)))
    (hend : ∀ i, (walk (γ ^ 2) c' 0 i).start = pt (c'.η 0) ∧ (walk (γ ^ 2) c' 0 i).finish = pole)
    (H : Cut γ h' c' 0) : Cut γ h c t := by
  intro e
  let q : Dec ⊤ 2 := (h, ![walk (γ ^ 2) c t .left, walk (γ ^ 2) c t .right])
  obtain ⟨d', hd', hb'⟩ := H e
  set Φ := moveMap a (c.η t) with hΦdef
  have hΦ : ∀ z, Φ (pt z) = pt ((a : ℂ) * z + c.η t) := moveMap_pt M.pos _
  have hΦp : Φ pole = pole := moveMap_pole M.pos _
  have hplane : Φ '' planeRegion = planeRegion := by
    have h1 : (planeRegion : Set Sph) = {pole}ᶜ := by
      rw [planeRegion, image_univ]
      exact OnePoint.compl_infty.symm
    rw [h1]
    rw [image_compl_eq Φ.bijective, image_singleton, hΦp]
  let W : Side → Curve := fun s => walk (γ ^ 2) c' 0 (e.select s.opp s)
  have hne : ∀ s, (W s).start ≠ (W s).finish := fun s => by
    rw [show (W s).start = pt (c'.η 0) from (hend _).1, show (W s).finish = pole from (hend _).2]
    exact OnePoint.coe_ne_infty _
  choose E hE using fun s => exists_timed (hne s) Φ
  have hWq : (fun s => walk (γ ^ 2) c t (e.select s.opp s)) = fun s => (W s).map Φ := funext fun s => hw _
  have hhalf : ∀ (c₀ : Contour) (t₀ : ℝ) (g : PlaneField),
      halfWalls e (g, ![walk (γ ^ 2) c₀ t₀ .left, walk (γ ^ 2) c₀ t₀ .right]).2
        = fun s => walk (γ ^ 2) c₀ t₀ (e.select s.opp s) := fun c₀ t₀ g => by
    funext s
    cases e <;> cases s <;> rfl
  have hfwd : ∀ p, IsPiece planeRegion W p → IsPiece planeRegion (fun s => (W s).map Φ) (movePiece Φ E p) :=
    fun p hp => by
      have := isPiece_move hΦ hΦp hE hp
      rwa [hplane] at this
  let d : CutData := ⟨d'.idx, fun m => movePiece Φ E (d'.piece m), fun m => (d'.out m).map fun p =>
    (p.1, MoT.chg γ hWin (localCoord (movePiece Φ E (d'.piece m)).F) h)⟩
  have hsome : ∀ m, (d.out m).isSome = (d'.out m).isSome := fun m => Option.isSome_map
  have hlab : ∀ m, lab d.out m = lab d'.out m := fun m => by
    unfold lab
    change (Option.map Prod.fst (Option.map _ (d'.out m))).getD 0 = _
    cases d'.out m <;> rfl
  have hlabr : ∀ i, lab (RawChain.single q) i
      = lab (RawChain.single ((h', ![walk (γ ^ 2) c' 0 .left, walk (γ ^ 2) c' 0 .right]) : Dec ⊤ 2)) i := fun i => by
    unfold lab RawChain.single
    split_ifs <;> rfl
  obtain ⟨d1, d2, d3, d4⟩ := hd'
  have hd : IsHalfCut γ q e d := by
    refine ⟨fun m l' g hg => ?_, fun m m' hm hm' hi hU => ?_, fun i l h₀ c₀ hr p hp => ?_, fun m m' hm hm' => ?_⟩
    · obtain ⟨⟨l1, g1⟩, hg1, heq⟩ := Option.map_eq_some_iff.1 hg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      obtain ⟨l, h₀, c₀, hr, hp, -⟩ := d1 m l1 g1 hg1
      unfold RawChain.single at hr
      split_ifs at hr with h0
      have hc₀ := (congrArg (fun z => z.2.2) (Option.some.inj hr)).symm
      change c₀ = _ at hc₀
      rw [hc₀, hhalf] at hp
      refine ⟨0, q.1, q.2, ?_, ?_, rfl⟩
      · change RawChain.single q (d'.idx m) = _
        unfold RawChain.single
        rw [ite_eq_left h0]
      · rw [hhalf, hWq]
        exact hfwd _ hp
    · rw [hsome] at hm hm'
      exact d2 m m' hm hm' hi (Φ.injective.image_injective hU)
    · unfold RawChain.single at hr
      split_ifs at hr with h0
      have hc₀ := (congrArg (fun z => z.2.2) (Option.some.inj hr)).symm
      change c₀ = q.2 at hc₀
      rw [hc₀, hhalf, hWq] at hp
      have hne' : ∀ s, ((W s).map Φ).start ≠ ((W s).map Φ).finish := fun s h₁ => by
        have h2 := (hE s).run 0
        have h3 := (hE s).run 1
        rw [(hE s).zero] at h2
        rw [(hE s).one] at h3
        exact hne s (Φ.injective (h2.symm.trans (h₁.trans h3)))
      choose E' hE' using fun s => exists_timed (hne' s) Φ.symm
      have hsymm : ∀ z, Φ.symm (pt z) = pt (((a : ℂ))⁻¹ * z + -(((a : ℂ))⁻¹ * c.η t)) := fun z => by
        refine Φ.injective ?_
        rw [Φ.apply_symm_apply, hΦ, mul_add, mul_neg,
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 M.pos.ne'),
          mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 M.pos.ne'), neg_add_cancel_right]
      have hsymmp : Φ.symm pole = pole := Φ.injective (by rw [Φ.apply_symm_apply, hΦp])
      have hsymm' : ∀ z, Φ.symm (pt z) = pt (((a⁻¹ : ℝ) : ℂ) * z + -(((a : ℂ))⁻¹ * c.η t)) := fun z => by
        rw [Complex.ofReal_inv]
        exact hsymm z
      have hback := isPiece_move (Φ := Φ.symm) (a := ((a⁻¹ : ℝ) : ℂ)) hsymm' hsymmp hE' hp
      have hpl : Φ.symm '' planeRegion = planeRegion := by
        conv_lhs => rw [← hplane]
        exact Φ.toEquiv.symm_image_image _
      rw [hpl, show (fun s => ((W s).map Φ).map Φ.symm) = W from funext fun s => map_symm_map _ _] at hback
      have h00 : (RawChain.single ((h', ![walk (γ ^ 2) c' 0 .left, walk (γ ^ 2) c' 0 .right]) : Dec ⊤ 2)) i
          = some (0, ((h', ![walk (γ ^ 2) c' 0 .left, walk (γ ^ 2) c' 0 .right]) : Dec ⊤ 2)) := by
        unfold RawChain.single
        rw [ite_eq_left h0]
      obtain ⟨m, hm, hi, hU⟩ := d3 i _ _ _ h00 _ (by rw [hhalf c' 0 h']; exact hback)
      refine ⟨m, by rwa [hsome], hi, ?_⟩
      change Φ '' (d'.piece m).U = p.U
      rw [hU]
      exact Φ.image_symm_image p.U
    · rw [hsome] at hm hm'
      rw [hlab, hlab]
      change _ ↔ lab (RawChain.single q) (d'.idx m) < lab (RawChain.single q) (d'.idx m') ∨
        (d'.idx m = d'.idx m' ∧ E .left ((d'.piece m).a .left) < E .left ((d'.piece m').a .left))
      rw [hlabr, hlabr, (E .left).lt_iff_lt]
      exact d4 m m' hm hm'
  refine ⟨d, hd, fun m hm => ?_⟩
  rw [hsome] at hm
  obtain ⟨b, hbc, hpole⟩ := hb' m hm
  have hc' : c'.proper := by
    rw [M.curve]
    exact MoT.Pf.S19_N19_3.proper_dilate_reroot hc M.pos t
  have hAne : (outward c' 0 e).start ≠ (outward c' 0 e).finish := by
    obtain ⟨pG, hA, h1, h2⟩ := MoT.Pf.S19_N19_3o.outward_raw hc' e
    have h3 := h1 0 (show ((0 : unitInterval) : ℝ) < 1 by norm_num)
    have h4 := h2 1 (by norm_num)
    rw [hA, IGBlueprint.Lib.N4_3Rep.start_ofRaw, IGBlueprint.Lib.N4_3Rep.finish_ofRaw, h3, h4]
    exact OnePoint.coe_ne_infty _
  obtain ⟨eA, heA⟩ := exists_timed hAne Φ
  refine ⟨b, ?_, hpole⟩
  have := blockChart_move hΦ hΦp heA hbc
  rw [M.outward hc e]
  exact this

/-- **The filled cut at every fixed time.** -/
theorem filledCut (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (hcut : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ e : Side, ∃ d, IsHalfCut γ (rootWalls γ (h x) η) e d ∧
          ∀ m, (d.out m).isSome → IsComp (onSphere (win (halfImage η 0 e))) (d.piece m).U)
    (hmarks : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
          IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
          IsComp (onSphere (win (halfImage η 0 e))) p.U → MoT.Sec21H.BlockChart (outward η 0 e) p.U f b →
          ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half)) :
    FilledCut γ P h ξ t := by
  obtain ⟨h', ξ', a, hC', -, hM⟩ := exists_moved hγ hC t
  have h0 := cut_zero γ hγ P h' ξ' hC' (hcut Ω P h' ξ' hC') (hmarks Ω P h' ξ' hC')
  have hw := walk_fixed hγ hC hC' hM 0
  change ∀ᵐ x ∂P, Cut γ (h x) (quantumCurve γ (h x) (ξ x)) t
  filter_upwards [h0, hM, hw, (MoT.Pf.S18_N4.atTime_all γ hγ P h' ξ' hC').1 0,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx hm hwx hl hq
  obtain ⟨-, hpr, -⟩ := hq
  refine cut_move hm hpr (fun i => ?_) (fun i => ⟨(hl i).1.1.1, (hl i).1.1.2.1⟩) hx
  have := hwx i
  rwa [add_zero] at this

end MoT.Pf.S21_H2cut
