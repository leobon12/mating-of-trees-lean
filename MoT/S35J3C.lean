import IGBlueprint.Lib.N72_4FinPrbClk
import MoT.S35J3B
import MoT.S28C1B
import MoT.S12E1A
import MoT.ForTestWall
import MoT.S13C0
import MoT.ZipSkel

/-!
# Piece 35.J3, part C: walls, lists of beads and forests under a dilation

`isExt_dl`: a list of the exterior beads of the dilated chord is one of the chord, with the same fields; `forest_dl`: the forests are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S35J3

open Zip For

variable {γ : ℝ} {s : ℝ≥0} {x : HField × Curve} {c w A : Curve} {V : Region} {e : Side} {p : Piece}

/-! ### The clock of a dilated curve -/

theorem dcont (hs : 0 < s) : Continuous (dilation s) := Lib.N17_2Rev.continuous_dilation (NNReal.coe_pos.2 hs)
theorem dinj (hs : 0 < s) : Function.Injective (dilation s) := Lib.PocketExist.injective_dil (NNReal.coe_pos.2 hs)

theorem dil_sc (hs : 0 < s) (V : Region) : dilation (s⁻¹ : ℝ≥0) '' (dilation s '' V) = V := by
  rw [image_image]; simp only [dil_dil hs, image_id']

theorem map_back (hs : 0 < s) (A : Curve) : (A.map (dilation s)).map (dilation (s⁻¹ : ℝ≥0)) = A :=
  Lib.N78_Mxd.map_cancel (dcont hs) (dcont (inv_pos.2 hs)) (dil_dil hs) A

theorem trace_dl (hs : 0 < s) (A : Curve) : (A.map (dilation s)).trace = dilation s '' A.trace := Lib.N78_Mxd.trace_map' (dcont hs) A

/-- The clock of `s A`. -/
structure Ck (s : ℝ≥0) (A : Curve) (φ : ℝ → ℝ) : Prop where
  mono : StrictMonoOn φ (Icc 0 1)
  clk : Lib.N62_7Fin.Clk φ
  run : ∀ t ∈ Icc (0 : ℝ) 1, (A.map (dilation s)).run (φ t) = dilation s (A.run t)
  part : ∀ t t', 0 ≤ t → t ≤ t' → t' ≤ 1 → (A.map (dilation s)).part (φ t) (φ t') = (A.part t t').map (dilation s)

theorem exists_ck (hs : 0 < s) (hA : A.start ≠ A.finish) : ∃ φ, Ck s A φ := by
  have hF := dcont hs
  obtain ⟨φ, hφ⟩ := Lib.N62_7Fin.exists_clocked (F := dilation s ∘ A.run) (hF.comp (Lib.N60_4Fin.run_cont A)).continuousOn
  refine ⟨φ, hφ.strict fun a b h0 hab h1 => ?_, hφ.toClk, hφ.run, fun t t' h0 ht h1 => ?_⟩
  · obtain ⟨u, hu, hn⟩ := Lib.N36_2Fin.rep_nc hA a ⟨h0, hab.le.trans h1⟩ b ⟨h0.trans hab.le, h1⟩ hab
    exact ⟨u, hu, fun h => hn (dinj hs h)⟩
  have hm : Icc t t' ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc h0 h1
  rw [Lib.N60_4Fin.part_map h0 ht h1 hF.continuousOn]
  exact Lib.N47_2Fin.part_of (d := A.map (dilation s)) (G := dilation s ∘ A.run) ht (hφ.toClk.cont.mono hm) (hφ.mono.mono hm)
    fun u hu => hφ.run u (hm hu)

theorem inRegion_dl (hs : 0 < s) {φ : ℝ → ℝ} (h : Ck s A φ) (V : Region) :
    (A.map (dilation s)).inRegion (dilation s '' V) = φ '' A.inRegion V := by
  ext t
  constructor
  · rintro ⟨ht, hV⟩
    obtain ⟨r, hr, rfl⟩ := h.clk.surj ht
    rw [h.run r hr] at hV
    exact ⟨r, ⟨hr, (dinj hs).mem_set_image.1 hV⟩, rfl⟩
  · rintro ⟨r, ⟨hr, hV⟩, rfl⟩
    exact ⟨h.clk.maps hr, by rw [h.run r hr]; exact mem_image_of_mem _ hV⟩

/-- **The part of the curve in a region is dilated.** -/
theorem inBlock_dl (hs : 0 < s) (hA : A.start ≠ A.finish) (V : Region) :
    (A.map (dilation s)).inBlock (dilation s '' V) = (A.inBlock V).map (dilation s) := by
  obtain ⟨φ, h⟩ := exists_ck hs hA
  unfold Curve.inBlock Curve.firstIn Curve.lastIn
  rw [inRegion_dl hs h]
  rcases (A.inRegion V).eq_empty_or_nonempty with e | hne
  · rw [e, image_empty, Real.sInf_empty, Real.sSup_empty]
    have := h.part 0 0 le_rfl le_rfl zero_le_one
    rwa [h.clk.zero] at this
  have hsub : A.inRegion V ⊆ Icc 0 1 := fun _ ht => ht.1
  have hb : BddBelow (A.inRegion V) := ⟨0, fun _ ht => (hsub ht).1⟩
  have ha : BddAbove (A.inRegion V) := ⟨1, fun _ ht => (hsub ht).2⟩
  have hcl : closure (A.inRegion V) ⊆ Icc 0 1 := closure_minimal hsub isClosed_Icc
  have mi := hcl (csInf_mem_closure hne hb)
  have ms := hcl (csSup_mem_closure hne ha)
  rw [← h.part _ _ mi.1 (csInf_le_csSup hne hb ha) ms.2,
    MonotoneOn.map_csInf_of_continuousWithinAt ((h.clk.cont _ mi).mono hsub) (h.clk.mono.mono hsub) hne hb,
    MonotoneOn.map_csSup_of_continuousWithinAt ((h.clk.cont _ ms).mono hsub) (h.clk.mono.mono hsub) hne ha]

/-! ### Walls -/

theorem dil_halfS (hs : 0 < s) : dilation s '' half = half := Lib.PocketExist.image_dil_half (NNReal.coe_pos.2 hs)

theorem comp_dlS (hs : 0 < s) {B : Set Sph} (h : IsComp B V) : IsComp (dilation s '' B) (dilation s '' V) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨dilation s z, mem_image_of_mem _ hz, (Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)).image_connectedComponentIn hz⟩

theorem off_trace (hs : 0 < s) (A : Curve) : dilation s '' (half \ A.trace) = half \ (A.map (dilation s)).trace := by
  rw [image_sdiff (dinj hs), dil_halfS hs, trace_dl hs]

theorem outer_dl (hs : 0 < s) (h : Outer A e V) : Outer (A.map (dilation s)) e (dilation s '' V) := by
  have hs' : (0 : ℝ) < s := hs
  obtain ⟨h1, x, y, hxy, h2, h3⟩ := h
  refine ⟨off_trace hs A ▸ comp_dlS hs h1, s * x, s * y, mul_lt_mul_of_pos_left hxy hs', fun r hr => ?_, ?_⟩
  · have hm : (s : ℝ)⁻¹ * r ∈ Ioo x y := ⟨by rw [lt_inv_mul_iff₀ hs']; exact hr.1, by rw [inv_mul_lt_iff₀ hs']; exact hr.2⟩
    have := mul_ray (e := e) hs (h2 hm)
    rwa [mul_inv_cancel_left₀ hs'.ne'] at this
  · rintro _ ⟨r, hr, rfl⟩
    have hm : (s : ℝ)⁻¹ * r ∈ Ioo x y := ⟨by rw [lt_inv_mul_iff₀ hs']; exact hr.1, by rw [inv_mul_lt_iff₀ hs']; exact hr.2⟩
    have h4 := mem_image_of_mem (dilation s) (h3 (mem_image_of_mem _ hm))
    rw [dil_real, mul_inv_cancel_left₀ hs'.ne', image_sdiff (dinj hs)] at h4
    rw [trace_dl hs]
    have := (Lib.N14_2.dilationHomeo hs').image_frontier V
    exact ⟨this ▸ h4.1, h4.2⟩

theorem outer_dl_iff (hs : 0 < s) : Outer (A.map (dilation s)) e V ↔ Outer A e (dilation (s⁻¹ : ℝ≥0) '' V) := by
  constructor
  · intro h
    have := outer_dl (inv_pos.2 hs) h
    rwa [map_back hs] at this
  · intro h
    have := outer_dl hs h
    have e1 := dil_sc (inv_pos.2 hs) V
    rw [inv_inv] at e1
    rwa [e1] at this

theorem start_dl (hs : 0 < s) (A : Curve) : (A.map (dilation s)).start = dilation s A.start := (Lib.N7_4Fin.map_facts' (dcont hs).continuousOn).1
theorem finish_dl (hs : 0 < s) (A : Curve) : (A.map (dilation s)).finish = dilation s A.finish := (Lib.N7_4Fin.map_facts' (dcont hs).continuousOn).2.1

theorem dil_zero (s : ℝ) : dilation s (pt 0) = pt 0 := by show pt ((s : ℂ) * 0) = _; rw [mul_zero]

theorem isWall_dl (hs : 0 < s) (h : IsWall c e w) : IsWall (c.map (dilation s)) e (w.map (dilation s)) := by
  obtain ⟨⟨h0, h1, h2⟩, h3, h4, h5⟩ := h
  refine ⟨⟨by rw [start_dl hs, h0, dil_zero], by rw [finish_dl hs, h1]; rfl, ?_⟩, Lib.N72_4Fin.Prb.map_simple h3 (dcont hs) (dinj hs), ?_, fun V => ?_⟩
  · rw [trace_dl hs]
    exact (image_mono h2).trans (Lib.PocketExist.mapsTo_dil_closure (NNReal.coe_pos.2 hs)).image_subset
  · rw [trace_dl hs, trace_dl hs]
    refine (image_mono h4).trans ?_
    rw [image_union]
    refine union_subset_union_right _ ((image_closure_subset_closure_image (dcont hs)).trans (closure_mono ?_))
    exact (Lib.PocketExist.image_dil_ray (NNReal.coe_pos.2 hs) e).subset
  · rw [outer_dl_iff hs, outer_dl_iff hs, h5]

theorem wall_dl (hs : 0 < s) (h : ∃ w, IsWall c e w) : wall (c.map (dilation s)) e = (wall c e).map (dilation s) := by
  obtain ⟨w, hw⟩ := h
  rw [S28C1.wall_eq (isWall_dl hs hw), S28C1.wall_eq hw]

theorem ray_trace (e : Side) : (rayCurve e).trace = closure e.physicalRay :=
  Subset.antisymm (by rintro _ ⟨v, hv, rfl⟩; exact S12E1.ray_mem_shore e hv) fun _ hz => S12E1.ray_time hz

theorem ray_dl (hs : 0 < s) (e : Side) : (rayCurve e).map (dilation s) = rayCurve e := by
  have h1 := ray_simple e
  refine Lib.N15_8Fin.ext_trace (Lib.N72_4Fin.Prb.map_simple h1 (dcont hs) (dinj hs)) h1 ?_ ?_
  · rw [start_dl hs, show (rayCurve e).start = pt 0 from S12E1.ray_zero e, dil_zero]
  · rw [trace_dl hs, ray_trace]
    have := (Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)).image_closure e.physicalRay
    exact this.trans (congrArg closure (Lib.PocketExist.image_dil_ray (NNReal.coe_pos.2 hs) e))

/-! ### Pieces -/

/-- The piece in the chart multiplied by `s`. -/
def dlPc (s : ℝ≥0) (φ : Side → ℝ → ℝ) (p : Piece) : Piece where
  U := dilation s '' p.U
  F := dilation s ∘ p.F
  a t := φ t (p.a t)
  b t := φ t (p.b t)
  u t r := φ t (p.u t r)

theorem piece_dl (hs : 0 < s) {W W' : Side → Curve} (hW : ∀ t, W' t = (W t).map (dilation s)) {φ : Side → ℝ → ℝ}
    (hφ : ∀ t, Ck s (W t) (φ t)) (h : IsPiece half W p) : IsPiece half W' (dlPc s φ p) := by
  refine ⟨?_, fun t => ?_⟩
  · have h1 := comp_dlS hs h.1
    rwa [image_sdiff (dinj hs), image_union, dil_halfS hs, ← trace_dl hs, ← trace_dl hs, ← hW, ← hW] at h1
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8, h9, h10⟩ := h.2 t
  have k := hφ t
  have ia : p.a t ∈ Icc (0 : ℝ) 1 := ⟨h4, h5.le.trans h6⟩
  have ib : p.b t ∈ Icc (0 : ℝ) 1 := ⟨h4.trans h5.le, h6⟩
  have hu : MapsTo (p.u t) (Ioi 0) (Icc 0 1) := fun r hr =>
    Icc_subset_Icc h4 h6 (Ioo_subset_Icc_self (h9 ▸ mem_image_of_mem _ hr))
  refine ⟨⟨ext_post hs h1, ?_, ?_⟩, (k.clk.maps ia).1, k.mono ia ib h5, (k.clk.maps ib).2, k.clk.cont.comp h7 hu,
    fun r hr r' hr' hrr => k.mono (hu hr) (hu hr') (h8 hr hr' hrr), ?_, fun r hr => ?_⟩
  · show dilation s (p.F (pt 0)) = _
    rw [h2, hW]; exact (k.run _ ia).symm
  · show dilation s (p.F pole) = _
    rw [h3, hW]; exact (k.run _ ib).symm
  · show (fun r => φ t (p.u t r)) '' Ioi 0 = Ioo (φ t (p.a t)) (φ t (p.b t))
    rw [← image_image (φ t) (p.u t), h9]
    refine Subset.antisymm ?_ fun v hv => ?_
    · rintro _ ⟨r, hr, rfl⟩
      have hr' : r ∈ Icc (0 : ℝ) 1 := ⟨h4.trans hr.1.le, hr.2.le.trans h6⟩
      exact ⟨k.mono ia hr' hr.1, k.mono hr' ib hr.2⟩
    · obtain ⟨r, hr, rfl⟩ := k.clk.surj (show v ∈ Icc (0 : ℝ) 1 from
        ⟨(k.clk.maps ia).1.trans hv.1.le, hv.2.le.trans (k.clk.maps ib).2⟩)
      exact ⟨r, ⟨(k.mono.lt_iff_lt ia hr).1 hv.1, (k.mono.lt_iff_lt hr ib).1 hv.2⟩, rfl⟩
  · show dilation s (p.F _) = _
    rw [h10 r hr, hW]; exact (k.run _ (hu hr)).symm

theorem piece_field (hs : 0 < s) {W : Side → Curve} (h : IsPiece half W p) (φ : Side → ℝ → ℝ) (f : HField) :
    chg γ hWin (localCoord (dlPc s φ p).F) (chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) f) = chg γ hWin (localCoord p.F) f := by
  have hsub : p.U ⊆ pt '' IGBlueprint.H := by
    obtain ⟨z, -, e⟩ := h.1
    rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have e1 : pt '' (pt ⁻¹' p.U) = p.U := by
    rw [image_preimage_eq_inter_range]
    exact inter_eq_left.2 (hsub.trans (image_subset_range _ _))
  refine chart_field (U := pt ⁻¹' p.U) hs (by rw [e1]; exact (h.2 .left).1.1) (fun z hz => ?_) f
  obtain ⟨z', hz', e2⟩ := hsub hz
  exact OnePoint.coe_injective e2 ▸ hz'

/-! ### Lists of pieces -/

/-- The list in the chart multiplied by `s`: the pieces move, the fields stay. -/
def dlCd (s : ℝ≥0) (φ : Side → ℝ → ℝ) (d : CutData) : CutData := ⟨d.idx, fun m => dlPc s φ (d.piece m), d.out⟩

/-- The walls of the dilated chord are the dilated walls, and they are not constant. -/
def Moves (s : ℝ≥0) (B : (Fin 1 → Curve) → Side → Curve) (x x' : HField × Curve) : Prop :=
  ∀ t, B (fun _ => x'.2) t = (B (fun _ => x.2) t).map (dilation s) ∧ (B (fun _ => x.2) t).start ≠ (B (fun _ => x.2) t).finish

variable {B : (Fin 1 → Curve) → Side → Curve}

theorem Moves.back (hs : 0 < s) {x' : HField × Curve} (h : Moves s B x x') : Moves s⁻¹ B x' x := fun t => by
  obtain ⟨h1, h2⟩ := h t
  refine ⟨by rw [h1, map_back hs], ?_⟩
  rw [h1, start_dl hs, finish_dl hs]
  exact fun e => h2 (dinj hs e)

theorem of_dl (hs : 0 < s) (h : Moves s B x (dl γ s x)) : ∃ φ : Side → ℝ → ℝ, ∀ d : CutData, d.Of γ half B (one x) →
    (dlCd s φ d).Of γ half B (one (dl γ s x)) := by
  choose φ hφ using fun t => exists_ck hs (h t).2
  refine ⟨φ, fun d ⟨h1, h2, h3, h4⟩ => ?_⟩
  have hp : ∀ m, (d.out m).isSome → d.idx m = 0 ∧ IsPiece half (B fun _ => x.2) (d.piece m) := fun m hm => by
    obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l', h', c', e1, e2, -⟩ := h1 _ _ _ hg
    obtain ⟨i0, e⟩ := S13C0.single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    exact ⟨i0, e2⟩
  refine ⟨fun m l g hg => ?_, fun m m' hm hm' hi hU => h2 m m' hm hm' hi (dinj hs |>.image_injective hU), ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l', h', c', e1, e2, e3⟩ := h1 _ _ _ hg
    obtain ⟨i0, e⟩ := S13C0.single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨0, (dl γ s x).1, fun _ => (dl γ s x).2, ?_, piece_dl hs (fun t => (h t).1) hφ e2, ?_⟩
    · show one (dl γ s x) (d.idx m) = _
      rw [i0]; rfl
    · rw [e3]; exact (piece_field hs e2 φ x.1).symm
  · intro i l h' c' e1 p hp'
    obtain ⟨rfl, e⟩ := S13C0.single_eq e1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    have hb := h.back hs
    choose ψ hψ using fun t => exists_ck (inv_pos.2 hs) (hb t).2
    obtain ⟨m, m1, m2, m3⟩ := h3 0 0 x.1 (fun _ => x.2) rfl _ (piece_dl (inv_pos.2 hs) (fun t => (hb t).1) hψ hp')
    refine ⟨m, m1, m2, ?_⟩
    show dilation s '' (d.piece m).U = p.U
    rw [m3]
    have e1 := dil_sc (inv_pos.2 hs) p.U
    rwa [inv_inv] at e1
  · obtain ⟨i0, q⟩ := hp m hm
    obtain ⟨i0', q'⟩ := hp m' hm'
    refine (h4 m m' hm hm').trans ?_
    show _ ↔ lab _ (d.idx m) < lab _ (d.idx m') ∨ d.idx m = d.idx m' ∧ φ .left ((d.piece m).a .left) < φ .left ((d.piece m').a .left)
    obtain ⟨-, a1, a2, a3, -⟩ := q.2 .left
    obtain ⟨-, b1, b2, b3, -⟩ := q'.2 .left
    rw [i0, i0', (hφ .left).mono.lt_iff_lt ⟨a1, a2.le.trans a3⟩ ⟨b1, b2.le.trans b3⟩]
    simp

theorem middle_dl (hs : 0 < s) (h : Moves s B x (dl γ s x)) (hc : x.2.start ≠ x.2.finish) {m : RawChain (Dec hWin 1)}
    (hm : IsMiddle γ half B (one x) m) : IsMiddle γ half B (one (dl γ s x)) m := by
  obtain ⟨d, hd, h1, h2⟩ := hm
  obtain ⟨φ, hφ⟩ := of_dl hs h
  refine ⟨dlCd s φ d, hφ d hd, h1, fun n l g b l' h' c' hn hr => ?_⟩
  have hout : d.out n = some (l, g) := by rw [← h1]; simp [forget, RawChain.map, hn]
  obtain ⟨l₀, h₀, c₀, e1, e2, -⟩ := hd.1 _ _ _ hout
  obtain ⟨i0, e⟩ := S13C0.single_eq e1
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  obtain ⟨-, e'⟩ := S13C0.single_eq (show RawChain.single _ (d.idx n) = _ from hr)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
  obtain ⟨k1, k2⟩ := h2 n l g b _ _ _ hn e1
  refine ⟨k1, ?_⟩
  have hF : ContinuousOn (d.piece n).F (b 0).trace := (e2.2 .left).1.1.2.mono k1.2.2
  show (b 0).map (dilation s ∘ (d.piece n).F) = (x.2.map (dilation s)).inBlock (dilation s '' (d.piece n).U)
  rw [inBlock_dl hs hc, ← k2, Lib.N67_1Fin.map_map' hF (dcont hs).continuousOn]

/-! ### The two words -/

/-- The chord has its two walls. -/
def Walled (c : Curve) : Prop := c.start = pt 0 ∧ c.finish = pole ∧ ∀ e, ∃ w, IsWall c e w

theorem Walled.dl (hs : 0 < s) (h : Walled c) : Walled (c.map (dilation s)) :=
  ⟨by rw [start_dl hs, h.1, dil_zero], by rw [finish_dl hs, h.2.1]; rfl, fun e => let ⟨_, hw⟩ := h.2.2 e; ⟨_, isWall_dl hs hw⟩⟩

theorem ne_ends {c : Curve} (h0 : c.start = pt 0) (h1 : c.finish = pole) : c.start ≠ c.finish := by
  rw [h0, h1]; exact OnePoint.coe_ne_infty _

theorem wall_ends (h : Walled c) (e : Side) : (wall c e).start ≠ (wall c e).finish := by
  obtain ⟨w, hw⟩ := h.2.2 e
  rw [S28C1.wall_eq hw]; exact ne_ends hw.1.1 hw.1.2.1

theorem moves_mid (hs : 0 < s) (h : Walled x.2) : Moves s midWalls x (dl γ s x) := fun t => ⟨wall_dl hs (h.2.2 t), wall_ends h t⟩

theorem moves_ext (hs : 0 < s) (h : Walled x.2) (e : Side) : Moves s (extWalls e) x (dl γ s x) := fun t => by
  unfold extWalls
  split_ifs with ht
  · exact ⟨(ray_dl hs e).symm, ne_ends (S12E1.ray_zero e) (S12E1.ray_one e)⟩
  · exact ⟨wall_dl hs (h.2.2 e), wall_ends h e⟩

/-- **The forests of the dilated chord are those of the chord.** -/
theorem forest_dl (hs : 0 < s) (h : Walled x.2) (e : Side) : forestOf γ (dl γ s x) e = forestOf γ x e := by
  have key : IsMiddle γ half midWalls (one (dl γ s x)) = IsMiddle γ half midWalls (one x) := funext fun m => propext
    ⟨fun hm => by
      have h' : Walled (dl γ s x).2 := h.dl hs
      have := middle_dl (inv_pos.2 hs) (moves_mid (inv_pos.2 hs) h') (ne_ends h'.1 h'.2.1) hm
      rwa [dl_dl hs] at this, middle_dl hs (moves_mid hs h) (ne_ends h.1 h.2.1)⟩
  have : middle γ half midWalls (one (dl γ s x)) = middle γ half midWalls (one x) := by
    unfold middle; rw [key]
  unfold forestOf sideForests
  rw [this]

/-- **A list of the exterior beads of the dilated chord is one of the chord, with the same fields.** -/
theorem isExt_dl (hs : 0 < s) (h : Walled x.2) {d' : CutData} (hd : IsExtList γ (dl γ s x) e d') : ∃ d, IsExtList γ x e d ∧ d.out = d'.out := by
  have h' : Walled (dl γ s x).2 := h.dl hs
  obtain ⟨φ, hφ⟩ := of_dl (inv_pos.2 hs) (moves_ext (γ := γ) (inv_pos.2 hs) h' e)
  have := hφ d' hd
  rw [dl_dl hs] at this
  exact ⟨_, this, rfl⟩

end MoT.S35J3
