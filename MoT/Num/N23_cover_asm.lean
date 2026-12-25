import MoT.Num.N23_cover_glue
import MoT.Pf.S19_N19_2a
import MoT.Pf.S19_N19_4j
import IGBlueprint.Lib.N28_4FinTwin

/-! # 23.6 (the rays), the covering: assembly from the four statements

`MoT.N23.Cover.cover_of_pieces`: the covering of the two frontier walks follows from `FreshPieces`, `Traversal`, `LowPieces`
and `Stationary`. For `κ ≤ 8/3` the ray of the canonical field is covered by `LowPieces`. For `κ > 8/3` the returns theorem
(28.2), tested with the set of `FreshPieces`, gives at every time a helper ray whose fresh piece runs through the ray around
that time, and `Traversal` carries this to the frontier walk. The walls are then a function of the curve, stationarity moves
the root to the time `t`, and the covering is translated back. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr measurable_ctr id_law)

namespace MoT.N23.Cover

open MoT.N23.Rays

/-- If a piece of a passage is covered at all its times, a curve which runs through the passage is covered at the times of
this piece. -/
theorem pieceAt_of_piece {S : Set Curve} {A : Curve} {a : Passage} (harc : ∀ σ ∈ a.I, a.localArc σ)
    {τ : ℝ → ℝ} (hτm : StrictMonoOn τ a.I) (hτc : ContinuousOn τ a.I)
    (hrun : ∀ σ ∈ a.I, τ σ ∈ Ioo (0 : ℝ) 1 ∧ A.run (τ σ) = pt (a.pos σ))
    {r t σ₀ : ℝ} (hr : r < σ₀) (ht : σ₀ < t) (hsub : Icc r t ⊆ a.I)
    (hP : ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S (a.piece r t) s) : PieceAt S A (τ σ₀) := by
  have htr : 0 < t - r := by linarith
  have hac : ∀ x ∈ Icc r t, ContinuousAt a.pos x := fun x hx => by
    obtain ⟨d, hd, -, hc, -, -⟩ := harc x (hsub hx)
    exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hmem : ∀ u : unitInterval, r + (t - r) * (u : ℝ) ∈ Icc r t := fun u =>
    ⟨by have := mul_nonneg htr.le u.2.1; linarith, by have := mul_le_mul_of_nonneg_left u.2.2 htr.le; linarith⟩
  have hpc : Continuous fun u : unitInterval => pt (a.pos (r + (t - r) * (u : ℝ))) := by
    refine OnePoint.continuous_coe.comp (continuous_iff_continuousAt.2 fun u => ?_)
    exact (hac _ (hmem u)).comp (f := fun u : unitInterval => r + (t - r) * (u : ℝ)) (by fun_prop)
  let p : RawCurve := ⟨fun u => pt (a.pos (r + (t - r) * (u : ℝ))), hpc⟩
  have hp : a.piece r t = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun u => rfl
  obtain ⟨d, hd, -, -, hi, -⟩ := harc σ₀ (hsub ⟨hr.le, ht.le⟩)
  set d' := min d (min (σ₀ - r) (t - σ₀)) with hd'
  have hd'0 : 0 < d' := lt_min hd (lt_min (by linarith) (by linarith))
  have h1 : d' ≤ d := min_le_left _ _
  have h2 : d' ≤ σ₀ - r := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : d' ≤ t - σ₀ := (min_le_right _ _).trans (min_le_right _ _)
  set u₀ := (σ₀ - r) / (t - r) with hu₀
  set e := d' / (t - r) with he
  have he0 : 0 < e := div_pos hd'0 htr
  have hu : (t - r) * u₀ = σ₀ - r := by rw [hu₀]; field_simp
  have he' : (t - r) * e = d' := by rw [he]; field_simp
  have hback : ∀ x ∈ Icc (u₀ - e) (u₀ + e), r + (t - r) * x ∈ Icc (σ₀ - d') (σ₀ + d') := fun x hx => by
    have a1 := mul_le_mul_of_nonneg_left hx.1 htr.le
    have a2 := mul_le_mul_of_nonneg_left hx.2 htr.le
    rw [mul_sub, hu, he'] at a1
    rw [mul_add, hu, he'] at a2
    exact ⟨by linarith, by linarith⟩
  have hI01 : Icc (u₀ - e) (u₀ + e) ⊆ Icc (0 : ℝ) 1 := fun x hx => by
    have := hback x hx
    have h4 : 0 ≤ (t - r) * x := by linarith [this.1]
    have h5 : (t - r) * x ≤ (t - r) * 1 := by linarith [this.2]
    exact ⟨nonneg_of_mul_nonneg_right h4 htr, le_of_mul_le_mul_left h5 htr⟩
  have hpx : ∀ x ∈ Icc (u₀ - e) (u₀ + e), p (projIcc 0 1 zero_le_one x) = pt (a.pos (r + (t - r) * x)) := fun x hx => by
    show pt (a.pos (r + (t - r) * (projIcc 0 1 zero_le_one x : ℝ))) = _
    rw [projIcc_of_mem _ (hI01 hx)]
  have hinj : InjOn (fun x => p (projIcc 0 1 zero_le_one x)) (Icc (u₀ - e) (u₀ + e)) := by
    intro x hx y hy hxy
    simp only [hpx x hx, hpx y hy] at hxy
    have hx' := hback x hx
    have hy' := hback y hy
    have key := hi ⟨by linarith [hx'.1], by linarith [hx'.2]⟩ ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
      (OnePoint.coe_injective hxy)
    exact mul_left_cancel₀ htr.ne' (by linarith)
  obtain ⟨φ, hφm, hφc, hφ0, -, hφrun⟩ := raw_clock p he0 hI01 hinj
  have hmap : ∀ x ∈ Icc (σ₀ - d') (σ₀ + d'), (x - r) / (t - r) ∈ Icc (u₀ - e) (u₀ + e) := fun x hx => by
    have e1 : u₀ - e = (σ₀ - d' - r) / (t - r) := by rw [hu₀, he]; ring
    have e2 : u₀ + e = (σ₀ + d' - r) / (t - r) := by rw [hu₀, he]; ring
    rw [e1, e2]
    exact ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) htr.le, div_le_div_of_nonneg_right (by linarith [hx.2]) htr.le⟩
  have hInI : Icc (σ₀ - d') (σ₀ + d') ⊆ a.I := (Icc_subset_Icc (by linarith) (by linarith)).trans hsub
  refine pieceAt_transfer (S := S) (A := A) (B := a.piece r t) (F := id) (W := univ) isOpen_univ differentiableOn_id
    (injOn_id _) (fun z _ => by simp) (g := fun x => φ ((x - r) / (t - r))) (h := τ) (x₀ := σ₀) (d := d') hd'0
    (fun x hx y hy hxy => hφm (hmap x hx) (hmap y hy) (div_lt_div_of_pos_right (by linarith) htr))
    (hφc.comp (by fun_prop) hmap) (hτm.mono hInI) (hτc.mono hInI) (hrun σ₀ (hsub ⟨hr.le, ht.le⟩)).1
    (fun x hx => ⟨a.pos x, mem_univ _, ?_, (hrun x (hInI hx)).2⟩) (hP _ hφ0)
  show (a.piece r t).run (φ ((x - r) / (t - r))) = pt (a.pos x)
  rw [hp, hφrun, hpx _ (hmap x hx)]
  congr 2
  field_simp
  ring

/-- On the canonical field the ray of angle `θ` from the origin is covered at all its times. -/
theorem ae_ray_pieceAt {k : ℝ} (hk : flowing k) (hfresh : FreshPieces k) (htrav : Traversal k) (hlow : LowPieces k)
    {S : Set Curve} (hS : ∀ᵐ C ∂adjLaw k 0 0, C ∈ S) (θ : ℝ) :
    ∃ L : PlaneField → Ray, ordinarySample (plaw (sd k)) (.plane (period k)) k 0 θ id L ∧
      ∀ᵐ h ∂plaw (sd k), ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S (planeBranch 0 (L h)) s := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L, hLm, hL, hLj⟩ := exists_ray_sample hk hF θ 0
  have hP := isProb_plaw (good hk)
  have hord : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 θ id L := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 θ id L := ⟨fits_plane hk, id_law k, hL⟩
    rwa [sd_r hk] at this
  refine ⟨L, hord, ?_⟩
  rcases le_or_gt k (8 / 3) with h83 | h83
  · exact hlow h83 S hS (plaw (sd k)) id L θ hP hord
  have hrep := (IGBlueprint.n28_2 (sd k) (good hk) hk.2 (by
    simp only [sd, Seed.flow, avoid, mul_zero, zero_div, add_zero]; linarith)).1
  have hX : Measurable fun h : PlaneField => (h, L h) := measurable_id.prodMk hLm
  set P := (plaw (sd k)).map fun h : PlaneField => (h, L h) with hPdef
  have hPp : IsProbabilityMeasure P := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 hP
  have hfst : P.map Prod.fst = plaw (sd k) := by
    rw [hPdef, Measure.map_map measurable_fst hX]; exact Measure.map_id
  have hgr : ∀ᵐ y ∂P, y.2 = L y.1 := by
    refine ae_graph hLm ?_
    filter_upwards [hLj, ae_ray hk hF θ 0] with h ⟨j, hj⟩ hn n
    rw [hj]; exact hn.good_seq j n
  have hs1 := raySample_comp (J := P) (X := Prod.fst) measurable_fst hfst hL
  have hs2 : RaySample (.plane (sd k).r) (sd k) P 0 θ Prod.fst Prod.snd := by
    obtain ⟨a1, -, a3⟩ := hs1
    refine ⟨a1, measurable_snd.aemeasurable, ?_⟩
    simp only [show (Background.plane (sd k).r).U = ⊤ from rfl, ite_true] at a3 ⊢
    obtain ⟨e, he, hal⟩ := a3
    refine ⟨e, he, ?_⟩
    filter_upwards [hal, hgr] with y ⟨i, y1, y2⟩ y3
    exact ⟨i, y1, y3.trans y2⟩
  have hd : denseList (⊤ : Window) (TopologicalSpace.denseSeq ℂ) := ⟨subset_univ _, by
    rw [(TopologicalSpace.denseRange_denseSeq ℂ).closure_range]; exact subset_univ _⟩
  have r1 := hrep (.plane (sd k).r) (fits_plane hk) P θ hPp hfst hs2 _ hd _ (hfresh S hS)
  have r2 := ae_of_ae_map hX.aemeasurable r1
  filter_upwards [r2, htrav (plaw (sd k)) id L θ hP hord] with h x2 x3 s hs
  obtain ⟨-, harc, τ, hτm, hτc, himg, hrun⟩ := x3
  obtain ⟨σ₀, hσ₀, rfl⟩ := himg hs
  obtain ⟨V, O, l, i, -, -, hVU, -, -, -, -, -, -, y, hy, -, r, t, u, v, hr, ht, hsub, hfr, -, hag⟩ := x2 σ₀ hσ₀ 0
  exact pieceAt_of_piece harc hτm hτc hrun hr ht hsub fun s hs =>
    (congrArg (fun A => PieceAt S A s) hag.1).mpr (hy hVU.1 u v hfr s hs)

/-- **The covering of the two frontier walks, from the four statements.** -/
theorem cover_of_pieces (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hfresh : FreshPieces (γ ^ 2)) (htrav : Traversal (γ ^ 2))
    (hlow : LowPieces (γ ^ 2)) (hstat : Stationary γ) :
    ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Covered S (Sfc.walk (γ ^ 2) c t i) := by
  intro S hS t
  have hk := flowing_sq hγ
  obtain ⟨L, hL, hLc⟩ := ae_ray_pieceAt hk hfresh htrav hlow hS (π / 2)
  obtain ⟨R, hR, hRc⟩ := ae_ray_pieceAt hk hfresh htrav hlow hS (-π / 2)
  have hW := (MoT.Pf.S19_N19_2.rootWalks_spec hk).2 (plaw (sd (γ ^ 2))) id L R (isProb_plaw (good hk)) hL hR
  set Q : Contour → Prop := fun c => ∀ i : Side, ∀ s ∈ Ioo (0 : ℝ) 1,
    PieceAt S (i.select (rootWalks (γ ^ 2) c).1 (rootWalks (γ ^ 2) c).2) s with hQdef
  have hQ : ∀ᵐ h ∂plaw (sd (γ ^ 2)), Q (ctr (γ ^ 2) h) := by
    filter_upwards [hW, hLc, hRc] with h e hl hr i
    have e' : rootWalks (γ ^ 2) (ctr (γ ^ 2) h) = (planeBranch 0 (L h), planeBranch 0 (R h)) := e
    cases i
    · rw [e']; exact hl
    · rw [e']; exact hr
  have hc : ∀ᵐ c ∂curveLaw γ, Q (clocked volume c) := by
    filter_upwards [MoT.Pf.S19_N19_4j.to_curveLaw hγ hQ, curveLaw_good hγ] with c h1 h2
    have e1 : clock volume c = id := funext fun s => clock_eq h2.1.2.2 s
    have e2 : Function.invFun (id : ℝ → ℝ) = id := funext fun x => Function.leftInverse_invFun Function.injective_id x
    have e : clocked volume c = c := by
      unfold clocked retime
      rw [e1, e2]
      rfl
    rwa [e]
  have h3 : ∀ᵐ c ∂curveLaw γ, Q (clocked volume (Sfc.reroot c t)) :=
    ae_of_ae_map (p := fun c => Q (clocked volume c)) (hstat t).1
      (by rw [(hstat t).2]; exact hc)
  filter_upwards [h3] with c h i
  exact covered_of_pieceAt (pieceAt_translate (h i) (c.η t))

/-- The statement is that of `MoT.N23.Piece.n23_6_rays_cover`. -/
example (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hfresh : FreshPieces (γ ^ 2)) (htrav : Traversal (γ ^ 2))
    (hlow : LowPieces (γ ^ 2)) (hstat : Stationary γ) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart)
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i)) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ :=
  MoT.N23.Piece.n23_6_rays_of_cover γ hγ m hm hchart (cover_of_pieces γ hγ hfresh htrav hlow hstat) hcon

end MoT.N23.Cover
