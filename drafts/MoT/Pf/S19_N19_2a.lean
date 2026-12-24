import MoT.SfcSides
import IGBlueprint.S32Walls
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N48_1FinTurn

/-!
# Node 19.N19.2, helpers: the past is the future of the exchanged colors

The curve of a field has the law of the curve. Exchanging the two colors of the field keeps its law, turns the past half at
time zero into the future half, read by the same outward curve, and exchanges the two walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp measurable_ctr ae_pull good_ctr id_law sd' meas_sd' side_eq)
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp per exists_smp)
open IGBlueprint.Lib.N48_1Fin (Turn turn_ae)

namespace MoT.Pf.S19_N19_2

variable {k γ : ℝ}

/-! ### The walls are a function of the curve -/

/-- The two walks from the origin are one Borel function of the curve, the same for all probability spaces. -/
theorem exists_walkVersion {k : ℝ} (hk : flowing k) : ∃ F, WalkVersion k F := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L₀, -, hL, hLe⟩ := exists_sample (good hk) hF 0 (π / 2)
  obtain ⟨R₀, -, hR, hRe⟩ := exists_sample (good hk) hF 0 (-π / 2)
  have hP := isProb_plaw (good hk)
  have hb : (Background.plane (sd k).r).fits (sd k) := fits_plane hk
  have hl₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (π / 2) id L₀ := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (π / 2) id L₀ := ⟨hb, id_law k, hL⟩
    rwa [sd_r hk] at this
  have hr₀ : ordinarySample (plaw (sd k)) (.plane (period k)) k 0 (-π / 2) id R₀ := by
    have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 (-π / 2) id R₀ := ⟨hb, id_law k, hR⟩
    rwa [sd_r hk] at this
  obtain ⟨-, f, hf, hfe⟩ := (n32_3 k _ 0 id L₀ R₀ hk hP hl₀ hr₀).2.1
  refine ⟨f ∘ sd' 0 .left, hf.comp (meas_sd' 0 .left), ?_⟩
  intro Ω _ P h L R hP' hl hr
  have hl' : ordinarySample P (.plane (sd k).r) k 0 (π / 2) h L := by rw [sd_r hk]; exact hl
  have hr' : ordinarySample P (.plane (sd k).r) k 0 (-π / 2) h R := by rw [sd_r hk]; exact hr
  have hh : HasLawOn P h (plaw (sd k)) := hl'.2.1
  filter_upwards [sample_eq hF hLe hh hl'.2.2, sample_eq hF hRe hh hr'.2.2, ae_pull hh hfe,
    ae_pull hh (good_ctr hk hF 0)] with x h1 h2 h3 h4
  rw [h1, h2]
  refine Eq.trans ?_ h3
  show f (sd' 0 .left (ordinaryContour k (h x))) = f ((ordinaryContour k (h x)).side 0 .left)
  rw [side_eq (c := ordinaryContour k (h x)) ⟨h4.2.area.1, h4.2.area.2.1⟩]

/-- So the walks of `SfcCurve` are the rays of the field. -/
theorem rootWalks_spec {k : ℝ} (hk : flowing k) : WalkVersion k (rootWalks k) :=
  Classical.epsilon_spec (exists_walkVersion hk)

/-! ### The curve of the canonical field -/

theorem law_ctr (hk : flowing k) : (plaw (sd k)).map (ctr k) = contourLaw k := by
  have h0 : reduceField (sd k).r = nf (sd k).r 0 0 := by
    funext g
    show _ = reduceField _ (moveField ⊤ 0 0 g)
    congr 1
    refine N25_2.fld_ext fun φ => ?_
    rw [moveField_apply (maps_top 0)]
    have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
    rw [this]; ring
  have h1 : (plaw (sd k)).map (reduceField (period k)) = wpField (period k) := by
    rw [per hk, h0]; exact law_nf (good hk) 0 0
  unfold contourLaw
  rw [← h1, Measure.map_map (IGBlueprint.n32_2 k hk).1.1 (N21_2.measurable_reduce _)]
  rfl

theorem ctr_ae (hk : flowing k) : ∀ᵐ g ∂plaw (sd k), (ctr k g).atArea ∧ (ctr k g).centered := by
  have h := (IGBlueprint.n32_2 k hk).2
  rw [← law_ctr hk] at h
  exact ae_of_ae_map (measurable_ctr hk).aemeasurable h

/-! ### The halves at time zero of one curve -/

theorem outward_right {c : Contour} (hc : c.centered) : outward c 0 .right = c.side 0 .right := by
  unfold outward Contour.side
  rw [show c.through 0 = 0 from hc]
  rfl

theorem outward_left {c : Contour} (hc : c.centered) : outward c 0 .left = (c.side 0 .left).rev := by
  unfold outward Contour.side
  rw [show c.through 0 = 0 from hc]
  exact (N14_1.rev_rev_curve _).symm

theorem halfImage_zero {c : Contour} (hc : c.atArea) (hz : c.centered) (e : Side) :
    halfImage c 0 e = (c.side 0 e).finiteTrace := by
  unfold Curve.finiteTrace
  rw [N32_3Fin.trace_side hc.1 hc.2.1, show c.through 0 = 0 from hz]
  have h : ∀ x : ℂ, pt x ≠ pole := fun x => OnePoint.coe_ne_infty x
  have hi : Function.Injective pt := OnePoint.coe_injective
  ext x
  rw [mem_preimage, mem_insert_iff, or_iff_right (h x), hi.mem_set_image]
  cases e
  · show x ∈ c.η '' Iic 0 ↔ _
    refine Iff.of_eq (congrArg (x ∈ c.η '' ·) ?_)
    ext t; simp [Side.sign]
  · show x ∈ c.η '' Ici 0 ↔ _
    refine Iff.of_eq (congrArg (x ∈ c.η '' ·) ?_)
    ext t; simp [Side.sign]

/-- A list of a half depends on the curve only through the outward curve and the open half. -/
theorem isHalf_congr {h : PlaneField} {c c' : Contour} {t t' : ℝ} {e e' : Side} (hA : outward c t e = outward c' t' e')
    (hW : win (halfImage c t e) = win (halfImage c' t' e')) (r : RawChain (Dec hWin 1)) :
    IsHalf γ h c t e r ↔ IsHalf γ h c' t' e' r := by
  unfold IsHalf
  rw [hA, hW]

/-! ### The exchange of the colors -/

/-- **The past of the curve of a field is the future of the curve of the field with the exchanged colors.** -/
theorem past_eq_future (hk : flowing k) : ∀ᵐ g ∂plaw (sd k),
    outward (ctr k g) 0 .left = outward (ctr k (swp k g)) 0 .right ∧
      win (halfImage (ctr k g) 0 .left) = win (halfImage (ctr k (swp k g)) 0 .right) := by
  obtain ⟨L, hL⟩ := exists_smp hk 0 (π / 2)
  obtain ⟨R, hR⟩ := exists_smp hk 0 (-π / 2)
  have h1 := ctr_ae hk
  have h2 := h1
  rw [← law_swp hk] at h2
  filter_upwards [h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2, turn_ae hk hL hR] with g c1 c2 T
  refine ⟨?_, ?_⟩
  · rw [outward_left c1.2, outward_right c2.2, T.left]
  · rw [halfImage_zero c1.1 c1.2, halfImage_zero c2.1 c2.2]
    exact T.opn.symm

/-- The exchange of the colors exchanges the two walls. -/
theorem walls_swp (hk : flowing k) : ∀ᵐ g ∂plaw (sd k),
    rootWalks k (ctr k (swp k g)) = (rootWalks k (ctr k g)).swap := by
  obtain ⟨L, hL⟩ := exists_smp hk 0 (π / 2)
  obtain ⟨R, hR⟩ := exists_smp hk 0 (-π / 2)
  have h1 : ∀ᵐ g ∂plaw (sd k), rootWalks k (ctr k g) = (planeBranch 0 (L g), planeBranch 0 (R g)) :=
    (rootWalks_spec hk).2 (plaw (sd k)) id L R (isProb_plaw (good hk)) hL hR
  have h2 := h1
  rw [← law_swp hk] at h2
  filter_upwards [h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2, turn_ae hk hL hR] with g c1 c2 T
  obtain ⟨A, B, N, -, -, w1, w2, -⟩ := T.walls
  have a1 : planeBranch 0 (L g) = planeBranch 0 A.sequence :=
    (congrArg (fun w : Walls => planeBranch 0 w.1) w1 :)
  have a2 : planeBranch 0 (R g) = planeBranch 0 (B.addIndex N).sequence :=
    (congrArg (fun w : Walls => planeBranch 0 w.2) w1 :)
  have a3 : planeBranch 0 (L (swp k g)) = planeBranch 0 B.sequence :=
    (congrArg (fun w : Walls => planeBranch 0 w.1) w2 :)
  have a4 : planeBranch 0 (R (swp k g)) = planeBranch 0 (A.addIndex (-N - 1)).sequence :=
    (congrArg (fun w : Walls => planeBranch 0 w.2) w2 :)
  rw [c1, c2, a1, a2, a3, a4]
  rfl

end MoT.Pf.S19_N19_2
