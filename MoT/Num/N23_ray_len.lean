import MoT.Num.N23_RayDef
import MoT.Pf.S18_N4w
import MoT.Pf.S18_N5at
import MoT.Pf.S19_N5arc
import MoT.S19BRBA
import MoT.Pf.S17_N17_3b
import MoT.S26TRAC

/-! # 23.6: the lengths along the frontier rays from the marks, for the cone field about a patch

The cone field about a patch is the cone field moved by a translation. The contour re-rooted at its first visit of the
patch centre has again the law of the contour, so the statement is the statement for the walk from a fixed point under the
cone field at `0`, moved back by the translation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc MoT.Pf.S18_N4

namespace MoT.N23.Piece

open MoT.N23

theorem translate_eq_aff (a : ℂ) : (IGBlueprint.translate a : Sph → Sph) = MoT.Pf.S18_N4.aff 1 a one_ne_zero := by
  funext x
  show OnePoint.map (fun z : ℂ => z + a) x = OnePoint.map (fun z : ℂ => 1 * z + a) x
  simp only [one_mul]

/-- A curve which gives positive length to every time interval, and no length to its multiple points, is constant on no
interval. -/
theorem not_const_of_length {A : Curve} {ν : Measure ℝ} (hpos : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b))
    (hmul : ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0) (u v : ℝ) (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ 1) :
    ∃ t ∈ Icc u v, A.run t ≠ A.run u := by
  by_contra h
  push Not at h
  have hsub : Ioo u v ⊆ {a ∈ unitInterval | A.run a ∈ A.multiple} := by
    intro a ha
    refine ⟨⟨hu.trans ha.1.le, ha.2.le.trans hv⟩, ?_⟩
    show 1 < (A.times (A.run a)).encard
    refine Set.one_lt_encard_iff.2 ⟨u, v, ?_, ?_, huv.ne⟩
    · exact ⟨⟨hu, huv.le.trans hv⟩, (h a ⟨ha.1.le, ha.2.le⟩).symm⟩
    · exact ⟨⟨hu.trans huv.le, hv⟩, by rw [h v ⟨huv.le, le_rfl⟩, h a ⟨ha.1.le, ha.2.le⟩]⟩
  exact (hpos u v hu huv hv).ne' (measure_mono_null hsub hmul)

/-- The two properties for a curve from `z` move with the curve and the field by the translation by `p`. -/
theorem ray_move {γ : ℝ} {g : PlaneField} {A : Curve} {z p : ℂ} (hg : Good2 γ g A (pt z)) :
    IsCommonLength γ (shiftField γ p g) (A.map (IGBlueprint.translate p)) (wallLen γ (shiftField γ p g) (A.map (IGBlueprint.translate p))) ∧
      Edge γ (shiftField γ p g) (A.map (IGBlueprint.translate p)) := by
  obtain ⟨⟨⟨hst, hfin, -⟩, ⟨hcom, -, hpos, -, -⟩, hmul⟩, hedge⟩ := hg
  have hne : A.start ≠ A.finish := by
    rw [hst, hfin]
    exact OnePoint.coe_ne_infty z
  have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hfin⟩
  obtain ⟨e, He⟩ := MoT.S19BRB.exists_sim (A := A) (a := 1) (b := p) one_ne_zero
    (not_const_of_length hpos hmul)
  have h1 := He.common hpole hcom
  have haf : (MoT.S19BRB.af 1 p : Sph → Sph) = IGBlueprint.translate p := by
    have : MoT.S19BRB.fn 1 p = fun u => u + p := by
      funext u
      simp [MoT.S19BRB.fn]
    unfold MoT.S19BRB.af
    rw [this]
    rfl
  have hfld : chg γ ⊤ (MoT.S19BRB.fn (1 : ℂ)⁻¹ (MoT.S19BRB.ib 1 p)) g = shiftField γ p g := by
    have : MoT.S19BRB.fn (1 : ℂ)⁻¹ (MoT.S19BRB.ib 1 p) = fun u => u - p := by
      funext u
      simp [MoT.S19BRB.fn, MoT.S19BRB.ib, sub_eq_add_neg]
    rw [this]
    rfl
  rw [haf, hfld] at h1
  refine ⟨Classical.epsilon_spec (p := IsCommonLength γ (shiftField γ p g) (A.map (IGBlueprint.translate p))) ⟨_, h1⟩, ?_⟩
  have hback : chg γ ⊤ (fun u => 1 * u + p) (shiftField γ p g) = g := by
    have hsub : MoT.Conf (fun u : ℂ => u - p) ⊤ ⊤ :=
      ⟨(differentiable_id.sub_const p).differentiableOn, fun a _ b _ e => sub_left_injective e, fun _ _ => trivial⟩
    have hadd : MoT.Conf (fun u : ℂ => 1 * u + p) ⊤ ⊤ := MoT.Pf.S18_N4.conf_affine one_ne_zero p
    have hid : ((fun u : ℂ => u - p) ∘ fun u => 1 * u + p) = id := by
      funext u
      simp
    unfold shiftField
    rw [MoT.chg_comp γ hsub hadd, hid]
    exact MoT.chg_id γ g
  rw [translate_eq_aff p]
  refine edge_move one_ne_zero hne ?_ (hback.symm ▸ hedge)
  obtain ⟨e', -, e1, hrun⟩ := MoT.Pf.S18_N4.exists_time A hne (MoT.Pf.S18_N4.aff 1 p one_ne_zero)
  show (A.map (MoT.Pf.S18_N4.aff 1 p one_ne_zero)).run 1 = pole
  rw [← e1, hrun 1, show A.run 1 = pole from hfin, MoT.Pf.S18_N4.aff_pole]

/-- The cone field about a patch has a common length with the edge rule on every ray from a mark. -/
theorem ray_len (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (y : ℕ → ℂ) (w : ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y, ∀ᵐ h ∂coneField γ (4 - γ ^ 2),
      IsCommonLength γ (shiftField γ (patchCentre w) h) (Sfc.walk (γ ^ 2) c s i)
          (Sfc.wallLen γ (shiftField γ (patchCentre w) h) (Sfc.walk (γ ^ 2) c s i)) ∧
        MoT.Pf.S18_N4.Edge γ (shiftField γ (patchCentre w) h) (Sfc.walk (γ ^ 2) c s i) := by
  have : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  set p := patchCentre w with hp
  have hmark := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ p
  have hfix : ∀ z : ℂ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ᵐ g ∂coneField γ (4 - γ ^ 2), ∀ i,
      Good2 γ g ((MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through z))).map (IGBlueprint.translate z)) (pt z) := by
    intro z
    have h := (Measure.measurePreserving_swap (μ := Sfc.curveLaw γ)
      (ν := coneField γ (4 - γ ^ 2))).quasiMeasurePreserving.ae (MoT.Pf.S18_N4w.ae_mark_reroot γ hγ z)
    exact Measure.ae_ae_of_ae_prod h
  have hall : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ n, ∀ᵐ g ∂coneField γ (4 - γ ^ 2), ∀ i,
      Good2 γ g ((MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot (reroot c (c.through p))
        ((reroot c (c.through p)).through (y n - p)))).map (IGBlueprint.translate (y n - p))) (pt (y n - p)) :=
    ae_all_iff.2 fun n => ae_of_ae_map (p := fun c' => ∀ᵐ g ∂coneField γ (4 - γ ^ 2), ∀ i,
      Good2 γ g ((MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c' (c'.through (y n - p)))).map (IGBlueprint.translate (y n - p)))
        (pt (y n - p))) hmark.1 (hmark.2.symm ▸ hfix (y n - p))
  have hmd : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
  filter_upwards [hall, hmd] with c hc hm i s hs
  obtain ⟨n, rfl⟩ := hs
  have hn := MoT.Pf.S18_N5at.nice_of_md hm
  have hr : reroot (reroot c (c.through p)) ((reroot c (c.through p)).through (y n - p)) =
      reroot c (c.through (y n)) := by
    rw [hn.through_reroot, hn.at_through, sub_add_cancel, reroot_reroot, add_sub_cancel]
  have hw : Sfc.walk (γ ^ 2) c (c.through (y n)) i =
      (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through (y n)))).map (IGBlueprint.translate (y n)) := by
    have hcl : clocked volume (reroot c (c.through (y n))) = reroot c (c.through (y n)) :=
      MoT.S26TRA.clocked_of (σ := OrderIso.refl ℝ) (areaTime_reroot hn.area _) rfl rfl
    show (i.select (rootWalks (γ ^ 2) (clocked volume (reroot c (c.through (y n))))).1
      (rootWalks (γ ^ 2) (clocked volume (reroot c (c.through (y n))))).2).map (IGBlueprint.translate (c.η (c.through (y n)))) = _
    rw [hcl, hn.at_through]
    rfl
  filter_upwards [hc n] with g hg
  have hg' := hg i
  rw [hr] at hg'
  set X := MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through (y n)))
  have hcomp : ((IGBlueprint.translate p : Sph → Sph) ∘ (IGBlueprint.translate (y n - p) : Sph → Sph)) = IGBlueprint.translate (y n) := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe u =>
      show pt (u + (y n - p) + p) = pt (u + y n)
      rw [add_assoc, sub_add_cancel]
  have haff : (X.map (IGBlueprint.translate (y n - p))).map (IGBlueprint.translate p) = X.map (IGBlueprint.translate (y n)) := by
    rw [translate_eq_aff (y n - p), translate_eq_aff p, MoT.Pf.S19_N5arc.map_map, ← translate_eq_aff (y n - p),
      ← translate_eq_aff p, hcomp]
  have h := ray_move (p := p) hg'
  rw [haff, ← hw] at h
  exact h

end MoT.N23.Piece
