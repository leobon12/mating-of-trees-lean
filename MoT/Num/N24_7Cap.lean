import MoT.Num.N24_7Def
import IGBlueprint.Lib.N11_4TfeArc
import IGBlueprint.Lib.N46_1Band

/-!
# 24.7: the cap cut off by a flank and a crosscut

The closed curve is the arc `p [w, v] ∪ θ [t, r]` in the half-plane with the interval below it (`IGBlueprint.Lib.N11_4Tfe.Cut`).
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology IGBlueprint IGBlueprint.Lib
open InteractingSLE.WangWu InteractingSLE.Foundations.ThetaCurve LQGMetric.JordanMap
open N11_4Tfe (Cut loop Bel mem_seg)

namespace MoT.Num.N24_7

/-- A piece of a path as an arc, in either direction. -/
theorem isArc_piece {f : ℝ → ℂ} {a b : ℝ} (hab : a ≠ b) (hc : ContinuousOn f (uIcc a b)) (hi : InjOn f (uIcc a b)) :
    IsArcFrom (fun s => f ((b - a) * s + a)) (f a) (f b) ∧ arc (fun s => f ((b - a) * s + a)) = f '' uIcc a b := by
  have hm : (fun s => (b - a) * s + a) '' Icc 0 1 = uIcc a b := by
    rcases lt_or_gt_of_ne hab with h | h
    · rw [image_affine_Icc' (sub_pos.2 h), uIcc_of_le h.le]; simp
    · have : (fun s : ℝ => (b - a) * s + a) = (fun s => (a - b) * s + b) ∘ fun s => 1 - s := by funext s; simp; ring
      rw [this, image_comp, image_const_sub_Icc, image_affine_Icc' (sub_pos.2 h), uIcc_of_ge h.le]; simp
  have hM : MapsTo (fun s => (b - a) * s + a) (Icc 0 1) (uIcc a b) := fun s hs => hm ▸ mem_image_of_mem _ hs
  refine ⟨⟨hc.comp (by fun_prop) hM, fun s hs t ht h => ?_, by simp, by simp⟩, ?_⟩
  · exact mul_left_cancel₀ (sub_ne_zero.2 hab.symm) (add_right_cancel (hi (hM hs) (hM ht) h))
  · rw [← hm, image_image]

/-- **The closed curve of a cap.** -/
theorem exists_cut {p θ : ℝ → ℂ} {w v t r ζ : ℝ} (hw : w < v) (pc : ContinuousOn p (Icc w v)) (pi : InjOn p (Icc w v)) (pp : ∀ a ∈ Ico w v, 0 < (p a).im)
    (p0 : (p v).im = 0) (tr : t < r) (θc : ContinuousOn θ (Icc t r)) (θi : InjOn θ (Icc t r)) (θr : θ r = ζ) (θt : θ t = p w)
    (θp : ∀ a ∈ Ico t r, 0 < (θ a).im) (hz : (p v).re < ζ) (meet : ∀ a ∈ Icc t r, θ a ∈ p '' Icc w v → a = t) :
    ∃ U, Cut U (p v).re ζ ∧ arc U = p '' Icc w v ∪ θ '' Icc t r := by
  have hu : uIcc v w = Icc w v := uIcc_of_ge hw.le
  have hu' : uIcc t r = Icc t r := uIcc_of_le tr.le
  obtain ⟨a1, a2⟩ := isArc_piece (f := p) hw.ne' (by rwa [hu]) (by rwa [hu])
  obtain ⟨b1, b2⟩ := isArc_piece (f := θ) tr.ne (by rwa [hu']) (by rwa [hu'])
  rw [θt, θr] at b1
  rw [hu] at a2; rw [hu'] at b2
  have a1' : IsArcFrom (fun s => p ((w - v) * s + v)) ((p v).re : ℝ) (p w) := by
    have : (((p v).re : ℝ) : ℂ) = p v := Complex.ext rfl (by rw [Complex.ofReal_im, p0])
    rwa [this]
  have hmeet : arc (fun s => p ((w - v) * s + v)) ∩ arc (fun s => θ ((r - t) * s + t)) ⊆ {p w} := by
    rw [a2, b2]
    rintro _ ⟨h1, ⟨a, ha, rfl⟩⟩
    rw [meet a ha h1, θt]; rfl
  have e := InteractingSLE.Sec7.arc_arcJoin a1' b1
  refine ⟨_, ⟨InteractingSLE.Sec7.isArcFrom_arcJoin a1' b1 hmeet, fun s hs => ?_, hz⟩, by rw [e, a2, b2]⟩
  have J := InteractingSLE.Sec7.isArcFrom_arcJoin a1' b1 hmeet
  have hm : InteractingSLE.Sec6.arcJoin (fun s => p ((w - v) * s + v)) (fun s => θ ((r - t) * s + t)) s ∈ p '' Icc w v ∪ θ '' Icc t r := by
    rw [← a2, ← b2, ← e]; exact mem_image_of_mem _ (Ioo_subset_Icc_self hs)
  rcases hm with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
  · rw [← h]
    refine pp a ⟨ha.1, lt_of_le_of_ne ha.2 fun k => ?_⟩
    rw [k, ← Complex.re_add_im (p v), p0, Complex.ofReal_zero, zero_mul, add_zero, ← J.2.2.1] at h
    exact hs.1.ne (J.2.1 ⟨le_rfl, zero_le_one⟩ (Ioo_subset_Icc_self hs) h)
  · rw [← h]
    refine θp a ⟨ha.1, lt_of_le_of_ne ha.2 fun k => ?_⟩
    rw [k, θr, ← J.2.2.2] at h
    exact hs.2.ne' (J.2.1 ⟨zero_le_one, le_rfl⟩ (Ioo_subset_Icc_self hs) h)

/-- The inside of a Jordan curve is in each closed ball which has the curve. -/
theorem jordanIn_ball {J : Set ℂ} {x : ℂ} {R : ℝ} (hJ : J ⊆ Metric.closedBall x R) : jordanIn J ⊆ Metric.closedBall x R := by
  intro z hz
  by_contra hn
  have hR : R < ‖z - x‖ := by rw [← dist_eq_norm]; exact not_le.1 hn
  rcases lt_or_ge R 0 with h0 | h0
  · refine disjoint_left.1 (disjoint_jordanIn_jordanOut J) hz (subset_jordanOut_of_not_isBounded isPreconnected_univ (fun y _ hy => ?_) (NormedSpace.unbounded_univ ℝ ℂ) (mem_univ z))
    have := hJ hy; rw [Metric.closedBall_eq_empty.2 h0] at this; exact this
  have hp := h0.trans_lt hR
  let S : Set ℂ := (fun t : ℝ => x + (t : ℂ) * (z - x)) '' Ici 1
  have hS : IsPreconnected S := isPreconnected_Ici.image _ (by fun_prop)
  have nS : ∀ t : ℝ, 1 ≤ t → ‖x + (t : ℂ) * (z - x) - x‖ = t * ‖z - x‖ := fun t ht => by
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  refine disjoint_left.1 (disjoint_jordanIn_jordanOut J) hz (subset_jordanOut_of_not_isBounded hS ?_ (fun hb => ?_) ⟨1, mem_Ici.2 le_rfl, by simp⟩)
  · rintro _ ⟨t, ht, rfl⟩ h
    have := hJ h
    rw [Metric.mem_closedBall, dist_eq_norm, nS t ht] at this
    nlinarith [mem_Ici.1 ht]
  · obtain ⟨M, hM⟩ := hb.subset_closedBall x
    have ht : (1 : ℝ) ≤ max 1 ((M + 1) / ‖z - x‖) := le_max_left _ _
    have := hM ⟨_, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, nS _ ht] at this
    have h2 := mul_le_mul_of_nonneg_right (le_max_right 1 ((M + 1) / ‖z - x‖)) hp.le
    rw [div_mul_cancel₀ _ hp.ne'] at h2
    linarith

section
variable {U : ℝ → ℂ} {y₀ y₁ : ℝ} (C : Cut U y₀ y₁)
include C

theorem sep' {Y : Set ℂ} (hY : IsPreconnected Y) (hh : ∀ z ∈ Y, 0 ≤ z.im) (ho : Disjoint Y (arc U)) (hm : (Y ∩ Bel U y₀ y₁).Nonempty) : Y ⊆ Bel U y₀ y₁ := by
  have h := C.sep (Y := pt '' Y) (hY.image _ OnePoint.continuous_coe.continuousOn) (by rintro _ ⟨z, hz, rfl⟩; exact N1_1.pt_mem_cl (hh z hz))
    ((disjoint_image_iff OnePoint.coe_injective).2 ho) (by obtain ⟨z, h1, h2⟩ := hm; exact ⟨_, ⟨z, h1, rfl⟩, ⟨z, h2, rfl⟩⟩)
  intro z hz
  obtain ⟨z', h', e⟩ := h ⟨z, hz, rfl⟩
  exact OnePoint.coe_injective e ▸ h'

theorem loop_eq : loop U y₀ y₁ = arc U ∪ (fun x : ℝ => (x : ℂ)) '' Icc y₀ y₁ := by
  rw [loop]; congr 1; ext z
  rw [mem_seg C.lt]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨z.re, h2, Complex.ext rfl (by rw [Complex.ofReal_im, h1])⟩
  · rintro ⟨a, ha, rfl⟩; exact ⟨Complex.ofReal_im _, by rwa [Complex.ofReal_re]⟩

theorem disk : JordanDisk (pt '' jordanIn (loop U y₀ y₁)) :=
  N46_1.jordanDisk_pt (isOpen_jordanIn C.jordan) ⟨(JordanSides C.jordan).2.2.2.1, isPreconnected_jordanIn C.jordan⟩ (isBounded_jordanIn C.jordan)
    (by rw [frontier_jordanIn C.jordan]; exact C.jordan)

end

end MoT.Num.N24_7
