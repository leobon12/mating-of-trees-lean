import MoT.S26TRAC
import MoT.S19BRBA

/-!
# 19.N19.7, part C: the walks of the moved curves (deterministic)

`walk_rt`, `walk_neg`, `walk_dil`, `walk_reroot`: the walks after a change of clock, a reversal (colours exchanged), a fixed similarity, a re-rooting.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRB

open MoT.Sfc IGBlueprint.Lib MoT.S26TRA MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b

/-! ### Changes of clock -/

theorem clocked_rt {X : Contour} (hX : Clockable X) (σ : ℝ ≃o ℝ) (h0 : σ 0 = 0) : clocked volume (retime X σ) = clocked volume X := by
  obtain ⟨a, ρ, ha, hρ, rfl⟩ := hX
  rw [clocked_of ha hρ rfl]
  exact clocked_of (σ := σ.trans ρ) ha (by show ρ (σ 0) = 0; rw [h0, hρ]) rfl

theorem walk_rt (k : ℝ) {c : Contour} (σ : ℝ ≃o ℝ) (t : ℝ) (h : Clockable (reroot c (σ t))) (i : Side) :
    walk k (retime c σ) t i = walk k c (σ t) i := by
  obtain ⟨σ', h0, h1⟩ := reroot_retime c σ t
  unfold walk
  rw [h1, clocked_rt h σ' h0]
  rfl

theorem areaTime_neg {a : Contour} (ha : a.areaTime) : (retime a fun t => -t).areaTime := by
  intro s t hst
  have e : (retime a fun t => -t).interval s t = a.interval (-t) (-s) := by
    show (a.η ∘ fun t => -t) '' Icc s t = a.η '' Icc (-t) (-s)
    rw [image_comp]; congr 1
    exact image_neg_Icc s t
  rw [e, ha _ _ (neg_le_neg hst)]
  congr 1; ring

/-- What is used of the reversal at the root. -/
def Rev (k : ℝ) (c : Contour) : Prop := rootWalks k (retime c fun t => -t) = ((rootWalks k c).2, (rootWalks k c).1)

theorem walk_neg {k : ℝ} {c : Contour} {t : ℝ} (h : Clockable (reroot c (-t))) (hr : Rev k (clocked volume (reroot c (-t)))) (i : Side) :
    walk k (retime c fun t => -t) t i = walk k c (-t) i.opp := by
  obtain ⟨A, σ, hA, hσ, eA⟩ := h
  have e0 : clocked volume (reroot c (-t)) = A := clocked_of hA hσ eA
  let σ' : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (fun t => -σ (-t)) (fun a b hab => neg_lt_neg (σ.strictMono (neg_lt_neg hab)))
    fun t => ⟨-σ.symm (-t), by simp⟩
  have hσ' : ∀ t, σ' t = -σ (-t) := fun _ => rfl
  have e1 : reroot (retime c fun t => -t) t = retime (retime A fun t => -t) σ' := by
    refine congrArg Contour.mk (funext fun u => ?_)
    have h1 := congrFun (congrArg Contour.η eA) (-u)
    have h1 : c.η (-t + -u) - c.η (-t) = A.η (σ (-u)) := h1
    show c.η (-(t + u)) - c.η (-t) = A.η (-σ' u)
    rw [neg_add, h1, hσ', neg_neg]
  have e2 : clocked volume (reroot (retime c fun t => -t) t) = retime A fun t => -t :=
    clocked_of (areaTime_neg hA) (by rw [hσ', neg_zero, hσ, neg_zero]) e1
  rw [e0] at hr
  unfold walk
  dsimp only
  rw [e2, e0, hr]
  cases i <;> rfl

/-- What is used of the similarity by `m` at the root. -/
def Dil (k : ℝ) (m : ℂ) (c : Contour) : Prop :=
  c ∈ Md ∧ rootWalks k (clocked volume (dilate m c)) = ((rootWalks k c).1.map (dl m), (rootWalks k c).2.map (dl m))

theorem dl_af (m : ℂ) : dl m = af m 0 := by
  show atInfinity _ = atInfinity _
  congr 1; funext z; exact (add_zero _).symm

theorem tr_af (w : ℂ) : IGBlueprint.translate w = af 1 w := by
  show atInfinity _ = atInfinity _
  congr 1; funext z; exact congrArg (· + w) (one_mul z).symm

theorem clockable_dilate {A : Contour} (hA : A ∈ Md) {m : ℂ} (hm : m ≠ 0) : Clockable (dilate m A) := by
  have hn : 0 < ‖m‖ ^ 2 := by positivity
  have h1 := MoT.Pf.S23_P1.areaTime_moved (area_of_md hA) (a := m⁻¹) (inv_ne_zero hm) (l := (‖m‖ ^ 2)⁻¹) (z₀ := 0) (t₀ := 0)
    (by rw [norm_inv, inv_pow]) hA.1.2.1
  refine ⟨_, OrderIso.mulLeft₀ (‖m‖ ^ 2) hn, h1, mul_zero _, ?_⟩
  refine congrArg Contour.mk (funext fun t => ?_)
  show m * A.η t = (m⁻¹)⁻¹ * (A.η (0 + (‖m‖ ^ 2)⁻¹ * (‖m‖ ^ 2 * t)) - A.η 0)
  rw [inv_inv, inv_mul_cancel_left₀ hn.ne', zero_add, hA.1.2.1, sub_zero]

theorem walk_dil {k : ℝ} {c : Contour} {t : ℝ} {m : ℂ} (hm : m ≠ 0) (h : Clockable (reroot c t))
    (hd : Dil k m (clocked volume (reroot c t))) (i : Side) : walk k (dilate m c) t i = (walk k c t i).map (af m 0) := by
  obtain ⟨A, σ, hA, hσ, eA⟩ := h
  have e0 : clocked volume (reroot c t) = A := clocked_of hA hσ eA
  rw [e0] at hd
  have e1 : reroot (dilate m c) t = retime (dilate m A) σ := by
    have : reroot (dilate m c) t = dilate m (reroot c t) := congrArg Contour.mk (funext fun u => (mul_sub _ _ _).symm)
    rw [this, eA]; rfl
  unfold walk
  dsimp only
  rw [e1, clocked_rt (clockable_dilate hd.1 hm) σ hσ, e0, hd.2]
  have e2 : ∀ X : Curve, (X.map (dl m)).map (IGBlueprint.translate (m * c.η t)) = (X.map (IGBlueprint.translate (c.η t))).map (af m 0) := fun X => by
    rw [dl_af, tr_af, tr_af, map_af one_ne_zero hm, map_af hm one_ne_zero]
    congr 2 <;> ring
  cases i
  · exact e2 _
  · exact e2 _

/-- The walks of the re-rooted curve are the translated walks. -/
theorem walk_reroot (k : ℝ) (c : Contour) (a t : ℝ) (i : Side) : walk k c (a + t) i = (walk k (reroot c a) t i).map (af 1 (c.η a)) := by
  unfold walk
  dsimp only
  rw [reroot_reroot, tr_af, tr_af, map_af one_ne_zero one_ne_zero]
  congr 2
  · ring
  · show c.η (a + t) = 1 * (c.η (a + t) - c.η a) + c.η a
    ring

end MoT.S19BRB
