import MoT.Pf.S19_N19_U
import IGBlueprint.Lib.N28_4PolarRotate
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# 23.T10: a half does not see a rotation of the plane

If `r` lists the half of `(h, c)`, it lists the half of the pair rotated about `0`, with the same labels, fields and
fillings.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped unitInterval

namespace MoT.Pf.S23_T10

open IGBlueprint.Lib.N28_4.PolarPieces IGBlueprint.Lib.CurveRepMeasurable

theorem sdist_rot (α : ℝ) (x y : Sph) : sdist (rotHomeo α x) (rotHomeo α y) = sdist x y := by
  have hn : ‖cis α‖ = 1 := by simp [cis, Complex.norm_exp]
  have h1 : ∀ z w : ℂ, sdist (pt z) (pt w)
      = 2 * Real.arcsin (‖z - w‖ / (Real.sqrt (1 + ‖z‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2))) := fun _ _ => rfl
  have h2 : ∀ z : ℂ, sdist pole (pt z) = 2 * Real.arcsin (1 / Real.sqrt (1 + ‖z‖ ^ 2)) := fun _ => rfl
  have h3 : ∀ z : ℂ, sdist (pt z) pole = 2 * Real.arcsin (1 / Real.sqrt (1 + ‖z‖ ^ 2)) := fun _ => rfl
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => rfl
    | coe w =>
      change sdist pole (pt (cis α * w)) = sdist pole (pt w)
      rw [h2, h2, norm_mul, hn, one_mul]
  | coe z =>
    induction y using OnePoint.rec with
    | infty =>
      change sdist (pt (cis α * z)) pole = sdist (pt z) pole
      rw [h3, h3, norm_mul, hn, one_mul]
    | coe w =>
      change sdist (pt (cis α * z)) (pt (cis α * w)) = sdist (pt z) (pt w)
      rw [h1, h1, ← mul_sub, norm_mul, norm_mul, norm_mul, hn, one_mul, one_mul, one_mul]

/-- The rotated representative. -/
def rotRaw (α : ℝ) (q : RawCurve) : RawCurve := ⟨rotHomeo α ∘ q, (rotHomeo α).continuous.comp q.continuous⟩

theorem clock_rot (α : ℝ) (q : RawCurve) (t : unitInterval) : Curve.clock (rotRaw α q) t = Curve.clock q t := by
  unfold Curve.clock Curve.truncatedVariation rotRaw
  simp only [ContinuousMap.coe_mk, Function.comp_apply, sdist_rot]

theorem run_eq (c : Curve) (s : ℝ) : c.run s = c.rep (projIcc 0 1 zero_le_one s) := by
  unfold Curve.run
  split_ifs with h h0
  · rw [projIcc_of_mem zero_le_one h]
  · rw [projIcc_of_le_left zero_le_one h0.le]
    rfl
  · have h1 : 1 ≤ s := by
      by_contra h1
      exact h ⟨not_lt.1 h0, (not_le.1 h1).le⟩
    rw [projIcc_of_right_le zero_le_one h1]
    rfl

theorem continuous_run (c : Curve) : Continuous c.run := by
  rw [funext (run_eq c)]
  exact c.rep.continuous.comp continuous_projIcc

theorem ofFun_of_continuous {f : ℝ → Sph} (hf : Continuous fun u : I => f u) :
    Curve.ofFun f = Curve.ofRaw ⟨fun u : I => f u, hf⟩ :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

theorem map_rot (α : ℝ) (c : Curve) : c.map (rotHomeo α) = Curve.ofRaw (rotRaw α c.rep) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => by
    show rotHomeo α (c.rep u) = rotHomeo α (c.run u)
    rw [run_eq, projIcc_val]

theorem run_map_rot (α : ℝ) (c : Curve) (s : ℝ) : (c.map (rotHomeo α)).run s = rotHomeo α (c.run s) := by
  have hq : rotRaw α c.rep ∈ CS := by
    refine cs_iff.2 fun t => ?_
    rw [clock_rot, clock_rot]
    exact cs_iff.1 (rep_mem c) t
  have h : (c.map (rotHomeo α)).rep = rotRaw α c.rep := by
    rw [map_rot]
    exact injOn_ofRaw (rep_mem _) hq (IGBlueprint.Lib.N17_2Chart.ofRaw_rep _)
  rw [run_eq, run_eq, h]
  rfl

theorem map_rot_ofFun (α : ℝ) {f : ℝ → Sph} (hf : Continuous fun u : I => f u) :
    (Curve.ofFun f).map (rotHomeo α) = Curve.ofFun (rotHomeo α ∘ f) := by
  have hf' : Continuous fun u : I => (rotHomeo α ∘ f) u := (rotHomeo α).continuous.comp hf
  rw [ofFun_of_continuous hf, ofFun_of_continuous hf']
  refine IGBlueprint.Lib.N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => mem_univ _)
    (rotHomeo α).continuous.continuousOn

theorem inRegion_rot (α : ℝ) (A : Curve) (V : Region) :
    (A.map (rotHomeo α)).inRegion (rotHomeo α '' V) = A.inRegion V := by
  ext t
  simp only [Curve.inRegion, mem_ofPred_eq, run_map_rot, (rotHomeo α).injective.mem_set_image]

theorem firstIn_rot (α : ℝ) (A : Curve) (V : Region) :
    (A.map (rotHomeo α)).firstIn (rotHomeo α '' V) = A.firstIn V := by
  unfold Curve.firstIn
  rw [inRegion_rot]

theorem inBlock_rot (α : ℝ) (A : Curve) (V : Region) :
    (A.map (rotHomeo α)).inBlock (rotHomeo α '' V) = (A.inBlock V).map (rotHomeo α) := by
  unfold Curve.inBlock Curve.lastIn
  rw [firstIn_rot, inRegion_rot]
  unfold Curve.part
  rw [map_rot_ofFun α]
  · congr 1
    funext s
    exact run_map_rot α A _
  · exact (continuous_run A).comp (by fun_prop)

theorem conf_rot {a : ℂ} (ha : a ≠ 0) : Conf (fun z => a * z) (⊤ : Window) ⊤ :=
  ⟨(differentiable_id.const_mul a).differentiableOn, fun _ _ _ _ h => mul_left_cancel₀ ha h, fun _ _ => mem_univ _⟩

theorem isBlock_rot {γ α : ℝ} {h : PlaneField} {A : Curve} {V : Region} (hpole : pole ∉ V) {p : Dec hWin 1}
    (hp : IsBlock γ h A V p) :
    IsBlock γ (chg γ ⊤ (fun z => (cis α)⁻¹ * z) h) (A.map (rotHomeo α)) (rotHomeo α '' V) p := by
  obtain ⟨f, x, y, hf, h1, h2, h3, h4, h5⟩ := hp
  have ha : cis α ≠ 0 := by simp [cis]
  have hc : Conf (localCoord f) hWin ⊤ := by
    have := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole hf
    exact ⟨this.1, this.2.2.1, fun _ _ => mem_univ _⟩
  have hloc : localCoord (rotHomeo α ∘ f) = fun z => cis α * localCoord f z := by
    funext z
    exact value_rot α _
  have hc' : Conf (localCoord (rotHomeo α ∘ f)) hWin ⊤ := by
    rw [hloc]
    exact (conf_rot ha).comp hc
  refine ⟨rotHomeo α ∘ f, rotHomeo α x, rotHomeo α y, ?_, ?_, h2, h3, h4, ?_⟩
  · obtain ⟨⟨⟨hr, hrV, hb, hcont, hd⟩, hcl⟩, hx, hy⟩ := hf
    refine ⟨⟨⟨hr, ⟨(rotHomeo α).isOpenMap _ hrV.1, hrV.2.image _ (rotHomeo α).continuous.continuousOn⟩,
      (rotHomeo α).injective.injOn.bijOn_image.comp hb, (rotHomeo α).continuous.comp_continuousOn hcont,
      fun z hz hne => ?_⟩, (rotHomeo α).continuous.comp_continuousOn hcl⟩,
      congrArg (rotHomeo α) hx, congrArg (rotHomeo α) hy⟩
    rw [hloc]
    exact (hd z hz fun h0 => hne (by show rotHomeo α (f (pt z)) = pole; rw [h0, rotHomeo_pole])).const_mul _
  · rw [chg_comp γ (conf_rot (inv_ne_zero ha)) hc', h1]
    congr 1
    rw [hloc]
    funext z
    show localCoord f z = (cis α)⁻¹ * (cis α * localCoord f z)
    rw [inv_mul_cancel_left₀ ha]
  · rw [inBlock_rot, ← h5]
    exact (IGBlueprint.Lib.N17_2Chart.map_map (c := p.2 0) (K := closure half) (L := univ) isClosed_closure.isCompact
      isCompact_univ h4.le hf.1.2 (mapsTo_univ _ _) (rotHomeo α).continuous.continuousOn).symm

theorem halfImage_dilate (a : ℂ) (c : Contour) (t : ℝ) (e : Side) :
    halfImage (dilate a c) t e = (fun z => a * z) '' halfImage c t e := by
  have h : ∀ A : Set ℝ, (dilate a c).η '' A = (fun z => a * z) '' (c.η '' A) := fun A => by
    rw [image_image]
    rfl
  cases e
  · exact h (Iic t)
  · exact h (Ici t)

theorem window_rot {a : ℂ} (ha : a ≠ 0) (α : ℝ) (hα : cis α = a) (K : Set ℂ) :
    onSphere (win ((fun z => a * z) '' K)) = rotHomeo α '' onSphere (win K) := by
  have hi : interior ((fun z => a * z) '' K) = (fun z => a * z) '' interior K :=
    ((Homeomorph.mulLeft₀ a ha).image_interior K).symm
  unfold onSphere points win
  change pt '' interior ((fun z => a * z) '' K) = rotHomeo α '' (pt '' interior K)
  rw [hi, image_image, image_image]
  refine image_congr fun z _ => ?_
  rw [rotHomeo_pt, hα]

theorem isComp_rot (α : ℝ) {W U : Set Sph} (h : IsComp W U) : IsComp (rotHomeo α '' W) (rotHomeo α '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨rotHomeo α z, mem_image_of_mem _ hz, (rotHomeo α).image_connectedComponentIn hz⟩

theorem outward_rot (α : ℝ) {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) :
    outward (dilate (cis α) c) t e = (outward c t e).map (rotHomeo α) := by
  have h : outward c t e = Curve.ofFun (MoT.Pf.S19_N19_U.outFun c t e) := rfl
  rw [h, map_rot_ofFun α (MoT.Pf.S19_N19_U.continuous_outFun hc t e)]
  unfold outward
  congr 1
  funext u
  show _ = rotHomeo α (MoT.Pf.S19_N19_U.outFun c t e u)
  unfold MoT.Pf.S19_N19_U.outFun
  split_ifs
  · rfl
  · rfl

/-- **A half does not see a rotation.** -/
theorem isHalf_rot {γ : ℝ} (α : ℝ) {h : PlaneField} {c : Contour} (hc : c.proper) {t : ℝ} {e : Side}
    {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c t e r) :
    IsHalf γ (chg γ ⊤ (fun z => (cis α)⁻¹ * z) h) (dilate (cis α) c) t e r := by
  have ha : cis α ≠ 0 := by simp [cis]
  obtain ⟨V, hV, hu⟩ := hr
  have hW : onSphere (win (halfImage (dilate (cis α) c) t e))
      = rotHomeo α '' onSphere (win (halfImage c t e)) := by
    rw [halfImage_dilate, window_rot ha α rfl]
  have hpole : ∀ U, IsComp (onSphere (win (halfImage c t e))) U → pole ∉ U := by
    rintro U ⟨z, -, rfl⟩ hp
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hp
    exact OnePoint.coe_ne_infty w hw
  unfold IsHalf
  rw [outward_rot α hc, hW]
  refine ⟨fun n => rotHomeo α '' V n, fun n l p hn => ?_, fun U hU => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hV n l p hn
    exact ⟨isComp_rot α h1, h2.trans (firstIn_rot α _ _).symm, isBlock_rot (hpole _ h1) h3⟩
  · obtain ⟨z, hz, rfl⟩ := hU
    obtain ⟨w, hw, rfl⟩ := hz
    rw [← (rotHomeo α).image_connectedComponentIn hw]
    obtain ⟨n, ⟨hn, hVn⟩, huniq⟩ := hu _ ⟨w, hw, rfl⟩
    refine ⟨n, ⟨hn, by beta_reduce; rw [hVn]⟩, fun m hm => huniq m ⟨hm.1, ?_⟩⟩
    exact (rotHomeo α).injective.image_injective hm.2

end MoT.Pf.S23_T10
