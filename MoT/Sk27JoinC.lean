import MoT.S27F6
import MoT.Pf.S27_F7

/-!
# Section 27, the join, part C: Lemmas 27.1 and 27.2, and the short pieces of `Sec27G`

* `join27_1`, `join27_2`: the two lemmas without the two clauses which no later number uses: "geodesic" (27.F9) and "the least closed relation"
  (27.F10). See, rows 27.1 and 27.2.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk27

open MoT.For MoT.Lev

/-! ## Lemmas 27.1 and 27.2 -/

section Stable

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **Lemma 27.1** without the geodesics. -/
theorem join27_1 (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P, IsLooptreeCore (path X ω) :=
  (S27F4.ae_isGoodPath hp one_pos hX).mono fun _ h => S27F6.isGoodPath_core h

/-- The contour relation on `[0,∞]` is closed: the contour is continuous and proper. -/
theorem contourRel_closed {x : ℝ≥0 → ℝ} (h : IsLooptreeCore x) :
    IsClosed {q : OnePoint ℝ≥0 × OnePoint ℝ≥0 | contourRel x q.1 q.2} := by
  have := h.proper
  have hc : Continuous (OnePoint.map (contour x)) := OnePoint.continuous_map h.contour_cont (by
    simpa only [coclosedCompact_eq_cocompact] using h.contour_proper)
  exact isClosed_eq (hc.comp continuous_fst) (hc.comp continuous_snd)

/-- **Lemma 27.2** without "the least closed relation": the contour relation is closed; each pair `(r, τ_r(0))` is a class of size two; almost every
point of a circle has just one contour time. -/
theorem join27_2 (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) : ∀ᵐ ω ∂P,
    IsClosed {q : OnePoint ℝ≥0 × OnePoint ℝ≥0 | contourRel (path X ω) q.1 q.2} ∧
    (∀ r ∈ jumps (path X ω), r ≠ circleTime (path X ω) r 0 ∧
      {t | contourRel (path X ω) r t} = {(r : OnePoint ℝ≥0), (circleTime (path X ω) r 0 : OnePoint ℝ≥0)}) ∧
    ∀ r ∈ jumps (path X ω), ∀ᵐ h ∂(volume : Measure ℝ).restrict (Icc 0 (jump (path X ω) r)),
      ∀ t, contour (path X ω) t = circlePt (path X ω) r h → t = circleTime (path X ω) r h := by
  filter_upwards [join27_1 hp hX, Pf.S27_F7.f7_roots hp hX, Pf.S27_F7.f7_circle_points hp hX] with ω h1 h2 h3
  refine ⟨contourRel_closed h1, fun r hr => ⟨(h2 r hr).1, ?_⟩, fun r hr => (h3 r hr).mono fun h h4 => h4.1⟩
  have key : ∀ t : ℝ≥0, contour (path X ω) r = contour (path X ω) t ↔ t = r ∨ t = circleTime (path X ω) r 0 := fun t => by
    have := Set.ext_iff.1 (h2 r hr).2 t
    exact eq_comm.trans this
  ext t
  induction t using OnePoint.rec with
  | infty =>
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, OnePoint.infty_ne_coe, or_self, iff_false]
    intro h
    exact OnePoint.coe_ne_infty _ (show OnePoint.map (contour (path X ω)) (r : OnePoint ℝ≥0) = OnePoint.map (contour (path X ω)) OnePoint.infty from h)
  | coe t =>
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe]
    refine Iff.trans ⟨fun h => ?_, fun h => ?_⟩ (key t)
    · exact OnePoint.coe_injective (show OnePoint.map (contour (path X ω)) (r : OnePoint ℝ≥0) = OnePoint.map (contour (path X ω)) (t : OnePoint ℝ≥0) from h)
    · exact congrArg (fun y : Looptree (path X ω) => (y : OnePoint (Looptree (path X ω)))) h

end Stable

/-- **Lemma 27.2**, prescribed times. -/
theorem join27_2_time : ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) (ht : 0 < t),
    ∀ᵐ ω ∂P, ∀ s, contour (path X ω) s = contour (path X ω) t → s = t := fun hp hX t ht =>
  (Pf.S27_F7.f7_fixed_time hp hX t ht).mono fun _ h => h.1

/-! ## The short pieces of `Sec27G` -/

variable {γ : ℝ} {s : Side}

/-- 27.G2, the circle in the contour. -/
theorem g2_circle : ∀ {γ : ℝ} {s : Side} (F : Forest γ s) (hF : F.Good) (v : ℝ≥0) (hv : v ∈ Lev.jumps F.path) (u : ℝ)
    (hu : u ∈ Icc 0 (Lev.jump F.path v)),
    contourPt γ bare F (Lev.circleTime F.path v u) = diskPt γ bare F v (F.onCircle v u) := by
  intro γ s F hF v hv u hu
  obtain ⟨h1, h2, h3, h4⟩ := Pf.S27_F5.f5_at_circleTime hF.1 hv hu
  rw [S27F6.diskPt_eq, S27F6.contourPt_eq, S27F6.pos_ext]
  refine ⟨h2, fun r => ?_⟩
  by_cases h : r = v
  · subst h
    rw [Function.update_self]
    show F.onCircle r _ = _
    rw [h1]
  · rw [Function.update_of_ne h]
    show F.onCircle r _ = F.onCircle r _
    by_cases hr : r ∈ jumps F.path
    · rcases lt_or_gt_of_ne h with h5 | h5
      · rw [h3 r hr h5]
      · rw [h4 r hr h5]
        have : height F.path r v = 0 := by unfold height; rw [ite_eq_left h5]
        rw [this]
    · unfold Forest.onCircle; rw [ite_eq_right hr, ite_eq_right hr]

/-- 27.G2, the chord. -/
theorem g2_chord : ∀ {γ : ℝ} (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos)
    (h : Welding γ m F φ) (t : ℝ≥0),
    φ .left (contourPt γ bare (F .left) t) = φ .right (contourPt γ bare (F .right) t) := by
  intro γ m F φ h t
  have hm : ∀ s, contourPt γ bare (F s) t ∈ filled (F s) := fun s =>
    Or.inr (Or.inl (Or.inr ⟨s, F s, t, by simp [only], rfl⟩))
  exact (h.fibres (.left, _) (.right, _) (hm .left) (hm .right)).2 (.rel _ _ ⟨t, rfl, rfl⟩)

theorem onCircle_mem (F : Forest γ s) (v : ℝ≥0) (u : ℝ) : F.onCircle v u ∈ closure (pt '' {z : ℂ | 0 < z.im}) := by
  unfold Forest.onCircle bdryPt
  split_ifs
  · exact S27F6.line_mem_closure (Or.inr ⟨_, rfl⟩)
  · exact S27F6.line_mem_closure (Or.inl rfl)
  · exact S27F6.line_mem_closure (Or.inl rfl)

/-- 27.G2, the closed disks. -/
theorem g2_closed : ∀ {γ : ℝ} (m : RawChain (Dec hWin 1)) (F : (s : Side) → Forest γ s) (φ : Side → Pos → Pos)
    (hF : ∀ s, (F s).Good) (h : Welding γ m F φ) (s : Side) (v : ℝ≥0) (hv : v ∈ Lev.jumps (F s).path),
    ∃ i l h c, m i = Option.some (l, h, c) ∧ ∃ (U : Region) (G : SphereMap),
      IsComp (half \ (c 0).trace) U ∧ Extended G half U ∧ ((F s).disk v).rep = chg γ hWin (localCoord G) h ∧
        (∀ z ∈ H, φ s (diskPt γ bare (F s) v (pt z)) = beadPt (forget m) i (G (pt z))) ∧
        ∀ u ∈ Icc 0 (Lev.jump (F s).path v),
          φ s (contourPt γ bare (F s) (Lev.circleTime (F s).path v u)) = beadPt (forget m) i (G ((F s).onCircle v u)) := by
  intro γ m F φ hF h s v hv
  obtain ⟨i, l, g, c, h1, U, G, h2, h3, h4, h5⟩ := h.disks s v hv
  refine ⟨i, l, g, c, h1, U, G, h2, h3, h4, h5, fun u hu => ?_⟩
  rw [g2_circle (F s) (hF s) v hv u hu]
  have hf : ∀ z : ℂ, 0 < z.im → diskPt γ bare (F s) v (pt z) ∈ filled (F s) := fun z hz =>
    Or.inr (Or.inr ⟨s, F s, v, z, by simp [only], hv, hz, rfl⟩)
  have hw : diskPt γ bare (F s) v ((F s).onCircle v u) ∈ filled (F s) := by
    rw [← g2_circle (F s) (hF s) v hv u hu]
    exact Or.inr (Or.inl (Or.inr ⟨s, F s, _, by simp [only], rfl⟩))
  have hcl := onCircle_mem (F s) v u
  set w := (F s).onCircle v u
  have hne : (𝓝[pt '' {z : ℂ | 0 < z.im}] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have t1 : Tendsto (fun y => φ s (diskPt γ bare (F s) v y)) (𝓝[pt '' {z : ℂ | 0 < z.im}] w) (𝓝 (φ s (diskPt γ bare (F s) v w))) := by
    refine ((h.cont s) _ hw).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((S27F6.diskPt_cont (F s) v).tendsto w).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y ⟨z, hz, e⟩
      rw [← e]; exact hf z hz
  have hb : Continuous (beadPt (forget m) i) := by
    refine continuous_const.prodMk ((continuous_pi fun j => ?_).prodMk continuous_const)
    split_ifs
    · exact continuous_id
    · exact continuous_const
    · exact continuous_const
  have t2 : Tendsto (fun y => beadPt (forget m) i (G y)) (𝓝[pt '' {z : ℂ | 0 < z.im}] w) (𝓝 (beadPt (forget m) i (G w))) :=
    (hb.tendsto _).comp ((h3.2 w hcl).mono subset_closure)
  refine tendsto_nhds_unique_of_eventuallyEq t1 t2 ?_
  filter_upwards [self_mem_nhdsWithin] with y ⟨z, hz, e⟩
  rw [← e]; exact h5 z hz

end MoT.Sk27
