import MoT.Num.N23_6_rays
import MoT.SfcConeDef
import MoT.Pf.S17_N17_2
import IGBlueprint.Lib.N28_4Tail
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N36_3CutMatch

/-! # 23.6: the two properties of the frontier rays at the marked times

`ray_marks`: from the two properties of the rays at time `0`, by the invariance of the law when the curve is re-rooted at
the time it passes through a given point. The walk of a time is the translate of the walk of time `0` of the re-rooted
curve, and both properties are kept by a translation. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc

namespace MoT.N23.Marks

open MoT.N23.Rays

/-- A change of time of `[0,1]` as a change of time of the line. -/
theorem exists_line (φ : unitInterval ≃o unitInterval) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ψ 1 = 1 ∧ ∀ t : unitInterval, ψ t = (φ t : ℝ) := by
  set f : ℝ → ℝ := fun t => if h : t ∈ unitInterval then (φ ⟨t, h⟩ : ℝ) else t with hf
  have hin : ∀ t (h : t ∈ unitInterval), f t = φ ⟨t, h⟩ := fun t h => dite_eq_left h
  have hout : ∀ t, t ∉ unitInterval → f t = t := fun t h => dite_eq_right h
  have hmono : StrictMono f := by
    intro a b hab
    by_cases ha : a ∈ unitInterval <;> by_cases hb : b ∈ unitInterval
    · rw [hin a ha, hin b hb]
      exact φ.strictMono (show (⟨a, ha⟩ : unitInterval) < ⟨b, hb⟩ from hab)
    · rw [hin a ha, hout b hb]
      have h1 : 1 < b := not_le.1 fun h => hb ⟨ha.1.trans hab.le, h⟩
      exact (φ ⟨a, ha⟩).2.2.trans_lt h1
    · rw [hout a ha, hin b hb]
      have h0 : a < 0 := not_le.1 fun h => ha ⟨h, hab.le.trans hb.2⟩
      exact h0.trans_le (φ ⟨b, hb⟩).2.1
    · rwa [hout a ha, hout b hb]
  have hsurj : Function.Surjective f := by
    intro w
    by_cases hw : w ∈ unitInterval
    · refine ⟨φ.symm ⟨w, hw⟩, ?_⟩
      rw [hin _ (φ.symm ⟨w, hw⟩).2, Subtype.coe_eta, φ.apply_symm_apply]
    · exact ⟨w, hout w hw⟩
  refine ⟨hmono.orderIsoOfSurjective f hsurj, ?_, ?_, fun t => hin t t.2⟩
  · change f 0 = 0
    have h : (0 : ℝ) ∈ unitInterval := unitInterval.zero_mem
    have e : (⟨0, h⟩ : unitInterval) = ⊥ := rfl
    rw [hin 0 h, e, φ.map_bot]
    rfl
  · change f 1 = 1
    have h : (1 : ℝ) ∈ unitInterval := unitInterval.one_mem
    have e : (⟨1, h⟩ : unitInterval) = ⊤ := rfl
    rw [hin 1 h, e, φ.map_top]
    rfl

/-- A translate of a curve which is not constant, in the canonical clocks. -/
theorem run_translate {A : Curve} (hA : A.Nontrivial) (z : ℂ) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ψ 1 = 1 ∧
      ∀ u ∈ Icc (0 : ℝ) 1, (A.map (IGBlueprint.translate z)).run u = IGBlueprint.translate z (A.run (ψ u)) := by
  have hf : Continuous (IGBlueprint.translate z) := IGBlueprint.Lib.N30_2Trace.continuous_translate z
  set F : ℝ → Sph := IGBlueprint.translate z ∘ A.run with hF
  have hFc : ContinuousOn F unitInterval := hf.comp_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run A)
  have hnp : ∀ x y : unitInterval, x < y → ¬ ∀ w ∈ Icc x y, F w = F x := by
    intro x y hxy hc
    refine IGBlueprint.Lib.N36_3.run_noPause hA x y x.2.1 hxy y.2.2 fun w hw => ?_
    have hwI : w ∈ unitInterval := ⟨x.2.1.trans hw.1, hw.2.trans y.2.2⟩
    exact Option.map_injective (add_left_injective z) (hc ⟨w, hwI⟩ hw)
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N28_4.run_param_of_noPause hFc hnp
  obtain ⟨ψ, h0, h1, hψ⟩ := exists_line φ
  refine ⟨ψ, h0, h1, fun u hu => ?_⟩
  change (Curve.ofFun F).run u = F (ψ u)
  rw [hψ ⟨u, hu⟩]
  exact hφ ⟨u, hu⟩

/-- The covering by conformal pieces is kept by a translation. -/
theorem covered_translate {S : Set Curve} {A : Curve} (hA : Covered S A) (z : ℂ) :
    Covered S (A.map (IGBlueprint.translate z)) := by
  obtain ⟨C, a, b, σ, U, f, hcov, h⟩ := hA
  have hnt : A.Nontrivial := by
    obtain ⟨k, -⟩ := hcov (1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨-, ha, hab, hb, -, -, -, -, hf, -, hinj, hrun, hA⟩ := h k
    refine ⟨A.run (a k), mem_image_of_mem _ ⟨ha.le, (hab.trans hb).le⟩, A.run (b k),
      mem_image_of_mem _ ⟨(ha.trans hab).le, hb.le⟩, fun he => ?_⟩
    have hσ : σ k (a k) < σ k (b k) := (σ k).strictMono hab
    have hl := left_mem_Icc.2 hσ.le
    have hr := right_mem_Icc.2 hσ.le
    rw [hA _ (left_mem_Icc.2 hab.le), hA _ (right_mem_Icc.2 hab.le)] at he
    exact hσ.ne (hinj hl hr (hf (hrun _ hl).2 (hrun _ hr).2 (OnePoint.coe_injective he)))
  obtain ⟨ψ, h0, h1, hrunψ⟩ := run_translate hnt z
  have hpos : ∀ t, 0 < t → 0 < ψ.symm t := fun t ht => ψ.lt_symm_apply.2 (by rwa [h0])
  have hlt : ∀ t, t < 1 → ψ.symm t < 1 := fun t ht => ψ.symm_apply_lt.2 (by rwa [h1])
  refine ⟨C, fun k => ψ.symm (a k), fun k => ψ.symm (b k), fun k => ψ.trans (σ k), U, fun k w => f k w + z, ?_, fun k => ?_⟩
  · intro s hs
    have hs' : ψ s ∈ Ioo (0 : ℝ) 1 := ⟨h0 ▸ ψ.strictMono hs.1, h1 ▸ ψ.strictMono hs.2⟩
    obtain ⟨k, hk⟩ := hcov _ hs'
    exact ⟨k, ψ.symm_apply_lt.2 hk.1, ψ.lt_symm_apply.2 hk.2⟩
  obtain ⟨hS, ha, hab, hb, hσa, hσb, hU, hd, hf, hd0, hinj, hrun, hA⟩ := h k
  have ea : (ψ.trans (σ k)) (ψ.symm (a k)) = σ k (a k) := by simp
  have eb : (ψ.trans (σ k)) (ψ.symm (b k)) = σ k (b k) := by simp
  simp only [ea, eb]
  refine ⟨hS, hpos _ ha, ψ.symm.strictMono hab, hlt _ hb, hσa, hσb, hU, hd.add_const z,
    fun v hv w hw e => hf hv hw (add_right_cancel e), fun w hw => by rw [deriv_add_const]; exact hd0 w hw, hinj, hrun,
    fun s hs => ?_⟩
  have hs' : ψ s ∈ Icc (a k) (b k) := ⟨ψ.symm_apply_le.1 hs.1, ψ.le_symm_apply.1 hs.2⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨(hpos _ ha).le.trans hs.1, hs.2.trans (hlt _ hb).le⟩
  rw [hrunψ s hsI, hA _ hs']
  rfl

/-- The vanishing of the contacts is kept by a translation. -/
theorem contactsNull_translate {d : ℝ} {A : Curve} (hA : ContactsNull d A) (z : ℂ) :
    ContactsNull d (A.map (IGBlueprint.translate z)) := by
  intro x y hx hxy hy hinj hfin μ hμ hcont J hJc hJ hdis
  by_cases hnt : A.Nontrivial
  swap
  · rcases hxy.eq_or_lt with rfl | hlt
    · exact measure_mono_null (t := {x}) (fun u hu => le_antisymm hu.1.2 hu.1.1) (hμ x)
    refine absurd (hinj (left_mem_Icc.2 hxy) (right_mem_Icc.2 hxy) ?_) hlt.ne
    have htr := IGBlueprint.Lib.N30_2Trace.trace_map A (IGBlueprint.Lib.N30_2Trace.continuous_translate z)
    have hsub : (A.map (IGBlueprint.translate z)).trace.Subsingleton := by
      rw [htr]
      exact (not_nontrivial_iff.1 hnt).image _
    have e := hsub (mem_image_of_mem _ (show x ∈ unitInterval from ⟨hx.le, hxy.trans hy.le⟩))
      (mem_image_of_mem _ (show y ∈ unitInterval from ⟨hx.le.trans hxy, hy.le⟩))
    unfold point
    rw [e]
  obtain ⟨ψ, h0, h1, h⟩ := run_translate hnt z
  set B := A.map (IGBlueprint.translate z) with hB
  have hI : ∀ u ∈ Icc x y, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hx.le.trans hu.1, hu.2.trans hy.le⟩
  have hx' : 0 < ψ x := h0 ▸ ψ.strictMono hx
  have hy' : ψ y < 1 := h1 ▸ ψ.strictMono hy
  have hmem : ∀ u ∈ Icc (ψ x) (ψ y), ψ.symm u ∈ Icc x y := fun u hu =>
    ⟨ψ.le_symm_apply.2 hu.1, ψ.symm_apply_le.2 hu.2⟩
  have hinjT : Function.Injective (IGBlueprint.translate z) := Option.map_injective (add_left_injective z)
  have hpt : ∀ (w : ℂ) (p : Sph), IGBlueprint.translate z p = pt w → p = pt (w - z) := by
    intro w p hp
    refine hinjT (hp.trans ?_)
    change pt w = pt (w - z + z)
    rw [sub_add_cancel]
  have hpnt : ∀ u ∈ Icc x y, A.run (ψ u) = pt (point B u - z) := by
    intro u hu
    refine hpt _ _ ?_
    rw [← h u (hI u hu)]
    exact hfin u hu
  have hpnt' : ∀ u ∈ Icc (ψ x) (ψ y), A.run u = pt (point B (ψ.symm u) - z) := fun u hu => by
    have := hpnt _ (hmem u hu)
    rwa [ψ.apply_symm_apply] at this
  have hval : ∀ u ∈ Icc (ψ x) (ψ y), point A u = point B (ψ.symm u) - z := by
    intro u hu
    unfold point
    rw [hpnt' u hu]
    rfl
  set e := ψ.toHomeomorph.toMeasurableEquiv with he
  have hmap : ∀ s : Set ℝ, μ.map ψ s = μ (ψ ⁻¹' s) := fun s => e.map_apply s
  have hIcc : ∀ s t : ℝ, μ.map ψ (Icc s t) = μ (Icc (ψ.symm s) (ψ.symm t)) := fun s t => by
    rw [hmap, OrderIso.preimage_Icc]
  have key := hA (ψ x) (ψ y) hx' (ψ.monotone hxy) hy'
    (fun u hu v hv huv => by
      have h2 : point B (ψ.symm u) = point B (ψ.symm v) := by
        rw [hval u hu, hval v hv] at huv
        exact sub_left_injective huv
      exact ψ.symm.injective (hinj (hmem u hu) (hmem v hv) h2))
    (fun u hu => by rw [hpnt' u hu, hval u hu])
    (μ.map ψ)
    (fun t => by
      rw [hmap]
      refine measure_mono_null (t := {ψ.symm t}) (fun w hw => ?_) (hμ _)
      exact ψ.injective (hw.trans (ψ.apply_symm_apply t).symm))
    (fun s t hs hst ht => by
      rw [hIcc]
      have hs' := hmem s ⟨hs, hst.trans ht⟩
      have ht' := hmem t ⟨hs.trans hst, ht⟩
      have hc := hcont (ψ.symm s) (ψ.symm t) hs'.1 (ψ.symm.monotone hst) ht'.2
      have harc : arc A s t = (fun w => w + z) ⁻¹' arc B (ψ.symm s) (ψ.symm t) := by
        ext w
        constructor
        · rintro ⟨u, hu, huw⟩
          have hu' : ψ.symm u ∈ Icc (ψ.symm s) (ψ.symm t) := ⟨ψ.symm.monotone hu.1, ψ.symm.monotone hu.2⟩
          refine ⟨ψ.symm u, hu', ?_⟩
          rw [h _ (hI _ ⟨hs'.1.trans hu'.1, hu'.2.trans ht'.2⟩), ψ.apply_symm_apply, huw]
          rfl
        · rintro ⟨v, hv, hvw⟩
          refine ⟨ψ v, ⟨ψ.symm_apply_le.1 hv.1, ψ.le_symm_apply.1 hv.2⟩, ?_⟩
          rw [h v (hI v ⟨hs'.1.trans hv.1, hv.2.trans ht'.2⟩)] at hvw
          have := hpt _ _ hvw
          rwa [add_sub_cancel_right] at this
      unfold HasContent at hc ⊢
      refine hc.congr fun ε => ?_
      have hiso : Isometry fun w : ℂ => w + z := isometry_add_right z
      have hth : Metric.cthickening ε (arc A s t) =
          (fun w => w + z) ⁻¹' Metric.cthickening ε (arc B (ψ.symm s) (ψ.symm t)) := by
        ext w
        change Metric.infEDist w (arc A s t) ≤ ENNReal.ofReal ε ↔
          Metric.infEDist (w + z) (arc B (ψ.symm s) (ψ.symm t)) ≤ ENNReal.ofReal ε
        have himg : (fun w => w + z) '' (arc A s t) = arc B (ψ.symm s) (ψ.symm t) := by
          rw [harc]
          exact image_preimage_eq _ (add_right_surjective z)
        rw [← himg, Metric.infEDist_image hiso]
      rw [hth, measure_preimage_add_right])
    (ψ '' J) (hJc.image ψ.toHomeomorph.continuous)
    (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨h0 ▸ ψ.strictMono (hJ hj).1, h1 ▸ ψ.strictMono (hJ hj).2⟩)
    (by
      refine Set.disjoint_left.2 ?_
      rintro _ hw ⟨j, hj, rfl⟩
      exact Set.disjoint_left.1 hdis ⟨ψ.le_iff_le.1 hw.1, ψ.le_iff_le.1 hw.2⟩ hj)
  rw [hmap] at key
  refine measure_mono_null (fun u hu => ?_) key
  obtain ⟨hu1, j, hj, hju⟩ := hu
  have hjI : j ∈ Icc (0 : ℝ) 1 := ⟨(hJ hj).1.le, (hJ hj).2.le⟩
  refine ⟨⟨ψ.monotone hu1.1, ψ.monotone hu1.2⟩, ψ j, mem_image_of_mem _ hj, ?_⟩
  rw [h j hjI, h u (hI u hu1)] at hju
  exact hinjT hju

/-- The walk of a time is the translate of the walk of the time `0` of the curve re-rooted there. -/
theorem walk_from (k : ℝ) (c : Contour) (t : ℝ) (i : Side) :
    walk k c t i = (walk k (reroot c t) 0 i).map (IGBlueprint.translate (c.η t)) := by
  have h0 : (reroot c t).η 0 = 0 := reroot_origin c t
  have e : IGBlueprint.translate (0 : ℂ) = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (z + 0) = pt z; rw [add_zero]
  unfold walk
  simp only [reroot_zero h0, h0, e, IGBlueprint.Lib.N1_1.map_id]

end MoT.N23.Marks

namespace MoT.N23.Piece

open MoT.N23 MoT.N23.Marks

/-- The two properties of the frontier rays at the marked times, from time `0`. -/
theorem ray_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (S : Set Curve) (d : ℝ)
    (hcov : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c 0 i))
    (hcon : ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull d (Sfc.walk (γ ^ 2) c 0 i))
    (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c s i) ∧ MoT.N23.Rays.ContactsNull d (Sfc.walk (γ ^ 2) c s i) := by
  have hmark : ∀ n, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c (c.through (y n)) i) ∧
        MoT.N23.Rays.ContactsNull d (Sfc.walk (γ ^ 2) c (c.through (y n)) i) := by
    intro n
    have h := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ (y n)
    have h0 := hcov.and hcon
    rw [← h.2] at h0
    filter_upwards [ae_of_ae_map h.1 h0] with c hc i
    rw [walk_from (γ ^ 2) c (c.through (y n)) i]
    exact ⟨covered_translate (hc.1 i) _, contactsNull_translate (hc.2 i) _⟩
  filter_upwards [ae_all_iff.2 hmark] with c hc i s hs
  obtain ⟨n, rfl⟩ := hs
  exact hc n i

end MoT.N23.Piece
