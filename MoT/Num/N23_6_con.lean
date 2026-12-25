import MoT.Num.N23_6_hit
import MoT.Num.N23_4Stat
import MoT.Pf.S23_I3a
import IGBlueprint.Lib.N27_5Cap
import IGBlueprint.Lib.N28_4Tail
import IGBlueprint.Lib.N30_2Trace
import IGBlueprint.Lib.N36_3CutMatch

/-! # 23.6: the forward contacts of the two walks carry no content

The logit clock of a whole-plane ray, its canonical clock as a `Curve`, and the translation to the point of the walk are
related by an increasing change of time of `[0,1]`, which keeps `RunNull`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc

namespace MoT.N23.Rays

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin

/-- A change of time of `[0,1]` as a change of time of the line. -/
theorem exists_line (φ : unitInterval ≃o unitInterval) :
    ∃ ψ : ℝ ≃o ℝ, ψ 0 = 0 ∧ ψ 1 = 1 ∧ ∀ t : unitInterval, ψ t = (φ t : ℝ) := by
  set f : ℝ → ℝ := fun t => if h : t ∈ unitInterval then (φ ⟨t, h⟩ : ℝ) else t with hf
  have hin : ∀ t (h : t ∈ unitInterval), f t = φ ⟨t, h⟩ := fun t h => dite_eq_left h
  have hout : ∀ t, t ∉ unitInterval → f t = t := fun t h => dif_neg h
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

theorem translate_injective (z : ℂ) : Function.Injective (IGBlueprint.translate z) :=
  Option.map_injective (add_left_injective z)

theorem translate_pt_iff (z w : ℂ) (x : Sph) : IGBlueprint.translate z x = pt w ↔ x = pt (w - z) := by
  have h : IGBlueprint.translate z (pt (w - z)) = pt w := by
    change pt (w - z + z) = pt w
    rw [sub_add_cancel]
  rw [← h]
  exact (translate_injective z).eq_iff

/-- **A change of time and a translation keep the property.** -/
theorem RunNull.comp {d : ℝ} {A B : Run} (hA : RunNull d A) (ψ : ℝ ≃o ℝ) (h0 : ψ 0 = 0) (h1 : ψ 1 = 1) (z : ℂ)
    (h : ∀ u ∈ Icc (0 : ℝ) 1, B.run u = IGBlueprint.translate z (A.run (ψ u))) : RunNull d B := by
  intro x y hx hxy hy hinj hfin μ hμ hμfin hcont J hJc hJ
  have hI : ∀ u ∈ Icc x y, u ∈ Icc (0 : ℝ) 1 := fun u hu => ⟨hx.le.trans hu.1, hu.2.trans hy.le⟩
  have hx' : 0 < ψ x := h0 ▸ ψ.strictMono hx
  have hy' : ψ y < 1 := h1 ▸ ψ.strictMono hy
  have hmem : ∀ u ∈ Icc (ψ x) (ψ y), ψ.symm u ∈ Icc x y := fun u hu =>
    ⟨ψ.le_symm_apply.2 hu.1, ψ.symm_apply_le.2 hu.2⟩
  have hpnt : ∀ u ∈ Icc x y, A.run (ψ u) = pt (B.pnt u - z) := by
    intro u hu
    refine (translate_pt_iff z _ _).1 ?_
    rw [← h u (hI u hu)]
    exact hfin u hu
  have hpnt' : ∀ u ∈ Icc (ψ x) (ψ y), A.run u = pt (B.pnt (ψ.symm u) - z) := fun u hu => by
    have := hpnt _ (hmem u hu)
    rwa [ψ.apply_symm_apply] at this
  have hval : ∀ u ∈ Icc (ψ x) (ψ y), A.pnt u = B.pnt (ψ.symm u) - z := by
    intro u hu
    unfold Run.pnt
    rw [hpnt' u hu]
    rfl
  set e := ψ.toHomeomorph.toMeasurableEquiv with he
  have hmap : ∀ s : Set ℝ, μ.map ψ s = μ (ψ ⁻¹' s) := fun s => e.map_apply s
  have hIcc : ∀ s t : ℝ, μ.map ψ (Icc s t) = μ (Icc (ψ.symm s) (ψ.symm t)) := fun s t => by
    rw [hmap, OrderIso.preimage_Icc]
  have key := hA (ψ x) (ψ y) hx' (ψ.monotone hxy) hy'
    (fun u hu v hv huv => by
      have h2 : B.pnt (ψ.symm u) = B.pnt (ψ.symm v) := by
        rw [hval u hu, hval v hv] at huv
        exact sub_left_injective huv
      exact ψ.symm.injective (hinj (hmem u hu) (hmem v hv) h2))
    (fun u hu => by rw [hpnt' u hu, hval u hu])
    (μ.map ψ)
    (fun t => by
      rw [hmap]
      refine measure_mono_null (t := {ψ.symm t}) (fun w hw => ?_) (hμ _)
      exact ψ.injective (hw.trans (ψ.apply_symm_apply t).symm))
    (by rwa [hIcc, ψ.symm_apply_apply, ψ.symm_apply_apply])
    (fun s t hs hst ht => by
      rw [hIcc]
      have hs' := hmem s ⟨hs, hst.trans ht⟩
      have ht' := hmem t ⟨hs.trans hst, ht⟩
      have hc := hcont (ψ.symm s) (ψ.symm t) hs'.1 (ψ.symm.monotone hst) ht'.2
      have harc : A.arc s t = (fun w => w + z) ⁻¹' B.arc (ψ.symm s) (ψ.symm t) := by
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
          have := (translate_pt_iff z _ _).1 hvw
          rwa [add_sub_cancel_right] at this
      unfold HasContent at hc ⊢
      refine hc.congr fun ε => ?_
      have hiso : Isometry fun w : ℂ => w + z := isometry_add_right z
      have hth : Metric.cthickening ε (A.arc s t) =
          (fun w => w + z) ⁻¹' Metric.cthickening ε (B.arc (ψ.symm s) (ψ.symm t)) := by
        ext w
        change Metric.infEDist w (A.arc s t) ≤ ENNReal.ofReal ε ↔
          Metric.infEDist (w + z) (B.arc (ψ.symm s) (ψ.symm t)) ≤ ENNReal.ofReal ε
        have himg : (fun w => w + z) '' (A.arc s t) = B.arc (ψ.symm s) (ψ.symm t) := by
          rw [harc]
          exact image_preimage_eq _ (add_right_surjective z)
        rw [← himg, Metric.infEDist_image hiso]
      rw [hth, measure_preimage_add_right])
    (ψ '' J) (hJc.image ψ.toHomeomorph.continuous)
    (by
      rintro _ ⟨j, hj, rfl⟩
      exact ⟨ψ.strictMono (hJ hj).1, h1 ▸ ψ.strictMono (hJ hj).2⟩)
  rw [hmap] at key
  refine measure_mono_null (fun u hu => ?_) key
  obtain ⟨hu1, j, hj, hju⟩ := hu
  have hjI : j ∈ Icc (0 : ℝ) 1 := ⟨(hx.le.trans hxy).trans (hJ hj).1.le, (hJ hj).2.le⟩
  refine ⟨⟨ψ.monotone hu1.1, ψ.monotone hu1.2⟩, ψ j, mem_image_of_mem _ hj, ?_⟩
  rw [h j hjI, h u (hI u hu1)] at hju
  exact translate_injective z hju

/-- A translate of a curve, in the canonical clocks. -/
theorem contactsForwardNull_translate {d : ℝ} {A : Curve} (hA : ContactsForwardNull d A) (z : ℂ) :
    ContactsForwardNull d (A.map (IGBlueprint.translate z)) := by
  by_cases hnt : A.Nontrivial
  · have hf : Continuous (IGBlueprint.translate z) := IGBlueprint.Lib.N30_2Trace.continuous_translate z
    set F : ℝ → Sph := IGBlueprint.translate z ∘ A.run with hF
    have hFc : ContinuousOn F unitInterval := hf.comp_continuousOn (IGBlueprint.Lib.N1_2.continuousOn_run A)
    have hnp : ∀ x y : unitInterval, x < y → ¬ ∀ w ∈ Icc x y, F w = F x := by
      intro x y hxy hc
      refine IGBlueprint.Lib.N36_3.run_noPause hnt x y x.2.1 hxy y.2.2 fun w hw => ?_
      have hwI : w ∈ unitInterval := ⟨x.2.1.trans hw.1, hw.2.trans y.2.2⟩
      exact translate_injective z (hc ⟨w, hwI⟩ hw)
    obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N28_4.run_param_of_noPause hFc hnp
    obtain ⟨ψ, h0, h1, hψ⟩ := exists_line φ
    refine contactsForwardNull_iff.2 (RunNull.comp (A := ofCurve A) (B := ofCurve (A.map (IGBlueprint.translate z)))
      hA ψ h0 h1 z fun u hu => ?_)
    have e := hφ ⟨u, hu⟩
    change (Curve.ofFun F).run u = F (ψ u)
    rw [hψ ⟨u, hu⟩]
    exact e
  · intro x y hx hxy hy hinj hfin μ hμ _ _ J _ _
    rcases hxy.eq_or_lt with rfl | hlt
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

/-- The canonical clock of the path of a ray does not change the property. -/
theorem contactsForwardNull_path {d : ℝ} (hd : d ≤ 2) {a : PlaneRay} (hg : a.generated)
    (hinf : Tendsto a.η atTop (Bornology.cobounded ℂ))
    (ha : ∀ A : Run, (∀ u ∈ Ioo (0 : ℝ) 1, A.run u = pt (a.η (psi u))) → Good d A) :
    ContactsForwardNull d a.path := by
  set F : ℝ → Sph := IGBlueprint.Lib.N24_5Ray.pathFun a with hF
  have hFc : Continuous F := IGBlueprint.Lib.N24_5Ray.continuous_pathFun hg hinf
  have hFlog : ∀ u ∈ Ioo (0 : ℝ) 1, F u = pt (a.η (psi u)) := by
    intro u hu
    simp only [hF, IGBlueprint.Lib.N24_5Ray.pathFun, psi]
    rw [ite_eq_right (not_le.2 hu.1), ite_eq_left hu.2]
  have hB : RunNull d ⟨F, hFc⟩ := Good.runNull hd (ha _ hFlog)
  have hnp : ∀ x y : unitInterval, x < y → ¬ ∀ w ∈ Icc x y, F w = F x := by
    intro x y hxy hc
    have hxy' : (x : ℝ) < y := hxy
    set u : ℝ := (2 * x + y) / 3 with hu
    set v : ℝ := (x + 2 * y) / 3 with hv
    have hu0 : 0 < u := by have := x.2.1; rw [hu]; linarith
    have hv1 : v < 1 := by have := y.2.2; rw [hv]; linarith
    have huv : u < v := by rw [hu, hv]; linarith
    have hconst : ∀ w ∈ Icc u v, F w = F x := by
      intro w hw
      have h1 : (x : ℝ) ≤ w := le_trans (by rw [hu]; linarith) hw.1
      have h2 : w ≤ y := le_trans hw.2 (by rw [hv]; linarith)
      exact hc ⟨w, x.2.1.trans h1, h2.trans y.2.2⟩ ⟨h1, h2⟩
    have hsub : Icc u v ⊆ Ioo (0 : ℝ) 1 := fun w hw => ⟨hu0.trans_le hw.1, hw.2.trans_lt hv1⟩
    obtain ⟨s, hs, hne⟩ := IGBlueprint.Lib.N27_5Cap.no_pause (hg (psi v)) (psi_lt hu0 huv hv1) le_rfl
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc huv.le (continuousOn_psi.mono hsub) hs
    refine hne (OnePoint.coe_injective ?_)
    change pt (a.η (psi w)) = pt (a.η (psi u))
    rw [← hFlog w (hsub hw), ← hFlog u (hsub (left_mem_Icc.2 huv.le)), hconst w hw,
      hconst u (left_mem_Icc.2 huv.le)]
  obtain ⟨φ, hφ⟩ := IGBlueprint.Lib.N28_4.run_param_of_noPause hFc.continuousOn hnp
  obtain ⟨ψ, h0, h1, hψ⟩ := exists_line φ
  refine contactsForwardNull_iff.2 (RunNull.comp (B := ofCurve a.path) hB ψ h0 h1 0 fun w hw => ?_)
  have e : IGBlueprint.translate 0 (F (ψ w)) = F (ψ w) := by
    generalize F (ψ w) = p
    induction p using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]
  change (Curve.ofFun F).run w = IGBlueprint.translate 0 (F (ψ w))
  rw [e, hψ ⟨w, hw⟩]
  exact hφ ⟨w, hw⟩

/-- **The forward contacts of the walks carry no content.** -/
theorem ae_contactsForwardNull (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (t : ℝ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ContactsForwardNull (dim γ) (Sfc.walk (γ ^ 2) c t i) := by
  have hd : dim γ ≤ 2 := by
    unfold dim
    nlinarith [hγ.1, hγ.2]
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hG : {A : Curve | ContactsForwardNull (dim γ) A} = {A : Curve | Good (dim γ) A} := by
    ext A
    exact ⟨fun h => RunNull.good (A := ofCurve A) h, fun h => Good.runNull hd (A := ofCurve A) h⟩
  have hGm : MeasurableSet {A : Curve | ContactsForwardNull (dim γ) A} := hG ▸ measurableSet_good hd
  have hwp : ∀ᵐ c ∂wpTrace (γ ^ 2) (2 - γ ^ 2) 0, c ∈ {A : Curve | ContactsForwardNull (dim γ) A} := by
    have hp : (sd (γ ^ 2)).good := good hk
    have hrl : (sd (γ ^ 2)).rayLaw = wpLaw (γ ^ 2) (2 - γ ^ 2) 0 := by
      have e : sd (γ ^ 2) = ⟨γ ^ 2, 2 - γ ^ 2, 0⟩ := by simp [sd, Seed.flow]
      rw [e]; simp [Seed.rayLaw, Seed.μ]
    have hae : ∀ᵐ a ∂(sd (γ ^ 2)).rayLaw, ContactsForwardNull (dim γ) a.path := by
      filter_upwards [ae_good (sd (γ ^ 2)) hp hk.2 hd, (IGBlueprint.Lib.N24_5.planeLaw_rayLaw hp).2.1,
        (IGBlueprint.Lib.N20_1.n20_1_from_planeLaw _ _ _ hp.1 hp.2
          (IGBlueprint.Lib.N20_0.exists_planeLaw hp.1 hp.2)).2] with a ha hg hinf
      exact contactsForwardNull_path hd hg.1 (IGBlueprint.Lib.N24_5.tendsto_cobounded_of_pt hinf) ha
    have h := (ae_map_iff (MoT.Pf.S23_I3.aemeasurable_path hp) hGm).2 hae
    rw [hrl] at h
    exact h
  have hroot := MoT.Pf.S23_I3.ae_rootWalks hγ hGm hwp
  have hre := MoT.N23.curveLaw_reroot γ hγ t
  have hroot' : ∀ᵐ c ∂Sfc.curveLaw γ,
      ContactsForwardNull (dim γ) (rootWalks (γ ^ 2) (reroot c t)).1 ∧
        ContactsForwardNull (dim γ) (rootWalks (γ ^ 2) (reroot c t)).2 := by
    rw [← hre.2] at hroot
    exact ae_of_ae_map hre.1 hroot
  filter_upwards [hroot', curveLaw_good hγ] with c h hc i
  have hcl : clocked volume (reroot c t) = reroot c t := clocked_self (μ := volume) (areaTime_reroot hc.1.2.2 t)
  unfold Sfc.walk
  simp only [hcl]
  cases i
  · exact contactsForwardNull_translate h.1 _
  · exact contactsForwardNull_translate h.2 _

end MoT.N23.Rays

namespace MoT.N23.Piece

/-- **The content measures of the two walks**, from the covariance of the content and the covering by chords: the contacts
of the walks need no hypothesis. -/
theorem n23_6_rays_of_cover_only (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart)
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) →
      ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, Rays.Covered S (Sfc.walk (γ ^ 2) c t i)) :
    ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ :=
  n23_6_rays_of_cover_fwd γ hγ m hm hchart hcov fun t => Rays.ae_contactsForwardNull γ hγ t

end MoT.N23.Piece
