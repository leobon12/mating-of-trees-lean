import MoT.S26J3A
import MoT.Pf.S17_N17_2b

/-!
# 26.J3, part B: the law of the contour in the mirror, and its two walks

`S26J3.curveLaw_reflect` : the mirrored curve has the law of the curve. `walks_mir`: its left walk is the mirrored
right walk, its right walk the mirrored left walk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace MoT.S26J3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N43_3Fin (sigma sigma_apply sigma_sigma mp_sigma emb_sigma)
open MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b

/-- The mirrored curve, with the same clock. -/
def mc (c : Contour) : Contour := ⟨fun t => -star (c.η t)⟩

theorem mc_mc (c : Contour) : mc (mc c) = c := by
  cases c; simp [mc]

theorem mc_interval (c : Contour) (s t : ℝ) : (mc c).interval s t = sigma '' c.interval s t := by
  rw [Contour.interval, Contour.interval, image_image]; rfl

theorem vol_sigma (B : Set ℂ) : volume (sigma '' B) = volume B := by
  have h := mp_sigma.measure_preimage_emb emb_sigma (sigma '' B)
  rw [← h]; congr 1
  exact (preimage_image_eq B sigma.injective)

theorem mc_area {c : Contour} (h : c.areaTime) : (mc c).areaTime := fun s t hst => by
  rw [mc_interval, vol_sigma]; exact h s t hst

variable {k : ℝ}

/-- **The contour of the mirrored field is the mirrored contour.** -/
theorem contour_mir (hk : flowing k) : ∀ᵐ h ∂plaw (sd k),
    planeContour k (reduceField (period k) (mp k h)) = mc (planeContour k (reduceField (period k) h)) := by
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  set w : ℕ → ℂ := fun i => sigma (q i) with hw
  have hwi : Function.Injective w := sigma.injective.comp hqi
  have hw0 : w i₀ = 0 := by rw [hw]; simp [hi₀]
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  have hwd : Dense (range w) := DenseRange.comp sigma.surjective.denseRange hqd sigma.continuous
  obtain ⟨L, R, ht, hL, -⟩ := trees hk hF q hqi hqd
  obtain ⟨Lw, Rw, htw, hLw, -⟩ := trees hk hF w hwi hwd
  have hmove := (mp_law hk).quasiMeasurePreserving
  have W0 := worldStep hk hF (range w) (countable_range w)
  have W1 := worldStep hk hF (range q) (countable_range q)
  filter_upwards [key.2 (plaw (sd k)) w id Lw Rw htw, hmove.ae (key.2 (plaw (sd k)) q id L R ht), W0, hmove.ae W1,
    hLw, hmove.ae hL,
    (ae_ball_iff (countable_range q)).2 fun u _ => ln_mir hk hF (π / 2) u,
    (ae_ball_iff (countable_range q)).2 fun u _ => ln_mir hk hF (-π / 2) u] with h R0 R1 W W' jw jq e1 e2
  rw [id_eq] at R0 R1
  have horder : leftOrder k q (L (mp k h)) = leftOrder k w (Lw h) := by
    choose J hJ using jw
    choose J' hJ' using jq
    rw [leftOrder_eq shiftStep W' hqi Subset.rfl hJ', leftOrder_eq shiftStep W hwi Subset.rfl hJ]
    funext i j
    refine propext (lt_mir W W' (fun u hu => ?_) (mem_range_self i) (mem_range_self j) (fun t => ?_) fun t => ?_)
    · obtain ⟨m, rfl⟩ := hu
      exact mem_range_self m
    · have := e1 _ (mem_range_self j) t
      rwa [← neg_div] at this
    · have := e2 _ (mem_range_self j) t
      rwa [show -(-π / 2) = π / 2 by ring] at this
  obtain ⟨⟨-, -, hcarea⟩, hz, hu, hmark, -⟩ := R0
  have hccord : (mc (planeContour k (reduceField (period k) h))).ordered q (leftOrder k q (L (mp k h))) := by
    obtain ⟨hcont, T, hTd, hTi, hTr, hTv⟩ := hu.1
    refine ⟨sigma.continuous.comp hcont, T, hTd, hTi, fun i j => ?_, fun i => ?_⟩
    · rw [horder, hTr]
    · show sigma _ = q i
      rw [hTv]; exact sigma_sigma _
  refine eq_of_realizes hi₀ R1 hccord (mc_area hcarea) ?_
  have h0 := zero_of_marks hw0 hz (hmark i₀)
  show -star ((planeContour k (reduceField (period k) h)).η 0) = 0
  rw [h0]; simp

theorem meas_mc : Measurable mc := by
  refine meas_contour _ (fun s => sigma.continuous.measurable.comp (meas_eval s)) ?_
  have e : ∀ c : Contour, Continuous (mc c).η ↔ Continuous c.η := fun c =>
    sigma.toHomeomorph.comp_continuous_iff
  have h2 : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h3 : (fun c : Contour => decide (Continuous (mc c).η)) = fun c => decide (Continuous c.η) :=
    funext fun c => decide_eq_decide.2 (e c)
  rw [h3]; exact h2.snd

/-- **"Reflection `z ↦ -z̄` … preserves the order"**. -/
theorem curveLaw_reflect (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    HasLawOn (MoT.Sfc.curveLaw γ) (fun c => (⟨fun t => -star (c.η t)⟩ : Contour)) (MoT.Sfc.curveLaw γ) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  refine law_of hk (wp_preserving hk hper (mp_law hk)) meas_mc (ae_of_all _ fun _ => rfl) ?_
  filter_upwards [wp_ae hk hper (contour_mir hk)] with H hH
  have h1 := hH.1
  rw [hH.2] at h1
  exact h1

/-! ## The walks -/

theorem mir_cont : Continuous mirror := N3_2.continuous_mirror

theorem crv_mir {x : ℝ → ℂ} (hx : Ridge x 0) : crv (fun t => sigma (x t)) 0 = (crv x 0).map mirror := by
  unfold crv
  rw [N5_2.map_ofFun hx.cont_path.continuousOn mir_cont]
  refine N5_2.ofFun_congr fun u _ => ?_
  show pathX (fun t => sigma (x t)) 0 u = mirror (pathX x 0 u)
  unfold pathX
  split_ifs
  · show pt 0 = pt (-star 0); simp
  · rfl
  · rfl

/-- The walks of the mirrored curve; and the walks go to `∞`. -/
def WalkMir (k : ℝ) (c : Contour) : Prop :=
  MoT.Sfc.rootWalks k (mc c) = ((MoT.Sfc.rootWalks k c).2.map mirror, (MoT.Sfc.rootWalks k c).1.map mirror) ∧
    pole ∈ (MoT.Sfc.rootWalks k c).1.trace ∧ pole ∈ (MoT.Sfc.rootWalks k c).2.trace

theorem walks_mir (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ c ∂MoT.Sfc.curveLaw γ, WalkMir (γ ^ 2) c := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hmap := N26_3Fin.measurable_mapCurve mir_cont
  have hw : Measurable (MoT.Sfc.rootWalks (γ ^ 2)) := (MoT.Sfc.rootWalks_spec hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  have hread := walks_read hk hF
  have h1 := walks_moved hk mc meas_mc.aemeasurable (fun p => (p.2.map mirror, p.1.map mirror))
    ((hmap.comp measurable_snd).prodMk (hmap.comp measurable_fst)) (by
      have one : ∀ θ, ∀ᵐ h ∂plaw (sd (γ ^ 2)), crv (ln F θ 0 (mp (γ ^ 2) h)) 0 = (crv (ln F (-θ) 0 h) 0).map mirror := fun θ => by
        filter_upwards [ln_mir hk hF θ 0, ae_ray hk hF (-θ) 0] with h h1 n1
        rw [map_zero] at h1
        rw [show ln F θ 0 (mp (γ ^ 2) h) = fun t => sigma (ln F (-θ) 0 h t) from funext h1]
        exact crv_mir (n1.ridge 0)
      filter_upwards [contour_mir hk, hread, (mp_law hk).quasiMeasurePreserving.ae hread, one (π / 2), one (-π / 2)] with h h1 h2 h3 h4 h5
      rw [← h1, h3, h2]
      rw [← neg_div] at h4
      rw [show -(-π / 2) = π / 2 by ring] at h5
      exact Prod.ext h4 h5)
  have hpole : MeasurableSet {c : Curve | c.finish = pole} := by
    have : BorelSpace Sph := ⟨rfl⟩
    exact (N1_1.measurable_run 1) (isClosed_singleton (x := pole)).measurableSet
  have h2 : ∀ᵐ c ∂contourLaw (γ ^ 2), (MoT.Sfc.rootWalks (γ ^ 2) c).1.finish = pole ∧ (MoT.Sfc.rootWalks (γ ^ 2) c).2.finish = pole := by
    have hs : MeasurableSet {c | (MoT.Sfc.rootWalks (γ ^ 2) c).1.finish = pole ∧ (MoT.Sfc.rootWalks (γ ^ 2) c).2.finish = pole} :=
      (hpole.preimage (measurable_fst.comp hw)).inter (hpole.preimage (measurable_snd.comp hw))
    rw [← (contour_preserving hk).map_eq]
    refine (ae_map_iff (contour_preserving hk).measurable.aemeasurable hs).2 ?_
    filter_upwards [hread, ae_ray hk hF (π / 2) 0, ae_ray hk hF (-π / 2) 0] with h h1 n1 n2
    show (MoT.Sfc.rootWalks _ _).1.finish = pole ∧ _
    rw [h1]
    exact ⟨run_one (n1.ridge 0), run_one (n2.ridge 0)⟩
  filter_upwards [show ∀ᵐ c ∂contourLaw (γ ^ 2), _ from h1, show ∀ᵐ c ∂contourLaw (γ ^ 2), _ from h2] with c a1 a2
  exact ⟨a1, ⟨1, ⟨zero_le_one, le_rfl⟩, a2.1⟩, ⟨1, ⟨zero_le_one, le_rfl⟩, a2.2⟩⟩

end MoT.S26J3
