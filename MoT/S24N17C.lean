import MoT.S02CEB
import MoT.S02C10BA

/-!
# 24.N17, terminal control, part C: the killed path read backwards

* `exists_planar`: under `wienerC` the path from `z` is a planar Brownian motion (as an integral identity: `lint_planar`).
* `map_revC`: planar Wiener measure is invariant under reversal of the time interval `[0,t]`.
* `back`: the killed motion with starting density `f`, read backwards from its end point: Lebesgue measure for the end point, Brownian motion from
  there, killed outside the sector, with the density `f` at its last point.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S24N17

open MoT.Lev
open MoT.S02CE (WW toCx toCx_apply measurable_toCx)

/-- The space of paths on the line. -/
abbrev HP := MoT.HalfPath
/-- The space of planar paths. -/
abbrev Cx := C(ℝ≥0, ℂ)

lemma meas_ev (t : ℝ≥0) : Measurable fun w : Cx => w t := (continuous_eval_const t).measurable

/-- The path from `z` with the increments of `w`. -/
def frm (z : ℂ) (t : ℝ≥0) (w : Cx) : ℂ := z + (w t - w 0)

theorem exists_planar (z : ℂ) : ∃ 𝓕 : Filtration ℝ≥0 (inferInstance : MeasurableSpace (HP × HP)),
    IsPlanarBrownian 𝓕 (fun t w => frm z t (toCx w)) WW := by
  set B : ℝ≥0 → HP → ℝ := fun t w => w t - w 0 with hBdef
  have hBm : ∀ t, Measurable (B t) := fun t => (S04L1.measurable_eval t).sub (S04L1.measurable_eval 0)
  have hBc : ∀ w, Continuous fun t => B t w := fun w => by simp only [hBdef]; fun_prop
  have hB : IsPreBrownianReal B Lev.wiener := S04L1.isPreBrownianReal_wiener.congr fun t => by
    filter_upwards [S04L1.ae_wiener_zero] with w hw
    simp [hBdef, hw]
  set Z : ℝ≥0 → HP × HP → ℂ := fun t w => z + ((B t w.1 : ℂ) + (B t w.2 : ℂ) * Complex.I) with hZ
  have hZe : (fun t (w : HP × HP) => frm z t (toCx w)) = Z := by
    funext t w
    simp only [frm, toCx_apply, hZ, hBdef]; push_cast; ring
  rw [hZe]
  have hinc : ∀ s t : ℝ≥0, (fun ω => Z t ω - Z s ω) =
      (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ∘ (fun ω : HP × HP => (B t ω.1 - B s ω.1, B t ω.2 - B s ω.2)) := by
    intro s t; funext ω; simp only [hZ, Function.comp_apply]; push_cast; ring
  have hemb : Measurable (fun p : ℝ × ℝ => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I) := by fun_prop
  refine ⟨PlanarBM.pastFiltration B hBm, ⟨fun t => ?_, fun ω => ?_, fun s t hst => ?_, fun s t hst => ?_⟩⟩
  · have hg : Measurable (fun p : (Iic t → ℝ) × (Iic t → ℝ) =>
        z + ((p.1 ⟨t, Set.mem_Iic.2 le_rfl⟩ : ℂ) + (p.2 ⟨t, Set.mem_Iic.2 le_rfl⟩ : ℂ) * Complex.I)) := by fun_prop
    exact hg.comp (Measurable.of_comap_le le_rfl)
  · exact continuous_const.add ((Complex.continuous_ofReal.comp (hBc ω.1)).add
      ((Complex.continuous_ofReal.comp (hBc ω.2)).mul continuous_const))
  · set A : HP → ℝ := fun ω => B t ω - B s ω with hA
    set C : HP → (Iic s → ℝ) := fun ω r => B r ω with hC
    have hAm : Measurable A := (hBm t).sub (hBm s)
    have hCm : Measurable C := measurable_pi_iff.2 fun r => hBm r
    have hkey : A = (fun f : ℝ≥0 → ℝ => f (t - s)) ∘ (fun ω u => B (s + u) ω - B s ω) := by
      funext ω; simp [hA, add_tsub_cancel_of_le hst]
    have hAC : IndepFun A C Lev.wiener := by
      rw [hkey]
      exact (hB.indepFun_shift s).comp (measurable_pi_apply _) measurable_id
    have hind := PlanarBM.indepFun_prod_prod hAm hCm hAC
    rw [IndepFun_iff_Indep] at hind
    have h1 : MeasurableSpace.comap (fun ω => Z t ω - Z s ω) inferInstance ≤
        MeasurableSpace.comap (fun ω : HP × HP => (A ω.1, A ω.2)) inferInstance := by
      rw [hinc s t]
      exact (hemb.comp (Measurable.of_comap_le le_rfl)).comap_le
    exact indep_of_indep_of_le_left hind h1
  · have hlaw : Lev.wiener.map (fun ω => B t ω - B s ω) = gaussianReal 0 (t - s) := by
      have h := (hB.hasLaw_sub t s).map_eq
      have h0 : (0 : ℝ) ≤ (t : ℝ) - s := sub_nonneg.2 (NNReal.coe_le_coe.2 hst)
      have hd : nndist t.1 s.1 = t - s := by
        ext
        simp only [coe_nndist, NNReal.val_eq_coe, Real.dist_eq, NNReal.coe_sub hst]
        exact abs_of_nonneg h0
      rw [hd] at h
      exact h
    have hAm : Measurable fun ω => B t ω - B s ω := (hBm t).sub (hBm s)
    rw [hinc s t, ← Measure.map_map hemb (by fun_prop)]
    have hpm : (fun ω : HP × HP => (B t ω.1 - B s ω.1, B t ω.2 - B s ω.2))
        = Prod.map (fun ω => B t ω - B s ω) (fun ω => B t ω - B s ω) := rfl
    rw [hpm, ← Measure.map_prod_map _ _ hAm hAm, hlaw, planarGaussian]
    congr 1
    funext p
    apply Complex.ext <;> simp [Complex.measurableEquivRealProd_symm_apply]

lemma lint_wienerC {F : Cx → ℝ≥0∞} (hF : Measurable F) : ∫⁻ w, F w ∂wienerC = ∫⁻ w, F (toCx w) ∂WW :=
  lintegral_map hF measurable_toCx

lemma ae_zero : ∀ᵐ w ∂wienerC, (w : Cx) 0 = 0 := by
  have hs : MeasurableSet {w : Cx | w 0 = 0} := meas_ev 0 (measurableSet_singleton 0)
  refine (ae_map_iff measurable_toCx.aemeasurable hs).2 ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae S04L1.ae_wiener_zero, Measure.quasiMeasurePreserving_snd.ae S04L1.ae_wiener_zero]
    with w h1 h2
  change toCx w 0 = 0
  rw [toCx_apply, h1, h2]; simp

/-! ## Reversal -/

/-- The path read backwards from the time `t`. -/
def rev {E : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E] (t : ℝ≥0) (w : C(ℝ≥0, E)) : C(ℝ≥0, E) :=
  ⟨fun u => w (t - min u t) - w (max u t), by fun_prop⟩

lemma map_rev (t : ℝ≥0) : Lev.wiener.map (rev t) = Lev.wiener := by
  have hm : Measurable (rev t : HP → HP) :=
    ContinuousMap.measurable_iff_eval.2 fun u => (S04L1.measurable_eval _).sub (S04L1.measurable_eval _)
  refine S04L1.ext_of_preBrownian ?_ S04L1.isPreBrownianReal_wiener
  have h0 : IsBrownianReal (fun t (w : HP) => w t) Lev.wiener :=
    { S04L1.isPreBrownianReal_wiener with cont := Eventually.of_forall fun w => w.continuous }
  have h := (QuantumZipper.Thm14FromThm13.isBrownianReal_revBM h0 t).toIsPreBrownianReal
  refine ⟨fun I => ⟨(measurable_pi_iff.2 fun i => S04L1.measurable_eval _).aemeasurable, ?_⟩⟩
  have hr : Measurable fun b : HP => I.restrict fun t => b t := measurable_pi_iff.2 fun i => S04L1.measurable_eval _
  rw [← (h.hasLaw I).map_eq, Measure.map_map hr hm]
  rfl

lemma measurable_revC (t : ℝ≥0) : Measurable (rev t : Cx → Cx) :=
  ContinuousMap.measurable_iff_eval.2 fun _ => (meas_ev _).sub (meas_ev _)

/-- Planar Wiener measure is invariant under reversal. -/
theorem map_revC (t : ℝ≥0) : wienerC.map (rev t) = wienerC := by
  have hm : Measurable (rev t : HP → HP) :=
    ContinuousMap.measurable_iff_eval.2 fun u => (S04L1.measurable_eval _).sub (S04L1.measurable_eval _)
  have e : (rev t : Cx → Cx) ∘ toCx = toCx ∘ Prod.map (rev t) (rev t) := by
    funext w
    ext u
    change toCx w (t - min u t) - toCx w (max u t) = toCx (rev t w.1, rev t w.2) u
    rw [toCx_apply, toCx_apply, toCx_apply]
    change _ = (((w.1 (t - min u t) - w.1 (max u t) : ℝ)) : ℂ) + (((w.2 (t - min u t) - w.2 (max u t) : ℝ)) : ℂ) * Complex.I
    push_cast; ring
  change (WW.map toCx).map (rev t) = WW.map toCx
  rw [Measure.map_map (measurable_revC t) measurable_toCx, e, ← Measure.map_map measurable_toCx (hm.prodMap hm),
    ← Measure.map_prod_map _ _ hm hm, map_rev]

/-! ## The killed motion read backwards -/

/-- The parameters: the time, the end point, the path. -/
abbrev Par := ℝ≥0 × ℂ × Cx

/-- The path from `z` stays in the sector up to the time `t`. -/
def stay (θ : ℝ) : Set Par := {q | ∀ u ≤ q.1, frm q.2.1 u q.2.2 ∈ Lev.sector θ}

/-- The path from `z` leaves the ball of radius `δ` around `ξ z` up to the time `t`. -/
def leave (ξ : ℂ → ℂ) (δ : ℝ) : Set Par := {q | ∃ u ≤ q.1, δ < ‖frm q.2.1 u q.2.2 - ξ q.2.1‖}

/-- The path in the time `r ∈ [0,1]`. -/
def unit (q : Par) : Cx := ⟨fun r => frm q.2.1 (min r 1 * q.1) q.2.2, by unfold frm; fun_prop⟩

lemma continuous_frm₃ : Continuous fun x : (ℂ × Cx) × ℝ≥0 => frm x.1.1 x.2 x.1.2 := by unfold frm; fun_prop

lemma continuous_unit : Continuous unit := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  exact continuous_frm₃.comp (g := fun x : (ℂ × Cx) × ℝ≥0 => frm x.1.1 x.2 x.1.2)
    (f := fun x : Par × ℝ≥0 => ((x.1.2.1, x.1.2.2), min x.2 1 * x.1.1)) (by fun_prop)

lemma exists_unit {u t : ℝ≥0} (h : u ≤ t) : ∃ r ≤ (1 : ℝ≥0), min r 1 * t = u := by
  rcases eq_or_ne t 0 with rfl | h0
  · exact ⟨0, zero_le_one, by simpa using (le_antisymm h bot_le).symm⟩
  · refine ⟨u / t, div_le_one_of_le₀ h bot_le, ?_⟩
    rw [min_eq_left (div_le_one_of_le₀ h bot_le), div_mul_cancel₀ _ h0]

lemma measurableSet_stay {θ : ℝ} (hθ : θ ∈ Ioo 0 π) : MeasurableSet (stay θ) := by
  have e : stay θ = unit ⁻¹' {x | MapsTo x (Icc 0 1) (Lev.sector θ)} := by
    ext q
    refine ⟨fun h r _ => h _ (mul_le_of_le_one_left bot_le (min_le_right _ _)), fun h u hu => ?_⟩
    obtain ⟨r, hr, e⟩ := exists_unit hu
    have := h ⟨zero_le, hr⟩
    change frm q.2.1 (min r 1 * q.1) q.2.2 ∈ _ at this
    rwa [e] at this
  rw [e]
  exact ((ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc (Pf.S02_C1.isOpen_sector hθ)).preimage continuous_unit).measurableSet

lemma measurableSet_leave {ξ : ℂ → ℂ} (hξ : Continuous ξ) (δ : ℝ) : MeasurableSet (leave ξ δ) := by
  have e : leave ξ δ = ⋃ r : ℝ≥0, {q : Par | δ < ‖unit q r - ξ q.2.1‖} := by
    ext q
    simp only [mem_iUnion]
    refine ⟨fun ⟨u, hu, h⟩ => ?_, fun ⟨r, h⟩ => ⟨_, mul_le_of_le_one_left bot_le (min_le_right r 1), h⟩⟩
    obtain ⟨r, hr, e⟩ := exists_unit hu
    refine ⟨r, ?_⟩
    change δ < ‖frm q.2.1 (min r 1 * q.1) q.2.2 - ξ q.2.1‖
    rwa [e]
  rw [e]
  refine (isOpen_iUnion fun r => isOpen_lt continuous_const ?_).measurableSet
  exact ((((continuous_eval_const r).comp continuous_unit)).sub (hξ.comp (by fun_prop))).norm

/-- The integrand of the path read backwards. -/
def bk (θ s : ℝ) (W : ℂ → ℝ≥0∞) (ξ : ℂ → ℂ) (δ : ℝ) (q : Par) : ℝ≥0∞ :=
  (stay θ ∩ leave ξ δ).indicator (fun q => W q.2.1 * ENNReal.ofReal (entrance (π / θ) s (frm q.2.1 q.1 q.2.2))) q

lemma measurable_bk {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (s : ℝ) {W : ℂ → ℝ≥0∞} (hW : Measurable W) {ξ : ℂ → ℂ} (hξ : Continuous ξ) (δ : ℝ) :
    Measurable (bk θ s W ξ δ) := by
  refine Measurable.indicator ?_ ((measurableSet_stay hθ).inter (measurableSet_leave hξ δ))
  refine (hW.comp (by fun_prop)).mul (((Pf.S02_C3.measurable_entrance _ _).comp ?_).ennreal_ofReal)
  exact (continuous_frm₃.comp (g := fun x : (ℂ × Cx) × ℝ≥0 => frm x.1.1 x.2 x.1.2)
    (f := fun x : Par => ((x.2.1, x.2.2), x.1)) (by fun_prop)).measurable

/-- **The killed motion read backwards.** -/
theorem back {θ : ℝ} (hθ : θ ∈ Ioo 0 π) (s : ℝ) {W : ℂ → ℝ≥0∞} (hW : Measurable W) {ξ : ℂ → ℂ} (hξ : Continuous ξ) (δ : ℝ) (t : ℝ≥0) :
    ∫⁻ y in Lev.sector θ, ENNReal.ofReal (entrance (π / θ) s y) *
        killedInt θ t y (fun x => W (x t) * {x : Cx | ∃ u, δ < ‖x u - ξ (x t)‖}.indicator 1 x) ≤
      ∫⁻ z, ∫⁻ w, bk θ s W ξ δ (t, z, w) ∂wienerC := by
  have hF := measurable_bk hθ s hW hξ δ
  have mF : Measurable fun x : ℂ × Cx => bk θ s W ξ δ (t, x.1 + x.2 t, rev t x.2) := by
    refine hF.comp (measurable_const.prodMk (Measurable.prodMk ?_ ((measurable_revC t).comp measurable_snd)))
    exact measurable_fst.add ((meas_ev t).comp measurable_snd)
  have h1 : ∀ y : ℂ, ENNReal.ofReal (entrance (π / θ) s y) *
      killedInt θ t y (fun x => W (x t) * {x : Cx | ∃ u, δ < ‖x u - ξ (x t)‖}.indicator 1 x) =
        ∫⁻ w, bk θ s W ξ δ (t, y + w t, rev t w) ∂wienerC := by
    intro y
    rw [killedInt, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_zero] with w hw
    have hr : ∀ u ≤ t, frm (y + w t) u (rev t w) = y + w (t - u) := fun u hu => by
      change y + w t + ((w (t - min u t) - w (max u t)) - (w (t - min 0 t) - w (max 0 t))) = _
      rw [min_eq_left hu, max_eq_right hu, min_eq_left (zero_le : 0 ≤ t), max_eq_right (zero_le : 0 ≤ t), tsub_zero]; ring
    have hc : Continuous fun u : ℝ≥0 => y + w (min u t) := by fun_prop
    have hx : ∀ u, toC (fun u => y + w (min u t)) u = y + w (min u t) := fun u => S02CE.toC_apply hc u
    have e1 : (t, y + w t, rev t w) ∈ stay θ ↔ ∀ u ≤ t, y + w u ∈ Lev.sector θ := by
      refine ⟨fun h u hu => ?_, fun h u hu => ?_⟩
      · have := h (t - u) tsub_le_self
        dsimp only at this
        rwa [hr _ tsub_le_self, tsub_tsub_cancel_of_le hu] at this
      · dsimp only at hu ⊢
        rw [hr u hu]; exact h _ tsub_le_self
    have e2 : (t, y + w t, rev t w) ∈ leave ξ δ ↔ toC (fun u => y + w (min u t)) ∈ {x : Cx | ∃ u, δ < ‖x u - ξ (x t)‖} := by
      simp only [mem_ofPred_eq, hx, min_self]
      refine ⟨fun ⟨u, hu, h⟩ => ⟨t - u, ?_⟩, fun ⟨u, h⟩ => ⟨t - min u t, tsub_le_self, ?_⟩⟩
      · dsimp only at hu h
        rwa [hr u hu, ← min_eq_left (tsub_le_self : t - u ≤ t)] at h
      · dsimp only
        rwa [hr _ tsub_le_self, tsub_tsub_cancel_of_le (min_le_right _ _)]
    have e3 : frm (y + w t) t (rev t w) = y := by rw [hr t le_rfl, tsub_self, hw, add_zero]
    unfold bk
    by_cases k1 : ∀ u ≤ t, y + w u ∈ Lev.sector θ
    · by_cases k2 : toC (fun u => y + w (min u t)) ∈ {x : Cx | ∃ u, δ < ‖x u - ξ (x t)‖}
      · rw [indicator_of_mem (show w ∈ {w : Cx | ∀ u ≤ t, y + w u ∈ Lev.sector θ} from k1), indicator_of_mem k2,
          indicator_of_mem (show (t, y + w t, rev t w) ∈ stay θ ∩ leave ξ δ from ⟨e1.2 k1, e2.2 k2⟩)]
        dsimp only
        rw [e3, hx, min_self, Pi.one_apply, mul_one, mul_comm]
      · rw [indicator_of_mem (show w ∈ {w : Cx | ∀ u ≤ t, y + w u ∈ Lev.sector θ} from k1), indicator_of_notMem k2,
          indicator_of_notMem (fun h => k2 (e2.1 h.2)), mul_zero, mul_zero]
    · rw [indicator_of_notMem (show w ∉ {w : Cx | ∀ u ≤ t, y + w u ∈ Lev.sector θ} from k1),
        indicator_of_notMem (fun h => k1 (e1.1 h.1)), mul_zero]
  simp only [h1]
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  have h2 : ∀ w : Cx, ∫⁻ y : ℂ, bk θ s W ξ δ (t, y + w t, rev t w) = ∫⁻ z : ℂ, bk θ s W ξ δ (t, z, rev t w) := fun w =>
    lintegral_add_right_eq_self (fun z => bk θ s W ξ δ (t, z, rev t w)) (w t)
  have mz : ∀ z, Measurable fun w : Cx => bk θ s W ξ δ (t, z, w) := fun z => hF.comp (by fun_prop)
  rw [lintegral_lintegral_swap mF.aemeasurable]
  simp only [h2]
  have mG : Measurable (Function.uncurry fun (w : Cx) (z : ℂ) => bk θ s W ξ δ (t, z, rev t w)) :=
    hF.comp (measurable_const.prodMk (measurable_snd.prodMk ((measurable_revC t).comp measurable_fst)))
  rw [lintegral_lintegral_swap mG.aemeasurable]
  refine lintegral_congr fun z => ?_
  have := lintegral_map (mz z) (measurable_revC t) (μ := wienerC)
  rw [map_revC] at this
  exact this.symm

end MoT.S24N17
