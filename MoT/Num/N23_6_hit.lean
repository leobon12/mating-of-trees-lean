import MoT.Num.N23_6_mass
import IGBlueprint.Lib.N78_TipOnce

/-! # 23.6: a whole-plane ray has no mass on its contacts with later times

At a fixed capacity `T` the future of the ray is a radial path in the complement of the past. Each point of the past is hit
by the future with probability zero (node 23.1, a fixed boundary point is not hit). The mass on a piece of the past depends
on the past only, so by Tonelli the contacts of the piece with the future have mass zero. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib

namespace MoT.N23.Rays

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric IGBlueprint.Lib.CurveBorel.sph_secondCountable
  IGBlueprint.Lib.PathMeasurable.sph_borel

/-- The capacity at the traversal time `u`. -/
def psi (u : ℝ) : ℝ := Real.log (u / (1 - u))

theorem psi_lt {u v : ℝ} (hu : 0 < u) (huv : u < v) (hv : v < 1) : psi u < psi v := by
  have h1 : 0 < 1 - u := by linarith
  have h2 : 0 < 1 - v := by linarith
  refine Real.log_lt_log (div_pos hu h1) ?_
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

theorem psi_le {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) (hv : v < 1) : psi u ≤ psi v := by
  rcases huv.lt_or_eq with h | h
  · exact (psi_lt hu h hv).le
  · rw [h]

theorem continuousOn_psi : ContinuousOn psi (Ioo 0 1) := by
  refine ContinuousOn.log (continuousOn_id.div (continuousOn_const.sub continuousOn_id) fun u hu => ?_) fun u hu => ?_
  · have := hu.2; exact (sub_pos.2 this).ne'
  · exact (div_pos hu.1 (sub_pos.2 hu.2)).ne'

theorem measurable_psi' : Measurable psi :=
  Real.measurable_log.comp (measurable_id.div (measurable_const.sub measurable_id))

/-- The path read from the record of the past and from the driver of the future. -/
def glued (T : ℝ) (F : N23_1.CutRecord × ℂ → Sph) (w : N23_1.CutRecord × (ℝ≥0 → ℝ)) (s : ℝ) : Sph :=
  if s ≤ T then pt ((w.1.2.1 s).2.2) else F (w.1, N20_1T.tipM (s - T).toNNReal w.2)

/-- The contents of the arcs of the past, read from the record. -/
def pastCont (d : ℝ) (z : N23_1.CutRecord) (s t : ℚ) : ℝ≥0∞ :=
  ⨆ n : ℕ, ⨅ e : ℚ, ⨅ _ : (e : ℝ) ∈ Ioo (0 : ℝ) (1 / (n + 1)),
    volume {x : ℂ | (⨅ u : ℚ, edist x ((z.2.1 (psi (max (s : ℝ) (min (t : ℝ) u)))).2.2)) ≤ ENNReal.ofReal e} *
      ENNReal.ofReal ((e : ℝ) ^ (d - 2))

theorem measurable_past (s : ℝ) : Measurable fun z : N23_1.CutRecord => (z.2.1 s).2.2 :=
  measurable_snd.comp (measurable_snd.comp
    ((measurable_pi_apply s).comp (measurable_fst.comp measurable_snd)))

theorem measurable_glued (T : ℝ) {F : N23_1.CutRecord × ℂ → Sph} (hF : Measurable F) (s : ℝ) :
    Measurable fun w : N23_1.CutRecord × (ℝ≥0 → ℝ) => glued T F w s := by
  unfold glued
  split_ifs
  · have hpt : Measurable pt := by
      haveI : BorelSpace Sph := ⟨rfl⟩
      exact OnePoint.continuous_coe.measurable
    exact hpt.comp ((measurable_past s).comp measurable_fst)
  · exact hF.comp (measurable_fst.prodMk ((N20_1T.measurable_tipM _).comp measurable_snd))

theorem measurable_pastCont (d : ℝ) (s t : ℚ) : Measurable fun z => pastCont d z s t := by
  refine Measurable.iSup fun n => Measurable.iInf fun e => Measurable.iInf fun _ => Measurable.mul_const ?_ _
  have hg : Measurable fun p : N23_1.CutRecord × ℂ =>
      ⨅ u : ℚ, edist p.2 ((p.1.2.1 (psi (max (s : ℝ) (min (t : ℝ) u)))).2.2) :=
    Measurable.iInf fun u => measurable_snd.edist ((measurable_past _).comp measurable_fst)
  exact measurable_measure_prodMk_left (ν := (volume : Measure ℂ)) (measurableSet_le hg measurable_const)

/-- The rational statement, read from the past and the future driver. -/
def Sep (d T : ℝ) (F : N23_1.CutRecord × ℂ → Sph) (s1 s2 t' t'' : ℚ) (w : N23_1.CutRecord × (ℝ≥0 → ℝ)) : Prop :=
  ∀ δ : ℚ, 0 < δ → ∃ (n : ℕ) (p q : Fin n → ℚ),
    (∀ r, s1 < p r ∧ p r ≤ q r ∧ q r < s2 ∧ ∃ m : ℕ, ∀ u v : ℚ, p r ≤ u → u ≤ q r → t' ≤ v → v ≤ t'' →
      1 / ((m : ℝ) + 1) ≤ dist (glued T F w (psi u)) (glued T F w (psi v))) ∧
    Pairwise (fun r r' => Disjoint (Icc (p r : ℝ) (q r)) (Icc (p r' : ℝ) (q r'))) ∧
    pastCont d w.1 s1 s2 ≤ (∑ r, pastCont d w.1 (p r) (q r)) + ENNReal.ofReal δ

theorem measurable_sep (d T : ℝ) {F : N23_1.CutRecord × ℂ → Sph} (hF : Measurable F) (s1 s2 t' t'' : ℚ) :
    Measurable fun w => Sep d T F s1 s2 t' t'' w := by
  unfold Sep
  refine Measurable.forall fun δ => measurable_const.imp ?_
  refine Measurable.exists fun n => Measurable.exists fun p => Measurable.exists fun q => ?_
  refine Measurable.and ?_ (measurable_const.and ?_)
  · refine Measurable.forall fun r => measurable_const.and (measurable_const.and (measurable_const.and ?_))
    refine Measurable.exists fun m => Measurable.forall fun u => Measurable.forall fun v => ?_
    refine measurable_const.imp (measurable_const.imp (measurable_const.imp (measurable_const.imp ?_)))
    exact measurableSet_setOfPred.1 (measurableSet_le measurable_const
      ((measurable_glued T hF _).dist (measurable_glued T hF _)))
  · exact measurableSet_setOfPred.1 (measurableSet_le ((measurable_pastCont d s1 s2).comp measurable_fst)
      ((Finset.measurable_sum _ fun r _ => (measurable_pastCont d _ _).comp measurable_fst).add measurable_const))

theorem cast_clamp (p q u : ℚ) : ((max p (min q u) : ℚ) : ℝ) = max (p : ℝ) (min (q : ℝ) u) := by
  push_cast; rfl

/-- Rational times of `[p,q]` converging to a given time. -/
theorem exists_rat_clamp {p q : ℚ} (hpq : p ≤ q) {u : ℝ} (hu : u ∈ Icc (p : ℝ) q) :
    ∃ w : ℕ → ℚ, (∀ n, p ≤ w n ∧ w n ≤ q) ∧ Tendsto (fun n => (w n : ℝ)) atTop (𝓝 u) := by
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  obtain ⟨w, hw⟩ := exists_rat_tendsto hu hpq'
  refine ⟨fun n => max p (min q (w n)), fun n => ⟨le_max_left _ _, max_le hpq (min_le_left _ _)⟩, ?_⟩
  simpa only [cast_clamp, coe_projIcc] using hw

/-- The arcs of a path `pt (a.η (psi u))` have the contents read from the record up to `T`. -/
theorem cont_eq_pastCont {d ρ T : ℝ} {a : PlaneRay} {A : Run}
    (hA : ∀ u ∈ Ioo (0 : ℝ) 1, A.run u = pt (a.η (psi u))) {s t : ℚ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1)
    (hT : psi t ≤ T) : cont d A s t = pastCont d (a.record ρ T) s t := by
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
  have ht' : (t : ℝ) < 1 := by exact_mod_cast ht
  have harea : ∀ e : ℝ, Metric.cthickening e (A.arc s t) =
      {x : ℂ | (⨅ u : ℚ, edist x (((a.record ρ T).2.1 (psi (max (s : ℝ) (min (t : ℝ) u)))).2.2)) ≤
        ENNReal.ofReal e} := by
    intro e
    ext x
    have h : Metric.infEDist x (A.arc s t) =
        ⨅ u : ℚ, edist x (((a.record ρ T).2.1 (psi (max (s : ℝ) (min (t : ℝ) u)))).2.2) := by
      rw [infEDist_arc A hst']
      refine iInf_congr fun u => ?_
      set v := max (s : ℝ) (min (t : ℝ) u) with hv
      have hvm : (projIcc (s : ℝ) t hst' u : ℝ) = v := coe_projIcc _ _ _ _
      have hv1 : (s : ℝ) ≤ v := le_max_left _ _
      have hv2 : v ≤ t := max_le hst' (min_le_left _ _)
      have h1 : v ∈ Ioo (0 : ℝ) 1 := ⟨hs'.trans_le hv1, hv2.trans_lt ht'⟩
      have h2 : psi v ≤ T := (psi_le h1.1 hv2 ht').trans hT
      have h3 : ((a.record ρ T).2.1 (psi v)).2.2 = a.η (psi v) := by
        change a.η (min (psi v) T) = _
        rw [min_eq_left h2]
      rw [hvm, hA v h1, h3, if_neg (show pt (a.η (psi v)) ≠ OnePoint.infty from OnePoint.coe_ne_infty _)]
      rfl
    change Metric.infEDist x (A.arc s t) ≤ ENNReal.ofReal e ↔ _
    rw [h]
    rfl
  unfold cont pastCont
  rw [rfil_basis_nat.liminf_eq_iSup_iInf]
  simp only [area, harea, mem_preimage, iSup_pos]

/-- **Forward contacts carry no mass** on the paths of a whole-plane ray: the countable event holds almost surely. -/
theorem ae_good (p : Seed) (hp : p.good) (hq : p.q < 4) {d : ℝ} (hd : d ≤ 2) :
    ∀ᵐ a ∂p.rayLaw, ∀ A : Run, (∀ u ∈ Ioo (0 : ℝ) 1, A.run u = pt (a.η (psi u))) → Good d A := by
  have main : ∀ s1 s2 t' t'' : ℚ, 0 < s1 → s1 < s2 → s2 < t' → t' < t'' → t'' < 1 →
      ∀ᵐ a ∂p.rayLaw, ∀ A : Run, (∀ u ∈ Ioo (0 : ℝ) 1, A.run u = pt (a.η (psi u))) →
        Cond d A s1 s2 → Cut d A s1 s2 t' t'' := by
    intro s1 s2 t' t'' h0 h12 h2 h3 h4
    have h0' : (0 : ℝ) < s1 := by exact_mod_cast h0
    have h12' : (s1 : ℝ) < s2 := by exact_mod_cast h12
    have h2' : (s2 : ℝ) < t' := by exact_mod_cast h2
    have h3' : (t' : ℝ) < t'' := by exact_mod_cast h3
    have h4' : (t'' : ℝ) < 1 := by exact_mod_cast h4
    have hs2 : (s2 : ℝ) < 1 := h2'.trans (h3'.trans h4')
    have ht' : (0 : ℝ) < t' := h0'.trans (h12'.trans h2')
    set T : ℝ := (psi s2 + psi t') / 2 with hT
    have hpsi : psi s2 < psi t' := psi_lt (h0'.trans h12') h2' (h3'.trans h4')
    have hT1 : psi s2 < T := by rw [hT]; linarith
    have hT2 : T < psi t' := by rw [hT]; linarith
    have hpast : ∀ u ∈ Icc (s1 : ℝ) s2, psi u < T := fun u hu =>
      (psi_le (h0'.trans_le hu.1) hu.2 hs2).trans_lt hT1
    have hfut : ∀ v ∈ Icc (t' : ℝ) t'', T < psi v := fun v hv =>
      hT2.trans_le (psi_le ht' hv.1 (hv.2.trans_lt h4'))
    -- the restart at `T`
    obtain ⟨hq0, hρ⟩ := id hp
    have hL := N38_6Fin.wp_law' (ρ := p.ρ) p.μ hq0 hρ
    have h23 := N23_1Strict.n23_1_strict p hp hq
    have hrl : p.rayLaw = wpLaw p.q p.ρ p.μ := rfl
    have hords := h23.1
    have hpol := h23.2.2.2
    rw [hrl] at hords ⊢
    set P := wpLaw p.q p.ρ p.μ with hP
    have : IsProbabilityMeasure P := hL.1
    have : Nonempty Radial := ⟨⟨0, 0, 0⟩⟩
    have hG := (hL.2.2 T).2.2
    obtain ⟨κ, hκ, hκK, hlaw⟩ := N1_1.map_pair_eq_compProd hG
    obtain ⟨F, hFm, hFread⟩ := N23_1.exists_record_chart T
    have hgen : ∀ᵐ a ∂P, a.generated := hL.2.1.mono fun a h => h.1
    set N : Set (N23_1.CutRecord × Radial) := {x | ¬ Sep d T F s1 s2 t' t'' (x.1, x.2.W)} with hN
    have hNm : MeasurableSet N := by
      have h : Measurable fun x : N23_1.CutRecord × Radial => (x.1, x.2.W) :=
        measurable_fst.prodMk (N20_1R.measurable_W.comp measurable_snd)
      exact (measurableSet_setOfPred.2 ((measurable_sep d T hFm s1 s2 t' t'').comp h)).compl
    set f : N23_1.CutRecord → ℝ≥0∞ := fun z => κ z (Prod.mk z ⁻¹' N) with hf
    have hfm : Measurable f := Kernel.measurable_kernel_prodMk_left hNm
    -- the glued path of a good ray is its path
    have hreal : ∀ a : PlaneRay, a.generated → ∀ s : ℝ,
        glued T F (a.record p.ρ T, (a.inward T).W) s = pt (a.η s) := by
      intro a hg s
      unfold glued
      split_ifs with h
      · change pt (a.η (min s T)) = _
        rw [min_eq_left h]
      · have hW : Continuous (a.inward T).W := (N28_1Fin.inward_allGen hg T).cont
        have htip := N20_1T.tipM_eq (t := (s - T).toNNReal) hW
          ((N28_1Fin.inward_allGen hg T).gen0 _)
        change F (a.record p.ρ T, N20_1T.tipM (s - T).toNNReal (a.inward T).W) = _
        rw [htip, hFread a hg p.ρ _ (N28_1Fin.tip_closure hg T _)]
        have h1 := (N28_1Fin.step_at hg T (s - T).toNNReal).2.1
        have h2 : T + ((s - T).toNNReal : ℝ) = s := by
          rw [Real.coe_toNNReal _ (sub_nonneg.2 (le_of_not_ge h)), add_sub_cancel]
        rw [h2] at h1
        exact h1
    -- almost every past for which the piece satisfies `Cond` has no bad future
    have hzero : ∀ᵐ a ∂P, ∀ A : Run, (∀ u ∈ Ioo (0 : ℝ) 1, A.run u = pt (a.η (psi u))) →
        Cond d A s1 s2 → f (a.record p.ρ T) = 0 := by
      filter_upwards [hgen, hords, N38_6Fin.freshStep p.q p.ρ p.μ hq0 hρ T, ae_of_ae_map hG.1 hκK]
        with a hg hord ht hk A hA hC
      obtain ⟨ν, hνf, hν, hc, hrat⟩ := exists_mass hC h12.le
      set z := a.record p.ρ T with hz
      have hat := N24_5Ray.atTip_of_generated hg T
      have hX := ((hg T).2.2.2 T le_rfl).1
      have hx : a.v T + 2 * π - a.w T ∈ Icc (0 : ℝ) (2 * π) := by
        have h1 : a.v T + 2 * π - a.w T = 2 * π - a.X T := by unfold PlaneRay.v; ring
        rw [h1]
        have h2 : a.X T ∈ Icc (0 : ℝ) (2 * π) := hX
        exact ⟨by linarith [h2.2], by linarith [h2.1]⟩
      have hmap := N28_1Fin.radial_reciprocal_map (q := p.q) (μ := -p.μ) (w := a.w T)
        (v := a.v T) hρ hx
      -- good futures
      have hgood : ∀ᵐ r ∂κ z, r.life = ⊤ ∧ r.valid ∧ Continuous r.W := by
        have hrad : ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) (a.w T) (a.v T + 2 * π - a.w T),
            r.life = ⊤ ∧ r.valid ∧ Continuous r.W :=
          (N20_1G.good hq0 hρ hx).mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩
        rw [← hmap] at hrad
        have hrad' := ae_of_ae_map (N20_1R.measurable_Sh _).aemeasurable hrad
        rw [hk]
        exact hrad'.mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2⟩
      -- a fixed point of the past is not hit by the future
      have hpt : ∀ s < T, a.η s ≠ 0 → ∀ᵐ r ∂κ z, ((z, r.W), pt (a.η s)) ∉ N23_1.futureTargetHit F := by
        intro s hs hne
        have hfin := N78_TipOnce.finite_preimage (s := s) (t := T) hg hne (hord T).2.1
        have hstart : ∀ y ∈ {y ∈ circle | a.inv T (pt y) = pt (a.η s)}, y ≠ cis (a.w T) := by
          rintro y hy rfl
          have h1 : a.inv T (pt (cis (a.w T))) = pt (a.η T) := hat.2
          exact ht.2 ⟨s, hs, (OnePoint.coe_injective (h1.symm.trans hy.2)).symm⟩
        have hrad : ∀ᵐ r ∂OneRadial p.q p.ρ (-p.μ) (a.w T) (a.v T + 2 * π - a.w T),
            (r.life = ⊤ ∧ r.valid ∧ Continuous r.W) ∧
            ∀ y ∈ {y ∈ circle | a.inv T (pt y) = pt (a.η s)}, y ∉ range r.tip := by
          refine ((N20_1G.good hq0 hρ hx).mono fun r hr => ⟨hr.1, hr.2.1, hr.2.2.1⟩).and ?_
          exact (ae_ball_iff hfin.countable).2 fun y hy => hpol _ _ hx y hy.1 (hstart y hy)
        rw [← hmap] at hrad
        have hrad' := ae_of_ae_map (N20_1R.measurable_Sh _).aemeasurable hrad
        rw [hk]
        refine hrad'.mono fun r hr hhit => ?_
        obtain ⟨⟨hlife, hvalid, hW⟩, hmiss⟩ := hr
        have hW' : Continuous r.W := hW
        have hv' : r.valid := hvalid
        have hl' : r.life = ⊤ := hlife
        obtain ⟨τ, hτ⟩ := (N23_1.futureTargetHit_iff hg (hFread a hg p.ρ) hW' hv' hl' _).1 hhit
        have htip : r.tip τ ∈ closure D :=
          RadSew.tip_mem_closure hW' (hv'.2 τ (by rw [hl']; exact ENNReal.coe_lt_top))
        rcases N28_1Fin.closure_D_cases htip with hD | hc
        · have h1 := hat.1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hD)
          rw [hτ] at h1
          have hmem : pt (a.η s) ∈ pt '' a.trace T :=
            mem_image_of_mem _ (mem_insert_of_mem _ (mem_image_of_mem _ (mem_Iic.2 hs.le)))
          exact connectedComponentIn_subset _ _ h1 hmem
        · exact hmiss _ ⟨hc, hτ⟩ ⟨τ, rfl⟩
      -- Tonelli
      have hηc := N24_5.continuous_η_of_generated hg
      set μ : Measure ℝ := ν.restrict (Icc (s1 : ℝ) s2) with hμ
      set e : ℝ → ℂ := fun u => a.η (psi u) with he
      have hem : Measurable e := hηc.measurable.comp measurable_psi'
      set B : Set (ℝ × Radial) := {x | ((z, x.2.W), pt (e x.1)) ∈ N23_1.futureTargetHit F} with hB
      have hBm : MeasurableSet B := by
        have hptm : Measurable pt := by
          haveI : BorelSpace Sph := ⟨rfl⟩
          exact OnePoint.continuous_coe.measurable
        have h1 : Measurable fun x : ℝ × Radial => ((z, x.2.W), pt (e x.1)) :=
          (measurable_const.prodMk (N20_1R.measurable_W.comp measurable_snd)).prodMk
            (hptm.comp (hem.comp measurable_fst))
        exact h1 (N23_1.measurableSet_futureTargetHit hFm)
      have hzero0 : ∀ᵐ u ∂μ, e u ≠ 0 := by
        have hsub : {u | u ∈ Icc (s1 : ℝ) s2 ∧ e u = 0}.Subsingleton := by
          intro u hu v hv
          refine hC.inj hu.1 hv.1 ?_
          have h1 : ∀ w ∈ Icc (s1 : ℝ) s2, A.run w = pt (e w) := fun w hw =>
            hA w ⟨h0'.trans_le hw.1, hw.2.trans_lt hs2⟩
          rw [h1 u hu.1, h1 v hv.1, hu.2, hv.2]
        have h0μ : μ {u | u ∈ Icc (s1 : ℝ) s2 ∧ e u = 0} = 0 := by
          rcases hsub.eq_empty_or_singleton with h | ⟨w, h⟩
          · rw [h, measure_empty]
          · rw [h]
            exact le_antisymm ((Measure.restrict_apply_le _ _).trans (hν w).le) zero_le
        filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0μ, ae_restrict_mem measurableSet_Icc] with u h1 h2 h3
        exact h1 ⟨h2, h3⟩
      have hprod : (μ.prod (κ z)) B = 0 := by
        rw [Measure.prod_apply hBm]
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hzero0, ae_restrict_mem measurableSet_Icc] with u hu hu'
        exact measure_eq_zero_iff_ae_notMem.2 (hpt (psi u) (hpast u hu') hu)
      have hsec : ∀ᵐ r ∂κ z, μ ((fun u => (u, r)) ⁻¹' B) = 0 := by
        rw [Measure.prod_apply_symm hBm] at hprod
        exact (lintegral_eq_zero_iff (measurable_measure_prodMk_right hBm)).1 hprod
      -- good futures with no mass on the hit points satisfy the rational statement
      refine measure_eq_zero_iff_ae_notMem.2 ?_
      filter_upwards [hgood, hsec] with r hr hr0 hbad
      apply hbad
      change Sep d T F s1 s2 t' t'' (z, r.W)
      intro δ hδ
      obtain ⟨hlife, hvalid, hW⟩ := hr
      set Q : ℝ → Sph := fun s => glued T F (z, r.W) s with hQ
      have hQfut : ∀ s, T < s → Q s = a.inv T (pt (r.tip (s - T).toNNReal)) := by
        intro s hs
        have hgenr : diskGenerated r.W (s - T).toNNReal :=
          hvalid.2 _ (by rw [hlife]; exact ENNReal.coe_lt_top)
        simp only [hQ, glued, if_neg (not_le.2 hs)]
        rw [N20_1T.tipM_eq hW hgenr]
        exact hFread a hg p.ρ _ (RadSew.tip_mem_closure hW hgenr)
      have hQc : ContinuousOn (fun v => Q (psi v)) (Icc (t' : ℝ) t'') := by
        have htt (t : ℝ≥0) : r.tip t ∈ closure D :=
          RadSew.tip_mem_closure hW (hvalid.2 t (by rw [hlife]; exact ENNReal.coe_lt_top))
        have hcr : Continuous r.tip :=
          continuousOn_univ.1 (hvalid.1.mono fun t _ => by rw [hlife]; exact ENNReal.coe_lt_top)
        have hci : ContinuousOn (a.inv T ∘ pt) (closure D) :=
          (hat.1.1.2).comp OnePoint.continuous_coe.continuousOn
            (fun w hw => image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hw, rfl⟩)
        have hrc : Continuous fun s : ℝ => a.inv T (pt (r.tip (s - T).toNNReal)) :=
          continuousOn_univ.1 (hci.comp (hcr.comp
            (continuous_real_toNNReal.comp (continuous_id.sub continuous_const))).continuousOn (fun s _ => htt _))
        refine (hrc.comp_continuousOn (continuousOn_psi.mono fun v hv => ?_)).congr fun v hv => ?_
        · exact ⟨ht'.trans_le hv.1, hv.2.trans_lt h4'⟩
        · exact hQfut _ (hfut v hv)
      set K : Set Sph := (fun v => Q (psi v)) '' Icc (t' : ℝ) t'' with hK
      have hKc : IsCompact K := isCompact_Icc.image_of_continuousOn hQc
      have hrun : ∀ u ∈ Icc (s1 : ℝ) s2, A.run u = pt (e u) := fun u hu =>
        hA u ⟨h0'.trans_le hu.1, hu.2.trans_lt hs2⟩
      have hnull : ν {u | u ∈ Icc (s1 : ℝ) s2 ∧ A.run u ∈ K} = 0 := by
        have hsub : {u | u ∈ Icc (s1 : ℝ) s2 ∧ A.run u ∈ K} ⊆
            ((fun u => (u, r)) ⁻¹' B) ∩ Icc (s1 : ℝ) s2 := by
          rintro u ⟨hu, v, hv, huv⟩
          refine ⟨?_, hu⟩
          change ((z, r.W), pt (e u)) ∈ N23_1.futureTargetHit F
          refine (N23_1.futureTargetHit_iff hg (hFread a hg p.ρ) hW hvalid hlife _).2 ⟨(psi v - T).toNNReal, ?_⟩
          rw [← hQfut _ (hfut v hv), ← hrun u hu]
          exact huv
        refine measure_mono_null hsub (le_antisymm ?_ zero_le)
        rw [← Measure.restrict_apply' measurableSet_Icc]
        exact hr0.le
      obtain ⟨n, pp, qq, k1, k2, k3⟩ := exists_rat_intervals (ν := ν) hν h12 (A.continuous).continuousOn
        hKc.isClosed hnull (δ := ENNReal.ofReal δ) (ENNReal.ofReal_pos.2 (by exact_mod_cast hδ)).ne'
      have hval : ∀ x y : ℚ, s1 ≤ x → x ≤ y → y ≤ s2 → ν (Icc (x : ℝ) y) = pastCont d z x y := by
        intro x y hx1 hxy hy
        rw [hrat x y hx1 hxy hy]
        exact cont_eq_pastCont hA (h0.trans_le hx1) hxy
          (hy.trans_lt (h2.trans (h3.trans h4)))
          ((psi_le (by exact_mod_cast h0.trans_le (hx1.trans hxy)) (by exact_mod_cast hy) hs2).trans hT1.le)
      refine ⟨n, pp, qq, fun i => ⟨(k1 i).1, (k1 i).2.1, (k1 i).2.2.1, ?_⟩, k2, ?_⟩
      · have hsubI : Icc (pp i : ℝ) (qq i) ⊆ Icc (s1 : ℝ) s2 :=
          Icc_subset_Icc (by exact_mod_cast (k1 i).1.le) (by exact_mod_cast (k1 i).2.2.1.le)
        have hcpt : IsCompact (A.run '' Icc (pp i : ℝ) (qq i)) := isCompact_Icc.image (A.continuous)
        have hsep : ∃ m : ℕ, ∀ x ∈ A.run '' Icc (pp i : ℝ) (qq i), ∀ y ∈ K, 1 / ((m : ℝ) + 1) ≤ dist x y := by
          obtain ⟨ρ, hρ0, hρ⟩ := (k1 i).2.2.2.exists_thickenings hcpt hKc.isClosed
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hρ0
          refine ⟨m, fun x hx y hy => hm.le.trans (not_lt.1 fun hlt => ?_)⟩
          exact disjoint_left.1 hρ (Metric.self_subset_thickening hρ0 _ hx)
            (Metric.mem_thickening_iff.2 ⟨y, hy, hlt⟩)
        obtain ⟨m, hm⟩ := hsep
        refine ⟨m, fun u v hu hu' hv hv' => ?_⟩
        have huI : (u : ℝ) ∈ Icc (pp i : ℝ) (qq i) := ⟨by exact_mod_cast hu, by exact_mod_cast hu'⟩
        have hu1 : glued T F (z, r.W) (psi u) = A.run u := by
          rw [hrun u (hsubI huI)]
          unfold glued
          rw [if_pos (hpast _ (hsubI huI)).le]
          change pt (a.η (min (psi u) T)) = _
          rw [min_eq_left (hpast _ (hsubI huI)).le]
        rw [hu1]
        exact hm _ ⟨_, huI, rfl⟩ _ ⟨v, ⟨by exact_mod_cast hv, by exact_mod_cast hv'⟩, rfl⟩
      · change pastCont d z s1 s2 ≤ (∑ i, pastCont d z (pp i) (qq i)) + _
        rw [← hval s1 s2 le_rfl h12.le le_rfl]
        refine k3.trans_eq (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_))
        exact hval _ _ (k1 i).1.le (k1 i).2.1 (k1 i).2.2.1.le
    -- the pasts with no bad future have no bad future almost surely
    have hsep : ∀ᵐ a ∂P, f (a.record p.ρ T) = 0 → Sep d T F s1 s2 t' t'' (a.record p.ρ T, (a.inward T).W) := by
      set N' : Set (N23_1.CutRecord × Radial) := N ∩ {x | f x.1 = 0} with hN'
      have hN'm : MeasurableSet N' := hNm.inter ((hfm.comp measurable_fst) (measurableSet_singleton 0))
      have hpair : AEMeasurable (fun a => (a.record p.ρ T, a.inward T)) P := hG.1.prodMk hG.2.1
      have hnull : P.map (fun a => (a.record p.ρ T, a.inward T)) N' = 0 := by
        rw [hlaw, Measure.compProd_apply hN'm]
        refine (lintegral_congr fun z => ?_).trans lintegral_zero
        by_cases h : f z = 0
        · exact measure_mono_null (preimage_mono inter_subset_left) h
        · have : Prod.mk z ⁻¹' N' = ∅ := eq_empty_of_forall_notMem fun r hr => h hr.2
          rw [this, measure_empty]
      refine (ae_of_ae_map hpair (measure_eq_zero_iff_ae_notMem.1 hnull)).mono fun a ha h => ?_
      by_contra hc
      exact ha ⟨hc, h⟩
    filter_upwards [hzero, hsep, hgen] with a h1 h2' hg A hA hC δ hδ
    have hS := h2' (h1 A hA hC)
    obtain ⟨n, pp, qq, k1, k2, k3⟩ := hS δ hδ
    have hrun : ∀ u ∈ Ioo (0 : ℝ) 1, glued T F (a.record p.ρ T, (a.inward T).W) (psi u) = A.run u := by
      intro u hu
      rw [hreal a hg, hA u hu]
    have hval : ∀ x y : ℚ, s1 ≤ x → x ≤ y → y ≤ s2 → cont d A x y = pastCont d (a.record p.ρ T) x y :=
      fun x y hx1 hxy hy => cont_eq_pastCont hA (h0.trans_le hx1) hxy (hy.trans_lt (h2.trans (h3.trans h4)))
        ((psi_le (by exact_mod_cast h0.trans_le (hx1.trans hxy)) (by exact_mod_cast hy) hs2).trans hT1.le)
    refine ⟨n, pp, qq, fun i => ⟨(k1 i).1, (k1 i).2.1, (k1 i).2.2.1, ?_⟩, k2, ?_⟩
    · obtain ⟨m, hm⟩ := (k1 i).2.2.2
      refine disjoint_left.2 ?_
      rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hyx⟩
      obtain ⟨xs, hxs, hxl⟩ := exists_rat_clamp (k1 i).2.1 hx
      obtain ⟨ys, hys, hyl⟩ := exists_rat_clamp h3.le hy
      have hlim : Tendsto (fun j => dist (A.run (xs j)) (A.run (ys j))) atTop (𝓝 (dist (A.run x) (A.run y))) :=
        (((A.continuous).tendsto x).comp hxl).dist (((A.continuous).tendsto y).comp hyl)
      have h1m : 1 / ((m : ℝ) + 1) ≤ dist (A.run x) (A.run y) := by
        refine ge_of_tendsto hlim (Eventually.of_forall fun j => ?_)
        have hxI : (xs j : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          have a1 : (s1 : ℝ) < pp i := by exact_mod_cast (k1 i).1
          have a2 : (qq i : ℝ) < s2 := by exact_mod_cast (k1 i).2.2.1
          have a3 : (pp i : ℝ) ≤ xs j := by exact_mod_cast (hxs j).1
          have a4 : (xs j : ℝ) ≤ qq i := by exact_mod_cast (hxs j).2
          exact ⟨by linarith only [h0', a1, a3], by linarith only [a4, a2, hs2]⟩
        have hyI : (ys j : ℝ) ∈ Ioo (0 : ℝ) 1 := by
          have a3 : (t' : ℝ) ≤ ys j := by exact_mod_cast (hys j).1
          have a4 : (ys j : ℝ) ≤ t'' := by exact_mod_cast (hys j).2
          exact ⟨by linarith only [ht', a3], by linarith only [a4, h4']⟩
        rw [← hrun _ hxI, ← hrun _ hyI]
        exact hm _ _ (hxs j).1 (hxs j).2 (hys j).1 (hys j).2
      rw [hyx, dist_self] at h1m
      exact absurd h1m (not_le.2 (by positivity))
    · rw [hval s1 s2 le_rfl h12.le le_rfl]
      refine k3.trans_eq (congrArg (· + _) (Finset.sum_congr rfl fun i _ => ?_))
      exact (hval _ _ (k1 i).1.le (k1 i).2.1 (k1 i).2.2.1.le).symm
  have hall : ∀ᵐ a ∂p.rayLaw, ∀ s1 s2 t' t'' : ℚ, 0 < s1 → s1 < s2 → s2 < t' → t' < t'' → t'' < 1 →
      ∀ A : Run, (∀ u ∈ Ioo (0 : ℝ) 1, A.run u = pt (a.η (psi u))) → Cond d A s1 s2 → Cut d A s1 s2 t' t'' := by
    refine ae_all_iff.2 fun s1 => ae_all_iff.2 fun s2 => ae_all_iff.2 fun t' => ae_all_iff.2 fun t'' => ?_
    by_cases h : 0 < s1 ∧ s1 < s2 ∧ s2 < t' ∧ t' < t'' ∧ t'' < 1
    · obtain ⟨a0, a1, a2, a3, a4⟩ := h
      exact (main s1 s2 t' t'' a0 a1 a2 a3 a4).mono fun a ha _ _ _ _ _ => ha
    · exact Eventually.of_forall fun a a0 a1 a2 a3 a4 => absurd ⟨a0, a1, a2, a3, a4⟩ h
  filter_upwards [hall] with a ha A hA s1 s2 t' t'' a0 a1 a2 a3 a4
  exact ha s1 s2 t' t'' a0 a1 a2 a3 a4 A hA

end MoT.N23.Rays
