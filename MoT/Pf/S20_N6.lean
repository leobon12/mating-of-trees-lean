import MoT.SfcInverseDef
import MoT.Pf.S17_N1
import MoT.SfcConeDef

/-!
# 20.N20.6: the walks at all times

From N17.1 it uses `n17_1_balls`.
`thm20_1_of` is Theorem 20.1, `MoT.Sfc.thm20_1`, from the same three; its field `merge` is proved here
(`merge_clause`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S20_N6

/-- 20.N20.5: the fields `cont`, `low`, `dist`, `net`, `glue`, `contMap`, `ray` of `TreeOf`. -/
def N20_5Stmt : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (_ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (_ : Coupled γ P h ξ) (z : ℕ → ℂ) (_ : DenseRange z),
    ∀ᵐ x ∂P,
      let η := quantumCurve γ (h x) (ξ x)
      let S := markTimes η z
      ∀ i : Side,
        let Z := fun t => coord i (lengthPair γ (h x) η t)
        Continuous Z ∧
        (Tendsto (fun t => sInf (Z '' Icc 0 t)) atTop atBot ∧
          Tendsto (fun t => sInf (Z '' Icc t 0)) atBot atBot) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → let A := walk (γ ^ 2) η s i; let B := walk (γ ^ 2) η t i
          treeDist Z s t = (wallLen γ (h x) A (Icc 0 (A.merger B).1)).toReal +
            (wallLen γ (h x) B (Icc 0 (A.merger B).2)).toReal) ∧
        (∀ s ∈ S, ∀ t ∈ S, increment γ (h x) η i s t = Z t - Z s) ∧
        (∀ s t, (s, t) ∈ treeRel Z → η.η s = η.η t) ∧
        (∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist Z s t < δ → ‖η.η s - η.η t‖ < ε) ∧
        ∀ t ∈ S, ∀ a ∈ Ico (0 : ℝ) 1, let A := walk (γ ^ 2) η t i
          A.run a = pt (lengthWalk η.η Z t (wallLen γ (h x) A (Icc 0 a)).toReal)

/-! ### The last times of a path which is unbounded below -/

section Path

variable {z : ℝ → ℝ}

theorem exists_left (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot) (c T : ℝ) :
    ∃ r ≤ T, z r < c := by
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hz).bddBelow (α := ℝ) (s := z '' Icc (min T 0) 0)
  obtain ⟨T', h1, h2⟩ := ((hlow.eventually (eventually_lt_atBot (min c B))).and
    (eventually_le_atBot (min T 0))).exists
  have hne : (z '' Icc T' 0).Nonempty :=
    (nonempty_Icc.2 (h2.trans (min_le_right _ _))).image z
  obtain ⟨_, ⟨r, hr, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne h1
  refine ⟨r, ?_, hlt.trans_le (min_le_left _ _)⟩
  by_contra hc
  have : B ≤ z r := hB ⟨r, ⟨(min_le_left _ _).trans (not_le.1 hc).le, hr.2⟩, rfl⟩
  exact absurd (hlt.trans_le (min_le_right _ _)) (not_lt.2 this)

theorem exists_right (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc 0 t)) atTop atBot) (c T : ℝ) :
    ∃ r ≥ T, z r < c := by
  have e : (fun t => sInf ((fun r => z (-r)) '' Icc t 0)) = fun t => sInf (z '' Icc 0 (-t)) := by
    funext t
    rw [← image_image z (fun r : ℝ => -r), image_neg_eq_neg, neg_Icc, neg_zero]
  obtain ⟨r, hr, h⟩ := exists_left (z := fun r => z (-r)) (hz.comp continuous_neg)
    (by rw [e]; exact hlow.comp tendsto_neg_atBot_atTop) c (-T)
  exact ⟨-r, le_neg_of_le_neg hr, h⟩

/-- The last time at level `z t - u` is at this level, and after it the path stays above. -/
theorem lastTime_spec (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot) (t : ℝ)
    {u : ℝ} (hu : 0 ≤ u) :
    lastTime z t u ≤ t ∧ z (lastTime z t u) = z t - u ∧ ∀ s ∈ Ioc (lastTime z t u) t, z t - u < z s := by
  have hcl : IsClosed {s | s ≤ t ∧ z s ≤ z t - u} := isClosed_Iic.inter (isClosed_le hz continuous_const)
  have hbd : BddAbove {s | s ≤ t ∧ z s ≤ z t - u} := ⟨t, fun s hs => hs.1⟩
  obtain ⟨r, hr, hlt⟩ := exists_left hz hlow (z t - u) t
  have hm : lastTime z t u ∈ {s | s ≤ t ∧ z s ≤ z t - u} := hcl.csSup_mem ⟨r, hr, hlt.le⟩ hbd
  have hup : ∀ s ∈ {s | s ≤ t ∧ z s ≤ z t - u}, s ≤ lastTime z t u := fun s hs => le_csSup hbd hs
  refine ⟨hm.1, ?_, fun s hs => ?_⟩
  · obtain ⟨s, hs, he⟩ := intermediate_value_Icc hm.1 hz.continuousOn
      (show z t - u ∈ Icc (z (lastTime z t u)) (z t) from ⟨hm.2, by linarith⟩)
    have : s = lastTime z t u := le_antisymm (hup s ⟨hs.2, he.le⟩) hs.1
    rwa [this] at he
  · by_contra hc
    exact absurd (hup s ⟨hs.2, not_lt.1 hc⟩) (not_le.2 hs.1)

/-- Two times see the same last times below the levels of the whole interval between them. -/
theorem lastTime_agree {s t u : ℝ} (h : ∀ r ∈ uIcc s t, z t - u < z r) {w : ℝ} (hw : 0 ≤ w) :
    lastTime z s (u + w + (z s - z t)) = lastTime z t (u + w) := by
  unfold lastTime
  congr 1
  ext r
  have e : z s - (u + w + (z s - z t)) = z t - (u + w) := by ring
  simp only [mem_ofPred_eq, e]
  refine and_congr_left fun hr => ?_
  have hn : r ∉ uIcc s t := fun hm => by linarith [h r hm]
  rw [mem_uIcc] at hn
  push Not at hn
  constructor
  · intro hs
    by_contra hc
    exact absurd (hn.2 (not_le.1 hc).le) (not_lt.2 hs)
  · intro ht
    by_contra hc
    exact absurd (hn.1 (not_le.1 hc).le) (not_lt.2 ht)

theorem lastTime_anti (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot) (t : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : lastTime z t v ≤ lastTime z t u := by
  have h := lastTime_spec hz hlow t (hu.trans huv)
  exact le_csSup ⟨t, fun s hs => hs.1⟩ ⟨h.1, by rw [h.2.1]; linarith⟩

/-- The tree distance along the ray is the difference of the levels. -/
theorem treeDist_lastTime (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot) (t : ℝ)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : treeDist z (lastTime z t u) (lastTime z t v) = |u - v| := by
  wlog huv : u ≤ v generalizing u v
  · have := this hv hu (le_of_not_ge huv)
    rw [treeDist, uIcc_comm, abs_sub_comm, ← this, treeDist]
    ring
  have h1 := lastTime_spec hz hlow t hu
  have h2 := lastTime_spec hz hlow t hv
  have hle := lastTime_anti hz hlow t hu huv
  have hmin : sInf (z '' uIcc (lastTime z t u) (lastTime z t v)) = z (lastTime z t v) := by
    rw [uIcc_of_ge hle]
    refine IsLeast.csInf_eq ⟨⟨_, left_mem_Icc.2 hle, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    rcases eq_or_lt_of_le hr.1 with he | hlt
    · rw [he]
    · rw [h2.2.1]
      exact (h2.2.2 r ⟨hlt, hr.2.trans h1.1⟩).le
  rw [treeDist, hmin, h1.2.1, h2.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 huv)]
  ring

/-! ### The walk at one time -/

variable {η : ℝ → ℂ}

theorem continuousOn_lengthWalk (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot)
    (hmap : ∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist z s t < δ → ‖η s - η t‖ < ε)
    (t : ℝ) : ContinuousOn (lengthWalk η z t) (Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro u0 (hu0 : 0 ≤ u0) ε hε
  obtain ⟨δ, hδ, H⟩ := hmap (lastTime z t (u0 + 1)) t ε hε
  have mem : ∀ u, 0 ≤ u → u ≤ u0 + 1 → lastTime z t u ∈ Icc (lastTime z t (u0 + 1)) t := fun u hu h =>
    ⟨lastTime_anti hz hlow t hu h, (lastTime_spec hz hlow t hu).1⟩
  refine ⟨min δ 1, lt_min hδ one_pos, fun u (hu : 0 ≤ u) hd => ?_⟩
  rw [Real.dist_eq] at hd
  have h1 : u ≤ u0 + 1 := by linarith [(abs_lt.1 (hd.trans_le (min_le_right _ _))).2]
  rw [dist_eq_norm]
  refine H _ (mem u hu h1) _ (mem u0 hu0 (by linarith)) ?_
  rw [treeDist_lastTime hz hlow t hu hu0]
  exact hd.trans_le (min_le_left _ _)

theorem tendsto_lastTime (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot) (t : ℝ) :
    Tendsto (lastTime z t) atTop atBot := by
  rw [tendsto_atBot]
  intro T
  obtain ⟨B, hB⟩ := (isCompact_Icc.image hz).bddBelow (α := ℝ) (s := z '' Icc (min T t) t)
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_gt_atTop (z t - B)] with u hu hub
  have h := lastTime_spec hz hlow t hu
  by_contra hc
  have : B ≤ z (lastTime z t u) := hB ⟨_, ⟨(min_le_left _ _).trans (not_le.1 hc).le, h.1⟩, rfl⟩
  rw [h.2.1] at this
  linarith

theorem tendsto_norm_of_pole {η : ℝ → ℂ} {l : Filter ℝ} (h : Tendsto (pt ∘ η) l (𝓝 pole)) :
    Tendsto (fun s => ‖η s‖) l atTop := by
  rw [tendsto_atTop]
  intro R
  have ho : IsOpen (((↑) : ℂ → Sph) '' Metric.closedBall 0 R)ᶜ :=
    OnePoint.isOpen_compl_image_coe.2 ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
  have hm : pole ∈ (((↑) : ℂ → Sph) '' Metric.closedBall 0 R)ᶜ := by
    rintro ⟨w, _, hw⟩
    exact OnePoint.coe_ne_infty w hw
  filter_upwards [h.eventually (ho.mem_nhds hm)] with s hs
  by_contra hc
  exact hs ⟨η s, by simpa using (not_le.1 hc).le, rfl⟩

/-- A point on the ray of an earlier time near `t`, away from the tip, is on the ray of `t`. -/
theorem ray_absorb (hz : Continuous z) (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot)
    (hη : Continuous η)
    (hmap : ∀ a b, ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, treeDist z s t < δ → ‖η s - η t‖ < ε)
    (t : ℝ) (y : ℂ) (hy : y ≠ η t) :
    ∃ δ > 0, (∀ r, |r - t| < δ → η r ≠ y) ∧
      ∀ s ∈ Ioc (t - δ) t, ∀ u ≥ 0, lengthWalk η z s u = y → ∃ w ≥ 0, lengthWalk η z t w = y := by
  have hd : 0 < ‖y - η t‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
  obtain ⟨δ1, hδ1, H1⟩ := Metric.continuous_iff.1 hη t (‖y - η t‖ / 2) (by positivity)
  obtain ⟨δ', hδ', H⟩ := hmap (lastTime z t 1) (t + 1) (‖y - η t‖ / 2) (by positivity)
  obtain ⟨c, hc, hc1, hcδ⟩ : ∃ c > (0 : ℝ), c ≤ 1 / 3 ∧ c ≤ δ' / 3 :=
    ⟨min (1 / 3) (δ' / 3), lt_min (by norm_num) (by positivity), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨δ2, hδ2, H2⟩ := Metric.continuous_iff.1 hz t c hc
  have near : ∀ r, |r - t| < min δ1 δ2 → ‖η r - η t‖ < ‖y - η t‖ / 2 := fun r hr => by
    rw [← dist_eq_norm]
    exact H1 r (by rw [Real.dist_eq]; exact hr.trans_le (min_le_left _ _))
  refine ⟨min δ1 δ2, lt_min hδ1 hδ2, fun r hr he => ?_, fun s hs u hu hsu => ?_⟩
  · have := near r hr
    rw [he] at this
    linarith
  have hst : s ≤ t := hs.2
  have osc : ∀ r ∈ Icc s t, |z r - z t| < c := fun r hr => by
    rw [← Real.dist_eq]
    refine H2 r ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [hr.2])]
    linarith [hr.1, hs.1, min_le_right δ1 δ2]
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hst) hz.continuousOn
  have hmin' : ∀ r ∈ Icc s t, z m ≤ z r := fun r hr => hmin hr
  have hzm := abs_lt.1 (osc m hm)
  have hzs := abs_lt.1 (osc s (left_mem_Icc.2 hst))
  have hsm := hmin' s (left_mem_Icc.2 hst)
  by_cases hcase : u ≤ z s - z m
  · exfalso
    have hA := lastTime_spec hz hlow t zero_le_one
    have hAs : lastTime z t 1 < s := by
      by_contra hcon
      have := (abs_lt.1 (osc _ ⟨not_lt.1 hcon, hA.1⟩)).1
      rw [hA.2.1] at this
      linarith
    have hr := lastTime_spec hz hlow s hu
    have hAr : lastTime z t 1 ≤ lastTime z s u :=
      le_csSup ⟨s, fun a ha => ha.1⟩ ⟨hAs.le, by rw [hA.2.1]; linarith⟩
    have h0 : lastTime z s 0 = s :=
      IsGreatest.csSup_eq ⟨⟨le_rfl, by simp⟩, fun a ha => ha.1⟩
    have htd : treeDist z (lastTime z s u) s < δ' := by
      have e := treeDist_lastTime hz hlow s hu le_rfl
      rw [h0, sub_zero, abs_of_nonneg hu] at e
      rw [e]
      linarith
    have h1 := H _ ⟨hAr, by linarith [hr.1]⟩ s ⟨hAs.le, by linarith⟩ htd
    have h2 := near s (by
      rw [abs_of_nonpos (by linarith)]
      linarith [hs.1])
    rw [show η (lastTime z s u) = y from hsu] at h1
    have := norm_sub_le_norm_sub_add_norm_sub y (η s) (η t)
    linarith
  · push Not at hcase
    set w := u - (z s - z t) with hw
    have hw0 : 0 ≤ w := by
      have := hmin' t (right_mem_Icc.2 hst)
      linarith
    have hag := lastTime_agree (z := z) (s := s) (t := t) (u := w) (fun r hr => by
      rw [uIcc_of_le hst] at hr
      have := hmin' r hr
      linarith) (w := 0) le_rfl
    rw [add_zero, show w + (z s - z t) = u by rw [hw]; ring] at hag
    exact ⟨w, hw0, by rw [lengthWalk, ← hag]; exact hsu⟩

end Path

/-! ### The theorem -/

theorem marks_dense (c : Contour) (hη : Continuous c.η) (hsurj : Function.Surjective c.η)
    (hballs : ∀ a b, a < b → ∃ w, ∃ r > 0, c.η ⁻¹' Metric.ball w r ⊆ Ioo a b) (z : ℕ → ℂ) (hz : DenseRange z)
    (a b : ℝ) (hab : a < b) : ∃ s ∈ markTimes c z, s ∈ Ioo a b := by
  obtain ⟨w, r, hr, h⟩ := hballs a b hab
  obtain ⟨n, hn⟩ := hz.exists_dist_lt w hr
  have hsub : c.η ⁻¹' {z n} ⊆ Ioo a b := fun t ht => h (by
    rw [mem_preimage, mem_singleton_iff.1 ht, Metric.mem_ball, dist_comm]
    exact hn)
  refine ⟨c.through (z n), ⟨n, rfl⟩, hsub ?_⟩
  exact (isClosed_singleton.preimage hη).csInf_mem (hsurj (z n)) ⟨a, fun t ht => (hsub ht).1.le⟩

/-- **20.N20.6**, from 20.N20.5, 18.N18.7 and the quantum clock. -/
theorem n20_6_of (H5 : N20_5Stmt) (H18 : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ),
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume))) (Hq : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ))
    {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := fun i t => coord i (lengthPair γ (h x) η t)
      (∀ i : Side,
        (∀ t, ∀ u > 0, ∃ s ∈ markTimes η z, ∃ v ≥ 0, (lastTime (Z i) t u, lastTime (Z i) s v) ∈ treeRel (Z i) ∧
          ∀ w ≥ 0, lengthWalk η.η (Z i) t (u + w) = lengthWalk η.η (Z i) s (v + w)) ∧
        ∀ t, ContinuousOn (lengthWalk η.η (Z i) t) (Ici 0) ∧ lengthWalk η.η (Z i) t 0 = η.η t ∧
          Tendsto (fun u => ‖lengthWalk η.η (Z i) t u‖) atTop atTop) ∧
      ∀ t, cut η t = ⋃ i, lengthWalk η.η (Z i) t '' Ici 0 := by
  have hballs : ∀ᵐ x ∂P, ∀ a b, a < b → ∃ w, ∃ r > 0, (ξ x).η ⁻¹' Metric.ball w r ⊆ Ioo a b := by
    refine ae_of_ae_map (p := fun c : Contour => ∀ a b, a < b → ∃ w, ∃ r > 0, c.η ⁻¹' Metric.ball w r ⊆ Ioo a b)
      hC.curve.1 ?_
    rw [hC.curve.2]
    exact (MoT.Pf.S17_N1.n17_1_balls γ hγ).mono fun c h => h.1
  filter_upwards [H5 γ hγ P h ξ hC z hz, (H18 γ hγ P h ξ hC z (fun _ => 0) 0).1, Hq γ hγ P h ξ hC, hballs]
    with x h5 h18 hq hb
  have : NeBot (ae (volume : Measure (Fin 0 → ℝ))) := ae_neBot.2 fun h0 => by
    have := congrArg (fun μ : Measure (Fin 0 → ℝ) => μ univ) h0
    simp [volume_pi] at this
  obtain ⟨_, hG⟩ := h18.exists
  obtain ⟨-, hprop, hsurj, -, -, τ, -, -, hξ⟩ := hq
  intro η Z
  have hηc : Continuous η.η := hprop.1
  have hbη : ∀ a b, a < b → ∃ w, ∃ r > 0, η.η ⁻¹' Metric.ball w r ⊆ Ioo a b := by
    intro a b hab
    obtain ⟨w, r, hr, hsub⟩ := hb (τ.symm a) (τ.symm b) (τ.symm.strictMono hab)
    refine ⟨w, r, hr, fun t ht => ?_⟩
    have e : (ξ x).η (τ.symm t) = η.η t := by
      have := congrFun (congrArg Contour.η hξ) (τ.symm t)
      rw [this]
      exact congrArg η.η (τ.apply_symm_apply t)
    have := hsub (show τ.symm t ∈ (ξ x).η ⁻¹' Metric.ball w r by rw [mem_preimage, e]; exact ht)
    exact ⟨τ.symm.lt_iff_lt.1 this.1, τ.symm.lt_iff_lt.1 this.2⟩
  have dense := marks_dense η hηc hsurj hbη z hz
  have hZ : ∀ i, Continuous (Z i) := fun i => (h5 i).1
  have hlo : ∀ i, Tendsto (fun t => sInf (Z i '' Icc t 0)) atBot atBot := fun i => (h5 i).2.1.2
  have hhi : ∀ i, Tendsto (fun t => sInf (Z i '' Icc 0 t)) atTop atBot := fun i => (h5 i).2.1.1
  have hglue : ∀ i s t, (s, t) ∈ treeRel (Z i) → η.η s = η.η t := fun i => (h5 i).2.2.2.2.1
  have hmap := fun i => (h5 i).2.2.2.2.2.1
  refine ⟨fun i => ⟨fun t u hu => ?_, fun t => ⟨continuousOn_lengthWalk (hZ i) (hlo i) (hmap i) t,
    lengthWalk_zero _ _ _, ?_⟩⟩, fun t => ?_⟩
  · obtain ⟨δ, hδ, H⟩ := Metric.continuous_iff.1 (hZ i) t u hu
    obtain ⟨s, hsS, hs⟩ := dense (t - δ) (t + δ) (by linarith)
    have hm : ∀ r ∈ uIcc s t, Z i t - u < Z i r := by
      intro r hr
      have hr' : r ∈ Ioo (t - δ) (t + δ) :=
        ordConnected_Ioo.uIcc_subset hs ⟨by linarith, by linarith⟩ hr
      have := H r (by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩)
      rw [Real.dist_eq] at this
      linarith [(abs_lt.1 this).1]
    have hag : ∀ w ≥ 0, lastTime (Z i) s (u + (Z i s - Z i t) + w) = lastTime (Z i) t (u + w) := by
      intro w hw
      rw [add_right_comm]
      exact lastTime_agree hm hw
    have h0 := hag 0 le_rfl
    rw [add_zero, add_zero] at h0
    refine ⟨s, hsS, u + (Z i s - Z i t), by linarith [hm s left_mem_uIcc], ?_, fun w hw => ?_⟩
    · rw [h0]
      exact treeRel_refl _ _
    · simp only [lengthWalk, hag w hw]
  · exact (tendsto_norm_of_pole hprop.2.1).comp (tendsto_lastTime (hZ i) (hlo i) t)
  apply Subset.antisymm
  · rintro y ⟨⟨a, ha, hay⟩, ⟨b, hbt, hby⟩⟩
    rw [mem_iUnion]
    by_cases hy : y = η.η t
    · exact ⟨.left, 0, self_mem_Ici, by rw [lengthWalk_zero, hy]⟩
    have key := fun i => ray_absorb (hZ i) (hlo i) hηc (hmap i) t y hy
    choose δ hδ hfar habs using key
    obtain ⟨s, hsS, hs⟩ := dense (t - min (δ .left) (δ .right)) t
      (by linarith [lt_min (hδ .left) (hδ .right)])
    have has : a ≤ s := by
      by_contra hcon
      refine hfar .left a ?_ hay
      rw [abs_of_nonpos (by linarith [show a ≤ t from ha])]
      linarith [hs.1, not_le.1 hcon, min_le_left (δ .left) (δ .right)]
    have hyc : y ∈ cut η s := ⟨⟨a, has, hay⟩, ⟨b, hs.2.le.trans hbt, hby⟩⟩
    rw [hG.frontier s (mem_union_left _ (mem_union_left _ hsS))] at hyc
    have hrun : ∃ i, y ∈ (walk (γ ^ 2) η s i).finiteTrace := by
      rcases hyc with h | h
      exacts [⟨_, h⟩, ⟨_, h⟩]
    obtain ⟨i, α, hα, hαy⟩ := hrun
    have hα1 : α ≠ 1 := by
      rintro rfl
      have := (hG.ends s (mem_union_left _ (mem_union_left _ hsS)) i).2.1
      exact OnePoint.coe_ne_infty y (hαy.symm.trans this)
    have hray := (h5 i).2.2.2.2.2.2 s hsS α ⟨hα.1, lt_of_le_of_ne hα.2 hα1⟩
    have hsy : lengthWalk η.η (Z i) s (wallLen γ (h x) (walk (γ ^ 2) η s i) (Icc 0 α)).toReal = y :=
      OnePoint.coe_injective (hray.symm.trans hαy)
    have hsδ : s ∈ Ioc (t - δ i) t := by
      refine ⟨lt_of_le_of_lt ?_ hs.1, hs.2.le⟩
      cases i
      · linarith [min_le_left (δ .left) (δ .right)]
      · linarith [min_le_right (δ .left) (δ .right)]
    obtain ⟨w, hw, he⟩ := habs i s hsδ _ ENNReal.toReal_nonneg hsy
    exact ⟨i, w, hw, he⟩
  · refine iUnion_subset fun i => ?_
    rintro _ ⟨u, hu, rfl⟩
    have hv := lastTime_spec (hZ i) (hlo i) t (mem_Ici.1 hu)
    refine ⟨⟨_, hv.1, rfl⟩, ?_⟩
    have hcl : IsClosed {r | t ≤ r ∧ Z i r ≤ Z i t - u} := isClosed_Ici.inter (isClosed_le (hZ i) continuous_const)
    have hbd : BddBelow {r | t ≤ r ∧ Z i r ≤ Z i t - u} := ⟨t, fun r hr => hr.1⟩
    obtain ⟨r, hr, hlt⟩ := exists_right (hZ i) (hhi i) (Z i t - u) t
    obtain ⟨b, hb', hbmin⟩ : ∃ b ∈ {r | t ≤ r ∧ Z i r ≤ Z i t - u}, ∀ r ∈ {r | t ≤ r ∧ Z i r ≤ Z i t - u}, b ≤ r :=
      ⟨_, hcl.csInf_mem ⟨r, hr, hlt.le⟩ hbd, fun r hr => csInf_le hbd hr⟩
    have hzb : Z i b = Z i t - u := by
      obtain ⟨q, hq, he⟩ := intermediate_value_Icc' hb'.1 (hZ i).continuousOn
        (show Z i t - u ∈ Icc (Z i b) (Z i t) from ⟨hb'.2, by linarith [mem_Ici.1 hu]⟩)
      have : q = b := le_antisymm hq.2 (hbmin q ⟨hq.1, he.le⟩)
      rwa [this] at he
    refine ⟨b, hb'.1, (hglue i (lastTime (Z i) t u) b ⟨?_, fun q hq => ?_⟩).symm⟩
    · rw [hv.2.1, hzb]
    rw [uIcc_of_le (hv.1.trans hb'.1)] at hq
    show Z i (lastTime (Z i) t u) ≤ Z i q
    rw [hv.2.1]
    rcases eq_or_lt_of_le hq.1 with he | hq1
    · rw [← he, hv.2.1]
    by_cases hqt : q ≤ t
    · exact (hv.2.2 q ⟨hq1, hqt⟩).le
    by_contra hcon
    have : b = q := le_antisymm (hbmin q ⟨(not_le.1 hqt).le, (not_le.1 hcon).le⟩) hq.2
    rw [← this, hzb] at hcon
    exact hcon le_rfl

/-- The walks of two times run together from the minimum between them on; `η` sees only the tree. -/
theorem merge_clause {η : ℝ → ℂ} {z : ℝ → ℝ} (hz : Continuous z)
    (hlow : Tendsto (fun t => sInf (z '' Icc t 0)) atBot atBot)
    (hglue : ∀ s t, (s, t) ∈ treeRel z → η s = η t) (s t : ℝ) :
    ∃ u ≥ 0, ∃ v ≥ 0, u - v = z t - z s ∧ u + v = treeDist z s t ∧
      ∀ w ≥ 0, lengthWalk η z t (u + w) = lengthWalk η z s (v + w) := by
  obtain ⟨c, hc, hmin⟩ := isCompact_uIcc.exists_isMinOn (nonempty_uIcc (a := s) (b := t)) hz.continuousOn
  have hmin' : ∀ r ∈ uIcc s t, z c ≤ z r := fun r hr => hmin hr
  have hinf : sInf (z '' uIcc s t) = z c :=
    IsLeast.csInf_eq ⟨⟨c, hc, rfl⟩, by rintro _ ⟨r, hr, rfl⟩; exact hmin' r hr⟩
  have hs := hmin' s left_mem_uIcc
  have ht := hmin' t right_mem_uIcc
  refine ⟨z t - z c, by linarith, z s - z c, by linarith, by ring, by rw [treeDist, hinf]; ring, fun w hw => ?_⟩
  have ha := lastTime_spec hz hlow t (u := z t - z c + w) (by linarith)
  have hb := lastTime_spec hz hlow s (u := z s - z c + w) (by linarith)
  set a := lastTime z t (z t - z c + w)
  set b := lastTime z s (z s - z c + w)
  have eqa : z a = z c - w := by rw [ha.2.1]; ring
  have eqb : z b = z c - w := by rw [hb.2.1]; ring
  refine hglue a b ⟨by rw [eqa, eqb], fun r hr => ?_⟩
  show z a ≤ z r
  rw [eqa]
  rcases mem_uIcc.1 hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rcases eq_or_lt_of_le h1 with rfl | h1
    · exact eqa.ge
    by_cases hrt : r ≤ t
    · have := ha.2.2 r ⟨h1, hrt⟩
      linarith
    · have := hmin' r (mem_uIcc.2 (Or.inr ⟨(not_le.1 hrt).le, h2.trans hb.1⟩))
      linarith
  · rcases eq_or_lt_of_le h1 with rfl | h1
    · exact eqb.ge
    by_cases hrs : r ≤ s
    · have := hb.2.2 r ⟨h1, hrs⟩
      linarith
    · have := hmin' r (mem_uIcc.2 (Or.inl ⟨(not_le.1 hrs).le, h2.trans ha.1⟩))
      linarith

/-- **Theorem 20.1**, from 20.N20.5 and 20.N20.6. -/
theorem thm20_1_of (H5 : N20_5Stmt) (H18 : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ),
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ ^ 2) (η x) t i, wallLen γ (h x) (walk (γ ^ 2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ ^ 2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ ^ 2) (η p.1) p.2 i))) (P.prod volume))) (Hq : (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)) :
    (∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (hz : DenseRange z),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := fun i t => coord i (lengthPair γ (h x) η t)
      (∀ i, TreeOf γ (h x) η i (Z i) (markTimes η z)) ∧
        ∀ t, MoT.Sfc.cut η t = ⋃ i, lengthWalk η.η (Z i) t '' Ici 0) := by
  intro Ω _ γ hγ P h ξ hC z hz
  filter_upwards [H5 γ hγ P h ξ hC z hz, n20_6_of H5 H18 Hq γ hγ P h ξ hC z hz] with x h5 h6
  intro η Z
  refine ⟨fun i => ?_, h6.2⟩
  obtain ⟨h1, h2, h3, h4, h7, h8, h9⟩ := h5 i
  exact ⟨h1, h2, h3, h4, h7, h8, h9, merge_clause h1 h2.2 h7, (h6.1 i).1, (h6.1 i).2⟩

end MoT.Pf.S20_N6
