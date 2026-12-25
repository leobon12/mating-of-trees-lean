import MoT.Num.N23_C8Arc
import MoT.Num.N23_C1
import IGBlueprint.Lib.StrongMarkovGood
import IGBlueprint.Lib.N1_1Stop

/-! # Every arc has positive content, from the arcs near the start

A curve is called thin if for some `ε > 0` all its arcs between rational times below `ε` have scaled area zero; this is a Borel
set. The image of a fresh chord under a chart of the open half-plane is almost surely not thin, by the change of chart and the
positivity near the start. The chord is cut when its clock reaches a rational level; by the restart theorem the rest is almost
surely not thin, for all rational levels together. An arc of positive length contains such a cut, and the arcs of the rest near
its start are arcs of the chord. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23.C8

local notation "I" => unitInterval

/-- For some `ε > 0` all arcs between rational times in `(0,ε)` have scaled area zero. -/
def Thin (d : ℝ) : Set Curve :=
  ⋃ i : ℕ, {B | ∀ s t : ℚ, 0 < s → s < t → (t : ℝ) < 1 / ((i : ℝ) + 1) → ac d B s t = 0}

theorem measurableSet_thin (d : ℝ) : MeasurableSet (Thin d) := by
  refine MeasurableSet.iUnion fun i => ?_
  simp only [ofPred_forall]
  exact MeasurableSet.iInter fun s => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun _ => measurable_ac d s t (measurableSet_singleton 0)

/-- **The image of a chord under a chart is not thin**, if the chord has positive content near its start. -/
theorem map_not_thin {d : ℝ} (hd : d ∈ Ioo 1 2) {U : Region} {f : SphereMap} {x y : Sph} (hf : ChordChart f U x y)
    (hU : U ⊆ half) {A : Curve} (hA : Shape A) {m : Measure ℝ} (hm : IsArcMeasure d A m)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < m (Ioo 0 t)) : A.map f ∉ Thin d := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, hcont⟩, -, -⟩ := hf
  have hval : ∀ z ∈ IGBlueprint.H, f (pt z) = pt (localCoord f z) := fun z hz => by
    obtain ⟨w, -, hw⟩ := hU (hbij.mapsTo ⟨z, hz, rfl⟩)
    show f (pt z) = pt (value (f (pt z)))
    rw [← hw]
    rfl
  have hgd : DifferentiableOn ℂ (localCoord f) IGBlueprint.H := fun z hz =>
    (hdiff z ⟨z, hz, rfl⟩ (by rw [hval z hz]; exact OnePoint.coe_ne_infty _)).differentiableWithinAt
  have hgi : InjOn (localCoord f) IGBlueprint.H := fun z hz w hw e =>
    OnePoint.coe_injective (hbij.injOn ⟨z, hz, rfl⟩ ⟨w, hw, rfl⟩ 
      ((hval z hz).trans ((congrArg pt e).trans (hval w hw).symm)))
  have hHo : IsOpen IGBlueprint.H := isOpen_lt continuous_const Complex.continuous_im
  let p : RawCurve := ⟨fun u => f (A.run u), hcont.comp_continuous
    ((Lib.N17_2Window.continuous_run A).comp continuous_subtype_val) fun u => hA.2.1.2.2 ⟨u, u.2, rfl⟩⟩
  have hmap : A.map f = Curve.ofRaw p := Lib.N1_2.ofFun_eq_ofRaw fun u => rfl
  have hp : ∀ u : I, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → p u = pt (localCoord f (point A u)) := fun u hu => by
    show f (A.run u) = _
    rw [(hA.run hu).1]
    exact hval _ (hA.run hu).2
  have hci : InjOn (point A) (Ioo 0 1) := fun u hu v hv e =>
    hA.1 (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) (by rw [(hA.run hu).1, (hA.run hv).1, e])
  have hpi : ∀ u v : I, (u : ℝ) ∈ Ioo (0 : ℝ) 1 → (v : ℝ) ∈ Ioo (0 : ℝ) 1 → p u = p v → u = v := fun u v hu hv e => by
    rw [hp u hu, hp v hv] at e
    exact Subtype.ext (hci hu hv (hgi (hA.run hu).2 (hA.run hv).2 (OnePoint.coe_injective e)))
  have hne : ∃ u, p u ≠ p 0 := by
    by_contra h
    push Not at h
    have h2 := hpi ⟨1 / 2, by norm_num, by norm_num⟩ ⟨1 / 3, by norm_num, by norm_num⟩ (by norm_num) (by norm_num)
      ((h _).trans (h _).symm)
    have h3 : (1 / 2 : ℝ) = 1 / 3 := congrArg Subtype.val h2
    norm_num at h3
  obtain ⟨u₀, hu₀⟩ := hne
  obtain ⟨Φ, hΦm, hΦc, hΦs, hΦ0, hΦ1, hΦ⟩ := exists_clock p hu₀
  rw [hmap]
  intro hB
  obtain ⟨i, hi⟩ := mem_iUnion.1 hB
  have hi0 : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
  have hi1 : 1 / ((i : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)])
  have hcA := hA.continuousOn
  -- an arc of zero scaled area has mass zero
  have key : ∀ a b : I, ∀ s t : ℚ, (Φ a : ℝ) = s → (Φ b : ℝ) = t → 0 < s → s < t → (t : ℝ) < 1 / ((i : ℝ) + 1) →
      m (Icc (a : ℝ) b) = 0 := fun a b s t ha hb hs hst ht => by
    have hs' : (0 : ℝ) < s := by exact_mod_cast hs
    have hst' : (s : ℝ) < t := by exact_mod_cast hst
    have hab : a < b := by
      by_contra h
      have h2 : (Φ b : ℝ) ≤ Φ a := hΦm (not_lt.1 h)
      linarith
    have ha0 : (0 : ℝ) < a := by
      refine a.2.1.lt_of_ne fun h => ?_
      have h2 : a = 0 := Subtype.ext h.symm
      rw [h2, hΦ0, Icc.coe_zero] at ha
      exact hs'.ne ha
    have hb1 : (b : ℝ) < 1 := by
      refine b.2.2.lt_of_ne fun h => ?_
      have h2 : b = 1 := Subtype.ext h
      rw [h2, hΦ1, Icc.coe_one] at hb
      linarith
    have hsub : Icc (a : ℝ) b ⊆ Ioo 0 1 := fun u hu => ⟨ha0.trans_le hu.1, hu.2.trans_lt hb1⟩
    have hab' : (a : ℝ) ≤ b := hab.le
    have h1 := Piece.content_change_of_chart hd (hcA.mono hsub) (hci.mono hsub) m hm.diffuse (hm.finite _ _ ha0 hb1)
      (fun s' t' h1 h2 h3 => by
        rw [← hA.arc_eq (ha0.trans_le h1) (h3.trans_lt hb1)]
        exact hm.content s' t' (ha0.trans_le h1) h2 (h3.trans_lt hb1))
      hHo (fun u hu => (hA.run (hsub hu)).2) hgd hgi a b le_rfl hab' le_rfl
    have h2 : arc (Curve.ofRaw p) s t = (localCoord f ∘ point A) '' Icc (a : ℝ) b := by
      unfold arc
      rw [← ha, ← hb, run_image hΦm hΦs hΦ hab.le]
      ext z
      constructor
      · rintro ⟨u, hu, e⟩
        rw [hp u (hsub hu)] at e
        exact ⟨u, hu, OnePoint.coe_injective e⟩
      · rintro ⟨u, hu, rfl⟩
        have huI : u ∈ I := Ioo_subset_Icc_self (hsub hu)
        exact ⟨⟨u, huI⟩, hu, hp ⟨u, huI⟩ (hsub hu)⟩
    rw [← h2] at h1
    have h3 := (ac_eq h1).symm.trans (hi s t hs hst ht)
    have hdc : ContinuousOn (fun u => deriv (localCoord f) (point A u)) (Icc (a : ℝ) b) :=
      (hgd.deriv hHo).continuousOn.comp (hcA.mono hsub) fun u hu => (hA.run (hsub hu)).2
    have hmeas : AEMeasurable (fun u => ENNReal.ofReal (‖deriv (localCoord f) (point A u)‖ ^ d))
        (m.restrict (Icc (a : ℝ) b)) :=
      ((hdc.norm.rpow_const fun u hu => Or.inr (by linarith [hd.1])).aemeasurable measurableSet_Icc).ennreal_ofReal
    rw [lintegral_eq_zero_iff' hmeas] at h3
    have h4 : ∀ᵐ u ∂m.restrict (Icc (a : ℝ) b), False := by
      filter_upwards [h3, ae_restrict_mem measurableSet_Icc] with u hu hu2
      have h5 : 0 < ‖deriv (localCoord f) (point A u)‖ :=
        norm_pos_iff.2 (QuantumZipper.CA.deriv_ne_zero_of_injOn hHo hgd hgi (hA.run (hsub hu2)).2)
      exact (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos h5 d)).ne' hu
    have h5 := ae_iff.1 h4
    simpa using h5
  -- a time `v` with `Φ v` below the bound
  obtain ⟨v, hv0, hv1, hvi⟩ : ∃ v : I, (0 : ℝ) < v ∧ (v : ℝ) < 1 ∧ (Φ v : ℝ) < 1 / ((i : ℝ) + 1) := by
    have hO : IsOpen {w : I | (Φ w : ℝ) < 1 / ((i : ℝ) + 1)} :=
      isOpen_lt (continuous_subtype_val.comp hΦc) continuous_const
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO 0 (by rw [mem_ofPred_eq, hΦ0]; exact hi0)
    have h1 : 0 < min (δ / 2) (1 / 2) := by positivity
    have h2 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    refine ⟨⟨min (δ / 2) (1 / 2), h1.le, by linarith⟩, h1, by show min (δ / 2) (1 / 2) < 1; linarith, hball ?_⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Icc.coe_zero, Real.dist_0_eq_abs, abs_of_pos h1]
    exact (min_le_left _ _).trans_lt (by linarith)
  have hcov : ∀ q : ℚ × ℚ, ∃ E : Set ℝ, m E = 0 ∧ (0 < q.1 → q.1 < q.2 → (q.2 : ℝ) < 1 / ((i : ℝ) + 1) →
      ∀ w : I, (Φ w : ℝ) ∈ Ioo (q.1 : ℝ) q.2 → (w : ℝ) ∈ E) := fun q => by
    by_cases hq : 0 < q.1 ∧ q.1 < q.2 ∧ (q.2 : ℝ) < 1 / ((i : ℝ) + 1)
    · obtain ⟨h1, h2, h3⟩ := hq
      have h1' : (0 : ℝ) < q.1 := by exact_mod_cast h1
      have h2' : (q.1 : ℝ) < q.2 := by exact_mod_cast h2
      obtain ⟨a, ha⟩ := hΦs ⟨q.1, h1'.le, by linarith⟩
      obtain ⟨b, hb⟩ := hΦs ⟨q.2, by linarith, by linarith⟩
      have ha' : (Φ a : ℝ) = q.1 := congrArg Subtype.val ha
      have hb' : (Φ b : ℝ) = q.2 := congrArg Subtype.val hb
      refine ⟨Icc a b, key a b q.1 q.2 ha' hb' h1 h2 h3, fun _ _ _ w hw => ⟨?_, ?_⟩⟩
      · by_contra h
        have h4 : (Φ w : ℝ) ≤ Φ a := hΦm (not_le.1 h).le
        linarith [hw.1]
      · by_contra h
        have h4 : (Φ b : ℝ) ≤ Φ w := hΦm (not_le.1 h).le
        linarith [hw.2]
    · exact ⟨∅, measure_empty, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hq⟩
  choose E hE0 hE using hcov
  refine (hpos v ⟨hv0, hv1⟩).ne' (measure_mono_null (fun u hu => ?_) (measure_iUnion_null hE0))
  have hu1 : u < 1 := hu.2.trans hv1
  let w : I := ⟨u, hu.1.le, hu1.le⟩
  have hw1 : (Φ w : ℝ) < 1 / ((i : ℝ) + 1) := lt_of_le_of_lt (hΦm (show w ≤ v from hu.2.le)) hvi
  have hw0 : (0 : ℝ) < Φ w := by
    refine (Φ w).2.1.lt_of_ne fun h => ?_
    let w' : I := ⟨u / 2, by linarith [hu.1], by linarith⟩
    have h1 : Φ w = 0 := Subtype.ext h.symm
    have h2 : Φ w' = 0 := le_antisymm (h1 ▸ hΦm (show w' ≤ w from (by linarith [hu.1] : u / 2 ≤ u))) (Φ w').2.1
    have h3 := hpi w w' ⟨hu.1, hu1⟩ ⟨by show 0 < u / 2; linarith [hu.1], by show u / 2 < 1; linarith⟩
      (by rw [← hΦ w, ← hΦ w', h1, h2])
    have h4 : u = u / 2 := congrArg Subtype.val h3
    linarith [hu.1]
  obtain ⟨s, hs0, hs⟩ := exists_rat_btwn hw0
  obtain ⟨t, ht0, ht⟩ := exists_rat_btwn hw1
  exact mem_iUnion.2 ⟨(s, t), hE (s, t) (by exact_mod_cast hs0) (by exact_mod_cast hs.trans ht0) ht w ⟨hs, ht0⟩⟩

/-- **If the rest after the time `τ` is not thin, the arcs from `τ` on have positive content.** -/
theorem tail_pos {d : ℝ} {A : Curve} (hA : Shape A) {m : Measure ℝ} (hm : IsArcMeasure d A m) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hB : A.part τ 1 ∉ Thin d) {t : ℝ} (hτt : τ < t) (ht : t < 1) : 0 < m (Icc τ t) := by
  rw [pos_iff_ne_zero]
  intro h0
  have hτI : τ ∈ I := Ioo_subset_Icc_self hτ
  have h1τ : 0 < 1 - τ := by linarith [hτ.2]
  set p := Lib.N1_1.sufRaw A.rep ⟨τ, hτI⟩ with hpdef
  have hpart : A.part τ 1 = Curve.ofRaw p := Lib.N1_1.part_suffix A ⟨τ, hτI⟩
  have hp : ∀ u : I, p u = A.run (τ + (1 - τ) * u) := fun u =>
    (Lib.N1_2.run_eq_rep A (Lib.N1_1.sufI ⟨τ, hτI⟩ u)).symm
  let v : I := ⟨(t - τ) / (1 - τ), div_nonneg (by linarith) h1τ.le, (div_le_one h1τ).2 (by linarith)⟩
  have hv : τ + (1 - τ) * v = t := by
    show τ + (1 - τ) * ((t - τ) / (1 - τ)) = t
    rw [mul_div_cancel₀ _ h1τ.ne']
    ring
  have hne : p v ≠ p 0 := fun e => by
    rw [hp, hp, hv, Icc.coe_zero, mul_zero, add_zero] at e
    exact hτt.ne' (hA.1 ⟨by linarith [hτ.1], ht.le⟩ hτI e)
  obtain ⟨Φ, hΦm, -, hΦs, hΦ0, -, hΦ⟩ := exists_clock p hne
  have hv0 : (0 : ℝ) < Φ v := by
    refine (Φ v).2.1.lt_of_ne fun h => hne ?_
    have h1 : Φ v = Φ 0 := by rw [hΦ0]; exact Subtype.ext h.symm
    rw [← hΦ v, ← hΦ 0, h1]
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hv0
  refine hB ?_
  rw [hpart]
  refine mem_iUnion.2 ⟨i, fun s t' hs hst ht' => ?_⟩
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  have hst' : (s : ℝ) < t' := by exact_mod_cast hst
  have hv1 := (Φ v).2.2
  obtain ⟨a, ha⟩ := hΦs ⟨s, hs'.le, by linarith⟩
  obtain ⟨b, hb⟩ := hΦs ⟨t', by linarith, by linarith⟩
  have ha' : (Φ a : ℝ) = s := congrArg Subtype.val ha
  have hb' : (Φ b : ℝ) = t' := congrArg Subtype.val hb
  have hab : a ≤ b := by
    by_contra h
    have h2 : (Φ b : ℝ) ≤ Φ a := hΦm (not_le.1 h).le
    linarith
  have hbv : (b : ℝ) ≤ v := by
    by_contra h
    have h2 : (Φ v : ℝ) ≤ Φ b := hΦm (not_le.1 h).le
    linarith
  have hab' : (a : ℝ) ≤ b := hab
  have hle : ∀ x y : ℝ, x ≤ y → τ + (1 - τ) * x ≤ τ + (1 - τ) * y := fun x y h => by
    have := mul_le_mul_of_nonneg_left h h1τ.le
    linarith
  have ha1 : τ ≤ τ + (1 - τ) * a := by
    have := mul_nonneg h1τ.le a.2.1
    linarith
  have hb1 : τ + (1 - τ) * b ≤ t := (hle _ _ hbv).trans_eq hv
  have harc : arc (Curve.ofRaw p) s t' = arc A (τ + (1 - τ) * a) (τ + (1 - τ) * b) := by
    unfold arc
    rw [← ha', ← hb', run_image hΦm hΦs hΦ hab]
    congr 1
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨τ + (1 - τ) * w, ⟨hle _ _ hw.1, hle _ _ hw.2⟩, (hp w).symm⟩
    · rintro ⟨r, hr, rfl⟩
      have e : τ + (1 - τ) * ((r - τ) / (1 - τ)) = r := by
        rw [mul_div_cancel₀ _ h1τ.ne']
        ring
      have h1 : (a : ℝ) ≤ (r - τ) / (1 - τ) := by
        rw [le_div_iff₀ h1τ]
        linarith [hr.1]
      have h2 : (r - τ) / (1 - τ) ≤ b := by
        rw [div_le_iff₀ h1τ]
        linarith [hr.2]
      exact ⟨⟨(r - τ) / (1 - τ), a.2.1.trans h1, h2.trans b.2.2⟩, ⟨h1, h2⟩, by rw [hp]; exact congrArg A.run e⟩
  have hc := hm.content _ _ (hτ.1.trans_le ha1) (hle _ _ hab') (hb1.trans_lt ht)
  rw [← harc] at hc
  rw [ac_eq hc]
  exact measure_mono_null (Icc_subset_Icc ha1 hb1) h0

/-- **Every arc has positive content.** -/
theorem full {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h7 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∃ m : Measure ℝ, IsArcMeasure (dim γ) A m)
    (hstart : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ m : Measure ℝ, IsArcMeasure (dim γ) A m →
      ∀ t ∈ Ioo (0 : ℝ) 1, 0 < m (Ioo 0 t)) :
    ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ m : Measure ℝ, IsArcMeasure (dim γ) A m →
      ∀ s t : ℝ, 0 < s → s < t → t < 1 → 0 < m (Icc s t) := by
  have hκ : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hd : dim γ ∈ Ioo 1 2 := by
    have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    constructor <;> unfold dim <;> linarith
  have hT := measurableSet_thin (dim γ)
  have h1 : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, ∀ q : ℚ, 0 < q → A ∈ (Lib.N1_1.clockStop q).live →
      (Lib.N1_1.clockStop q).tail A ∉ Thin (dim γ) := by
    rw [ae_all_iff]
    intro q
    by_cases hq : 0 < q
    swap
    · exact Eventually.of_forall fun A h => absurd h hq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    obtain ⟨K, ⟨hF, -, -, -, hrect⟩, hR⟩ := Lib.StrongMarkov.restart_bare_of_pos hκ (Lib.N1_1.clockStop_valid hq')
    have hz : ∀ᵐ c ∂((chordal (γ ^ 2) .bare).restrict (Lib.N1_1.clockStop q).live).map (Lib.N1_1.clockStop q).cut,
        K c (Thin (dim γ)) = 0 := by
      filter_upwards [hR] with c hc
      obtain ⟨U, f, ν', ⟨z, -, hUz⟩, hch, hν, hfm, hmap⟩ := hc
      have hU : U ⊆ half := by
        rw [hUz]
        exact (connectedComponentIn_subset _ _).trans sdiff_subset
      rw [← hmap, Measure.map_apply_of_aemeasurable hfm hT, hν, ← Lib.N14_2.zero_pair hκ]
      refine compl_mem_ae_iff.1 ?_
      filter_upwards [ae_shape hγ, h7, hstart] with A hA hm hs
      obtain ⟨m, hm⟩ := hm
      exact map_not_thin hd hch hU hA hm (hs m hm)
    have h2 := hrect univ (Thin (dim γ)) MeasurableSet.univ hT
    rw [preimage_univ, Measure.restrict_univ, lintegral_congr_ae (ae_of_ae_map hF hz), lintegral_zero] at h2
    have h3 : ∀ᵐ A ∂(chordal (γ ^ 2) .bare).restrict (Lib.N1_1.clockStop q).live,
        (Lib.N1_1.clockStop q).tail A ∉ Thin (dim γ) := by
      rw [ae_iff]
      refine measure_mono_null ?_ h2
      intro A hA
      exact ⟨mem_univ _, not_not.1 hA⟩
    rw [Lib.N14_2.zero_pair hκ]
    filter_upwards [ae_imp_of_ae_restrict h3] with A hA _ using hA
  filter_upwards [ae_shape hγ, h1] with A hA h m hm s t hs hst ht
  have hL : 0 < Lib.N1_1.Lc A := by
    refine Lib.N6_3.clock_pos_of_ne (u := 1) fun e => ?_
    rw [← Lib.N1_2.run_eq_rep, ← Lib.N1_2.run_eq_rep] at e
    exact (one_ne_zero : (1 : ℝ) ≠ 0) (hA.1 (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ I) (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ I) e)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right hst hL)
  have hq0 : (0 : ℝ) < q := (mul_pos hs hL).trans hq1
  have hqL : (q : ℝ) < Lib.N1_1.Lc A := hq2.trans (mul_lt_of_lt_one_left hL ht)
  have hτ1 : s < q / Lib.N1_1.Lc A := (lt_div_iff₀ hL).2 hq1
  have hτ2 : q / Lib.N1_1.Lc A < t := (div_lt_iff₀ hL).2 hq2
  have hτ : (q : ℝ) / Lib.N1_1.Lc A ∈ Ioo (0 : ℝ) 1 := ⟨hs.trans hτ1, hτ2.trans ht⟩
  have hcut := Lib.N1_1.clockStop_cut hqL.le
  have hlive : A ∈ (Lib.N1_1.clockStop q).live := by
    refine ⟨hqL.le, fun e => ?_⟩
    rw [hcut] at e
    have h2 := Lib.N1_1.Lc_part A (Ioo_subset_Icc_self hτ)
    rw [e, div_mul_cancel₀ _ hL.ne'] at h2
    exact hqL.ne' h2
  have htail := h q (by exact_mod_cast hq0) hlive
  rw [show (Lib.N1_1.clockStop q).tail A = A.part (q / Lib.N1_1.Lc A) 1 by
    unfold PrefixStop.tail
    rw [hcut, Lib.N1_1.after_part A (Ioo_subset_Icc_self hτ) hL]] at htail
  exact (tail_pos hA hm hτ htail hτ2 ht).trans_le (measure_mono (Icc_subset_Icc_left hτ1.le))

end MoT.N23.C8

#print axioms MoT.N23.C8.full
