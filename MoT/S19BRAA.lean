import IGBlueprint.Lib.N34_4NoStall
import MoT.Pf.S19_N19_U

/-!
# S19BRA, part A: the filling of a block is the outward curve after a strictly increasing change of clock

`exists_clock`: for a block `V` of the outward curve with chart `F` and filling `q`, there is an increasing continuous `Θ` on `[0,1]` with
`F (q s) = outFun (Θ s)`, whose range is the closure of the parameters at which the outward curve is in `V`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory IGBlueprint IGBlueprint.Lib
open scoped unitInterval Real

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable

namespace MoT.S19BRA

open MoT.Sfc MoT.Pf.S19_N19_U

theorem run_rep (q : Curve) (u : I) : q.run u = q.rep u := by
  unfold Curve.run
  rw [dite_eq_left u.2]

/-- A path which does not stand still. -/
def Moving (p : I → Sph) : Prop := ∀ a b : I, a < b → ¬ ∀ t ∈ Icc a b, p t = p a

theorem moving_rep {q : Curve} (h : q.Nontrivial) : Moving q.rep := fun a b hab hc => by
  obtain ⟨x, hx, hne⟩ := N27_5.rep_no_constant h a b hab
  exact hne (hc x hx)

theorem iso_of_eq {p q : RawCurve} (h : Curve.ofRaw p = Curve.ofRaw q) (hp : Moving p) (hq : Moving q) :
    ∃ φ : I ≃o I, ∀ u, q (φ u) = p u :=
  N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost (matchCost_eq_zero_of_ofRaw_eq h) hp hq

/-- The outward curve does not stand still. -/
theorem moving_outFun {c : Contour} (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) (t : ℝ) (e : Side) :
    Moving fun u : I => outFun c t e u := by
  intro a b hab hc
  have ha1 : (a : ℝ) < 1 := lt_of_lt_of_le (show (a : ℝ) < b from hab) b.2.2
  have hab' : (a : ℝ) < b := hab
  obtain ⟨m, hm1, hm2⟩ := exists_between hab'
  have hm1' : m < 1 := hm2.trans_le b.2.2
  have h12 : (a : ℝ) / (1 - a) < m / (1 - m) := by
    rw [div_lt_div_iff₀ (sub_pos.2 ha1) (sub_pos.2 hm1')]; nlinarith
  -- constant on an interval of times, but a ball has all its visits there
  have key : ∀ w ∈ Icc ((a : ℝ) / (1 - a)) (m / (1 - m)), c.η (t + e.sign * w) = c.η (t + e.sign * (a / (1 - a))) := by
    intro w hw
    have hw0 : 0 ≤ w := (div_nonneg a.2.1 (sub_pos.2 ha1).le).trans hw.1
    have h1w : 0 < 1 + w := by linarith
    have hv1 : w / (1 + w) < 1 := by rw [div_lt_one h1w]; linarith
    have hvw : w / (1 + w) / (1 - w / (1 + w)) = w := by
      have : 1 - w / (1 + w) = (1 + w)⁻¹ := by field_simp; ring
      rw [this, div_inv_eq_mul, div_mul_cancel₀ _ h1w.ne']
    have hav : (a : ℝ) ≤ w / (1 + w) := by
      rw [le_div_iff₀ h1w]
      have := (div_le_iff₀ (sub_pos.2 ha1)).1 hw.1
      nlinarith
    have hvm : w / (1 + w) ≤ m := by
      rw [div_le_iff₀ h1w]
      have := (le_div_iff₀ (sub_pos.2 hm1')).1 hw.2
      nlinarith
    have h := hc ⟨w / (1 + w), a.2.1.trans hav, hv1.le⟩ ⟨hav, hvm.trans hm2.le⟩
    have h2 : outFun c t e (w / (1 + w)) = outFun c t e a := h
    unfold outFun at h2
    rw [ite_eq_left hv1, ite_eq_left ha1, mul_div_assoc, hvw, mul_div_assoc] at h2
    exact OnePoint.coe_injective h2
  set w1 := (a : ℝ) / (1 - a)
  set w2 := m / (1 - m)
  obtain ⟨s1, s2, hs12, hsw⟩ : ∃ s1 s2 : ℝ, s1 < s2 ∧ ∀ τ ∈ Ioo s1 s2, e.sign * (τ - t) ∈ Icc w1 w2 := by
    cases e with
    | left =>
      refine ⟨t - w2, t - w1, by linarith, fun τ hτ => ?_⟩
      simp only [Side.sign, neg_one_mul, neg_sub]
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    | right =>
      refine ⟨t + w1, t + w2, by linarith, fun τ hτ => ?_⟩
      simp only [Side.sign, one_mul]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨z, r, hr, hzr⟩ := hb s1 s2 hs12
  have hall : ∀ z' ∈ Metric.ball z r, z' = c.η (t + e.sign * w1) := fun z' hz' => by
    obtain ⟨τ, rfl⟩ := hs z'
    have := key _ (hsw τ (hzr hz'))
    rwa [← mul_assoc, sign_sq, one_mul, add_sub_cancel] at this
  have h1 := hall z (Metric.mem_ball_self hr)
  have h2 := hall (z + (r / 2 : ℝ)) (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    linarith)
  rw [← h1] at h2
  have : ((r / 2 : ℝ) : ℂ) = 0 := by simpa using h2
  have : r / 2 = 0 := by exact_mod_cast this
  linarith

/-- The chart does not make a moving filling stand still. -/
theorem moving_chart {F : SphereMap} {V : Region} (hF : Extended F half V) (hpole : pole ∉ V) {p : I → Sph} (hp : Continuous p)
    (hcl : ∀ u, p u ∈ closure half) (hm : Moving p) : Moving (F ∘ p) := by
  intro a b hab hc
  refine hm a b hab fun t ht => ?_
  by_cases hV : F (p a) ∈ V
  · have hin : ∀ u ∈ Icc a b, p u ∈ half := fun u hu => by
      by_contra hn
      exact chart_outside hF hpole (hcl u) hn (by have := hc u hu; simp only [Function.comp] at this; rwa [this])
    exact hF.1.2.2.1.injOn (hin t ht) (hin a ⟨le_rfl, hab.le⟩) (hc t ht)
  · exact (still_of_chart hF hp hcl a t ht.1 (fun u hu => hc u ⟨hu.1, hu.2.trans ht.2⟩) hV).symm

/-- A curve which enters an open set is in it for some time. -/
theorem first_lt_last {A : Curve} {V : Region} (hVo : IsOpen V) (hne : (A.inRegion V).Nonempty) :
    0 ≤ A.firstIn V ∧ A.lastIn V ≤ 1 ∧ A.firstIn V < A.lastIn V := by
  have hbb : BddBelow (A.inRegion V) := ⟨0, fun v hv => hv.1.1⟩
  have hba : BddAbove (A.inRegion V) := ⟨1, fun v hv => hv.1.2⟩
  set o := A.firstIn V with ho
  set d := A.lastIn V with hd
  have hod0 : o ≤ d := (csInf_le hbb hne.some_mem).trans (le_csSup hba hne.some_mem)
  have ho0 : 0 ≤ o := le_csInf hne fun v hv => hv.1.1
  have hd1 : d ≤ 1 := csSup_le hne fun v hv => hv.1.2
  have hod : o < d := by
    refine lt_of_le_of_ne hod0 fun h => ?_
    -- otherwise the curve is in the open set `V` at one time only
    obtain ⟨v, hv⟩ := hne
    have h1 : A.inRegion V ⊆ {v} := fun w hw => by
      have hv' : v ∈ Icc o d := ⟨csInf_le hbb hv, le_csSup hba hv⟩
      have hw' : w ∈ Icc o d := ⟨csInf_le hbb hw, le_csSup hba hw⟩
      rw [← h, Icc_self] at hv' hw'
      exact hw'.trans hv'.symm
    have hOo : IsOpen {u : I | A.rep u ∈ V} := hVo.preimage A.rep.continuous
    have h2 : {u : I | A.rep u ∈ V} = {⟨v, hv.1⟩} := by
      ext u
      constructor
      · intro hu
        exact Subtype.ext (h1 ⟨u.2, by rw [run_rep]; exact hu⟩)
      · rintro rfl
        have := hv.2
        rwa [show v = ((⟨v, hv.1⟩ : I) : ℝ) from rfl, run_rep] at this
    rw [h2] at hOo
    exact not_isOpen_singleton _ hOo
  exact ⟨ho0, hd1, hod⟩

/-- **The change of clock of a block.** -/
theorem exists_clock {c : Contour} (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {t : ℝ} {e : Side}
    {V : Region} (hVo : IsOpen V) (hpole : pole ∉ V) (hB : (outward c t e).singleBlock V)
    {F : SphereMap} (hF : Extended F half V) {q : Curve} (hq : q.trace = closure half) (hqF : q.map F = (outward c t e).inBlock V) :
    ∃ Θ : I → I, StrictMono Θ ∧ Continuous Θ ∧ (∀ s, F (q.rep s) = outFun c t e (Θ s)) ∧
      closure {v : I | outFun c t e v ∈ V} = Icc (Θ 0) (Θ 1) := by
  set A := outward c t e with hA
  set Φ : RawCurve := ⟨fun u => outFun c t e u, continuous_outFun hc t e⟩ with hΦ
  have hAΦ : A = Curve.ofRaw Φ := N17_2Chart.ofFun_eq fun _ => rfl
  have hΦm : Moving Φ := moving_outFun hs hb t e
  obtain ⟨hne, hcl, -⟩ := hB
  -- the outward curve is not constant
  have hAn : A.Nontrivial := by
    by_contra hn
    have hconst : ∀ u : I, A.rep u = A.rep 0 := fun u => by
      by_contra hne
      refine hn ⟨_, ⟨u, u.2, run_rep A u⟩, _, ⟨0, ⟨le_rfl, zero_le_one⟩, run_rep A 0⟩, hne⟩
    obtain ⟨e2, he2⟩ := exists_matched_of_matchCost
      (matchCost_eq_zero_of_ofRaw_eq (hAΦ.symm.trans (N17_2Chart.ofRaw_rep A).symm))
    refine hΦm 0 1 zero_lt_one fun u _ => ?_
    obtain ⟨x, hx⟩ := range_subset_of_matched he2 A.rep.continuous u
    obtain ⟨y, hy⟩ := range_subset_of_matched he2 A.rep.continuous 0
    rw [← hx, ← hy, hconst x, hconst y]
  have hAm : Moving A.rep := moving_rep hAn
  obtain ⟨ψ, hψ⟩ := iso_of_eq ((N17_2Chart.ofRaw_rep A).trans hAΦ) hAm hΦm
  -- the interval of the block
  obtain ⟨ho0, hd1, hod⟩ := first_lt_last hVo hne
  set o := A.firstIn V with ho
  set d := A.lastIn V with hd
  have hφ : ∀ s : I, o + (d - o) * s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h1 : 0 ≤ (d - o) * s := mul_nonneg (sub_pos.2 hod).le s.2.1
    have h2 : (d - o) * s ≤ d - o := mul_le_of_le_one_right (sub_pos.2 hod).le s.2.2
    exact ⟨by linarith, by linarith⟩
  set φ : I → I := fun s => ⟨o + (d - o) * s, hφ s⟩ with hφd
  have hφc : Continuous φ := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  have hφm : StrictMono φ := fun x y hxy => by
    show o + (d - o) * x < o + (d - o) * y
    have := mul_lt_mul_of_pos_left (show (x : ℝ) < y from hxy) (sub_pos.2 hod)
    linarith
  have hφi : ∀ x y : I, φ '' Icc x y = Icc (φ x) (φ y) := fun x y => by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨hφm.monotone hs.1, hφm.monotone hs.2⟩
    · by_cases hxy : x ≤ y
      · exact intermediate_value_Icc hxy hφc.continuousOn hw
      · exact absurd (hw.1.trans hw.2) (not_le.2 (hφm (not_le.1 hxy)))
  set R : RawCurve := ⟨fun s => A.rep (φ s), A.rep.continuous.comp hφc⟩ with hR
  have hblock : A.inBlock V = Curve.ofRaw R := by
    show Curve.ofFun (fun s => A.run (o + (d - o) * s)) = Curve.ofRaw R
    exact N17_2Chart.ofFun_eq fun s => (run_rep A (φ s)).symm
  have hRm : Moving R := fun x y hxy hcst => hAm (φ x) (φ y) (hφm hxy) fun w hw => by
    rw [← hφi] at hw
    obtain ⟨s, hs, rfl⟩ := hw
    exact hcst s hs
  -- the filling through the chart
  have hqc : ∀ u : I, q.rep u ∈ closure half := fun u => by rw [← hq, ← run_rep]; exact ⟨u, u.2, rfl⟩
  have hqn : q.Nontrivial := by
    show q.trace.Nontrivial
    rw [hq]
    exact ⟨pt Complex.I, subset_closure ⟨_, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩, pole, N1_1.pole_mem_closure_half,
      OnePoint.coe_ne_infty _⟩
  set G : RawCurve := ⟨fun u => F (q.rep u), hF.2.comp_continuous q.rep.continuous hqc⟩ with hG
  have hGq : q.map F = Curve.ofRaw G := N17_2Chart.ofFun_eq fun u => by
    show F (q.rep u) = F (q.run u)
    rw [run_rep]
  have hGm : Moving G := moving_chart hF hpole q.rep.continuous hqc (moving_rep hqn)
  obtain ⟨χ, hχ⟩ := iso_of_eq (hGq.symm.trans (hqF.trans hblock)) hGm hRm
  refine ⟨fun s => ψ (φ (χ s)), ψ.strictMono.comp (hφm.comp χ.strictMono),
    ψ.continuous.comp (hφc.comp χ.continuous), fun s => ?_, ?_⟩
  · show G s = Φ (ψ (φ (χ s)))
    rw [hψ, ← hχ]
    rfl
  · have h0 : χ 0 = 0 := χ.map_bot
    have h1 : χ 1 = 1 := χ.map_top
    have hφ0 : (φ 0 : ℝ) = o := by simp [hφd]
    have hφ1 : (φ 1 : ℝ) = d := by simp [hφd]
    -- the parameters of the representative
    have hJ : closure {u : I | A.rep u ∈ V} = Icc (φ 0) (φ 1) := by
      have e1 : {u : I | A.rep u ∈ V} = Subtype.val ⁻¹' A.inRegion V := by
        ext u
        show A.rep u ∈ V ↔ (u : ℝ) ∈ unitInterval ∧ A.run u ∈ V
        rw [run_rep]
        exact ⟨fun h => ⟨u.2, h⟩, fun h => h.2⟩
      have hsub : A.inRegion V ⊆ range (Subtype.val : I → ℝ) := fun v hv => ⟨⟨v, hv.1⟩, rfl⟩
      rw [e1, isClosed_Icc.isClosedEmbedding_subtypeVal.isEmbedding.closure_eq_preimage_closure_image,
        image_preimage_eq_of_subset hsub, hcl]
      ext u
      show (u : ℝ) ∈ Icc o d ↔ _
      rw [← hφ0, ← hφ1]
      rfl
    have e2 : {v : I | outFun c t e v ∈ V} = ψ '' {u : I | A.rep u ∈ V} := by
      ext v
      constructor
      · intro hv
        refine ⟨ψ.symm v, ?_, ψ.apply_symm_apply v⟩
        show A.rep (ψ.symm v) ∈ V
        rw [← hψ, ψ.apply_symm_apply]
        exact hv
      · rintro ⟨u, hu, rfl⟩
        show Φ (ψ u) ∈ V
        rw [hψ]
        exact hu
    show _ = Icc (ψ (φ (χ 0))) (ψ (φ (χ 1)))
    rw [e2, h0, h1, ← ψ.image_Icc, ← hJ]
    exact (ψ.toHomeomorph.image_closure _).symm

end MoT.S19BRA
