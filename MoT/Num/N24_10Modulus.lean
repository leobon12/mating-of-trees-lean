import MoT.Num.N24_10Cover

/-!
# 24.10: modulus of continuity and duration of the tagged curves

`step_area`: a large step of the tagged curve in a short time contradicts the lower bounds for the areas of finitely many disks. `mod_ev`, `dur_ev`: from this the modulus
of continuity and the duration, for all scales `R ≥ 1` at once. `isCompact_Mod`: the curves of the closed disk with a given modulus are a compact set
(Arzelà and Ascoli).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal NNReal

namespace MoT.Num.N24_10

open MoT.Sfc MoT.Sk24 MoT.Sk24t MoT.Sk26 MoT.Sk26t
open MoT.S24N12 (dilTag dilTag_eq)

local notation "I" => unitInterval

/-- `φ` has values in `[0, 1]` and is `0` outside an open set of the half-plane which the Cayley map sends into the disk of radius `ρ` around `w` (see `exists_bump`). -/
def IsBump (w : ℂ) (ρ : ℝ) (φ : C(Sph, ℝ)) : Prop := (∀ p, 0 ≤ φ p ∧ φ p ≤ 1) ∧
  ∃ G : Set ℂ, IsOpen G ∧ G ⊆ points hWin ∧ (∀ z ∈ G, cayley (pt z) ∈ closedBall w ρ) ∧ ∀ z ∉ G, φ (pt z) = 0

section Step

variable {γ : ℝ} {Ω : Type} {h : Ω → PlaneField} {η : Ω → Contour} {m : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {H : HField → ℝ}
  {q : Exper Ω} {x : (HField × ℝ) × (Fin 1 → Curve)}

/-- A step of the tagged curve in a time of at most `κ` is at most `δ`, if each of the finitely many disks around the points of `s` has an area above `κ R²` and there are no thin intervals. -/
theorem step_area (hγ : γ ∈ Ioo 0 2) (T : Tagged γ h η m Z q x) {R : ℝ} (hR : 0 < R) {c : C(ℝ≥0, ℂ)} {d : ℝ} (hc : IsTaggedCurve γ h η m Z H R q c d)
    {δ r : ℝ} (hG : (Upt γ H x.1, (x.2 0).rep) ∈ Gj δ r) {s : Finset ℂ} {ρ : ℝ} (hs : ∀ z ∈ closedBall (0 : ℂ) 1, ∃ w ∈ s, closedBall w ρ ⊆ closedBall z r)
    {φ : ℂ → C(Sph, ℝ)} (hφ : ∀ w ∈ s, IsBump w ρ (φ w)) {κ : ℝ} (hκ : ∀ w ∈ s, κ * R ^ 2 < ob γ H (φ w) (atTag γ 1 x.1)) {u v : ℝ≥0} (huv : u ≤ v)
    (hle : (v : ℝ) - u ≤ κ) : dist (c u) (c v) ≤ δ := by
  obtain ⟨F₀, β₀, L, h0, h1, hfill⟩ := T.lift
  obtain ⟨hd, hcu⟩ := (curve_iff T L h0 h1 hR c d).1 hc
  have hU := Upt_mem (γ := γ) (H := H) T.pos
  generalize hA : ((tagOpen m Z q : ℝ≥0) : ℝ) = A at *
  generalize hB : ((tagClose m Z q : ℝ≥0) : ℝ) = B at *
  have hAB : 0 < B - A := sub_pos.2 L.lt
  have hR2 : 0 < R ^ 2 := by positivity
  have hd0 : 0 < d := by rw [hd]; exact div_pos hAB hR2
  have hBA : B - A = R ^ 2 * d := by rw [hd, mul_div_cancel₀ _ hR2.ne']
  by_contra hlt
  rw [not_le, hcu u, hcu v] at hlt
  set p : ℝ → Sph := fun s => β₀ (A + s * (B - A)) with hp
  have hpc : ContinuousOn p I := L.cont.comp (by fun_prop) fun s hs => ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
  have hw : ∀ w : ℝ≥0, min (w : ℝ) d / d ∈ I ∧ A + min (w : ℝ) d / d * (B - A) = A + R ^ 2 * min (w : ℝ) d := fun w =>
    ⟨⟨div_nonneg (le_min w.coe_nonneg hd0.le) hd0.le, (div_le_one hd0).2 (min_le_right _ _)⟩, by rw [hBA]; field_simp⟩
  have hpw : ∀ w : ℝ≥0, p (min (w : ℝ) d / d) = β₀ (A + R ^ 2 * min (w : ℝ) d) := fun w => by simp only [hp, (hw w).2]
  have hmin : min (u : ℝ) d ≤ min (v : ℝ) d := min_le_min_right _ (NNReal.coe_le_coe.2 huv)
  rw [hfill] at hG
  obtain ⟨z, hz, hcov⟩ := cover hpc hG (hw u).1 (hw v).1 (div_le_div_of_nonneg_right hmin hd0.le) (by rw [hpw, hpw]; exact hlt)
  obtain ⟨w, hws, hball⟩ := hs z hz
  obtain ⟨h01, G, hGo, hGH, hGb, hG0⟩ := hφ w hws
  obtain ⟨S, hSo, hSH, hSr, hob⟩ := ob_le (H := H) hγ L.good L.finite (k := x.1.1) T.pos h01 hGo hGH hG0
  have hsub : pt '' S ⊆ β₀ '' Icc (A + R ^ 2 * min (u : ℝ) d) (A + R ^ 2 * min (v : ℝ) d) := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨z', hz', e⟩ := hSr y hy
    obtain ⟨τ, hτ, e'⟩ := hcov (rd (Upt γ H x.1) (pt y)) (hball (by show rd (Upt γ H (x.1.1, x.1.2)) (pt y) ∈ _; rw [e]; exact hGb z' hz'))
    have hτI : τ ∈ I := ⟨(hw u).1.1.trans hτ.1, hτ.2.trans (hw v).1.2⟩
    have hmem : A + τ * (B - A) ∈ Icc A B := ⟨by nlinarith [hτI.1], by nlinarith [hτI.2]⟩
    refine ⟨A + τ * (B - A), ⟨?_, ?_⟩, ?_⟩
    · rw [← (hw u).2]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ.1 hAB.le)
    · rw [← (hw v).2]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hτ.2 hAB.le)
    · have h2 := (rd_spec hU (show p τ ∈ closure half by rw [← L.onto]; exact mem_image_of_mem _ hmem)).2.2
      have h3 := (rd_spec hU (subset_closure (⟨y, hSH hy, rfl⟩ : pt y ∈ half))).2.2
      show p τ = pt y
      rw [← h2, e', h3]
  have hub : A + R ^ 2 * min (v : ℝ) d ≤ B := by
    have := mul_le_mul_of_nonneg_left (min_le_right (v : ℝ) d) hR2.le
    linarith
  have h2 := area_le L T.once hSH hSo.measurableSet (le_add_of_nonneg_right (mul_nonneg hR2.le (le_min u.coe_nonneg hd0.le))) hub hsub
  have h3 : min (v : ℝ) d - min (u : ℝ) d ≤ v - u := by
    rcases le_total (v : ℝ) d with h4 | h4
    · rw [min_eq_left h4, min_eq_left ((NNReal.coe_le_coe.2 huv).trans h4)]
    · rw [min_eq_right h4]
      rcases le_total (u : ℝ) d with h5 | h5
      · rw [min_eq_left h5]; linarith
      · rw [min_eq_right h5, sub_self]; exact sub_nonneg.2 (NNReal.coe_le_coe.2 huv)
  have h4 : (qArea γ x.1.1 S).toReal ≤ κ * R ^ 2 := by
    refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h2).trans ?_
    have h5 : A + R ^ 2 * min (v : ℝ) d - (A + R ^ 2 * min (u : ℝ) d) = (min (v : ℝ) d - min (u : ℝ) d) * R ^ 2 := by ring
    rw [h5, ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.2 hmin) hR2.le)]
    exact mul_le_mul_of_nonneg_right (h3.trans hle) hR2.le
  exact absurd (hκ w hws) (not_lt.2 (hob.trans h4))

/-- The tagged curve stays in the closed disk, and its duration is the total area divided by `R²`. -/
theorem dur_eq (hγ : γ ∈ Ioo 0 2) (T : Tagged γ h η m Z q x) {R : ℝ} (hR : 0 < R) {c : C(ℝ≥0, ℂ)} {d : ℝ} (hc : IsTaggedCurve γ h η m Z H R q c d) :
    (∀ u, ‖c u‖ ≤ 1) ∧ 0 ≤ d ∧ d * R ^ 2 = ob γ H 1 (atTag γ 1 x.1) := by
  obtain ⟨F₀, β₀, L, h0, h1, -⟩ := T.lift
  obtain ⟨hd, hcu⟩ := (curve_iff T L h0 h1 hR c d).1 hc
  have hR2 : 0 < R ^ 2 := by positivity
  have hAB := sub_pos.2 L.lt
  have hd0 : 0 < d := by rw [hd]; exact div_pos hAB hR2
  refine ⟨fun u => ?_, hd0.le, ?_⟩
  · rw [hcu u]
    refine (rd_spec (Upt_mem T.pos) ?_).2.1
    rw [← L.onto]
    refine mem_image_of_mem _ ⟨le_add_of_nonneg_right (mul_nonneg hR2.le (le_min u.coe_nonneg hd0.le)), ?_⟩
    have h2 : R ^ 2 * min (u : ℝ) d ≤ R ^ 2 * d := mul_le_mul_of_nonneg_left (min_le_right _ _) hR2.le
    have h3 : R ^ 2 * d = (tagClose m Z q : ℝ) - tagOpen m Z q := by rw [hd, mul_div_cancel₀ _ hR2.ne']
    linarith
  · rw [show ob γ H 1 (atTag γ 1 x.1) = _ from ob_one (H := H) hγ L T.pos, hd, div_mul_cancel₀ _ hR2.ne']

end Step

section Events

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {h : Ω → PlaneField} {η : Ω → Contour} {m : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {H : HField → ℝ}
  {Q : Measure (Exper Ω)} {X : Exper Ω → (HField × ℝ) × (Fin 1 → Curve)} {E : ℝ → Measure (Exper Ω)}

/-- **The modulus of continuity**, for all scales. -/
theorem mod_ev (hγ : γ ∈ Ioo (√2) 2) (S : Setup γ Q X E) (hK : dual (γ ^ 2) ∈ Ioo (4 : ℝ) 8) (hH : DiskChart γ H) {δ : ℝ} (hδ : 0 < δ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ κ > 0, ∀ R ≥ 1, E R {q | Tagged γ h η m Z q (X q) ∧ ∃ (c : C(ℝ≥0, ℂ)) (d : ℝ), IsTaggedCurve γ h η m Z H R q c d ∧
      ¬ ∀ u v : ℝ≥0, dist u v ≤ κ → dist (c u) (c v) ≤ δ} ≤ ε := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨r, hr, hthin⟩ := thin_ev S hK hH.1 hδ hε2
  obtain ⟨s, ρ, hρ, hs1, hs2⟩ := net hr
  obtain ⟨c0, c1⟩ := small_div (ENNReal.natCast_ne_top s.card) hε2
  have key : ∀ w ∈ s, ∃ (φ : C(Sph, ℝ)) (κ : ℝ), IsBump w ρ φ ∧ 0 < κ ∧
      ∀ R ≥ 1, E R {q | ¬ κ * R ^ 2 < ob γ H φ (dilTag γ 1 (X q).1)} ≤ ε / 2 / (s.card + 1) := fun w hw => by
    obtain ⟨φ, V, h1, h2, h3, h4, h5, h6⟩ := exists_bump hρ (hs1 w hw)
    obtain ⟨κ, hκ, D, h7⟩ := obs_ev S hγ hH (fun p => (h1 p).1) h2 h3 h4 h5 c0
    refine ⟨φ, κ, ⟨h1, h6⟩, hκ, fun R hR => ?_⟩
    refine (measure_mono ?_).trans (h7 R hR)
    intro q hq hq'
    exact hq hq'.1
  choose! φ k hφ hk hev using key
  have hsum : 0 ≤ ∑ w ∈ s, (k w)⁻¹ := Finset.sum_nonneg fun w hw => (inv_pos.2 (hk w hw)).le
  refine ⟨(∑ w ∈ s, (k w)⁻¹ + 1)⁻¹, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := one_pos.trans_le hR
  have hκ : ∀ w ∈ s, (∑ w ∈ s, (k w)⁻¹ + 1)⁻¹ ≤ k w := fun w hw => by
    rw [inv_le_comm₀ (by positivity) (hk w hw)]
    have := Finset.single_le_sum (f := fun w => (k w)⁻¹) (fun w hw => (inv_pos.2 (hk w hw)).le) hw
    linarith
  have hsub : {q | Tagged γ h η m Z q (X q) ∧ ∃ (c : C(ℝ≥0, ℂ)) (d : ℝ), IsTaggedCurve γ h η m Z H R q c d ∧
      ¬ ∀ u v : ℝ≥0, dist u v ≤ (∑ w ∈ s, (k w)⁻¹ + 1)⁻¹ → dist (c u) (c v) ≤ δ} ⊆
      {q | X q ∈ Wt γ H δ r} ∪ ⋃ w ∈ s, {q | ¬ k w * R ^ 2 < ob γ H (φ w) (dilTag γ 1 (X q).1)} := by
    rintro q ⟨T, c, d, hc, hno⟩
    by_contra hn
    simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_not] at hn
    have hG : (Upt γ H (X q).1, ((X q).2 0).rep) ∈ Gj δ r := by
      by_contra h
      exact hn.1 ⟨T.pos, h⟩
    have hob : ∀ w ∈ s, (∑ w ∈ s, (k w)⁻¹ + 1)⁻¹ * R ^ 2 < ob γ H (φ w) (atTag γ 1 (X q).1) := fun w hw => by
      have h1 := hn.2 w hw
      rw [show dilTag γ 1 (X q).1 = atTag γ 1 (X q).1 from dilTag_eq 1 _ T.pos] at h1
      exact (mul_le_mul_of_nonneg_right (hκ w hw) (by positivity)).trans_lt h1
    refine hno fun u v huv => ?_
    rw [NNReal.dist_eq] at huv
    rcases le_total u v with h1 | h1
    · refine step_area hγ' T hR0 hc hG hs2 hφ hob h1 ((le_abs_self _).trans ?_)
      rwa [abs_sub_comm]
    · rw [dist_comm]
      exact step_area hγ' T hR0 hc hG hs2 hφ hob h1 ((le_abs_self _).trans huv)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add (hthin R) ((measure_biUnion_finset_le s _).trans ((Finset.sum_le_sum fun w hw => hev w hw R hR).trans ?_))).trans (ENNReal.add_halves ε).le
  rw [Finset.sum_const, nsmul_eq_mul]
  exact c1

/-- **The duration** is bounded for all scales, up to a small event. -/
theorem dur_ev (hγ : γ ∈ Ioo (√2) 2) (S : Setup γ Q X E) (hH : DiskChart γ H) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ D : ℝ, ∀ R ≥ 1, E R {q | Tagged γ h η m Z q (X q) ∧ ∃ (c : C(ℝ≥0, ℂ)) (d : ℝ), IsTaggedCurve γ h η m Z H R q c d ∧ D < d} ≤ ε := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  obtain ⟨κ, -, D, h1⟩ := obs_ev S hγ hH (φ := 1) (fun _ => zero_le_one) hWin.isOpen ⟨Complex.I, N49_2Fin.I_mem⟩ subset_rfl (fun _ _ => rfl) hε
  refine ⟨D, fun R hR => (measure_mono ?_).trans (h1 R hR)⟩
  rintro q ⟨T, c, d, hc, hd⟩ hq
  have hR0 : 0 < R := one_pos.trans_le hR
  have h2 := (dur_eq hγ' T hR0 hc).2.2
  rw [show dilTag γ 1 (X q).1 = atTag γ 1 (X q).1 from dilTag_eq 1 _ T.pos, ← h2] at hq
  exact absurd (le_of_mul_le_mul_right hq.2 (by positivity)) (not_le.2 hd)

end Events

/-! ### Arzelà and Ascoli -/

/-- Curves in the closed disk with a given modulus. -/
def Mod (κ : ℕ → ℝ) : Set C(ℝ≥0, ℂ) := {c | (∀ u, ‖c u‖ ≤ 1) ∧ ∀ (n : ℕ) (u v : ℝ≥0), dist u v ≤ κ n → dist (c u) (c v) ≤ 1 / ((n : ℝ) + 1)}

theorem isCompact_Mod {κ : ℕ → ℝ} (hκ : ∀ n, 0 < κ n) : IsCompact (Mod κ) := by
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_ ?_
  · have e : ContinuousMap.toFun '' Mod κ = (univ.pi fun _ : ℝ≥0 => closedBall (0 : ℂ) 1) ∩
        {f | ∀ (n : ℕ) (u v : ℝ≥0), dist u v ≤ κ n → dist (f u) (f v) ≤ 1 / ((n : ℝ) + 1)} := by
      ext f
      constructor
      · rintro ⟨c, hc, rfl⟩
        exact ⟨fun u _ => mem_closedBall_zero_iff.2 (hc.1 u), hc.2⟩
      · rintro ⟨h1, h2⟩
        have hf : Continuous f := by
          refine Metric.continuous_iff.2 fun u ε hε => ?_
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact ⟨κ n, hκ n, fun v hv => (h2 n v u hv.le).trans_lt hn⟩
        exact ⟨⟨f, hf⟩, ⟨fun u => mem_closedBall_zero_iff.1 (h1 u (mem_univ _)), h2⟩, rfl⟩
    rw [e]
    refine (isCompact_univ_pi fun _ => isCompact_closedBall _ _).inter_right ?_
    simp only [ofPred_forall]
    exact isClosed_iInter fun n => isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
      isClosed_le ((continuous_apply u).dist (continuous_apply v)) continuous_const
  · intro u
    refine Metric.equicontinuousAt_iff.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    exact ⟨κ n, hκ n, fun v hv c => by
      rw [dist_comm] at hv
      exact (c.2.2 n u v hv.le).trans_lt hn⟩

end MoT.Num.N24_10
