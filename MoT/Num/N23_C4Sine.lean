import MoT.Num.N23_C4SineB
import MoT.Num.N23_C4SineC
import MoT.Num.N23_C4SineD
import QuantumZipper.Proofs.Thm18.G1ZSplitDefs
import QuantumZipper.Proofs.Loewner.ForwardHolo
import QuantumZipper.Proofs.RS.GenerationBasic
import QuantumZipper.Proofs.RS.TraceShift
import QuantumZipper.Proofs.Thm11.ExtMeasCont

/-! # Some time between the two distances both points have a small sine

Let `f` map `D` conformally onto the upper half-plane, and let the curve in `D` be the preimage of a simple chord driven by
`W`. Let `a` be the first time the curve comes within `s` of `z`, and `b ≥ a` the first time it comes within `s'` of `w`,
where `4 s` and `4 s'` are at most `|z - w|`. Then at some time in `[a, b]` one of the two points has sine at most
`C (s / |z - w|)^{1/8}`. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Complex
open scoped Real Topology ComplexConjugate

namespace MoT.N23.C4Sine

open QuantumZipper QuantumZipper.Thm18Asm

/-- What is left of `D` at time `t`. -/
def slitDom (D : Set ℂ) (f : ℂ → ℂ) (W : ℝ → ℝ) (t : ℝ) : Set ℂ := D ∩ f ⁻¹' (H \ fwdHull W t)

/-- The distance of `z` to the complement of what is left of `D` at time `t`. -/
def slitDist (D : Set ℂ) (f : ℂ → ℂ) (W : ℝ → ℝ) (z : ℂ) (t : ℝ) : ℝ := infDist z (slitDom D f W t)ᶜ

theorem fwdHull_mono (W : ℝ → ℝ) {s t : ℝ} (h : s ≤ t) : fwdHull W s ⊆ fwdHull W t :=
  fun _ hz => ⟨hz.1, hz.2.trans (ENNReal.ofReal_le_ofReal h)⟩

theorem slitDom_anti (D : Set ℂ) (f : ℂ → ℂ) (W : ℝ → ℝ) {s t : ℝ} (h : s ≤ t) :
    slitDom D f W t ⊆ slitDom D f W s := fun _ hz =>
  ⟨hz.1, hz.2.1, fun h' => hz.2.2 (fwdHull_mono W h h')⟩

section

variable {D : Set ℂ} {f : ℂ → ℂ} {W : ℝ → ℝ}

theorem isOpen_slitDom (hW : Continuous W) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) {t : ℝ} (ht : 0 ≤ t) :
    IsOpen (slitDom D f W t) :=
  hf.continuousOn.isOpen_inter_preimage hD (FwdHolo.isOpen_compl_fwdHull hW ht)

/-- The centred map of what is left of `D` onto the half-plane. -/
theorem bijOn_slit (hW : Continuous W) (hW0 : W 0 = 0) (hb : BijOn f D H) {t : ℝ} (ht : 0 ≤ t) :
    BijOn (fun x => fwdMap W t (f x)) (slitDom D f W t) H := by
  refine ⟨fun x hx => FwdHolo.mapsTo_fwdMap hW ht hx.2, fun x hx y hy h => ?_, fun v hv => ?_⟩
  · exact hb.injOn hx.1 hy.1 (FwdHolo.injOn_fwdMap hW ht hx.2 hy.2 h)
  · have h1 := RS.fwdMapInv_mem_compl_fwdHull hW hW0 ht hv
    obtain ⟨x, hx, hfx⟩ := hb.surjOn h1.1
    refine ⟨x, ⟨hx, show f x ∈ H \ fwdHull W t by rw [hfx]; exact h1⟩, ?_⟩
    show fwdMap W t (f x) = v
    rw [hfx]; exact RS.fwdMap_fwdMapInv hW hW0 ht hv

theorem differentiableOn_slit (hW : Continuous W) (hf : DifferentiableOn ℂ f D) {t : ℝ} (ht : 0 ≤ t) :
    DifferentiableOn ℂ (fun x => fwdMap W t (f x)) (slitDom D f W t) :=
  (FwdHolo.differentiableOn_fwdMap hW ht).comp (hf.mono inter_subset_left) fun _ hx => hx.2

theorem slitDist_anti {z : ℂ} {s t : ℝ} (h : s ≤ t) (hne : (slitDom D f W s)ᶜ.Nonempty) :
    slitDist D f W z t ≤ slitDist D f W z s :=
  infDist_le_infDist_of_subset (compl_subset_compl.2 (slitDom_anti D f W h)) hne

theorem compl_nonempty_of_pos {z : ℂ} {s t : ℝ} (h : 0 ≤ s) (hs : s < slitDist D f W z t) :
    (slitDom D f W t)ᶜ.Nonempty := by
  by_contra hn
  rw [not_nonempty_iff_eq_empty] at hn
  rw [slitDist, hn, infDist_empty] at hs
  linarith

theorem mem_of_slitDist_pos {z : ℂ} {t : ℝ} (hs : 0 < slitDist D f W z t) : z ∈ slitDom D f W t := by
  by_contra hn
  rw [slitDist, infDist_zero_of_mem (show z ∈ (slitDom D f W t)ᶜ from hn)] at hs
  exact lt_irrefl _ hs

/-- At the first time `a` the curve comes within `s` of `z`, the nearest point is the tip. -/
theorem first_time (hW : G1zDrvGood W) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) {z : ℂ} {s a : ℝ}
    (hs : 0 < s) (ha : 0 ≤ a) (h0 : s < slitDist D f W z 0) (haz : slitDist D f W z a = s)
    (hfirst : ∀ t ∈ Ico 0 a, s < slitDist D f W z t) :
    0 < a ∧ ball z s ⊆ slitDom D f W a ∧
      ∃ τ : ℂ, τ ∈ D ∧ f τ = trace W a ∧ dist z τ = s ∧ τ ∉ slitDom D f W a := by
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha fun h => ?_
    rw [← h] at haz
    linarith
  have hball : ball z s ⊆ slitDom D f W a := by
    have := ball_infDist_compl_subset (x := z) (s := slitDom D f W a)
    rwa [show infDist z (slitDom D f W a)ᶜ = s from haz] at this
  have hne : (slitDom D f W a)ᶜ.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty] at hn
    rw [slitDist, hn, infDist_empty] at haz
    linarith
  have hop := isOpen_slitDom hW.1 hD hf ha
  obtain ⟨τ, hτ, hτd⟩ := hop.isClosed_compl.exists_infDist_eq_dist hne z
  have hds : dist z τ = s := by rw [← hτd]; exact haz
  have hτ0 : τ ∈ slitDom D f W 0 := by
    have h1 := ball_infDist_compl_subset (x := z) (s := slitDom D f W 0)
    refine h1 ?_
    rw [mem_ball, dist_comm, hds]
    exact h0
  refine ⟨ha0, hball, τ, hτ0.1, ?_, hds, hτ⟩
  have hfτ : f τ ∈ fwdHull W a := by
    by_contra h
    exact hτ ⟨hτ0.1, hτ0.2.1, h⟩
  rw [hW.2.2.2.2 a ha] at hfτ
  obtain ⟨u, hu, e⟩ := hfτ
  rcases hu.2.lt_or_eq with h | h
  · exfalso
    have h1 : τ ∉ slitDom D f W u := by
      intro h'
      apply h'.2.2
      rw [hW.2.2.2.2 u hu.1.le]
      exact ⟨u, ⟨hu.1, le_rfl⟩, e⟩
    have h2 : slitDist D f W z u ≤ s := hds ▸ infDist_le_dist_of_mem h1
    exact absurd (hfirst u ⟨hu.1.le, h⟩) (not_lt.2 h2)
  · rw [← e, h]

theorem segment_point {z τ : ℂ} {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    dist (τ + x * (z - τ)) z = (1 - x) * dist z τ := by
  rw [dist_eq_norm, dist_eq_norm, show τ + (x : ℂ) * (z - τ) - z = -(((1 - x : ℝ) : ℂ) * (z - τ)) by
    push_cast; ring, norm_neg, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.2])]

theorem sin_arg_le {ζ : ℂ} (hζ : 0 < ζ.im) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    sine ζ ≤ π * (Real.arccos (σ * ζ.re / ‖ζ‖) / π) := by
  have h0 : ζ ≠ 0 := fun h => by rw [h] at hζ; simp at hζ
  rw [mul_div_cancel₀ _ Real.pi_ne_zero]
  have hsin : sine ζ = Real.sin (arg ζ) := by rw [sin_arg]; rfl
  have harg : arg ζ = Real.arccos (ζ.re / ‖ζ‖) := arg_of_im_pos hζ
  have ha0 : 0 ≤ arg ζ := arg_nonneg_iff.2 hζ.le
  have haπ : arg ζ ≤ π := arg_le_pi ζ
  rcases hσ with rfl | rfl
  · rw [one_mul, ← harg, hsin]
    exact Real.sin_le ha0
  · rw [neg_one_mul, neg_div, Real.arccos_neg, ← harg, hsin, ← Real.sin_pi_sub]
    exact Real.sin_le (by linarith)

/-- The harmonic function which separates: `h - u` on the half disc of radius `ρ`. -/
def sepFun (σ ρ : ℝ) (ζ : ℂ) : ℝ :=
  Real.arccos (σ * ζ.re / ‖ζ‖) / π - 2 / π * (arg (ρ + ζ) - arg (ρ - ζ))

theorem sepFun_harmonicAt {σ ρ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ζ : ℂ} (hζ : 0 < ζ.im) (hρ : ‖ζ‖ < ρ) :
    InnerProductSpace.HarmonicAt (sepFun σ ρ) ζ := by
  set c : ℝ := (1 - σ) / 2 with hc
  set Φ : ℂ → ℂ := fun x => -Complex.I * ((σ / π : ℝ) * log x - (2 / π : ℝ) * (log (ρ + x) - log (ρ - x)))
    + (c : ℂ) with hΦ
  have hre : |ζ.re| < ρ := (abs_re_le_norm ζ).trans_lt hρ
  rw [abs_lt] at hre
  have h1 : ζ ∈ slitPlane := Or.inr hζ.ne'
  have h2 : (ρ : ℂ) + ζ ∈ slitPlane := Or.inl (by rw [add_re, ofReal_re]; linarith)
  have h3 : (ρ : ℂ) - ζ ∈ slitPlane := Or.inl (by rw [sub_re, ofReal_re]; linarith)
  have hA : AnalyticAt ℂ Φ ζ := by
    refine (analyticAt_const.mul ((analyticAt_const.mul (analyticAt_clog h1)).sub (analyticAt_const.mul
      (((analyticAt_const.add analyticAt_id).clog h2).sub ((analyticAt_const.sub analyticAt_id).clog h3))))).add
      analyticAt_const
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 hA.harmonicAt_re
  filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hζ] with x (hx : 0 < x.im)
  have harg : arg x = Real.arccos (x.re / ‖x‖) := arg_of_im_pos hx
  have hA' : Real.arccos (σ * x.re / ‖x‖) = c * π + σ * arg x := by
    rcases hσ with rfl | rfl
    · rw [hc, one_mul, harg]; ring
    · rw [hc, neg_one_mul, neg_div, Real.arccos_neg, harg]; ring
  have hΦre : (Φ x).re = σ / π * arg x - 2 / π * (arg (ρ + x) - arg (ρ - x)) + c := by
    simp only [hΦ, add_re, mul_re, neg_re, neg_im, I_re, I_im, neg_zero, zero_mul, ofReal_re, ofReal_im,
      sub_im, mul_im, log_im, sub_re, zero_sub]
    ring
  rw [hΦre, sepFun, hA']
  field_simp
  ring

/-- The separation used in both cases: `c` is the point whose distance is reached, `τ` the tip, `q` the other point. -/
theorem sep (hW : G1zDrvGood W) (hD : IsOpen D) (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) {t : ℝ}
    (ht : 0 < t) {τ c q : ℂ} (hτD : τ ∈ D) (hτ : f τ = trace W t) (hτn : τ ∉ slitDom D f W t)
    (hc : c ∈ slitDom D f W t) (hseg : ∀ x ∈ Ioc (0 : ℝ) 1, τ + x * (c - τ) ∈ slitDom D f W t)
    (hq : q ∈ slitDom D f W t) (hqseg : ∀ x ∈ Icc (0 : ℝ) 1, q ≠ τ + x * (c - τ))
    (hsmall : ‖fwdMap W t (f q)‖ < ‖fwdMap W t (f c)‖ / 2) :
    ∃ E : Set ℂ, ∃ G : ℂ → ℝ, IsOpen E ∧ E ⊆ slitDom D f W t ∧ q ∈ E ∧ InnerProductSpace.HarmonicOnNhd G E ∧
      (∀ x ∈ E, G x ≤ 1) ∧
      (∀ y ∈ closure E \ E, (∀ x ∈ Icc (0 : ℝ) 1, y ≠ τ + x * (c - τ)) →
        ∀ ε > 0, ∀ᶠ x in 𝓝[E] y, G x ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ x in cocompact ℂ ⊓ 𝓟 E, G x ≤ ε) ∧
      sine (fwdMap W t (f q)) ≤ π * (G q + 4 * ‖fwdMap W t (f q)‖ / ‖fwdMap W t (f c)‖) := by
  set Ω := slitDom D f W t with hΩ
  set g := fun x => fwdMap W t (f x) with hg
  have hΩo : IsOpen Ω := isOpen_slitDom hW.1 hD hf ht.le
  have hgd : DifferentiableOn ℂ g Ω := differentiableOn_slit hW.1 hf ht.le
  have hgb : BijOn g Ω H := bijOn_slit hW.1 hW.2.1 hb ht.le
  obtain ⟨ψ, hψb, hψd, hψg, hgψ⟩ := exists_inverse hΩo hgd hgb
  set ρ := ‖g c‖ / 2 with hρdef
  have hgc : g c ∈ H := hgb.mapsTo hc
  have hgc' : 0 < (g c).im := hgc
  have hρ : 0 < ρ := by
    have : 0 < ‖g c‖ := norm_pos_iff.2 fun h => by rw [h] at hgc'; simp at hgc'
    positivity
  -- the path from `0` to `g c`
  set γ : ℝ → ℂ := fun x => if x = 0 then 0 else g (τ + x * (c - τ)) with hγdef
  have hfτ : f τ ∈ H := by
    have h1 : τ + ((1 : ℝ) : ℂ) * (c - τ) = c := by push_cast; ring
    have htr : trace W t ∈ fwdHull W t := by
      rw [hW.2.2.2.2 t ht.le]; exact ⟨t, ⟨ht, le_rfl⟩, rfl⟩
    exact hτ ▸ htr.1
  have hγc : ContinuousOn γ (Icc 0 1) := by
    intro x0 hx0
    rcases hx0.1.lt_or_eq with h | h
    · have hmem : τ + x0 * (c - τ) ∈ Ω := hseg x0 ⟨h, hx0.2⟩
      have h2 : ContinuousAt (fun x : ℝ => g (τ + x * (c - τ))) x0 :=
        ContinuousAt.comp (g := g) (hgd.differentiableAt (hΩo.mem_nhds hmem)).continuousAt
          (by fun_prop)
      refine (h2.congr ?_).continuousWithinAt
      filter_upwards [isOpen_ne.mem_nhds h.ne'] with x hx
      rw [hγdef]; simp only [if_neg (show x ≠ 0 from hx)]
    · subst h
      rw [← continuousWithinAt_diff_self]
      have h0 : γ 0 = 0 := by simp [hγdef]
      rw [ContinuousWithinAt, h0]
      have hpath : Tendsto (fun x : ℝ => f (τ + x * (c - τ))) (𝓝[Icc 0 1 \ {0}] 0)
          (𝓝[H \ fwdHull W t] (trace W t)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have h1 : Tendsto (fun x : ℝ => τ + x * (c - τ)) (𝓝[Icc 0 1 \ {0}] 0) (𝓝 τ) := by
            have : Continuous fun x : ℝ => τ + (x : ℂ) * (c - τ) := by fun_prop
            have h2 := this.tendsto 0
            simp only [ofReal_zero, zero_mul, add_zero] at h2
            exact h2.mono_left nhdsWithin_le_nhds
          rw [← hτ]
          exact (hf.differentiableAt (hD.mem_nhds hτD)).continuousAt.tendsto.comp h1
        · filter_upwards [self_mem_nhdsWithin] with x hx
          exact (hseg x ⟨lt_of_le_of_ne hx.1.1 (Ne.symm hx.2), hx.1.2⟩).2
      refine ((tendsto_fwdMap_tip hW ht).comp hpath).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      rw [hγdef]; simp only [if_neg (show x ≠ 0 from hx.2), Function.comp, hg]
  have hγ0 : γ 0 = 0 := by simp [hγdef]
  have hγ1 : γ 1 = g c := by
    simp only [hγdef, one_ne_zero, if_false]
    congr 1; push_cast; ring
  have hγH : ∀ x ∈ Ioc (0 : ℝ) 1, γ x ∈ H := fun x hx => by
    rw [hγdef]; simp only [if_neg hx.1.ne']; exact hgb.mapsTo (hseg x hx)
  set w := g q with hw
  have hwH : w ∈ H := hgb.mapsTo hq
  have hwρ : ‖w‖ < ρ := hsmall
  have hwγ : w ∉ γ '' Icc 0 1 := by
    rintro ⟨x, hx, e⟩
    rcases hx.1.lt_or_eq with h | h
    · rw [hγdef] at e; simp only [if_neg h.ne'] at e
      exact hqseg x hx (hgb.injOn (hseg x ⟨h, hx.2⟩) hq e).symm
    · rw [← h, hγ0] at e
      have : 0 < w.im := hwH
      rw [← e] at this; simp at this
  have hside := half_disc_side hρ hγc hγ0 (by rw [hγ1, hρdef]; linarith [norm_nonneg (g c)]) hγH hwH hwρ hwγ
  set O := (H ∩ ball 0 ρ) \ γ '' Icc 0 1 with hO
  set V := connectedComponentIn O w with hV
  have hOo : IsOpen O := (isOpen_H.inter isOpen_ball).sdiff (isCompact_Icc.image_of_continuousOn hγc).isClosed
  have hwO : w ∈ O := ⟨⟨hwH, by rwa [mem_ball_zero_iff]⟩, hwγ⟩
  have hVo : IsOpen V := hOo.connectedComponentIn
  have hVO : V ⊆ O := connectedComponentIn_subset _ _
  have hclV : closure V ⊆ closedBall 0 ρ :=
    closure_minimal (fun x hx => ball_subset_closedBall (hVO hx).1.2) isClosed_closedBall
  -- the side on which the function vanishes
  obtain ⟨σ, hσ, hσV⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ x : ℝ, x ≠ 0 → |x| ≤ ρ → (x : ℂ) ∈ closure V → 0 < σ * x := by
    rcases hside with h | h
    · refine ⟨-1, Or.inr rfl, fun x hx0 hxρ hcl => ?_⟩
      rcases hx0.lt_or_gt with h' | h'
      · linarith
      · exact absurd hcl (h x ⟨h', (le_abs_self x).trans hxρ⟩)
    · refine ⟨1, Or.inl rfl, fun x hx0 hxρ hcl => ?_⟩
      rcases hx0.lt_or_gt with h' | h'
      · have := h (-x) ⟨by linarith, (neg_le_abs x).trans hxρ⟩
        rw [neg_neg] at this
        exact absurd hcl this
      · linarith
  set F := sepFun σ ρ with hF
  have hπ := Real.pi_pos
  have hu0 : ∀ ζ : ℂ, 0 < ζ.im → 0 ≤ arg (ρ + ζ) - arg (ρ - ζ) := by
    intro ζ hζ
    have h1 : 0 ≤ arg (ρ + ζ) := arg_nonneg_iff.2 (by simpa using hζ.le)
    have h2 : arg (ρ - ζ) < 0 := arg_neg_iff.2 (by simpa using hζ)
    linarith
  have hh1 : ∀ ζ : ℂ, Real.arccos (σ * ζ.re / ‖ζ‖) / π ≤ 1 := fun ζ =>
    (div_le_one hπ).2 (Real.arccos_le_pi _)
  have hFh : ∀ ζ : ℂ, 0 < ζ.im → F ζ ≤ Real.arccos (σ * ζ.re / ‖ζ‖) / π := fun ζ hζ => by
    have := mul_nonneg (show 0 ≤ 2 / π by positivity) (hu0 ζ hζ)
    simp only [hF, sepFun]; linarith
  set E := Ω ∩ g ⁻¹' V with hE
  have hEo : IsOpen E := hgd.continuousOn.isOpen_inter_preimage hΩo hVo
  set G := fun x => F (g x) with hG
  have hqE : q ∈ E := ⟨hq, mem_connectedComponentIn hwO⟩
  have hharm : InnerProductSpace.HarmonicOnNhd G E := by
    intro x hx
    have h1 := hVO hx.2
    exact harmonicAt_comp_holo (hgd.analyticAt (hΩo.mem_nhds hx.1))
      (sepFun_harmonicAt hσ h1.1.1 (mem_ball_zero_iff.1 h1.1.2))
  have hG1 : ∀ x ∈ E, G x ≤ 1 := fun x hx => (hFh _ (hVO hx.2).1.1).trans (hh1 _)
  -- what an ultrafilter in `E` does
  have key : ∀ 𝒰 : Ultrafilter ℂ, (𝒰 : Filter ℂ) ≤ 𝓟 E → ∀ ε > 0,
      (∀ᶠ x in (𝒰 : Filter ℂ), G x ≤ ε) ∨
        ∃ y1 : ℂ, (𝒰 : Filter ℂ) ≤ 𝓝 y1 ∧ (y1 ∈ E ∨ ∃ x ∈ Icc (0 : ℝ) 1, y1 = τ + x * (c - τ)) := by
    intro 𝒰 h𝒰 ε hε
    have hmemE : ∀ᶠ x in (𝒰 : Filter ℂ), x ∈ E := le_principal_iff.1 h𝒰
    obtain ⟨w', hw'cl, hw'⟩ : ∃ w' ∈ closure V, Tendsto g 𝒰 (𝓝 w') := by
      have hK : IsCompact (closure V) := (isCompact_closedBall (0 : ℂ) ρ).of_isClosed_subset isClosed_closure hclV
      have hle : (𝒰.map g : Filter ℂ) ≤ 𝓟 (closure V) :=
        le_principal_iff.2 (hmemE.mono fun x hx => subset_closure hx.2)
      obtain ⟨w', h1, h2⟩ := hK.ultrafilter_le_nhds _ hle
      exact ⟨w', h1, h2⟩
    have hback : w' ∈ H → Tendsto (fun x => x) 𝒰 (𝓝 (ψ w')) := by
      intro hH
      have h1 : Tendsto ψ (𝓝 w') (𝓝 (ψ w')) := (hψd.differentiableAt (isOpen_H.mem_nhds hH)).continuousAt
      refine (h1.comp hw').congr' ?_
      filter_upwards [hmemE] with x hx using hψg hx.1
    have hw'n : ‖w'‖ ≤ ρ := mem_closedBall_zero_iff.1 (hclV hw'cl)
    have hw'im : 0 ≤ w'.im :=
      closure_minimal (fun x hx => le_of_lt (α := ℝ) (hVO hx).1.1) (isClosed_le continuous_const continuous_im) hw'cl
    have hGle : ∀ a : ℝ, a ≤ 0 → Tendsto (fun x => Real.arccos (σ * (g x).re / ‖g x‖) / π) 𝒰 (𝓝 a) →
        ∀ᶠ x in (𝒰 : Filter ℂ), G x ≤ ε := by
      intro a ha h
      filter_upwards [h.eventually (gt_mem_nhds (lt_of_le_of_lt ha hε)), hmemE] with x hx hxE
      exact (hFh _ (hVO hxE.2).1.1).trans hx.le
    have hh : w' ≠ 0 → ContinuousAt (fun ζ : ℂ => Real.arccos (σ * ζ.re / ‖ζ‖) / π) w' := fun h0 =>
      (Real.continuous_arccos.continuousAt.comp ((continuous_const.mul continuous_re).continuousAt.div
        continuous_norm.continuousAt (norm_ne_zero_iff.2 h0))).div_const _
    rcases hw'im.lt_or_eq with hH | h0im
    · have h1 := hback hH
      set y1 := ψ w' with hy1
      have hy1Ω : y1 ∈ Ω := hψb.mapsTo hH
      have hgy1 : g y1 = w' := hgψ hH
      by_cases hJ : w' ∈ γ '' Icc 0 1
      · obtain ⟨x, hx, e⟩ := hJ
        refine Or.inr ⟨y1, h1, Or.inr ⟨x, hx, ?_⟩⟩
        rcases hx.1.lt_or_eq with h | h
        · rw [hγdef] at e; simp only [if_neg h.ne'] at e
          exact hgb.injOn hy1Ω (hseg x ⟨h, hx.2⟩) (hgy1.trans e.symm)
        · rw [← h, hγ0] at e
          have : 0 < w'.im := hH
          rw [← e] at this; simp at this
      rcases hw'n.lt_or_eq with hlt | heq
      · refine Or.inr ⟨y1, h1, Or.inl ⟨hy1Ω, ?_⟩⟩
        show g y1 ∈ V
        rw [hgy1]
        have hw'O : w' ∈ O := ⟨⟨hH, mem_ball_zero_iff.2 hlt⟩, hJ⟩
        -- the component is closed in the open set
        obtain ⟨x, hx1, hx2⟩ := mem_closure_iff.1 hw'cl _ (hOo.connectedComponentIn (x := w'))
          (mem_connectedComponentIn hw'O)
        rw [hV, connectedComponentIn_eq hx2, ← connectedComponentIn_eq hx1]
        exact mem_connectedComponentIn hw'O
      · left
        have h0 : w' ≠ 0 := fun h => by rw [h, norm_zero] at heq; linarith
        have hre : |w'.re| < ρ := by
          rw [← heq]; exact abs_re_lt_norm.2 (ne_of_gt hH)
        rw [abs_lt] at hre
        have hFc : ContinuousAt F w' := by
          have h2 : (ρ : ℂ) + w' ∈ slitPlane := Or.inl (by rw [add_re, ofReal_re]; linarith)
          have h3 : (ρ : ℂ) - w' ∈ slitPlane := Or.inl (by rw [sub_re, ofReal_re]; linarith)
          exact (hh h0).sub ((((continuousAt_arg h2).comp (continuousAt_const.add continuousAt_id)).sub
            ((continuousAt_arg h3).comp (continuousAt_const.sub continuousAt_id))).const_mul _)
        have hFw : F w' ≤ 0 := by
          have hn : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
          have hu : arg (ρ + w') - arg (ρ - w') = π / 2 := by
            have hθ : w' = ρ * exp (arg w' * Complex.I) := by
              rw [← heq]; exact (norm_mul_exp_arg_mul_I w').symm
            set θ := arg w' with hθd
            have hθ0 : 0 < θ := by
              refine lt_of_le_of_ne (arg_nonneg_iff.2 hw'im) fun h => ?_
              have := (arg_eq_zero_iff.1 h.symm).2
              exact hH.ne' this
            have hθπ : θ < π := arg_lt_pi_iff.2 (Or.inr hH.ne')
            have hc2 : 0 < Real.cos (θ / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
            have hs2 : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
            have hcos : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
              rw [← Real.cos_two_mul]; ring_nf
            have hsin : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
              rw [← Real.sin_two_mul]; ring_nf
            have hsq := Real.sin_sq_add_cos_sq (θ / 2)
            have e1 : (ρ : ℂ) + w' = ((2 * ρ * Real.cos (θ / 2) : ℝ) : ℂ) *
                (Real.cos (θ / 2) + Real.sin (θ / 2) * Complex.I) := by
              rw [hθ, exp_mul_I, ← ofReal_cos, ← ofReal_sin, hcos, hsin]
              push_cast; ring
            have e2 : (ρ : ℂ) - w' = ((2 * ρ * Real.sin (θ / 2) : ℝ) : ℂ) *
                (Real.cos (θ / 2 - π / 2) + Real.sin (θ / 2 - π / 2) * Complex.I) := by
              rw [Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, hθ, exp_mul_I, ← ofReal_cos, ← ofReal_sin,
                hcos, hsin]
              have : (Real.sin (θ / 2) : ℂ) ^ 2 = 1 - (Real.cos (θ / 2) : ℂ) ^ 2 := by
                exact_mod_cast eq_sub_of_add_eq hsq
              push_cast at this ⊢
              linear_combination (2 * (ρ : ℂ)) * (-this)
            rw [e1, e2, arg_real_mul _ (by positivity), arg_real_mul _ (by positivity), ofReal_cos, ofReal_sin,
              ofReal_cos, ofReal_sin, arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩,
              arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
            ring
          have h1 := hh1 w'
          have h2 : 2 / π * (π / 2) = 1 := by field_simp
          simp only [hF, sepFun, hu, h2]
          linarith
        filter_upwards [(hFc.tendsto.comp hw').eventually (gt_mem_nhds (lt_of_le_of_lt hFw hε))] with x hx
        exact hx.le
    · by_cases h0 : w' = 0
      · refine Or.inr ⟨τ, ?_, Or.inr ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩⟩
        have hgH : Tendsto g 𝒰 (𝓝[H] 0) := by
          refine tendsto_nhdsWithin_iff.2 ⟨h0 ▸ hw', ?_⟩
          filter_upwards [hmemE] with x hx using (hVO hx.2).1.1
        have h1 : Tendsto f 𝒰 (𝓝 (f τ)) := by
          rw [hτ]
          refine ((tendsto_fwdMapInv_zero hW ht).comp hgH).congr' ?_
          filter_upwards [hmemE] with x hx
          refine (FwdHolo.injOn_fwdMap hW.1 ht.le) (RS.fwdMapInv_mem_compl_fwdHull hW.1 hW.2.1 ht.le
            (hVO hx.2).1.1) hx.1.2 ?_
          exact RS.fwdMap_fwdMapInv hW.1 hW.2.1 ht.le (hVO hx.2).1.1
        obtain ⟨φ, hφb, hφd, hφf, -⟩ := exists_inverse hD hf hb
        have h2 : Tendsto φ (𝓝 (f τ)) (𝓝 (φ (f τ))) :=
          (hφd.differentiableAt (isOpen_H.mem_nhds hfτ)).continuousAt
        rw [hφf hτD] at h2
        refine (h2.comp h1).congr' ?_
        filter_upwards [hmemE] with x hx using hφf hx.1.1
      · left
        have hwr : w' = (w'.re : ℂ) := Complex.ext (by simp) (by simp [← h0im])
        have hre0 : w'.re ≠ 0 := fun h => h0 (by rw [hwr, h, ofReal_zero])
        have hpos : 0 < σ * w'.re :=
          hσV _ hre0 ((abs_re_le_norm _).trans hw'n) (hwr ▸ hw'cl)
        refine hGle _ le_rfl ?_
        have h1 : Real.arccos (σ * w'.re / ‖w'‖) / π = 0 := by
          have h2 : ‖w'‖ = σ * w'.re := by
            conv_lhs => rw [hwr]
            rw [norm_real, Real.norm_eq_abs]
            rcases hσ with rfl | rfl
            · rw [one_mul] at hpos ⊢; exact abs_of_pos hpos
            · rw [neg_one_mul] at hpos ⊢; exact abs_of_neg (by linarith)
          rw [h2, div_self hpos.ne', Real.arccos_one, zero_div]
        have h3 := (hh h0).tendsto.comp hw'
        rwa [h1] at h3
  refine ⟨E, G, hEo, inter_subset_left, hqE, hharm, hG1, fun y hy hyseg ε hε => ?_, fun ε hε => ?_, ?_⟩
  · refine (show 𝓝[E] y ≤ 𝓟 {x | G x ≤ ε} from le_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_) (mem_principal_self _)
    rcases key 𝒰 (h𝒰.trans inf_le_right) ε hε with h | ⟨y1, h1, h2⟩
    · exact le_principal_iff.2 h
    · exfalso
      have e : y1 = y := eq_of_nhds_neBot (𝒰.neBot.mono (le_inf h1 (h𝒰.trans nhdsWithin_le_nhds)))
      rcases h2 with h2 | ⟨x, hx, h2⟩
      · exact hy.2 (e ▸ h2)
      · exact hyseg x hx (e ▸ h2)
  · refine (show cocompact ℂ ⊓ 𝓟 E ≤ 𝓟 {x | G x ≤ ε} from le_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_)
      (mem_principal_self _)
    rcases key 𝒰 (h𝒰.trans inf_le_right) ε hε with h | ⟨y1, h1, -⟩
    · exact le_principal_iff.2 h
    · exfalso
      obtain ⟨K, hK, hKy⟩ := exists_compact_mem_nhds y1
      have h2 : Kᶜ ∈ (𝒰 : Filter ℂ) := (h𝒰.trans inf_le_left) hK.compl_mem_cocompact
      obtain ⟨x, hx1, hx2⟩ := 𝒰.neBot.nonempty_of_mem (inter_mem h2 (h1 hKy))
      exact hx1 hx2
  · have h1 : sine w ≤ π * (Real.arccos (σ * w.re / ‖w‖) / π) := sin_arg_le hwH hσ
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hπ.le)
    have harg : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → |arg (1 + ζ)| ≤ π / 2 * ‖ζ‖ := by
      intro ζ hζ
      have h1 : 0 ≤ (1 + ζ).re := by
        have := (abs_le.1 ((abs_re_le_norm ζ).trans hζ)).1
        rw [add_re, one_re]; linarith
      have h2 := abs_arg_le_pi_div_two_iff.2 h1
      have h3 : |Real.sin (arg (1 + ζ))| ≤ ‖ζ‖ := by
        rcases eq_or_ne (1 + ζ) 0 with h0 | h0
        · rw [h0, arg_zero, Real.sin_zero, abs_zero]; exact norm_nonneg _
        rw [sin_arg, abs_div, abs_norm, div_le_iff₀ (norm_pos_iff.2 h0)]
        have h4 : (1 + ζ).im ^ 2 ≤ (‖ζ‖ * ‖1 + ζ‖) ^ 2 := by
          rw [mul_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
          simp only [normSq_apply, add_re, add_im, one_re, one_im, zero_add]
          nlinarith [sq_nonneg (ζ.re + ζ.re ^ 2 + ζ.im ^ 2)]
        exact abs_le_of_sq_le_sq h4 (by positivity)
      have h5 := Real.mul_abs_le_abs_sin h2
      have h6 : 2 / π * |arg (1 + ζ)| ≤ ‖ζ‖ := h5.trans h3
      rw [div_mul_eq_mul_div, div_le_iff₀ hπ] at h6
      linarith
    have hwρ1 : ‖w / ρ‖ ≤ 1 := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, div_le_one hρ]; exact hwρ.le
    have hρc : (ρ : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
    have e1 : arg (ρ + w) = arg (1 + w / ρ) := by
      rw [show (ρ : ℂ) + w = (ρ : ℂ) * (1 + w / ρ) by field_simp, arg_real_mul _ hρ]
    have e2 : arg (ρ - w) = arg (1 + -(w / ρ)) := by
      rw [show (ρ : ℂ) - w = (ρ : ℂ) * (1 + -(w / ρ)) by field_simp; ring, arg_real_mul _ hρ]
    have h2 := (le_abs_self _).trans (harg _ hwρ1)
    have h3 := (neg_le_abs _).trans (harg (-(w / ρ)) (by rwa [norm_neg]))
    rw [norm_neg] at h3
    have h4 : ‖w / ρ‖ = 2 * ‖w‖ / ‖g c‖ := by
      rw [norm_div, norm_real, Real.norm_of_nonneg hρ.le, hρdef]; field_simp
    have h5 : 2 / π * (arg (ρ + w) - arg (ρ - w)) ≤ 4 * ‖w‖ / ‖g c‖ := by
      rw [e1, e2]
      have h6 : arg (1 + w / ρ) - arg (1 + -(w / ρ)) ≤ π * ‖w / ρ‖ := by linarith
      refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans_eq ?_
      rw [h4]; field_simp; ring
    change Real.arccos (σ * w.re / ‖w‖) / π ≤ F w + 4 * ‖w‖ / ‖g c‖
    simp only [hF, sepFun]
    linarith

end

/-- **Some time between the two distances both points have a small sine.** -/
theorem small_sine : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ), G1zDrvGood W → ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D →
    DifferentiableOn ℂ f D → BijOn f D H → ∀ (z w : ℂ) (s s' a b : ℝ), z ∈ slitDom D f W b → w ∈ D → 0 < s → 0 < s' →
    4 * s ≤ ‖z - w‖ → 4 * s' ≤ ‖z - w‖ → 0 ≤ a → a ≤ b → s < slitDist D f W z 0 → s' < slitDist D f W w 0 →
    slitDist D f W z a = s → (∀ t ∈ Ico 0 a, s < slitDist D f W z t) →
    slitDist D f W w b = s' → (∀ t ∈ Ico 0 b, s' < slitDist D f W w t) →
    ∃ t ∈ Icc a b, min (sine (fwdMap W t (f z))) (sine (fwdMap W t (f w))) ≤ C * (s / ‖z - w‖) ^ (1 / 8 : ℝ) := by
  refine ⟨120, by norm_num, ?_⟩
  intro W hW D f hD hf hb z w s s' a b hzb hwD hs hs' h4s h4s' ha hab h0z h0w haz hfa hbw hfb
  have hR0 : 0 < ‖z - w‖ := lt_of_lt_of_le (by linarith) h4s
  set β := s / ‖z - w‖ with hβ
  have hβ0 : 0 < β := div_pos hs hR0
  have hwb : w ∈ slitDom D f W b := mem_of_slitDist_pos (hbw ▸ hs')
  have hb0 : 0 ≤ b := ha.trans hab
  have hsine1 : ∀ ζ : ℂ, sine ζ ≤ 1 := fun ζ =>
    div_le_one_of_le₀ ((le_abs_self _).trans (abs_im_le_norm ζ)) (norm_nonneg _)
  have hβ8 : ∀ e : ℝ, 1 / 8 ≤ e → β ≤ 1 → β ^ e ≤ β ^ (1 / 8 : ℝ) := fun e he h1 =>
    Real.rpow_le_rpow_of_exponent_ge hβ0 h1 he
  rcases lt_or_ge (1 / 64 : ℝ) β with hbig | hsm
  · refine ⟨a, ⟨le_rfl, hab⟩, (min_le_left _ _).trans ((hsine1 _).trans ?_)⟩
    have h1 : (1 / 64 : ℝ) ^ (1 / 8 : ℝ) ≤ β ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hbig.le (by norm_num)
    have h2 : (1 / 64 : ℝ) ≤ (1 / 64 : ℝ) ^ (1 / 8 : ℝ) :=
      Real.self_le_rpow_of_le_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hβ1 : β ≤ 1 := hsm.trans (by norm_num)
  have hβ8' : 0 ≤ β ^ (1 / 8 : ℝ) := Real.rpow_nonneg hβ0.le _
  -- square roots
  have hsqβ : Real.sqrt β = β ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow β
  have hsqsq : Real.sqrt (Real.sqrt β) = β ^ (1 / 4 : ℝ) := by
    rw [hsqβ, Real.sqrt_eq_rpow, ← Real.rpow_mul hβ0.le]; norm_num
  -- facts at any time of `[a, b]`
  have hat : ∀ t ∈ Icc a b, z ∈ slitDom D f W t ∧ w ∈ slitDom D f W t ∧
      fwdMap W t (f z) ∈ H ∧ fwdMap W t (f w) ∈ H ∧ fwdMap W t (f z) ≠ fwdMap W t (f w) ∧
      pairR (fwdMap W t (f z)) (fwdMap W t (f w)) ≤ 2 * Real.sqrt β := by
    intro t ht
    have ht0 : 0 ≤ t := ha.trans ht.1
    have hz := slitDom_anti D f W ht.2 hzb
    have hw := slitDom_anti D f W ht.2 hwb
    have hbij := bijOn_slit hW.1 hW.2.1 hb ht0
    have hne : (slitDom D f W t)ᶜ.Nonempty :=
      (compl_nonempty_of_pos hs.le h0z).mono (compl_subset_compl.2 (slitDom_anti D f W ht0))
    have hda : slitDist D f W z t ≤ s := by
      have h1 : (slitDom D f W a)ᶜ.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty] at hn
        rw [slitDist, hn, infDist_empty] at haz
        linarith
      exact (slitDist_anti ht.1 h1).trans haz.le
    refine ⟨hz, hw, hbij.mapsTo hz, hbij.mapsTo hw, fun h => ?_, ?_⟩
    · have := hbij.injOn hz hw h
      rw [this, sub_self, norm_zero] at hR0
      exact lt_irrefl _ hR0
    · rw [hsqβ]
      exact pairR_le (isOpen_slitDom hW.1 hD hf ht0) hne (differentiableOn_slit hW.1 hf ht0) hbij hz hw hs hda h4s
  have hsqle : Real.sqrt β ≤ 1 / 8 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hq4 : β ^ (1 / 4 : ℝ) ≤ β ^ (1 / 8 : ℝ) := hβ8 _ (by norm_num) hβ1
  have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hsqR : ∀ R : ℝ, R ≤ 2 * Real.sqrt β → Real.sqrt R ≤ 3 / 2 * β ^ (1 / 4 : ℝ) := by
    intro R hR
    refine (Real.sqrt_le_sqrt hR).trans ?_
    rw [Real.sqrt_mul zero_le_two, hsqsq]
    exact mul_le_mul_of_nonneg_right hsq2 (Real.rpow_nonneg hβ0.le _)
  -- the case of one distance reached: the other image is much smaller
  have hcase : ∀ t ∈ Icc a b, ∀ c q : ℂ, c ∈ slitDom D f W t → q ∈ slitDom D f W t →
      fwdMap W t (f c) ∈ H → fwdMap W t (f q) ∈ H →
      ‖fwdMap W t (f q)‖ ≤ ‖fwdMap W t (f c)‖ →
      pairR (fwdMap W t (f c)) (fwdMap W t (f q)) ≤ 2 * Real.sqrt β → fwdMap W t (f c) ≠ fwdMap W t (f q) →
      (‖fwdMap W t (f q)‖ < ‖fwdMap W t (f c)‖ / 2 → ‖fwdMap W t (f q)‖ / ‖fwdMap W t (f c)‖ ≤ 3 / 2 * β ^ (1 / 4 : ℝ) →
        sine (fwdMap W t (f q)) ≤ 120 * β ^ (1 / 8 : ℝ)) →
      min (sine (fwdMap W t (f c))) (sine (fwdMap W t (f q))) ≤ 120 * β ^ (1 / 8 : ℝ) := by
    intro t ht c q hc hq hZ hQ hle hR hne hsep
    set Z := fwdMap W t (f c) with hZd
    set Q := fwdMap W t (f q) with hQd
    set R := pairR Z Q with hRd
    have hZ' : 0 < Z.im := hZ
    have hQ' : 0 < Q.im := hQ
    have hZ0 : 0 < ‖Z‖ := norm_pos_iff.2 fun h => by rw [h] at hZ'; simp at hZ'
    have hQ0 : 0 < ‖Q‖ := norm_pos_iff.2 fun h => by rw [h] at hQ'; simp at hQ'
    have hR0' : 0 ≤ R := by rw [hRd, pairR]; positivity
    have hRs : Real.sqrt R ≤ 3 / 2 * β ^ (1 / 4 : ℝ) := hsqR R hR
    have hR14 : R ≤ 1 / 4 := hR.trans (by linarith)
    have hsR : Real.sqrt R ≤ 1 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
    have hsR0 : 0 < Real.sqrt R := by
      refine Real.sqrt_pos.2 ?_
      rw [hRd, pairR]
      have h1 : 0 < ‖Z - Q‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
      have h2 : 0 < ‖Z - conj Q‖ := by
        refine norm_pos_iff.2 fun h => ?_
        have := congrArg im h
        simp at this
        linarith
      positivity
    by_cases hratio : Real.sqrt R ≤ ‖Q‖ / ‖Z‖
    · have hmax : max (‖Z‖ / ‖Q‖) (‖Q‖ / ‖Z‖) ≤ (Real.sqrt R)⁻¹ := by
        refine max_le ?_ ?_
        · rw [← inv_div]; exact inv_anti₀ hsR0 hratio
        · refine ((div_le_one hZ0).2 hle).trans ((one_le_inv₀ hsR0).2 (hsR.trans (by norm_num)))
      have hprod : sine Z * sine Q ≤ 4 * Real.sqrt R := by
        refine (sine_mul_le hZ' hQ' hne).trans ?_
        refine (mul_le_mul_of_nonneg_left hmax (by positivity)).trans_eq ?_
        rw [← hRd, ← div_eq_mul_inv, mul_div_assoc, Real.div_sqrt]
      have hsZ : 0 ≤ sine Z := div_nonneg hZ'.le (norm_nonneg _)
      have hsQ : 0 ≤ sine Q := div_nonneg hQ'.le (norm_nonneg _)
      have hmin : min (sine Z) (sine Q) ^ 2 ≤ 6 * β ^ (1 / 4 : ℝ) := by
        have h1 : min (sine Z) (sine Q) ^ 2 ≤ sine Z * sine Q := by
          rw [sq]
          exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min hsZ hsQ) hsZ
        linarith
      have h2 : β ^ (1 / 4 : ℝ) = (β ^ (1 / 8 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hβ0.le]; norm_num
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) (hmin.trans ?_)
      rw [h2, mul_pow]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
    · push Not at hratio
      have h1 : ‖Q‖ / ‖Z‖ < 1 / 2 := hratio.trans_le hsR
      rw [div_lt_iff₀ hZ0] at h1
      exact (min_le_right _ _).trans (hsep (by linarith) (hratio.le.trans hRs))
  have hfinal : ∀ G r : ℝ, G ≤ 5 * β ^ (1 / 2 : ℝ) → r ≤ 3 / 2 * β ^ (1 / 4 : ℝ) →
      π * (G + 4 * r) ≤ 120 * β ^ (1 / 8 : ℝ) := by
    intro G r hG hr
    have h2 : β ^ (1 / 2 : ℝ) ≤ β ^ (1 / 8 : ℝ) := hβ8 _ (by norm_num) hβ1
    have h3 : G + 4 * r ≤ 11 * β ^ (1 / 8 : ℝ) := by linarith
    have h4 := mul_le_mul_of_nonneg_left h3 Real.pi_pos.le
    have h5 := mul_le_mul_of_nonneg_right Real.pi_le_four (show 0 ≤ 11 * β ^ (1 / 8 : ℝ) by positivity)
    linarith
  -- at `a`: the image of `w` is the smaller one
  by_cases hA : ‖fwdMap W a (f w)‖ ≤ ‖fwdMap W a (f z)‖
  · have haI : a ∈ Icc a b := ⟨le_rfl, hab⟩
    obtain ⟨hz, hw, hZ, hQ, hne, hR⟩ := hat a haI
    refine ⟨a, haI, hcase a haI z w hz hw hZ hQ hA hR hne fun hsmall hrat => ?_⟩
    obtain ⟨ha0, hball, τ, hτD, hτ, hτd, hτn⟩ := first_time hW hD hf hs ha h0z haz hfa
    have hseg : ∀ x ∈ Ioc (0 : ℝ) 1, τ + x * (z - τ) ∈ slitDom D f W a := by
      intro x hx
      refine hball ?_
      rw [mem_ball, segment_point ⟨hx.1.le, hx.2⟩, hτd]
      nlinarith [hx.1]
    have hsegd : ∀ x ∈ Icc (0 : ℝ) 1, dist (τ + x * (z - τ)) z ≤ s := by
      intro x hx
      rw [segment_point hx, hτd]
      nlinarith [hx.1]
    have hqseg : ∀ x ∈ Icc (0 : ℝ) 1, w ≠ τ + x * (z - τ) := by
      intro x hx h
      have h1 := hsegd x hx
      rw [← h, dist_comm, dist_eq_norm] at h1
      linarith
    obtain ⟨E, G, hE, hEΩ, hqE, hharm, hG1, hbd, hinf, hsin⟩ :=
      sep hW hD hf hb ha0 hτD hτ hτn hz hseg hw hqseg hsmall
    have hbij := bijOn_slit hW.1 hW.2.1 hb ha
    have hne' : (slitDom D f W a)ᶜ.Nonempty := ⟨τ, hτn⟩
    have hG := beurling_far (isOpen_slitDom hW.1 hD hf ha) hne' (differentiableOn_slit hW.1 hf ha) hbij hE hEΩ hz
      hqE hharm hG1 hs haz.le (by rw [norm_sub_rev]; linarith)
      (fun y hy hsy ε hε => hbd y hy (fun x hx h => by
        have h1 := hsegd x hx
        rw [← h, dist_eq_norm] at h1
        linarith) ε hε) hinf
    rw [norm_sub_rev, ← hβ] at hG
    rw [mul_div_assoc] at hsin
    exact hsin.trans (hfinal _ _ hG hrat)
  push Not at hA
  -- at `b`: the image of `z` is the smaller one
  by_cases hB : ‖fwdMap W b (f z)‖ ≤ ‖fwdMap W b (f w)‖
  · have hbI : b ∈ Icc a b := ⟨hab, le_rfl⟩
    obtain ⟨hz, hw, hZ, hQ, hne, hR⟩ := hat b hbI
    have hRsymm : pairR (fwdMap W b (f w)) (fwdMap W b (f z)) ≤ 2 * Real.sqrt β := by
      have e : ∀ Z Q : ℂ, pairR Z Q = pairR Q Z := by
        intro Z Q
        have h1 : ‖Z - conj Q‖ = ‖Q - conj Z‖ := by
          rw [← norm_conj (Z - conj Q), map_sub, conj_conj, norm_sub_rev]
        rw [pairR, pairR, h1, norm_sub_rev Z Q, mul_comm Z.im]
      rw [e]; exact hR
    refine ⟨b, hbI, (min_comm _ _).trans_le (hcase b hbI w z hw hz hQ hZ hB hRsymm hne.symm fun hsmall hrat => ?_)⟩
    obtain ⟨hb0', hball, σ, hσD, hσ, hσd, hσn⟩ := first_time hW hD hf hs' hb0 h0w hbw hfb
    have hseg : ∀ x ∈ Ioc (0 : ℝ) 1, σ + x * (w - σ) ∈ slitDom D f W b := by
      intro x hx
      refine hball ?_
      rw [mem_ball, segment_point ⟨hx.1.le, hx.2⟩, hσd]
      nlinarith [hx.1]
    have hsegd : ∀ x ∈ Icc (0 : ℝ) 1, 3 * ‖z - w‖ / 4 ≤ dist (σ + x * (w - σ)) z := by
      intro x hx
      have h1 : dist (σ + x * (w - σ)) w ≤ s' := by
        rw [segment_point hx, hσd]
        nlinarith [hx.1]
      have h2 := dist_triangle_left z w (σ + x * (w - σ))
      rw [dist_eq_norm z w] at h2
      linarith
    have hqseg : ∀ x ∈ Icc (0 : ℝ) 1, z ≠ σ + x * (w - σ) := by
      intro x hx h
      have h1 := hsegd x hx
      rw [← h, dist_self] at h1
      linarith
    obtain ⟨E, G, hE, hEΩ, hqE, hharm, hG1, hbd, -, hsin⟩ :=
      sep hW hD hf hb hb0' hσD hσ hσn hw hseg hz hqseg hsmall
    have hbij := bijOn_slit hW.1 hW.2.1 hb hb0
    have hne' : (slitDom D f W b)ᶜ.Nonempty := ⟨σ, hσn⟩
    have hdz : infDist z (slitDom D f W b)ᶜ ≤ s := by
      have h1 : (slitDom D f W a)ᶜ.Nonempty := by
        by_contra hn
        rw [not_nonempty_iff_eq_empty] at hn
        rw [slitDist, hn, infDist_empty] at haz
        linarith
      exact (slitDist_anti hab h1).trans haz.le
    have hG := beurling_near (isOpen_slitDom hW.1 hD hf hb0) hne' (differentiableOn_slit hW.1 hf hb0) hbij hE hEΩ
      hqE hharm hG1 hs (show s ≤ ‖z - w‖ / 2 by linarith) hdz
      (fun y hy hyS ε hε => hbd y hy (fun x hx h => by
        have h1 := hsegd x hx
        rw [← h] at h1
        rw [mem_ball] at hyS
        linarith) ε hε)
    have hG' : G z ≤ 5 * β ^ (1 / 2 : ℝ) := by
      refine hG.trans ?_
      have e : s / (‖z - w‖ / 2) = 2 * β := by rw [hβ]; ring
      rw [e, Real.mul_rpow zero_le_two hβ0.le, ← Real.sqrt_eq_rpow 2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hβ0.le _)
    rw [mul_div_assoc] at hsin
    exact hsin.trans (hfinal _ _ hG' hrat)
  push Not at hB
  -- in between the two moduli agree
  have hcont : ∀ x : ℂ, x ∈ slitDom D f W b → ContinuousOn (fun t => ‖fwdMap W t (f x)‖) (Icc a b) :=
    fun x hx => (Thm11Asm.MeasCont.continuousOn_fwdMap_Icc hW.1 hx.2.1 ha hab hx.2.2).norm
  obtain ⟨t, ht, e⟩ : (0 : ℝ) ∈ (fun t => ‖fwdMap W t (f z)‖ - ‖fwdMap W t (f w)‖) '' Icc a b :=
    intermediate_value_Icc hab
      (show ContinuousOn (fun t => ‖fwdMap W t (f z)‖ - ‖fwdMap W t (f w)‖) (Icc a b) from
        (hcont z hzb).sub (hcont w hwb))
      ⟨(sub_neg.2 hA).le, (sub_pos.2 hB).le⟩
  obtain ⟨hz, hw, hZ, hQ, hne, hR⟩ := hat t ht
  have heq : ‖fwdMap W t (f z)‖ = ‖fwdMap W t (f w)‖ := sub_eq_zero.1 e
  refine ⟨t, ht, hcase t ht z w hz hw hZ hQ heq.ge hR hne fun hsmall _ => ?_⟩
  have := norm_nonneg (fwdMap W t (f w))
  linarith

/-- A first time exists, once the curve has come within `s`. -/
theorem exists_first_time {D : Set ℂ} {f : ℂ → ℂ} {W : ℝ → ℝ} (hW : G1zDrvGood W) (hD : IsOpen D)
    (hf : DifferentiableOn ℂ f D) (hb : BijOn f D H) {z : ℂ} {s T : ℝ} (hs : 0 < s) (hT : 0 ≤ T)
    (h0 : s < slitDist D f W z 0) (hTs : slitDist D f W z T ≤ s) :
    ∃ a ∈ Icc 0 T, slitDist D f W z a = s ∧ ∀ t ∈ Ico 0 a, s < slitDist D f W z t := by
  have hchord := hW.2.2.2.1
  set B := closedBall z s with hB
  have hB0 : B ⊆ slitDom D f W 0 := fun x hx =>
    ball_infDist_compl_subset (x := z) (s := slitDom D f W 0) (lt_of_le_of_lt (mem_closedBall.1 hx) h0)
  have hfB : IsCompact (f '' B) :=
    (isCompact_closedBall z s).image_of_continuousOn (hf.continuousOn.mono fun x hx => (hB0 hx).1)
  have htr : ContinuousOn (trace W) (Icc 0 T) := hchord.2.1.mono Icc_subset_Ici_self
  set U := Icc (0 : ℝ) T ∩ trace W ⁻¹' (f '' B) with hU
  have hUc : IsClosed U := htr.preimage_isClosed_of_isClosed isClosed_Icc hfB.isClosed
  -- the curve comes within `s` by time `t` exactly if it has a point of the closed disc
  have hhit : ∀ u : ℝ, 0 < u → ∀ t : ℝ, u ≤ t → ∀ x ∈ B, f x = trace W u → slitDist D f W z t ≤ dist z x := by
    intro u hu t hut x hx e
    refine infDist_le_dist_of_mem fun h => h.2.2 ?_
    rw [hW.2.2.2.2 t (hu.le.trans hut)]
    exact ⟨u, ⟨hu, hut⟩, e.symm⟩
  have hfind : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ B, x ∉ slitDom D f W t → ∃ u ∈ Ioc 0 t, f x = trace W u := by
    intro t ht x hx hxn
    have h1 : f x ∈ fwdHull W t := by
      by_contra h
      exact hxn ⟨(hB0 hx).1, (hB0 hx).2.1, h⟩
    rw [hW.2.2.2.2 t ht] at h1
    obtain ⟨u, hu, e⟩ := h1
    exact ⟨u, hu, e.symm⟩
  have hUne : U.Nonempty := by
    have hne : (slitDom D f W T)ᶜ.Nonempty :=
      (compl_nonempty_of_pos hs.le h0).mono (compl_subset_compl.2 (slitDom_anti D f W hT))
    obtain ⟨x, hx, hxd⟩ := (isOpen_slitDom hW.1 hD hf hT).isClosed_compl.exists_infDist_eq_dist hne z
    have hxB : x ∈ B := by
      rw [hB, mem_closedBall, dist_comm, ← hxd]; exact hTs
    obtain ⟨u, hu, e⟩ := hfind T hT x hxB hx
    exact ⟨u, ⟨hu.1.le, hu.2⟩, x, hxB, e⟩
  have hUb : BddBelow U := ⟨0, fun u hu => hu.1.1⟩
  set a := sInf U with haU
  have haM : a ∈ U := hUc.csInf_mem hUne hUb
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne haM.1.1 fun h => ?_
    obtain ⟨x, hx, e⟩ := haM.2
    rw [← h, hchord.1] at e
    have : 0 < (f x).im := (hB0 hx).2.1
    rw [e] at this
    simp at this
  have hfirst : ∀ t ∈ Ico 0 a, s < slitDist D f W z t := by
    intro t ht
    by_contra hle
    push Not at hle
    have hne : (slitDom D f W t)ᶜ.Nonempty :=
      (compl_nonempty_of_pos hs.le h0).mono (compl_subset_compl.2 (slitDom_anti D f W ht.1))
    obtain ⟨x, hx, hxd⟩ := (isOpen_slitDom hW.1 hD hf ht.1).isClosed_compl.exists_infDist_eq_dist hne z
    have hxB : x ∈ B := by
      rw [hB, mem_closedBall, dist_comm, ← hxd]; exact hle
    obtain ⟨u, hu, e⟩ := hfind t ht.1 x hxB hx
    have huU : u ∈ U := ⟨⟨hu.1.le, hu.2.trans (ht.2.le.trans haM.1.2)⟩, x, hxB, e⟩
    exact absurd (csInf_le hUb huU) (not_le.2 (hu.2.trans_lt ht.2))
  obtain ⟨x, hx, e⟩ := haM.2
  have hale : slitDist D f W z a ≤ s := (hhit a ha0 a le_rfl x hx e).trans (by rw [dist_comm]; exact hx)
  refine ⟨a, haM.1, le_antisymm hale (not_lt.1 fun hlt => ?_), hfirst⟩
  have hne : (slitDom D f W a)ᶜ.Nonempty :=
    (compl_nonempty_of_pos hs.le h0).mono (compl_subset_compl.2 (slitDom_anti D f W ha0.le))
  obtain ⟨y, hy, hyd⟩ := (isOpen_slitDom hW.1 hD hf ha0.le).isClosed_compl.exists_infDist_eq_dist hne z
  have hyb : y ∈ ball z s := by
    rw [mem_ball, dist_comm, ← hyd]; exact hlt
  obtain ⟨u, hu, ey⟩ := hfind a ha0.le y (ball_subset_closedBall hyb) hy
  have hua : u = a := by
    refine le_antisymm hu.2 (csInf_le hUb ?_)
    exact ⟨⟨hu.1.le, hu.2.trans haM.1.2⟩, y, ball_subset_closedBall hyb, ey⟩
  rw [hua] at ey
  -- the image of the open disc is a neighbourhood of the tip, so the curve is there before time `a`
  obtain ⟨ψ, -, hψd, hψf, hfψ⟩ := exists_inverse hD hf hb
  have hfy : f y ∈ H := (hB0 (ball_subset_closedBall hyb)).2.1
  have hcont : ContinuousWithinAt (fun u => ψ (trace W u)) (Ico 0 a) a := by
    have h1 : ContinuousWithinAt (trace W) (Ico 0 a) a :=
      (hchord.2.1 a ha0.le).mono fun u hu => hu.1
    have h2 : ContinuousAt ψ (trace W a) := (hψd.differentiableAt (isOpen_H.mem_nhds (ey ▸ hfy))).continuousAt
    exact h2.comp_continuousWithinAt h1
  have hψa : ψ (trace W a) = y := by rw [← ey]; exact hψf (hB0 (ball_subset_closedBall hyb)).1
  have hev : ∀ᶠ u in 𝓝[Ico 0 a] a, ψ (trace W u) ∈ ball z s ∧ trace W u ∈ H := by
    refine (hcont.tendsto.eventually (isOpen_ball.mem_nhds (hψa ▸ hyb))).and ?_
    exact ((hchord.2.1 a ha0.le).mono fun u (hu : u ∈ Ico 0 a) => hu.1).tendsto.eventually
      (isOpen_H.mem_nhds (ey ▸ hfy))
  have hbot : (𝓝[Ico 0 a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 ?_
    rw [closure_Ico ha0.ne]
    exact ⟨ha0.le, le_rfl⟩
  obtain ⟨u, ⟨hub, huH⟩, huI⟩ := (hev.and self_mem_nhdsWithin).exists
  have huU : u ∈ U :=
    ⟨⟨huI.1, huI.2.le.trans haM.1.2⟩, ψ (trace W u), ball_subset_closedBall hub, hfψ huH⟩
  exact absurd (csInf_le hUb huU) (not_le.2 huI.2)

/-- **Both distances reached.** At the time found, one of the two distances is at most `s`. -/
theorem small_sine_before : ∃ C : ℝ, 0 < C ∧ ∀ (W : ℝ → ℝ), G1zDrvGood W → ∀ (D : Set ℂ) (f : ℂ → ℂ), IsOpen D →
    DifferentiableOn ℂ f D → BijOn f D H → ∀ (z w : ℂ) (s T : ℝ), z ∈ slitDom D f W T → w ∈ slitDom D f W T →
    0 < s → 4 * s ≤ ‖z - w‖ → 0 ≤ T → s < slitDist D f W z 0 → s < slitDist D f W w 0 →
    slitDist D f W z T ≤ s → slitDist D f W w T ≤ s →
    ∃ t ∈ Icc 0 T, min (sine (fwdMap W t (f z))) (sine (fwdMap W t (f w))) ≤ C * (s / ‖z - w‖) ^ (1 / 8 : ℝ) ∧
      (slitDist D f W z t ≤ s ∨ slitDist D f W w t ≤ s) := by
  obtain ⟨C, hC, h⟩ := small_sine
  refine ⟨C, hC, fun W hW D f hD hf hb z w s T hz hw hs h4 hT h0z h0w hTz hTw => ?_⟩
  obtain ⟨a, ha, haz, hfa⟩ := exists_first_time hW hD hf hb hs hT h0z hTz
  obtain ⟨b, hb', hbw, hfb⟩ := exists_first_time hW hD hf hb hs hT h0w hTw
  rcases le_total a b with hab | hab
  · obtain ⟨t, ht, hm⟩ := h W hW D f hD hf hb z w s s a b (slitDom_anti D f W hb'.2 hz) hw.1 hs hs h4 h4 ha.1 hab
      h0z h0w haz hfa hbw hfb
    have hne : (slitDom D f W a)ᶜ.Nonempty :=
      (compl_nonempty_of_pos hs.le h0z).mono (compl_subset_compl.2 (slitDom_anti D f W ha.1))
    exact ⟨t, ⟨ha.1.trans ht.1, ht.2.trans hb'.2⟩, hm, Or.inl ((slitDist_anti ht.1 hne).trans haz.le)⟩
  · have h4' : 4 * s ≤ ‖w - z‖ := by rwa [norm_sub_rev]
    obtain ⟨t, ht, hm⟩ := h W hW D f hD hf hb w z s s b a (slitDom_anti D f W ha.2 hw) hz.1 hs hs h4' h4' hb'.1 hab
      h0w h0z hbw hfb haz hfa
    have hne : (slitDom D f W b)ᶜ.Nonempty :=
      (compl_nonempty_of_pos hs.le h0w).mono (compl_subset_compl.2 (slitDom_anti D f W hb'.1))
    rw [min_comm, norm_sub_rev] at hm
    exact ⟨t, ⟨hb'.1.trans ht.1, ht.2.trans ha.2⟩, hm, Or.inr ((slitDist_anti ht.1 hne).trans hbw.le)⟩

end MoT.N23.C4Sine
