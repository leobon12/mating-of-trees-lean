import MoT.Num.N23_C4SineA
import QuantumZipper.Proofs.Thm18.LWBeurlingMain

/-! # The Beurling estimate for functions bounded above, near the boundary and far from it -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Metric Filter Complex
open scoped Real Topology

namespace MoT.N23.C4Sine

open QuantumZipper QuantumZipper.Thm18Asm.LWFar

/-- The core estimate at a cut-off level `ε`, when `d ≤ ρ/2`; only `h ≤ 1` is used. This is the proof of
`lwb_core` of the Beurling estimate with the lower bound `0 ≤ h` removed. -/
theorem beurling_core {D K : Set ℂ} {w : ℂ} {d ρ : ℝ} {h : ℂ → ℝ} (hD : IsOpen D) (hwD : w ∈ D)
    (hd : 0 < d) (hdρ : d ≤ ρ / 2) (hK : IsConnected K) (hKD : Disjoint K D)
    (hKd : (K ∩ closedBall w d).Nonempty) (hKρ : (K \ ball w ρ).Nonempty)
    (hharm : InnerProductSpace.HarmonicOnNhd h (connectedComponentIn (D ∩ ball w ρ) w))
    (hbnd : ∀ x ∈ connectedComponentIn (D ∩ ball w ρ) w, h x ≤ 1)
    (hdecay : ∀ x₀ ∈ frontier D ∩ ball w ρ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x ∈ connectedComponentIn (D ∩ ball w ρ) w, dist x x₀ < δ → h x ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    h w ≤ 2 * ε + Real.sqrt (8 * (d / ρ)) := by
  set Vc := connectedComponentIn (D ∩ ball w ρ) w with hVc
  have hρ : 0 < ρ := by linarith
  have hVco : IsOpen Vc := (hD.inter isOpen_ball).connectedComponentIn
  have hwVc : w ∈ Vc := mem_connectedComponentIn ⟨hwD, mem_ball_self hρ⟩
  have hVcD : Vc ⊆ D := (connectedComponentIn_subset _ _).trans inter_subset_left
  obtain ⟨φ, hφC, hφ0, hφ', hφ'', hφge⟩ := smoothCutStmt_holds ε hε
  -- properties of `φ`
  have hφd : Differentiable ℝ φ := hφC.differentiable (by norm_num)
  have hφmono : Monotone φ := monotone_of_deriv_nonneg hφd fun s => (hφ' s).1
  have hφnn : ∀ s, 0 ≤ φ s := by
    intro s
    rcases le_total s ε with h1 | h1
    · rw [hφ0 s h1]
    · rw [← hφ0 ε le_rfl]; exact hφmono h1
  have hφ1 : φ 1 ≤ 1 := by
    have := image_sub_le_mul_sub_of_deriv_le hφd (fun s => (hφ' s).2) (x := 0) (y := 1) zero_le_one
    rw [hφ0 0 hε.le] at this; linarith
  -- local harmonic conjugates
  have hloc : ∀ x ∈ Vc, ∃ f : ℂ → ℂ, AnalyticAt ℂ f x ∧ h =ᶠ[𝓝 x] fun y => (f y).re := by
    intro x hx
    obtain ⟨r, hr, hrs⟩ := Metric.isOpen_iff.1 hVco x hx
    obtain ⟨F, hFa, hFeq⟩ := (hharm.mono hrs).exists_analyticOnNhd_ball_re_eq
    refine ⟨F, hFa x (mem_ball_self hr), ?_⟩
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with y hy
    exact (hFeq hy).symm
  have hform := extLocalFormStmt_holds D w ρ ε h φ hD hε hφC hφ0 hφ'' hloc hdecay
  set v : ℂ → ℝ := fun x => φ (Vc.indicator h x) with hv
  obtain ⟨hVC2, hVsub⟩ := logPolarSubharmStmt_holds v w ρ hρ hform
  set V : ℂ → ℝ := fun ζ => v (w + Complex.exp ζ) with hV
  set T := Real.log ρ with hT
  -- elementary properties of `V`
  have hind : ∀ x, Vc.indicator h x ≤ 1 := by
    intro x
    by_cases hx : x ∈ Vc
    · rw [indicator_of_mem hx]; exact hbnd x hx
    · rw [indicator_of_notMem hx]; exact zero_le_one
  have hV01 : ∀ ζ, 0 ≤ V ζ ∧ V ζ ≤ 1 := fun ζ =>
    ⟨hφnn _, (hφmono (hind _)).trans hφ1⟩
  have hper : ∀ ζ : ℂ, V (ζ + 2 * π * Complex.I) = V ζ := by
    intro ζ
    simp only [hV, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  have hlineV : ∀ t : ℝ, t < T → Continuous fun θ : ℝ => V ((t : ℂ) + (θ : ℂ) * Complex.I) :=
    fun t ht => hVC2.continuousOn.comp_continuous (lwb_line_continuous t)
      fun θ => by simp [ht]
  -- zeros on the circles
  have hzero : ∀ t : ℝ, Real.log d ≤ t → t < T →
      ∃ θ : ℝ, V ((t : ℂ) + (θ : ℂ) * Complex.I) = 0 := by
    intro t hdt htT
    set r := Real.exp t with hr
    have hdr : d ≤ r := by rw [hr, ← Real.exp_log hd]; exact Real.exp_le_exp.2 hdt
    have hrρ : r < ρ := by rw [hr, ← Real.exp_log hρ]; exact Real.exp_lt_exp.2 htT
    obtain ⟨k₁, hk₁K, hk₁⟩ := hKd
    obtain ⟨k₂, hk₂K, hk₂⟩ := hKρ
    have hpc : IsPreconnected ((fun x => ‖x - w‖) '' K) :=
      hK.isPreconnected.image _ (continuous_id.sub continuous_const).norm.continuousOn
    have hmemr : r ∈ (fun x => ‖x - w‖) '' K := by
      refine hpc.Icc_subset ⟨k₁, hk₁K, rfl⟩ ⟨k₂, hk₂K, rfl⟩ ⟨?_, ?_⟩
      · have : ‖k₁ - w‖ ≤ d := by simpa [dist_eq_norm] using hk₁
        linarith
      · have : ρ ≤ ‖k₂ - w‖ := by simpa [dist_eq_norm] using hk₂
        linarith
    obtain ⟨k, hkK, hkr⟩ := hmemr
    refine ⟨Complex.arg (k - w), ?_⟩
    have hexp : Complex.exp ((t : ℂ) + (Complex.arg (k - w) : ℂ) * Complex.I) = k - w := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, ← hr, ← hkr]
      exact Complex.norm_mul_exp_arg_mul_I (k - w)
    have hkVc : k ∉ Vc := fun hk => hKD.ne_of_mem hkK (hVcD hk) rfl
    simp only [hV, hv, hexp, add_sub_cancel, indicator_of_notMem hkVc]
    exact hφ0 0 hε.le
  -- Carleman
  have hderiv := circleEnergyDerivStmt_holds V T hVC2
  have hcarl := carlemanIneqStmt_holds V T hVC2 hper (fun ζ _ => (hV01 ζ).1) hVsub
  have hIbd : ∀ t, t < T → 0 ≤ lpI V t ∧ lpI V t ≤ 2 * π := by
    intro t ht
    have hpi : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
    refine ⟨intervalIntegral.integral_nonneg hpi fun θ _ => sq_nonneg _, ?_⟩
    have hc2 : Continuous fun θ : ℝ => V ((t : ℂ) + (θ : ℂ) * Complex.I) ^ 2 :=
      (hlineV t ht).pow 2
    have := intervalIntegral.integral_mono_on (μ := volume) hpi (hc2.intervalIntegrable _ _)
      (intervalIntegrable_const (c := (1 : ℝ))) fun θ _ => by
        have := hV01 ((t : ℂ) + (θ : ℂ) * Complex.I)
        nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    unfold lpI; linarith
  have hODE := carlemanODEStmt_holds (lpI V) (lpI1 V) (lpI2 V) T (2 * π) (Real.log d)
    (fun t ht => (hderiv t ht).1) (fun t ht => (hderiv t ht).2) hIbd
    (fun t ht => (hcarl t ht).1) (fun t hdt ht => (hcarl t ht).2 (hzero t hdt ht))
  have hdT : Real.log d < T := by rw [hT]; exact Real.log_lt_log hd (by linarith)
  have hb1 : Real.log d ≤ Real.log (ρ / 2) := Real.log_le_log hd hdρ
  have hb2 : Real.log (ρ / 2) < T := by rw [hT]; exact Real.log_lt_log (by positivity) (by linarith)
  have hmain := hODE.2 (Real.log (ρ / 2)) hb1 hb2
  have hexp : Real.exp (Real.log d - Real.log (ρ / 2)) = 2 * (d / ρ) := by
    rw [Real.exp_sub, Real.exp_log hd, Real.exp_log (by positivity)]; field_simp
  rw [hexp] at hmain
  have hIa : lpI V (Real.log d) ≤ 2 * π * (8 * (d / ρ)) := by
    have := (hIbd _ hb2).2
    have hdρ0 : 0 ≤ d / ρ := by positivity
    nlinarith
  -- the value at the centre
  have hvw : v w = φ (h w) := by simp only [hv, indicator_of_mem hwVc]
  have hvc : ContinuousAt v w := by
    have hhc : ContinuousAt h w := (hharm w hwVc).1.continuousAt
    have : v =ᶠ[𝓝 w] fun x => φ (h x) := by
      filter_upwards [hVco.mem_nhds hwVc] with x hx
      simp only [hv, indicator_of_mem hx]
    exact (continuousAt_congr this).2 (hφd.continuous.continuousAt.comp hhc)
  have hcentre : v w ≤ Real.sqrt (8 * (d / ρ)) := by
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨r, hr, hrv⟩ := Metric.continuousAt_iff.1 hvc η hη
    set t := min (Real.log d) (Real.log r) - 1 with ht
    have htd : t < Real.log d := by rw [ht]; linarith [min_le_left (Real.log d) (Real.log r)]
    have htr : t < Real.log r := by rw [ht]; linarith [min_le_right (Real.log d) (Real.log r)]
    have htT : t < T := htd.trans hdT
    have hclose : ∀ θ : ℝ, v w - η < V ((t : ℂ) + (θ : ℂ) * Complex.I) := by
      intro θ
      have hdist : dist (w + Complex.exp ((t : ℂ) + (θ : ℂ) * Complex.I)) w < r := by
        rw [dist_eq_norm, add_sub_cancel_left, Complex.norm_exp]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero]
        rw [← Real.exp_log hr]; exact Real.exp_lt_exp.2 htr
      have := hrv hdist
      rw [Real.dist_eq] at this
      simp only [hV]
      linarith [abs_lt.1 this]
    by_cases hpos : v w - η ≤ 0
    · linarith [Real.sqrt_nonneg (8 * (d / ρ))]
    push Not at hpos
    have hpi : (-π : ℝ) ≤ π := by linarith [Real.pi_pos]
    have hlow : 2 * π * (v w - η) ^ 2 ≤ lpI V t := by
      have hc2 : Continuous fun θ : ℝ => V ((t : ℂ) + (θ : ℂ) * Complex.I) ^ 2 :=
        (hlineV t htT).pow 2
      have := intervalIntegral.integral_mono_on (μ := volume) hpi (intervalIntegrable_const
        (c := (v w - η) ^ 2)) (hc2.intervalIntegrable _ _) fun θ _ => by
          have h1 := hclose θ
          nlinarith
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      unfold lpI; linarith
    have hmono : lpI V t ≤ lpI V (Real.log d) :=
      hODE.1 (show t ∈ Iio T from htT) (show Real.log d ∈ Iio T from hdT) htd.le
    have hsq : (v w - η) ^ 2 ≤ 8 * (d / ρ) := by
      have := hlow.trans (hmono.trans hIa)
      nlinarith [Real.pi_pos]
    have := Real.le_sqrt_of_sq_le hsq
    linarith
  have := hφge (h w)
  rw [hvw] at hcentre
  linarith

/-- Beurling's estimate for a harmonic function which is at most `1`, of any sign. -/
theorem beurling_le {D K : Set ℂ} {w : ℂ} {d ρ : ℝ} {h : ℂ → ℝ} (hD : IsOpen D) (hwD : w ∈ D) (hd : 0 < d)
    (hdρ : d ≤ ρ) (hK : IsConnected K) (hKD : Disjoint K D) (hKd : (K ∩ closedBall w d).Nonempty)
    (hKρ : (K \ ball w ρ).Nonempty) (hharm : InnerProductSpace.HarmonicOnNhd h D) (hbnd : ∀ x ∈ D, h x ≤ 1)
    (hdecay : ∀ x₀ ∈ frontier D ∩ ball w ρ, ∀ ε : ℝ, 0 < ε → ∀ᶠ x in 𝓝[D] x₀, h x ≤ ε) :
    h w ≤ 3 * (d / ρ) ^ (1 / 2 : ℝ) := by
  have hρ : 0 < ρ := hd.trans_le hdρ
  have hx0 : 0 ≤ d / ρ := by positivity
  have hx1 : d / ρ ≤ 1 := (div_le_one hρ).2 hdρ
  have hVD : connectedComponentIn (D ∩ ball w ρ) w ⊆ D :=
    (connectedComponentIn_subset _ _).trans inter_subset_left
  rw [← Real.sqrt_eq_rpow]
  by_cases hsmall : ρ / 2 < d
  · have h1 : d / ρ ≤ Real.sqrt (d / ρ) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.self_le_rpow_of_le_one hx0 hx1 (by norm_num)
    have h2 : 1 / 2 < d / ρ := by rw [lt_div_iff₀ hρ]; linarith
    linarith [hbnd w hwD]
  push Not at hsmall
  have hsq8 : Real.sqrt (8 * (d / ρ)) ≤ 3 * Real.sqrt (d / ρ) := by
    rw [Real.sqrt_mul (by norm_num)]
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  refine le_of_forall_pos_le_add fun η hη => ?_
  have := beurling_core hD hwD hd hsmall hK hKD hKd hKρ (hharm.mono hVD) (fun x hx => hbnd x (hVD hx))
    (fun x₀ hx₀ ε hε => by
      obtain ⟨δ, hδ, h'⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 (hdecay x₀ hx₀ ε hε))
      exact ⟨δ, hδ, fun x hx hxd => h' hxd (hVD hx)⟩) (ε := η / 2) (by positivity)
  linarith

/-- A boundary point of `Ω` nearest to `p`, on an unbounded continuum outside `Ω`. -/
theorem exists_near_continuum {Ω : Set ℂ} {φ : ℂ → ℂ} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (hφ : DifferentiableOn ℂ φ Ω) (hb : BijOn φ Ω H) {p : ℂ} (hp : p ∈ Ω) :
    ∃ y : ℂ, ∃ K : Set ℂ, IsConnected K ∧ y ∈ K ∧ Disjoint K Ω ∧ ¬ Bornology.IsBounded K ∧
      dist p y = infDist p Ωᶜ ∧ 0 < infDist p Ωᶜ := by
  obtain ⟨y, hy, hyd⟩ := hΩ.isClosed_compl.exists_infDist_eq_dist hΩc p
  obtain ⟨K, hK, hyK, hKΩ, hKb⟩ := exists_unbounded_compl hΩ hφ hb hy
  refine ⟨y, K, hK, hyK, hKΩ, hKb, hyd.symm, ?_⟩
  exact (hΩ.isClosed_compl.notMem_iff_infDist_pos hΩc).1 (not_not.2 hp)

theorem beurling_near {Ω E : Set ℂ} {G : ℂ → ℝ} {φ : ℂ → ℂ} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (hφ : DifferentiableOn ℂ φ Ω) (hb : BijOn φ Ω H) (hE : IsOpen E) (hEΩ : E ⊆ Ω) {p : ℂ} (hp : p ∈ E)
    (hG : InnerProductSpace.HarmonicOnNhd G E) (hG1 : ∀ x ∈ E, G x ≤ 1) {s S : ℝ} (hs : 0 < s) (hsS : s ≤ S)
    (hd : infDist p Ωᶜ ≤ s)
    (hbd : ∀ y ∈ closure E \ E, y ∈ ball p S → ∀ ε > 0, ∀ᶠ x in 𝓝[E] y, G x ≤ ε) :
    G p ≤ 3 * (s / S) ^ (1 / 2 : ℝ) := by
  obtain ⟨y, K, hK, hyK, hKΩ, hKb, hyd, hd0⟩ := exists_near_continuum hΩ hΩc hφ hb (hEΩ hp)
  have hS : 0 < S := hs.trans_le hsS
  have hfar : (K \ ball p S).Nonempty := by
    refine nonempty_of_not_subset fun h => hKb ?_
    exact isBounded_ball.subset (diff_eq_empty.1 (not_nonempty_iff_eq_empty.1 fun hn => by
      obtain ⟨x, hx⟩ := hn; exact hx.2 (h hx.1)))
  refine (beurling_le hE hp hd0 (hd.trans hsS) hK (hKΩ.mono_right hEΩ)
    ⟨y, hyK, by rw [mem_closedBall, dist_comm, hyd]⟩ hfar hG hG1 ?_).trans ?_
  · intro x₀ hx₀ ε hε
    rw [hE.frontier_eq] at hx₀
    exact hbd x₀ hx₀.1 hx₀.2 ε hε
  · gcongr

/-- A harmonic function composed with a holomorphic map is harmonic. -/
theorem harmonicAt_comp_holo {G : ℂ → ℝ} {f : ℂ → ℂ} {u : ℂ} (hf : AnalyticAt ℂ f u)
    (hG : InnerProductSpace.HarmonicAt G (f u)) : InnerProductSpace.HarmonicAt (fun v => G (f v)) u := by
  have hev : ∀ᶠ x in 𝓝 (f u), InnerProductSpace.HarmonicAt G x :=
    (InnerProductSpace.isOpen_setOf_harmonicAt G).mem_nhds hG
  obtain ⟨r, hr, hrs⟩ := Metric.eventually_nhds_iff_ball.1 hev
  obtain ⟨F, hFa, hFeq⟩ :=
    (show InnerProductSpace.HarmonicOnNhd G (ball (f u) r) from hrs).exists_analyticOnNhd_ball_re_eq
  have h1 : InnerProductSpace.HarmonicAt (fun v => (F (f v)).re) u :=
    ((hFa (f u) (mem_ball_self hr)).comp hf).harmonicAt_re
  refine (InnerProductSpace.harmonicAt_congr_nhds ?_).1 h1
  filter_upwards [hf.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds (mem_ball_self hr))] with v hv
  exact hFeq hv

theorem beurling_far {Ω E : Set ℂ} {G : ℂ → ℝ} {φ : ℂ → ℂ} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty)
    (hφ : DifferentiableOn ℂ φ Ω) (hb : BijOn φ Ω H) (hE : IsOpen E) (hEΩ : E ⊆ Ω) {p q : ℂ} (hp : p ∈ Ω)
    (hq : q ∈ E) (hG : InnerProductSpace.HarmonicOnNhd G E) (hG1 : ∀ x ∈ E, G x ≤ 1) {s : ℝ} (hs : 0 < s)
    (hd : infDist p Ωᶜ ≤ s) (hfar : 2 * s ≤ ‖q - p‖)
    (hbd : ∀ y ∈ closure E \ E, s < ‖y - p‖ → ∀ ε > 0, ∀ᶠ x in 𝓝[E] y, G x ≤ ε)
    (hinf : ∀ ε > 0, ∀ᶠ x in cocompact ℂ ⊓ 𝓟 E, G x ≤ ε) :
    G q ≤ 5 * (s / ‖q - p‖) ^ (1 / 2 : ℝ) := by
  obtain ⟨y, K, hK, hyK, hKΩ, hKb, hyd, hd0⟩ := exists_near_continuum hΩ hΩc hφ hb hp
  set R := ‖q - p‖ with hR
  have hR0 : 0 < R := by linarith
  have hqp : q - p ≠ 0 := norm_pos_iff.1 hR0
  have hpK : ∀ k ∈ K, k - p ≠ 0 := fun k hk h => hKΩ.ne_of_mem hk hp (sub_eq_zero.1 h)
  set ι : ℂ → ℂ := fun z => (z - p)⁻¹ with hι
  set m : ℂ → ℂ := fun u => p + u⁻¹ with hm
  have hmι : ∀ u, u ≠ 0 → ι (m u) = u := fun u _ => by simp [hι, hm]
  have hιm : ∀ z, m (ι z) = z := fun z => by simp [hι, hm]
  set K' := ι '' K ∪ {0} with hK'
  set D' : Set ℂ := {u | u ≠ 0 ∧ m u ∈ E ∧ s < ‖u⁻¹‖} with hD'
  have hmc : ∀ u : ℂ, u ≠ 0 → ContinuousAt m u := fun u hu => continuousAt_const.add (continuousAt_inv₀ hu)
  have hD'o : IsOpen D' := by
    refine isOpen_iff_mem_nhds.2 fun u ⟨hu0, huE, hus⟩ => ?_
    filter_upwards [isOpen_ne.mem_nhds hu0, (hmc u hu0).preimage_mem_nhds (hE.mem_nhds huE),
      (continuousAt_inv₀ hu0).norm.eventually (lt_mem_nhds hus)] with v h1 h2 h3
    exact ⟨h1, h2, h3⟩
  set w := ι q with hw
  have hwn : ‖w‖ = R⁻¹ := by simp [hw, hι, hR]
  have hw0 : w ≠ 0 := inv_ne_zero hqp
  have hwD : w ∈ D' := by
    refine ⟨hw0, by rw [hιm]; exact hq, ?_⟩
    rw [norm_inv, hwn, inv_inv]; linarith
  -- the continuum
  have h0cl : (0 : ℂ) ∈ closure (ι '' K) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨k, hk, hkn⟩ : ∃ k ∈ K, ‖p‖ + ε⁻¹ < ‖k‖ := by
      by_contra h
      push Not at h
      exact hKb ((isBounded_closedBall (x := (0 : ℂ)) (r := ‖p‖ + ε⁻¹)).subset fun k hk =>
        mem_closedBall_zero_iff.2 (h k hk))
    refine ⟨ι k, mem_image_of_mem _ hk, ?_⟩
    have h1 : ε⁻¹ < ‖k - p‖ := by linarith [norm_sub_norm_le k p]
    rw [dist_zero_left, hι, norm_inv]
    exact inv_lt_of_inv_lt₀ hε h1
  have hK'c : IsConnected K' := by
    have hιc : ContinuousOn ι K := (continuousOn_id.sub continuousOn_const).inv₀ hpK
    exact (hK.image ι hιc).subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 h0cl))
  have hK'D : Disjoint K' D' := by
    refine disjoint_left.2 fun u hu ⟨hu0, huE, _⟩ => ?_
    rcases hu with ⟨k, hk, rfl⟩ | hu
    · rw [hιm] at huE
      exact hKΩ.ne_of_mem hk (hEΩ huE) rfl
    · exact hu0 hu
  set d := R⁻¹ with hd'
  set ρ := s⁻¹ - R⁻¹ with hρ
  have hdρ : d ≤ ρ := by
    have h1 : R⁻¹ ≤ (2 * s)⁻¹ := inv_anti₀ (by linarith) hfar
    rw [mul_inv] at h1
    rw [hd', hρ]; linarith
  have hKd : (K' ∩ closedBall w d).Nonempty :=
    ⟨0, Or.inr rfl, by rw [mem_closedBall, dist_zero_left, hwn]⟩
  have hKρ : (K' \ ball w ρ).Nonempty := by
    refine ⟨ι y, Or.inl (mem_image_of_mem _ hyK), fun h => ?_⟩
    have hys : ‖y - p‖ ≤ s := by rw [← dist_eq_norm, dist_comm, hyd]; exact hd
    have h1 : s⁻¹ ≤ ‖ι y‖ := by
      rw [hι, norm_inv]
      exact inv_anti₀ (norm_pos_iff.2 (hpK y hyK)) hys
    have h2 := norm_sub_norm_le (ι y) w
    rw [mem_ball, dist_eq_norm] at h
    rw [hwn] at h2
    linarith
  have hharm : InnerProductSpace.HarmonicOnNhd (fun u => G (m u)) D' := fun u ⟨hu0, huE, _⟩ =>
    harmonicAt_comp_holo (analyticAt_const.add (analyticAt_inv hu0)) (hG _ huE)
  have key := beurling_le (h := fun u => G (m u)) hD'o hwD (inv_pos.2 hR0) hdρ hK'c hK'D hKd hKρ hharm
    (fun u hu => hG1 _ hu.2.1) (by
      intro x₀ hx₀ ε hε
      rw [hD'o.frontier_eq] at hx₀
      obtain ⟨⟨hcl, hnD⟩, hball⟩ := hx₀
      have hmE : Tendsto m (𝓝[D'] x₀) (𝓟 E) :=
        tendsto_principal.2 (eventually_mem_nhdsWithin.mono fun u hu => hu.2.1)
      by_cases h0 : x₀ = 0
      · subst h0
        have h1 : Tendsto m (𝓝[D'] 0) (cocompact ℂ) := by
          rw [← Metric.cobounded_eq_cocompact]
          have h2 : Tendsto (fun u : ℂ => u⁻¹) (𝓝[≠] 0) (Bornology.cobounded ℂ) := tendsto_inv₀_nhdsNE_zero
          have h3 : Tendsto (fun z : ℂ => p + z) (Bornology.cobounded ℂ) (Bornology.cobounded ℂ) := by
            rw [← tendsto_norm_atTop_iff_cobounded]
            refine tendsto_atTop_mono (fun z => ?_)
              (tendsto_atTop_add_const_right _ (-‖p‖) tendsto_norm_cobounded_atTop)
            have := norm_sub_norm_le z (-p)
            rw [norm_neg, sub_neg_eq_add, add_comm z] at this
            linarith
          exact (h3.comp h2).mono_left (nhdsWithin_mono _ fun u hu => hu.1)
        exact (tendsto_inf.2 ⟨h1, hmE⟩).eventually (hinf ε hε)
      · have hmt : Tendsto m (𝓝[D'] x₀) (𝓝[E] (m x₀)) :=
          tendsto_inf.2 ⟨(hmc x₀ h0).tendsto.mono_left nhdsWithin_le_nhds, hmE⟩
        have hs' : s < ‖x₀⁻¹‖ := by
          rw [mem_ball, dist_eq_norm] at hball
          have h1 := norm_sub_norm_le x₀ w
          rw [hwn] at h1
          have h2 : ‖x₀‖ < s⁻¹ := by linarith
          rw [norm_inv]
          exact lt_inv_of_lt_inv₀ (norm_pos_iff.2 h0) h2
        have hne : (𝓝[D'] x₀).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
        have hmcl : m x₀ ∈ closure E :=
          isClosed_closure.mem_of_tendsto ((hmc x₀ h0).tendsto.mono_left (nhdsWithin_le_nhds (s := D')))
            (by filter_upwards [self_mem_nhdsWithin] with u hu using subset_closure hu.2.1)
        have hmn : m x₀ ∉ E := fun h => hnD ⟨h0, h, hs'⟩
        have hmp : s < ‖m x₀ - p‖ := by simpa [hm] using hs'
        exact hmt.eventually (hbd _ ⟨hmcl, hmn⟩ hmp ε hε))
  have hqv : G (m w) = G q := by rw [hw, hιm]
  rw [hqv] at key
  refine key.trans ?_
  have hsR : s < R := by linarith
  have hratio : d / ρ ≤ 2 * (s / R) := by
    have e : d / ρ = s / (R - s) := by
      have : R - s ≠ 0 := by linarith
      rw [hd', hρ]; field_simp
    rw [e, show 2 * (s / R) = s / (R / 2) by ring]
    exact div_le_div_of_nonneg_left hs.le (by linarith) (by linarith)
  have h0 : 0 ≤ d / ρ := div_nonneg (inv_nonneg.2 hR0.le) ((inv_nonneg.2 hR0.le).trans hdρ)
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have h1 : Real.sqrt (d / ρ) ≤ Real.sqrt (2 * (s / R)) := Real.sqrt_le_sqrt hratio
  rw [Real.sqrt_mul zero_le_two] at h1
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg (s / R), mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg (s / R))]

end MoT.N23.C4Sine
