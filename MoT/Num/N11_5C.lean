import MoT.S11JC
import QuantumZipper.Proofs.Thm18.G1Z2ReflChord
import QuantumZipper.Proofs.Complex.BasicsAutomorphisms

/-! # 11.5, the reference chart of the left side and its uniqueness

`exists_ref`: there is a chart of the left side with any prescribed value `-p` at `-1`. `uniq`: a conformal map of `ℍ` onto the
left side with increasing homeomorphic boundary values on the negative ray is the chart with the same value at `-1`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA QuantumZipper.CA.Uniformizer QuantumZipper.CA.Kernel
open MoT.S11J

namespace MoT.Num

variable {η : ℝ → ℂ}

theorem mul_bij {k : ℝ} (hk : 0 < k) : BijOn (fun z : ℂ => (k : ℂ) * z) H H := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have hm : ∀ {c : ℝ}, 0 < c → ∀ z ∈ H, (c : ℂ) * z ∈ H := fun {c} hc z hz => by
    show 0 < ((c : ℂ) * z).im
    rw [Complex.im_ofReal_mul]; exact mul_pos hc hz
  refine ⟨hm hk, fun z _ w _ h => mul_left_cancel₀ hk' h, fun w hw => ⟨((k⁻¹ : ℝ) : ℂ) * w, hm (inv_pos.2 hk) w hw, ?_⟩⟩
  show (k : ℂ) * (((k⁻¹ : ℝ) : ℂ) * w) = w
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one, one_mul]

theorem tendsto_mul_H {k : ℝ} (hk : 0 < k) (z : ℂ) : Tendsto (fun w : ℂ => (k : ℂ) * w) (𝓝[H] z) (𝓝[H] ((k : ℂ) * z)) :=
  (continuous_const.mul continuous_id).continuousWithinAt.tendsto_nhdsWithin (mul_bij hk).mapsTo

theorem tendsto_mul_cobounded {k : ℝ} (hk : 0 < k) :
    Tendsto (fun w : ℂ => (k : ℂ) * w) (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ ⊓ 𝓟 H) := by
  refine tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩
  · rw [← tendsto_norm_atTop_iff_cobounded]
    have : Tendsto (fun w : ℂ => k * ‖w‖) (cobounded ℂ ⊓ 𝓟 H) atTop :=
      (tendsto_norm_cobounded_atTop.mono_left inf_le_left).const_mul_atTop hk
    refine this.congr fun w => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
  · exact eventually_inf_principal.2 (Eventually.of_forall fun w hw => (mul_bij hk).mapsTo hw)

theorem tendsto_cayleyInv_one : Tendsto cayleyInv (𝓝[≠] 1) (cobounded ℂ) := by
  rw [← tendsto_norm_atTop_iff_cobounded]
  have h1 : Tendsto (fun w : ℂ => ‖Complex.I * (1 + w)‖) (𝓝[≠] 1) (𝓝 2) := by
    have : Continuous fun w : ℂ => ‖Complex.I * (1 + w)‖ := by fun_prop
    have h := this.tendsto 1
    have e : ‖Complex.I * (1 + 1)‖ = 2 := by norm_num
    rw [e] at h
    exact h.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun w : ℂ => ‖1 - w‖) (𝓝[≠] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun w : ℂ => ‖1 - w‖ := by fun_prop
      have h := this.tendsto 1
      simp only [sub_self, norm_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact norm_pos_iff.2 (sub_ne_zero.2 (Ne.symm hw))
  refine (h1.pos_mul_atTop two_pos h2.inv_tendsto_nhdsGT_zero).congr fun w => ?_
  show ‖Complex.I * (1 + w)‖ * ‖1 - w‖⁻¹ = ‖cayleyInv w‖
  rw [cayleyInv, norm_div, div_eq_mul_inv]

/-- **The reference chart.** -/
theorem exists_ref (hη : IsSimpleChord η) {p : ℝ} (hp : 0 < p) : ∃ F : ℂ → ℂ, Chart (leftComponent η) (-1) (-p) F := by
  obtain ⟨φ₀, hφ₀⟩ := exists_normalizedUniformizer_leftComponent hη
  obtain ⟨a, -, ⟨hbij, hd, h0, hinf⟩, h1⟩ := Thm18Asm.G1Z2.exists_scale_leftUniformizer hη hφ₀
  set φ : ℂ → ℂ := fun z => (a : ℂ) * φ₀ z with hφdef
  set D := leftComponent η with hD
  have hDo : IsOpen D := isOpen_leftComponent hη
  set ψ := Function.invFunOn φ D with hψ
  have hψb : BijOn ψ H D := BijOn.symm hbij.invOn_invFunOn.symm hbij
  have hψd : DifferentiableOn ℂ ψ H := fun v hv => by
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hv
    exact (Koebe.hasDerivAt_invFunOn_of_injOn hDo hd hbij.injOn hz).differentiableAt.differentiableWithinAt
  have hinv : LeftInvOn ψ φ D := hbij.invOn_invFunOn.1
  have hDH : D ⊆ H := leftComponent_subset_H η
  -- `ψ → ∞`
  have hψinf : Tendsto ψ (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ) := by
    have h := carHyp_cayley_comp hη hψb hψd
    obtain ⟨Φ, -, -, -, wInf, -, hInf⟩ := Car.continuousOn_extension h (ulc_thetaCurve hη)
    have hw : wInf = 1 := by
      have := neBot_cobounded_inf_leftComponent hη
      have hφH : Tendsto φ (cobounded ℂ ⊓ 𝓟 D) (cobounded ℂ ⊓ 𝓟 H) :=
        tendsto_inf.2 ⟨tendsto_norm_atTop_iff_cobounded.1 hinf,
          tendsto_principal.2 (eventually_inf_principal.2 (Eventually.of_forall fun z hz => hbij.mapsTo hz))⟩
      have h2 : Tendsto cayley (cobounded ℂ ⊓ 𝓟 D) (𝓝 wInf) := by
        refine (hInf.comp hφH).congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
        show cayley (ψ (φ z)) = cayley z
        rw [hinv hz]
      exact tendsto_nhds_unique h2 (tendsto_cayley_cobounded.mono_left inf_le_left)
    rw [hw] at hInf
    have hne : ∀ z ∈ H, cayley (ψ z) ≠ 1 := fun z hz => ne_one_of_mem_unitBall (h.bdd (h.bij.mapsTo hz))
    have h3 : Tendsto (fun z => cayley (ψ z)) (cobounded ℂ ⊓ 𝓟 H) (𝓝[≠] 1) :=
      tendsto_nhdsWithin_iff.2 ⟨hInf, eventually_inf_principal.2 (Eventually.of_forall hne)⟩
    refine (tendsto_cayleyInv_one.comp h3).congr' (eventually_inf_principal.2 (Eventually.of_forall fun z hz => ?_))
    exact cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar (H_subset_Hbar (hDH (hψb.mapsTo hz))))
  obtain ⟨G, hGψ, hGc, -, -⟩ := ext_exists hη hψd hψb hψinf
  have hlim : ∀ x : ℝ, Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (G x)) := fun x =>
    Car.tendsto_nhdsWithin_H_of_extension hGψ hGc (Car.ofReal_mem_Hbar x)
  have hback : ∀ x y : ℝ, (x : ℂ) ∈ closure D → Tendsto φ (𝓝[D] (x : ℂ)) (𝓝 (y : ℂ)) → G y = x := fun x y hx hxy => by
    have := mem_closure_iff_nhdsWithin_neBot.1 hx
    have h2 : Tendsto φ (𝓝[D] (x : ℂ)) (𝓝[H] (y : ℂ)) :=
      tendsto_nhdsWithin_iff.2 ⟨hxy, eventually_nhdsWithin_of_forall fun z hz => hbij.mapsTo hz⟩
    have h3 : Tendsto (fun z : ℂ => z) (𝓝[D] (x : ℂ)) (𝓝 (G y)) :=
      ((hlim y).comp h2).congr' (eventually_nhdsWithin_of_forall fun z hz => hinv hz)
    exact tendsto_nhds_unique h3 (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hG0 : G 0 = 0 := by
    have := hback 0 0 (by simpa using zero_mem_closure_leftComponent hη) (by simpa using h0)
    simpa using this
  have hG1 : G (-1) = -1 := by
    have := hback (-1) (-1) (ofReal_mem_closure_leftComponent hη (by norm_num)) (by simpa using h1)
    simpa using this
  have hψ1 : Chart D (-1) (-1) ψ := by
    refine ⟨hψd, hψb, ?_, hψinf, ?_⟩
    · have := hlim 0; rwa [Complex.ofReal_zero, hG0] at this
    · have := hlim (-1); push_cast at this ⊢; rwa [hG1] at this
  obtain ⟨G', hG'ψ, hG'c, -, -, -, himg, -⟩ := corr_left hη one_pos hψ1
  have hmem : ((-p : ℝ) : ℂ) ∈ (fun x : ℝ => (x : ℂ)) '' Iio 0 := ⟨-p, by simpa using hp, rfl⟩
  rw [← himg] at hmem
  obtain ⟨x, hx, hxp⟩ := hmem
  have hk : 0 < -x := neg_pos.2 hx
  refine ⟨fun z => ψ (((-x : ℝ) : ℂ) * z), ?_, hψb.comp (mul_bij hk), ?_, hψinf.comp (tendsto_mul_cobounded hk), ?_⟩
  · exact hψd.comp ((differentiableOn_const _).mul differentiableOn_id) (mul_bij hk).mapsTo
  · have h := tendsto_mul_H hk 0
    rw [mul_zero] at h
    exact hψ1.zero.comp h
  · have h := tendsto_mul_H hk (-1)
    have e : ((-x : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) = (x : ℂ) := by push_cast; ring
    have h' : Tendsto (fun w : ℂ => ((-x : ℝ) : ℂ) * w) (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝[H] (x : ℂ)) := by
      have e' : ((-1 : ℝ) : ℂ) = -1 := by push_cast; ring
      rw [e'] at e ⊢; rwa [e] at h
    have h2 := Car.tendsto_nhdsWithin_H_of_extension hG'ψ hG'c (Car.ofReal_mem_Hbar x)
    have e2 : G' x = ((-p : ℝ) : ℂ) := hxp
    rw [e2] at h2
    exact h2.comp h'

/-- The inverse of a chart is continuous up to the boundary. -/
theorem tendsto_invChart {F Φ : ℂ → ℂ} {D : Set ℂ} (hb : BijOn F H D) (hinf : Tendsto F (cobounded ℂ ⊓ 𝓟 H) (cobounded ℂ))
    (hΦF : EqOn Φ F H) (hΦc : ContinuousOn Φ Hbar) (hΦi : InjOn Φ Hbar) {s : ℂ} (hs : s ∈ Hbar) :
    Tendsto (Function.invFunOn F H) (𝓝[D] (Φ s)) (𝓝 s) := by
  refine tendsto_of_subseq_tendsto fun w hw => ?_
  obtain ⟨hwt, hwD⟩ := tendsto_nhdsWithin_iff.1 hw
  obtain ⟨N, hN⟩ := eventually_atTop.1 hwD
  set w' : ℕ → ℂ := fun n => w (n + N) with hw'
  set v : ℕ → ℂ := fun n => Function.invFunOn F H (w' n) with hv
  have hmem : ∀ n, v n ∈ H ∧ F (v n) = w' n := fun n =>
    have h : ∃ a ∈ H, F a = w' n := hb.surjOn (hN _ (Nat.le_add_left N n))
    ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
  have hwt' : Tendsto w' atTop (𝓝 (Φ s)) := hwt.comp (tendsto_add_atTop_nat N)
  have hfreq : ∃ M : ℝ, ∃ᶠ n in atTop, v n ∈ closedBall (0 : ℂ) M := by
    by_contra hcon
    push Not at hcon
    have h1 : Tendsto v atTop (cobounded ℂ ⊓ 𝓟 H) := by
      refine tendsto_inf.2 ⟨?_, tendsto_principal.2 (Eventually.of_forall fun n => (hmem n).1)⟩
      rw [← tendsto_norm_atTop_iff_cobounded, Filter.tendsto_atTop]
      intro M
      refine (hcon M).mono fun n hn => ?_
      rw [mem_closedBall_zero_iff, not_le] at hn
      exact hn.le
    have h2 : Tendsto w' atTop (cobounded ℂ) := (hinf.comp h1).congr fun n => (hmem n).2
    exact not_tendsto_nhds_of_tendsto_atTop (tendsto_norm_atTop_iff_cobounded.2 h2) _ hwt'.norm
  obtain ⟨M, hM⟩ := hfreq
  obtain ⟨a, -, θ, hθ, hlim⟩ := tendsto_subseq_of_frequently_bounded isBounded_closedBall hM
  have haH : a ∈ Hbar := by
    have : IsClosed Hbar := isClosed_le continuous_const Complex.continuous_im
    exact this.mem_of_tendsto hlim (Eventually.of_forall fun n => H_subset_Hbar (hmem _).1)
  have h3 : Tendsto (fun n => Φ (v (θ n))) atTop (𝓝 (Φ a)) :=
    (hΦc a haH).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hlim, Eventually.of_forall fun n => H_subset_Hbar (hmem _).1⟩)
  have h4 : Tendsto (fun n => Φ (v (θ n))) atTop (𝓝 (Φ s)) :=
    (hwt'.comp hθ.tendsto_atTop).congr fun n => by
      show w' (θ n) = Φ (v (θ n))
      rw [hΦF (hmem _).1, (hmem _).2]
  have has : a = s := hΦi haH hs (tendsto_nhds_unique h3 h4)
  refine ⟨fun n => θ n + N, ?_⟩
  have e : (fun n => Function.invFunOn F H (w (θ n + N))) = v ∘ θ := rfl
  rw [e, ← has]
  exact hlim

/-- **Uniqueness** from the boundary values on the negative ray. -/
theorem uniq (hη : IsSimpleChord η) {p : ℝ} (hp : 0 < p) {F : ℂ → ℂ} (hF : Chart (leftComponent η) (-1) (-p) F)
    {G : ℂ → ℂ} (hGd : DifferentiableOn ℂ G H) (hGb : BijOn G H (leftComponent η)) {g : ℝ → ℝ} (hgm : StrictMonoOn g (Iio 0))
    (hgi : g '' Iio 0 = Iio 0) (hg1 : g (-1) = -p) (hray : ∀ x : ℝ, x < 0 → Tendsto G (𝓝[H] (x : ℂ)) (𝓝 (g x : ℂ))) :
    EqOn G F H := by
  obtain ⟨Φ, hΦF, hΦc, hΦi, hΦ0, hΦ1, himg, -⟩ := corr_left hη hp hF
  have hxb : ∀ x : ℝ, (x : ℂ) ∈ Hbar := Car.ofReal_mem_Hbar
  -- `Φ` on the negative ray
  set f : ℝ → ℝ := fun x => (Φ x).re with hf
  have hreal : ∀ x : ℝ, x < 0 → Φ x = (f x : ℂ) ∧ f x < 0 := fun x hx => by
    have h : Φ x ∈ (fun x : ℝ => (x : ℂ)) '' Iio 0 := himg ▸ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h
    have e : f x = y := by simp [hf, ← hxy]
    exact ⟨by rw [e]; exact hxy.symm, e ▸ hy⟩
  have hfm : StrictMonoOn f (Iic 0) := by
    have hfc : Continuous f := Complex.continuous_re.comp (hΦc.comp_continuous Complex.continuous_ofReal hxb)
    have hfi : InjOn f (Iic 0) := by
      have hr : ∀ x ∈ Iic (0 : ℝ), Φ x = (f x : ℂ) := fun x hx => by
        rcases (mem_Iic.1 hx).lt_or_eq with h | h
        · exact (hreal x h).1
        · simp [hf, h, hΦ0]
      intro a ha b hb h
      have : Φ (a : ℂ) = Φ (b : ℂ) := by rw [hr a ha, hr b hb, h]
      exact_mod_cast hΦi (hxb a) (hxb b) this
    have h0 : f 0 = 0 := by simp [hf, hΦ0]
    have h01 : f (-1) ≤ f 0 := by rw [h0]; exact (hreal (-1) (by norm_num)).2.le
    intro x hx y hy hxy
    set l := min x (-1) with hl
    have hl1 : l ≤ -1 := min_le_right _ _
    have hl0 : l ≤ 0 := le_trans hl1 (by norm_num)
    have hsub : Icc l 0 ⊆ Iic 0 := fun t ht => ht.2
    rcases hfc.continuousOn.strictMonoOn_of_injOn_Icc' hl0 (hfi.mono hsub) with h | h
    · exact h ⟨min_le_left _ _, hx⟩ ⟨le_trans (min_le_left _ _) hxy.le, hy⟩ hxy
    · have := h (a := -1) ⟨hl1, by norm_num⟩ (b := 0) ⟨hl0, le_rfl⟩ (by norm_num)
      linarith
  -- the inverse of `Φ` there
  have hsurj : ∀ y : ℝ, y < 0 → ∃ x : ℝ, x < 0 ∧ f x = y := fun y hy => by
    have h : (y : ℂ) ∈ (fun x : ℝ => Φ x) '' Iio 0 := himg ▸ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hxy⟩ := h
    exact ⟨x, hx, by simp [hf, show Φ x = (y : ℂ) from hxy]⟩
  have hgneg : ∀ x : ℝ, x < 0 → g x < 0 := fun x hx => by
    have h : g x ∈ g '' Iio 0 := ⟨x, hx, rfl⟩
    rwa [hgi] at h
  choose! m hm0 hmf using fun x (hx : x < 0) => hsurj (g x) (hgneg x hx)
  have hmm : StrictMonoOn m (Iio 0) := fun a ha b hb hab => by
    have h := hgm ha hb hab
    rw [← hmf a ha, ← hmf b hb] at h
    exact (hfm.lt_iff_lt (hm0 a ha).le (hm0 b hb).le).1 h
  have hms : ∀ t : ℝ, t < 0 → ∃ x : ℝ, x < 0 ∧ m x = t := fun t ht => by
    have h : f t ∈ g '' Iio 0 := by rw [hgi]; exact (hreal t ht).2
    obtain ⟨x, hx, hxt⟩ := h
    refine ⟨x, hx, hfm.injOn (hm0 x hx).le ht.le ?_⟩
    rw [hmf x hx, hxt]
  -- the transition
  set M : ℂ → ℂ := fun z => Function.invFunOn F H (G z) with hM
  have hinvb : BijOn (Function.invFunOn F H) (leftComponent η) H := BijOn.symm hF.bij.invOn_invFunOn.symm hF.bij
  have hMb : BijOn M H H := hinvb.comp hGb
  have hMd : DifferentiableOn ℂ M H := by
    have h1 : DifferentiableOn ℂ (Function.invFunOn F H) (leftComponent η) := fun v hv => by
      obtain ⟨z, hz, rfl⟩ := hF.bij.surjOn hv
      exact (Koebe.hasDerivAt_invFunOn_of_injOn isOpen_H hF.diff hF.bij.injOn hz).differentiableAt.differentiableWithinAt
    exact h1.comp hGd hGb.mapsTo
  have hFM : ∀ z ∈ H, F (M z) = G z := fun z hz => Function.invFunOn_eq (hF.bij.surjOn (hGb.mapsTo hz))
  have hMlim : ∀ x : ℝ, x < 0 → Tendsto M (𝓝[H] (x : ℂ)) (𝓝 (m x : ℂ)) := fun x hx => by
    have h1 := tendsto_invChart hF.bij hF.infty hΦF hΦc hΦi (hxb (m x))
    have e : Φ (m x) = (g x : ℂ) := by rw [(hreal _ (hm0 x hx)).1, hmf x hx]
    rw [e] at h1
    exact h1.comp (tendsto_nhdsWithin_iff.2 ⟨hray x hx, eventually_nhdsWithin_of_forall fun z hz => hGb.mapsTo hz⟩)
  obtain ⟨a, b, c, d, hdet, hMeq⟩ := exists_realMobius_of_bijOn_H hMd hMb
  have hval : ∀ x : ℝ, x < 0 → c * x + d ≠ 0 → m x = (a * x + b) / (c * x + d) := fun x hx hne => by
    have := neBot_real x
    have hne' : (c : ℂ) * (x : ℂ) + d ≠ 0 := by exact_mod_cast hne
    have h1 : Tendsto (realMobius a b c d) (𝓝[H] (x : ℂ)) (𝓝 (realMobius a b c d x)) := by
      refine (ContinuousAt.tendsto ?_).mono_left nhdsWithin_le_nhds
      unfold realMobius
      exact (by fun_prop : ContinuousAt (fun z : ℂ => (a : ℂ) * z + b) x).div (by fun_prop) hne'
    have h2 := (hMlim x hx).congr' (eventuallyEq_nhdsWithin_of_eqOn hMeq)
    have h3 := tendsto_nhds_unique h2 h1
    have e : realMobius a b c d x = (((a * x + b) / (c * x + d) : ℝ) : ℂ) := by
      unfold realMobius; push_cast; ring
    rw [e] at h3
    exact_mod_cast h3
  have hc : c = 0 := by
    by_contra hc
    have hlin : Tendsto (fun x : ℝ => (a * x + b) / (c * x + d)) atBot (𝓝 (a / c)) := by
      have h1 : Tendsto (fun x : ℝ => (a + b * x⁻¹) / (c + d * x⁻¹)) atBot (𝓝 ((a + b * 0) / (c + d * 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atBot_zero)).div
          (tendsto_const_nhds.add (tendsto_const_nhds.mul tendsto_inv_atBot_zero)) (by simpa using hc)
      simp only [mul_zero, add_zero] at h1
      refine h1.congr' ((eventually_lt_atBot (0 : ℝ)).mono fun x hx => ?_)
      have hx0 : x ≠ 0 := hx.ne
      rw [← mul_div_mul_right (a + b * x⁻¹) (c + d * x⁻¹) hx0]
      congr 1 <;> field_simp
    have hne : ∀ᶠ x : ℝ in atBot, c * x + d ≠ 0 := by
      filter_upwards [eventually_lt_atBot (-|d / c| - 1)] with x hx h
      have e : x = -(d / c) := by field_simp; linarith
      have := le_abs_self (d / c)
      linarith
    have h1 : ∀ᶠ x : ℝ in atBot, a / c - 1 < m x ∧ x < 0 := by
      filter_upwards [hlin.eventually_const_lt (sub_one_lt (a / c)), hne, eventually_lt_atBot (0 : ℝ)] with x h1 h2 h3
      exact ⟨(hval x h3 h2).symm ▸ h1, h3⟩
    obtain ⟨x0, hx0⟩ := eventually_atBot.1 h1
    set t := min (a / c - 1) 0 - 1 with ht
    have ht0 : t < 0 := by have := min_le_right (a / c - 1) 0; linarith
    have htc : t < a / c - 1 := by have := min_le_left (a / c - 1) 0; linarith
    obtain ⟨x1, hx1, hmx1⟩ := hms t ht0
    have h2 := hx0 (min x0 (x1 - 1)) (min_le_left _ _)
    have h3 : min x0 (x1 - 1) < x1 := lt_of_le_of_lt (min_le_right _ _) (sub_one_lt x1)
    have h4 := hmm h2.2 hx1 h3
    linarith [h2.1]
  have hd : d ≠ 0 := fun h => by rw [hc, h] at hdet; simp at hdet
  have hα : 0 < a / d := by
    rw [hc, mul_zero, sub_zero] at hdet
    rcases lt_or_gt_of_ne hd with h | h
    · exact div_pos_of_neg_of_neg (neg_of_mul_pos_left hdet h.le) h
    · exact div_pos (pos_of_mul_pos_left hdet h.le) h
  have haff : ∀ x : ℝ, x < 0 → m x = a / d * x + b / d := fun x hx => by
    have h := hval x hx (by rw [hc, zero_mul, zero_add]; exact hd)
    rw [h, hc, zero_mul, zero_add]; ring
  have hβ : b / d = 0 := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (le_of_not_gt fun h => ?_)
    · set x := -(b / d) / (2 * (a / d)) with hx
      have hx0 : x < 0 := div_neg_of_neg_of_pos (neg_lt_zero.2 h) (by positivity)
      have h1 := hm0 x hx0
      have ha : a ≠ 0 := fun h0 => hα.ne' (by rw [h0, zero_div])
      have e : a / d * x = -(b / d) / 2 := by
        rw [hx]; field_simp
      rw [haff x hx0, e] at h1
      linarith
    · obtain ⟨x, hx, hmx⟩ := hms (b / d / 2) (by linarith)
      rw [haff x hx] at hmx
      have := mul_neg_of_pos_of_neg hα hx
      linarith
  have hα1 : a / d = 1 := by
    have h1 : m (-1) = -1 := by
      refine hfm.injOn (hm0 _ (by norm_num)).le (by norm_num : (-1 : ℝ) ∈ Iic 0) ?_
      rw [hmf _ (by norm_num), hg1]
      have : f (-1) = -p := by
        have e : ((-1 : ℝ) : ℂ) = -1 := by push_cast; ring
        simp only [hf, e, hΦ1, Complex.neg_re, Complex.ofReal_re]
      rw [this]
    rw [haff _ (by norm_num), hβ] at h1
    linarith
  intro z hz
  have e : M z = z := by
    rw [hMeq hz]
    unfold realMobius
    have hbd : b = 0 := by
      rcases div_eq_zero_iff.1 hβ with h | h
      · exact h
      · exact absurd h hd
    have had : a = d := by rwa [div_eq_one_iff_eq hd] at hα1
    have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
    rw [hc, hbd, had]
    simp [hd']
  rw [← hFM z hz, e]

end MoT.Num
