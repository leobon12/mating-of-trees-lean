import MoT.Num.N11_5C
import MoT.S11JD
import IGBlueprint.Curves

/-! # 11.5, locally uniform convergence of the charts in `ℍ` (left side)

`interior`: if the chords converge uniformly in the spherical distance and the boundary values of the charts on the negative ray
converge, then the charts converge locally uniformly in `ℍ` to the reference chart with the same value at `-1`. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Bornology Metric QuantumZipper QuantumZipper.CA QuantumZipper.CA.Uniformizer QuantumZipper.CA.Kernel
open MoT.S11J
open IGBlueprint (pt sdist)
open scoped ComplexConjugate

namespace MoT.Num

variable {η : ℝ → ℂ}

/-! ## Locally uniform convergence as joint convergence -/

theorem joint_of_loc {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (h : TendstoLocallyUniformlyOn F f atTop U)
    (hf : ContinuousOn f U) {x : ℂ} (hx : x ∈ U) : Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) := by
  have h1 := tendstoLocallyUniformlyOn_iff_forall_tendsto.1 h x hx
  rw [hU.nhdsWithin_eq hx, tendsto_uniformity_iff_dist_tendsto_zero] at h1
  have h2 : Tendsto (fun p : ℕ × ℂ => f p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (hf.continuousAt (hU.mem_nhds hx)).tendsto.comp tendsto_snd
  exact h2.congr_dist h1

theorem loc_of_joint {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h : ∀ x ∈ U, Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x))) : TendstoLocallyUniformlyOn F f atTop U := by
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun x hx => ?_
  rw [hU.nhdsWithin_eq hx, tendsto_uniformity_iff_dist_tendsto_zero]
  have h2 : Tendsto (fun p : ℕ × ℂ => f p.2) (atTop ×ˢ 𝓝 x) (𝓝 (f x)) :=
    (hf.continuousAt (hU.mem_nhds hx)).tendsto.comp tendsto_snd
  simpa using h2.dist (h x hx)

theorem joint_seq {F : ℕ → ℂ → ℂ} {z : ℕ → ℂ} {x y : ℂ} (h : Tendsto (fun p : ℕ × ℂ => F p.1 p.2) (atTop ×ˢ 𝓝 x) (𝓝 y))
    (hz : Tendsto z atTop (𝓝 x)) : Tendsto (fun n => F n (z n)) atTop (𝓝 y) :=
  h.comp (tendsto_id.prodMk hz)

/-! ## The spherical distance in the Cayley chart -/

theorem norm_cayley_sub_le {z w : ℂ} (hz : z ∈ Hbar) (hw : w ∈ Hbar) : ‖cayley z - cayley w‖ ≤ sdist (pt z) (pt w) := by
  set gz := Real.sqrt (1 + ‖z‖ ^ 2) with hgz
  set gw := Real.sqrt (1 + ‖w‖ ^ 2) with hgw
  have hpos : ∀ v : ℂ, 0 < Real.sqrt (1 + ‖v‖ ^ 2) := fun v => Real.sqrt_pos.2 (by positivity)
  have hle : ∀ v ∈ Hbar, Real.sqrt (1 + ‖v‖ ^ 2) ≤ ‖v + Complex.I‖ := fun v hv => by
    refine Real.sqrt_le_iff.2 ⟨norm_nonneg _, ?_⟩
    have hv' : 0 ≤ v.im := hv
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im, add_zero]
    nlinarith
  have hzI := add_I_ne_zero_of_mem_Hbar hz
  have hwI := add_I_ne_zero_of_mem_Hbar hw
  have e : cayley z - cayley w = 2 * Complex.I * (z - w) / ((z + Complex.I) * (w + Complex.I)) := by
    unfold cayley; rw [div_sub_div _ _ hzI hwI]; ring_nf
  have hn : ‖cayley z - cayley w‖ = 2 * ‖z - w‖ / (‖z + Complex.I‖ * ‖w + Complex.I‖) := by
    rw [e, norm_div, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
  set q := ‖z - w‖ / (gz * gw) with hq
  show _ ≤ 2 * Real.arcsin q
  have h1 : ‖cayley z - cayley w‖ ≤ 2 * q := by
    rw [hn, hq, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (hpos z) (hpos w)) ?_) two_pos.le
    exact mul_le_mul (hle z hz) (hle w hw) (hpos w).le (norm_nonneg _)
  have hq0 : 0 ≤ q := div_nonneg (norm_nonneg _) (mul_pos (hpos z) (hpos w)).le
  rcases le_total q 1 with h | h
  · have h2 := Real.sin_le (Real.arcsin_nonneg.2 hq0)
    rw [Real.sin_arcsin (by linarith) h] at h2
    linarith
  · rw [Real.arcsin_of_one_le h]
    have hb : ∀ v ∈ Hbar, ‖cayley v‖ ≤ 1 := fun v hv => by
      simpa using (bijOn_cayley_Hbar.mapsTo hv).1
    have := norm_sub_le (cayley z) (cayley w)
    linarith [hb z hz, hb w hw, Real.two_le_pi]

/-- Points which are spherically close to a sequence with a finite limit have the same limit. -/
theorem tendsto_of_sdist {a b : ℕ → ℂ} {c : ℂ} (ha : ∀ n, a n ∈ Hbar) (hb : ∀ n, b n ∈ Hbar) (hc : c ∈ Hbar)
    (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ‖cayley (a n) - cayley (b n)‖ < ε) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  have hcont : ∀ v ∈ Hbar, ContinuousAt cayley v := fun v hv => by
    unfold cayley
    exact (continuousAt_id.sub continuousAt_const).div (continuousAt_id.add continuousAt_const)
      (add_I_ne_zero_of_mem_Hbar hv)
  have h1 : Tendsto (fun n => cayley (b n)) atTop (𝓝 (cayley c)) := (hcont c hc).tendsto.comp hbc
  have h2 : Tendsto (fun n => cayley (a n)) atTop (𝓝 (cayley c)) := by
    refine h1.congr_dist (Metric.tendsto_nhds.2 fun ε hε => (h ε hε).mono fun n hn => ?_)
    rw [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg, dist_comm, dist_eq_norm]
    exact hn
  have hne : cayley c ≠ 1 := (bijOn_cayley_Hbar.mapsTo hc).2
  have h3 : ContinuousAt cayleyInv (cayley c) :=
    continuousOn_cayleyInv.continuousAt (isOpen_ne.mem_nhds hne)
  have h4 := h3.tendsto.comp h2
  rw [cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar hc)] at h4
  exact h4.congr fun n => cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar (ha n))

/-! ## The square root chart of the cut plane -/

def kap (w : ℂ) : ℂ := ((-w) ^ (2⁻¹ : ℂ) - 1) / ((-w) ^ (2⁻¹ : ℂ) + 1)

def kinv (v : ℂ) : ℂ := -(((1 + v) / (1 - v)) ^ 2)

def cutU : Set ℂ := {z | z.im ≠ 0 ∨ z.re < 0}

theorem neg_mem_slit {w : ℂ} (hw : w ∈ cutU) : -w ∈ Complex.slitPlane := by
  rcases hw with h | h
  · exact Or.inr (by simpa using h)
  · exact Or.inl (by simpa using h)

theorem isOpen_cutU : IsOpen cutU :=
  (isOpen_ne_fun Complex.continuous_im continuous_const).union (isOpen_lt Complex.continuous_re continuous_const)

theorem isPreconnected_cutU : IsPreconnected cutU := by
  have e : cutU = (fun z : ℂ => -z) '' Complex.slitPlane := by
    ext w
    refine ⟨fun h => ⟨-w, neg_mem_slit h, neg_neg w⟩, ?_⟩
    rintro ⟨z, hz, rfl⟩
    rcases hz with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl (by simpa using h)
  rw [e]
  exact (Complex.starConvex_one_slitPlane.isPathConnected Complex.one_mem_slitPlane).isConnected.isPreconnected.image _
    continuous_neg.continuousOn

theorem sqrt_re_pos {z : ℂ} (hz : z ∈ Complex.slitPlane) : 0 < (z ^ (2⁻¹ : ℂ)).re := by
  have h0 := Complex.slitPlane_ne_zero hz
  rw [Complex.cpow_def_of_ne_zero h0, Complex.exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  have e : (Complex.log z * 2⁻¹).im = z.arg / 2 := by
    rw [← div_eq_mul_inv, Complex.div_ofNat_im, Complex.log_im]
  rw [e]
  have h1 := Complex.neg_pi_lt_arg z
  have h2 : z.arg < Real.pi := lt_of_le_of_ne (Complex.arg_le_pi z) (Complex.slitPlane_arg_ne_pi hz)
  constructor <;> linarith

theorem norm_kap_lt {w : ℂ} (hw : w ∈ cutU) : ‖kap w‖ < 1 := by
  have h := sqrt_re_pos (neg_mem_slit hw)
  unfold kap
  set s := (-w) ^ (2⁻¹ : ℂ)
  have h1 : s + 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp at this; linarith
  rw [norm_div, div_lt_one (norm_pos_iff.2 h1)]
  refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, sub_zero, add_zero]
  nlinarith

theorem kinv_kap {w : ℂ} (hw : w ∈ cutU) : kinv (kap w) = w := by
  have h := sqrt_re_pos (neg_mem_slit hw)
  have hs : ((-w) ^ (2⁻¹ : ℂ)) ^ 2 = -w := by
    have := Complex.cpow_nat_inv_pow (-w) (n := 2) two_ne_zero
    simpa using this
  unfold kinv kap
  set s := (-w) ^ (2⁻¹ : ℂ)
  have h1 : s + 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp at this; linarith
  have e : (1 + (s - 1) / (s + 1)) / (1 - (s - 1) / (s + 1)) = s := by
    have a : 1 + (s - 1) / (s + 1) = 2 * s / (s + 1) := by field_simp; ring
    have b : 1 - (s - 1) / (s + 1) = 2 / (s + 1) := by field_simp; ring
    rw [a, b, div_div_div_cancel_right₀ h1]; field_simp
  rw [e, hs, neg_neg]

theorem differentiableOn_kap : DifferentiableOn ℂ kap cutU := fun w hw => by
  have h := sqrt_re_pos (neg_mem_slit hw)
  have h1 : (-w) ^ (2⁻¹ : ℂ) + 1 ≠ 0 := fun e => by
    have := congrArg Complex.re e
    simp at this; linarith
  have hs : DifferentiableAt ℂ (fun w : ℂ => (-w) ^ (2⁻¹ : ℂ)) w :=
    (differentiableAt_id.neg).cpow_const (neg_mem_slit hw)
  exact ((hs.sub_const 1).div (hs.add_const 1) h1).differentiableWithinAt

theorem differentiableOn_kinv : DifferentiableOn ℂ kinv (ball (0 : ℂ) 1) := fun v hv => by
  have h1 : 1 - v ≠ 0 := sub_ne_zero.2 fun e => by
    rw [← e] at hv; simp at hv
  unfold kinv
  exact ((((differentiableAt_const _).add differentiableAt_id).div ((differentiableAt_const _).sub differentiableAt_id) h1).pow 2).neg.differentiableWithinAt

/-- A holomorphic function into the closed disc with one value inside takes all its values inside. -/
theorem norm_lt_of_one {h : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hUc : IsPreconnected U) (hd : DifferentiableOn ℂ h U)
    (hle : ∀ z ∈ U, ‖h z‖ ≤ 1) {z0 : ℂ} (hz0 : z0 ∈ U) (h0 : ‖h z0‖ < 1) : ∀ z ∈ U, ‖h z‖ < 1 := fun z hz => by
  refine lt_of_le_of_ne (hle z hz) fun e => ?_
  have hm : IsMaxOn (norm ∘ h) U z := fun w hw => by
    show ‖h w‖ ≤ ‖h z‖
    rw [e]; exact hle w hw
  have := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hUc hU hd hz hm hz0
  rw [this] at h0
  simp only [Function.const_apply] at h0
  linarith

/-! ## The domains -/

theorem subset_left_of_preconnected {η : ℝ → ℂ} {V : Set ℂ} (hV : IsOpen V) (hVc : IsPreconnected V)
    (hsub : V ⊆ H \ η '' Ici (0 : ℝ)) {u : ℂ} (huV : u ∈ V) (hu : u ∈ leftComponent η) : V ⊆ leftComponent η := by
  intro v hv
  obtain ⟨-, x, hx, p, hp⟩ := hu
  refine ⟨hsub hv, x, hx, ?_⟩
  have hpc : IsPathConnected V := (IsOpen.isConnected_iff_isPathConnected hV).1 ⟨⟨u, huV⟩, hVc⟩
  have hj := hpc.joinedIn v hv u huV
  refine ⟨hj.somePath.trans p, fun t ht => ?_⟩
  rw [Path.trans_apply]
  split_ifs with h
  · exact hsub (hj.somePath_mem _)
  · refine hp _ fun e => ht ?_
    have := congrArg Subtype.val e
    simp only [Set.Icc.coe_one] at this
    exact Subtype.ext (show (t : ℝ) = 1 by linarith)

/-- A compact set of `ℍ` off the limit chord is off the chords of large index. -/
theorem eventually_avoid (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} (hbar : ∀ n t, 0 ≤ t → ηn n t ∈ Hbar)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    {C : Set ℂ} (hC : IsCompact C) (hCH : C ⊆ H) (hCd : Disjoint C (η '' Ici 0)) :
    ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → ηn n t ∉ C := by
  have hηbar : ∀ t : ℝ, 0 ≤ t → η t ∈ Hbar := fun t ht => by
    rcases ht.lt_or_eq with h | h
    · exact H_subset_Hbar (hη.2.2.2.1 t h)
    · rw [← h, hη.1]; show (0 : ℝ) ≤ (0 : ℂ).im; simp
  by_contra hcon
  obtain ⟨θ, hθ, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have h' : ∀ k, ∃ t : ℝ, 0 ≤ t ∧ ηn (θ k) t ∈ C := fun k => by
    have := h k
    push Not at this
    exact this
  choose t ht htC using h'
  obtain ⟨c, hcC, ψ, hψ, hlim⟩ := hC.tendsto_subseq htC
  have h2 : Tendsto (fun k => η (t (ψ k))) atTop (𝓝 c) := by
    refine tendsto_of_sdist (fun k => hηbar _ (ht _)) (fun k => hbar _ _ (ht _)) (H_subset_Hbar (hCH hcC)) (fun ε hε => ?_) hlim
    refine ((hθ.comp hψ).tendsto_atTop.eventually (hconv ε hε)).mono fun k hk => ?_
    rw [norm_sub_rev]
    exact lt_of_le_of_lt (norm_cayley_sub_le (hbar _ _ (ht _)) (hηbar _ (ht _))) (hk _ (ht _))
  have h3 : c ∈ η '' Ici 0 :=
    (isClosed_chordSet hη).mem_of_tendsto h2 (Eventually.of_forall fun k => ⟨_, ht _, rfl⟩)
  exact Set.disjoint_left.1 hCd hcC h3

/-! ## The convergence -/

theorem interior_sub (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} (hbar : ∀ n t, 0 ≤ t → ηn n t ∈ Hbar)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    {F : ℕ → ℂ → ℂ} {D : ℕ → Set ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) H) (hb : ∀ n, BijOn (F n) H (D n))
    (hD : ∀ n, D n = leftComponent (ηn n) ∨ D n = H \ ηn n '' Ici 0)
    {gn : ℕ → ℝ → ℝ} (hray : ∀ n, ∀ x : ℝ, x < 0 → Tendsto (F n) (𝓝[H] (x : ℂ)) (𝓝 (gn n x : ℂ)))
    (hgn : ∀ n, ∀ x : ℝ, x < 0 → gn n x < 0) {g : ℝ → ℝ} (hgm : StrictMonoOn g (Iio 0)) (hgi : g '' Iio 0 = Iio 0)
    (hlim : ∀ x : ℝ, x < 0 → Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) (hgp : g (-1) = -p) {Φ : ℂ → ℂ} (hΦ : Chart (leftComponent η) (-1) (-p) Φ) :
    ∃ θ : ℕ → ℕ, StrictMono θ ∧ TendstoLocallyUniformlyOn (fun k => F (θ k)) Φ atTop H ∧
      ∀ x : ℝ, x < 0 → Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (g x : ℂ)) := by
  have hDH : ∀ n, D n ⊆ H \ ηn n '' Ici 0 := fun n => by
    rcases hD n with h | h <;> rw [h]
    exact fun z hz => hz.1
  have hgneg : ∀ x : ℝ, x < 0 → g x < 0 := fun x hx => by
    have h : g x ∈ g '' Iio 0 := ⟨x, hx, rfl⟩
    rwa [hgi] at h
  -- reflection across the negative ray
  have hglue : ∀ n, ∃ ψ : ℂ → ℂ, EqOn ψ (F n) H ∧ DifferentiableOn ℂ ψ cutU ∧ InjOn ψ cutU ∧
      (∀ z ∈ cutU, ψ (conj z) = conj (ψ z)) ∧ ∀ x : ℝ, x < 0 → ψ x = (gn n x : ℂ) := fun n => by
    obtain ⟨ψ, h1, h2, h3, h4, -, -, -⟩ := exists_glue (U := 0) (hd n) (hb n).injOn
      (fun z hz => (hDH n ((hb n).mapsTo hz)).1) fun x hx => by
        have h : Tendsto (fun z => (F n z).im) (𝓝[H] (x : ℂ)) (𝓝 ((gn n x : ℂ)).im) :=
          (Complex.continuous_im.tendsto _).comp (hray n x hx)
        rwa [Complex.ofReal_im] at h
    refine ⟨ψ, h1, h2, h3, h4, fun x hx => ?_⟩
    have := neBot_real x
    have hxU : (x : ℂ) ∈ cutU := Or.inr (by simpa using hx)
    have h5 : Tendsto ψ (𝓝[H] (x : ℂ)) (𝓝 (ψ x)) :=
      (h2.continuousOn.continuousAt (isOpen_cutU.mem_nhds hxU)).tendsto.mono_left nhdsWithin_le_nhds
    exact tendsto_nhds_unique h5 ((hray n x hx).congr' (eventuallyEq_nhdsWithin_of_eqOn h1.symm))
  choose ψ hψF hψd hψi hψc hψr using hglue
  have hHU : H ⊆ cutU := fun z hz => Or.inl (ne_of_gt hz)
  have hmaps : ∀ n, MapsTo (ψ n) cutU cutU := fun n z hz => by
    have hH : ∀ w ∈ H, ψ n w ∈ H := fun w hw => by
      rw [hψF n hw]; exact (hDH n ((hb n).mapsTo hw)).1
    rcases lt_trichotomy z.im 0 with h | h | h
    · have hc : conj z ∈ H := show 0 < (conj z).im by rw [Complex.conj_im]; linarith
      have h1 := hH _ hc
      rw [hψc n z hz] at h1
      have h2 : 0 < -(ψ n z).im := by simpa [H, Complex.conj_im] using h1
      exact Or.inl (by linarith : (ψ n z).im < 0).ne
    · have hzr : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [h])
      have hre : z.re < 0 := hz.resolve_left (not_not.2 h)
      rw [hzr, hψr n _ hre]
      exact Or.inr (by simpa using hgn n _ hre)
    · exact Or.inl (ne_of_gt (hH z h))
  -- Montel
  obtain ⟨θ, h, hθ, hhd, hhlim⟩ := QuantumZipper.CA.montel (F := fun n z => kap (ψ n z)) isOpen_cutU
    (fun n => differentiableOn_kap.comp (hψd n) (hmaps n))
    (fun K hK _ => ⟨1, fun n z hz => (norm_kap_lt (hmaps n (hK hz))).le⟩)
  have h1U : ((-1 : ℝ) : ℂ) ∈ cutU := Or.inr (by simp)
  have hreal : ∀ x : ℝ, x < 0 → Tendsto (fun k => kap (ψ (θ k) x)) atTop (𝓝 (kap (g x : ℂ))) := fun x hx => by
    have hgU : (g x : ℂ) ∈ cutU := Or.inr (by simpa using hgneg x hx)
    have h1 : Tendsto (fun k => ((gn (θ k) x : ℝ) : ℂ)) atTop (𝓝 (g x : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp ((hlim x hx).comp hθ.tendsto_atTop)
    refine ((differentiableOn_kap.continuousOn.continuousAt (isOpen_cutU.mem_nhds hgU)).tendsto.comp h1).congr fun k => ?_
    rw [hψr _ x hx]; rfl
  have hhx : ∀ x : ℝ, x < 0 → h x = kap (g x) := fun x hx =>
    tendsto_nhds_unique (hhlim.tendsto_at (show (x : ℂ) ∈ cutU from Or.inr (by simpa using hx))) (hreal x hx)
  have hle : ∀ z ∈ cutU, ‖h z‖ ≤ 1 := fun z hz =>
    le_of_tendsto (hhlim.tendsto_at hz).norm (Eventually.of_forall fun k => (norm_kap_lt (hmaps _ hz)).le)
  have hlt : ∀ z ∈ cutU, ‖h z‖ < 1 := by
    refine norm_lt_of_one isOpen_cutU isPreconnected_cutU hhd hle h1U ?_
    rw [hhx _ (by norm_num)]
    exact norm_kap_lt (Or.inr (by simpa using hgneg (-1) (by norm_num)))
  set Ψ : ℂ → ℂ := fun z => kinv (h z) with hΨ
  have hΨd : DifferentiableOn ℂ Ψ cutU :=
    differentiableOn_kinv.comp hhd fun z hz => mem_ball_zero_iff.2 (hlt z hz)
  have hψlim : TendstoLocallyUniformlyOn (fun k => ψ (θ k)) Ψ atTop cutU := by
    refine loc_of_joint isOpen_cutU hΨd.continuousOn fun x hx => ?_
    have h1 := joint_of_loc isOpen_cutU hhlim hhd.continuousOn hx
    have h2 := (differentiableOn_kinv.continuousOn.continuousAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hlt x hx)))).tendsto.comp h1
    refine h2.congr' ?_
    have : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 x, p.2 ∈ cutU := tendsto_snd.eventually (isOpen_cutU.mem_nhds hx)
    exact this.mono fun q hq => kinv_kap (hmaps _ hq)
  have hΨx : ∀ x : ℝ, x < 0 → Ψ x = (g x : ℂ) := fun x hx => by
    show kinv (h x) = _
    rw [hhx x hx, kinv_kap (Or.inr (by simpa using hgneg x hx))]
  have hnc : ¬ ∃ c, EqOn Ψ (fun _ => c) cutU := by
    rintro ⟨c, hc⟩
    have h1 := hc h1U
    have h2 := hc (show ((-2 : ℝ) : ℂ) ∈ cutU from Or.inr (by simp))
    rw [hΨx _ (by norm_num)] at h1
    rw [hΨx _ (by norm_num)] at h2
    have : g (-2) = g (-1) := by exact_mod_cast h2.trans h1.symm
    exact (hgm (by norm_num : (-2 : ℝ) ∈ Iio 0) (by norm_num : (-1 : ℝ) ∈ Iio 0) (by norm_num)).ne this
  have hΨi : InjOn Ψ cutU :=
    hurwitz_injOn isOpen_cutU isPreconnected_cutU (fun k => hψd (θ k)) (fun k => hψi (θ k)) hψlim hnc
  have hHc : IsPreconnected H := (convex_halfSpace_im_gt 0).isPreconnected
  have hncH : ∀ c : ℂ, ¬ EqOn Ψ (fun _ => c) H := fun c hc => by
    have h1 : Complex.I ∈ H := show 0 < Complex.I.im by simp
    have h2 : 2 * Complex.I ∈ H := show 0 < (2 * Complex.I).im by simp
    have := hΨi (hHU h1) (hHU h2) (by rw [hc h1, hc h2])
    have := congrArg Complex.im this
    simp at this
  -- the limit on `ℍ`
  have hjoint : ∀ x ∈ H, Tendsto (fun q : ℕ × ℂ => F (θ q.1) q.2) (atTop ×ˢ 𝓝 x) (𝓝 (Ψ x)) := fun x hx => by
    refine (joint_of_loc isOpen_cutU hψlim hΨd.continuousOn (hHU hx)).congr' ?_
    have : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 x, p.2 ∈ H := tendsto_snd.eventually (isOpen_H.mem_nhds hx)
    exact this.mono fun q hq => hψF _ hq
  have hΨdH : DifferentiableOn ℂ Ψ H := hΨd.mono hHU
  have hFlim : TendstoLocallyUniformlyOn (fun k => F (θ k)) Ψ atTop H := loc_of_joint isOpen_H hΨdH.continuousOn hjoint
  have hΨH : ∀ z ∈ H, Ψ z ∈ H := by
    have hopen : IsOpen (Ψ '' H) := by
      rcases (hΨdH.analyticOnNhd isOpen_H).is_constant_or_isOpen hHc with ⟨w, hw⟩ | ho
      · exact absurd (fun z hz => hw z hz) (hncH w)
      · exact ho H Subset.rfl isOpen_H
    have hsub : Ψ '' H ⊆ {z : ℂ | 0 ≤ z.im} := by
      rintro _ ⟨z, hz, rfl⟩
      have h1 : Tendsto (fun k => (F (θ k) z).im) atTop (𝓝 (Ψ z).im) :=
        (Complex.continuous_im.tendsto _).comp (hFlim.tendsto_at hz)
      exact ge_of_tendsto h1 (Eventually.of_forall fun k => le_of_lt (hDH _ ((hb _).mapsTo hz)).1)
    intro z hz
    have := interior_maximal hsub hopen ⟨z, hz, rfl⟩
    rwa [Complex.interior_setOf_le_im] at this
  -- the limit misses the chord
  have hcn : ∀ t : ℝ, 0 ≤ t → η t ∈ Hbar → Tendsto (fun k => ηn (θ k) t) atTop (𝓝 (η t)) := fun t ht htb => by
    refine tendsto_of_sdist (fun k => hbar _ _ ht) (fun _ => htb) htb (fun ε hε => ?_) tendsto_const_nhds
    refine (hθ.tendsto_atTop.eventually (hconv ε hε)).mono fun k hk => ?_
    exact lt_of_le_of_lt (norm_cayley_sub_le (hbar _ _ ht) htb) (hk t ht)
  have hmiss : ∀ z ∈ H, Ψ z ∈ H \ η '' Ici 0 := fun z0 hz0 => by
    refine ⟨hΨH z0 hz0, ?_⟩
    rintro ⟨t, ht, htz⟩
    have htH : η t ∈ H := htz ▸ hΨH z0 hz0
    have hsub : TendstoLocallyUniformlyOn (fun k z => F (θ k) z - ηn (θ k) t) (fun z => Ψ z - η t) atTop H := by
      refine loc_of_joint isOpen_H (hΨdH.continuousOn.sub continuousOn_const) fun x hx => ?_
      exact (hjoint x hx).sub ((hcn t ht (H_subset_Hbar htH)).comp tendsto_fst)
    have hnc' : ¬ ∃ c, EqOn (fun z => Ψ z - η t) (fun _ => c) H := by
      rintro ⟨c, hc⟩
      exact hncH (c + η t) fun z hz => by
        have := hc hz
        simp only at this ⊢
        rw [← this]; ring
    have h0 : Ψ z0 - η t = 0 := by rw [htz, sub_self]
    obtain ⟨k, z, hz, -, hzk⟩ := (hurwitz_eventually_exists_zero isOpen_H hHc (fun k => (hd (θ k)).sub_const _) hsub hnc'
      hz0 h0 one_pos).exists
    have h1 := (hDH _ ((hb (θ k)).mapsTo hz)).2
    exact h1 ⟨t, ht, (sub_eq_zero.1 hzk).symm⟩
  -- the limit is in the left component
  have hΨD : ∀ z ∈ H, Ψ z ∈ leftComponent η := by
    have hx : (-p : ℝ) < 0 := neg_lt_zero.2 hp
    obtain ⟨δ, hδ, hδc⟩ := exists_nhd_mem_cc hη hx
    have hΨ1 : Ψ ((-1 : ℝ) : ℂ) = ((-p : ℝ) : ℂ) := by rw [hΨx _ (by norm_num), hgp]
    have := neBot_real (-1)
    have h1 : Tendsto Ψ (𝓝[H] ((-1 : ℝ) : ℂ)) (𝓝 ((-p : ℝ) : ℂ)) := by
      rw [← hΨ1]
      exact (hΨd.continuousOn.continuousAt (isOpen_cutU.mem_nhds h1U)).tendsto.mono_left nhdsWithin_le_nhds
    obtain ⟨z1, hz1δ, hz1⟩ := ((h1.eventually (ball_mem_nhds _ hδ)).and self_mem_nhdsWithin).exists
    have h2 : Ψ z1 ∈ connectedComponentIn (slitH η) (zStar η) := hδc _ (hΨH z1 hz1) hz1δ
    have h3 : IsPreconnected (Ψ '' H) := hHc.image _ hΨdH.continuousOn
    have h4 : Ψ '' H ⊆ connectedComponentIn (slitH η) (Ψ z1) :=
      h3.subset_connectedComponentIn ⟨z1, hz1, rfl⟩ (by rintro _ ⟨z, hz, rfl⟩; exact hmiss z hz)
    intro z hz
    rw [leftComponent_eq hη, connectedComponentIn_eq h2]
    exact h4 ⟨z, hz, rfl⟩
  -- onto
  have hsurj : SurjOn Ψ H (leftComponent η) := by
    intro w hw
    have hI : Complex.I ∈ H := show 0 < Complex.I.im by simp
    set zs := Ψ Complex.I with hzs
    obtain ⟨a, ha, haw⟩ := hΦ.bij.surjOn hw
    obtain ⟨c, hc, hcz⟩ := hΦ.bij.surjOn (hΨD _ hI)
    set S := segment ℝ a c with hS
    have hSH : S ⊆ H := (convex_halfSpace_im_gt 0).segment_subset ha hc
    set K := Φ '' S with hK
    have hKc : IsCompact K := by
      have : IsCompact S := by
        rw [hS, segment_eq_image ℝ a c]
        exact isCompact_Icc.image (by fun_prop)
      exact this.image_of_continuousOn (hΦ.diff.continuousOn.mono hSH)
    have hKp : IsPreconnected K := (convex_segment a c).isPreconnected.image _ (hΦ.diff.continuousOn.mono hSH)
    have hKD : K ⊆ leftComponent η := by
      rintro _ ⟨s, hs, rfl⟩; exact hΦ.bij.mapsTo (hSH hs)
    obtain ⟨δ, hδ, hδD⟩ := hKc.exists_cthickening_subset_open (isOpen_leftComponent hη) hKD
    set V := thickening δ K with hV
    have hwK : w ∈ K := ⟨a, left_mem_segment ℝ a c, haw⟩
    have hzsK : zs ∈ K := ⟨c, right_mem_segment ℝ a c, hcz⟩
    have hVo : IsOpen V := isOpen_thickening
    have hVp : IsPreconnected V := by
      have e : thickening δ K = (fun q : ℂ × ℂ => q.1 + q.2) '' (K ×ˢ ball (0 : ℂ) δ) := by
        ext v
        rw [mem_thickening_iff]
        constructor
        · rintro ⟨z, hz, h⟩
          refine ⟨(z, v - z), ⟨hz, ?_⟩, add_sub_cancel z v⟩
          rwa [mem_ball_zero_iff, ← dist_eq_norm]
        · rintro ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩
          refine ⟨z, hz, ?_⟩
          rwa [dist_eq_norm, add_sub_cancel_left, ← mem_ball_zero_iff]
      rw [hV, e]
      exact (hKp.prod (convex_ball _ _).isPreconnected).image _ (by fun_prop)
    have hwV : w ∈ V := self_subset_thickening hδ K hwK
    have hzsV : zs ∈ V := self_subset_thickening hδ K hzsK
    have hVD : V ⊆ leftComponent η := (thickening_subset_cthickening δ K).trans hδD
    have hav := eventually_avoid hη hbar hconv (hKc.cthickening (r := δ)) (hδD.trans (leftComponent_subset_H η))
      (Set.disjoint_left.2 fun z hz => (hδD hz).1.2)
    have hFI : Tendsto (fun k => F (θ k) Complex.I) atTop (𝓝 zs) := hFlim.tendsto_at hI
    have hev : ∀ᶠ k in atTop, V ⊆ D (θ k) := by
      filter_upwards [hθ.tendsto_atTop.eventually hav, hFI.eventually (ball_mem_nhds zs hδ)] with k h1 h2
      have hVS : V ⊆ H \ ηn (θ k) '' Ici 0 := fun v hv => by
        refine ⟨leftComponent_subset_H η (hVD hv), ?_⟩
        rintro ⟨t, ht, rfl⟩
        exact h1 t ht (thickening_subset_cthickening δ K hv)
      rcases hD (θ k) with h | h
      · rw [h]
        have hu : F (θ k) Complex.I ∈ V := ball_subset_thickening hzsK δ h2
        exact subset_left_of_preconnected hVo hVp hVS hu (h ▸ (hb (θ k)).mapsTo hI)
      · rw [h]; exact hVS
    obtain ⟨N, hN⟩ := eventually_atTop.1 hev
    set G : ℕ → ℂ → ℂ := fun k => Function.invFunOn (F (θ (k + N))) H with hG
    have hGm : ∀ k, ∀ v ∈ V, G k v ∈ H ∧ F (θ (k + N)) (G k v) = v := fun k v hv => by
      have h : ∃ a ∈ H, F (θ (k + N)) a = v := (hb _).surjOn (hN _ (Nat.le_add_left N k) hv)
      exact ⟨Function.invFunOn_mem h, Function.invFunOn_eq h⟩
    have hGd : ∀ k, DifferentiableOn ℂ (G k) V := fun k v hv => by
      obtain ⟨z, hz, hzv⟩ := (hb (θ (k + N))).surjOn (hN _ (Nat.le_add_left N k) hv)
      rw [← hzv]
      exact (Koebe.hasDerivAt_invFunOn_of_injOn isOpen_H (hd _) (hb _).injOn hz).differentiableAt.differentiableWithinAt
    have hcG : ∀ k, MapsTo (G k) V H := fun k v hv => (hGm k v hv).1
    obtain ⟨σ, m, hσ, hmd, hmlim⟩ := QuantumZipper.CA.montel (F := fun k v => cayley (G k v)) hVo
      (fun k => (differentiableOn_cayley_Hbar.mono H_subset_Hbar).comp (hGd k) (hcG k))
      (fun L hL _ => ⟨1, fun k v hv => (mem_ball_zero_iff.1 (cayley_mem_ball (hcG k (hL hv)))).le⟩)
    have hmle : ∀ v ∈ V, ‖m v‖ ≤ 1 := fun v hv =>
      le_of_tendsto (hmlim.tendsto_at hv).norm
        (Eventually.of_forall fun k => (mem_ball_zero_iff.1 (cayley_mem_ball (hcG _ hv))).le)
    have hσN : Tendsto (fun k => σ k + N) atTop atTop := (tendsto_add_atTop_nat N).comp hσ.tendsto_atTop
    have hm0 : m zs = 0 := by
      have h1 : Tendsto (fun k => F (θ (σ k + N)) Complex.I) atTop (𝓝 zs) := hFI.comp hσN
      have h2 := joint_seq (F := fun k v => cayley (G (σ k) v)) (joint_of_loc hVo hmlim hmd.continuousOn hzsV) h1
      have h3 : ∀ k, cayley (G (σ k) (F (θ (σ k + N)) Complex.I)) = 0 := fun k => by
        have : G (σ k) (F (θ (σ k + N)) Complex.I) = Complex.I := (hb _).injOn.leftInvOn_invFunOn hI
        rw [this]; simp [cayley]
      exact tendsto_nhds_unique h2 (by simp only [h3]; exact tendsto_const_nhds)
    have hmlt : ‖m w‖ < 1 := norm_lt_of_one hVo hVp hmd hmle hzsV (by rw [hm0]; simp) w hwV
    set j := cayleyInv (m w) with hj
    have hjH : j ∈ H := cayleyInv_mem_H (mem_ball_zero_iff.2 hmlt)
    have hGj : Tendsto (fun k => G (σ k) w) atTop (𝓝 j) := by
      have h1 : m w ≠ 1 := fun e => by rw [e] at hmlt; simp at hmlt
      have h2 := (continuousOn_cayleyInv.continuousAt (isOpen_ne.mem_nhds h1)).tendsto.comp (hmlim.tendsto_at hwV)
      exact h2.congr fun k => cayleyInv_cayley (add_I_ne_zero_of_mem_Hbar (H_subset_Hbar (hcG _ hwV)))
    have hlast : Tendsto (fun k => F (θ (σ k + N)) (G (σ k) w)) atTop (𝓝 (Ψ j)) := by
      have h1 := (hjoint j hjH).comp ((hσN.comp tendsto_fst).prodMk (tendsto_snd (f := atTop) (g := 𝓝 j)))
      exact joint_seq (F := fun k z => F (θ (σ k + N)) z) h1 hGj
    refine ⟨j, hjH, tendsto_nhds_unique hlast ?_⟩
    have : ∀ k, F (θ (σ k + N)) (G (σ k) w) = w := fun k => (hGm _ w hwV).2
    simp only [this]; exact tendsto_const_nhds
  -- uniqueness
  have hΨb : BijOn Ψ H (leftComponent η) := ⟨hΨD, hΨi.mono hHU, hsurj⟩
  have huniq : EqOn Ψ Φ H := uniq hη hp hΦ hΨdH hΨb hgm hgi hgp fun x hx => by
    rw [← hΨx x hx]
    exact (hΨd.continuousOn.continuousAt (isOpen_cutU.mem_nhds (Or.inr (by simpa using hx)))).tendsto.mono_left
      nhdsWithin_le_nhds
  refine ⟨θ, hθ, hFlim.congr_right huniq, fun x hx => ?_⟩
  rw [← hΨx x hx]
  exact ((hΨd.continuousOn.continuousAt (isOpen_cutU.mem_nhds (Or.inr (by simpa using hx)))).tendsto.mono_left
    nhdsWithin_le_nhds).congr' (eventuallyEq_nhdsWithin_of_eqOn huniq)

/-- **Locally uniform convergence in `ℍ`.** -/
theorem interior (hη : IsSimpleChord η) {ηn : ℕ → ℝ → ℂ} (hbar : ∀ n t, 0 ≤ t → ηn n t ∈ Hbar)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ t : ℝ, 0 ≤ t → sdist (pt (ηn n t)) (pt (η t)) < ε)
    {F : ℕ → ℂ → ℂ} {D : ℕ → Set ℂ} (hd : ∀ n, DifferentiableOn ℂ (F n) H) (hb : ∀ n, BijOn (F n) H (D n))
    (hD : ∀ n, D n = leftComponent (ηn n) ∨ D n = H \ ηn n '' Ici 0)
    {gn : ℕ → ℝ → ℝ} (hray : ∀ n, ∀ x : ℝ, x < 0 → Tendsto (F n) (𝓝[H] (x : ℂ)) (𝓝 (gn n x : ℂ)))
    (hgn : ∀ n, ∀ x : ℝ, x < 0 → gn n x < 0) {g : ℝ → ℝ} (hgm : StrictMonoOn g (Iio 0)) (hgi : g '' Iio 0 = Iio 0)
    (hlim : ∀ x : ℝ, x < 0 → Tendsto (fun n => gn n x) atTop (𝓝 (g x)))
    {p : ℝ} (hp : 0 < p) (hgp : g (-1) = -p) {Φ : ℂ → ℂ} (hΦ : Chart (leftComponent η) (-1) (-p) Φ) :
    TendstoLocallyUniformlyOn F Φ atTop H ∧ ∀ x : ℝ, x < 0 → Tendsto Φ (𝓝[H] (x : ℂ)) (𝓝 (g x : ℂ)) := by
  refine ⟨?_, (interior_sub hη hbar hconv hd hb hD hray hgn hgm hgi hlim hp hgp hΦ).choose_spec.2.2⟩
  refine (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_H).2 fun K hK hKc => ?_
  refine Metric.tendstoUniformlyOn_iff.2 fun ε hε => ?_
  by_contra hcon
  obtain ⟨ns, hns, h⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  have ht := hns.tendsto_atTop
  obtain ⟨θ, -, hθ, -⟩ := interior_sub hη (ηn := fun k => ηn (ns k)) (F := fun k => F (ns k)) (D := fun k => D (ns k))
    (gn := fun k => gn (ns k)) (fun n => hbar _) (fun ε hε => ht.eventually (hconv ε hε)) (fun n => hd _) (fun n => hb _)
    (fun n => hD _) (fun n => hray _) (fun n => hgn _) hgm hgi (fun x hx => (hlim x hx).comp ht) hp hgp hΦ
  have h1 := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_H).1 hθ K hK hKc
  obtain ⟨k, hk⟩ := (Metric.tendstoUniformlyOn_iff.1 h1 ε hε).exists
  exact h (θ k) hk

end MoT.Num
