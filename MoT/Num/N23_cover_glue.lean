import MoT.Num.N23_cover_defs
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N17_2Chart

/-! # 23.6 (the rays), the covering: moving `PieceAt` along a change of clock

`MoT.N23.Cover.pieceAt_transfer`: the covering at one time of a curve passes to another curve which runs through the image of
its points under a conformal map, in the same order. It gives the covering of a translated curve and of a curve of which the
pieces are covered. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped Real Classical
open IGBlueprint IGBlueprint.Lib

namespace MoT.N23.Cover

open MoT.N23.Rays

/-- A function which increases strictly and is continuous on a segment is the restriction of an order isomorphism. -/
theorem exists_iso {g : ℝ → ℝ} {u v : ℝ} (huv : u ≤ v) (hm : StrictMonoOn g (Icc u v)) (hc : ContinuousOn g (Icc u v)) :
    ∃ G : ℝ ≃o ℝ, ∀ x ∈ Icc u v, G x = g x := by
  set cl : ℝ → ℝ := fun x => max u (min v x) with hcl
  have hmem : ∀ x, cl x ∈ Icc u v := fun x => ⟨le_max_left _ _, max_le huv (min_le_left _ _)⟩
  have hid : ∀ x ∈ Icc u v, cl x = x := fun x hx => by
    simp only [hcl]; rw [min_eq_right hx.2, max_eq_right hx.1]
  have hmono : Monotone cl := fun x y h => max_le_max le_rfl (min_le_min le_rfl h)
  have hrest : Monotone fun x => x - cl x := by
    intro x y h
    simp only [hcl]
    rcases le_total x u with h1 | h1 <;> rcases le_total x v with h2 | h2 <;> rcases le_total y u with h3 | h3 <;>
      rcases le_total y v with h4 | h4 <;> simp [max_def, min_def] <;> split_ifs <;> linarith
  set e : ℝ → ℝ := fun x => g (cl x) + (x - cl x) with he
  have hsm : StrictMono e := by
    intro x y hxy
    have h1 := hmono hxy.le
    have h2 : x - cl x ≤ y - cl y := hrest hxy.le
    rcases h1.lt_or_eq with h | h
    · have := hm (hmem x) (hmem y) h
      simp only [he]; linarith
    · simp only [he, h]; linarith
  have hcont : Continuous e := by
    have hcc : Continuous cl := continuous_const.max (continuous_const.min continuous_id)
    exact (hc.comp_continuous hcc hmem).add (continuous_id.sub hcc)
  have htop : Tendsto e atTop atTop := by
    have h : e =ᶠ[atTop] fun x => (g v - v) + x := by
      filter_upwards [eventually_ge_atTop v] with x hx
      have : cl x = v := by simp only [hcl]; rw [min_eq_left hx, max_eq_right huv]
      simp only [he, this]; ring
    exact (tendsto_atTop_add_const_left _ _ tendsto_id).congr' h.symm
  have hbot : Tendsto e atBot atBot := by
    have h : e =ᶠ[atBot] fun x => (g u - u) + x := by
      filter_upwards [eventually_le_atBot u] with x hx
      have : cl x = u := by
        simp only [hcl]; rw [min_eq_right (hx.trans huv), max_eq_left hx]
      simp only [he, this]; ring
    exact (tendsto_atBot_add_const_left _ _ tendsto_id).congr' h.symm
  refine ⟨hsm.orderIsoOfSurjective e (hcont.surjective htop hbot), fun x hx => ?_⟩
  show e x = g x
  simp only [he, hid x hx]; ring

/-- The covering at one time passes along an increasing change of clock composed with a conformal map. -/
theorem pieceAt_transfer {S : Set Curve} {A B : Curve} {F : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hF : DifferentiableOn ℂ F W) (hFi : InjOn F W) (hFd : ∀ z ∈ W, deriv F z ≠ 0) {g h : ℝ → ℝ} {x₀ d : ℝ} (hd : 0 < d)
    (hg : StrictMonoOn g (Icc (x₀ - d) (x₀ + d))) (hgc : ContinuousOn g (Icc (x₀ - d) (x₀ + d)))
    (hh : StrictMonoOn h (Icc (x₀ - d) (x₀ + d))) (hhc : ContinuousOn h (Icc (x₀ - d) (x₀ + d)))
    (hh₀ : h x₀ ∈ Ioo (0 : ℝ) 1)
    (heq : ∀ x ∈ Icc (x₀ - d) (x₀ + d), ∃ z ∈ W, B.run (g x) = pt z ∧ A.run (h x) = pt (F z))
    (hB : PieceAt S B (g x₀)) : PieceAt S A (h x₀) := by
  obtain ⟨C, a, b, σ, U, f, hCS, ha, has, hsb, hb, hσa, hσb, hU, hfd, hfi, hf0, hpi, hwin, hrun⟩ := hB
  have hnhds : Icc (x₀ - d) (x₀ + d) ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have h1 : ∀ᶠ x in 𝓝 x₀, g x ∈ Ioo a b := (hgc.continuousAt hnhds).preimage_mem_nhds (Ioo_mem_nhds has hsb)
  have h2 : ∀ᶠ x in 𝓝 x₀, h x ∈ Ioo (0 : ℝ) 1 := (hhc.continuousAt hnhds).preimage_mem_nhds (Ioo_mem_nhds hh₀.1 hh₀.2)
  have h3 : ∀ᶠ x in 𝓝 x₀, x ∈ Icc (x₀ - d) (x₀ + d) := hnhds
  have hev : ∀ᶠ x in 𝓝 x₀, g x ∈ Ioo a b ∧ h x ∈ Ioo (0 : ℝ) 1 ∧ x ∈ Icc (x₀ - d) (x₀ + d) := h1.and (h2.and h3)
  obtain ⟨e, he, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hev
  rw [Real.closedBall_eq_Icc] at hsub
  have hle : x₀ - e ≤ x₀ + e := by linarith
  have hin : Icc (x₀ - e) (x₀ + e) ⊆ Icc (x₀ - d) (x₀ + d) := fun x hx => (hsub hx).2.2
  have hl : x₀ - e ∈ Icc (x₀ - e) (x₀ + e) := left_mem_Icc.2 hle
  have hr : x₀ + e ∈ Icc (x₀ - e) (x₀ + e) := right_mem_Icc.2 hle
  have h0 : x₀ ∈ Icc (x₀ - e) (x₀ + e) := ⟨by linarith, by linarith⟩
  obtain ⟨G, hG⟩ := exists_iso hle (hg.mono hin) (hgc.mono hin)
  obtain ⟨H, hH⟩ := exists_iso hle (hh.mono hin) (hhc.mono hin)
  set τ : ℝ ≃o ℝ := H.symm.trans (G.trans σ) with hτ
  have hτH : ∀ x ∈ Icc (x₀ - e) (x₀ + e), τ (H x) = σ (g x) := fun x hx => by
    show σ (G (H.symm (H x))) = σ (g x)
    rw [H.symm_apply_apply, hG x hx]
  have hτl : τ (H (x₀ - e)) = σ (g (x₀ - e)) := hτH _ hl
  have hτr : τ (H (x₀ + e)) = σ (g (x₀ + e)) := hτH _ hr
  have hga : a < g (x₀ - e) := (hsub hl).1.1
  have hgb : g (x₀ + e) < b := (hsub hr).1.2
  have hsubσ : Icc (τ (H (x₀ - e))) (τ (H (x₀ + e))) ⊆ Icc (σ a) (σ b) := by
    rw [hτl, hτr]
    exact Icc_subset_Icc (σ.monotone hga.le) (σ.monotone hgb.le)
  refine ⟨C, H (x₀ - e), H (x₀ + e), τ, U ∩ f ⁻¹' W, F ∘ f, hCS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH _ hl]; exact (hsub hl).2.1.1
  · rw [← hH _ h0]; exact H.strictMono (by linarith)
  · rw [← hH _ h0]; exact H.strictMono (by linarith)
  · rw [hH _ hr]; exact (hsub hr).2.1.2
  · rw [hτl]; exact hσa.trans (σ.strictMono hga)
  · rw [hτr]; exact (σ.strictMono hgb).trans hσb
  · exact hfd.continuousOn.isOpen_inter_preimage hU hW
  · exact hF.comp (hfd.mono inter_subset_left) fun z hz => hz.2
  · exact hFi.comp (hfi.mono inter_subset_left) fun z hz => hz.2
  · intro z hz
    rw [deriv_comp z (hF.differentiableAt (hW.mem_nhds hz.2)) (hfd.differentiableAt (hU.mem_nhds hz.1))]
    exact mul_ne_zero (hFd _ hz.2) (hf0 _ hz.1)
  · exact hpi.mono hsubσ
  · intro u hu
    have hu' := hsubσ hu
    refine ⟨(hwin u hu').1, (hwin u hu').2, ?_⟩
    rw [hτl, hτr] at hu
    have h1 : g (x₀ - e) ≤ σ.symm u := by
      have := σ.symm.monotone hu.1; rwa [σ.symm_apply_apply] at this
    have h2 : σ.symm u ≤ g (x₀ + e) := by
      have := σ.symm.monotone hu.2; rwa [σ.symm_apply_apply] at this
    obtain ⟨x, hx, hgx⟩ := intermediate_value_Icc hle (hgc.mono hin) ⟨h1, h2⟩
    obtain ⟨z, hz, hBz, -⟩ := heq x (hin hx)
    have hmem : g x ∈ Icc a b := ⟨(hsub hx).1.1.le, (hsub hx).1.2.le⟩
    rw [hrun _ hmem, hgx, σ.apply_symm_apply] at hBz
    show f (point C u) ∈ W
    rw [OnePoint.coe_injective hBz]; exact hz
  · intro r hr'
    have h1 : x₀ - e ≤ H.symm r := by
      have := H.symm.monotone hr'.1; rwa [H.symm_apply_apply] at this
    have h2 : H.symm r ≤ x₀ + e := by
      have := H.symm.monotone hr'.2; rwa [H.symm_apply_apply] at this
    set x := H.symm r with hx
    have hxm : x ∈ Icc (x₀ - e) (x₀ + e) := ⟨h1, h2⟩
    have hr'' : r = h x := by rw [← hH x hxm, hx, H.apply_symm_apply]
    obtain ⟨z, hz, hBz, hAz⟩ := heq x (hin hxm)
    have hmem : g x ∈ Icc a b := ⟨(hsub hxm).1.1.le, (hsub hxm).1.2.le⟩
    rw [hrun _ hmem] at hBz
    have hτr' : τ r = σ (g x) := by
      show σ (G x) = σ (g x)
      rw [hG x hxm]
    rw [hr'', hAz, ← hr'']
    show pt (F z) = pt (F (f (point C (τ r))))
    rw [hτr', ← OnePoint.coe_injective hBz]

/-- A covered time has a neighbourhood on which the curve is injective. -/
theorem pieceAt_locInj {S : Set Curve} {A : Curve} {s : ℝ} (h : PieceAt S A s) :
    ∃ d > 0, InjOn A.run (Icc (s - d) (s + d)) := by
  obtain ⟨C, a, b, σ, U, f, -, -, has, hsb, -, -, -, -, -, hfi, -, hpi, hwin, hrun⟩ := h
  refine ⟨min (s - a) (b - s), lt_min (by linarith) (by linarith), fun x hx y hy hxy => ?_⟩
  have h1 := min_le_left (s - a) (b - s)
  have h2 := min_le_right (s - a) (b - s)
  have hxm : x ∈ Icc a b := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hym : y ∈ Icc a b := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hxσ : σ x ∈ Icc (σ a) (σ b) := ⟨σ.monotone hxm.1, σ.monotone hxm.2⟩
  have hyσ : σ y ∈ Icc (σ a) (σ b) := ⟨σ.monotone hym.1, σ.monotone hym.2⟩
  rw [hrun x hxm, hrun y hym] at hxy
  exact σ.injective (hpi hxσ hyσ (hfi (hwin _ hxσ).2 (hwin _ hyσ).2 (OnePoint.coe_injective hxy)))

/-- The covering at every time of `(0, 1)` is the covering of the root. -/
theorem covered_of_pieceAt {S : Set Curve} {A : Curve} (h : ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S A s) : Covered S A := by
  have h' : ∀ s : Ioo (0 : ℝ) 1, PieceAt S A s := fun s => h s s.2
  unfold PieceAt at h'
  choose C a b σ U f hCS ha has hsb hb hσa hσb hU hfd hfi hf0 hpi hwin hrun using h'
  have : Nonempty (Ioo (0 : ℝ) 1) := ⟨⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable (fun s => Ioo (a s) (b s)) fun _ => isOpen_Ioo
  have hcov : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ i ∈ T, s ∈ Ioo (a i) (b i) := by
    intro s hs
    have : s ∈ ⋃ i, Ioo (a i) (b i) := mem_iUnion.2 ⟨⟨s, hs⟩, has ⟨s, hs⟩, hsb ⟨s, hs⟩⟩
    rw [← hTu] at this
    obtain ⟨i, hi, hsi⟩ := mem_iUnion₂.1 this
    exact ⟨i, hi, hsi⟩
  have hne : T.Nonempty := by
    obtain ⟨i, hi, -⟩ := hcov (1 / 2) ⟨by norm_num, by norm_num⟩
    exact ⟨i, hi⟩
  obtain ⟨e, he⟩ := hT.exists_eq_range hne
  refine ⟨fun n => C (e n), fun n => a (e n), fun n => b (e n), fun n => σ (e n), fun n => U (e n), fun n => f (e n),
    fun s hs => ?_, fun n => ⟨hCS _, ha _, (has _).trans (hsb _), hb _, hσa _, hσb _, hU _, hfd _, hfi _, hf0 _, hpi _,
      hwin _, hrun _⟩⟩
  obtain ⟨i, hi, hsi⟩ := hcov s hs
  rw [he] at hi
  obtain ⟨n, rfl⟩ := hi
  exact ⟨n, hsi⟩

/-- A raw curve which is injective near a parameter runs through its canonical form in a strictly increasing way there. -/
theorem raw_clock (p : RawCurve) {u₀ d : ℝ} (hd : 0 < d) (hsub : Icc (u₀ - d) (u₀ + d) ⊆ Icc (0 : ℝ) 1)
    (hinj : InjOn (fun x => p (projIcc 0 1 zero_le_one x)) (Icc (u₀ - d) (u₀ + d))) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc (u₀ - d) (u₀ + d)) ∧ ContinuousOn φ (Icc (u₀ - d) (u₀ + d)) ∧
      φ u₀ ∈ Ioo (0 : ℝ) 1 ∧ (∀ x, φ x = N4_3Rep.Phi p (projIcc 0 1 zero_le_one x)) ∧
      ∀ x, (Curve.ofRaw p).run (φ x) = p (projIcc 0 1 zero_le_one x) := by
  set pr : ℝ → unitInterval := projIcc 0 1 zero_le_one with hpr
  have hval : ∀ x ∈ Icc (u₀ - d) (u₀ + d), (pr x : ℝ) = x := fun x hx => by
    rw [hpr, projIcc_of_mem _ (hsub hx)]
  have hl : u₀ - d ∈ Icc (u₀ - d) (u₀ + d) := ⟨le_rfl, by linarith⟩
  have hr : u₀ + d ∈ Icc (u₀ - d) (u₀ + d) := ⟨by linarith, le_rfl⟩
  have h0 : u₀ ∈ Icc (u₀ - d) (u₀ + d) := ⟨by linarith, by linarith⟩
  have hL : 0 < Curve.clock p 1 := by
    have : p (pr (u₀ + d)) ≠ p (pr (u₀ - d)) := fun h => by
      have := hinj hr hl h; linarith
    by_cases hz : p (pr (u₀ + d)) = p 0
    · exact N6_3.clock_pos_of_ne (u := pr (u₀ - d)) fun h => this (hz.trans h.symm)
    · exact N6_3.clock_pos_of_ne hz
  set φ : ℝ → ℝ := fun x => (N4_3Rep.Phi p (pr x) : ℝ) with hφ
  have hmono : StrictMonoOn φ (Icc (u₀ - d) (u₀ + d)) := by
    intro x hx y hy hxy
    have hxy' : pr x ≤ pr y := monotone_projIcc _ hxy.le
    refine lt_of_le_of_ne (N4_3Rep.Phi_mono p hxy') fun h => ?_
    have h1 := N1_1.const_of_Phi_eq hL hxy' (Subtype.ext h) (t := pr y) ⟨hxy', le_rfl⟩
    exact hxy.ne' (hinj hy hx h1)
  have hcont : Continuous φ := continuous_subtype_val.comp ((N4_3Rep.Phi_continuous p).comp continuous_projIcc)
  refine ⟨φ, hmono, hcont.continuousOn, ?_, fun x => rfl, fun x => ?_⟩
  · exact ⟨lt_of_le_of_lt (N4_3Rep.Phi p (pr (u₀ - d))).2.1 (hmono hl h0 (by linarith)),
      lt_of_lt_of_le (hmono h0 hr (by linarith)) (N4_3Rep.Phi p (pr (u₀ + d))).2.2⟩
  · rw [hφ]
    show (Curve.ofRaw p).run (N4_3Rep.Phi p (pr x) : ℝ) = p (pr x)
    rw [N17_2Chart.run_coe, N1_1.rep_ofRaw_Phi hL]

/-- The covering passes to a translate. -/
theorem pieceAt_translate {S : Set Curve} {A : Curve} (h : ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S A s) (w : ℂ) :
    ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S (A.map (IGBlueprint.translate w)) s := by
  intro s hs
  have hrc : ContinuousOn A.run (Icc (0 : ℝ) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : (Icc (0 : ℝ) 1).domRestrict A.run = fun u : unitInterval => A.rep u := by
      funext u; exact N17_2Chart.run_coe A u
    rw [this]; exact A.rep.continuous
  have hTc : Continuous (IGBlueprint.translate w) := N5_2.continuous_translate w
  let p : RawCurve := ⟨fun u => IGBlueprint.translate w (A.run u), hTc.comp (hrc.comp_continuous continuous_subtype_val Subtype.prop)⟩
  have hmap : A.map (IGBlueprint.translate w) = Curve.ofRaw p := N1_2.ofFun_eq_ofRaw fun u => rfl
  have hTi : Function.Injective (IGBlueprint.translate w) := (Homeomorph.addRight w).onePointCongr.injective
  -- injectivity of `p` near every parameter of `(0, 1)`
  have hloc : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ d > 0, Icc (x - d) (x + d) ⊆ Ioo (0 : ℝ) 1 ∧
      InjOn A.run (Icc (x - d) (x + d)) := by
    intro x hx
    obtain ⟨d, hd, hi⟩ := pieceAt_locInj (h x hx)
    have hm : 0 < min x (1 - x) / 2 := by
      have := lt_min hx.1 (by linarith [hx.2] : (0 : ℝ) < 1 - x); linarith
    have h1 := min_le_left d (min x (1 - x) / 2)
    have h2 := min_le_right d (min x (1 - x) / 2)
    have h3 := min_le_left x (1 - x)
    have h4 := min_le_right x (1 - x)
    refine ⟨min d (min x (1 - x) / 2), lt_min hd hm, fun y hy => ?_, hi.mono ?_⟩
    · exact ⟨by linarith [hy.1, hx.1], by linarith [hy.2, hx.2]⟩
    · exact Icc_subset_Icc (by linarith) (by linarith)
  have hpinj : ∀ x d, Icc (x - d) (x + d) ⊆ Icc (0 : ℝ) 1 → InjOn A.run (Icc (x - d) (x + d)) →
      InjOn (fun y => p (projIcc 0 1 zero_le_one y)) (Icc (x - d) (x + d)) := by
    intro x d hsub hi y hy z hz hyz
    have e : ∀ v ∈ Icc (x - d) (x + d), p (projIcc 0 1 zero_le_one v) = IGBlueprint.translate w (A.run v) := fun v hv => by
      show IGBlueprint.translate w (A.run (projIcc 0 1 zero_le_one v)) = _
      rw [projIcc_of_mem _ (hsub hv)]
    simp only [e y hy, e z hz] at hyz
    exact hi hy hz (hTi hyz)
  -- a parameter of `p` at the time `s`
  have hL : 0 < Curve.clock p 1 := by
    obtain ⟨d, hd, hsub, hi⟩ := hloc s hs
    have hi' := hpinj s d (hsub.trans Ioo_subset_Icc_self) hi
    have hl : s - d ∈ Icc (s - d) (s + d) := ⟨le_rfl, by linarith⟩
    have hr : s + d ∈ Icc (s - d) (s + d) := ⟨by linarith, le_rfl⟩
    have : p (projIcc 0 1 zero_le_one (s + d)) ≠ p (projIcc 0 1 zero_le_one (s - d)) := fun e => by
      have := hi' hr hl e; linarith
    by_cases hz : p (projIcc 0 1 zero_le_one (s + d)) = p 0
    · exact N6_3.clock_pos_of_ne (u := projIcc 0 1 zero_le_one (s - d)) fun e => this (hz.trans e.symm)
    · exact N6_3.clock_pos_of_ne hz
  obtain ⟨u, hu⟩ := N4_3Rep.Phi_surj p hL ⟨s, hs.1.le, hs.2.le⟩
  have hu0 : (u : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨u.2.1.lt_of_ne fun e => ?_, u.2.2.lt_of_ne fun e => ?_⟩
    · have : u = 0 := Subtype.ext e.symm
      rw [this, N4_3Rep.Phi_zero p hL] at hu
      exact hs.1.ne (congrArg Subtype.val hu)
    · have : u = 1 := Subtype.ext e
      rw [this, N4_3Rep.Phi_one p hL] at hu
      exact hs.2.ne' (congrArg Subtype.val hu)
  obtain ⟨d, hd, hsub, hi⟩ := hloc u hu0
  obtain ⟨φ, hφm, hφc, hφ0, hφ, hrun⟩ := raw_clock p hd (hsub.trans Ioo_subset_Icc_self)
    (hpinj u d (hsub.trans Ioo_subset_Icc_self) hi)
  have hφu : φ u = s := by
    rw [hφ, projIcc_of_mem _ u.2]
    exact congrArg Subtype.val hu
  have hB : PieceAt S A u := h u hu0
  have key := pieceAt_transfer (S := S) (A := A.map (IGBlueprint.translate w)) (B := A) (F := fun z => z + w) (W := univ) isOpen_univ
    (by fun_prop) (fun x _ y _ e => add_right_cancel e) (fun z _ => by simp) (g := id) (h := φ) (x₀ := u) (d := d) hd
    (strictMono_id.strictMonoOn _) continuousOn_id hφm hφc hφ0 (fun x hx => ?_) hB
  · rwa [hφu] at key
  · have hx' : x ∈ Icc (u - d : ℝ) (u + d) := hx
    obtain ⟨C, a, b, σ, U, f, -, -, has, hsb, -, -, -, -, -, -, -, -, -, hr⟩ := h x (hsub hx')
    refine ⟨f (point C (σ x)), mem_univ _, hr x ⟨has.le, hsb.le⟩, ?_⟩
    rw [hmap, hrun, projIcc_of_mem _ (Ioo_subset_Icc_self (hsub hx'))]
    show IGBlueprint.translate w (A.run x) = _
    rw [hr x ⟨has.le, hsb.le⟩]
    rfl

end MoT.N23.Cover
