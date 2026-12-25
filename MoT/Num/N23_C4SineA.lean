import MoT.Num.N23_FarBDef
import IGBlueprint.Lib.KoebeAreaBound

/-! # Conformal images of the half-plane: complement, inverse and growth

The pieces of the small sine lemma which hold in every open set that is mapped conformally onto the upper half-plane. -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Complex
open scoped Topology ComplexConjugate

namespace MoT.N23.C4Sine

open QuantumZipper

theorem isOpen_H : IsOpen H := isOpen_lt continuous_const continuous_im

theorem convex_H : Convex ℝ H := convex_halfSpace_im_gt 0

/-! ### The inverse of a conformal map onto the half-plane -/

/-- The inverse of a conformal map of `Ω` onto the half-plane. -/
theorem exists_inverse {Ω : Set ℂ} {g : ℂ → ℂ} (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω) (hb : BijOn g Ω H) :
    ∃ ψ : ℂ → ℂ, BijOn ψ H Ω ∧ DifferentiableOn ℂ ψ H ∧ LeftInvOn ψ g Ω ∧ LeftInvOn g ψ H := by
  refine ⟨Function.invFunOn g Ω, ?_⟩
  set ψ := Function.invFunOn g Ω with hψ
  have hinv : InvOn ψ g Ω H := hb.invOn_invFunOn
  have hψb : BijOn ψ H Ω := hb.symm hinv.symm
  refine ⟨hψb, ?_, hinv.1, hinv.2⟩
  intro v hv
  have hu : ψ v ∈ Ω := hψb.mapsTo hv
  have han : AnalyticAt ℂ g (ψ v) := hg.analyticAt (hΩ.mem_nhds hu)
  have hd0 : deriv g (ψ v) ≠ 0 := CA.Koebe.deriv_ne_zero_of_injOn hΩ hg hb.injOn hu
  have hs : HasStrictDerivAt g (deriv g (ψ v)) (ψ v) := han.hasStrictDerivAt
  have hmap : map g (𝓝 (ψ v)) = 𝓝 v := by
    rw [hs.map_nhds_eq hd0, hinv.2 hv]
  have hc : ContinuousAt ψ v := by
    rw [ContinuousAt, ← hmap, tendsto_map'_iff]
    refine tendsto_id.congr' ?_
    filter_upwards [hΩ.mem_nhds hu] with x hx using (hinv.1 hx).symm
  have hev : ∀ᶠ y in 𝓝 v, g (ψ y) = y := by
    filter_upwards [isOpen_H.mem_nhds hv] with y hy using hinv.2 hy
  exact (hs.hasDerivAt.of_local_left_inverse hc hd0 hev).differentiableAt.differentiableWithinAt

/-! ### Components of the complement are unbounded -/

/-- A continuous function without zeros on a simply connected space has a continuous logarithm. -/
theorem exists_continuous_log {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {F : A → ℂ} (hF : Continuous F) (h0 : ∀ a, F a ≠ 0) : ∃ L : A → ℂ, Continuous L ∧ ∀ a, exp (L a) = F a := by
  obtain ⟨a₀⟩ : Nonempty A := PathConnectedSpace.nonempty
  let F' : C(A, {z : ℂ // z ≠ 0}) := ⟨fun a => ⟨F a, h0 a⟩, hF.subtype_mk _⟩
  have he : (⟨exp (log (F a₀)), exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = F' a₀ := Subtype.ext (exp_log (h0 a₀))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := isCoveringMap_exp.existsUnique_continuousMap_lifts F' a₀ (log (F a₀)) he
  exact ⟨L, L.continuous, fun a => congrArg Subtype.val (congrFun hL a)⟩

/-- There is no continuous logarithm of a function which is `ζ - y` on a large circle. -/
theorem no_log_of_circle {L : ℂ → ℂ} (hL : Continuous L) {y : ℂ} {r : ℝ} (hr : 0 < r)
    (h : ∀ θ : ℝ, exp (L (circleMap y r θ)) = circleMap y r θ - y) : False := by
  set k : ℝ → ℝ := fun θ => ((L (circleMap y r θ)).im - θ) / (2 * Real.pi) with hk
  have hkc : Continuous k :=
    ((continuous_im.comp (hL.comp (continuous_circleMap y r))).sub continuous_id).div_const _
  have hint : ∀ θ : ℝ, ∃ n : ℤ, k θ - k 0 = n := by
    intro θ
    have key : ∀ θ : ℝ, ∃ n : ℤ, L (circleMap y r θ) = (Real.log r : ℂ) + θ * I + n * (2 * Real.pi * I) := by
      intro θ
      apply exp_eq_exp_iff_exists_int.1
      rw [h θ, circleMap_sub_center, exp_add, ← ofReal_exp, Real.exp_log hr, circleMap_zero]
    obtain ⟨n, hn⟩ := key θ
    obtain ⟨m, hm⟩ := key 0
    refine ⟨n - m, ?_⟩
    have e : ∀ (θ : ℝ) (n : ℤ), L (circleMap y r θ) = (Real.log r : ℂ) + θ * I + n * (2 * Real.pi * I) →
        k θ = n := by
      intro θ n hn
      have him : (L (circleMap y r θ)).im = θ + n * (2 * Real.pi) := by
        rw [hn]; simp
      simp only [hk, him]
      field_simp
      ring
    rw [e θ n hn, e 0 m hm]
    push_cast
    ring
  have h2 : k (2 * Real.pi) - k 0 = -1 := by
    have e : circleMap y r (2 * Real.pi) = circleMap y r 0 := by
      simpa using periodic_circleMap y r 0
    simp only [hk, e]
    field_simp
    ring
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  obtain ⟨θ, -, hθ⟩ : (k 0 - 1 / 2) ∈ k '' Icc 0 (2 * Real.pi) := by
    refine intermediate_value_Icc' hπ hkc.continuousOn ⟨?_, ?_⟩
    · linarith
    · linarith
  obtain ⟨n, hn⟩ := hint θ
  have h3 : (n : ℝ) = -(1 / 2) := by linarith
  have h4 : (2 * n : ℤ) = -1 := by
    have : (2 * n : ℝ) = -1 := by linarith
    exact_mod_cast this
  omega

/-- Every point outside a conformal image of the half-plane lies in an unbounded connected set outside it. -/
theorem exists_unbounded_compl {Ω : Set ℂ} {g : ℂ → ℂ} (hΩ : IsOpen Ω) (hg : DifferentiableOn ℂ g Ω)
    (hb : BijOn g Ω H) {y : ℂ} (hy : y ∉ Ω) :
    ∃ K : Set ℂ, IsConnected K ∧ y ∈ K ∧ Disjoint K Ω ∧ ¬ Bornology.IsBounded K := by
  have hyc : y ∈ Ωᶜ := hy
  refine ⟨connectedComponentIn Ωᶜ y, isConnected_connectedComponentIn_iff.2 hyc, mem_connectedComponentIn hyc,
    disjoint_left.2 fun x hx => connectedComponentIn_subset _ _ hx, fun hbd => ?_⟩
  obtain ⟨R, hR⟩ := hbd.subset_ball (0 : ℂ)
  have hyR : ‖y‖ < R := by simpa using hR (mem_connectedComponentIn hyc)
  have hR0 : 0 < R := (norm_nonneg y).trans_lt hyR
  set X : Set ℂ := Ωᶜ ∩ closedBall 0 (R + 1) with hX
  have hXc : IsCompact X := (isCompact_closedBall _ _).inter_left hΩ.isClosed_compl
  have hyX : y ∈ X := ⟨hyc, by rw [mem_closedBall_zero_iff]; linarith⟩
  have : CompactSpace X := isCompact_iff_compactSpace.1 hXc
  set y' : X := ⟨y, hyX⟩ with hy'
  -- a clopen piece of `X` about `y` which stays in the disc
  have hcomp : ∀ x ∈ connectedComponent y', ‖(x : ℂ)‖ < R := by
    intro x hx
    have hsub : Subtype.val '' connectedComponent y' ⊆ connectedComponentIn Ωᶜ y := by
      refine (isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn)
        |>.subset_connectedComponentIn ⟨y', mem_connectedComponent, rfl⟩ ?_
      rintro _ ⟨x, -, rfl⟩
      exact x.2.1
    simpa using hR (hsub ⟨x, hx, rfl⟩)
  set far : Set X := {x | R + 1 / 2 ≤ ‖(x : ℂ)‖} with hfar
  have hfarc : IsCompact far := (isClosed_le continuous_const (continuous_subtype_val.norm)).isCompact
  have hcover : far ⊆ ⋃ s : {s : Set X // IsClopen s ∧ y' ∈ s}, (s : Set X)ᶜ := by
    intro x hx
    have hxc : x ∉ connectedComponent y' := by
      intro h
      have h1 := hcomp x h
      have h2 : R + 1 / 2 ≤ ‖(x : ℂ)‖ := hx
      linarith
    rw [connectedComponent_eq_iInter_isClopen, mem_iInter] at hxc
    obtain ⟨s, hs⟩ := not_forall.1 hxc
    exact mem_iUnion.2 ⟨s, hs⟩
  obtain ⟨T, hT⟩ := hfarc.elim_finite_subcover _ (fun s => s.2.1.isClosed.isOpen_compl) hcover
  set Q : Set X := ⋂ s ∈ T, (s : Set X) with hQ
  have hQclopen : IsClopen Q := isClopen_biInter_finset fun s _ => s.2.1
  have hyQ : y' ∈ Q := mem_iInter₂.2 fun s _ => s.2.2
  have hQfar : ∀ x ∈ Q, ‖(x : ℂ)‖ < R + 1 / 2 := by
    intro x hx
    by_contra h
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 (hT (show x ∈ far from not_lt.1 h))
    exact hxs (mem_iInter₂.1 hx s hs)
  set Q' : Set ℂ := Subtype.val '' Q with hQ'
  set P' : Set ℂ := Subtype.val '' Qᶜ with hP'
  have hQ'c : IsCompact Q' := hQclopen.isClosed.isCompact.image continuous_subtype_val
  have hP'c : IsCompact P' := hQclopen.isOpen.isClosed_compl.isCompact.image continuous_subtype_val
  set O : Set ℂ := P'ᶜ ∩ ball 0 (R + 1) with hO
  have hOo : IsOpen O := hP'c.isClosed.isOpen_compl.inter isOpen_ball
  have hQO : Q' ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨?_, ?_⟩
    · rintro ⟨x', hx', e⟩
      exact hx' (Subtype.ext e ▸ hx)
    · rw [mem_ball_zero_iff]
      linarith [hQfar x hx]
  obtain ⟨δ, hδ, hδO⟩ := hQ'c.exists_cthickening_subset_open hOo hQO
  set U := thickening δ Q' with hU
  have hUo : IsOpen U := isOpen_thickening
  have hQU : Q' ⊆ U := self_subset_thickening hδ _
  have hyU : y ∈ U := hQU ⟨y', hyQ, rfl⟩
  have hUR : U ⊆ ball 0 (R + 1) := (thickening_subset_cthickening _ _).trans (hδO.trans inter_subset_right)
  have hfr : frontier U ⊆ Ω := by
    intro x hx
    rw [hUo.frontier_eq] at hx
    have hxO : x ∈ O := hδO (closure_thickening_subset_cthickening _ _ hx.1)
    by_contra hxΩ
    have hxX : x ∈ X := ⟨hxΩ, ball_subset_closedBall hxO.2⟩
    by_cases h : (⟨x, hxX⟩ : X) ∈ Q
    · exact hx.2 (hQU ⟨_, h, rfl⟩)
    · exact hxO.1 ⟨_, h, rfl⟩
  -- the logarithm of `ζ - y` in `Ω`
  obtain ⟨ψ, hψb, hψd, hψg, -⟩ := exists_inverse hΩ hg hb
  have : ContractibleSpace H := convex_H.contractibleSpace ⟨I, by simp [H]⟩
  have : LocallyPathConnectedSpace H := isOpen_H.locallyPathConnectedSpace
  have hψc : Continuous fun v : H => ψ v - y :=
    (hψd.continuousOn.comp_continuous continuous_subtype_val fun v => v.2).sub continuous_const
  have hψ0 : ∀ v : H, ψ v - y ≠ 0 := fun v h => hy (sub_eq_zero.1 h ▸ hψb.mapsTo v.2)
  obtain ⟨Λ, hΛc, hΛ⟩ := exists_continuous_log hψc hψ0
  have hfrc : IsClosed (frontier U) := isClosed_frontier
  have hgH : ∀ x : frontier U, g x ∈ H := fun x => hb.mapsTo (hfr x.2)
  have hLc : Continuous fun x : frontier U => Λ ⟨g x, hgH x⟩ := by
    refine hΛc.comp (Continuous.subtype_mk ?_ _)
    exact (hg.continuousOn.mono hfr).restrict
  obtain ⟨M, hM⟩ := ContinuousMap.exists_restrict_eq hfrc (⟨_, hLc⟩ : C(frontier U, ℂ))
  classical
  set F : ℂ → ℂ := fun x => if x ∈ U then exp (M x) else x - y with hF
  have hFc : Continuous F := by
    refine Continuous.if ?_ (continuous_exp.comp M.continuous) (continuous_id.sub continuous_const)
    intro x hx
    have hx' : x ∈ frontier U := hx
    have e : M x = Λ ⟨g x, hgH ⟨x, hx'⟩⟩ := congrFun (congrArg DFunLike.coe hM) ⟨x, hx'⟩
    rw [e, hΛ]
    simp only [hψg (hfr hx'), id]
  have hF0 : ∀ x, F x ≠ 0 := by
    intro x
    by_cases hx : x ∈ U
    · simp only [hF, hx, if_true]
      exact exp_ne_zero _
    · simp only [hF, hx, if_false]
      exact sub_ne_zero.2 fun h => hx (h ▸ hyU)
  obtain ⟨L, hLcont, hL⟩ := exists_continuous_log hFc hF0
  refine no_log_of_circle hLcont (y := y) (r := 2 * R + 2) (by linarith) fun θ => ?_
  have hout : circleMap y (2 * R + 2) θ ∉ U := by
    intro h
    have h1 := mem_ball_zero_iff.1 (hUR h)
    have h2 : ‖circleMap y (2 * R + 2) θ - y‖ = 2 * R + 2 := by
      rw [circleMap_sub_center, norm_circleMap_zero, abs_of_pos (by linarith)]
    have h3 := norm_sub_le (circleMap y (2 * R + 2) θ) y
    linarith
  rw [hL]
  simp only [hF, hout, if_false]

/-! ### The growth theorem -/

/-- The map of the unit disc onto the half-plane which takes `0` to `Z`. -/
def toH (Z ξ : ℂ) : ℂ := (Z - conj Z * ξ) / (1 - ξ)

theorem one_sub_ne_zero_of_norm_lt {ξ : ℂ} (hξ : ‖ξ‖ < 1) : (1 : ℂ) - ξ ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h, norm_one] at hξ
  exact lt_irrefl _ hξ

theorem toH_zero (Z : ℂ) : toH Z 0 = Z := by simp [toH]

theorem toH_im (Z ξ : ℂ) : (toH Z ξ).im = Z.im * (1 - ‖ξ‖ ^ 2) / ‖1 - ξ‖ ^ 2 := by
  rw [toH, div_im, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
  simp only [sub_re, sub_im, mul_re, mul_im, conj_re, conj_im, one_re, one_im, normSq_apply]
  ring

theorem toH_mem {Z ξ : ℂ} (hZ : 0 < Z.im) (hξ : ‖ξ‖ < 1) : toH Z ξ ∈ H := by
  show 0 < (toH Z ξ).im
  rw [toH_im]
  have h1 : 0 < 1 - ‖ξ‖ ^ 2 := by nlinarith [norm_nonneg ξ]
  have h2 : 0 < ‖1 - ξ‖ := norm_pos_iff.2 (one_sub_ne_zero_of_norm_lt hξ)
  positivity

theorem hasDerivAt_toH (Z : ℂ) {ξ : ℂ} (hξ : ‖ξ‖ < 1) :
    HasDerivAt (toH Z) ((Z - conj Z) / (1 - ξ) ^ 2) ξ := by
  have h0 := one_sub_ne_zero_of_norm_lt hξ
  have h1 : HasDerivAt (fun x => Z - conj Z * x) (-conj Z) ξ := by
    simpa using ((hasDerivAt_id ξ).const_mul (conj Z)).const_sub Z
  have h2 : HasDerivAt (fun x : ℂ => 1 - x) (-1) ξ := by
    simpa using (hasDerivAt_id ξ).const_sub 1
  refine (h1.div h2 h0).congr_deriv ?_
  ring

theorem injOn_toH {Z : ℂ} (hZ : 0 < Z.im) : InjOn (toH Z) (ball 0 1) := by
  intro a ha b hb hab
  have ha0 := one_sub_ne_zero_of_norm_lt (mem_ball_zero_iff.1 ha)
  have hb0 := one_sub_ne_zero_of_norm_lt (mem_ball_zero_iff.1 hb)
  rw [toH, toH, div_eq_div_iff ha0 hb0] at hab
  have h : (Z - conj Z) * (a - b) = 0 := by linear_combination hab
  rcases mul_eq_zero.1 h with h | h
  · exfalso
    have := congrArg im h
    simp at this
    linarith
  · exact sub_eq_zero.1 h

/-- The quarter theorem in the half-plane. -/
theorem norm_deriv_le {Ω : Set ℂ} {ψ : ℂ → ℂ} (hΩc : Ωᶜ.Nonempty) (hψ : DifferentiableOn ℂ ψ H)
    (hb : BijOn ψ H Ω) {v : ℂ} (hv : v ∈ H) : ‖deriv ψ v‖ * v.im ≤ 2 * infDist (ψ v) Ωᶜ := by
  have hv' : 0 < v.im := hv
  have hmaps : MapsTo (toH v) (ball 0 1) H := fun ξ hξ => toH_mem hv' (mem_ball_zero_iff.1 hξ)
  have hdT : DifferentiableOn ℂ (toH v) (ball 0 1) := fun ξ hξ =>
    (hasDerivAt_toH v (mem_ball_zero_iff.1 hξ)).differentiableAt.differentiableWithinAt
  have hF : DifferentiableOn ℂ (ψ ∘ toH v) (ball 0 1) := hψ.comp hdT hmaps
  have hFi : InjOn (ψ ∘ toH v) (ball 0 1) := hb.injOn.comp (injOn_toH hv') hmaps
  have hq := IGBlueprint.Lib.KoebeAreaBound.ball_subset_image_quarter hF hFi
  have hd : HasDerivAt (ψ ∘ toH v) (deriv ψ v * (v - conj v)) 0 := by
    have h1 := hasDerivAt_toH v (ξ := 0) (by simp)
    have h2 : HasDerivAt ψ (deriv ψ v) (toH v 0) := by
      rw [toH_zero]
      exact (hψ.differentiableAt (isOpen_H.mem_nhds hv)).hasDerivAt
    simpa using h2.comp 0 h1
  have hnorm : ‖v - conj v‖ = 2 * v.im := by
    rw [sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
  rw [hd.deriv, norm_mul, hnorm] at hq
  simp only [Function.comp_apply, toH_zero] at hq
  have hsub : ball (ψ v) (‖deriv ψ v‖ * (2 * v.im) / 4) ⊆ Ω := by
    refine hq.trans ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    exact hb.mapsTo (hmaps hξ)
  have : ‖deriv ψ v‖ * (2 * v.im) / 4 ≤ infDist (ψ v) Ωᶜ := by
    refine (le_infDist hΩc).2 fun x hx => ?_
    by_contra h
    exact hx (hsub (by rw [mem_ball, dist_comm]; exact not_le.1 h))
  linarith

/-- The point of the radius at hyperbolic parameter `τ`. -/
def radius (τ : ℝ) : ℝ := (Real.exp (2 * τ) - 1) / (Real.exp (2 * τ) + 1)

theorem hasDerivAt_radius (τ : ℝ) : HasDerivAt radius (1 - radius τ ^ 2) τ := by
  have h0 : Real.exp (2 * τ) + 1 ≠ 0 := by positivity
  have h1 : HasDerivAt (fun x => Real.exp (2 * x)) (Real.exp (2 * τ) * 2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).exp
  refine ((h1.sub_const 1).div (h1.add_const 1) h0).congr_deriv ?_
  unfold radius
  field_simp
  ring

theorem abs_radius_lt (τ : ℝ) : |radius τ| < 1 := by
  have h0 : 0 < Real.exp (2 * τ) + 1 := by positivity
  have h1 := Real.exp_pos (2 * τ)
  rw [radius, abs_div, abs_of_pos h0, div_lt_one h0, abs_lt]
  constructor <;> linarith

/-- The growth theorem: along the geodesic from `z` the distance from `z` grows at most like `s ((1+ρ)/(1-ρ))²`. -/
theorem norm_sub_le_growth {Ω : Set ℂ} {ψ : ℂ → ℂ} (hΩc : Ωᶜ.Nonempty) (hψ : DifferentiableOn ℂ ψ H)
    (hb : BijOn ψ H Ω) {Z ξ₀ : ℂ} (hZ : Z ∈ H) (hξ : ‖ξ₀‖ < 1) (hξ0 : ξ₀ ≠ 0) {s : ℝ}
    (hd : infDist (ψ Z) Ωᶜ ≤ s) :
    ‖ψ (toH Z ξ₀) - ψ Z‖ ≤ s * (((1 + ‖ξ₀‖) / (1 - ‖ξ₀‖)) ^ 2 - 1) := by
  have hZ' : 0 < Z.im := hZ
  set ρ := ‖ξ₀‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hξ0
  set e : ℂ := ξ₀ / (ρ : ℂ) with he
  have he1 : ‖e‖ = 1 := by
    rw [he, norm_div, norm_real, Real.norm_of_nonneg hρ0.le, ← hρ, div_self hρ0.ne']
  set τ₁ : ℝ := Real.log ((1 + ρ) / (1 - ρ)) / 2 with hτ
  have hq : 0 < (1 + ρ) / (1 - ρ) := div_pos (by linarith) (by linarith)
  have hexp : Real.exp (2 * τ₁) = (1 + ρ) / (1 - ρ) := by
    rw [hτ, show 2 * (Real.log ((1 + ρ) / (1 - ρ)) / 2) = Real.log ((1 + ρ) / (1 - ρ)) by ring, Real.exp_log hq]
  have hτ0 : 0 ≤ τ₁ := by
    have : 1 ≤ (1 + ρ) / (1 - ρ) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    have := Real.log_nonneg this
    rw [hτ]; linarith
  have hrad : radius τ₁ = ρ := by
    have h1 : (1 : ℝ) - ρ ≠ 0 := by linarith
    rw [radius, hexp]
    field_simp
    ring
  set ξ : ℝ → ℂ := fun τ => (radius τ : ℂ) * e with hξdef
  have hξn : ∀ τ, ‖ξ τ‖ = |radius τ| := fun τ => by
    rw [hξdef]; simp only [norm_mul, norm_real, Real.norm_eq_abs, he1, mul_one]
  have hξ1 : ∀ τ, ‖ξ τ‖ < 1 := fun τ => by rw [hξn]; exact abs_radius_lt τ
  set G : ℝ → ℂ := fun τ => ψ (toH Z (ξ τ)) - ψ Z with hG
  set G' : ℝ → ℂ := fun τ => deriv ψ (toH Z (ξ τ)) * ((Z - conj Z) / (1 - ξ τ) ^ 2 * (((1 - radius τ ^ 2 : ℝ) : ℂ) * e))
    with hG'
  have hder : ∀ τ, HasDerivAt G (G' τ) τ := by
    intro τ
    have h1 : HasDerivAt ξ (((1 - radius τ ^ 2 : ℝ) : ℂ) * e) τ := (hasDerivAt_radius τ).ofReal_comp.mul_const e
    have h2 : HasDerivAt (toH Z) ((Z - conj Z) / (1 - ξ τ) ^ 2) (ξ τ) := hasDerivAt_toH Z (hξ1 τ)
    have h3 : HasDerivAt ψ (deriv ψ (toH Z (ξ τ))) (toH Z (ξ τ)) :=
      (hψ.differentiableAt (isOpen_H.mem_nhds (toH_mem hZ' (hξ1 τ)))).hasDerivAt
    refine ((h3.scomp τ (h2.scomp τ h1)).sub_const (ψ Z)).congr_deriv ?_
    simp only [hG', smul_eq_mul]
    ring
  have hbound : ∀ τ, ‖G' τ‖ ≤ 4 * ‖G τ‖ + 4 * s := by
    intro τ
    set v := toH Z (ξ τ) with hv
    have hvH : v ∈ H := toH_mem hZ' (hξ1 τ)
    have h1 := norm_deriv_le hΩc hψ hb hvH
    have h2 : infDist (ψ v) Ωᶜ ≤ s + ‖G τ‖ := by
      refine (infDist_le_infDist_add_dist (y := ψ Z)).trans (add_le_add hd ?_)
      rw [dist_eq_norm]
    have hr : 0 < 1 - radius τ ^ 2 := by
      have := abs_radius_lt τ
      nlinarith [abs_nonneg (radius τ), sq_abs (radius τ)]
    have hn : 0 < ‖1 - ξ τ‖ := norm_pos_iff.2 (one_sub_ne_zero_of_norm_lt (hξ1 τ))
    have him : v.im = Z.im * (1 - radius τ ^ 2) / ‖1 - ξ τ‖ ^ 2 := by
      rw [hv, toH_im, hξn, sq_abs]
    have hnorm : ‖Z - conj Z‖ = 2 * Z.im := by
      rw [sub_conj, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg (by linarith)]
    have e1 : ‖G' τ‖ = 2 * (‖deriv ψ v‖ * v.im) := by
      rw [hG']
      simp only [norm_mul, norm_div, norm_pow, hnorm, he1, mul_one, norm_real, Real.norm_of_nonneg hr.le, ← hv]
      rw [him]
      ring
    rw [e1]
    linarith
  have h0 : ‖G 0‖ ≤ 0 := by
    have : radius 0 = 0 := by simp [radius]
    simp [hG, hξdef, this, toH_zero]
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := G) (f' := G') (δ := 0) (K := 4) (ε := 4 * s)
    (a := 0) (b := τ₁) (fun τ _ => (hder τ).continuousAt.continuousWithinAt)
    (fun τ _ => (hder τ).hasDerivWithinAt) h0 (fun τ _ => hbound τ) τ₁ ⟨hτ0, le_rfl⟩
  rw [gronwallBound_of_K_ne_0 (by norm_num)] at hgr
  have he4 : Real.exp (4 * (τ₁ - 0)) = ((1 + ρ) / (1 - ρ)) ^ 2 := by
    rw [sub_zero, show 4 * τ₁ = 2 * τ₁ + 2 * τ₁ by ring, Real.exp_add, hexp, sq]
  have hend : G τ₁ = ψ (toH Z ξ₀) - ψ Z := by
    have : ξ τ₁ = ξ₀ := by
      simp only [hξdef, hrad, he]
      rw [mul_div_cancel₀]
      exact_mod_cast hρ0.ne'
    simp only [hG, this]
  beta_reduce at hgr
  rw [he4, hend] at hgr
  calc ‖ψ (toH Z ξ₀) - ψ Z‖ ≤ 0 * ((1 + ρ) / (1 - ρ)) ^ 2 + 4 * s / 4 * (((1 + ρ) / (1 - ρ)) ^ 2 - 1) := hgr
    _ = s * (((1 + ρ) / (1 - ρ)) ^ 2 - 1) := by ring

/-- The growth theorem: if `z` is near the boundary and far from `w`, the images are far apart hyperbolically. -/
theorem pairR_le {Ω : Set ℂ} {g : ℂ → ℂ} (hΩ : IsOpen Ω) (hΩc : Ωᶜ.Nonempty) (hg : DifferentiableOn ℂ g Ω)
    (hb : BijOn g Ω H) {z w : ℂ} (hz : z ∈ Ω) (hw : w ∈ Ω) {s : ℝ} (hs : 0 < s) (hd : infDist z Ωᶜ ≤ s)
    (hzw : 4 * s ≤ ‖z - w‖) : pairR (g z) (g w) ≤ 2 * (s / ‖z - w‖) ^ (1 / 2 : ℝ) := by
  obtain ⟨ψ, hψb, hψd, hψg, -⟩ := exists_inverse hΩ hg hb
  set Z := g z with hZd
  set W := g w with hWd
  have hZ : Z ∈ H := hb.mapsTo hz
  have hW : W ∈ H := hb.mapsTo hw
  have hZ' : 0 < Z.im := hZ
  have hW' : 0 < W.im := hW
  have hD : 0 < ‖z - w‖ := lt_of_lt_of_le (by linarith) hzw
  have hZW : Z ≠ W := by
    intro h
    have : z = w := hb.injOn hz hw h
    rw [this, sub_self, norm_zero] at hD
    exact lt_irrefl _ hD
  have hc0 : W - conj Z ≠ 0 := by
    intro h
    have := congrArg im h
    simp at this
    linarith
  set ξ₀ : ℂ := (W - Z) / (W - conj Z) with hξd
  have hξ0 : ξ₀ ≠ 0 := div_ne_zero (sub_ne_zero.2 hZW.symm) hc0
  have hc : ‖W - conj Z‖ = ‖Z - conj W‖ := by
    rw [← norm_conj (W - conj Z), map_sub, conj_conj, norm_sub_rev]
  have hcpos : 0 < ‖Z - conj W‖ := hc ▸ norm_pos_iff.2 hc0
  have hρ : ‖ξ₀‖ = pairRho Z W := by
    rw [hξd, norm_div, norm_sub_rev, hc, pairRho]
  have hkey : ‖Z - conj W‖ ^ 2 - ‖Z - W‖ ^ 2 = 4 * Z.im * W.im := by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq]
    simp only [normSq_apply, sub_re, sub_im, conj_re, conj_im]
    ring
  have hlt : ‖Z - W‖ < ‖Z - conj W‖ := by
    have : ‖Z - W‖ ^ 2 < ‖Z - conj W‖ ^ 2 := by nlinarith [mul_pos hZ' hW']
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  have hρ1 : ‖ξ₀‖ < 1 := by rw [hρ, pairRho, div_lt_one hcpos]; exact hlt
  have hW_eq : toH Z ξ₀ = W := by
    have h1 := one_sub_ne_zero_of_norm_lt hρ1
    rw [toH, div_eq_iff h1, hξd]
    field_simp
    ring
  have hψZ : ψ Z = z := hψg hz
  have hψW : ψ W = w := hψg hw
  have hgr := norm_sub_le_growth hΩc hψd hψb hZ hρ1 hξ0 (s := s) (by rw [hψZ]; exact hd)
  rw [hW_eq, hψZ, hψW, norm_sub_rev] at hgr
  set ρ := ‖ξ₀‖ with hρd
  have hρ0 : 0 < ρ := norm_pos_iff.2 hξ0
  have h1ρ : 0 < 1 - ρ := by linarith
  set q := (1 + ρ) / (1 - ρ) with hqd
  have hqρ : q * (1 - ρ) = 1 + ρ := by rw [hqd]; field_simp
  have hq0 : 0 < q := div_pos (by linarith) h1ρ
  have hq5 : ‖z - w‖ + s ≤ s * q ^ 2 := by linarith
  have hq2 : 5 ≤ q ^ 2 := by
    have : s * 5 ≤ s * q ^ 2 := by linarith
    exact le_of_mul_le_mul_left this hs
  have hρ3 : 1 / 3 ≤ ρ := by
    by_contra h
    push Not at h
    have : q < 2 := by rw [hqd, div_lt_iff₀ h1ρ]; linarith
    nlinarith
  have h2 : ‖z - w‖ * (1 - ρ) ^ 2 ≤ 4 * s := by
    have h3 : ‖z - w‖ * (1 - ρ) ^ 2 ≤ s * q ^ 2 * (1 - ρ) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    have h4 : s * q ^ 2 * (1 - ρ) ^ 2 = s * (1 + ρ) ^ 2 := by rw [← hqρ]; ring
    have h5 : (1 + ρ) ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h5 hs.le]
  have h6 : 1 - ρ ≤ 2 * Real.sqrt (s / ‖z - w‖) := by
    have h7 : (1 - ρ) ^ 2 ≤ (2 * Real.sqrt (s / ‖z - w‖)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (div_nonneg hs.le hD.le), ← mul_div_assoc, le_div_iff₀ hD]
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) h7
  have hR : pairR Z W = (1 - ρ ^ 2) / (4 * ρ) := by
    have h8 : ρ = ‖Z - W‖ / ‖Z - conj W‖ := hρ
    have h9 : 0 < ‖Z - W‖ := norm_pos_iff.2 (sub_ne_zero.2 hZW)
    rw [pairR, h8]
    field_simp
    linear_combination -hkey
  rw [← Real.sqrt_eq_rpow, hR]
  refine le_trans ?_ h6
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_nonneg h1ρ.le (show 0 ≤ 3 * ρ - 1 by linarith)]

/-! ### The product of the two sines -/

theorem sine_mul_le {Z W : ℂ} (hZ : 0 < Z.im) (hW : 0 < W.im) (hne : Z ≠ W) :
    sine Z * sine W ≤ 4 * pairR Z W * max (‖Z‖ / ‖W‖) (‖W‖ / ‖Z‖) := by
  have hZ0 : 0 < ‖Z‖ := norm_pos_iff.2 fun h => by rw [h] at hZ; simp at hZ
  have hW0 : 0 < ‖W‖ := norm_pos_iff.2 fun h => by rw [h] at hW; simp at hW
  have h1 : 0 < ‖Z - W‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h2 : 0 < ‖Z - conj W‖ := by
    refine norm_pos_iff.2 fun h => ?_
    have := congrArg im h
    simp at this
    linarith
  set x := ‖Z‖ with hx
  set y := ‖W‖ with hy
  have h3 : ‖Z - W‖ ≤ x + y := norm_sub_le _ _
  have h4 : ‖Z - conj W‖ ≤ x + y := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_conj]
  have h5 : Z.im * W.im / (x + y) ^ 2 ≤ pairR Z W := by
    rw [pairR, sq]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (mul_le_mul h3 h4 h2.le (by positivity))
  have h6 : (x + y) ^ 2 ≤ 4 * max (x / y) (y / x) * (x * y) := by
    rcases le_total x y with h | h
    · have h7 : y / x * (x * y) = y ^ 2 := by field_simp
      have h8 := mul_le_mul_of_nonneg_right (le_max_right (x / y) (y / x)) (mul_pos hZ0 hW0).le
      nlinarith
    · have h7 : x / y * (x * y) = x ^ 2 := by field_simp
      have h8 := mul_le_mul_of_nonneg_right (le_max_left (x / y) (y / x)) (mul_pos hZ0 hW0).le
      nlinarith
  have hR0 : 0 ≤ pairR Z W := le_trans (by positivity) h5
  rw [sine, sine, ← hx, ← hy, div_mul_div_comm, div_le_iff₀ (mul_pos hZ0 hW0)]
  have h9 := (div_le_iff₀ (show 0 < (x + y) ^ 2 by positivity)).1 h5
  nlinarith [mul_le_mul_of_nonneg_left h6 hR0]

end MoT.N23.C4Sine
