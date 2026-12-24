/- Comparing two curves from their records.

Two proper, onto curves in the plane with the same pairs of equal times differ by a homeomorphism of
the plane. It is holomorphic on the interior of the image of an interval whose records agree: there
it is the composition of one disk chart with the inverse of the other. Off the finitely many boundary
sets of a partition of time this covers every point away from the images of the other intervals, and
local removability does the rest. If all records agree it is an injective entire function, hence
affine. -/
import MoT.Sec23Words
import MoT.Anc12Def

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology Metric Bornology MoT.Sec23 MoT.Anc

namespace MoT.Pf.S23_T4

/-- If the records of one interval agree, the map is holomorphic on the interior of its image. -/
theorem t23_4_interval {ι : Type*} (q : ι → ℝ) (hq : DenseRange q) (a b : ℝ) (η η' : ℝ → ℂ)
    (hc : Continuous η) (U : ℂ ≃ₜ ℂ) (hU : ∀ s, U (η s) = η' s)
    (hsc : ∀ x ∈ interior (η '' Icc a b),
      IsSimplyConnected (connectedComponentIn (interior (η '' Icc a b)) x))
    (h : intervalRec q a b η = intervalRec q a b η') :
    DifferentiableOn ℂ U (interior (η '' Icc a b)) := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  set I := interior (η '' Icc a b) with hI
  set V := connectedComponentIn I x with hV
  have hVo : IsOpen V := isOpen_interior.connectedComponentIn
  have hxV : x ∈ V := mem_connectedComponentIn hx
  have hVc : IsConnected V := isConnected_connectedComponentIn_iff.2 hx
  have hVim : V ⊆ η '' Icc a b := (connectedComponentIn_subset _ _).trans interior_subset
  have hKc : IsCompact (η '' Icc a b) := isCompact_Icc.image hc
  have hVne : V ≠ univ := by
    intro h0
    have : η '' Icc a b = univ := eq_univ_of_univ_subset (h0 ▸ hVim)
    exact NoncompactSpace.noncompact_univ (X := ℂ) (this ▸ hKc)
  have hVinf : V.Infinite := infinite_of_mem_nhds x (hVo.mem_nhds hxV)
  have hab : a < b := by
    by_contra hab
    exact hVinf (((subsingleton_Icc_of_ge (not_lt.1 hab)).image η).anti hVim).finite
  set S : Set ι := {k | q k ∈ Ioo a b ∧ η (q k) ∈ V} with hS
  set T : Set ℂ := (fun k => η (q k)) '' S with hT
  have hTV : T ⊆ V := by
    rintro _ ⟨k, hk, rfl⟩
    exact hk.2
  have hVT : V ⊆ closure T := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := hVim hz
    set O := η ⁻¹' V ∩ Ioo a b with hO
    have hOo : IsOpen O := (hVo.preimage hc).inter isOpen_Ioo
    have h1 : s ∈ closure O := by
      refine (hVo.preimage hc).inter_closure ⟨hz, ?_⟩
      rwa [closure_Ioo hab.ne]
    have h2 : O ⊆ closure (O ∩ range q) := Dense.open_subset_closure_inter hq hOo
    have h3 : s ∈ closure (O ∩ range q) := closure_minimal h2 isClosed_closure h1
    have h4 : η '' (O ∩ range q) ⊆ T := by
      rintro _ ⟨_, ⟨hu, k, rfl⟩, rfl⟩
      exact ⟨k, ⟨hu.2, hu.1⟩, rfl⟩
    exact closure_mono h4 (image_closure_subset_closure_image hc (mem_image_of_mem η h3))
  obtain ⟨p₁, ⟨i, hi, rfl⟩, p₂, ⟨j, hj, rfl⟩, hne⟩ : T.Nontrivial := by
    rw [← not_subsingleton_iff]
    intro hsub
    have : T.Finite := hsub.finite
    rw [this.isClosed.closure_eq] at hVT
    exact hVinf (this.subset hVT)
  have hVi : V = connectedComponentIn I (η (q i)) := connectedComponentIn_eq hi.2
  have hiI : η (q i) ∈ I := connectedComponentIn_subset _ _ hi.2
  set V' : Set ℂ := U '' V with hV'
  have hcomp : η ∘ id = η := rfl
  have himg : U '' (η '' Icc a b) = η' '' Icc a b := by
    rw [image_image]
    exact image_congr fun s _ => hU s
  have hV'i : V' = connectedComponentIn (interior (η' '' Icc a b)) (η' (q i)) := by
    rw [hV', hVi, U.image_connectedComponentIn hiI, hI, U.image_interior, himg, hU]
  have hiV' : η' (q i) ∈ V' := hU (q i) ▸ mem_image_of_mem U hi.2
  have hjV' : η' (q j) ∈ V' := hU (q j) ▸ mem_image_of_mem U hj.2
  obtain ⟨φ, hφ⟩ := exists_chart_of_isSimplyConnected hVo hVc (hsc x hx) hVne hi.2 hj.2 hne.symm
  have hV'ne : V' ≠ univ := by
    intro h0
    refine hVne (eq_univ_of_forall fun z => ?_)
    have : U z ∈ V' := h0 ▸ mem_univ _
    obtain ⟨w, hw, hwz⟩ := this
    exact U.injective hwz ▸ hw
  have hne' : η' (q j) ≠ η' (q i) := by
    rw [← hU, ← hU]
    exact U.injective.ne hne.symm
  obtain ⟨φ', hφ'⟩ := exists_chart_of_isSimplyConnected (U.isOpen_image.2 hVo)
    (hVc.image U U.continuous.continuousOn) (U.isSimplyConnected_image.2 (hsc x hx)) hV'ne
    hiV' hjV' hne'
  obtain ⟨hφd, hφi, hφim, -, -⟩ := id hφ
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hφd hφi with he
  have hed : DifferentiableOn ℂ e.symm V := by
    rw [← hφim]; exact QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hφd hφi
  have hmaps : MapsTo e.symm V (ball 0 1) := by
    intro z hz
    rw [← hφim] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rwa [he, QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hφd hφi hw]
  set F : ℂ → ℂ := φ' ∘ e.symm with hF
  have hFd : DifferentiableOn ℂ F V := hφ'.1.comp hed hmaps
  have hFU : EqOn U F T := by
    rintro _ ⟨k, hk, rfl⟩
    have hkV' : η' (q k) ∈ V' := hU (q k) ▸ mem_image_of_mem U hk.2
    have h0 := congrFun h (i, j, k)
    simp only [intervalRec] at h0
    have hm : q i ∈ Ioo a b ∧ q j ∈ Ioo a b ∧ q k ∈ Ioo a b := ⟨hi.1, hj.1, hk.1⟩
    rw [ite_eq_left hm, ite_eq_left hm, ← hI, ← hVi, ← hV'i, recValue_of_chart hφ hk.2,
      recValue_of_chart hφ' hkV', OnePoint.coe_eq_coe] at h0
    have hz : ∃ w ∈ ball (0 : ℂ) 1, φ w = η (q k) := by
      have := hk.2; rwa [← hφim] at this
    have hz' : ∃ w ∈ ball (0 : ℂ) 1, φ' w = η' (q k) := by
      have : η' (q k) ∈ U '' V := hkV'
      rwa [← hφ'.2.2.1] at this
    have h1 : e.symm (η (q k)) = Function.invFunOn φ (ball 0 1) (η (q k)) := by
      conv_lhs => rw [← Function.invFunOn_eq hz]
      exact QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hφd hφi
        (Function.invFunOn_mem hz)
    rw [hF, Function.comp_apply, h1, h0, Function.invFunOn_eq hz', hU]
  have heq : EqOn U F V :=
    hFU.of_subset_closure U.continuous.continuousOn hFd.continuousOn hTV hVT
  exact (hFd.differentiableAt (hVo.mem_nhds hxV)).congr_of_eventuallyEq
    (heq.eventuallyEq_of_mem (hVo.mem_nhds hxV))

/-- A proper curve is a closed map. -/
theorem isClosedMap_curve {η : ℝ → ℂ} (hc : Continuous η)
    (hp : Tendsto η (cocompact ℝ) (cocompact ℂ)) : IsClosedMap η :=
  (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hp⟩).isClosedMap

/-- Two proper onto curves with the same pairs of equal times differ by a homeomorphism. -/
theorem exists_homeo (η η' : ℝ → ℂ) (hc : Continuous η) (hc' : Continuous η')
    (hp : Tendsto η (cocompact ℝ) (cocompact ℂ)) (hp' : Tendsto η' (cocompact ℝ) (cocompact ℂ))
    (hs : Function.Surjective η) (hs' : Function.Surjective η')
    (hf : ∀ s t, η s = η t ↔ η' s = η' t) : ∃ U : ℂ ≃ₜ ℂ, ∀ s, U (η s) = η' s := by
  set g := Function.surjInv hs with hg
  set g' := Function.surjInv hs' with hg'
  have e1 : ∀ z, η (g z) = z := Function.surjInv_eq hs
  have e2 : ∀ z, η' (g' z) = z := Function.surjInv_eq hs'
  have k1 : ∀ s, η' (g (η s)) = η' s := fun s => (hf _ _).1 (e1 _)
  have k2 : ∀ s, η (g' (η' s)) = η s := fun s => (hf _ _).2 (e2 _)
  have c1 : Continuous fun z => η' (g z) := by
    refine continuous_iff_isClosed.2 fun K hK => ?_
    have : (fun z => η' (g z)) ⁻¹' K = η '' (η' ⁻¹' K) := by
      ext z
      constructor
      · intro hz
        exact ⟨g z, hz, e1 z⟩
      · rintro ⟨s, hs0, rfl⟩
        rw [mem_preimage, k1]; exact hs0
    rw [this]
    exact isClosedMap_curve hc hp _ (hK.preimage hc')
  have c2 : Continuous fun z => η (g' z) := by
    refine continuous_iff_isClosed.2 fun K hK => ?_
    have : (fun z => η (g' z)) ⁻¹' K = η' '' (η ⁻¹' K) := by
      ext z
      constructor
      · intro hz
        exact ⟨g' z, hz, e2 z⟩
      · rintro ⟨s, hs0, rfl⟩
        rw [mem_preimage, k2]; exact hs0
    rw [this]
    exact isClosedMap_curve hc' hp' _ (hK.preimage hc)
  refine ⟨⟨⟨fun z => η' (g z), fun z => η (g' z), fun z => ?_, fun z => ?_⟩, c1, c2⟩, k1⟩
  · change η (g' (η' (g z))) = z
    rw [k2, e1]
  · change η' (g (η (g' z))) = z
    rw [k1, e2]

/-- Near each point of the interior of the past lies the interior of a finite stretch of it. -/
theorem past_interior {η : ℝ → ℂ} (hc : Continuous η)
    (hp : Tendsto η (cocompact ℝ) (cocompact ℂ)) (a : ℝ) {z : ℂ}
    (hz : z ∈ interior (η '' Iic a)) : ∃ n : ℕ, z ∈ interior (η '' Icc (a - (n + 1)) a) := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have hK : IsCompact (η ⁻¹' closedBall z r) :=
    (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hp⟩).isCompact_preimage (isCompact_closedBall z r)
  obtain ⟨m, hm⟩ := hK.bddBelow
  obtain ⟨n, hn⟩ := exists_nat_ge (a - m)
  refine ⟨n, mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds z hr) ?_)⟩
  intro y hy
  obtain ⟨u, hu, rfl⟩ := hsub hy
  have := hm (show u ∈ η ⁻¹' closedBall z r from hy)
  exact ⟨u, ⟨by linarith, hu⟩, rfl⟩

/-- Near each point of the interior of the future lies the interior of a finite stretch of it. -/
theorem future_interior {η : ℝ → ℂ} (hc : Continuous η)
    (hp : Tendsto η (cocompact ℝ) (cocompact ℂ)) (b : ℝ) {z : ℂ}
    (hz : z ∈ interior (η '' Ici b)) : ∃ n : ℕ, z ∈ interior (η '' Icc b (b + (n + 1))) := by
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hz)
  have hK : IsCompact (η ⁻¹' closedBall z r) :=
    (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hp⟩).isCompact_preimage (isCompact_closedBall z r)
  obtain ⟨m, hm⟩ := hK.bddAbove
  obtain ⟨n, hn⟩ := exists_nat_ge (m - b)
  refine ⟨n, mem_interior_iff_mem_nhds.2 (mem_of_superset (closedBall_mem_nhds z hr) ?_)⟩
  intro y hy
  obtain ⟨u, hu, rfl⟩ := hsub hy
  have := hm (show u ∈ η ⁻¹' closedBall z r from hy)
  exact ⟨u, ⟨hu, by linarith⟩, rfl⟩

/-- An entire homeomorphism of the plane is affine. -/
theorem affine_of_entire (U : ℂ ≃ₜ ℂ) (hU : Differentiable ℂ U) :
    ∃ c d : ℂ, c ≠ 0 ∧ ∀ z, U z = c * z + d := by
  set h : ℂ → ℂ := fun w => if w = 0 then 0 else (U w⁻¹ - U 0)⁻¹ with hh
  have h0 : h 0 = 0 := if_pos rfl
  have hw0 : ∀ w : ℂ, w ≠ 0 → h w = (U w⁻¹ - U 0)⁻¹ := fun w hw => if_neg hw
  have ne : ∀ w : ℂ, w ≠ 0 → U w⁻¹ - U 0 ≠ 0 := fun w hw =>
    sub_ne_zero.2 (U.injective.ne (inv_ne_zero hw))
  have hd : ∀ w : ℂ, w ≠ 0 → DifferentiableAt ℂ h w := by
    intro w hw
    have h1 : DifferentiableAt ℂ (fun w : ℂ => (U w⁻¹ - U 0)⁻¹) w :=
      (((hU _).comp w (differentiableAt_inv hw)).sub_const _).inv (ne w hw)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw] with v hv using hw0 v hv
  have hcont : ContinuousAt h 0 := by
    rw [continuousAt_iff_punctured_nhds, h0]
    have h1 : Tendsto (fun w : ℂ => U w⁻¹) (𝓝[≠] 0) (cobounded ℂ) := by
      have hUc : Tendsto U (cobounded ℂ) (cobounded ℂ) := by
        rw [cobounded_eq_cocompact]; exact U.isClosedEmbedding.tendsto_cocompact
      exact hUc.comp tendsto_inv₀_nhdsNE_zero
    have h2 : Tendsto (fun z : ℂ => z - U 0) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      refine tendsto_atTop_mono (fun z => norm_sub_norm_le z (U 0)) ?_
      exact tendsto_atTop_add_const_right _ _ tendsto_norm_cobounded_atTop
    refine (tendsto_inv₀_cobounded.comp (h2.comp h1)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw using (hw0 w hw).symm
  have hhd : DifferentiableOn ℂ h univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff univ_mem).1
      ⟨fun w hw => (hd w hw.2).differentiableWithinAt, hcont⟩
  have hinj : InjOn h univ := by
    intro w _ v _ hwv
    by_cases hw : w = 0
    · by_cases hv : v = 0
      · rw [hw, hv]
      · rw [hw, h0, hw0 v hv] at hwv
        exact absurd (inv_eq_zero.1 hwv.symm) (ne v hv)
    · by_cases hv : v = 0
      · rw [hv, h0, hw0 w hw] at hwv
        exact absurd (inv_eq_zero.1 hwv) (ne w hw)
      · rw [hw0 w hw, hw0 v hv, inv_inj, sub_left_inj] at hwv
        exact inv_injective (U.injective hwv)
  have hk : deriv h 0 ≠ 0 :=
    QuantumZipper.CA.deriv_ne_zero_of_injOn isOpen_univ hhd hinj (mem_univ _)
  set k := deriv h 0 with hkd
  have hsl : Tendsto (slope h 0) (𝓝[≠] 0) (𝓝 k) :=
    (hhd.differentiableAt univ_mem).hasDerivAt.tendsto_slope
  have hk2 : (0 : ℝ) < ‖k‖ / 2 := by positivity
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ‖k‖ / 2 < ‖slope h 0 w‖ :=
    hsl.norm.eventually_const_lt (by linarith [norm_pos_iff.2 hk])
  set g := dslope U 0 with hg
  have hgd : Differentiable ℂ g := differentiableOn_univ.1
    ((Complex.differentiableOn_dslope univ_mem).2 hU.differentiableOn)
  have hbig : ∀ᶠ z in cobounded ℂ, ‖g z‖ ≤ (‖k‖ / 2)⁻¹ := by
    filter_upwards [tendsto_inv₀_cobounded'.eventually hev,
      tendsto_inv₀_cobounded'.eventually (self_mem_nhdsWithin (a := (0 : ℂ)) (s := {0}ᶜ))]
      with z hz hz0
    have hz' : z ≠ 0 := fun h' => hz0 (by simp [h'])
    have h1 : slope h 0 z⁻¹ = z * (U z - U 0)⁻¹ := by
      rw [slope_def_field, hw0 _ (inv_ne_zero hz'), h0, inv_inv, sub_zero, sub_zero,
        div_inv_eq_mul, mul_comm]
    have h2 : g z = (slope h 0 z⁻¹)⁻¹ := by
      rw [hg, dslope_of_ne _ hz', slope_def_field, sub_zero, h1, mul_inv, inv_inv,
        div_eq_inv_mul]
    rw [h2, norm_inv]
    exact inv_anti₀ hk2 hz.le
  have hbdd : IsBounded (range g) := by
    rw [cobounded_eq_cocompact] at hbig
    obtain ⟨K, hK, hKs⟩ := mem_cocompact.1 hbig
    refine ((hK.image hgd.continuous).isBounded.union
      (isBounded_closedBall (x := (0 : ℂ)) (r := (‖k‖ / 2)⁻¹))).subset ?_
    rintro _ ⟨z, rfl⟩
    by_cases hz : z ∈ K
    · exact Or.inl (mem_image_of_mem g hz)
    · exact Or.inr (mem_closedBall_zero_iff.2 (hKs hz))
  obtain ⟨c, hc⟩ := hgd.exists_const_forall_eq_of_bounded hbdd
  have hform : ∀ z, U z = c * z + U 0 := by
    intro z
    have := sub_smul_dslope U 0 z
    rw [← hg, hc z, sub_zero, smul_eq_mul] at this
    rw [mul_comm, this, sub_add_cancel]
  refine ⟨c, U 0, fun h' => ?_, hform⟩
  have : U 1 = U 0 := by rw [hform 1, h', zero_mul, zero_add]
  exact one_ne_zero (U.injective this)

/-- There is a homeomorphism from the first curve to the second, holomorphic off the images of the
intervals whose records differ. -/
theorem t23_4 {ι : Type*} (q : ι → ℝ) (hq : DenseRange q) (η η' : ℝ → ℂ)
    (hc : Continuous η) (hc' : Continuous η')
    (hp : Tendsto η (cocompact ℝ) (cocompact ℂ)) (hp' : Tendsto η' (cocompact ℝ) (cocompact ℂ))
    (hs : Function.Surjective η) (hs' : Function.Surjective η')
    (hf : ∀ s t, η s = η t ↔ η' s = η' t)
    (hsc : ∀ a b, ∀ x ∈ interior (η '' Icc a b),
      IsSimplyConnected (connectedComponentIn (interior (η '' Icc a b)) x))
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hrem : ∀ i, LocRemHomeo {η (t i)}ᶜ (η '' Iic (t i) ∩ η '' Ici (t i))) :
    ∃ U : ℂ ≃ₜ ℂ, (∀ s, U (η s) = η' s) ∧
      ∀ (past fut : Prop) (N : Set (Fin n)),
        (¬ past → pastRec q (t 0) η = pastRec q (t 0) η') →
        (¬ fut → futureRec q (t (Fin.last n)) η = futureRec q (t (Fin.last n)) η') →
        (∀ i ∉ N, intervalRec q (t i.castSucc) (t i.succ) η =
          intervalRec q (t i.castSucc) (t i.succ) η') →
        DifferentiableOn ℂ U {z | (past → z ∉ η '' Iic (t 0)) ∧
          (fut → z ∉ η '' Ici (t (Fin.last n))) ∧ ∀ i ∈ N, z ∉ η '' Icc (t i.castSucc) (t i.succ)} := by
  obtain ⟨U, hU⟩ := exists_homeo η η' hc hc' hp hp' hs hs' hf
  refine ⟨U, hU, fun past fut N hpast hfut hfin => ?_⟩
  set Ω : Set ℂ := {z | (past → z ∉ η '' Iic (t 0)) ∧
    (fut → z ∉ η '' Ici (t (Fin.last n))) ∧ ∀ i ∈ N, z ∉ η '' Icc (t i.castSucc) (t i.succ)}
    with hΩ
  have hcm := isClosedMap_curve hc hp
  set Γ : Fin (n + 1) → Set ℂ := fun i => η '' Iic (t i) ∩ η '' Ici (t i) with hΓ
  have hΓc : ∀ i, IsClosed (Γ i) := fun i => (hcm _ isClosed_Iic).inter (hcm _ isClosed_Ici)
  have hΩo : IsOpen Ω := by
    have key : ∀ (P : Prop) (A : Set ℂ), IsClosed A → IsOpen {z : ℂ | P → z ∉ A} := by
      intro P A hA
      by_cases h : P
      · simp only [h, true_implies]; exact hA.isOpen_compl
      · simp only [h, false_implies, setOf_true, isOpen_univ]
    have h3 : IsOpen {z : ℂ | ∀ i ∈ N, z ∉ η '' Icc (t i.castSucc) (t i.succ)} := by
      have : {z : ℂ | ∀ i ∈ N, z ∉ η '' Icc (t i.castSucc) (t i.succ)} =
          ⋂ i, {z : ℂ | i ∈ N → z ∉ η '' Icc (t i.castSucc) (t i.succ)} := by
        ext z; simp only [mem_iInter, mem_ofPred_eq]
      rw [this]
      exact isOpen_iInter_of_finite fun i => key _ _ (hcm _ isClosed_Icc)
    exact (key past _ (hcm _ isClosed_Iic)).inter ((key fut _ (hcm _ isClosed_Ici)).inter h3)
  -- off the boundary sets
  have hoff : DifferentiableOn ℂ U (Ω \ ⋃ i, Γ i) := by
    rintro z ⟨hzΩ, hzΓ⟩
    refine DifferentiableAt.differentiableWithinAt ?_
    rw [mem_iUnion, not_exists] at hzΓ
    obtain ⟨s, rfl⟩ := hs z
    rcases le_or_gt s (t 0) with h1 | h1
    · have hz1 : η s ∈ η '' Iic (t 0) := mem_image_of_mem η h1
      have hrec := hpast fun h => hzΩ.1 h hz1
      have hint : η s ∈ interior (η '' Iic (t 0)) := by
        refine mem_interior.2 ⟨(η '' Ici (t 0))ᶜ, fun y hy => ?_,
          (hcm _ isClosed_Ici).isOpen_compl, fun h => hzΓ 0 ⟨hz1, h⟩⟩
        obtain ⟨u, rfl⟩ := hs y
        have hu : u ≤ t 0 := le_of_not_ge fun h => hy (mem_image_of_mem η (mem_Ici.2 h))
        exact mem_image_of_mem η (mem_Iic.2 hu)
      obtain ⟨m, hm⟩ := past_interior hc hp _ hint
      exact (t23_4_interval q hq _ _ η η' hc U hU (hsc _ _) (congrFun hrec m)).differentiableAt
        (isOpen_interior.mem_nhds hm)
    rcases le_or_gt (t (Fin.last n)) s with h2 | h2
    · have hz1 : η s ∈ η '' Ici (t (Fin.last n)) := mem_image_of_mem η h2
      have hrec := hfut fun h => hzΩ.2.1 h hz1
      have hint : η s ∈ interior (η '' Ici (t (Fin.last n))) := by
        refine mem_interior.2 ⟨(η '' Iic (t (Fin.last n)))ᶜ, fun y hy => ?_,
          (hcm _ isClosed_Iic).isOpen_compl, fun h => hzΓ (Fin.last n) ⟨h, hz1⟩⟩
        obtain ⟨u, rfl⟩ := hs y
        have hu : t (Fin.last n) ≤ u :=
          le_of_not_ge fun h => hy (mem_image_of_mem η (mem_Iic.2 h))
        exact mem_image_of_mem η (mem_Ici.2 hu)
      obtain ⟨m, hm⟩ := future_interior hc hp _ hint
      exact (t23_4_interval q hq _ _ η η' hc U hU (hsc _ _) (congrFun hrec m)).differentiableAt
        (isOpen_interior.mem_nhds hm)
    obtain ⟨i, hi1, hi2⟩ : ∃ i : Fin n, t i.castSucc ≤ s ∧ s ≤ t i.succ := by
      classical
      set A := Finset.univ.filter fun j : Fin (n + 1) => t j ≤ s with hA
      have hAne : A.Nonempty := ⟨0, by simp [hA, h1.le]⟩
      set m := A.max' hAne with hm
      have hms : t m ≤ s := (Finset.mem_filter.1 (A.max'_mem hAne)).2
      have hml : m ≠ Fin.last n := fun h => (not_le.2 h2) (h ▸ hms)
      obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.2 hml
      refine ⟨i, hi ▸ hms, le_of_not_ge fun h => ?_⟩
      have h3 : i.succ ≤ m := A.le_max' _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [← hi] at h3
      exact (not_le.2 (Fin.castSucc_lt_succ (i := i))) h3
    have hz1 : η s ∈ η '' Icc (t i.castSucc) (t i.succ) := mem_image_of_mem η ⟨hi1, hi2⟩
    have hrec := hfin i fun h => hzΩ.2.2 i h hz1
    have hL : η s ∉ η '' Iic (t i.castSucc) := fun h =>
      hzΓ i.castSucc ⟨h, image_mono (fun u hu => hu.1) hz1⟩
    have hR : η s ∉ η '' Ici (t i.succ) := fun h =>
      hzΓ i.succ ⟨image_mono (fun u hu => hu.2) hz1, h⟩
    have hint : η s ∈ interior (η '' Icc (t i.castSucc) (t i.succ)) := by
      refine mem_interior.2 ⟨(η '' Iic (t i.castSucc))ᶜ ∩ (η '' Ici (t i.succ))ᶜ, ?_,
        (hcm _ isClosed_Iic).isOpen_compl.inter (hcm _ isClosed_Ici).isOpen_compl, hL, hR⟩
      rintro y ⟨hy1, hy2⟩
      obtain ⟨u, rfl⟩ := hs y
      have hu1 : t i.castSucc ≤ u :=
        le_of_not_ge fun h => hy1 (mem_image_of_mem η (mem_Iic.2 h))
      have hu2 : u ≤ t i.succ :=
        le_of_not_ge fun h => hy2 (mem_image_of_mem η (mem_Ici.2 h))
      exact mem_image_of_mem η (mem_Icc.2 ⟨hu1, hu2⟩)
    exact (t23_4_interval q hq _ _ η η' hc U hU (hsc _ _) hrec).differentiableAt
      (isOpen_interior.mem_nhds hint)
  -- the boundary sets are removed one at a time
  have hrm : ∀ S : Finset (Fin (n + 1)), DifferentiableOn ℂ U (Ω \ ⋃ i ∈ S, Γ i) →
      DifferentiableOn ℂ U Ω := by
    intro S
    induction S using Finset.induction_on with
    | empty => intro h; simpa using h
    | insert i S _ ih =>
      intro h
      refine ih ?_
      set W := Ω \ ⋃ j ∈ S, Γ j with hW
      have hWo : IsOpen W :=
        hΩo.sdiff (S.finite_toSet.isClosed_biUnion fun j _ => hΓc j)
      have hW' : DifferentiableOn ℂ U (W \ Γ i) := by
        refine h.mono fun z hz => ⟨hz.1.1, ?_⟩
        rw [Finset.set_biUnion_insert]
        exact fun h' => h'.elim hz.2 hz.1.2
      set p := η (t i) with hp0
      have h1 : DifferentiableOn ℂ U (W \ {p}) :=
        hrem i (W \ {p}) (fun z hz => hz.2) (hWo.sdiff isClosed_singleton)
          U U.continuous.continuousOn U.injective.injOn
          (hW'.mono fun z hz => ⟨hz.1.1, hz.2⟩)
      by_cases hpW : p ∈ W
      · exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
          (hWo.mem_nhds hpW)).1 ⟨h1, U.continuous.continuousAt⟩
      · rwa [sdiff_singleton_eq_self hpW] at h1
  refine hrm Finset.univ ?_
  simpa using hoff

/-- If all records agree, the two curves differ by an affine map. -/
theorem t23_4_affine {ι : Type*} (q : ι → ℝ) (hq : DenseRange q) (η η' : ℝ → ℂ)
    (hc : Continuous η) (hc' : Continuous η')
    (hp : Tendsto η (cocompact ℝ) (cocompact ℂ)) (hp' : Tendsto η' (cocompact ℝ) (cocompact ℂ))
    (hs : Function.Surjective η) (hs' : Function.Surjective η')
    (hf : ∀ s t, η s = η t ↔ η' s = η' t)
    (hsc : ∀ a b, ∀ x ∈ interior (η '' Icc a b),
      IsSimplyConnected (connectedComponentIn (interior (η '' Icc a b)) x))
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t)
    (hrem : ∀ i, LocRemHomeo {η (t i)}ᶜ (η '' Iic (t i) ∩ η '' Ici (t i)))
    (hpast : pastRec q (t 0) η = pastRec q (t 0) η')
    (hfut : futureRec q (t (Fin.last n)) η = futureRec q (t (Fin.last n)) η')
    (hfin : ∀ i : Fin n, intervalRec q (t i.castSucc) (t i.succ) η =
      intervalRec q (t i.castSucc) (t i.succ) η') :
    ∃ c d : ℂ, c ≠ 0 ∧ ∀ s, η' s = c * η s + d := by
  obtain ⟨U, hU, h⟩ := t23_4 q hq η η' hc hc' hp hp' hs hs' hf hsc t ht hrem
  have hd := h False False ∅ (fun _ => hpast) (fun _ => hfut) (fun i _ => hfin i)
  have : Differentiable ℂ U := differentiableOn_univ.1 (by simpa using hd)
  obtain ⟨c, d, hc0, hcd⟩ := affine_of_entire U this
  exact ⟨c, d, hc0, fun s => by rw [← hU, hcd]⟩

end MoT.Pf.S23_T4
