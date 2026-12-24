import MoT.Anc11Def
import MoT.Pf.S17_N4a
import MoT.Anc3Test
import MoT.Sk03JoinB

/-! # N17.4: the rooting identity in the plane

The area of the pinned field with an independent level, rooted at a point, is the model field turned at
that point. Proof: the rule of the area takes the level and `-γ log⁺` out of the measure; Campbell's formula
roots the point and leaves the density `1`; on the other side the change of chart by a translation is a
translation of the field, and the pinned field is invariant under translations modulo its constant, which the
level absorbs. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open LQGMetric LQGMetric.CircleAvg
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N4
open MoT.Anc

/-! ## Regular functions as fields -/

lemma locInt_log_sub (z : ℂ) : LocallyIntegrable (fun w : ℂ => Real.log ‖w - z‖) volume := by
  rw [locallyIntegrable_iff]
  intro k hk
  have h0 : IntegrableOn (fun v : ℂ => Real.log ‖v‖) ((fun w => w - z) '' k) volume :=
    QuantumZipper.K3.locallyIntegrable_log_norm.integrableOn_isCompact
      (hk.image (continuous_id.sub continuous_const))
  have h1 := ((measurePreserving_sub_right (volume : Measure ℂ) z).integrableOn_comp_preimage
    (Homeomorph.subRight z).measurableEmbedding (f := fun v : ℂ => Real.log ‖v‖)
    (s := (fun w => w - z) '' k)).2 h0
  have e : (fun w : ℂ => w - z) ⁻¹' ((fun w => w - z) '' k) = k :=
    preimage_image_eq k sub_left_injective
  rw [e] at h1
  exact h1

lemma int_mul_test {g : ℂ → ℝ} (hg : LocallyIntegrable g volume) (φ : Test (⊤ : Window)) :
    Integrable fun z => g z * φ z := by
  refine (hg.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport).congr
    (ae_of_all _ fun z => ?_)
  simp [mul_comm]

lemma regular_apply {g : ℂ → ℝ} (hg : LocallyIntegrable g volume) (φ : Test (⊤ : Window)) :
    regular ⊤ g φ = ∫ z, g z * φ z := by
  have H : ∃ h : Fld (⊤ : Window), ∀ φ : Test (⊤ : Window), h φ = ∫ z, g z * φ z := by
    refine ⟨Distribution.ofFun (⊤ : Window) g volume ⊤, fun ψ => ?_⟩
    rw [Distribution.ofFun_apply (hg.locallyIntegrableOn _)]
    exact integral_congr_ae (ae_of_all _ fun z => by simp [mul_comm])
  exact Classical.epsilon_spec H φ

lemma regular_add {f g : ℂ → ℝ} (hf : LocallyIntegrable f volume) (hg : LocallyIntegrable g volume) :
    regular ⊤ (fun w => f w + g w) = regular ⊤ f + regular ⊤ g := by
  refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
  show _ = regular ⊤ f φ + regular ⊤ g φ
  rw [regular_apply (g := fun w => f w + g w) (hf.add hg), regular_apply hf, regular_apply hg,
    ← integral_add (int_mul_test hf φ) (int_mul_test hg φ)]
  exact integral_congr_ae (ae_of_all _ fun z => by ring)

lemma locInt_const (c : ℝ) : LocallyIntegrable (fun _ : ℂ => c) volume := locallyIntegrable_const c

lemma shift_apply (h : Fld (⊤ : Window)) (c : ℝ) (φ : Test (⊤ : Window)) :
    shift h c φ = h φ + c * ∫ z, φ z := by
  show h φ + regular ⊤ (fun _ => c) φ = _
  rw [regular_apply (locInt_const c), integral_const_mul]

lemma measurable_shift : Measurable fun p : Fld (⊤ : Window) × ℝ => shift p.1 p.2 := by
  refine measurable_distOn_iff.2 fun φ => ?_
  simp_rw [shift_apply]
  exact ((measurable_distOn_apply φ).comp measurable_fst).add (measurable_snd.mul_const _)

/-! ## The area measure -/

lemma qArea_compact (γ : ℝ) (h : Fld (⊤ : Window)) {k : Set ℂ} (hk : IsCompact k) :
    qArea γ h k ≠ ⊤ := by
  unfold qArea
  split_ifs with H
  · exact (H.choose_spec.2.1 k hk (subset_univ _)).ne
  · simp

/-- A kernel on the plane with finite mass on the balls is s-finite. -/
lemma sfinite_of_balls {α : Type*} [MeasurableSpace α] (κ : Kernel α ℂ)
    (h : ∀ a n, κ a (Metric.closedBall 0 (n : ℕ)) ≠ ⊤) : IsSFiniteKernel κ := by
  set S : ℕ → Set ℂ := disjointed fun n : ℕ => Metric.closedBall (0 : ℂ) n with hS
  have hSm : ∀ n, MeasurableSet (S n) := fun n =>
    MeasurableSet.disjointed (fun _ => measurableSet_closedBall) n
  have hfin : ∀ a n, κ a (S n) ≠ ⊤ := fun a n =>
    ((measure_mono (disjointed_subset _ n)).trans_lt (h a n).lt_top).ne
  set A : ℕ × ℕ → Set α := fun i => {a | ⌊(κ a (S i.1)).toReal⌋₊ = i.2} with hA
  have hAm : ∀ i, MeasurableSet (A i) := fun i =>
    (Nat.measurable_floor.comp
      (Kernel.measurable_coe κ (hSm i.1)).ennreal_toReal) (measurableSet_singleton i.2)
  let η : ℕ × ℕ → Kernel α ℂ := fun i => Kernel.piecewise (hAm i) (κ.restrict (hSm i.1)) 0
  have hη : ∀ i a B, MeasurableSet B →
      η i a B = (A i).indicator (fun a => κ a (B ∩ S i.1)) a := by
    intro i a B hB
    simp only [η, Kernel.piecewise_apply, indicator]
    split_ifs
    · rw [Kernel.restrict_apply, Measure.restrict_apply hB]
    · simp
  have : ∀ i, IsFiniteKernel (η i) := by
    intro i
    refine ⟨⟨(i.2 : ℝ≥0∞) + 1, ENNReal.add_lt_top.2 ⟨ENNReal.natCast_lt_top _, ENNReal.one_lt_top⟩,
      fun a => ?_⟩⟩
    rw [hη i a univ MeasurableSet.univ, univ_inter]
    refine indicator_apply_le' (fun ha => ?_) fun _ => zero_le
    have h1 := Nat.lt_floor_add_one (κ a (S i.1)).toReal
    have h2 : ⌊(κ a (S i.1)).toReal⌋₊ = i.2 := ha
    rw [h2] at h1
    rw [← ENNReal.ofReal_toReal (hfin a i.1)]
    refine (ENNReal.ofReal_le_ofReal h1.le).trans_eq ?_
    rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have e : κ = Kernel.sum η := by
    refine Kernel.ext fun a => Measure.ext fun B hB => ?_
    rw [Kernel.sum_apply' _ _ hB]
    have h1 : ∑' i, η i a B = ∑' n, κ a (B ∩ S n) := by
      rw [ENNReal.tsum_prod']
      refine tsum_congr fun n => ?_
      rw [tsum_eq_single ⌊(κ a (S n)).toReal⌋₊]
      · rw [hη _ a B hB, indicator_of_mem (show a ∈ A (n, ⌊(κ a (S n)).toReal⌋₊) from rfl)]
      · intro k hk
        rw [hη _ a B hB, indicator_of_notMem]
        exact fun ha => hk (Eq.symm ha)
    rw [h1, ← measure_iUnion (fun i j hij => (disjoint_disjointed _ hij).mono inter_subset_right
      inter_subset_right) (fun n => hB.inter (hSm n)), ← inter_iUnion, iUnion_disjointed,
      Metric.iUnion_closedBall_nat, inter_univ]
  have : ∀ i, IsSFiniteKernel (η i) := fun i => by have := this i; infer_instance
  rw [e]; exact Kernel.isSFiniteKernel_sum

lemma qArea_add {γ : ℝ} {h : Fld (⊤ : Window)} (H : AreaRule γ ⊤ h) {u : ℂ → ℝ} (hu : Continuous u) :
    qArea γ (h + regular ⊤ u) =
      (qArea γ h).withDensity fun z => ENNReal.ofReal (Real.exp (γ * u z)) := by
  refine Measure.ext fun B hB => ?_
  have := (H u hu.continuousOn ⊤ id (conf_id ⊤)).2.2 B (fun _ _ => mem_univ _) hB
  rw [MoT.chg_id, image_id] at this
  rw [withDensity_apply _ hB]; exact this

lemma qArea_level {γ : ℝ} {h : Fld (⊤ : Window)} (H : AreaRule γ ⊤ h) {m : ℂ → ℝ} (hm : Continuous m)
    (c : ℝ) : qArea γ (h + regular ⊤ (fun w => c + m w)) =
      ENNReal.ofReal (Real.exp (γ * c)) • qArea γ (h + regular ⊤ m) := by
  rw [qArea_add H (u := fun w => c + m w) (continuous_const.add hm), qArea_add H hm,
    ← withDensity_smul]
  · congr 1
    funext z
    rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    ring_nf
  · exact ENNReal.measurable_ofReal.comp
      (Real.measurable_exp.comp (hm.measurable.const_mul _))

/-! ## The translation -/

lemma chg_translate (γ : ℝ) (z : ℂ) (h : Fld (⊤ : Window)) :
    chg γ ⊤ (fun w => w - z) h = affineComp 1 (-z) h := by
  have hc : corr γ (fun w => w - z) = fun _ => 0 := by
    funext w; simp [corr]
  have hd : ∀ w : ℂ, ‖deriv (fun v => v - z) w‖ ^ 2 = 1 := by simp
  have happ : ∀ φ : Test (⊤ : Window), affineComp 1 (-z) h φ = h (testAffinePull 1 (-z) φ) := by
    intro φ
    show ((1 : ℝ) ^ 2)⁻¹ * h (testAffinePull 1 (-z) φ) = _
    simp
  have hpull : ∀ (φ : Test (⊤ : Window)) (w : ℂ), testAffinePull 1 (-z) φ w = φ (w + z) := by
    intro φ w
    rw [testAffinePull_apply 1 (-z) one_ne_zero]
    simp
  have hex : PullAdd (U := ⊤) (V := ⊤) (fun w => w - z) (fun _ => 0) h (affineComp 1 (-z) h) := by
    intro φ
    refine ⟨testAffinePull 1 (-z) φ, fun w _ => ⟨w + z, mem_univ _, by simp⟩, fun w _ => ?_, ?_⟩
    · rw [hpull, hd, mul_one, sub_add_cancel]
    · simp [happ]
  have huniq : ∀ k, PullAdd (U := ⊤) (V := ⊤) (fun w => w - z) (fun _ => 0) h k →
      k = affineComp 1 (-z) h := by
    intro k hk
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    obtain ⟨ψ, -, h2, h3⟩ := hk φ
    have : ψ = testAffinePull 1 (-z) φ := by
      refine DFunLike.ext _ _ fun w => ?_
      have := h2 (w + z) (mem_univ _)
      beta_reduce at this
      rw [hd, mul_one, add_sub_cancel_right] at this
      rw [hpull, this]
    rw [h3, this, happ]; simp
  unfold chg
  rw [hc]
  unfold pullAdd
  exact huniq _ (Classical.epsilon_spec (p := fun k =>
    PullAdd (U := ⊤) (V := ⊤) (fun w => w - z) (fun _ => 0) h k) ⟨_, hex⟩)

end MoT.Pf.S17_N4

namespace MoT.S17
open MoT.Anc MoT.Pf.S17_N4

/-- **N17.4**, rooting identity: the area of the pinned field with an independent level, rooted at a point,
is the model field turned at that point. -/
theorem n17_4 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (F : PlaneField × ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
        ∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)), z)
          ∂qArea γ (G + regular ⊤ (fun w => c - γ * Real.log (max ‖w‖ 1)))
          ∂gaussField ⊤ (S03F1.pinKer S03F1.kerC S03F1.circ) =
      ∫⁻ z : ℂ, ∫⁻ c : ℝ, ∫⁻ h, F (chg γ ⊤ (fun w => w - z) (shift h c), z) ∂modelC γ := by
  set μ : Measure (Fld (⊤ : Window)) := gaussField ⊤ K with hμ
  change (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
      ∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * logPl w), z)
        ∂qArea γ (G + regular ⊤ (fun w => c - γ * logPl w)) ∂μ) = _
  set m : ℂ → ℝ := fun w => -(γ * logPl w) with hm
  set ℓ : ℂ → ℂ → ℝ := fun z w => -γ * Real.log ‖w - z‖ with hℓ
  have hmc : Continuous m := (continuous_lp.const_mul γ).neg
  have hmL : LocallyIntegrable m volume := hmc.locallyIntegrable
  have hℓL : ∀ z, LocallyIntegrable (ℓ z) volume := fun z => (locInt_log_sub z).smul (-γ)
  -- the class of the pinned field
  have hloc : LocGFF ⊤ μ :=
    (MoT.Sk03.text_fields hγ).1 ⊤ S03F1.kerC S03F1.circ S03F1.Flat.plane isPin_circ
  have hrule : ∀ᵐ G ∂μ, AreaRule γ ⊤ G := (MoT.Sk03.lem3_1 hγ).1 ⊤ μ hloc
  have hqm : Measurable (qArea γ : Fld (⊤ : Window) → Measure ℂ) := (MoT.Sk03.lem3_1 hγ).2.2.1 ⊤
  have := isGauss_K.1
  rw [← hμ] at this
  -- the area as a kernel
  have hadd : Measurable fun G : Fld (⊤ : Window) => G + regular ⊤ m :=
    IGBlueprint.Lib.N25_2.measurable_add_fld _
  let κ : Kernel (Fld (⊤ : Window)) ℂ := ⟨fun G => qArea γ (G + regular ⊤ m), hqm.comp hadd⟩
  have : IsSFiniteKernel κ :=
    sfinite_of_balls κ fun G n => qArea_compact γ _ (isCompact_closedBall _ _)
  -- the level comes out of the measure
  set F' : Fld (⊤ : Window) × ℂ → ℝ≥0∞ := fun p => ∫⁻ c : ℝ, F (shift p.1 c, p.2) with hF'
  have hFm : Measurable fun q : (Fld (⊤ : Window) × ℂ) × ℝ => F (shift q.1.1 q.2, q.1.2) :=
    hF.comp ((measurable_shift.comp ((measurable_fst.comp measurable_fst).prodMk
      measurable_snd)).prodMk (measurable_snd.comp measurable_fst))
  have hF'm : Measurable F' := hFm.lintegral_prod_right'
  have hlhs : (∫⁻ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
      ∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * logPl w), z)
        ∂qArea γ (G + regular ⊤ (fun w => c - γ * logPl w)) ∂μ) =
      ∫⁻ G, ∫⁻ z, F' (G + regular ⊤ m, z) ∂qArea γ (G + regular ⊤ m) ∂μ := by
    set A : Fld (⊤ : Window) → ℝ → ℝ≥0∞ := fun G c =>
      ∫⁻ z, F (shift (G + regular ⊤ m) c, z) ∂κ G with hA
    have hAm : Measurable (Function.uncurry A) := by
      have h1 : Measurable (Function.uncurry fun (p : Fld (⊤ : Window) × ℝ) (z : ℂ) =>
          F (shift (p.1 + regular ⊤ m) p.2, z)) :=
        hF.comp ((measurable_shift.comp ((hadd.comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.comp measurable_fst))).prodMk measurable_snd)
      exact h1.lintegral_kernel_prod_right (κ := κ.comap Prod.fst measurable_fst)
    have h1 : ∀ c : ℝ, ENNReal.ofReal (Real.exp (-γ * c)) *
        ∫⁻ G, ∫⁻ z, F (G + regular ⊤ (fun w => c - γ * logPl w), z)
          ∂qArea γ (G + regular ⊤ (fun w => c - γ * logPl w)) ∂μ = ∫⁻ G, A G c ∂μ := by
      intro c
      have h2 : ∀ᵐ G ∂μ, (∫⁻ z, F (G + regular ⊤ (fun w => c - γ * logPl w), z)
          ∂qArea γ (G + regular ⊤ (fun w => c - γ * logPl w))) =
          ENNReal.ofReal (Real.exp (γ * c)) * A G c := by
        filter_upwards [hrule] with G hG
        have e1 : (fun w => c - γ * logPl w) = fun w => c + m w := by
          funext w; simp only [m]; ring
        have e2 : G + regular ⊤ (fun w => c + m w) = shift (G + regular ⊤ m) c := by
          rw [regular_add (f := fun _ => c) (locInt_const c) hmL, add_comm (regular ⊤ _),
            ← add_assoc]
          rfl
        have e3 := qArea_level hG hmc c
        rw [e2] at e3
        rw [e1, e2, e3, lintegral_smul_measure]
        rfl
      rw [lintegral_congr_ae h2, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul, neg_add_cancel,
        Real.exp_zero, ENNReal.ofReal_one, one_mul]
    simp_rw [h1]
    rw [← lintegral_lintegral_swap hAm.aemeasurable]
    refine lintegral_congr fun G => ?_
    have h3 : Measurable (Function.uncurry fun (z : ℂ) (c : ℝ) =>
        F (shift (G + regular ⊤ m) c, z)) :=
      hF.comp ((measurable_shift.comp (measurable_const.prodMk measurable_snd)).prodMk
        measurable_fst)
    exact (lintegral_lintegral_swap (μ := κ G) (ν := volume) h3.aemeasurable).symm
  -- Campbell roots the point
  set g : ℂ → ℂ → ℝ := fun z w => logPl z + logPl w with hg
  have hK : bulkKer g = K := by
    funext z w; rw [K_eq]; simp only [bulkKer, g]; ring
  have hlpc := continuous_lp
  have hcamp := (MoT.Sk03.text_campbell hγ).1 ⊤ g m μ
    (by unfold Cont2; exact (by fun_prop : Continuous fun p : ℂ × ℂ => g p.1 p.2).continuousOn)
    (fun z _ w _ => add_comm _ _) hmc.continuousOn (by rw [hK]; exact isGauss_K) hloc F' hF'm
  have hroot : (∫⁻ G, ∫⁻ z, F' (G + regular ⊤ m, z) ∂qArea γ (G + regular ⊤ m) ∂μ) =
      ∫⁻ z : ℂ, ∫⁻ G, (∫⁻ c : ℝ, F (shift (G + regular ⊤ (ℓ z)) c, z)) ∂μ := by
    rw [hcamp, show points (⊤ : Window) = univ from rfl, Measure.restrict_univ]
    refine lintegral_congr fun z => ?_
    have e0 : Real.exp (γ * m z + γ ^ 2 * g z z / 2) = 1 := by
      rw [← Real.exp_zero]; congr 1; simp only [m, g]; ring
    have e1 : (fun w => m w + γ * bulkKer g w z) = fun w => ℓ z w + γ * logPl z := by
      funext w; rw [hK, K_eq]; simp only [m, ℓ]; ring
    rw [e0, ENNReal.ofReal_one, one_mul, e1]
    refine lintegral_congr fun G => ?_
    have e2 : ∀ c, shift (G + regular ⊤ (fun w => ℓ z w + γ * logPl z)) c =
        shift (G + regular ⊤ (ℓ z)) (γ * logPl z + c) := by
      intro c
      refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
      rw [shift_apply, shift_apply, regular_add (hℓL z) (locInt_const _)]
      show G φ + (regular ⊤ (ℓ z) φ + regular ⊤ (fun _ => γ * logPl z) φ) + _ =
        G φ + regular ⊤ (ℓ z) φ + _
      rw [regular_apply (locInt_const _), integral_const_mul]
      ring
    simp only [F', e2]
    exact lintegral_add_left_eq_self (fun c => F (shift (G + regular ⊤ (ℓ z)) c, z)) (γ * logPl z)
  rw [hlhs, hroot]
  refine lintegral_congr fun z => ?_
  -- the model side
  have hmodel : modelC γ = μ.map fun G => G + regular ⊤ (ℓ 0) := by
    have e : (fun w : ℂ => -γ * Real.log ‖w‖) = ℓ 0 := by funext w; simp only [ℓ, sub_zero]
    unfold modelC
    rw [e]
    rfl
  set T : Fld (⊤ : Window) → Fld (⊤ : Window) := affineComp 1 (-z) with hT
  have hTm : Measurable T := measurable_affineComp 1 (-z)
  have hTadd : ∀ (G : Fld (⊤ : Window)) (c : ℝ),
      T (shift (G + regular ⊤ (ℓ 0)) c) = shift (T G + regular ⊤ (ℓ z)) c := by
    intro G c
    have happ : ∀ (k : Fld (⊤ : Window)) (φ : Test (⊤ : Window)),
        T k φ = k (testAffinePull 1 (-z) φ) := by
      intro k φ
      show ((1 : ℝ) ^ 2)⁻¹ * k (testAffinePull 1 (-z) φ) = _
      simp
    have hpull : ∀ (φ : Test (⊤ : Window)) (w : ℂ), testAffinePull 1 (-z) φ w = φ (w + z) := by
      intro φ w
      rw [testAffinePull_apply 1 (-z) one_ne_zero]
      simp
    refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
    have h1 : ∫ w, testAffinePull 1 (-z) φ w = ∫ w, φ w := by
      simp_rw [hpull]
      exact integral_add_right_eq_self (fun w => φ w) z
    have h2 : regular ⊤ (ℓ 0) (testAffinePull 1 (-z) φ) = regular ⊤ (ℓ z) φ := by
      rw [regular_apply (hℓL 0), regular_apply (hℓL z)]
      simp_rw [hpull]
      rw [← integral_add_right_eq_self (fun w => ℓ z w * φ w) z]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp only [ℓ, sub_zero, add_sub_cancel_right]
    rw [happ, shift_apply, shift_apply, h1]
    show G _ + regular ⊤ (ℓ 0) _ + _ = T G φ + regular ⊤ (ℓ z) φ + _
    rw [h2, happ]
  set B : Fld (⊤ : Window) → ℝ≥0∞ := fun k => ∫⁻ c : ℝ, F (shift (k + regular ⊤ (ℓ z)) c, z)
    with hB
  have hBm : Measurable B :=
    hF'm.comp ((IGBlueprint.Lib.N25_2.measurable_add_fld (regular ⊤ (ℓ z))).prodMk
      (measurable_const (a := z)))
  have hsm : Measurable fun q : ℝ × Fld (⊤ : Window) =>
      F (shift (T q.2 + regular ⊤ (ℓ z)) q.1, z) :=
    hF.comp ((measurable_shift.comp (((IGBlueprint.Lib.N25_2.measurable_add_fld _).comp
      (hTm.comp measurable_snd)).prodMk measurable_fst)).prodMk measurable_const)
  have hr : ∀ c : ℝ, (∫⁻ h, F (chg γ ⊤ (fun w => w - z) (shift h c), z) ∂modelC γ) =
      ∫⁻ G, F (shift (T G + regular ⊤ (ℓ z)) c, z) ∂μ := by
    intro c
    have h1 : Measurable fun k : Fld (⊤ : Window) => F (T (shift k c), z) :=
      hF.comp ((hTm.comp (measurable_shift.comp
        (measurable_id.prodMk measurable_const))).prodMk measurable_const)
    have h2 : (fun h => F (chg γ ⊤ (fun w => w - z) (shift h c), z)) =
        fun h => F (T (shift h c), z) := by
      funext h; rw [chg_translate]
    rw [h2, hmodel, lintegral_map h1 (IGBlueprint.Lib.N25_2.measurable_add_fld _)]
    exact lintegral_congr fun G => by rw [hTadd]
  simp_rw [hr]
  rw [lintegral_lintegral_swap (f := fun (c : ℝ) G => F (shift (T G + regular ⊤ (ℓ z)) c, z))
    hsm.aemeasurable]
  -- translation invariance modulo the constant
  have h3 : ∀ G, (∫⁻ c : ℝ, F (shift (T G + regular ⊤ (ℓ z)) c, z)) = B (turn (-z) G) := by
    intro G
    set a := -circleAvg G 1 (-z) with ha
    have e : ∀ c, shift (turn (-z) G + regular ⊤ (ℓ z)) c =
        shift (T G + regular ⊤ (ℓ z)) (a + c) := by
      intro c
      refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
      rw [shift_apply, shift_apply]
      show turn (-z) G φ + regular ⊤ (ℓ z) φ + _ = T G φ + regular ⊤ (ℓ z) φ + _
      have : turn (-z) G φ = T G φ + (∫ x, φ x) * a := GFFInv.addConst_apply _ _ _
      rw [this]; ring
    simp only [B, e]
    exact (lintegral_add_left_eq_self
      (fun c => F (shift (T G + regular ⊤ (ℓ z)) c, z)) a).symm
  simp_rw [h3]
  rw [← lintegral_map hBm (measurable_turn (-z)), hμ, map_turn]

end MoT.S17
