import MoT.Pf.S23_I1rw
import IGBlueprint.Lib.N15_3Ret
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N17_2Window

/-! 23.I1, the deterministic step: where the block of a bead stands in outward time. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open IGBlueprint MoT MoT.Sec23 MoT.Sfc

namespace MoT.Sec23

local notation "I" => unitInterval

/-! ### The outward path -/

/-- A space-filling path which fills unit area in unit time is closed. -/
theorem isClosedMap_eta (c : Contour) (hp : c.proper) : IsClosedMap c.η := by
  have key : ∀ l : Filter ℝ, Tendsto (fun s => pt (c.η s)) l (𝓝 pole) →
      Tendsto c.η l (cocompact ℂ) := by
    intro l h
    refine hasBasis_cocompact.tendsto_right_iff.2 fun K hK => ?_
    have hU : IsOpen ((pt '' K)ᶜ : Set Sph) :=
      OnePoint.isOpen_compl_image_coe.2 ⟨hK.isClosed, hK⟩
    have hmem : pole ∈ ((pt '' K)ᶜ : Set Sph) := by
      rintro ⟨y, -, hy⟩
      exact OnePoint.coe_ne_infty y hy
    filter_upwards [h (hU.mem_nhds hmem)] with s hs hsK
    exact hs ⟨_, hsK, rfl⟩
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨hp.1, ?_⟩).isClosedMap
  rw [cocompact_eq_atBot_atTop]
  exact (key _ hp.2.1).sup (key _ hp.2.2)

theorem vol_image (c : Contour) (μ : Measure ℂ) (hμ : MeasureTime μ c) (t ε : ℝ)
    (hε : ε = -1 ∨ ε = 1) {a b : ℝ} (hab : a ≤ b) :
    μ ((fun s => c.η (t + ε * s)) '' Icc a b) = ENNReal.ofReal (b - a) := by
  rcases hε with rfl | rfl
  · have e : (fun s => c.η (t + -1 * s)) '' Icc a b = c.interval (t - b) (t - a) := by
      show _ = c.η '' Icc (t - b) (t - a)
      rw [← Set.image_const_sub_Icc, image_image]
      exact image_congr fun s _ => congrArg c.η (by ring)
    rw [e, hμ _ _ (by linarith)]
    congr 1
    ring
  · have e : (fun s => c.η (t + 1 * s)) '' Icc a b = c.interval (t + a) (t + b) := by
      show _ = c.η '' Icc (t + a) (t + b)
      rw [← Set.image_const_add_Icc, image_image]
      exact image_congr fun s _ => congrArg c.η (by ring)
    rw [e, hμ _ _ (by linarith)]
    congr 1
    ring

/-- The past and the future of one time overlap in no area. -/
theorem vol_past_future (c : Contour) (μ : Measure ℂ) (hμ : MeasureTime μ c) (hc : Continuous c.η)
    (t : ℝ) : μ (past c t ∩ future c t) = 0 := by
  have hn : ∀ n : ℕ, μ (c.interval (t - n) t ∩ c.interval t (t + n)) = 0 := by
    intro n
    have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hm : MeasurableSet (c.interval t (t + n)) :=
      (isCompact_Icc.image hc).isClosed.measurableSet
    have hun : c.interval (t - n) t ∪ c.interval t (t + n) = c.interval (t - n) (t + n) := by
      show c.η '' _ ∪ c.η '' _ = c.η '' _
      rw [← image_union, Icc_union_Icc_eq_Icc (by linarith) (by linarith)]
    have h := measure_union_add_inter (μ := μ) (c.interval (t - n) t) hm
    rw [hun, hμ _ _ (by linarith : t - (n : ℝ) ≤ t + n), hμ _ _ (by linarith : t - (n : ℝ) ≤ t),
      hμ _ _ (by linarith : t ≤ t + (n : ℝ)),
      ← ENNReal.ofReal_add (by linarith) (by linarith),
      show t + (n : ℝ) - (t - n) = (t - (t - n)) + (t + n - t) by ring] at h
    exact (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
  have hsub : past c t ∩ future c t ⊆
      ⋃ n : ℕ, c.interval (t - n) t ∩ c.interval t (t + n) := by
    rintro x ⟨⟨s, hs, rfl⟩, ⟨u, hu, hux⟩⟩
    obtain ⟨n, hn⟩ := exists_nat_ge (max (t - s) (u - t))
    have h1 := (le_max_left _ _).trans hn
    have h2 := (le_max_right _ _).trans hn
    exact mem_iUnion.2 ⟨n, ⟨s, ⟨by linarith, hs⟩, rfl⟩, ⟨u, ⟨hu, by linarith⟩, hux⟩⟩
  exact measure_mono_null hsub (measure_iUnion_null hn)

/-! ### Charts of components -/

theorem extended_to_disc {f : SphereMap} {V : Region} (hf : Extended f half V) :
    Extended (f ∘ IGBlueprint.Lib.HydroBdry.T.symm) disc V := by
  refine IGBlueprint.Lib.HydroBdry.extended_comp hf ?_
    IGBlueprint.Lib.SphereRiemann.isRegion_disc ?_
  · rw [← IGBlueprint.Lib.HydroBdry.T_image_half]
    exact IGBlueprint.Lib.HydroBdry.T.toEquiv.symm_image_image half
  · intro z hz
    have hzb : z ∈ Metric.ball (0 : ℂ) 1 := by
      obtain ⟨z', hz', e⟩ := hz
      rw [← OnePoint.coe_injective e]
      exact hz'
    refine ⟨QuantumZipper.CA.cayleyInv z, IGBlueprint.Lib.N15_3Ret.T_symm_pt hzb, ?_⟩
    have hev : (value ∘ IGBlueprint.Lib.HydroBdry.T.symm ∘ pt) =ᶠ[𝓝 z]
        QuantumZipper.CA.cayleyInv := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hzb] with y hy
      simp only [Function.comp_apply, IGBlueprint.Lib.N15_3Ret.T_symm_pt hy]
      rfl
    exact (QuantumZipper.CA.differentiableAt_cayleyInv
      (IGBlueprint.Lib.N15_3Ret.ne_one_of_mem_ball hzb)).congr_of_eventuallyEq hev

theorem closure_disc_diff : closure disc \ disc ⊆ unitCircle := by
  rintro y ⟨hy, hyn⟩
  have hc : closure disc ⊆ pt '' Metric.closedBall (0 : ℂ) 1 :=
    closure_minimal (image_mono Metric.ball_subset_closedBall)
      ((isCompact_closedBall _ _).image OnePoint.continuous_coe).isClosed
  obtain ⟨w, hw, rfl⟩ := hc hy
  refine ⟨w, ?_, rfl⟩
  have h1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
  have h2 : ¬ ‖w‖ < 1 := fun h => hyn ⟨w, mem_ball_zero_iff.2 h, rfl⟩
  show w ∈ Metric.sphere (0 : ℂ) 1
  exact mem_sphere_zero_iff_norm.2 (le_antisymm h1 (not_lt.1 h2))

theorem T_boundary {y : Sph} (hy : y ∈ closure half) (hyn : y ∉ half) :
    IGBlueprint.Lib.HydroBdry.T y ∈ unitCircle := by
  apply closure_disc_diff
  rw [← IGBlueprint.Lib.HydroBdry.T_image_half]
  refine ⟨?_, ?_⟩
  · rw [← IGBlueprint.Lib.HydroBdry.T.image_closure]
    exact mem_image_of_mem _ hy
  · rintro ⟨z, hz, e⟩
    exact hyn (IGBlueprint.Lib.HydroBdry.T.injective e ▸ hz)

/-- The boundary of the half plane goes to the boundary of the target. -/
theorem maps_boundary {f : SphereMap} {V : Region} (hf : Extended f half V) {y : Sph}
    (hy : y ∈ closure half) (hyn : y ∉ half) : f y ∉ V := by
  intro hfy
  have h := IGBlueprint.Lib.ArcNonconstancy.mapsTo_frontier (extended_to_disc hf)
    (T_boundary hy hyn)
  rw [Function.comp_apply, Homeomorph.symm_apply_apply] at h
  rw [hf.1.2.1.1.frontier_eq] at h
  exact h.2 hfy

theorem exists_arc {K : Set ℂ} (hK : IsPreconnected K) (hKc : K ⊆ Metric.sphere 0 1) {x y : ℂ}
    (hx : x ∈ K) (hy : y ∈ K) (hxy : x ≠ y) : ∃ a b : ℝ, a < b ∧ ∀ t ∈ Ioo a b, cis t ∈ K := by
  by_cases hall : Metric.sphere (0 : ℂ) 1 ⊆ K
  · refine ⟨0, 1, one_pos, fun t _ => hall ?_⟩
    exact mem_sphere_zero_iff_norm.2 (Complex.norm_exp_ofReal_mul_I t)
  obtain ⟨ξ, hξ, hξK⟩ := not_subset.1 hall
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.1 hξ
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξ1
  set θ : ℂ → ℝ := fun z => (-z / ξ).arg
  have hn : ∀ z ∈ K, ‖-z / ξ‖ = 1 := fun z hz => by
    rw [norm_div, norm_neg, hξ1, mem_sphere_zero_iff_norm.1 (hKc hz), div_one]
  have hslit : ∀ z ∈ K, -z / ξ ∈ Complex.slitPlane := by
    intro z hz
    refine Complex.mem_slitPlane_iff_arg.2 ⟨fun h => ?_, fun h => ?_⟩
    · have h1 := Complex.norm_mul_exp_arg_mul_I (-z / ξ)
      rw [h, hn z hz, Complex.exp_pi_mul_I] at h1
      push_cast at h1
      rw [one_mul, eq_div_iff hξ0, neg_one_mul, neg_inj] at h1
      exact hξK (h1 ▸ hz)
    · have h1 := hn z hz
      rw [h, norm_zero] at h1
      exact zero_ne_one h1
  have hexp : ∀ z ∈ K, z = -ξ * cis (θ z) := by
    intro z hz
    have h1 := Complex.norm_mul_exp_arg_mul_I (-z / ξ)
    rw [hn z hz] at h1
    push_cast at h1
    rw [one_mul] at h1
    show z = -ξ * Complex.exp (((-z / ξ).arg : ℂ) * Complex.I)
    rw [h1]
    field_simp
  have hcont : ContinuousOn θ K := fun z hz =>
    ((Complex.continuousAt_arg (hslit z hz)).comp
      (f := fun z : ℂ => -z / ξ) (by fun_prop)).continuousWithinAt
  have hpre : IsPreconnected (θ '' K) := hK.image _ hcont
  have hne : θ x ≠ θ y := fun h => hxy (by rw [hexp x hx, hexp y hy, h])
  have hI : Ioo (min (θ x) (θ y)) (max (θ x) (θ y)) ⊆ θ '' K := by
    have h : uIcc (θ x) (θ y) ⊆ θ '' K :=
      hpre.ordConnected.uIcc_subset (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    exact Ioo_subset_Icc_self.trans h
  set d := (-ξ).arg with hd
  have hdξ : cis d = -ξ := by
    have h1 := Complex.norm_mul_exp_arg_mul_I (-ξ)
    rw [norm_neg, hξ1] at h1
    push_cast at h1
    rwa [one_mul] at h1
  refine ⟨min (θ x) (θ y) + d, max (θ x) (θ y) + d,
    by linarith [min_lt_max.2 hne], fun t ht => ?_⟩
  obtain ⟨z, hz, e⟩ := hI (⟨by linarith [ht.1], by linarith [ht.2]⟩ :
    t - d ∈ Ioo (min (θ x) (θ y)) (max (θ x) (θ y)))
  have : cis t = z := by
    rw [hexp z hz, e, ← hdξ]
    show Complex.exp _ = Complex.exp _ * Complex.exp _
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  exact this ▸ hz

/-- A chart of a component is constant on no nondegenerate connected piece of the closed half plane. -/
theorem not_const_on_connected {f : SphereMap} {V : Region} (hf : Extended f half V)
    {C : Set Sph} (hC : IsPreconnected C) (hCh : C ⊆ closure half) {y y' : Sph} (hy : y ∈ C)
    (hy' : y' ∈ C) (hne : y ≠ y') (p : Sph) : ¬ ∀ z ∈ C, f z = p := by
  intro hc
  have hhalf : ∀ z ∈ C, z ∉ half := by
    intro z hz hzh
    obtain ⟨w, hw, hwz⟩ : ∃ w ∈ C, w ≠ z := by
      by_cases h : y = z
      · exact ⟨y', hy', fun h' => hne (h.trans h'.symm)⟩
      · exact ⟨y, hy, h⟩
    obtain ⟨q, hqC, hqh, hqz⟩ := hC half {z}ᶜ IGBlueprint.Lib.N1_1.isOpen_half
      isOpen_compl_singleton
      (fun q _ => by
        by_cases h : q = z
        · exact Or.inl (h ▸ hzh)
        · exact Or.inr h)
      ⟨z, hz, hzh⟩ ⟨w, hw, hwz⟩
    exact hqz (hf.1.2.2.1.injOn hqh hzh ((hc q hqC).trans (hc z hz).symm))
  set T := IGBlueprint.Lib.HydroBdry.T
  have hTc : ∀ z ∈ C, T z ∈ unitCircle := fun z hz => T_boundary (hCh hz) (hhalf z hz)
  set K : Set ℂ := value '' (T '' C)
  have hval : ∀ z ∈ C, pt (value (T z)) = T z := fun z hz => by
    obtain ⟨w, -, e⟩ := hTc z hz
    rw [← e]
    rfl
  have hKpre : IsPreconnected K := by
    refine (hC.image _ T.continuous.continuousOn).image _ ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← hval z hz]
    exact (IGBlueprint.Lib.N1_1.continuousAt_value _).continuousWithinAt
  have hKc : K ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    obtain ⟨w, hw, e⟩ := hTc z hz
    rw [← e]
    exact hw
  have hxy : value (T y) ≠ value (T y') := fun h => by
    apply hne
    apply T.injective
    rw [← hval y hy, ← hval y' hy', h]
  obtain ⟨a, b, hab, harc⟩ := exists_arc hKpre hKc (x := value (T y)) (y := value (T y'))
    ⟨_, mem_image_of_mem _ hy, rfl⟩ ⟨_, mem_image_of_mem _ hy', rfl⟩ hxy
  refine IGBlueprint.Lib.ArcNonconstancy.not_const_on_arc (extended_to_disc hf) hab p
    fun t ht => ?_
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := harc t ht
  have : cpt t = T z := by
    show pt (cis t) = _
    rw [← e, hval z hz]
  rw [Function.comp_apply, this, Homeomorph.symm_apply_apply]
  exact hc z hz

/-! ### The outward curve in the clock of the area -/

/-- The outward curve is the path `v ↦ η (t ± v / (1 - v))` up to an increasing change of time. -/
theorem outward_path (c : Contour) (μ : Measure ℂ) (hμ : MeasureTime μ c) (hp : c.proper)
    (t : ℝ) (e : Side) :
    ∃ (q : RawCurve) (E : I ≃o I),
      (∀ v : I, (v : ℝ) < 1 → q v = pt (c.η (t + e.sign * ((v : ℝ) / (1 - v))))) ∧
      (∀ v : I, (v : ℝ) = 1 → q v = pole) ∧ (∀ v : I, (outward c t e).run (E v) = q v) ∧
      (∀ a b : I, a < b → ¬ ∀ v ∈ Icc a b, q v = q a) := by
  have hε : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  set g : ℝ → ℂ := fun s => c.η (t + e.sign * s) with hg
  have hgc : Continuous g := hp.1.comp (by fun_prop)
  set Q : ℝ → Sph := fun u => if u < 1 then pt (c.η (t + e.sign * u / (1 - u))) else pole with hQ
  have hQlt : ∀ u : ℝ, u < 1 → Q u = pt (g (u / (1 - u))) := fun u hu => by
    simp only [hQ, hg, ite_eq_left hu, mul_div_assoc]
  have hgtop : Tendsto (fun s => pt (g s)) atTop (𝓝 pole) := by
    rcases hε with h | h
    · refine (hp.2.1.comp (tendsto_atBot_add_const_left _ t tendsto_neg_atTop_atBot)).congr
        fun s => ?_
      simp only [Function.comp_apply, hg, h, neg_one_mul]
    · refine (hp.2.2.comp (tendsto_atTop_add_const_left _ t tendsto_id)).congr fun s => ?_
      simp only [Function.comp_apply, hg, h, one_mul, id_eq]
  have hQc : ContinuousOn Q unitInterval := by
    intro u hu
    rcases hu.2.lt_or_eq with h1 | h1
    · refine ContinuousAt.continuousWithinAt ?_
      have hc : ContinuousAt (fun u : ℝ => pt (g (u / (1 - u)))) u :=
        (OnePoint.continuous_coe.comp hgc).continuousAt.comp
          (f := fun u : ℝ => u / (1 - u))
          (continuousAt_id.div (continuousAt_const.sub continuousAt_id)
            (show (1 : ℝ) - u ≠ 0 by linarith))
      refine hc.congr ?_
      filter_upwards [Iio_mem_nhds h1] with v hv
      exact (hQlt v hv).symm
    · subst h1
      have hQ1 : Q 1 = pole := by simp [hQ]
      intro N hN
      rw [hQ1] at hN
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hgtop.eventually_mem hN)
      set M' := max M 0 with hM'
      have h0 : (0 : ℝ) ≤ M' := le_max_right _ _
      have hlt : M' / (1 + M') < 1 := (div_lt_one (by linarith)).2 (by linarith)
      refine mem_map.2 (mem_nhdsWithin.2 ⟨Ioi (M' / (1 + M')), isOpen_Ioi, hlt, ?_⟩)
      rintro v ⟨hv, hvI⟩
      show Q v ∈ N
      rcases hvI.2.lt_or_eq with h2 | h2
      · rw [hQlt v h2]
        refine hM _ ((le_max_left M 0).trans ?_)
        rw [le_div_iff₀ (by linarith)]
        have := (div_lt_iff₀ (by linarith : (0 : ℝ) < 1 + M')).1 hv
        nlinarith
      · rw [h2, hQ1]
        exact mem_of_mem_nhds hN
  set q : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = Q u with hqd
  have hq : ∀ u : I, q u = Q u := IGBlueprint.Lib.N1_2.ofFun_spec hQc
  have hA : outward c t e = Curve.ofRaw q := rfl
  have hq1 : ∀ v : I, (v : ℝ) < 1 → q v = pt (g ((v : ℝ) / (1 - v))) := fun v hv => by
    rw [hq, hQlt _ hv]
  have hq2 : ∀ v : I, (v : ℝ) = 1 → q v = pole := fun v hv => by
    rw [hq, hv]
    simp [hQ]
  have hnc : ∀ a b : I, a < b → ¬ ∀ v ∈ Icc a b, q v = q a := by
    intro a b hab hc
    have hab' : (a : ℝ) < b := hab
    set m : ℝ := ((a : ℝ) + b) / 2 with hm
    set m' : ℝ := ((a : ℝ) + m) / 2 with hm'
    have ham : (a : ℝ) < m' := by rw [hm', hm]; linarith
    have hmm : m' < m := by rw [hm', hm]; linarith
    have hmb : m < b := by rw [hm]; linarith
    have hm1 : m < 1 := hmb.trans_le b.2.2
    have ha0 : (0 : ℝ) ≤ a := a.2.1
    have ha1 : (a : ℝ) < 1 := by linarith
    set κ : ℝ → ℝ := fun u => u / (1 - u)
    have hκ : ∀ x y : ℝ, x < y → y < 1 → κ x < κ y := fun x y hxy hy => by
      show x / (1 - x) < y / (1 - y)
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hconst : ∀ s ∈ Icc (κ a) (κ m), g s = g (κ a) := by
      intro s hs
      have hka : (0 : ℝ) ≤ κ a := div_nonneg ha0 (by linarith)
      have hs0 : 0 ≤ s := hka.trans hs.1
      have hsv : s / (1 + s) ∈ Icc (a : ℝ) m := by
        constructor
        · rw [le_div_iff₀ (by linarith)]
          have := (div_le_iff₀ (by linarith : (0 : ℝ) < 1 - a)).1 hs.1
          nlinarith
        · rw [div_le_iff₀ (by linarith)]
          have := (le_div_iff₀ (by linarith : (0 : ℝ) < 1 - m)).1 hs.2
          nlinarith
      set v : I := ⟨s / (1 + s), ha0.trans hsv.1, (hsv.2.trans hm1.le)⟩ with hv
      have hv1 : (v : ℝ) < 1 := hsv.2.trans_lt hm1
      have h1 := hc v ⟨hsv.1, show s / (1 + s) ≤ b from hsv.2.trans hmb.le⟩
      rw [hq1 v hv1, hq1 a ha1] at h1
      have h2 : (v : ℝ) / (1 - v) = s := by
        show s / (1 + s) / (1 - s / (1 + s)) = s
        have : (1 : ℝ) + s ≠ 0 := by positivity
        field_simp
        ring
      rw [h2] at h1
      exact OnePoint.coe_injective h1
    have h1 : κ a < κ m' := hκ _ _ ham (hmm.trans hm1)
    have h2 : κ m' < κ m := hκ _ _ hmm hm1
    have himg : ∀ y, κ a < y → y ≤ κ m → g '' Icc (κ a) y = {g (κ a)} := by
      intro y hy hym
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨s, hs, rfl⟩
        exact hconst s ⟨hs.1, hs.2.trans hym⟩
      · rintro _ rfl
        exact ⟨κ a, ⟨le_rfl, hy.le⟩, rfl⟩
    have e1 := vol_image c μ hμ t e.sign hε h1.le
    have e2 := vol_image c μ hμ t e.sign hε (h1.trans h2).le
    rw [himg _ h1 h2.le] at e1
    rw [himg _ (h1.trans h2) le_rfl] at e2
    have := e1.symm.trans e2
    rw [ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at this
    linarith
  have h01 : q 0 ≠ q 1 := by
    rw [hq1 0 (by simp), hq2 1 (by simp)]
    exact OnePoint.coe_ne_infty _
  have hL : 0 < Curve.clock q 1 := by
    rcases (IGBlueprint.Lib.N4_3Rep.clock_nonneg q 1).lt_or_eq with h | h
    · exact h
    · exact absurd (IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq q (zero_le_one' I)
        (by rw [IGBlueprint.Lib.N4_3Rep.clock_zero, ← h])) h01
  have hsm : StrictMono (IGBlueprint.Lib.N4_3Rep.Phi q) := by
    intro a b hab
    refine lt_of_le_of_ne (IGBlueprint.Lib.N4_3Rep.Phi_mono q hab.le) fun h => ?_
    exact hnc a b hab fun v hv => IGBlueprint.Lib.N1_1.const_of_Phi_eq hL hab.le h hv
  set E : I ≃o I := StrictMono.orderIsoOfSurjective _ hsm (IGBlueprint.Lib.N4_3Rep.Phi_surj q hL)
  have hE : ∀ v, E v = IGBlueprint.Lib.N4_3Rep.Phi q v := fun v => rfl
  refine ⟨q, E, hq1, hq2, fun v => ?_, hnc⟩
  rw [hA, IGBlueprint.Lib.N1_2.run_eq_rep, hE, IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL]

/-! ### The block of one component -/

theorem image_Iic_eq {χ : I → I} (hc : Continuous χ) (hm : StrictMono χ) (u : I) :
    χ '' Iic u = Icc (χ 0) (χ u) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨hm.monotone (show (0 : I) ≤ w from w.2.1), hm.monotone hw⟩
  · intro y hy
    obtain ⟨w, hw, e⟩ := intermediate_value_Icc (show (0 : I) ≤ u from u.2.1) hc.continuousOn hy
    exact ⟨w, hw.2, e⟩

/-- The filling of a block, read through the chart, is the outward path between the first and the
last time in the component, up to an increasing change of time. -/
theorem block_path {A : Curve} {q : RawCurve} {E : I ≃o I} (hrun : ∀ v : I, A.run (E v) = q v)
    (hqc : ∀ a b : I, a < b → ¬ ∀ v ∈ Icc a b, q v = q a)
    {U : Region} {f : SphereMap} (hf : Extended f half U) {b : Curve} (hb0 : b.start = pt 0)
    (hb1 : b.finish = pole) (hbt : b.trace = closure half) (hbm : b.map f = A.inBlock U)
    (hne : {v : I | q v ∈ U}.Nonempty) (h1 : q 1 ∉ U) :
    A.firstIn U = E (sInf {v : I | q v ∈ U}) ∧
      ∃ χ : I → I, Continuous χ ∧ StrictMono χ ∧ χ 0 = sInf {v : I | q v ∈ U} ∧
        χ 1 = sSup {v : I | q v ∈ U} ∧ (∀ u : I, f (b.run u) = q (χ u)) ∧
        sInf {v : I | q v ∈ U} < sSup {v : I | q v ∈ U} := by
  set S : Set I := {v : I | q v ∈ U} with hS
  set v0 := sInf S with hv0
  set v1 := sSup S with hv1
  have hUo : IsOpen U := hf.1.2.1.1
  -- `S` is open and does not contain the end
  have hSo : IsOpen S := hUo.preimage q.continuous
  have h01 : v0 < v1 := by
    obtain ⟨v, hv⟩ := hne
    have h2 : v < 1 := lt_of_le_of_ne (show v ≤ 1 from v.2.2) fun h => h1 (h ▸ hv)
    obtain ⟨w, hvw, hw⟩ := exists_Ico_subset_of_mem_nhds (hSo.mem_nhds hv) ⟨1, h2⟩
    obtain ⟨x, hx1, hx2⟩ := exists_between hvw
    exact ((sInf_le hv).trans_lt hx1).trans_le (le_sSup (hw ⟨hx1.le, hx2⟩))
  have hrunS : A.inRegion U = (fun v : I => (E v : ℝ)) '' S := by
    ext x
    constructor
    · rintro ⟨hx, hU⟩
      refine ⟨E.symm ⟨x, hx⟩, ?_, by simp⟩
      show q (E.symm ⟨x, hx⟩) ∈ U
      rw [← hrun, E.apply_symm_apply]
      exact hU
    · rintro ⟨v, hv, rfl⟩
      exact ⟨(E v).2, show A.run (E v) ∈ U by rw [hrun]; exact hv⟩
  have hmono : Monotone fun v : I => (E v : ℝ) := fun a b h => E.monotone h
  have hcont : Continuous fun v : I => (E v : ℝ) := continuous_subtype_val.comp E.continuous
  have hfirst : A.firstIn U = (E v0 : ℝ) := by
    show sInf (A.inRegion U) = _
    rw [hrunS]
    exact (hmono.map_csInf_of_continuousAt hcont.continuousAt hne (OrderBot.bddBelow S)).symm
  have hlast : A.lastIn U = (E v1 : ℝ) := by
    show sSup (A.inRegion U) = _
    rw [hrunS]
    exact (hmono.map_csSup_of_continuousAt hcont.continuousAt hne (OrderTop.bddAbove S)).symm
  refine ⟨hfirst, ?_⟩
  set α : ℝ := (E v0 : ℝ) with hα
  set β : ℝ := (E v1 : ℝ) with hβ
  have hαβ : α < β := E.strictMono h01
  have hmem : ∀ u : I, α + (β - α) * u ∈ unitInterval := by
    intro u
    have a0 : 0 ≤ α := (E v0).2.1
    have b1 : β ≤ 1 := (E v1).2.2
    have u0 := u.2.1
    have u1 := u.2.2
    constructor <;> nlinarith
  set θ : I → I := fun u => E.symm ⟨α + (β - α) * u, hmem u⟩ with hθ
  have hθc : Continuous θ := E.symm.continuous.comp (by fun_prop)
  have hθm : StrictMono θ := fun x y hxy => E.symm.strictMono
    (show α + (β - α) * x < α + (β - α) * y by
      have : (x : ℝ) < y := hxy
      nlinarith)
  have hθ0 : θ 0 = v0 := by
    refine E.injective ?_
    rw [hθ]
    simp only [E.apply_symm_apply]
    exact Subtype.ext (by simp [hα])
  have hθ1 : θ 1 = v1 := by
    refine E.injective ?_
    rw [hθ]
    simp only [E.apply_symm_apply]
    exact Subtype.ext (by simp [hα, hβ])
  set H : RawCurve := q.comp ⟨θ, hθc⟩ with hH
  have hHA : A.inBlock U = Curve.ofRaw H := by
    have hfun : ∀ u : I, A.run (α + (β - α) * u) = H u := fun u => by
      show _ = q (θ u)
      rw [← hrun, hθ]
      simp only [E.apply_symm_apply]
    have hco : ContinuousOn (fun s => A.run (α + (β - α) * s)) unitInterval :=
      ((IGBlueprint.Lib.N17_2Window.continuous_run A).comp (by fun_prop)).continuousOn
    show A.part (A.firstIn U) (A.lastIn U) = _
    rw [hfirst, hlast]
    show Curve.ofRaw _ = _
    refine congrArg Curve.ofRaw (ContinuousMap.ext fun u => ?_)
    rw [IGBlueprint.Lib.N1_2.ofFun_spec hco u]
    exact hfun u
  have hbr : ∀ u : I, b.run u ∈ closure half := fun u => hbt ▸ mem_image_of_mem _ u.2
  have hco : ContinuousOn (f ∘ b.run) unitInterval :=
    hf.2.comp (IGBlueprint.Lib.N17_2Window.continuous_run b).continuousOn fun u hu => hbr ⟨u, hu⟩
  set P : RawCurve := Classical.epsilon fun p : RawCurve => ∀ u : I, p u = (f ∘ b.run) u
  have hP : ∀ u : I, P u = f (b.run u) := IGBlueprint.Lib.N1_2.ofFun_spec hco
  have hPb : b.map f = Curve.ofRaw P := rfl
  have hcost : matchCost P H = 0 := by
    refine IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq ?_
    rw [← hPb, ← hHA, hbm]
  have hHnc : ∀ x y : I, x < y → ¬ ∀ v ∈ Icc x y, H v = H x := by
    intro x y hxy hc
    refine hqc (θ x) (θ y) (hθm hxy) fun v hv => ?_
    obtain ⟨w, hw, rfl⟩ := intermediate_value_Icc hxy.le hθc.continuousOn hv
    exact hc w hw
  have hPnc : ∀ x y : I, x < y → ¬ ∀ v ∈ Icc x y, P v = P x := by
    intro x y hxy hc
    have hLb : 0 < IGBlueprint.Lib.N1_1.Lc b := IGBlueprint.Lib.N1_1.Lc_pos_of_ne (by
      rw [hb0, hb1]
      exact OnePoint.coe_ne_infty 0)
    obtain ⟨s, hxs, hsy, hs⟩ := IGBlueprint.Lib.N1_1.rep_ne_on_interval b hLb hxy
    set C : Set Sph := b.run '' Icc (x : ℝ) y with hC
    have hCp : IsPreconnected C :=
      isPreconnected_Icc.image _ (IGBlueprint.Lib.N17_2Window.continuous_run b).continuousOn
    have hCI : ∀ v ∈ Icc (x : ℝ) y, v ∈ unitInterval := fun v hv =>
      ⟨x.2.1.trans hv.1, hv.2.trans y.2.2⟩
    have hCh : C ⊆ closure half := by
      rintro _ ⟨v, hv, rfl⟩
      exact hbr ⟨v, hCI v hv⟩
    have hxC : b.rep x ∈ C :=
      ⟨x, ⟨le_rfl, (show (x : ℝ) ≤ y from hxy.le)⟩, IGBlueprint.Lib.N1_2.run_eq_rep b x⟩
    have hsC : b.rep s ∈ C := ⟨s, ⟨hxs, hsy⟩, IGBlueprint.Lib.N1_2.run_eq_rep b s⟩
    refine not_const_on_connected hf hCp hCh hsC hxC hs (P x) ?_
    rintro _ ⟨v, hv, rfl⟩
    have h := hc ⟨v, hCI v hv⟩ ⟨hv.1, hv.2⟩
    rw [hP ⟨v, hCI v hv⟩] at h
    exact h
  obtain ⟨φ, hφ⟩ :=
    IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost hcost hPnc hHnc
  have hφ0 : φ 0 = 0 := by
    show φ ⊥ = ⊥
    exact φ.map_bot
  have hφ1 : φ 1 = 1 := by
    show φ ⊤ = ⊤
    exact φ.map_top
  refine ⟨θ ∘ φ, hθc.comp φ.continuous, hθm.comp φ.strictMono, ?_, ?_, fun u => ?_, h01⟩
  · rw [Function.comp_apply, hφ0, hθ0]
  · rw [Function.comp_apply, hφ1, hθ1]
  · rw [← hP]
    exact (hφ u).symm

end MoT.Sec23

open MoT.Sec23

/-! ### Where the block stands -/

local notation "I" => unitInterval

theorem i23_1_half (c : Contour) (μ : Measure ℂ) (hμ : MeasureTime μ c) (hp : c.proper)
    (hs : Function.Surjective c.η) (t : ℝ) (e : Side) (r : RawChain (Dec hWin 1)) (V : ℕ → Region)
    (hcomp : ∀ n, (r n).isSome → IsComp (onSphere (win (halfImage c t e))) (V n))
    (hlab : ∀ n l p, r n = some (l, p) → l = (outward c t e).firstIn (V n))
    (hall : ∀ U, IsComp (onSphere (win (halfImage c t e))) U → ∃! n, (r n).isSome ∧ V n = U)
    (f : ℕ → SphereMap)
    (hchart : ∀ n l p, r n = some (l, p) → ∃ x y, ChordChart (f n) (V n) x y ∧ (p.2 0).start = pt 0 ∧
      (p.2 0).finish = pole ∧ (p.2 0).trace = closure half ∧ (p.2 0).map (f n) = (outward c t e).inBlock (V n))
    (n : ℕ) (l : ℝ) (p : Dec hWin 1) (hn : r n = some (l, p)) :
    let σ := sInf {s : ℝ | 0 ≤ s ∧ pt (c.η (t + e.sign * s)) ∈ V n}
    let m := μ (pt ⁻¹' V n)
    let τ := i23_fill μ (f n) (p.2 0)
    (∀ s, 0 ≤ s → pt (c.η (t + e.sign * s)) ∈ V n → σ < s ∧ ENNReal.ofReal (s - σ) < m) ∧
      ENNReal.ofReal σ = (∑' k, match r k with
        | some (lk, _) => if lk < l then μ (pt ⁻¹' V k) else 0
        | none => 0) ∧
      τ 0 = 0 ∧ τ 1 = m ∧ ContinuousOn τ (Icc 0 1) ∧ StrictMonoOn τ (Icc 0 1) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, τ u ≠ ⊤ → f n ((p.2 0).run u) = pt (c.η (t + e.sign * (σ + (τ u).toReal))) := by
  intro σ m τ
  have hε : e.sign = -1 ∨ e.sign = 1 := by cases e <;> simp [Side.sign]
  have hε' : -e.sign = -1 ∨ -e.sign = 1 := by cases e <;> simp [Side.sign]
  set g : ℝ → ℂ := fun s => c.η (t + e.sign * s) with hg
  set G : ℝ → ℂ := fun s => c.η (t + -e.sign * s) with hG
  have hgc : Continuous g := hp.1.comp (by fun_prop)
  have hGc : Continuous G := hp.1.comp (by fun_prop)
  set F : Set ℂ := halfImage c t e with hF
  -- the two halves
  have hsides : F = g '' Ici 0 ∧ IsClosed F ∧ IsClosed (G '' Ici 0) ∧
      F ∪ G '' Ici 0 = univ ∧ μ (F ∩ G '' Ici 0) = 0 := by
    have hcl := isClosedMap_eta c hp
    have hpast : IsClosed (past c t) := hcl _ isClosed_Iic
    have hfut : IsClosed (future c t) := hcl _ isClosed_Ici
    have huni : past c t ∪ future c t = univ := by
      show c.η '' _ ∪ c.η '' _ = univ
      rw [← image_union, Iic_union_Ici, image_univ, hs.range_eq]
    have hnull := vol_past_future c μ hμ hp.1 t
    have hm : (fun s => c.η (t + -1 * s)) '' Ici 0 = past c t := by
      show _ = c.η '' Iic t
      have h := Set.image_const_sub_Ici t (0 : ℝ)
      rw [sub_zero] at h
      rw [← h, image_image]
      exact image_congr fun s _ => congrArg c.η (by ring)
    have hP : (fun s => c.η (t + 1 * s)) '' Ici 0 = future c t := by
      show _ = c.η '' Ici t
      have h := Set.image_const_add_Ici t (0 : ℝ)
      rw [add_zero] at h
      rw [← h, image_image]
      exact image_congr fun s _ => congrArg c.η (by ring)
    cases e with
    | left =>
      have h1 : g '' Ici 0 = past c t := hm
      have h2 : G '' Ici 0 = future c t := by
        rw [← hP]
        exact image_congr fun s _ => congrArg c.η (by simp [Side.sign])
      have h3 : F = past c t := rfl
      rw [h1, h2, h3]
      exact ⟨rfl, hpast, hfut, huni, hnull⟩
    | right =>
      have h1 : g '' Ici 0 = future c t := hP
      have h2 : G '' Ici 0 = past c t := by
        rw [← hm]
        exact image_congr fun s _ => congrArg c.η (by simp [Side.sign])
      have h3 : F = future c t := rfl
      rw [h1, h2, h3, union_comm, inter_comm]
      exact ⟨rfl, hfut, hpast, huni, hnull⟩
  obtain ⟨hFg, hFc, hOc, huni, hnull⟩ := hsides
  have hfr : μ (frontier F) = 0 := by
    refine measure_mono_null (fun x hx => ?_) hnull
    rw [frontier_eq_closure_inter_closure] at hx
    refine ⟨hFc.closure_eq ▸ hx.1, ?_⟩
    have h : Fᶜ ⊆ G '' Ici 0 := fun y hy => by
      have : y ∈ F ∪ G '' Ici 0 := huni ▸ mem_univ y
      exact this.resolve_left hy
    exact hOc.closure_subset_iff.2 h hx.2
  have h0int : g 0 ∉ interior F := by
    intro h
    have h' : G ⁻¹' interior F ∈ 𝓝 (0 : ℝ) := by
      refine (isOpen_interior.preimage hGc).mem_nhds ?_
      show G 0 ∈ interior F
      have : G 0 = g 0 := by simp [hg, hG]
      rwa [this]
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 h'
    have hsub : G '' Icc 0 (δ / 2) ⊆ F ∩ G '' Ici 0 := by
      rintro _ ⟨s, hs', rfl⟩
      refine ⟨interior_subset (hb ?_), ⟨s, hs'.1, rfl⟩⟩
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg hs'.1]
      linarith [hs'.2]
    have h1 := vol_image c μ hμ t (-e.sign) hε' (show (0 : ℝ) ≤ δ / 2 by linarith)
    have h2 : μ (G '' Icc 0 (δ / 2)) = 0 := measure_mono_null hsub hnull
    rw [h2, eq_comm, ENNReal.ofReal_eq_zero] at h1
    linarith
  -- components
  have hsame : ∀ U U' : Region, IsComp (onSphere (win F)) U → IsComp (onSphere (win F)) U' →
      ∀ z, z ∈ U → z ∈ U' → U = U' := by
    rintro U U' ⟨z1, -, rfl⟩ ⟨z2, -, rfl⟩ z h1 h2
    rw [connectedComponentIn_eq h1, connectedComponentIn_eq h2]
  have hbd : ∀ U : Region, IsComp (onSphere (win F)) U → IsOpen U →
      μ (closure (pt ⁻¹' U) \ (pt ⁻¹' U)) = 0 := by
    rintro U ⟨z, hz, hU⟩ hUo
    refine measure_mono_null (fun x hx => ?_) hfr
    have hsub : pt ⁻¹' U ⊆ interior F := fun y hy => by
      rw [hU] at hy
      obtain ⟨y', hy', e'⟩ := connectedComponentIn_subset _ _ hy
      exact OnePoint.coe_injective e' ▸ hy'
    refine ⟨closure_mono (hsub.trans interior_subset) hx.1, fun hxi => hx.2 ?_⟩
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 isOpen_interior x hxi
    obtain ⟨y, hyb, hyU⟩ := mem_closure_iff.1 hx.1 _ Metric.isOpen_ball (Metric.mem_ball_self hδ)
    have hpre : IsPreconnected (pt '' Metric.ball x δ) :=
      (convex_ball x δ).isPreconnected.image _ OnePoint.continuous_coe.continuousOn
    have h1 : pt '' Metric.ball x δ ⊆ connectedComponentIn (onSphere (win F)) (pt y) :=
      hpre.subset_connectedComponentIn ⟨y, hyb, rfl⟩ (image_mono hb)
    have h2 : U = connectedComponentIn (onSphere (win F)) (pt y) := by
      change pt y ∈ U at hyU
      rw [hU] at hyU ⊢
      exact connectedComponentIn_eq hyU
    show pt x ∈ U
    rw [h2]
    exact h1 ⟨x, Metric.mem_ball_self hδ, rfl⟩
  -- the outward curve
  obtain ⟨q, E, hq1, hq2, hrun, hqc⟩ := outward_path c μ hμ hp t e
  set ρ : ℝ → ℝ := fun s => s / (1 + s) with hρ
  set κ : ℝ → ℝ := fun u => u / (1 - u) with hκ
  have hρκ : ∀ u : ℝ, u < 1 → ρ (κ u) = u := fun u hu => by
    show u / (1 - u) / (1 + u / (1 - u)) = u
    have : (1 : ℝ) - u ≠ 0 := by linarith
    field_simp
    ring
  have hκρ : ∀ s : ℝ, 0 ≤ s → κ (ρ s) = s := fun s hs0 => by
    show s / (1 + s) / (1 - s / (1 + s)) = s
    have : (1 : ℝ) + s ≠ 0 := by positivity
    field_simp
    ring
  have hρm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → ρ a ≤ ρ b := fun a b ha hab => by
    show a / (1 + a) ≤ b / (1 + b)
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hρ1 : ∀ s : ℝ, 0 ≤ s → ρ s < 1 := fun s hs0 =>
    (div_lt_one (by linarith)).2 (by linarith)
  have hρ0 : ∀ s : ℝ, 0 ≤ s → 0 ≤ ρ s := fun s hs0 => div_nonneg hs0 (by linarith)
  have hκm : ∀ x y : ℝ, x < y → y < 1 → κ x < κ y := fun x y hxy hy => by
    show x / (1 - x) < y / (1 - y)
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  have hκ0 : ∀ u : ℝ, 0 ≤ u → u < 1 → 0 ≤ κ u := fun u hu hu1 => div_nonneg hu (by linarith)
  have hρI : ∀ s : ℝ, 0 ≤ s → ρ s ∈ unitInterval := fun s hs0 => ⟨hρ0 s hs0, (hρ1 s hs0).le⟩
  have hqρ : ∀ (s : ℝ) (hs0 : 0 ≤ s), q ⟨ρ s, hρI s hs0⟩ = pt (g s) := fun s hs0 => by
    rw [hq1 _ (hρ1 s hs0)]
    show pt (g (κ (ρ s))) = pt (g s)
    rw [hκρ s hs0]
  have hqfin : ∀ (v : I) (x : ℂ), q v = pt x → (v : ℝ) < 1 ∧ x = g (κ v) := by
    intro v x h
    rcases v.2.2.lt_or_eq with hv | hv
    · rw [hq1 v hv] at h
      exact ⟨hv, (OnePoint.coe_injective h).symm⟩
    · rw [hq2 v hv] at h
      exact absurd h.symm (OnePoint.coe_ne_infty x)
  -- the block of a component with a chart
  have key : ∀ (f : SphereMap) (b : Curve) (U : Region), IsComp (onSphere (win F)) U →
      Extended f half U → b.start = pt 0 → b.finish = pole → b.trace = closure half →
      b.map f = (outward c t e).inBlock U →
      ∃ (v0 v1 : I) (χ : I → I), (v0 : ℝ) < 1 ∧ v0 < v1 ∧ (outward c t e).firstIn U = E v0 ∧
        sInf {s : ℝ | 0 ≤ s ∧ pt (g s) ∈ U} = κ v0 ∧
        closure (pt ⁻¹' U) = g '' {s | κ v0 ≤ s ∧ ρ s ≤ v1} ∧
        (∀ s, 0 ≤ s → pt (g s) ∈ U → κ v0 < s ∧ ρ s ≤ v1 ∧ ((v1 : ℝ) < 1 → s < κ v1)) ∧
        (∃ s, 0 ≤ s ∧ pt (g s) ∈ U) ∧
        Continuous χ ∧ StrictMono χ ∧ χ 0 = v0 ∧ χ 1 = v1 ∧ ∀ u : I, f (b.run u) = q (χ u) := by
    intro f b U hU hf hb0 hb1 hbt hbm
    have hUo : IsOpen U := hf.1.2.1.1
    have hUsub : U ⊆ pt '' interior F := by
      obtain ⟨z, -, h⟩ := hU
      rw [h]
      exact connectedComponentIn_subset _ _
    have hUF : ∀ x, pt x ∈ U → x ∈ interior F := fun x hx => by
      obtain ⟨y, hy, e'⟩ := hUsub hx
      exact OnePoint.coe_injective e' ▸ hy
    have hex : ∃ s, 0 ≤ s ∧ pt (g s) ∈ U := by
      obtain ⟨z, hz, h⟩ := hU
      have hzU : z ∈ U := h ▸ mem_connectedComponentIn hz
      obtain ⟨x, hx, rfl⟩ := hUsub hzU
      have hxF : x ∈ g '' Ici 0 := hFg ▸ interior_subset hx
      obtain ⟨s, hs0, rfl⟩ := hxF
      exact ⟨s, hs0, hzU⟩
    have hne : {v : I | q v ∈ U}.Nonempty := by
      obtain ⟨s, hs0, hsU⟩ := hex
      exact ⟨⟨ρ s, hρI s hs0⟩, show q _ ∈ U by rw [hqρ s hs0]; exact hsU⟩
    have h1 : q 1 ∉ U := by
      rw [hq2 1 (by simp)]
      intro h
      obtain ⟨y, -, e'⟩ := hUsub h
      exact OnePoint.coe_ne_infty y e'
    obtain ⟨hfirst, χ, hχc, hχm, hχ0, hχ1, hχ, h01⟩ :=
      block_path hrun hqc hf hb0 hb1 hbt hbm hne h1
    set v0 := sInf {v : I | q v ∈ U} with hv0
    set v1 := sSup {v : I | q v ∈ U} with hv1
    have hv01 : (v0 : ℝ) < 1 := lt_of_lt_of_le (show (v0 : ℝ) < v1 from h01) v1.2.2
    -- the closure of the component
    have hcl : closure U = f '' closure half := by
      refine Subset.antisymm ?_ ?_
      · have hcpt : IsCompact (f '' closure half) :=
          (isClosed_closure.isCompact).image_of_continuousOn hf.2
        refine closure_minimal ?_ hcpt.isClosed
        rw [← hf.1.2.2.1.image_eq]
        exact image_mono subset_closure
      · rw [← hf.1.2.2.1.image_eq]
        exact hf.2.image_closure
    have htr : closure U = q '' Icc v0 v1 := by
      have h2 : χ '' Iic (1 : I) = Icc v0 v1 := by rw [image_Iic_eq hχc hχm, hχ0, hχ1]
      rw [hcl, ← hbt, ← h2, image_image]
      show f '' (b.run '' unitInterval) = _
      rw [image_image]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨⟨w, hw⟩, show (⟨w, hw⟩ : I) ≤ 1 from hw.2, (hχ ⟨w, hw⟩).symm⟩
      · rintro _ ⟨w, -, rfl⟩
        exact ⟨w, w.2, hχ w⟩
    have hmemS : ∀ s, 0 ≤ s → pt (g s) ∈ U → (v0 : ℝ) ≤ ρ s ∧ ρ s ≤ v1 := by
      intro s hs0 hsU
      have h : (⟨ρ s, hρI s hs0⟩ : I) ∈ {v : I | q v ∈ U} := by
        show q _ ∈ U
        rw [hqρ s hs0]
        exact hsU
      exact ⟨sInf_le h, le_sSup h⟩
    have hσ : sInf {s : ℝ | 0 ≤ s ∧ pt (g s) ∈ U} = κ v0 := by
      set T := {s : ℝ | 0 ≤ s ∧ pt (g s) ∈ U} with hT
      have hTne : T.Nonempty := hex
      have hTb : BddBelow T := ⟨0, fun s hs' => hs'.1⟩
      have hσ0 : 0 ≤ sInf T := le_csInf hTne fun s hs' => hs'.1
      refine le_antisymm ?_ (le_csInf hTne fun s hs' => ?_)
      · have h : (⟨ρ (sInf T), hρI _ hσ0⟩ : I) ≤ v0 := by
          refine le_sInf fun v hv => ?_
          change q v ∈ U at hv
          have hv1' : (v : ℝ) < 1 := lt_of_le_of_ne v.2.2 fun h => by
            have : v = 1 := Subtype.ext h
            exact h1 (this ▸ hv)
          have hmem : κ v ∈ T := ⟨hκ0 _ v.2.1 hv1', by rwa [hq1 v hv1'] at hv⟩
          show ρ (sInf T) ≤ v
          exact (hρm _ _ hσ0 (csInf_le hTb hmem)).trans_eq (hρκ _ hv1')
        have h' : ρ (sInf T) ≤ v0 := h
        rcases h'.lt_or_eq with h2 | h2
        · exact ((hκρ _ hσ0).symm.trans_le (hκm _ _ h2 hv01).le)
        · rw [← h2, hκρ _ hσ0]
      · have h := (hmemS s hs'.1 hs'.2).1
        rcases h.lt_or_eq with h2 | h2
        · exact (hκm _ _ h2 (hρ1 s hs'.1)).le.trans_eq (hκρ s hs'.1)
        · rw [h2, hκρ s hs'.1]
    have hρκv0 : ρ (κ v0) = v0 := hρκ _ hv01
    have hκv0 : 0 ≤ κ v0 := hκ0 _ v0.2.1 hv01
    have hge : ∀ s, κ v0 ≤ s → (v0 : ℝ) ≤ ρ s := fun s h =>
      hρκv0.symm.trans_le (hρm _ _ hκv0 h)
    have hclW : closure (pt ⁻¹' U) = g '' {s | κ v0 ≤ s ∧ ρ s ≤ v1} := by
      have hemb : closure (pt ⁻¹' U) = pt ⁻¹' closure U := by
        have h2 : pt '' (pt ⁻¹' U) = U :=
          image_preimage_eq_of_subset (hUsub.trans (image_subset_range _ _))
        have h3 := OnePoint.isOpenEmbedding_coe.isEmbedding.closure_eq_preimage_closure_image
          (pt ⁻¹' U : Set ℂ)
        rw [h3]
        exact congrArg (fun A => pt ⁻¹' closure A) h2
      rw [hemb, htr]
      ext x
      constructor
      · rintro ⟨v, hv, h⟩
        obtain ⟨hv1', rfl⟩ := hqfin v x h
        refine ⟨κ v, ⟨?_, ?_⟩, rfl⟩
        · rcases (show (v0 : ℝ) ≤ v from hv.1).lt_or_eq with h2 | h2
          · exact (hκm _ _ h2 hv1').le
          · rw [h2]
        · rw [hρκ _ hv1']
          exact hv.2
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hs0 : 0 ≤ s := hκv0.trans hs1
        exact ⟨⟨ρ s, hρI s hs0⟩, ⟨hge s hs1, hs2⟩, hqρ s hs0⟩
    refine ⟨v0, v1, χ, hv01, h01, hfirst, hσ, hclW, fun s hs0 hsU => ?_, hex, hχc, hχm, hχ0, hχ1,
      hχ⟩
    -- the times in the component are inner points
    have hTo : IsOpen (g ⁻¹' (pt ⁻¹' U)) :=
      (hUo.preimage OnePoint.continuous_coe).preimage hgc
    have hspos : 0 < s := lt_of_le_of_ne hs0 fun h => h0int (hUF _ (h ▸ hsU))
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 hTo s hsU
    set d := min (δ / 2) (s / 2) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by linarith)
    have hdδ : d ≤ δ / 2 := min_le_left _ _
    have hds : d ≤ s / 2 := min_le_right _ _
    have hsub : pt (g (s - d)) ∈ U := by
      refine hb (?_ : s - d ∈ Metric.ball s δ)
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    have hadd : pt (g (s + d)) ∈ U := by
      refine hb (?_ : s + d ∈ Metric.ball s δ)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]
      linarith
    have hlo : κ v0 ≤ s - d := by
      rw [← hσ]
      exact csInf_le ⟨0, fun x hx => hx.1⟩ ⟨by linarith, hsub⟩
    have hhi := (hmemS (s + d) (by linarith) hadd).2
    refine ⟨by linarith, (hmemS s hs0 hsU).2, fun hv1' => ?_⟩
    have h2 : κ (ρ (s + d)) ≤ κ v1 := by
      rcases hhi.lt_or_eq with h | h
      · exact (hκm _ _ h hv1').le
      · rw [h]
    rw [hκρ _ (by linarith)] at h2
    linarith
  -- the area of an initial stretch of a block
  have harea : ∀ v0 w : I, (v0 : ℝ) < 1 → v0 ≤ w →
      μ (g '' {s | κ v0 ≤ s ∧ ρ s ≤ w}) =
        ENNReal.ofReal w / ENNReal.ofReal (1 - w) - ENNReal.ofReal (κ v0) := by
    intro v0 w hv0 hvw
    have hκv0 : 0 ≤ κ v0 := hκ0 _ v0.2.1 hv0
    rcases w.2.2.lt_or_eq with hw | hw
    · have hset : {s | κ v0 ≤ s ∧ ρ s ≤ w} = Icc (κ v0) (κ w) := by
        ext s
        constructor
        · rintro ⟨h1, h2⟩
          have hs0 : 0 ≤ s := hκv0.trans h1
          refine ⟨h1, (hκρ s hs0).symm.trans_le ?_⟩
          rcases h2.lt_or_eq with h | h
          · exact (hκm _ _ h hw).le
          · rw [h]
        · rintro ⟨h1, h2⟩
          have hs0 : 0 ≤ s := hκv0.trans h1
          exact ⟨h1, (hρm _ _ hs0 h2).trans_eq (hρκ _ hw)⟩
      have hle : κ v0 ≤ κ w := by
        rcases (show (v0 : ℝ) ≤ w from hvw).lt_or_eq with h | h
        · exact (hκm _ _ h hw).le
        · rw [h]
      rw [hset, hg, vol_image c μ hμ t e.sign hε hle, ENNReal.ofReal_sub _ hκv0]
      congr 1
      exact ENNReal.ofReal_div_of_pos (by linarith)
    · have htop : μ (g '' {s | κ v0 ≤ s ∧ ρ s ≤ w}) = ⊤ := by
        refine ENNReal.eq_top_of_forall_nnreal_le fun a => ?_
        have hsub : g '' Icc (κ v0) (κ v0 + a) ⊆ g '' {s | κ v0 ≤ s ∧ ρ s ≤ w} := by
          refine image_mono fun s hs' => ⟨hs'.1, ?_⟩
          rw [hw]
          exact (hρ1 s (hκv0.trans hs'.1)).le
        refine le_trans ?_ (measure_mono hsub)
        rw [hg, vol_image c μ hμ t e.sign hε (le_add_of_nonneg_right a.coe_nonneg),
          add_sub_cancel_left, ENNReal.ofReal_coe_nnreal]
      rw [htop, hw]
      simp
  -- the block `n`
  obtain ⟨x, y, hch, hb0, hb1, hbt, hbm⟩ := hchart n l p hn
  have hf : Extended (f n) half (V n) := hch.1
  have hUn := hcomp n (by rw [hn]; rfl)
  obtain ⟨v0, v1, χ, hv01, h01, hfirst, hσv, hclW, hinner, hex, hχc, hχm, hχ0, hχ1, hχ⟩ :=
    key (f n) (p.2 0) (V n) hUn hf hb0 hb1 hbt hbm
  have hσ : σ = κ v0 := hσv
  have hκv0 : 0 ≤ κ v0 := hκ0 _ v0.2.1 hv01
  have hm : m = ENNReal.ofReal v1 / ENNReal.ofReal (1 - v1) - ENNReal.ofReal (κ v0) := by
    rw [← harea v0 v1 hv01 h01.le, ← hclW]
    refine le_antisymm (measure_mono subset_closure) ?_
    have hcov : closure (pt ⁻¹' V n) ⊆
        (pt ⁻¹' V n) ∪ (closure (pt ⁻¹' V n) \ (pt ⁻¹' V n)) := fun z hz => by
      by_cases h : z ∈ pt ⁻¹' V n
      exacts [Or.inl h, Or.inr ⟨hz, h⟩]
    refine le_trans (measure_mono hcov) ?_
    refine (measure_union_le _ _).trans_eq ?_
    rw [hbd _ hUn hf.1.2.1.1, add_zero]
  -- the filled area
  set Ψ : ℝ → ℝ≥0∞ := fun w =>
    ENNReal.ofReal w / ENNReal.ofReal (1 - w) - ENNReal.ofReal (κ v0) with hΨ
  have hΨlt : ∀ w : ℝ, w < 1 → Ψ w = ENNReal.ofReal (κ w - κ v0) := fun w hw => by
    rw [ENNReal.ofReal_sub _ hκv0]
    show _ - _ = _
    congr 1
    exact (ENNReal.ofReal_div_of_pos (by linarith)).symm
  have hχI : ∀ u : I, v0 ≤ χ u ∧ χ u ≤ v1 := fun u =>
    ⟨hχ0 ▸ hχm.monotone (show (0 : I) ≤ u from u.2.1),
      hχ1 ▸ hχm.monotone (show u ≤ (1 : I) from u.2.2)⟩
  have hτ : ∀ u : I, τ u = Ψ (χ u) := by
    intro u
    have hset : f n '' (half ∩ (p.2 0).run '' Icc 0 (u : ℝ)) = V n ∩ q '' Icc v0 (χ u) := by
      have himg : χ '' Iic u = Icc v0 (χ u) := by rw [image_Iic_eq hχc hχm, hχ0]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, ⟨hz, w, hw, rfl⟩, rfl⟩
        have hwI : w ∈ unitInterval := ⟨hw.1, hw.2.trans u.2.2⟩
        refine ⟨hf.1.2.2.1.mapsTo hz, χ ⟨w, hwI⟩, ?_, (hχ ⟨w, hwI⟩).symm⟩
        rw [← himg]
        exact ⟨⟨w, hwI⟩, hw.2, rfl⟩
      · rintro z ⟨hzV, v, hv, rfl⟩
        rw [← himg] at hv
        obtain ⟨w, hw, rfl⟩ := hv
        refine ⟨(p.2 0).run w, ⟨?_, w, ⟨w.2.1, hw⟩, rfl⟩, hχ w⟩
        by_contra hnot
        have hwc : (p.2 0).run w ∈ closure half := hbt ▸ mem_image_of_mem _ w.2
        exact maps_boundary hf hwc hnot (by rw [hχ w]; exact hzV)
    have hsetW : pt ⁻¹' (V n ∩ q '' Icc v0 (χ u)) =
        pt ⁻¹' V n ∩ g '' {s | κ v0 ≤ s ∧ ρ s ≤ χ u} := by
      ext z
      refine and_congr_right fun _ => ⟨?_, ?_⟩
      · rintro ⟨v, hv, h⟩
        obtain ⟨hv1', rfl⟩ := hqfin v z h
        refine ⟨κ v, ⟨?_, ?_⟩, rfl⟩
        · rcases (show (v0 : ℝ) ≤ v from hv.1).lt_or_eq with h2 | h2
          · exact (hκm _ _ h2 hv1').le
          · rw [h2]
        · rw [hρκ _ hv1']
          exact hv.2
      · rintro ⟨s, ⟨hs1, hs2⟩, rfl⟩
        have hs0 : 0 ≤ s := hκv0.trans hs1
        refine ⟨⟨ρ s, hρI s hs0⟩, ⟨?_, hs2⟩, hqρ s hs0⟩
        show (v0 : ℝ) ≤ ρ s
        exact (hρκ _ hv01).symm.trans_le (hρm _ _ hκv0 hs1)
    show μ (pt ⁻¹' (f n '' (half ∩ (p.2 0).run '' Icc 0 (u : ℝ)))) = _
    rw [hset, hsetW]
    have hsub : g '' {s | κ v0 ≤ s ∧ ρ s ≤ χ u} ⊆ closure (pt ⁻¹' V n) := by
      rw [hclW]
      exact image_mono fun s hs' => ⟨hs'.1, hs'.2.trans (hχI u).2⟩
    show _ = ENNReal.ofReal (χ u) / ENNReal.ofReal (1 - χ u) - ENNReal.ofReal (κ v0)
    rw [← harea v0 (χ u) hv01 (hχI u).1]
    refine le_antisymm (measure_mono inter_subset_right) ?_
    have hcov : g '' {s | κ v0 ≤ s ∧ ρ s ≤ χ u} ⊆
        (pt ⁻¹' V n ∩ g '' {s | κ v0 ≤ s ∧ ρ s ≤ χ u}) ∪
          (closure (pt ⁻¹' V n) \ (pt ⁻¹' V n)) := fun z hz => by
      by_cases h : z ∈ pt ⁻¹' V n
      · exact Or.inl ⟨h, hz⟩
      · exact Or.inr ⟨hsub hz, h⟩
    refine (measure_mono hcov).trans ((measure_union_le _ _).trans_eq ?_)
    rw [hbd _ hUn hf.1.2.1.1, add_zero]
  have hΨc : ContinuousOn Ψ (Icc 0 1) := by
    intro w hw
    refine ContinuousAt.continuousWithinAt ?_
    have h1 : Tendsto (fun w : ℝ => ENNReal.ofReal w / ENNReal.ofReal (1 - w)) (𝓝 w)
        (𝓝 (ENNReal.ofReal w / ENNReal.ofReal (1 - w))) := by
      refine ENNReal.Tendsto.div (ENNReal.continuous_ofReal.tendsto w) ?_
        ((ENNReal.continuous_ofReal.comp (continuous_const.sub continuous_id)).tendsto w)
        (Or.inl ENNReal.ofReal_ne_top)
      rcases hw.2.lt_or_eq with h | h
      · exact Or.inr (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith)
      · exact Or.inl (by rw [h]; simp)
    exact ((ENNReal.continuous_sub_right _).tendsto _).comp h1
  have hΨm : ∀ a b : I, v0 ≤ a → a < b → Ψ a < Ψ b := by
    intro a b ha hab
    have hab' : (a : ℝ) < b := hab
    have ha1 : (a : ℝ) < 1 := hab'.trans_le b.2.2
    have hle : κ v0 ≤ κ a := by
      rcases (show (v0 : ℝ) ≤ a from ha).lt_or_eq with h | h
      · exact (hκm _ _ h ha1).le
      · rw [h]
    rw [hΨlt _ ha1]
    rcases b.2.2.lt_or_eq with hb | hb
    · have h := hκm _ _ hab' hb
      rw [hΨlt _ hb, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    · have : Ψ b = ⊤ := by
        rw [hΨ, hb]
        simp
      rw [this]
      exact ENNReal.ofReal_lt_top
  have hτ0 : τ 0 = 0 := by
    have h := hτ 0
    rw [hχ0, hΨlt _ hv01, sub_self, ENNReal.ofReal_zero] at h
    exact h
  have hτ1 : τ 1 = m := by
    have h := hτ 1
    rw [hχ1] at h
    exact h.trans hm.symm
  refine ⟨fun s hs0 hsU => ?_, ?_, hτ0, hτ1, ?_, ?_, ?_⟩
  · obtain ⟨h1, -, h2⟩ := hinner s hs0 hsU
    rw [hσ]
    refine ⟨h1, ?_⟩
    rw [hm]
    rcases v1.2.2.lt_or_eq with hv | hv
    · change ENNReal.ofReal (s - κ v0) < Ψ v1
      rw [hΨlt _ hv, ENNReal.ofReal_lt_ofReal_iff (by linarith [h2 hv])]
      linarith [h2 hv]
    · rw [hv]
      simp
  · -- the time at which the block opens
    set W : ℕ → Set ℂ := fun k => match r k with
      | some (lk, _) => if lk < l then pt ⁻¹' V k else ∅
      | none => ∅ with hW
    have hsum : (fun k => match r k with
        | some (lk, _) => if lk < l then μ (pt ⁻¹' V k) else 0
        | none => 0) = fun k => μ (W k) := by
      funext k
      simp only [hW]
      rcases r k with _ | ⟨lk, pk⟩
      · simp
      · by_cases h : lk < l <;> simp [h]
    have hWmem : ∀ k z, z ∈ W k →
        ∃ lk pk, r k = some (lk, pk) ∧ lk < l ∧ pt z ∈ V k := by
      intro k z hz
      simp only [hW] at hz
      rcases hk : r k with _ | ⟨lk, pk⟩
      · rw [hk] at hz
        exact hz.elim
      · rw [hk] at hz
        by_cases h : lk < l
        · simp only [ite_eq_left h] at hz
          exact ⟨lk, pk, rfl, h, hz⟩
        · simp only [ite_eq_right h] at hz
          exact hz.elim
    have hWo : ∀ k, IsOpen (W k) := by
      intro k
      simp only [hW]
      rcases hk : r k with _ | ⟨lk, pk⟩
      · exact isOpen_empty
      · obtain ⟨x', y', hch', -⟩ := hchart k lk pk hk
        by_cases h : lk < l
        · simp only [ite_eq_left h]
          exact hch'.1.1.2.1.1.preimage OnePoint.continuous_coe
        · simp only [ite_eq_right h]
          exact isOpen_empty
    have hdisj : Pairwise (Function.onFun Disjoint W) := by
      intro j k hjk
      refine Set.disjoint_left.2 fun z hj hk => hjk ?_
      obtain ⟨lj, pj, ej, -, hzj⟩ := hWmem j z hj
      obtain ⟨lk, pk, ek, -, hzk⟩ := hWmem k z hk
      have hj' := hcomp j (by rw [ej]; rfl)
      have hk' := hcomp k (by rw [ek]; rfl)
      have hVV : V j = V k := hsame _ _ hj' hk' _ hzj hzk
      exact (hall _ hk').unique ⟨by rw [ej]; rfl, hVV⟩ ⟨by rw [ek]; rfl, rfl⟩
    rw [hsum, ← measure_iUnion hdisj fun k => (hWo k).measurableSet]
    have hvol : μ (g '' Icc 0 (κ v0)) = ENNReal.ofReal σ := by
      rw [hg, vol_image c μ hμ t e.sign hε hκv0, sub_zero, hσ]
    have hbefore : ∀ k z, z ∈ W k → z ∈ g '' Icc 0 (κ v0) := by
      intro k z hz
      obtain ⟨lk, pk, ek, hlt, hzk⟩ := hWmem k z hz
      obtain ⟨x', y', hch', hb0', hb1', hbt', hbm'⟩ := hchart k lk pk ek
      have hk' := hcomp k (by rw [ek]; rfl)
      obtain ⟨u0, u1, -, hu01, -, hfirst', -, hclW', -, -, -, -, -, -, -⟩ :=
        key (f k) (pk.2 0) (V k) hk' hch'.1 hb0' hb1' hbt' hbm'
      have hu : u0 < v0 := by
        refine E.lt_iff_lt.1 (show (E u0 : ℝ) < E v0 from ?_)
        rw [← hfirst', ← hfirst, ← hlab k lk pk ek, ← hlab n l p hn]
        exact hlt
      have hκu : κ u0 < κ v0 := hκm _ _ hu hv01
      have hzc : z ∈ closure (pt ⁻¹' V k) := subset_closure hzk
      rw [hclW'] at hzc
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hzc
      have hu0n : 0 ≤ κ u0 := hκ0 _ u0.2.1 (lt_trans (show (u0 : ℝ) < v0 from hu) hv01)
      refine ⟨s, ⟨hu0n.trans hs1, ?_⟩, rfl⟩
      by_contra hcon
      rw [not_le] at hcon
      obtain ⟨s', hs'0, hs'U⟩ := hex
      obtain ⟨hs'1, hs'2, -⟩ := hinner s' hs'0 hs'U
      set z1 := min s s' with hz1
      have hz1v : κ v0 < z1 := lt_min hcon hs'1
      have hsubk : g '' Icc (κ v0) z1 ⊆ closure (pt ⁻¹' V k) := by
        rw [hclW']
        refine image_mono fun a ha => ⟨hκu.le.trans ha.1, ?_⟩
        exact (hρm _ _ (hκv0.trans ha.1) (ha.2.trans (min_le_left _ _))).trans hs2
      have hsubn : g '' Icc (κ v0) z1 ⊆ closure (pt ⁻¹' V n) := by
        rw [hclW]
        refine image_mono fun a ha => ⟨ha.1, ?_⟩
        exact (hρm _ _ (hκv0.trans ha.1) (ha.2.trans (min_le_right _ _))).trans hs'2
      have hVne : V k ≠ V n := by
        intro h
        have hkn : k = n := (hall _ hUn).unique ⟨by rw [ek]; rfl, h⟩ ⟨by rw [hn]; rfl, rfl⟩
        rw [hkn, hn] at ek
        injection ek with ek
        have h' : l = lk := congrArg Prod.fst ek
        rw [h'] at hlt
        exact lt_irrefl _ hlt
      have hnul : μ (g '' Icc (κ v0) z1) = 0 := by
        refine measure_mono_null (fun a ha => ?_)
          (measure_union_null (hbd _ hk' hch'.1.1.2.1.1) (hbd _ hUn hf.1.2.1.1))
        by_cases h : pt a ∈ V k
        · exact Or.inr ⟨hsubn ha, fun h' => hVne (hsame _ _ hk' hUn _ h h')⟩
        · exact Or.inl ⟨hsubk ha, h⟩
      rw [hg, vol_image c μ hμ t e.sign hε hz1v.le, ENNReal.ofReal_eq_zero] at hnul
      linarith
    refine le_antisymm ?_ ?_
    · have hcov : g '' Icc 0 (κ v0) ⊆ (⋃ k, W k) ∪ frontier F := by
        rintro _ ⟨s, hs', rfl⟩
        have hsF : g s ∈ F := hFg ▸ mem_image_of_mem g (show s ∈ Ici (0 : ℝ) from hs'.1)
        by_cases hi : g s ∈ interior F
        swap
        · exact Or.inr ⟨subset_closure hsF, hi⟩
        left
        have hz : pt (g s) ∈ onSphere (win F) := ⟨g s, hi, rfl⟩
        have hU : IsComp (onSphere (win F))
            (connectedComponentIn (onSphere (win F)) (pt (g s))) := ⟨_, hz, rfl⟩
        obtain ⟨k, ⟨hk, hVk⟩, -⟩ := hall _ hU
        obtain ⟨⟨lk, pk⟩, ek⟩ := Option.isSome_iff_exists.1 hk
        have hsV : pt (g s) ∈ V k := by
          rw [hVk]
          exact mem_connectedComponentIn hz
        obtain ⟨x', y', hch', hb0', hb1', hbt', hbm'⟩ := hchart k lk pk ek
        obtain ⟨u0, u1, -, hu01, -, hfirst', -, -, hinner', -, -, -, -, -, -⟩ :=
          key (f k) (pk.2 0) (V k) (hcomp k hk) hch'.1 hb0' hb1' hbt' hbm'
        have h1 := (hinner' s hs'.1 hsV).1
        have h2 : κ u0 < κ v0 := h1.trans_le hs'.2
        have hu : u0 < v0 := by
          show (u0 : ℝ) < v0
          by_contra hcon
          rw [not_lt] at hcon
          rcases hcon.lt_or_eq with h | h
          · exact absurd h2 (not_lt.2 (hκm _ _ h hu01).le)
          · rw [h] at h2
            exact lt_irrefl _ h2
        have hlt : lk < l := by
          rw [hlab k lk pk ek, hlab n l p hn, hfirst', hfirst]
          exact E.strictMono hu
        refine mem_iUnion.2 ⟨k, ?_⟩
        simp only [hW, ek, ite_eq_left hlt]
        exact hsV
      rw [← hvol]
      refine (measure_mono hcov).trans ((measure_union_le _ _).trans_eq ?_)
      rw [hfr, add_zero]
    · rw [← hvol]
      exact measure_mono (iUnion_subset fun k z hz => hbefore k z hz)
  · have hχr : ContinuousOn (fun u : ℝ => (χ (projIcc 0 1 zero_le_one u) : ℝ)) (Icc 0 1) :=
      (continuous_subtype_val.comp (hχc.comp continuous_projIcc)).continuousOn
    refine (hΨc.comp hχr fun u _ => (χ _).2).congr fun u hu => ?_
    rw [Function.comp_apply, projIcc_of_mem _ hu]
    exact hτ ⟨u, hu⟩
  · intro a ha b hb hab
    have h1 := hτ ⟨a, ha⟩
    have h2 := hτ ⟨b, hb⟩
    change τ a = _ at h1
    change τ b = _ at h2
    rw [h1, h2]
    exact hΨm _ _ (hχI _).1 (hχm (show (⟨a, ha⟩ : I) < ⟨b, hb⟩ from hab))
  · intro u hu htop
    have h1 := hτ ⟨u, hu⟩
    change τ u = _ at h1
    set w := χ ⟨u, hu⟩ with hw
    have hw1 : (w : ℝ) < 1 := by
      refine lt_of_le_of_ne w.2.2 fun h => htop ?_
      rw [h1, hΨ, h]
      simp
    have hle : κ v0 ≤ κ w := by
      rcases (show (v0 : ℝ) ≤ w from (hχI _).1).lt_or_eq with h | h
      · exact (hκm _ _ h hw1).le
      · rw [h]
    have h2 : σ + (τ u).toReal = κ w := by
      rw [h1, hΨlt _ hw1, ENNReal.toReal_ofReal (by linarith), hσ]
      ring
    have h3 := hχ ⟨u, hu⟩
    change f n ((p.2 0).run u) = q w at h3
    rw [h3, hq1 _ hw1, h2]
