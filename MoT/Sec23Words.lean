import IGBlueprint.S32ContourData

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal
open IGBlueprint
namespace MoT.Sec23

/-! ### The record of an interval -/

/-- `φ` maps the unit disk conformally onto `U`, takes `0` to `x` and a positive number to `y`. -/
def IsChart (U : Set ℂ) (x y : ℂ) (φ : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ φ (ball 0 1) ∧ InjOn φ (ball 0 1) ∧ φ '' ball 0 1 = U ∧ φ 0 = x ∧
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ φ s = y

/-- The place of `z` in the disk, in the chart of `U` given by `x` and `y`; `∞` if there is none. -/
def recValue (U : Set ℂ) (x y z : ℂ) : OnePoint ℂ :=
  open Classical in
  if h : z ∈ U ∧ ∃ φ, IsChart U x y φ then
    ((Function.invFunOn h.2.choose (ball 0 1) z : ℂ) : OnePoint ℂ)
  else OnePoint.infty

/-- The record of the interval `[a, b]` of the curve `η`, with the time labels `q`. -/
def intervalRec {ι : Type*} (q : ι → ℝ) (a b : ℝ) (η : ℝ → ℂ) : ι × ι × ι → OnePoint ℂ :=
  open Classical in
  fun t =>
    if q t.1 ∈ Ioo a b ∧ q t.2.1 ∈ Ioo a b ∧ q t.2.2 ∈ Ioo a b then
      recValue (connectedComponentIn (interior (η '' Icc a b)) (η (q t.1)))
        (η (q t.1)) (η (q t.2.1)) (η (q t.2.2))
    else OnePoint.infty

/-- The exterior record of `(-∞, a]`: entry `n` is the record of `[a - (n + 1), a]`. -/
def pastRec {ι : Type*} (q : ι → ℝ) (a : ℝ) (η : ℝ → ℂ) : ℕ → ι × ι × ι → OnePoint ℂ :=
  fun n => intervalRec q (a - (n + 1)) a η

/-- The exterior record of `[b, ∞)`: entry `n` is the record of `[b, b + (n + 1)]`. -/
def futureRec {ι : Type*} (q : ι → ℝ) (b : ℝ) (η : ℝ → ℂ) : ℕ → ι × ι × ι → OnePoint ℂ :=
  fun n => intervalRec q b (b + (n + 1)) η

/-- Two charts of the same data are equal on the disk. -/
theorem IsChart.eqOn {U : Set ℂ} {x y : ℂ} {φ ψ : ℂ → ℂ} (hφ : IsChart U x y φ)
    (hψ : IsChart U x y ψ) : EqOn φ ψ (ball 0 1) := by
  obtain ⟨hφd, hφi, hφim, hφ0, s, hs0, hs1, hs⟩ := hφ
  obtain ⟨hψd, hψi, hψim, hψ0, r, hr0, hr1, hr⟩ := hψ
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hψd hψi with he
  have hed : DifferentiableOn ℂ e.symm U := by
    rw [← hψim]; exact QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hψd hψi
  have hleft : ∀ w ∈ ball (0 : ℂ) 1, e.symm (ψ w) = w := fun w hw =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hψd hψi hw
  have hmaps : MapsTo φ (ball 0 1) U := fun w hw => hφim ▸ mem_image_of_mem φ hw
  have hright : ∀ z ∈ U, ψ (e.symm z) = z ∧ e.symm z ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [← hψim] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    rw [hleft w hw]; exact ⟨rfl, hw⟩
  have hg : BijOn (e.symm ∘ φ) (ball 0 1) (ball 0 1) := by
    refine ⟨fun w hw => (hright _ (hmaps hw)).2, fun w₁ h₁ w₂ h₂ h => ?_, fun v hv => ?_⟩
    · refine hφi h₁ h₂ ?_
      have := congrArg ψ h
      rwa [Function.comp_apply, Function.comp_apply, (hright _ (hmaps h₁)).1,
        (hright _ (hmaps h₂)).1] at this
    · have : ψ v ∈ U := hψim ▸ mem_image_of_mem ψ hv
      rw [← hφim] at this
      obtain ⟨w, hw, hwv⟩ := this
      exact ⟨w, hw, by rw [Function.comp_apply, hwv, hleft v hv]⟩
  have hg0 : (e.symm ∘ φ) 0 = 0 := by
    rw [Function.comp_apply, hφ0, ← hψ0, hleft 0 (mem_ball_self one_pos)]
  obtain ⟨u, hu, hrot⟩ := QuantumZipper.CA.exists_rotation_of_bijOn_ball
    (hed.comp hφd hmaps) hg hg0
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → (t : ℂ) ∈ ball (0 : ℂ) 1 := fun t h0 h1 => by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h0.le]
  have hus : u * s = r := by
    have := hrot (hmem s hs0 hs1)
    rwa [Function.comp_apply, hs, ← hr, hleft _ (hmem r hr0 hr1), eq_comm] at this
  have hsr : s = r := by
    have := congrArg norm hus
    rwa [norm_mul, hu, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg hr0.le] at this
  have hu1 : u = 1 := by
    rw [← hsr] at hus
    exact mul_right_cancel₀ (Complex.ofReal_ne_zero.2 hs0.ne') (hus.trans (one_mul _).symm)
  intro w hw
  have := hrot hw
  simp only [hu1, one_mul, Function.comp_apply] at this
  have h := (hright _ (hmaps hw)).1
  rw [this] at h
  exact h.symm

/-- The value of the record can be read in any chart. -/
theorem recValue_of_chart {U : Set ℂ} {x y z : ℂ} {φ : ℂ → ℂ} (hφ : IsChart U x y φ)
    (hz : z ∈ U) :
    recValue U x y z = ((Function.invFunOn φ (ball 0 1) z : ℂ) : OnePoint ℂ) := by
  have h : z ∈ U ∧ ∃ φ, IsChart U x y φ := ⟨hz, φ, hφ⟩
  rw [recValue, dite_eq_left h, OnePoint.coe_eq_coe]
  have heq := h.2.choose_spec.eqOn hφ
  have hz' : ∃ w ∈ ball (0 : ℂ) 1, φ w = z := by rw [← hφ.2.2.1] at hz; exact hz
  have hz'' : ∃ w ∈ ball (0 : ℂ) 1, h.2.choose w = z := by
    obtain ⟨w, hw, hwz⟩ := hz'
    exact ⟨w, hw, (heq hw).trans hwz⟩
  refine hφ.2.1 (Function.invFunOn_mem hz'') (Function.invFunOn_mem hz') ?_
  rw [Function.invFunOn_eq hz', ← heq (Function.invFunOn_mem hz''), Function.invFunOn_eq hz'']

/-- A bounded component of the interior of a closed set, whose complement in the sphere is
connected, has a chart at each pair of different points. -/
theorem exists_chart_of_isSimplyConnected {U : Set ℂ} (hUo : IsOpen U) (hUc : IsConnected U)
    (hsc : IsSimplyConnected U) (hne : U ≠ univ) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U)
    (hxy : y ≠ x) : ∃ φ, IsChart U x y φ := by
  obtain ⟨g, hg, hg0, -, -⟩ :=
    InteractingSLE.exists_isConformalBijection_ball hUo hUc hsc hne hx
  have hgd : DifferentiableOn ℂ g U := hg.1
  have hgb : BijOn g U (ball 0 1) := hg.2
  set e := QuantumZipper.CA.univalentOPH hUo hgd hgb.injOn with he
  have himg : g '' U = ball 0 1 := hgb.image_eq
  have hed : DifferentiableOn ℂ e.symm (ball 0 1) := by
    rw [← himg]; exact QuantumZipper.CA.differentiableOn_univalentOPH_symm hUo hgd hgb.injOn
  have hleft : ∀ z ∈ U, e.symm (g z) = z := fun z hz =>
    QuantumZipper.CA.univalentOPH_symm_apply_apply hUo hgd hgb.injOn hz
  have hright : ∀ w ∈ ball (0 : ℂ) 1, g (e.symm w) = w ∧ e.symm w ∈ U := by
    intro w hw
    rw [← himg] at hw
    obtain ⟨z, hz, rfl⟩ := hw
    rw [hleft z hz]; exact ⟨rfl, hz⟩
  have hw0 : g y ≠ 0 := fun h => hxy (hgb.injOn hy hx (h.trans hg0.symm))
  have hw1 : ‖g y‖ < 1 := mem_ball_zero_iff.1 (hgb.mapsTo hy)
  set u : ℂ := g y / ‖g y‖ with hu
  have hn0 : (‖g y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw0)
  have hu1 : ‖u‖ = 1 := by
    rw [hu, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hw0)]
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hrot : ∀ w ∈ ball (0 : ℂ) 1, u * w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff, norm_mul, hu1, one_mul]; exact mem_ball_zero_iff.1 hw
  refine ⟨fun w => e.symm (u * w), ?_, ?_, ?_, ?_, ‖g y‖, norm_pos_iff.2 hw0, hw1, ?_⟩
  · exact hed.comp ((differentiable_id.const_mul u).differentiableOn) hrot
  · intro w₁ h₁ w₂ h₂ h
    have := congrArg g h
    rw [(hright _ (hrot _ h₁)).1, (hright _ (hrot _ h₂)).1] at this
    exact mul_left_cancel₀ hu0 this
  · refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact (hright _ (hrot w hw)).2
    · refine ⟨u⁻¹ * g z, ?_, ?_⟩
      · rw [mem_ball_zero_iff, norm_mul, norm_inv, hu1, inv_one, one_mul]
        exact mem_ball_zero_iff.1 (hgb.mapsTo hz)
      · simp only [mul_inv_cancel_left₀ hu0, hleft z hz]
  · simp only [mul_zero]
    rw [← hg0, hleft x hx]
  · have : u * (‖g y‖ : ℂ) = g y := by rw [hu, div_mul_cancel₀ _ hn0]
    simp only [this, hleft y hy]

/-! ### The interior of an interval of a space-filling contour -/

/-- A time of the interior of the image of `[a, b]` is visited neither before `a` nor after `b`:
what is left of the plane outside the two halves is that interior. -/
theorem interior_eq_compl {c : Contour} (hc : c.atArea) {a b : ℝ} (hab : a ≤ b) :
    interior (c.η '' Icc a b) = (c.η '' Iic a ∪ c.η '' Ici b)ᶜ := by
  obtain ⟨hp, hsurj, harea⟩ := hc
  have hcont : Continuous c.η := hp.1
  have hcoc : Tendsto c.η (atBot ⊔ atTop) (cocompact ℂ) := by
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty, tendsto_comap_iff]
    exact hp.2.1.sup hp.2.2
  have hproper : IsProperMap c.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨hcont, ?_⟩
    rwa [cocompact_eq_atBot_atTop]
  have hcl : IsClosed (c.η '' Iic a ∪ c.η '' Ici b) :=
    (hproper.isClosedMap _ isClosed_Iic).union (hproper.isClosedMap _ isClosed_Ici)
  refine Subset.antisymm (fun z hz hz' => ?_) (interior_maximal (fun z hz => ?_) hcl.isOpen_compl)
  swap
  · obtain ⟨t, rfl⟩ := hsurj z
    exact mem_image_of_mem _ ⟨le_of_not_ge fun h => hz (Or.inl (mem_image_of_mem _ h)),
      le_of_not_ge fun h => hz (Or.inr (mem_image_of_mem _ h))⟩
  have hopen : IsOpen (c.η ⁻¹' interior (c.η '' Icc a b)) := isOpen_interior.preimage hcont
  have hvol : ∀ s t, s ≤ t → volume (c.η '' Icc s t) = ENNReal.ofReal (t - s) := harea
  rcases hz' with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
  · -- a short interval before `a` with image inside that of `[a, b]`
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hz
    set s := t - ε / 2 with hs
    set s' := s + ε / 4 with hs'
    have hss : s < s' := by rw [hs']; linarith
    have hsa : s' ≤ a := le_trans (by rw [hs', hs]; linarith) ht
    have hsub : c.η '' Icc s s' ⊆ c.η '' Icc s' b := by
      rintro _ ⟨r, hr, rfl⟩
      have hr' : r ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        obtain ⟨h1, h2⟩ := hr
        constructor <;> linarith [hs, hs']
      exact image_mono (Icc_subset_Icc_left hsa) (interior_subset (hball hr'))
    have h1 : c.η '' Icc s b = c.η '' Icc s' b := by
      rw [← Icc_union_Icc_eq_Icc hss.le (hsa.trans hab), image_union,
        union_eq_self_of_subset_left hsub]
    have h2 := congrArg volume h1
    rw [hvol s b (by linarith), hvol s' b (hsa.trans hab),
      ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h2
    linarith
  · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hz
    set s := t + ε / 4 with hs
    set s' := s + ε / 4 with hs'
    have hbs : b ≤ s := by
      have : b ≤ t := ht
      rw [hs]; linarith
    have hss : s < s' := by rw [hs']; linarith
    have hsub : c.η '' Icc s s' ⊆ c.η '' Icc a s := by
      rintro _ ⟨r, hr, rfl⟩
      have hr' : r ∈ Metric.ball t ε := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        obtain ⟨h1, h2⟩ := hr
        constructor <;> linarith [hs, hs']
      exact image_mono (Icc_subset_Icc_right hbs) (interior_subset (hball hr'))
    have h1 : c.η '' Icc a s' = c.η '' Icc a s := by
      rw [← Icc_union_Icc_eq_Icc (hab.trans hbs) hss.le, image_union,
        union_eq_self_of_subset_right hsub]
    have h2 := congrArg volume h1
    rw [hvol a s' (by linarith), hvol a s (hab.trans hbs),
      ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)] at h2
    linarith

/-- For a space-filling contour every component of the interior of an interval image has a chart at
each pair of different points, so the record is not `∗` there. -/
theorem exists_chart {c : Contour} (hc : c.atArea) {a b : ℝ} (hab : a ≤ b) {x y : ℂ}
    (hx : x ∈ interior (c.η '' Icc a b))
    (hy : y ∈ connectedComponentIn (interior (c.η '' Icc a b)) x) (hxy : y ≠ x) :
    ∃ φ, IsChart (connectedComponentIn (interior (c.η '' Icc a b)) x) x y φ := by
  have hp := hc.1
  set V := interior (c.η '' Icc a b) with hV
  set U := connectedComponentIn V x with hU
  have hUo : IsOpen U := isOpen_interior.connectedComponentIn
  have hxU : x ∈ U := mem_connectedComponentIn hx
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.2 hx
  -- the two halves together with `∞`
  have hhalf : ∀ (s : Set ℝ), IsPreconnected s →
      (l : Filter ℝ) → l.NeBot → s ∈ l → Tendsto (pt ∘ c.η) l (𝓝 pole) →
      IsPreconnected (insert pole (pt '' (c.η '' s))) := by
    intro s hs l hl hsl ht
    have h1 : IsPreconnected (pt '' (c.η '' s)) :=
      (hs.image _ hp.1.continuousOn).image _ OnePoint.continuous_coe.continuousOn
    refine h1.subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    refine mem_closure_of_tendsto ht (mem_of_superset hsl fun t hts => ?_)
    exact mem_image_of_mem _ (mem_image_of_mem _ hts)
  set F : Set Sph := insert pole (pt '' (c.η '' Iic a)) ∪ insert pole (pt '' (c.η '' Ici b))
    with hF
  have hFc : IsConnected F :=
    ⟨⟨pole, Or.inl (mem_insert _ _)⟩, IsPreconnected.union pole (mem_insert _ _) (mem_insert _ _)
      (hhalf _ isPreconnected_Iic atBot inferInstance (Iic_mem_atBot a) hp.2.1)
      (hhalf _ isPreconnected_Ici atTop inferInstance (Ici_mem_atTop b) hp.2.2)⟩
  have hFV : Fᶜ = pt '' V := by
    rw [hV, interior_eq_compl hc hab]
    ext w
    induction w using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h (Or.inl (mem_insert _ _))) ?_
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      have hmem : ∀ s : Set ℂ, ((z : OnePoint ℂ) ∈ pt '' s ↔ z ∈ s) := fun s =>
        OnePoint.coe_injective.mem_set_image
      have hins : ∀ s : Set ℂ, ((z : OnePoint ℂ) ∈ insert pole (pt '' s) ↔ z ∈ s) := fun s => by
        rw [mem_insert_iff, hmem]
        exact ⟨fun h => h.resolve_left (OnePoint.coe_ne_infty z), Or.inr⟩
      rw [hmem, hF, mem_compl_iff, mem_union, hins, hins, mem_compl_iff, mem_union]
  have hFcl : IsClosed F := by
    have : IsOpen Fᶜ := by
      rw [hFV]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior
    exact isOpen_compl_iff.1 this
  have hxF : pt x ∈ Fᶜ := hFV ▸ mem_image_of_mem _ hx
  obtain ⟨-, hWc, hWs⟩ := IGBlueprint.Lib.SphereTopology.isSimplyConnected_preimage_pt hFcl hFc (Or.inl (mem_insert _ _))
    (U := connectedComponentIn Fᶜ (pt x)) ⟨pt x, hxF, rfl⟩
  have hWU : pt ⁻¹' connectedComponentIn Fᶜ (pt x) = U := by
    refine Subset.antisymm (hWc.isPreconnected.subset_connectedComponentIn
      (mem_connectedComponentIn hxF) fun z hz => ?_) ?_
    · have := connectedComponentIn_subset _ _ hz
      rw [hFV] at this
      exact OnePoint.coe_injective.mem_set_image.1 this
    · rw [← image_subset_iff]
      refine (hUc.isPreconnected.image _ OnePoint.continuous_coe.continuousOn)
        |>.subset_connectedComponentIn (mem_image_of_mem _ hxU) ?_
      rw [hFV]; exact image_mono (connectedComponentIn_subset _ _)
  rw [hWU] at hWs
  have hne : U ≠ univ := fun h => by
    have hsub : (univ : Set ℂ) ⊆ c.η '' Icc a b :=
      h ▸ (connectedComponentIn_subset _ _).trans interior_subset
    exact noncompact_univ ℂ ((isCompact_Icc.image hp.1).of_isClosed_subset isClosed_univ hsub)
  exact exists_chart_of_isSimplyConnected hUo hUc hWs hne hxU hy hxy

end MoT.Sec23
