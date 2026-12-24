import MoT.Sk26Exp

/-!
# Piece 26.J1, part A: the interior in the record of a curve of the closed disk

* `interior_eq`: the interior of `α [c,d]` is the open disk without the end pieces `α [0,c]`, `α [d,ζ]` (single visits).
* `isSimplyConnected_comp`: its components are simply connected, because the end pieces reach the circle.
* `image_comp`: a homeomorphism `ψ : U → U'` which matches `V` and `V'` takes a component of `V` in `U` onto a component of `V'`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint Metric

namespace MoT.S26J1

open MoT.Sk26

/-- The open disk without the end pieces `[0,c]` and `[d,ζ]`. -/
abbrev rest (ζ c d : ℝ) (α : ℝ → ℂ) : Set ℂ := ball (0 : ℂ) 1 \ α '' (Icc 0 c ∪ Icc d ζ)

variable {ζ σ τ : ℝ} {α : ℝ → ℂ}

theorem norm_le (hα : DiskCurve ζ σ τ α) {t : ℝ} (ht : t ∈ Icc 0 ζ) : ‖α t‖ ≤ 1 := by
  have hmem : ∀ s ∈ Icc σ τ, ‖α s‖ ≤ 1 := fun s hs => by
    have : α s ∈ closedBall (0 : ℂ) 1 := hα.onto ▸ mem_image_of_mem α hs
    simpa using this
  rcases le_total t σ with h | h
  · rw [hα.before t ⟨ht.1, h⟩]; exact hα.first.le
  rcases le_total τ t with h' | h'
  · rw [hα.after t ⟨h', ht.2⟩]; exact hα.last.le
  · exact hmem t ⟨h, h'⟩

/-- A time at which the curve is in the open disk is strictly between `σ` and `τ`. -/
theorem mem_Ioo (hα : DiskCurve ζ σ τ α) {t : ℝ} (ht : t ∈ Icc 0 ζ) (hn : ‖α t‖ < 1) : t ∈ Ioo σ τ := by
  constructor
  · by_contra h
    rw [hα.before t ⟨ht.1, not_lt.1 h⟩, hα.first] at hn
    exact lt_irrefl _ hn
  · by_contra h
    rw [hα.after t ⟨not_lt.1 h, ht.2⟩, hα.last] at hn
    exact lt_irrefl _ hn

theorem isCompact_ends (hα : DiskCurve ζ σ τ α) {c d : ℝ} (hc : c ≤ ζ) (hd : 0 ≤ d) :
    IsCompact (α '' (Icc 0 c ∪ Icc d ζ)) :=
  (isCompact_Icc.union isCompact_Icc).image_of_continuousOn
    (hα.cont.mono (union_subset (Icc_subset_Icc_right hc) (Icc_subset_Icc_left hd)))

theorem isOpen_rest (hα : DiskCurve ζ σ τ α) {c d : ℝ} (hc : c ≤ ζ) (hd : 0 ≤ d) : IsOpen (rest ζ c d α) :=
  isOpen_ball.sdiff (isCompact_ends hα hc hd).isClosed

/-- A point of the open disk outside the end pieces is visited, and only in the middle. -/
theorem exists_time (hα : DiskCurve ζ σ τ α) {c d : ℝ} {z : ℂ} (hz : z ∈ rest ζ c d α) :
    ∃ t ∈ Ioo c d, α t = z := by
  have h1 : z ∈ α '' Icc σ τ := hα.onto ▸ ball_subset_closedBall hz.1
  obtain ⟨t, ht, rfl⟩ := h1
  have h0 : t ∈ Icc 0 ζ := ⟨hα.nonneg.trans ht.1, ht.2.trans hα.le⟩
  refine ⟨t, ⟨?_, ?_⟩, rfl⟩
  · exact lt_of_not_ge fun h => hz.2 (mem_image_of_mem α (Or.inl ⟨h0.1, h⟩))
  · exact lt_of_not_ge fun h => hz.2 (mem_image_of_mem α (Or.inr ⟨h, h0.2⟩))

theorem time_mem {c d : ℝ} {t : ℝ} (ht : t ∈ Icc 0 ζ) (hz : α t ∈ rest ζ c d α) : t ∈ Ioo c d :=
  ⟨lt_of_not_ge fun h => hz.2 (mem_image_of_mem α (Or.inl ⟨ht.1, h⟩)),
    lt_of_not_ge fun h => hz.2 (mem_image_of_mem α (Or.inr ⟨h, ht.2⟩))⟩

/-- **Single visits.** No nontrivial interval of times of `[σ,τ]` outside `(c,d)` is mapped into `α [c,d]`, inside the open disk. -/
theorem not_covered (hα : DiskCurve ζ σ τ α) {c d a b : ℝ} (hc : 0 ≤ c) (hd : d ≤ ζ) (hab : a < b) (ha : σ ≤ a) (hb : b ≤ τ)
    (hout : ∀ t ∈ Ioo a b, t ∉ Icc c d) (hin : ∀ t ∈ Ioo a b, α t ∈ α '' Icc c d ∧ ‖α t‖ < 1) : False := by
  have hpos : volume (Ioo a b) ≠ 0 := by
    rw [Real.volume_Ioo, ne_eq, ENNReal.ofReal_eq_zero, not_le]; linarith
  obtain ⟨t, ht, hon⟩ : ∃ t ∈ Ioo a b, t ∈ Icc σ τ → ∀ s ∈ Icc σ τ, α s = α t → s = t := by
    by_contra hcon
    push Not at hcon
    refine hpos (measure_mono_null (fun t ht => ?_) (ae_iff.1 hα.once))
    obtain ⟨h1, s, h2, h3, h4⟩ := hcon t ht
    exact fun h => h4 (h h1 s h2 h3)
  obtain ⟨⟨s, hs, hst⟩, hn⟩ := hin t ht
  have hs' := mem_Ioo hα (t := s) ⟨hc.trans hs.1, hs.2.trans hd⟩ (hst ▸ hn)
  have := hon ⟨ha.trans ht.1.le, ht.2.le.trans hb⟩ s (Ioo_subset_Icc_self hs') hst
  exact hout t ht (this ▸ hs)

/-- The interior in the record is the open disk without the end pieces. -/
theorem interior_eq (hα : DiskCurve ζ σ τ α) {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < ζ) :
    interior (α '' Icc c d) = rest ζ c d α := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal (fun z hz => ?_) (isOpen_rest hα (hcd.trans hd).le (hc.trans hcd).le))
  swap
  · obtain ⟨t, ht, rfl⟩ := exists_time hα hz
    exact mem_image_of_mem α (Ioo_subset_Icc_self ht)
  have hsub : interior (α '' Icc c d) ⊆ ball 0 1 := by
    rw [← interior_closedBall (0 : ℂ) one_ne_zero]
    refine interior_mono ?_
    rintro _ ⟨t, ht, rfl⟩
    simpa using norm_le hα ⟨hc.le.trans ht.1, ht.2.trans hd.le⟩
  have hn : ∀ w ∈ interior (α '' Icc c d), ‖w‖ < 1 := fun w hw => by simpa using hsub hw
  refine ⟨hsub hz, ?_⟩
  rintro ⟨t, ht, rfl⟩
  have ht0 : t ∈ Icc 0 ζ := by
    rcases ht with h | h
    · exact ⟨h.1, h.2.trans (hcd.trans hd).le⟩
    · exact ⟨(hc.trans hcd).le.trans h.1, h.2⟩
  have hts := mem_Ioo hα ht0 (hn _ hz)
  -- near `t` the curve stays in the interior
  have hat : ContinuousAt α t :=
    hα.cont.continuousAt (Icc_mem_nhds (hα.nonneg.trans_lt hts.1) (hts.2.trans_le hα.le))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hat (isOpen_interior.mem_nhds hz))
  have hin : ∀ s, |s - t| < ε → α s ∈ α '' Icc c d ∧ ‖α s‖ < 1 := fun s hs =>
    have h : α s ∈ interior (α '' Icc c d) := hball (by rwa [Metric.mem_ball, Real.dist_eq])
    ⟨interior_subset h, hn _ h⟩
  rcases ht with h | h
  · refine not_covered hα (a := max σ (t - ε)) (b := t) hc.le hd.le (max_lt hts.1 (by linarith)) (le_max_left _ _) hts.2.le
      (fun s hs h' => ?_) fun s hs => hin s ?_
    · linarith [hs.2, h.2, h'.1]
    · have := (le_max_right σ (t - ε)).trans_lt hs.1
      rw [abs_lt]; constructor <;> linarith [hs.2]
  · refine not_covered hα (a := t) (b := min τ (t + ε)) hc.le hd.le (lt_min hts.2 (by linarith)) hts.1.le (min_le_left _ _)
      (fun s hs h' => ?_) fun s hs => hin s ?_
    · linarith [hs.1, h.1, h'.2]
    · have := hs.2.trans_le (min_le_right τ (t + ε))
      rw [abs_lt]; constructor <;> linarith [hs.1]

/-- The components of the open disk without the end pieces are simply connected. -/
theorem isSimplyConnected_comp (hα : DiskCurve ζ σ τ α) {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < ζ) {x : ℂ}
    (hx : x ∈ rest ζ c d α) : IsSimplyConnected (connectedComponentIn (rest ζ c d α) x) := by
  set V := rest ζ c d α with hV
  have hVo : IsOpen V := isOpen_rest hα (hcd.trans hd).le (hc.trans hcd).le
  have hU : IsConnected (connectedComponentIn V x) := isConnected_connectedComponentIn_iff.2 hx
  have hne : ∀ t : ℝ, 1 ≤ t → (t : ℂ) ∈ (ball (0 : ℂ) 1)ᶜ := fun t ht => by
    rw [mem_compl_iff, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith), not_lt]; exact ht
  -- the plane outside the open disk is connected
  have hout : IsPreconnected ((ball (0 : ℂ) 1)ᶜ) := by
    have h1 : (ball (0 : ℂ) 1)ᶜ = Complex.exp '' {w | 0 ≤ w.re} := by
      ext w
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]
      constructor
      · intro hw
        have hw0 : w ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans_le hw)
        exact ⟨Complex.log w, by simpa [Complex.log_re] using Real.log_nonneg hw, Complex.exp_log hw0⟩
      · rintro ⟨v, hv, rfl⟩
        rw [Complex.norm_exp]; exact Real.one_le_exp hv
    rw [h1]
    exact (convex_halfSpace_re_ge 0).isPreconnected.image _ Complex.continuous_exp.continuousOn
  have hE : IsPreconnected ((ball (0 : ℂ) 1)ᶜ ∪ α '' (Icc 0 c ∪ Icc d ζ)) := by
    have hζ : 0 ≤ ζ := (hc.trans (hcd.trans hd)).le
    have hcirc : ∀ t, ‖α t‖ = 1 → α t ∈ (ball (0 : ℂ) 1)ᶜ := fun t ht => by simp [ht]
    have h0 : α 0 ∈ (ball (0 : ℂ) 1)ᶜ := hcirc 0 (by rw [hα.before 0 ⟨le_rfl, hα.nonneg⟩, hα.first])
    have h1 : α ζ ∈ (ball (0 : ℂ) 1)ᶜ := hcirc ζ (by rw [hα.after ζ ⟨hα.le, le_rfl⟩, hα.last])
    rw [image_union, ← union_assoc]
    refine IsPreconnected.union (α ζ) (Or.inl h1) (mem_image_of_mem α ⟨hd.le, le_rfl⟩)
      (IsPreconnected.union (α 0) h0 (mem_image_of_mem α ⟨le_rfl, hc.le⟩) hout ?_) ?_
    · exact isPreconnected_Icc.image _ (hα.cont.mono (Icc_subset_Icc_right (hcd.trans hd).le))
    · exact isPreconnected_Icc.image _ (hα.cont.mono (Icc_subset_Icc_left (hc.trans hcd).le))
  have hEV : (ball (0 : ℂ) 1)ᶜ ∪ α '' (Icc 0 c ∪ Icc d ζ) = Vᶜ := by
    rw [hV, rest, Set.sdiff_eq, compl_inter, compl_compl]
  rw [hEV] at hE
  -- with `∞` it is a closed connected set of the sphere
  set F : Set Sph := insert pole (pt '' Vᶜ) with hF
  have hFV : Fᶜ = pt '' V := by
    ext w
    induction w using OnePoint.rec with
    | infty =>
      refine iff_of_false (fun h => h (mem_insert _ _)) ?_
      rintro ⟨z, -, hz⟩
      exact OnePoint.coe_ne_infty z hz
    | coe z =>
      have hmem : ∀ s : Set ℂ, ((z : OnePoint ℂ) ∈ pt '' s ↔ z ∈ s) := fun s => OnePoint.coe_injective.mem_set_image
      rw [hmem, hF, mem_compl_iff, mem_insert_iff, hmem, mem_compl_iff]
      exact ⟨fun h => by_contra fun h' => h (Or.inr h'), fun h h' => h'.elim (OnePoint.coe_ne_infty z) fun h'' => h'' h⟩
  have hFcl : IsClosed F := by
    have : IsOpen Fᶜ := by rw [hFV]; exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hVo
    exact isOpen_compl_iff.1 this
  have hFc : IsConnected F := by
    refine ⟨⟨pole, mem_insert _ _⟩, ?_⟩
    refine (hE.image _ OnePoint.continuous_coe.continuousOn).subset_closure (subset_insert _ _) (insert_subset ?_ subset_closure)
    have ht : Tendsto (fun t : ℝ => pt (t : ℂ)) atTop (𝓝 pole) := by
      have h1 : Tendsto (fun t : ℝ => (t : ℂ)) atTop (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        simpa using tendsto_abs_atTop_atTop
      have h2 : Tendsto (fun z : ℂ => pt z) (cocompact ℂ) (𝓝 pole) := by
        rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap
      exact h2.comp h1
    refine mem_closure_of_tendsto ht ((eventually_ge_atTop 1).mono fun t ht => mem_image_of_mem _ ?_)
    exact fun h => hne t ht h.1
  have hxF : pt x ∈ Fᶜ := hFV ▸ mem_image_of_mem _ hx
  obtain ⟨-, hWc, hWs⟩ := IGBlueprint.Lib.SphereTopology.isSimplyConnected_preimage_pt hFcl hFc (mem_insert _ _)
    (U := connectedComponentIn Fᶜ (pt x)) ⟨pt x, hxF, rfl⟩
  have hWU : pt ⁻¹' connectedComponentIn Fᶜ (pt x) = connectedComponentIn V x := by
    refine Subset.antisymm (hWc.isPreconnected.subset_connectedComponentIn (mem_connectedComponentIn hxF) fun z hz => ?_) ?_
    · have := connectedComponentIn_subset _ _ hz
      rw [hFV] at this
      exact OnePoint.coe_injective.mem_set_image.1 this
    · rw [← image_subset_iff]
      refine (hU.isPreconnected.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hx)) ?_
      rw [hFV]; exact image_mono (connectedComponentIn_subset _ _)
  rwa [hWU] at hWs

/-- A homeomorphism `ψ : U → U'` with inverse `χ`, which matches `V ∩ U` and `V' ∩ U'`, takes the component of `V` at `z` onto a component. -/
theorem image_comp {U U' V V' : Set ℂ} {ψ χ : ℂ → ℂ} (hψ : ContinuousOn ψ U) (hχ : ContinuousOn χ U')
    (hψχ : ∀ w ∈ U', ψ (χ w) = w) (hV : ∀ w ∈ U, w ∈ V → ψ w ∈ V') (hV' : ∀ w ∈ U', w ∈ V' → χ w ∈ V) {z : ℂ}
    (hz : z ∈ V) (hzU : connectedComponentIn V z ⊆ U) (hzU' : connectedComponentIn V' (ψ z) ⊆ U') (hχz : χ (ψ z) = z) :
    ψ '' connectedComponentIn V z = connectedComponentIn V' (ψ z) := by
  have hz0 := mem_connectedComponentIn hz
  have hz' : ψ z ∈ V' := hV z (hzU hz0) hz
  refine Subset.antisymm ?_ fun w hw => ?_
  · refine (isPreconnected_connectedComponentIn.image _ (hψ.mono hzU)).subset_connectedComponentIn (mem_image_of_mem _ hz0) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hV w (hzU hw) (connectedComponentIn_subset _ _ hw)
  · refine ⟨χ w, ?_, hψχ w (hzU' hw)⟩
    refine (isPreconnected_connectedComponentIn.image _ (hχ.mono hzU')).subset_connectedComponentIn (x := z)
      ⟨ψ z, mem_connectedComponentIn hz', hχz⟩ ?_ (mem_image_of_mem _ hw)
    rintro _ ⟨v, hv, rfl⟩
    exact hV' v (hzU' hv) (connectedComponentIn_subset _ _ hv)

end MoT.S26J1
