import MoT.S26J1A
import MoT.Sec23Words

/-!
# Piece 26.J1: equal records give hypothesis (R) of 24.L3 (text `39-transfer.tex` 137-175)

`exists_iso`: if the records of `α` and `β` on `[c,d]` agree, the quotient of the two record charts maps a component of the interior for `α` onto one
for `β` and takes `α t` to `β t`. `S26J1.n26_J1`: restrict this map to the smaller interval `[c',d']`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint Metric

namespace MoT.S26J1

open MoT.Sk26

/-- What a map does at the dense labels it does at all times. -/
theorem extend {ι : Type} {lab : ι → ℝ} (hlab : DenseRange lab) {ζ c d : ℝ} (hc : 0 < c) (hd : d < ζ) {α β : ℝ → ℂ}
    (hα : ContinuousOn α (Icc 0 ζ)) (hβ : ContinuousOn β (Icc 0 ζ)) {U : Set ℂ} (hU : IsOpen U) {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ U)
    (h : ∀ k, lab k ∈ Ioo c d → α (lab k) ∈ U → ψ (α (lab k)) = β (lab k)) {t : ℝ} (ht : t ∈ Ioo c d) (htU : α t ∈ U) :
    ψ (α t) = β t := by
  have hsub : Ioo c d ⊆ Icc 0 ζ := fun s hs => ⟨(hc.trans hs.1).le, (hs.2.trans hd).le⟩
  have hO : IsOpen (Ioo c d ∩ α ⁻¹' U) := (hα.mono hsub).isOpen_inter_preimage isOpen_Ioo hU
  have heq : EqOn (ψ ∘ α) β (Ioo c d ∩ α ⁻¹' U ∩ range lab) := by
    rintro _ ⟨⟨h1, h2⟩, k, rfl⟩
    exact h k h1 h2
  exact heq.of_subset_closure (hψ.comp (hα.mono (inter_subset_left.trans hsub)) fun s hs => hs.2)
    (hβ.mono (inter_subset_left.trans hsub)) inter_subset_left (hlab.open_subset_closure_inter hO) ⟨ht, htU⟩

/-- A finite value of the record says that the point is in the component and that there is a chart. -/
theorem of_recValue_ne {U : Set ℂ} {x y z : ℂ} (h : Sec23.recValue U x y z ≠ OnePoint.infty) :
    z ∈ U ∧ ∃ φ, Sec23.IsChart U x y φ := by
  by_contra hcon
  exact h (by rw [Sec23.recValue, dite_eq_right hcon])

/-- **The quotient of the two record charts.** -/
theorem exists_iso {ι : Type} (lab : ι → ℝ) (hlab : DenseRange lab) {ζ σ τ σ' τ' : ℝ} {α β : ℝ → ℂ} (hα : DiskCurve ζ σ τ α)
    (hβ : DiskCurve ζ σ' τ' β) {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < ζ)
    (h : Sec23.intervalRec lab c d α = Sec23.intervalRec lab c d β) {z : ℂ} (hz : z ∈ rest ζ c d α) :
    ∃ x' ∈ rest ζ c d β, ∃ ψ χ : ℂ → ℂ,
      let U := connectedComponentIn (rest ζ c d α) z
      let U' := connectedComponentIn (rest ζ c d β) x'
      DifferentiableOn ℂ ψ U ∧ ContinuousOn χ U' ∧ MapsTo ψ U U' ∧ MapsTo χ U' U ∧ (∀ w ∈ U, χ (ψ w) = w) ∧ (∀ w ∈ U', ψ (χ w) = w) ∧
        (∀ t ∈ Ioo c d, α t ∈ U → ψ (α t) = β t) ∧ ∀ t ∈ Ioo c d, β t ∈ U' → χ (β t) = α t := by
  have hVo : IsOpen (rest ζ c d α) := isOpen_rest hα (hcd.trans hd).le (hc.trans hcd).le
  have hVo' : IsOpen (rest ζ c d β) := isOpen_rest hβ (hcd.trans hd).le (hc.trans hcd).le
  set U := connectedComponentIn (rest ζ c d α) z with hU
  have hUo : IsOpen U := hVo.connectedComponentIn
  have hzU : z ∈ U := mem_connectedComponentIn hz
  have hUV : U ⊆ rest ζ c d α := connectedComponentIn_subset _ _
  have hsub : Ioo c d ⊆ Icc 0 ζ := fun s hs => ⟨(hc.trans hs.1).le, (hs.2.trans hd).le⟩
  -- each open part of `U` contains the place of a label
  have hhit : ∀ W : Set ℂ, IsOpen W → (W ∩ U).Nonempty → ∃ k, lab k ∈ Ioo c d ∧ α (lab k) ∈ W ∩ U := by
    rintro W hW ⟨w, hw⟩
    obtain ⟨t, ht, rfl⟩ := exists_time hα (hUV hw.2)
    have hO : IsOpen (Ioo c d ∩ α ⁻¹' (W ∩ U)) := (hα.cont.mono hsub).isOpen_inter_preimage isOpen_Ioo (hW.inter hUo)
    obtain ⟨k, hk⟩ := hlab.exists_mem_open hO ⟨t, ht, hw⟩
    exact ⟨k, hk.1, hk.2⟩
  obtain ⟨i, hi, -, hiU⟩ := hhit univ isOpen_univ ⟨z, trivial, hzU⟩
  obtain ⟨j, hj, hji, hjU⟩ := hhit {α (lab i)}ᶜ isOpen_compl_singleton (by
    by_contra hcon
    have hs : U ⊆ {α (lab i)} := fun w hw => by_contra fun h' => hcon ⟨w, h', hw⟩
    have hs' : U = {α (lab i)} := Subset.antisymm hs (singleton_subset_iff.2 hiU)
    exact not_isOpen_singleton _ (hs' ▸ hUo))
  have hiV := hUV hiU
  have hUi : connectedComponentIn (interior (α '' Icc c d)) (α (lab i)) = U := by
    rw [interior_eq hα hc hcd hd, hU]; exact (connectedComponentIn_eq hiU).symm
  -- the chart of `α`
  obtain ⟨φ, hφ⟩ : ∃ φ, Sec23.IsChart U (α (lab i)) (α (lab j)) φ := by
    refine Sec23.exists_chart_of_isSimplyConnected hUo (isConnected_connectedComponentIn_iff.2 hz) (isSimplyConnected_comp hα hc hcd hd hz)
      (fun hu => ?_) hiU hjU hji
    have : (2 : ℂ) ∈ ball (0 : ℂ) 1 := (hUV (hu ▸ mem_univ _)).1
    norm_num at this
  -- the record at the labels `i, j, k`
  have hrec : ∀ k, lab k ∈ Ioo c d → Sec23.recValue U (α (lab i)) (α (lab j)) (α (lab k)) =
      Sec23.recValue (connectedComponentIn (rest ζ c d β) (β (lab i))) (β (lab i)) (β (lab j)) (β (lab k)) := by
    intro k hk
    have := congrFun h (i, j, k)
    simp only [Sec23.intervalRec, hi, hj, hk, and_self, ite_true] at this
    rwa [hUi, interior_eq hβ hc hcd hd] at this
  set U' := connectedComponentIn (rest ζ c d β) (β (lab i)) with hU'
  have hfin : ∀ k, lab k ∈ Ioo c d → α (lab k) ∈ U → β (lab k) ∈ U' ∧ ∃ φ, Sec23.IsChart U' (β (lab i)) (β (lab j)) φ := by
    intro k hk hkU
    refine of_recValue_ne ?_
    rw [← hrec k hk, Sec23.recValue_of_chart hφ hkU]
    exact OnePoint.coe_ne_infty _
  obtain ⟨hiU', φ', hφ'⟩ := hfin i hi hiU
  have hiV' : β (lab i) ∈ rest ζ c d β := connectedComponentIn_subset _ _ hiU'
  have hUo' : IsOpen U' := hVo'.connectedComponentIn
  have hfin' : ∀ k, lab k ∈ Ioo c d → β (lab k) ∈ U' → α (lab k) ∈ U := by
    intro k hk hkU
    refine (of_recValue_ne (y := α (lab j)) (x := α (lab i)) ?_).1
    rw [hrec k hk, Sec23.recValue_of_chart hφ' hkU]
    exact OnePoint.coe_ne_infty _
  -- the inverses of the charts
  have hinv : ∀ {W : Set ℂ} {x y : ℂ} {f : ℂ → ℂ}, Sec23.IsChart W x y f → ∃ g : ℂ → ℂ, DifferentiableOn ℂ g W ∧ MapsTo g W (ball 0 1) ∧
      (∀ w ∈ W, f (g w) = w) ∧ (∀ w ∈ ball (0 : ℂ) 1, g (f w) = w) ∧ ∀ w ∈ W, Function.invFunOn f (ball 0 1) w = g w := by
    intro W x y f hf
    obtain ⟨hfd, hfi, hfim, -, -⟩ := hf
    set e := QuantumZipper.CA.univalentOPH isOpen_ball hfd hfi with he
    have hed : DifferentiableOn ℂ e.symm W := by
      rw [← hfim]; exact QuantumZipper.CA.differentiableOn_univalentOPH_symm isOpen_ball hfd hfi
    have hleft : ∀ w ∈ ball (0 : ℂ) 1, e.symm (f w) = w := fun w hw =>
      QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hfd hfi hw
    have hright : ∀ w ∈ W, f (e.symm w) = w ∧ e.symm w ∈ ball (0 : ℂ) 1 := by
      intro w hw
      rw [← hfim] at hw
      obtain ⟨v, hv, rfl⟩ := hw
      rw [hleft v hv]; exact ⟨rfl, hv⟩
    refine ⟨e.symm, hed, fun w hw => (hright w hw).2, fun w hw => (hright w hw).1, hleft, fun w hw => ?_⟩
    have hw' : ∃ v ∈ ball (0 : ℂ) 1, f v = w := ⟨_, (hright w hw).2, (hright w hw).1⟩
    exact hfi (Function.invFunOn_mem hw') (hright w hw).2 ((Function.invFunOn_eq hw').trans (hright w hw).1.symm)
  obtain ⟨g, hgd, hgm, hfg, hgf, hg⟩ := hinv hφ
  obtain ⟨g', hgd', hgm', hfg', hgf', hg'⟩ := hinv hφ'
  have hm : MapsTo φ (ball 0 1) U := fun w hw => hφ.2.2.1 ▸ mem_image_of_mem φ hw
  have hm' : MapsTo φ' (ball 0 1) U' := fun w hw => hφ'.2.2.1 ▸ mem_image_of_mem φ' hw
  have hψd : DifferentiableOn ℂ (φ' ∘ g) U := hφ'.1.comp hgd hgm
  have hχd : DifferentiableOn ℂ (φ ∘ g') U' := hφ.1.comp hgd' hgm'
  -- both charts see a label at the same place
  have hkey : ∀ k, lab k ∈ Ioo c d → α (lab k) ∈ U → β (lab k) ∈ U' → g (α (lab k)) = g' (β (lab k)) := by
    intro k hk h1 h2
    have := hrec k hk
    rw [Sec23.recValue_of_chart hφ h1, Sec23.recValue_of_chart hφ' h2, OnePoint.coe_eq_coe, hg _ h1, hg' _ h2] at this
    exact this
  refine ⟨β (lab i), hiV', φ' ∘ g, φ ∘ g', hψd, hχd.continuousOn, hm'.comp hgm, hm.comp hgm', fun w hw => ?_, fun w hw => ?_, ?_, ?_⟩
  · simp only [Function.comp_apply]; rw [hgf' _ (hgm hw), hfg w hw]
  · simp only [Function.comp_apply]; rw [hgf _ (hgm' hw), hfg' w hw]
  · intro t ht htU
    refine extend hlab hc hd hα.cont hβ.cont hUo hψd.continuousOn (fun k hk hkU => ?_) ht htU
    have h2 := (hfin k hk hkU).1
    simp only [Function.comp_apply]; rw [hkey k hk hkU h2, hfg' _ h2]
  · intro t ht htU
    refine extend hlab hc hd hβ.cont hα.cont hUo' hχd.continuousOn (fun k hk hkU => ?_) ht htU
    have h1 := hfin' k hk hkU
    simp only [Function.comp_apply]; rw [← hkey k hk h1 hkU, hfg _ h1]

/-- A map which takes `α t` to `β t` for the times of `(c,d)` takes the open disk without the longer end pieces of `α` to the one of `β`. -/
theorem maps_rest {ζ c d c' d' : ℝ} {α β : ℝ → ℂ} (h0 : 0 < c) (hdζ : d < ζ) (hc : c ≤ c') (hcd : c' < d') (hd : d' ≤ d) {U U' : Set ℂ}
    {ψ χ : ℂ → ℂ} (hU' : U' ⊆ rest ζ c d β) (hm : MapsTo ψ U U') (hχψ : ∀ w ∈ U, χ (ψ w) = w)
    (hβ : ∀ t ∈ Ioo c d, β t ∈ U' → χ (β t) = α t) : ∀ w ∈ U, w ∈ rest ζ c' d' α → ψ w ∈ rest ζ c' d' β := by
  intro w hw hwV
  refine ⟨(hU' (hm hw)).1, ?_⟩
  rintro ⟨t, ht, htw⟩
  have htU : β t ∈ U' := htw ▸ hm hw
  have ht0 : t ∈ Icc 0 ζ := by
    rcases ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
  have h1 := hβ t (time_mem ht0 (hU' htU)) htU
  rw [htw, hχψ w hw] at h1
  exact hwV.2 ⟨t, ht, h1.symm⟩

/-- Longer end pieces leave less. -/
theorem rest_anti {ζ c d c' d' : ℝ} (α : ℝ → ℂ) (hc : c ≤ c') (hd : d' ≤ d) : rest ζ c' d' α ⊆ rest ζ c d α :=
  sdiff_subset_sdiff_right (image_mono (union_subset_union (Icc_subset_Icc_right hc) (Icc_subset_Icc_left hd)))

/-- **26.J1, matching from equal records** (`39-transfer` 137-175, the middle of the proof of Lemma 26.2). If the records of two curves of the closed
disk on `[c,d]` agree, with dense labels, then hypothesis (R) of 24.L3 holds for the end pieces `[0,c']`, `[d',ζ]` for all `c ≤ c' < d' ≤ d`. -/
theorem n26_J1 {ι : Type} (lab : ι → ℝ) (hlab : DenseRange lab) (ζ σ τ σ' τ' : ℝ) (α β : ℝ → ℂ) (hα : DiskCurve ζ σ τ α)
    (hβ : DiskCurve ζ σ' τ' β) (c d : ℝ) (hc : 0 < c) (hd : d < ζ) (h : Sec23.intervalRec lab c d α = Sec23.intervalRec lab c d β)
    (c' d' : ℝ) (hc' : c ≤ c') (hcd : c' < d') (hd' : d' ≤ d) : EndsMatch ζ c' d' α β := by
  intro z hz
  have hcd0 : c < d := by linarith
  have hz0 : z ∈ rest ζ c d α := rest_anti α hc' hd' hz
  obtain ⟨x', hx', ψ, χ, hψd, hχc, hm, hm', hχψ, hψχ, hψα, hχβ⟩ := exists_iso lab hlab hα hβ hc hcd0 hd h hz0
  set U := connectedComponentIn (rest ζ c d α) z with hU
  set U' := connectedComponentIn (rest ζ c d β) x' with hU'
  have hUV : U ⊆ rest ζ c d α := connectedComponentIn_subset _ _
  have hUV' : U' ⊆ rest ζ c d β := connectedComponentIn_subset _ _
  have hzU : z ∈ U := mem_connectedComponentIn hz0
  have h1 := maps_rest hc hd hc' hcd hd' hUV' hm hχψ hχβ
  have h2 := maps_rest hc hd hc' hcd hd' hUV hm' hψχ hψα
  have hz' : ψ z ∈ rest ζ c' d' β := h1 z hzU hz
  have hCU : connectedComponentIn (rest ζ c' d' α) z ⊆ U := connectedComponentIn_mono _ (rest_anti α hc' hd')
  have hCU' : connectedComponentIn (rest ζ c' d' β) (ψ z) ⊆ U' := by
    rw [hU', connectedComponentIn_eq (hm hzU)]
    exact connectedComponentIn_mono _ (rest_anti β hc' hd')
  have himg := image_comp hψd.continuousOn hχc hψχ h1 h2 hz hCU hCU' (hχψ z hzU)
  have hsurj : ∀ w ∈ connectedComponentIn (rest ζ c' d' β) (ψ z), χ w ∈ connectedComponentIn (rest ζ c' d' α) z := by
    intro w hw
    rw [← himg] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    rw [hχψ v (hCU hv)]; exact hv
  refine ⟨ψ z, hz', ψ, hψd.mono hCU, ⟨?_, ?_, ?_⟩, fun t ht => ⟨fun htC => ?_, fun htC => ?_⟩, fun t ht htC => ?_⟩
  · exact fun w hw => himg ▸ mem_image_of_mem ψ hw
  · exact fun v hv w hw hvw => by rw [← hχψ v (hCU hv), hvw, hχψ w (hCU hw)]
  · exact himg.symm.subset
  · have htU := hCU htC
    rw [← hψα t (time_mem ht (hUV htU)) htU]
    exact himg ▸ mem_image_of_mem ψ htC
  · have htU := hCU' htC
    rw [← hχβ t (time_mem ht (hUV' htU)) htU]
    exact hsurj _ htC
  · have htU := hCU htC
    exact hψα t (time_mem ht (hUV htU)) htU

end MoT.S26J1
