import MoT.Pf.S19_N19_4bA

/-!
# 19.N19.4b, step (d): an arc from the tip is determined by its points inside the chart

Two injective paths on `(0, 1]` in the logarithmic coordinates of a chart, which go to `-∞` at `0`, whose points in the
open left half-plane are dense in them and are the same, differ by an increasing change of time.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology

namespace MoT.Pf.S19_N19_4bD

open MoT.Pf.S19_N19_4bA

/-- A path which goes to `-∞` at `0` stays in a compact time interval as long as its real part is bounded below. -/
lemma exists_delta {α : ℝ → ℂ} (t : Tendsto (fun s => (α s).re) (𝓝[>] 0) atBot) (M : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ s ∈ Ioc (0 : ℝ) 1, M ≤ (α s).re → s ∈ Icc δ 1 := by
  obtain ⟨u, hu, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (t.eventually (eventually_lt_atBot M))
  refine ⟨min u 1, lt_min hu one_pos, min_le_right _ _, fun s hs hM => ⟨?_, hs.2⟩⟩
  by_contra hc
  push Not at hc
  have hlt : (α s).re < M := h ⟨hs.1, hc.trans_le (min_le_left _ _)⟩
  exact absurd hM (not_le.2 hlt)

lemma isClosed_image {α : ℝ → ℂ} (h : ContinuousOn α (Ioc 0 1))
    (t : Tendsto (fun s => (α s).re) (𝓝[>] 0) atBot) : IsClosed (α '' Ioc 0 1) := by
  refine closure_subset_iff_isClosed.1 fun x hx => ?_
  obtain ⟨δ, hδ, -, hmem⟩ := exists_delta t (x.re - 1)
  have hsub : Icc δ 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨hδ.trans_le hs.1, hs.2⟩
  have hK : IsClosed (α '' Icc δ 1) := (isCompact_Icc.image_of_continuousOn (h.mono hsub)).isClosed
  have ho : IsOpen {y : ℂ | x.re - 1 < y.re} := isOpen_lt continuous_const Complex.continuous_re
  have hx' : x ∈ closure ({y : ℂ | x.re - 1 < y.re} ∩ α '' Ioc 0 1) :=
    ho.inter_closure ⟨by simp, hx⟩
  have h2 : {y : ℂ | x.re - 1 < y.re} ∩ α '' Ioc 0 1 ⊆ α '' Icc δ 1 := by
    rintro y ⟨hy, s, hs, rfl⟩
    exact ⟨s, hmem s hs (le_of_lt hy), rfl⟩
  exact image_mono hsub (hK.closure_subset_iff.2 h2 hx')

/-- **Step (d).** -/
theorem reparam {α₁ α₂ : ℝ → ℂ} (h1 : ContinuousOn α₁ (Ioc 0 1)) (h2 : ContinuousOn α₂ (Ioc 0 1))
    (i1 : InjOn α₁ (Ioc 0 1)) (i2 : InjOn α₂ (Ioc 0 1))
    (t1 : Tendsto (fun s => (α₁ s).re) (𝓝[>] 0) atBot) (t2 : Tendsto (fun s => (α₂ s).re) (𝓝[>] 0) atBot)
    (d1 : ∀ s ∈ Ioc (0 : ℝ) 1, α₁ s ∈ closure (α₁ '' Ioc 0 1 ∩ left))
    (d2 : ∀ s ∈ Ioc (0 : ℝ) 1, α₂ s ∈ closure (α₂ '' Ioc 0 1 ∩ left))
    (h : α₁ '' Ioc 0 1 ∩ left = α₂ '' Ioc 0 1 ∩ left) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ioc 0 1) ∧ StrictMonoOn φ (Ioc 0 1) ∧ φ '' Ioc 0 1 = Ioc 0 1 ∧
      ∀ s ∈ Ioc (0 : ℝ) 1, α₂ s = α₁ (φ s) := by
  have hK : α₁ '' Ioc 0 1 = α₂ '' Ioc 0 1 := by
    apply Subset.antisymm
    · rintro x ⟨s, hs, rfl⟩
      have := d1 s hs
      rw [h] at this
      exact (isClosed_image h2 t2).closure_subset_iff.2 inter_subset_left this
    · rintro x ⟨s, hs, rfl⟩
      have := d2 s hs
      rw [← h] at this
      exact (isClosed_image h1 t1).closure_subset_iff.2 inter_subset_left this
  set φ : ℝ → ℝ := fun s => Function.invFunOn α₁ (Ioc 0 1) (α₂ s) with hφ
  have hex : ∀ s ∈ Ioc (0 : ℝ) 1, ∃ a ∈ Ioc (0 : ℝ) 1, α₁ a = α₂ s := fun s hs => by
    have : α₂ s ∈ α₁ '' Ioc 0 1 := by
      rw [hK]
      exact mem_image_of_mem _ hs
    exact this
  have hmem : ∀ s ∈ Ioc (0 : ℝ) 1, φ s ∈ Ioc (0 : ℝ) 1 := fun s hs => Function.invFunOn_mem (hex s hs)
  have heq : ∀ s ∈ Ioc (0 : ℝ) 1, α₁ (φ s) = α₂ s := fun s hs => Function.invFunOn_eq (hex s hs)
  have hinj : InjOn φ (Ioc 0 1) := fun a ha b hb hab => i2 ha hb (by rw [← heq a ha, ← heq b hb, hab])
  have hc : ContinuousOn φ (Ioc 0 1) := by
    intro s₀ hs₀
    obtain ⟨δ, hδ, -, hd⟩ := exists_delta t1 ((α₂ s₀).re - 1)
    have hsub : Icc δ 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨hδ.trans_le hs.1, hs.2⟩
    have hev : ∀ᶠ s in 𝓝[Ioc 0 1] s₀, φ s ∈ Icc δ 1 := by
      have : ∀ᶠ s in 𝓝[Ioc 0 1] s₀, (α₂ s₀).re - 1 < (α₂ s).re :=
        (Complex.continuous_re.continuousAt.comp_continuousWithinAt (h2 s₀ hs₀)).eventually
          (eventually_gt_nhds (by simp))
      filter_upwards [this, self_mem_nhdsWithin] with s hs hsI
      exact hd _ (hmem s hsI) (by rw [heq s hsI]; exact hs.le)
    refine isCompact_Icc.tendsto_nhds_of_unique_mapClusterPt hev fun t ht hcl => ?_
    obtain ⟨U, hU, hUt⟩ := mapClusterPt_iff_ultrafilter.1 hcl
    have htI : t ∈ Ioc (0 : ℝ) 1 := hsub ht
    have hUI : ∀ᶠ s in (U : Filter ℝ), s ∈ Ioc (0 : ℝ) 1 := hU self_mem_nhdsWithin
    have ha : Tendsto (fun s => α₁ (φ s)) U (𝓝 (α₁ t)) :=
      (h1 t htI).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hUt, hUI.mono fun s hs => hmem s hs⟩)
    have hb : Tendsto (fun s => α₁ (φ s)) U (𝓝 (α₂ s₀)) :=
      ((h2 s₀ hs₀).tendsto.mono_left hU).congr' (hUI.mono fun s hs => (heq s hs).symm)
    exact i1 htI (hmem s₀ hs₀) (by rw [heq s₀ hs₀]; exact tendsto_nhds_unique ha hb)
  have h0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with s hs
      exact ha.trans (hmem s hs).1
    · have hsub : Icc (min b 1) 1 ⊆ Ioc (0 : ℝ) 1 := fun s hs => ⟨(lt_min hb one_pos).trans_le hs.1, hs.2⟩
      obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn
        (Complex.continuous_re.comp_continuousOn (h1.mono hsub))).bddBelow
      filter_upwards [Ioc_mem_nhdsGT one_pos, t2.eventually (eventually_lt_atBot M)] with s hs hlt
      by_contra hc
      push Not at hc
      have hb' : φ s ∈ Icc (min b 1) 1 := ⟨(min_le_left _ _).trans hc, (hmem s hs).2⟩
      have h3 := hM (mem_image_of_mem _ hb')
      simp only [Function.comp, heq s hs] at h3
      exact absurd hlt (not_lt.2 h3)
  set ψ : ℝ → ℝ := fun s => if s = 0 then 0 else φ s with hψ
  have hψφ : EqOn ψ φ (Ioc 0 1) := fun s hs => by simp [hψ, hs.1.ne']
  have hψc : ContinuousOn ψ (Icc 0 1) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with h' | h'
    · subst h'
      rw [← Ioc_insert_left (zero_le_one' ℝ), continuousWithinAt_insert_self]
      have : Tendsto φ (𝓝[Ioc 0 1] 0) (𝓝 0) := h0.mono_left (nhdsWithin_mono _ Ioc_subset_Ioi_self)
      change Tendsto ψ _ (𝓝 (ψ 0))
      rw [show ψ 0 = 0 by simp [hψ]]
      exact this.congr' (eventually_nhdsWithin_of_forall fun x hx => (hψφ hx).symm)
    · have hsI : s ∈ Ioc (0 : ℝ) 1 := ⟨h', hs.2⟩
      have : ContinuousWithinAt ψ (Ioc 0 1) s := (hc s hsI).congr hψφ (hψφ hsI)
      exact this.mono_of_mem_nhdsWithin (mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, h', fun x hx => ⟨hx.1, hx.2.2⟩⟩)
  have hψi : InjOn ψ (Icc 0 1) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le ha.1 with ha0 | ha0 <;> rcases eq_or_lt_of_le hb.1 with hb0 | hb0
    · rw [← ha0, ← hb0]
    · have hb' : b ∈ Ioc (0 : ℝ) 1 := ⟨hb0, hb.2⟩
      have : ψ b = 0 := by rw [← hab, ← ha0]; simp [hψ]
      rw [hψφ hb'] at this
      exact absurd this (hmem b hb').1.ne'
    · have ha' : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, ha.2⟩
      have : ψ a = 0 := by rw [hab, ← hb0]; simp [hψ]
      rw [hψφ ha'] at this
      exact absurd this (hmem a ha').1.ne'
    · have ha' : a ∈ Ioc (0 : ℝ) 1 := ⟨ha0, ha.2⟩
      have hb' : b ∈ Ioc (0 : ℝ) 1 := ⟨hb0, hb.2⟩
      rw [hψφ ha', hψφ hb'] at hab
      exact hinj ha' hb' hab
  have hψm : StrictMonoOn ψ (Icc 0 1) := by
    refine ContinuousOn.strictMonoOn_of_injOn_Icc zero_le_one ?_ hψc hψi
    have h1m : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨one_pos, le_rfl⟩
    rw [hψφ h1m]
    simp only [hψ, if_pos]
    exact (hmem 1 h1m).1.le
  refine ⟨φ, hc, ?_, ?_, fun s hs => (heq s hs).symm⟩
  · exact (hψm.mono Ioc_subset_Icc_self).congr hψφ
  · apply Subset.antisymm (MapsTo.image_subset hmem)
    intro t ht
    have : α₁ t ∈ α₂ '' Ioc 0 1 := by
      rw [← hK]
      exact mem_image_of_mem _ ht
    obtain ⟨s, hs, hst⟩ := this
    exact ⟨s, hs, i1 (hmem s hs) ht (by rw [heq s hs, hst])⟩

end MoT.Pf.S19_N19_4bD
