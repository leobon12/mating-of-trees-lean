import QuantumZipper.Proofs.Thm18.G1ZA1a2Base
import QuantumZipper.Proofs.Zipper.WedgeGlobalCara
import QuantumZipper.Proofs.Zipper.Cor15HullNull
import QuantumZipper.Proofs.Zipper.B5LocDet

/-! # The centred forward map tends to `0` at the tip -/

set_option autoImplicit false
noncomputable section

open Set Metric Filter Complex
open scoped Topology

namespace MoT.N23.C4Sine

open QuantumZipper QuantumZipper.Thm18Asm QuantumZipper.Thm18Asm.G1ZA1a QuantumZipper.Thm14WeldingData

/-- In a Carathéodory extension of the reverse map of a simple arc, the value at `0` is taken only at `0`. -/
theorem car_eq_value_zero {V : ℝ → ℝ} (hV : Continuous V) {T : ℝ} (hT : 0 < T) {F : ℂ → ℂ}
    (hF : Blueprint.IsCaratheodoryRevExt V T F) (hne : (revHull V T).Nonempty) {x : ℂ} (hx : x ∈ Hbar)
    (h : F x = F 0) : x = 0 := by
  obtain ⟨hzm, hzp, -⟩ := car_zero_facts hV hT hF hne
  set a := zeroMinus V T with ha
  set p := zeroPlus V T with hp
  set φ := weldingHom V T with hφ
  have hφa : φ a = p := hF.2.2.2.2.1
  have h0b : (0 : ℂ) ∈ Hbar := by simp [Hbar]
  have iff := hF.2.2.2.2.2.2
  have hbar : ∀ r : ℝ, (r : ℂ) ∈ Hbar := fun r => by simp [Hbar]
  have hFr : ∀ u ∈ Icc a 0, ∀ v ∈ Icc a 0, u < 0 → v < 0 → F (u : ℂ) = F v → u = v := by
    intro u hu v hv hu0 hv0 huv
    rcases (iff _ (hbar u) _ (hbar v)).1 huv with h | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ofReal_injective h
    · have e1 : v = φ s := ofReal_injective h2
      have := (weldingHom_mem_of_car hF hs).1
      rw [← hφ, ← e1] at this
      exact absurd this (not_le.2 hv0)
    · have e1 : u = φ s := ofReal_injective h1
      have := (weldingHom_mem_of_car hF hs).1
      rw [← hφ, ← e1] at this
      exact absurd this (not_le.2 hu0)
  -- no negative point has the welding partner `0`
  have hzero : ∀ s ∈ Icc a 0, φ s = 0 → s = 0 := by
    intro s₁ hs₁ h1
    by_contra hne0
    have hs1neg : s₁ < 0 := lt_of_le_of_ne hs₁.2 hne0
    have hFz : ∀ s ∈ Icc a 0, φ s = 0 → F (s : ℂ) = F 0 := by
      intro s hs h0
      have := (weldingHom_mem_of_car hF hs).2
      rw [← hφ, h0, ofReal_zero] at this
      exact this.symm
    have hs2 : s₁ / 2 ∈ Icc a 0 := ⟨by linarith [hs₁.1], by linarith⟩
    have hy : 0 < φ (s₁ / 2) := by
      refine lt_of_le_of_ne (weldingHom_mem_of_car hF hs2).1 fun h2 => ?_
      have := hFr s₁ hs₁ _ hs2 hs1neg (by linarith) (by rw [hFz _ hs₁ h1, hFz _ hs2 h2.symm])
      linarith
    have has1 : a < s₁ := lt_of_le_of_ne hs₁.1 fun h => by
      rw [← h, hφa] at h1
      linarith
    have hcont : ContinuousOn φ (Icc a 0) := continuousOn_weldingHom_of_car hF
    set z := min p (φ (s₁ / 2)) / 2 with hz
    have hz0 : 0 < z := by have := lt_min hzp hy; positivity
    have hzp' : z < p := by
      have := min_le_left p (φ (s₁ / 2))
      linarith
    have hzy : z < φ (s₁ / 2) := by
      have := min_le_right p (φ (s₁ / 2))
      linarith
    obtain ⟨u, hu, eu⟩ : z ∈ φ '' Icc a s₁ :=
      intermediate_value_Icc' has1.le (hcont.mono (Icc_subset_Icc_right hs₁.2))
        ⟨by rw [h1]; exact hz0.le, by rw [hφa]; exact hzp'.le⟩
    obtain ⟨v, hv, ev⟩ : z ∈ φ '' Icc s₁ (s₁ / 2) :=
      intermediate_value_Icc (by linarith) (hcont.mono (Icc_subset_Icc has1.le hs2.2))
        ⟨by rw [h1]; exact hz0.le, hzy.le⟩
    have huI : u ∈ Icc a 0 := ⟨hu.1, hu.2.trans hs₁.2⟩
    have hvI : v ∈ Icc a 0 := ⟨has1.le.trans hv.1, hv.2.trans hs2.2⟩
    have huv : F (u : ℂ) = F v := by
      rw [← (weldingHom_mem_of_car hF huI).2, ← (weldingHom_mem_of_car hF hvI).2, ← hφ, eu, ev]
    have e := hFr u huI v hvI (hu.2.trans_lt hs1neg) (by linarith [hv.2]) huv
    have hus : u = s₁ := le_antisymm hu.2 (e ▸ hv.1)
    rw [hus, h1] at eu
    linarith
  rcases (iff _ hx _ h0b).1 h with h | ⟨s, hs, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · exact h
  · have e : φ s = 0 := ofReal_eq_zero.1 h2.symm
    rw [h1, hzero s hs e, ofReal_zero]
  · have e : s = 0 := ofReal_eq_zero.1 h2.symm
    rw [h1, ← hφ, e, hφ, weldingHom_zero, ofReal_zero]

/-- The Carathéodory extension of the inverse forward map takes the value at `0` equal to the tip. -/
theorem exists_tip_ext {W : ℝ → ℝ} (hW : G1zDrvGood W) {t : ℝ} (ht : 0 < t) :
    ∃ F : ℂ → ℂ, Blueprint.IsCaratheodoryRevExt (B2.vrev W t) t F ∧ (revHull (B2.vrev W t) t).Nonempty ∧
      (∀ u ∈ H, F u = fwdMapInv W t u) ∧ trace W t = F 0 := by
  have hWc : Continuous W := hW.1
  have hW0 : W 0 = 0 := hW.2.1
  set V := B2.vrev W t with hVdef
  have hVc : Continuous V := B2.continuous_vrev hWc t
  have hV0 : V 0 = 0 := B2.vrev_zero ht.le
  have hrev : revHull V t = fwdHull W t := Cor15Group.revHull_vrev_eq_fwdHull hWc hW0 ht
  have hK : IsSimpleCurveHull (revHull V t) := hrev ▸ isSimpleCurveHull_of_good hW ht
  obtain ⟨F, hF⟩ := CaraR.revMapCaratheodory V hVc hV0 t ht hK
  have hFH : ∀ u ∈ H, F u = fwdMapInv W t u := fun u hu => by
    rw [hF.1 hu, hVdef, ← B2.fwdMapInv_eq_revMap_vrev hWc hW0 ht.le hu]
  refine ⟨F, hF, WeldingConsistency.simpleCurveHull_nonempty hK, hFH, ?_⟩
  have h := tendsto_revMap_of_car hF 0
  simp only [ofReal_zero, zero_add] at h
  refine Tendsto.limUnder_eq (h.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hyH : ((y : ℂ) * Complex.I) ∈ H := by
    show 0 < ((y : ℂ) * Complex.I).im
    simpa using hy
  rw [← hF.1 hyH, hFH _ hyH]

/-- The inverse forward map tends to the tip at `0`. -/
theorem tendsto_fwdMapInv_zero {W : ℝ → ℝ} (hW : G1zDrvGood W) {t : ℝ} (ht : 0 < t) :
    Tendsto (fwdMapInv W t) (𝓝[H] 0) (𝓝 (trace W t)) := by
  obtain ⟨F, hF, -, hFH, htip⟩ := exists_tip_ext hW ht
  have h0 : (0 : ℂ) ∈ Hbar := by simp [Hbar]
  have h := (hF.2.1 0 h0).tendsto
  rw [← htip] at h
  refine (h.mono_left (nhdsWithin_mono 0 fun u (hu : u ∈ H) => le_of_lt (α := ℝ) hu)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu using hFH u hu

/-- The centred forward map tends to `0` at the tip of the trace. -/
theorem tendsto_fwdMap_tip {W : ℝ → ℝ} (hW : G1zDrvGood W) {t : ℝ} (ht : 0 < t) :
    Tendsto (fwdMap W t) (𝓝[H \ fwdHull W t] (trace W t)) (𝓝 0) := by
  have hWc : Continuous W := hW.1
  have hW0 : W 0 = 0 := hW.2.1
  obtain ⟨F, hF, hne0, hFH, htip⟩ := exists_tip_ext hW ht
  have hVc : Continuous (B2.vrev W t) := B2.continuous_vrev hWc t
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).exists_bound_of_continuousOn hWc.continuousOn
  set C := 6 * M + 6 * Real.sqrt t with hC
  have hbound : ∀ u ∈ H, ‖fwdMapInv W t u - u‖ ≤ C := fun u hu =>
    B5.norm_fwdMapInv_sub_le hWc hW0 ht (fun r hr => by
      have := hM r hr; rwa [Real.norm_eq_abs] at this) hu
  set τ := trace W t with hτ
  have hfacts : ∀ᶠ ζ in 𝓝[H \ fwdHull W t] τ,
      fwdMap W t ζ ∈ H ∧ F (fwdMap W t ζ) = ζ ∧ ‖ζ‖ ≤ ‖τ‖ + 1 := by
    have hn : ∀ᶠ ζ in 𝓝 τ, ‖ζ‖ ≤ ‖τ‖ + 1 :=
      (continuous_norm.tendsto τ).eventually (ge_mem_nhds (by linarith))
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hn] with ζ hζ hζn
    have h1 : fwdMap W t ζ ∈ H := FwdHolo.mapsTo_fwdMap hWc ht.le hζ
    have h2 : fwdMapInv W t (fwdMap W t ζ) = ζ := by
      refine FwdHolo.injOn_fwdMap hWc ht.le (RS.fwdMapInv_mem_compl_fwdHull hWc hW0 ht.le h1) hζ ?_
      exact RS.fwdMap_fwdMapInv hWc hW0 ht.le h1
    exact ⟨h1, by rw [hFH _ h1, h2], hζn⟩
  refine (((isCompact_closedBall (0 : ℂ) (‖τ‖ + 1 + C)).inter_left
    (isClosed_le continuous_const continuous_im : IsClosed Hbar))).tendsto_nhds_of_unique_mapClusterPt ?_ ?_
  · filter_upwards [hfacts] with ζ ⟨h1, h2, h3⟩
    refine ⟨le_of_lt (α := ℝ) h1, mem_closedBall_zero_iff.2 ?_⟩
    have h4 := hbound _ h1
    rw [← hFH _ h1, h2] at h4
    have h5 := norm_sub_norm_le (fwdMap W t ζ) ζ
    rw [norm_sub_rev] at h5
    linarith
  · intro w hw hcl
    have hne : (𝓝[H \ fwdHull W t] τ ⊓ comap (fwdMap W t) (𝓝 w)).NeBot := by
      have h := (show ClusterPt w (map (fwdMap W t) (𝓝[H \ fwdHull W t] τ)) from hcl)
      have h' : (map (fwdMap W t) (𝓝[H \ fwdHull W t] τ) ⊓ 𝓝 w).NeBot := by
        rw [inf_comm]; exact h
      rw [← Filter.push_pull] at h'
      exact h'.of_map
    set l := 𝓝[H \ fwdHull W t] τ ⊓ comap (fwdMap W t) (𝓝 w) with hl
    have hfl : Tendsto (fwdMap W t) l (𝓝[Hbar] w) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_right, ?_⟩
      filter_upwards [(hfacts.filter_mono (inf_le_left : l ≤ _))] with ζ hζ
      exact le_of_lt (α := ℝ) hζ.1
    have h1 : Tendsto (fun ζ => F (fwdMap W t ζ)) l (𝓝 (F w)) := (hF.2.1 w hw.1).tendsto.comp hfl
    have h2 : Tendsto (fun ζ => F (fwdMap W t ζ)) l (𝓝 τ) := by
      refine (show Tendsto (fun ζ : ℂ => ζ) l (𝓝 τ) from
        tendsto_id.mono_left (inf_le_left.trans nhdsWithin_le_nhds)).congr' ?_
      filter_upwards [(hfacts.filter_mono (inf_le_left : l ≤ _))] with ζ hζ
      exact hζ.2.1.symm
    have e : F w = F 0 := (tendsto_nhds_unique h1 h2).trans htip
    exact car_eq_value_zero hVc ht hF hne0 hw.1 e

end MoT.N23.C4Sine
