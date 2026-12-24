import MoT.S27CAA
import MoT.Pf.S02_Gap

/-!
# 27.C1, part C: the chord of one bead

Deterministic, with the notation of part A (`Sit`): the outward clock of 25.Fl10 read at the retained times `invR ℓ v`, in the parameter of the
reversed chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27CA

open MoT.For MoT.Lev MoT.Sfc MoT.Sk27 MoT.S22C1
open MoT.Pf.S27_G1 (clock_invR clock_invL invR_lt_invL invL_le_invR invR_mono invR_zero mem_level invR_mem)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph} {b : ℝ≥0 → Pos}

namespace Sit

variable (S : Sit γ h η Z r V F o e β b)
include S

/-- **The chord of one bead**: at the retained times the curve runs through the outward chord, without stops. -/
theorem chord {A : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} (hℓ : IsClock A ℓ) (h0 : (0 : ℝ≥0) ∈ A) {n : ℕ} (hn : n ∈ occ r) {Γ : Curve}
    (hΓ : Γ.start ≠ Γ.finish) (hoA : o n ∈ A) (heA : e n ∈ A) {θ : ℝ → ℝ} (k1 : ContinuousOn θ (Icc (o n) (e n)))
    (k2 : AntitoneOn θ (Icc (o n) (e n))) (k3 : θ (o n) = 1) (k4 : θ (e n) = 0)
    (k5 : ∀ u ∈ A, o n ≤ u → u ≤ e n → β n u = Γ.run (θ u))
    (k6 : ∀ u v : ℝ≥0, o n ≤ u → u < v → v ≤ e n → (θ u = θ v ↔ ∃ c d, IsGap A c d ∧ c ≤ u ∧ v ≤ d)) :
    ∃ θ' : ℝ≥0 → ℝ, Continuous θ' ∧ Monotone θ' ∧ θ' 0 = 0 ∧ (∃ v, θ' v = 1) ∧
      (∀ v w, v < w → 0 < θ' v → θ' v < 1 → θ' v < θ' w) ∧
      ∀ v, (b (invR ℓ v)).2.1 n = ((Γ.map exchange).rev).run (θ' v) := by
  obtain ⟨E, hE⟩ := IGBlueprint.Lib.N48_3Fin.rev_run hΓ
  have hoe : o n ≤ e n := (S.lt hn).le
  -- the time put into the closed interval of the bead
  set q : ℝ≥0 → ℝ≥0 := fun u => max (o n) (min u (e n)) with hq
  have hq1 : ∀ u, o n ≤ q u := fun u => le_max_left _ _
  have hq2 : ∀ u, q u ≤ e n := fun u => max_le hoe (min_le_right _ _)
  have hqm : Monotone q := fun u v huv => max_le_max le_rfl (min_le_min huv le_rfl)
  have hqI : ∀ u, (q u : ℝ) ∈ Icc (o n : ℝ) (e n) := fun u => ⟨NNReal.coe_le_coe.2 (hq1 u), NNReal.coe_le_coe.2 (hq2 u)⟩
  have hqlo : ∀ {u}, u ≤ o n → q u = o n := fun hu => max_eq_left ((min_le_left _ _).trans hu)
  have hqhi : ∀ {u}, e n ≤ u → q u = e n := fun hu => by rw [hq]; simp only [min_eq_right hu, max_eq_right hoe]
  have hqin : ∀ {u}, o n ≤ u → u ≤ e n → q u = u := fun h1 h2 => by show max _ (min _ _) = _; rw [min_eq_left h2, max_eq_right h1]
  have hqA : ∀ {u}, u ∈ A → q u ∈ A := fun {u} hu => by
    rcases le_total u (o n) with h1 | h1
    · rwa [hqlo h1]
    rcases le_total (e n) u with h2 | h2
    · rwa [hqhi h2]
    · rwa [hqin h1 h2]
  have hob : (o n : ℝ) ∈ Icc (o n : ℝ) (e n) := ⟨le_rfl, NNReal.coe_le_coe.2 hoe⟩
  have heb : (e n : ℝ) ∈ Icc (o n : ℝ) (e n) := ⟨NNReal.coe_le_coe.2 hoe, le_rfl⟩
  have hgm : ∀ v, 1 - θ (q (invR ℓ v)) ∈ unitInterval := fun v =>
    ⟨by have := k2 hob (hqI (invR ℓ v)) (hqI (invR ℓ v)).1; linarith, by have := k2 (hqI (invR ℓ v)) heb (hqI (invR ℓ v)).2; linarith⟩
  set g : ℝ≥0 → unitInterval := fun v => ⟨1 - θ (q (invR ℓ v)), hgm v⟩ with hg
  have hgap : ∀ {v}, invL ℓ v < invR ℓ v → IsGap A (invL ℓ v) (invR ℓ v) := fun {v} hv => by
    have e1 := clock_invR hℓ v
    exact (Pf.S02_Gap.isGap_iff hℓ h0 _ _).2 ⟨by rw [e1]; exact hv, by rw [e1], by rw [e1]⟩
  -- the clock is constant on the gaps, so it is a continuous function of the label
  have hcomp : ∀ u, θ (q (invR ℓ (ℓ u))) = θ (q u) := fun u => by
    obtain ⟨h1, h2⟩ := mem_level hℓ u
    rcases (hqm h2).eq_or_lt with h3 | h3
    · rw [h3]
    refine ((k6 _ _ (hq1 u) h3 (hq2 _)).2 ⟨_, _, hgap (h1.trans_lt (h2.lt_of_ne fun h => h3.ne (congrArg q h))), ?_, ?_⟩).symm
    · refine h1.trans (not_lt.1 fun h4 => ?_)
      have h5 : e n ≤ u := not_lt.1 fun h5 => absurd ((min_eq_left h5.le).symm.le.trans (le_max_right (o n) _)) (not_le.2 h4)
      rw [hqhi h5, hqhi (h5.trans h2)] at h3
      exact lt_irrefl _ h3
    · refine not_lt.1 fun h4 => ?_
      have h5 : invR ℓ (ℓ u) ≤ o n := by
        by_contra h5
        exact absurd (max_le (not_le.1 h5).le (min_le_left _ _)) (not_le.2 h4)
      rw [hqlo h5, hqlo (h2.trans h5)] at h3
      exact lt_irrefl _ h3
  have hprop : IsProperMap ℓ := isProperMap_iff_tendsto_cocompact.2 ⟨hℓ.cont, by
    rw [cocompact_eq_atTop]; exact hℓ.top⟩
  have hquot : IsQuotientMap ℓ := hprop.isClosedMap.isQuotientMap hℓ.cont fun v => ⟨_, clock_invR hℓ v⟩
  have hgc : Continuous g := by
    refine Continuous.subtype_mk (hquot.continuous_iff.2 ?_) _
    have e1 : (fun v => 1 - θ (q (invR ℓ v))) ∘ ℓ = fun u => 1 - θ (q u) := funext fun u => by
      show 1 - θ (q (invR ℓ (ℓ u))) = _
      rw [hcomp u]
    rw [e1]
    have hqc : Continuous q := continuous_const.max (continuous_id.min continuous_const)
    exact continuous_const.sub (k1.comp_continuous (NNReal.continuous_coe.comp hqc) hqI)
  have hgmono : Monotone g := fun v w hvw => Subtype.coe_le_coe.1 (by
    have := k2 (hqI (invR ℓ v)) (hqI (invR ℓ w)) (NNReal.coe_le_coe.2 (hqm (invR_mono hℓ hvw)))
    show 1 - θ _ ≤ 1 - θ _
    linarith)
  have E0 : E 0 = 0 := map_bot E
  have E1 : E 1 = 1 := map_top E
  refine ⟨fun v => (E (g v) : ℝ), continuous_subtype_val.comp (E.continuous.comp hgc), fun v w hvw => Subtype.coe_le_coe.2 (E.monotone (hgmono hvw)),
    ?_, ⟨ℓ (e n), ?_⟩, ?_, ?_⟩
  · have : g 0 = 0 := Subtype.ext (by
      show 1 - θ (q (invR ℓ 0)) = 0
      rw [invR_zero hℓ h0, hqlo zero_le, k3, sub_self])
    show ((E (g 0) : unitInterval) : ℝ) = 0
    rw [this, E0]; rfl
  · have : g (ℓ (e n)) = 1 := Subtype.ext (by
      show 1 - θ (q (invR ℓ (ℓ (e n)))) = 1
      rw [hqhi (mem_level hℓ (e n)).2, k4, sub_zero])
    show ((E (g (ℓ (e n))) : unitInterval) : ℝ) = 1
    rw [this, E1]; rfl
  · intro v w hvw hv0 hv1
    have hRl : invR ℓ v < invR ℓ w := (invR_lt_invL hℓ hvw).trans_le (invL_le_invR hℓ w)
    change 0 < ((E (g v) : unitInterval) : ℝ) at hv0
    change ((E (g v) : unitInterval) : ℝ) < 1 at hv1
    refine Subtype.coe_lt_coe.2 (E.strictMono ((hgmono hvw.le).lt_of_ne fun heq => ?_))
    have h1 : o n < invR ℓ v := not_le.1 fun h => by
      have : g v = 0 := Subtype.ext (by show 1 - θ (q (invR ℓ v)) = 0; rw [hqlo h, k3, sub_self])
      rw [this, E0] at hv0
      exact lt_irrefl _ hv0
    have h2 : invR ℓ v < e n := not_le.1 fun h => by
      have : g v = 1 := Subtype.ext (by show 1 - θ (q (invR ℓ v)) = 1; rw [hqhi h, k4, sub_zero])
      rw [this, E1] at hv1
      exact lt_irrefl _ hv1
    have h3 : θ (q (invR ℓ v)) = θ (q (invR ℓ w)) := by
      have := congrArg Subtype.val heq
      change 1 - θ _ = 1 - θ _ at this
      linarith
    have h4 : q (invR ℓ v) = invR ℓ v := hqin h1.le h2.le
    have h5 : invR ℓ v < q (invR ℓ w) := lt_max_of_lt_right (lt_min hRl h2)
    rw [h4] at h3
    obtain ⟨c, d, h6, h7, h8⟩ := (k6 _ _ h1.le h5 (hq2 _)).1 h3
    have hc : c = invR ℓ v := h7.antisymm (not_lt.1 fun h => h6.empty _ ⟨h, h5.trans_le h8⟩ (invR_mem hℓ h0 v))
    have h9 := ((Pf.S02_Gap.isGap_iff hℓ h0 _ _).1 h6)
    have h10 := h6.lt
    rw [hc] at h9 h10
    have h11 := congrArg ℓ h9.2.1
    rw [clock_invR hℓ, clock_invL hℓ] at h11
    exact h10.ne' (h9.2.2.trans (by rw [← h11]))
  · intro v
    show _ = ((Γ.map exchange).rev).run (E (g v))
    rw [hE (g v), S.coord n hn]
    have h1 : β n (invR ℓ v) = β n (q (invR ℓ v)) := by
      obtain ⟨p, H⟩ := S.bead hn
      rcases le_total (invR ℓ v) (o n) with h1 | h1
      · rw [hqlo h1, H.before _ le_rfl, H.before _ (NNReal.coe_le_coe.2 h1)]
      rcases le_total (e n) (invR ℓ v) with h2 | h2
      · rw [hqhi h2, H.after _ le_rfl, H.after _ (NNReal.coe_le_coe.2 h2)]
      · rw [hqin h1 h2]
    rw [h1, k5 _ (hqA (invR_mem hℓ h0 v)) (hq1 _) (hq2 _)]
    show _ = exchange (Γ.run (1 - (1 - θ (q (invR ℓ v)))))
    rw [sub_sub_cancel]

end Sit

end MoT.S27CA
