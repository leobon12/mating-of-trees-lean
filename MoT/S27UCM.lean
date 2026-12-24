import MoT.S27UCE
import MoT.S27CD
import MoT.S26TR7H
import MoT.S27UDA
import MoT.S27F6
import MoT.S33P3BB

/-!
# 27.U3a, part M: the lists of one sample

`exists_good`: the points of the gaps of a sample are measurable, and one Borel map reads the timed disks from them (copied from the first half of
`S27CD.half_law`). `fillings_meas`: so the list of fillings is measurable. `exists_clockmap`: one Borel map puts the clock on the fillings.
`ae_distinct_half`: different jumps of the forests of the half have different disks (27.C4, and different jumps of a stable path have different sizes).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.Sk27
open MoT.S02C9 (Mk)
open MoT.S27CD (GoodOne)
open MoT.Zip (pIdx)

variable {γ : ℝ}

section Sample

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- The points of the gaps are measurable, and every sample is good. -/
theorem exists_good (hγ : γ ∈ Ioo (√2) 2) (hs : Sample γ σ P h ξ ℓ) : ∃ Ψ : Mk → TDisk, Measurable Ψ ∧
    (∀ᵐ x ∂P, GoodOne γ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) Ψ) ∧
    AEMeasurable (fun x => S02C9.pts (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) (path ℓ x)) P := by
  have hC := hs.coupled
  have := hC.prob
  have hσ := hs.pos
  have hZ : IsPlanarBM σ (Sk26t.corr γ) (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := hs.bm
  have hρ := S27CD.corr_pos hγ
  have hρ' : -1 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hp := S27CD.expo_corr hγ
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ', hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, hn0, hβ, hS⟩ := S02C9.exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  have hpath : ∀ᵐ x ∂P, path Z' x = futPath γ (h x) (quantumCurve γ (h x) (ξ x)) := hae.mono fun x hx => funext hx
  have hgap : ∀ᵐ x ∂P, path ℓ x = path ℓ' x := by
    filter_upwards [hpath, hℓ.gaps hS.h1, hs.count] with x e h2 h3
    rw [e, hβ, hp] at h2
    rw [show pIdx γ / 2 = 2 / γ ^ 2 by unfold pIdx; ring] at h2
    exact S31B1.gapClock_unique h3 h2
  obtain ⟨Ψ, hΨ, hdec⟩ := Sk26.n26_Tr7 γ hγ
  refine ⟨Ψ, hΨ, ?_, hS.aem.congr ?_⟩
  · filter_upwards [hpath, hS.good, hs.clock, S02C9.invR_zero hS, S02C9.jumps hS, hdec P h ξ hC, hgap] with x e a1 a2 a3 a4 a5 a6
    refine ⟨e ▸ a1.1, a2, by rw [a6]; exact a3, fun v hv => ?_, fun a b hab => (a5 a b hab).1⟩
    rw [a6] at hv ⊢
    have := (a4 v).2.1 hv
    rwa [e] at this
  · filter_upwards [hpath, hgap] with x e a6
    rw [e, a6]

/-- The list of the fillings from the points of the gaps. -/
theorem fillings_eq {h : PlaneField} {η : Contour} {ℓ : ℝ≥0 → ℝ≥0} {Ψ : Mk → TDisk} (H : GoodOne γ h η ℓ Ψ) (hΨ : Measurable Ψ) {κ : ℝ≥0} (hκ : 0 < κ) :
    fillings γ κ h η ℓ = (S02C9.pts (futPath γ h η) ℓ).map fun q => (q.1 / κ, Ψ q.2) := by
  have hT : Measurable fun q : ℝ≥0 × Mk => (q.1 / κ, Ψ q.2) := by fun_prop
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg hT, fillings, S32L5.lintegral_markMeasure _ _ hg, S02C9.pts, S32L5.lintegral_markMeasure _ _ (f := fun q => g (q.1 / κ, Ψ q.2)) (hg.comp hT),
    tsum_subtype (gapLabels (slow κ ℓ)) fun v => g (v, gapDisk γ h η (slow κ ℓ) v),
    tsum_subtype (gapLabels ℓ) fun u => g (u / κ, Ψ (gapMark ℓ (futPath γ h η) u))]
  refine Eq.trans (tsum_congr fun v => ?_) ((Equiv.mulLeft₀ κ hκ.ne').tsum_eq _)
  rw [show (Equiv.mulLeft₀ κ hκ.ne') v = κ * v from rfl]
  have hiff : v ∈ gapLabels (slow κ ℓ) ↔ κ * v ∈ gapLabels ℓ := by
    show invL _ v < invR _ v ↔ invL ℓ (κ * v) < invR ℓ (κ * v)
    rw [invL_slow hκ, invR_slow hκ]
  by_cases hv : κ * v ∈ gapLabels ℓ
  · rw [indicator_of_mem hv, indicator_of_mem (hiff.2 hv), mul_div_cancel_left₀ _ hκ.ne', H.disk_eq hκ hv]
  · rw [indicator_of_notMem hv, indicator_of_notMem fun h => hv (hiff.1 h)]

theorem fillings_meas (hγ : γ ∈ Ioo (√2) 2) (hs : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    AEMeasurable (fun x => fillings γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) P := by
  obtain ⟨Ψ, hΨ, h1, h2⟩ := exists_good hγ hs
  have hT : Measurable fun q : ℝ≥0 × Mk => (q.1 / κ, Ψ q.2) := by fun_prop
  refine ((Measure.measurable_map _ hT).comp_aemeasurable h2).congr ?_
  filter_upwards [h1] with x k1 using (fillings_eq k1 hΨ hκ).symm

/-- The jumps of the forests are gaps. -/
theorem jumps_sub (hγ : γ ∈ Ioo (√2) 2) (hs : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∀ᵐ x ∂P, ∀ s, jumps (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) s).path ⊆ gapLabels (slow κ (path ℓ x)) := by
  obtain ⟨Ψ, hΨ, h1, -⟩ := exists_good hγ hs
  filter_upwards [h1] with x k1 s v hv
  show invL _ v < invR _ v
  rw [invL_slow hκ, invR_slow hκ]
  exact ((k1.mem_jumps hκ s v).1 hv).1

/-- **One Borel map puts the clock on the fillings of the gaps.** -/
theorem exists_clockmap (hγ : γ ∈ Ioo (√2) 2) (hs : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) : ∃ T : HField × Curve → TDisk, Measurable T ∧
    ∀ᵐ x ∂P, ∀ v ∈ gapLabels (slow κ (path ℓ x)), ∀ g c,
      IsFilled γ g c (gapDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) v) →
        T (g, c) = gapDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) v := by
  have := hs.coupled.prob
  obtain ⟨Ψ, hΨ, h1, -⟩ := exists_good hγ hs
  obtain ⟨σ', ρ, hσ, hρ, hB⟩ := S26TR7.exists_bm hγ
  obtain ⟨-, hZ⟩ := hB P h ξ hs.coupled
  set Z : ℝ≥0 → Ω → ℝ × ℝ := fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t with hZd
  let Y : ℕ → Ω → TDisk := fun n x => Ψ (gapExc (path Z x) (S26TR7.op Z n x) (S26TR7.cl Z n x))
  have hb : ∀ {g : HField} {c : Curve} {q : TDisk}, IsFilled γ g c q → bare γ q = (g, c) := fun {g c q} H => by
    unfold bare; rw [H.field, H.curve]
  obtain ⟨T, hT, h2⟩ := exists_decoder (γ := γ) (P := P) (Y := Y) (fun n => hΨ.comp_aemeasurable (S26TR7.mark_meas hσ hρ hZ n).2)
    (Q := fun n x => ∃ g c, IsFilled γ g c (Y n x)) fun n => ae_of_all _ fun x ⟨g, c, H⟩ => by
      rw [hb H]
      refine ⟨lt_top_iff_ne_top.2 fun e => ?_, H⟩
      have := H.pos
      unfold tot at this
      rw [← H.field, e] at this
      simp at this
  refine ⟨T, hT, ?_⟩
  filter_upwards [h1, ae_all_iff.2 h2, S26TR7.all_gaps hσ hZ] with x k1 k2 k3 v hv g c H
  have hv' : κ * v ∈ gapLabels (path ℓ x) := by
    have : invL (slow κ (path ℓ x)) v < invR (slow κ (path ℓ x)) v := hv
    rwa [invL_slow hκ, invR_slow hκ] at this
  have h0 : (0 : ℝ≥0) ∈ ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x))) := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
  have hg : IsGap (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) (invL (path ℓ x) (κ * v)) (invR (path ℓ x) (κ * v)) := by
    rw [SGAP.isGap_iff k1.clock h0, Pf.S27_G1.clock_invR k1.clock]
    exact ⟨hv', rfl, rfl⟩
  obtain ⟨n, e1, e2⟩ := k3 _ _ hg
  have e : gapDisk γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) v = Y n x := by
    rw [k1.disk_eq hκ hv']
    show _ = Ψ (gapExc (path Z x) (S26TR7.op Z n x) (S26TR7.cl Z n x))
    rw [e1, e2, ← gapExc_eq_gapMark]; rfl
  rw [e] at H ⊢
  rw [← k2 n ⟨g, c, H⟩, hb H]

/-! ## Different disks -/

theorem ae_one (hγ : γ ∈ Ioo (√2) 2) (s : Side) : ∀ᵐ F ∂forestLaw γ s, One F := by
  have hS := MoT.S27FO.path_isPosStable (s := s) hγ
  have : IsProbabilityMeasure (forestLaw γ s) := inferInstance
  filter_upwards [S33P3B.ae_distinct (index_range hγ) hS, S27F6.ae_reg (s := s) hγ] with F h1 h2 v hv v' hv' e
  refine h1 v hv v' hv' ?_
  have a := (h2.disk v hv).mass
  rw [e, (h2.disk v' hv').mass, ENNReal.ofReal_eq_ofReal_iff (h2.disk v' hv').pos.le (h2.disk v hv).pos.le] at a
  exact a.symm

theorem one_resc {s : Side} {F : Forest γ s} (e : ℝ≥0 ≃o ℝ≥0) (h : One F) : One (S27UD.resc e F) := fun v hv v' hv' he => by
  have h1 : ∀ {v}, v ∈ jumps (F.path ∘ e) → e v ∈ jumps F.path := fun hv => by rw [S27UD.jumps_iso] at hv; exact hv
  exact e.injective (h _ (h1 hv) _ (h1 hv') he)

/-- **The forests of the half have different disks.** -/
theorem ae_distinct_half (hγ : γ ∈ Ioo (√2) 2) (hs : Sample γ σ P h ξ ℓ) {κ : ℝ≥0} (hκ : 0 < κ) :
    ∀ᵐ x ∂P, Distinct (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x))) := by
  obtain ⟨κ₀, hκ₀, H⟩ := MoT.S27CD.n27_C4 hγ
  have h1 := H P h ξ σ ℓ hs
  have h2 := Zip.HasLawOn.ae h1 ((Measure.quasiMeasurePreserving_fst.ae (ae_one hγ .left)).and (Measure.quasiMeasurePreserving_snd.ae (ae_one hγ .right)))
  filter_upwards [h2] with x k s
  have k' : One (halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ₀ (path ℓ x)) s) := by
    cases s
    · exact k.1
    · exact k.2
  show One _
  rw [S27UD.halfForest_slow hκ₀ hκ]
  exact one_resc _ k'

end Sample

end MoT.S27UC
