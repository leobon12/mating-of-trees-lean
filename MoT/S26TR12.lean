import MoT.S26TR12FB
import MoT.S26TR9
import MoT.S27GDBBase
import MoT.S26TR12Base

/-!
# 26.Tr12: the law of size and disk of the selected jump

Text `39-transfer` 468-476. The law of (size, mark) under `ℚ_{m,1}` is the same for all samples (26.Tr6), and the disk is a function of the mark (26.Tr7). So one
sample on a standard Borel space is enough, where 26.Tr9 gives the coupling (`law_field`), and colour `L`: the law of the marks for `R` is the mirror image.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.S26TR11
open MoT.S02C9 (Mk)
open MoT.S26TR7 (cen)
open MoT.Sk02x (swapMark axPt axPt_mem)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

/-- **26.Tr12.** -/
theorem n26_Tr12 : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (j : Side) {Ψ : MoT.S02C9.Mk → TDisk} (hΨ : Decodes γ P h ξ Ψ)
    {m : ℝ≥0} (hm : 0 < m) {N : Measure (Ω × ℝ≥0)}
    (hN : IsSelected P ℓ (futZ γ h ξ) j 1 m N),
    let Z : Ω → ℝ≥0 → ℝ × ℝ := path (futZ γ h ξ)
    AEMeasurable (fun q : Ω × ℝ≥0 => gapMark (path ℓ q.1) (Z q.1) q.2) N ∧
    N.map (fun q => (jumpSize (path ℓ q.1) (Z q.1) j q.2, (Ψ (gapMark (path ℓ q.1) (Z q.1) q.2)).disk γ)) =
      (Sk24.sizeLaw (4 / γ ^ 2)).bind fun l => (For.rootedAt γ l).map fun d => (l, d) := by
  intro γ σ Ω _ P h ξ ℓ hγ hS j Ψ hΨ v₀ hv N hN
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨hmk, hint⟩ := (mark_law hγ hS j hv).2 N hN
  refine ⟨measurable_snd.comp_aemeasurable hmk, ?_⟩
  -- the decoder of 26.Tr7
  obtain ⟨Ψ₀, hm₀, H₀⟩ := S26TR7.n26_Tr7 γ hγ
  -- a sample on a standard Borel space, with its coupling
  obtain ⟨Ω', _, _, P', h', ξ', σ', ℓ', hS'⟩ := S27GD.exists_std_sample hγ
  obtain rfl := scale_eq hγ hS hS'
  obtain ⟨⟨N', hN'⟩, hlaw⟩ := mark_law hγ hS' .left hv
  obtain ⟨hmk', hint'⟩ := hlaw N' hN'
  obtain ⟨m, hm⟩ := exists_minClock hγ hS'
  obtain ⟨R, un, Q, hQ⟩ := S26TR9.n26_Tr9 hγ hS' hm hv hN'
  have hΨ₀ : Decodes γ P' h' ξ' Ψ₀ := ⟨hm₀, (H₀ P' _ _ hS'.coupled).mono fun x hx a b hab => (hx a b hab).1⟩
  have hd := (RDisk.measurable_mk γ).comp ((measurable_fst : Measurable (Prod.fst : TDisk → HField)).comp hm₀)
  have hG : Measurable fun p : ℝ × Mk => (p.1, (Ψ₀ p.2).disk γ) := measurable_fst.prodMk (hd.comp measurable_snd)
  -- the given decoder is that of 26.Tr7
  have h1 : (fun q => (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) j q.2, (Ψ (gapMark (path ℓ q.1) (path (futZ γ h ξ) q.1) q.2)).disk γ)) =ᵐ[N]
      fun q => (fun p : ℝ × Mk => (p.1, (Ψ₀ p.2).disk γ)) (szMark γ h ξ ℓ j q) := by
    filter_upwards [ae_sel hγ hS hv hN (hΨ.reads.and (H₀ P h ξ hS.coupled))] with q a
    have e := S26DU.n26_D2 γ _ _ _ _ _ _ (a.1.1 _ _ a.2.2) (a.1.2 _ _ a.2.2).1
    show (_, (Ψ (gapExc _ _ _)).disk γ) = (_, (Ψ₀ (gapExc _ _ _)).disk γ)
    exact congrArg (fun d : TDisk => (jumpSize (path ℓ q.1) (path (futZ γ h ξ) q.1) j q.2, d.disk γ)) e
  refine (Measure.map_congr h1).trans ?_
  rw [← disk_law hγ']
  cases j with
  | left =>
    have h2 : N.map (fun q => (fun p : ℝ × Mk => (p.1, (Ψ₀ p.2).disk γ)) (szMark γ h ξ ℓ .left q)) =
        N'.map fun q => (fun p : ℝ × Mk => (p.1, (Ψ₀ p.2).disk γ)) (szMark γ h' ξ' ℓ' .left q) :=
      map_eq_of (hG.comp_aemeasurable hmk) (hG.comp_aemeasurable hmk') fun Φ hΦ => (hint _ (hΦ.comp hG)).trans (hint' _ (hΦ.comp hG)).symm
    rw [h2]
    refine (law_field hγ hS' hm hv hN' hQ hΨ₀ hmk' (F := fun p : ℝ × HField => (p.1, RDisk.mk γ p.2))
      (measurable_fst.prodMk ((RDisk.measurable_mk γ).comp measurable_snd))).trans ?_
    simp only [mk_cen]
  | right =>
    have hG' : Measurable fun p : ℝ × Mk => (p.1, (Ψ₀ (swapMark p.2)).disk γ) :=
      measurable_fst.prodMk (hd.comp (S02CE.measurable_swapMark.comp measurable_snd))
    have h2 : N.map (fun q => (fun p : ℝ × Mk => (p.1, (Ψ₀ p.2).disk γ)) (szMark γ h ξ ℓ .right q)) =
        N'.map fun q => (fun p : ℝ × Mk => (p.1, (Ψ₀ (swapMark p.2)).disk γ)) (szMark γ h' ξ' ℓ' .left q) :=
      map_eq_of (hG.comp_aemeasurable hmk) (hG'.comp_aemeasurable hmk') fun Φ hΦ =>
        ((hint _ (hΦ.comp hG)).trans (limInt_swap hS.pos (S26TR15.corr_mem hγ) (hΦ.comp hG))).trans (hint' _ (hΦ.comp hG')).symm
    have h3 : (fun q => (fun p : ℝ × Mk => (p.1, (Ψ₀ (swapMark p.2)).disk γ)) (szMark γ h' ξ' ℓ' .left q)) =ᵐ[N']
        fun q => (fun p : ℝ × HField => (p.1, RDisk.mk γ (Anc.flip p.2))) (jumpSize (path ℓ' q.1) (path (futZ γ h' ξ') q.1) .left q.2,
          (Ψ₀ (gapMark (path ℓ' q.1) (path (futZ γ h' ξ') q.1) q.2)).1) := by
      filter_upwards [ae_sel hγ hS' hv hN' (H₀ P' _ _ hS'.coupled)] with q a
      exact congrArg (fun d : TDisk => (jumpSize (path ℓ' q.1) (path (futZ γ h' ξ') q.1) .left q.2, d.disk γ)) (a.1 _ _ a.2.2).2
    rw [h2, Measure.map_congr h3]
    refine (law_field hγ hS' hm hv hN' hQ hΨ₀ hmk' (F := fun p : ℝ × HField => (p.1, RDisk.mk γ (Anc.flip p.2)))
      (measurable_fst.prodMk ((RDisk.measurable_mk γ).comp (S13X.measurable_flip.comp measurable_snd)))).trans ?_
    simp only [flip_cen]
    -- the mirror image of the disk
    have hg : Measurable fun D : HField => (perimeter γ D, RDisk.mk γ D) := (Lim.measurable_perimeter γ).prodMk (RDisk.measurable_mk γ)
    conv_rhs => rw [← disk_flip, Measure.map_map hg S13X.measurable_flip]
    refine congrArg (fun f => (bigDisk γ).map f) (funext fun D => ?_)
    show _ = (perimeter γ (Anc.flip D), _)
    rw [per_flip]

end MoT.S26TR12
