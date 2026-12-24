import MoT.SfcInverse
import MoT.Pf.S17_N17_3
import MoT.Pf.S21_F0
import MoT.Pf.S21_O3b
import MoT.Pf.S21_O3c
import MoT.Pf.S19_N7
import MoT.Pf.S18_main

/-!
# 21.O3: finitely many vertices over each point

`docs/reading/sections-21-22.md`, node O3.

A reduction. `fibre_bound` takes the good walks at countably many marks, the trees of the two length processes and the
Brownian law of the pair as named hypotheses. `n21_O3` supplies them from the anchors `MoT.Sfc.lemma18_1`,
`MoT.Sfc.thm19_3` and `MoT.Sfc.thm20_1`. Both also use the change of clock `quantum_clock` (17.N17.3), which rests on
`MoT.Anc.anc_3_1`, `anc_3_text_fields`, `anc_4_text_level`, `anc_4_text_decay` and `MoT.exists_latC`.

The classes of one scalar relation over a point are vertices of one tree; each carries a visit of the walk from a dense
mark to the point. Visits of matched walks give one class, so different classes give unmatched visits, which are ordered
by the turn of the walks, and the turn is bounded (21.O1, 21.O2).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S21_O3

/-- A dense sequence of distinct points. -/
theorem exists_dense_injective : ∃ zs : ℕ → ℂ, Function.Injective zs ∧ DenseRange zs := by
  set e : ℕ ≃ ℚ × ℚ := (Denumerable.eqv (ℚ × ℚ)).symm with he
  refine ⟨fun n => Complex.equivRealProdCLM.symm (((e n).1 : ℝ), ((e n).2 : ℝ)), ?_, ?_⟩
  · intro n m h
    have h' := Complex.equivRealProdCLM.symm.injective h
    rw [Prod.mk.injEq, Rat.cast_inj, Rat.cast_inj] at h'
    exact e.injective (Prod.ext h'.1 h'.2)
  · have h1 : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
    have h2 : DenseRange fun n => Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ) (e n) :=
      h1.comp e.surjective.denseRange (Rat.continuous_coe_real.prodMap Rat.continuous_coe_real)
    exact Complex.equivRealProdCLM.symm.surjective.denseRange.comp h2 Complex.equivRealProdCLM.symm.continuous

/-- A proper surjective contour is at `w` at its first time through `w`. -/
theorem through_spec {η : Contour} (hp : η.proper) (hs : Function.Surjective η.η) (w : ℂ) : η.η (η.through w) = w := by
  have hne : (η.η ⁻¹' {w}).Nonempty := (hs w).imp fun _ h => h
  have hcl : IsClosed (η.η ⁻¹' {w}) := isClosed_singleton.preimage hp.1
  have hbd : BddBelow (η.η ⁻¹' {w}) := by
    have : ∀ᶠ t in atBot, pt (η.η t) ≠ pt w :=
      hp.2.1.eventually (isOpen_ne.mem_nhds (OnePoint.infty_ne_coe w))
    obtain ⟨a, ha⟩ := eventually_atBot.1 this
    exact ⟨a, fun t ht => le_of_lt (not_le.1 fun h => ha t h (congrArg pt ht))⟩
  exact hcl.csInf_mem hne hbd

/-- The walk from the visit of `w` does not depend on the clock. -/
theorem walk_through {k : ℝ} {c η : Contour} (hc : c.areaTime) (τ : ℝ ≃o ℝ) (hτ : c = retime η τ) {w : ℂ}
    (hsingle : η.η ⁻¹' {η.η (η.through w)} = {η.through w}) (hw : η.η (η.through w) = w) (i : Side) :
    walk k η (η.through w) i = walk k c (c.through w) i := by
  have he : η = retime c τ.symm := by
    have : retime c τ.symm = ⟨η.η⟩ := by
      rw [hτ]
      unfold retime
      congr 1
      funext t
      simp
    exact this.symm
  rw [hw] at hsingle
  have hth : c.through w = τ.symm (η.through w) := by
    have : c.η ⁻¹' {w} = {τ.symm (η.through w)} := by
      ext t
      have h1 : t ∈ c.η ⁻¹' {w} ↔ τ t ∈ η.η ⁻¹' {w} := by rw [hτ]; rfl
      rw [h1, hsingle, mem_singleton_iff, mem_singleton_iff]
      exact τ.toEquiv.eq_symm_apply.symm
    show sInf (c.η ⁻¹' {w}) = _
    rw [this, csInf_singleton]
  have := walk_retime k hc τ.symm (η.through w) i
  rw [← he, ← hth] at this
  exact this

/-- Good walks at a set of cuts are good at every part of it. -/
theorem goodWalks_mono {γ : ℝ} {h : PlaneField} {c : Contour} {S S' : Set ℝ} (hG : GoodWalks γ h c S) (hS : S' ⊆ S) :
    GoodWalks γ h c S' where
  single t ht := hG.single t (hS ht)
  ends t ht := hG.ends t (hS ht)
  frontier t ht := hG.frontier t (hS ht)
  merge s hs t ht := hG.merge s (hS hs) t (hS ht)
  between s hs t ht := hG.between s (hS hs) t (hS ht)
  common t ht := hG.common t (hS ht)
  simple t ht := hG.simple t (hS ht)
  other s hs t ht := hG.other s (hS hs) t (hS ht)
  same s hs t ht := hG.same s (hS hs) t (hS ht)
  tails s hs t ht := hG.tails s (hS hs) t (hS ht)
  low hk s hs t ht := hG.low hk s (hS hs) t (hS ht)
  lowMerge hk s hs t ht := hG.lowMerge hk s (hS hs) t (hS ht)
  weyl f hf t ht := hG.weyl f hf t (hS ht)

/-- **21.O3**, with the walks, the trees and the Brownian law as hypotheses. -/
theorem fibre_bound {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (hG : ∀ z : ℕ → ℂ, ∀ᵐ x ∂P, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) z))
    (hT : ∀ z : ℕ → ℂ, DenseRange z → ∀ᵐ x ∂P, ∀ i, TreeOf γ (h x) (quantumCurve γ (h x) (ξ x)) i
      (fun t => coord i (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t))
      (markTimes (quantumCurve γ (h x) (ξ x)) z))
    (hB : ∃ σ r : ℝ, 0 < σ ∧ BrownianPair σ r (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ (i : Side) (p : ℂ),
      {C : Set ℝ | C.Nontrivial ∧
          (∃ u, C = {v | (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))}) ∧
          ∃ u ∈ C, (η x).η u = p}.encard ≤ (⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ : ℕ∞) := by
  intro η
  obtain ⟨zs, hinj, hdense⟩ := exists_dense_injective
  obtain ⟨σ, r, hσ, hBM⟩ := hB
  have hgood : ∀ᵐ x ∂P, (ξ x).atArea ∧ (ξ x).centered :=
    ae_of_ae_map hC.curve.1 (by rw [hC.curve.2]; exact curveLaw_good hγ)
  filter_upwards [hG zs, hT zs hdense, MoT.Pf.S21_F0.classes_scalar hσ hBM,
    MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hgood,
    MoT.Pf.S21_O3c.ae_exists_field hγ hC.curve (MoT.Pf.S21_O3c.ae_walks γ hγ zs)]
    with x hg ht h0 hq hat hf i p
  obtain ⟨h', hξ, hw⟩ := hf
  obtain ⟨-, hproper, hsurj, -, -, τ, -, -, hτ⟩ := hq
  have hη : ∀ n, (η x).η ((η x).through (zs n)) = zs n := fun n => through_spec hproper hsurj (zs n)
  have hwalk : ∀ n, walk (γ ^ 2) (η x) ((η x).through (zs n)) i = walk (γ ^ 2) (ξ x) ((ξ x).through (zs n)) i :=
    fun n => walk_through hat.1.2.2 τ hτ (hg.single _ ⟨n, rfl⟩) (hη n) i
  obtain ⟨x', a, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hw i fun n m => by
    by_cases hnm : n = m
    · exact Or.inr hnm
    · exact Or.inl fun e => hnm (hinj e)
  refine MoT.Pf.S21_O3b.bound_det hγ zs hinj hη x' h2 (fun n => ?_) h3 h4 a h5 h6 h7 h8 (ht i) hg (h0 i).1
  rw [hwalk, hξ]
  exact h1 n

/-- **21.O3.** Almost surely, for every colour and every point `p`, at most `⌈k / (2(4 - k))⌉` classes of the scalar
relation with at least two times lie over `p`. -/
theorem n21_O3 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ (i : Side) (p : ℂ),
      {C : Set ℝ | C.Nontrivial ∧
          (∃ u, C = {v | (u, v) ∈ treeRel (fun r => coord i (lengthPair γ (h x) (η x) r))}) ∧
          ∃ u ∈ C, (η x).η u = p}.encard ≤ (⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ : ℕ∞) := by
  obtain ⟨σ, r, hσ, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := by
    rw [volume_pi, Measure.pi_of_empty]
    exact ⟨Measure.dirac_ne_zero⟩
  refine fibre_bound γ hγ P h ξ hC (fun z => ?_) (fun z hz => ?_) ⟨σ, r, hσ, (H P h ξ hC).1⟩
  · filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC z (fun _ => 0) 0).1] with x hx
    obtain ⟨s, hs⟩ := hx.exists
    exact goodWalks_mono hs (subset_union_left.trans subset_union_left)
  · exact (thm20_1 γ hγ P h ξ hC z hz).mono fun x hx => hx.1

end MoT.Pf.S21_O3
