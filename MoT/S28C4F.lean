import MoT.S28C4E
import MoT.S15B51E

/-!
# Piece 28.C4, part F: joint law of a list with independent chords, and almost sure facts about the beads

* `joint_deco`: if the chain of the list `out` is independent of `e`, then so is this chain with independent curves (13.R on conditioned laws).
* `ae_curves`, `ae_counter`: what holds almost surely for the counterflow line holds in every bead of the wedge; the fields are regular.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.Anc MoT.Sk13

section joint

variable {γ w : ℝ} {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y] {n : ℕ}

theorem deco_beads (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] (hμ : S13R1.Inv μ)
    {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] (h : ρ.map (plainBeads γ) = wedge γ w) :
    (decorate ρ μ).map (beads γ) = (rawDecorated γ w μ).map (beads γ) := by
  have hg : ∀ᵐ r ∂rawWedge γ w, S13R1.IsGood γ r := (S15B51.rep_wedge hγ hw).reg.mono fun _ => S13R1.good_of_reg
  have h1 := congrArg (Measure.map (beads γ)) (S13R1.deco_eq (ρ := ρ) (ρ' := rawWedge γ w) h hμ)
  rw [Measure.map_map (measurable_beads γ n) (S13R1.measurable_nfd γ), Measure.map_map (measurable_beads γ n) (S13R1.measurable_nfd γ)] at h1
  have e1 : beads γ ∘ S13R1.NFd γ =ᵐ[decorate ρ μ] beads γ :=
    (S13R1.ae_forget (μ := μ) (S13R1.ae_good (ρ := ρ) (ρ' := rawWedge γ w) h hg)).mono fun r hr => S13R1.nfd_same hr
  have e2 : beads γ ∘ S13R1.NFd γ =ᵐ[decorate (rawWedge γ w) μ] beads γ := (S13R1.ae_forget (μ := μ) hg).mono fun r hr => S13R1.nfd_same hr
  rw [Measure.map_congr e1, Measure.map_congr e2] at h1
  exact h1

/-- The list with its curves. -/
def dress (γ : ℝ) (out : R → RawChain HField) (q : R × (ℕ → Fin n → Curve)) : Chain (DBead γ n) := beads γ (attach (out q.1, q.2))

theorem measurable_dress {out : R → RawChain HField} (ho : Measurable out) : Measurable (dress (n := n) γ out) :=
  (measurable_beads γ n).comp (S15O1.measurable_attach.comp ((ho.comp measurable_fst).prodMk measurable_snd))

/-- **13.R with a condition.** -/
theorem joint_deco (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] (hμ : S13R1.Inv μ)
    {D : Measure R} [IsProbabilityMeasure D] {out : R → RawChain HField} (ho : Measurable out) {e : R → Y} {α : Measure Y} [IsProbabilityMeasure α]
    (h : HasLawOn D (fun r => (e r, plainBeads γ (out r))) (α.prod (wedge γ w))) :
    HasLawOn (D.prod (Measure.infinitePi fun _ : ℕ => asProb μ)) (fun q => (e q.1, dress γ out q)) (α.prod ((rawDecorated γ w μ).map (beads γ))) := by
  have ha : AEMeasurable e D := measurable_fst.comp_aemeasurable h.1
  wlog he : Measurable e generalizing e
  · have h1 : e =ᵐ[D] ha.mk e := ha.ae_eq_mk
    have h2 : (fun r => (e r, plainBeads γ (out r))) =ᵐ[D] fun r => (ha.mk e r, plainBeads γ (out r)) := h1.mono fun r hr => by simp only [hr]
    have h3 := this (e := ha.mk e) ⟨h.1.congr h2, by rw [← Measure.map_congr h2]; exact h.2⟩ ha.measurable_mk.aemeasurable ha.measurable_mk
    have h4 : (fun q : R × (ℕ → Fin n → Curve) => (ha.mk e q.1, dress γ out q)) =ᵐ[D.prod (Measure.infinitePi fun _ : ℕ => asProb μ)]
        fun q => (e q.1, dress γ out q) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q hq
      rw [hq]
    exact ⟨h3.1.congr h4, by rw [← Measure.map_congr h4]; exact h3.2⟩
  have hm : Measurable fun q : R × (ℕ → Fin n → Curve) => (e q.1, dress γ out q) := (he.comp measurable_fst).prodMk (measurable_dress ho)
  have hp := (measurable_plainBeads γ).comp ho
  have : IsProbabilityMeasure ((rawDecorated γ w μ).map (beads γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_beads γ n).aemeasurable).2 inferInstance
  refine ⟨hm.aemeasurable, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
  have h1 : ∀ C, MeasurableSet C → D (e ⁻¹' A ∩ (plainBeads γ ∘ out) ⁻¹' C) = α A * wedge γ w C := fun C hC => by
    have := congrArg (fun m : Measure (Y × Chain (Bead γ)) => m (A ×ˢ C)) h.2
    simp only [Measure.prod_prod] at this
    exact ((Measure.map_apply (f := fun r => (e r, plainBeads γ (out r))) (he.prodMk hp) (hA.prod hC)).symm.trans this)
  have h0 : D (e ⁻¹' A) = α A := by
    have := h1 univ MeasurableSet.univ
    rwa [measure_univ, mul_one, preimage_univ, inter_univ] at this
  rw [Measure.map_apply hm (hA.prod hB)]
  have hset : (fun q : R × (ℕ → Fin n → Curve) => (e q.1, dress γ out q)) ⁻¹' A ×ˢ B = ((e ⁻¹' A) ×ˢ univ) ∩ (dress γ out ⁻¹' B) := by
    ext q; simp
  by_cases h2 : α A = 0
  · rw [h2, zero_mul, hset]
    refine measure_mono_null inter_subset_left ?_
    rw [Measure.prod_prod, h0, h2, zero_mul]
  · have h2' : α A ≠ ⊤ := measure_ne_top _ _
    let D' : Measure R := (α A)⁻¹ • D.restrict (e ⁻¹' A)
    have pD : IsProbabilityMeasure D' := ⟨by
      show (α A)⁻¹ • (D.restrict (e ⁻¹' A)) univ = 1
      rw [Measure.restrict_apply_univ, h0, smul_eq_mul, ENNReal.inv_mul_cancel h2 h2']⟩
    have pρ : IsProbabilityMeasure (D'.map out) := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
    have h3 : (D'.map out).map (plainBeads γ) = wedge γ w := by
      rw [Measure.map_map (measurable_plainBeads γ) ho]
      ext C hC
      rw [Measure.map_apply hp hC]
      show (α A)⁻¹ • (D.restrict (e ⁻¹' A)) _ = _
      rw [Measure.restrict_apply (hp hC), inter_comm, h1 C hC, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h2 h2', one_mul]
    have h4 := congrArg (fun m : Measure (Chain (DBead γ n)) => m B) (deco_beads hγ hw hμ h3)
    have h5 : (decorate (D'.map out) μ).map (beads γ) = (D'.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map (dress γ out) := by
      have := Measure.map_prod_map D' (Measure.infinitePi fun _ : ℕ => asProb μ) ho measurable_id
      rw [Measure.map_id] at this
      unfold decorate
      rw [this, Measure.map_map (measurable_beads γ n) S15O1.measurable_attach,
        Measure.map_map ((measurable_beads γ n).comp S15O1.measurable_attach) (ho.prodMap measurable_id)]
      rfl
    have h6 : D'.prod (Measure.infinitePi fun _ : ℕ => asProb μ) =
        (α A)⁻¹ • (D.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).restrict ((e ⁻¹' A) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_smul_left]
    simp only [h5, h6] at h4
    rw [← h4, Measure.map_apply (measurable_dress ho) hB, Measure.smul_apply, Measure.restrict_apply (measurable_dress ho hB), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h2 h2', one_mul, hset, inter_comm]

end joint

/-! ## Almost sure facts -/

variable {γ ρ₁ ρ₂ : ℝ}

/-- What holds almost surely for the counterflow line holds in all beads. -/
theorem ae_curves (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {q : Curve → Prop}
    (h : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, q c) : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ i l g c, r i = some (l, g, c) → q (c 0) := by
  have hP := prob_line hγ h₁ h₂
  obtain ⟨N, hN, hNm, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have m0 : Measurable fun c : Fin 1 → Curve => c 0 := measurable_pi_apply 0
  have h1 : ∀ᵐ c ∂asProb (oneCurve (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂)), c ∈ (fun c : Fin 1 → Curve => c 0) ⁻¹' Nᶜ := by
    rw [asProb_law]
    exact (ae_map_iff measurable_one1.aemeasurable (m0 hNm.compl)).2 (compl_mem_ae_iff.2 h0)
  refine (S15O1.ae_beads (m0 hNm.compl) h1).mono fun r hr i l g c hi => ?_
  by_contra hn
  exact hr i l g c hi (hN hn)

theorem labelled_forget {n : ℕ} {r : RawChain (Dec hWin n)} (h : S13C0.Labelled (forget r)) : S13C0.Labelled r := by
  have h1 : ∀ i, (r i).isSome → (forget r i).isSome := fun i hi => by simpa [forget, RawChain.map] using hi
  exact fun i j hi hj e => h i j (h1 i hi) (h1 j hj) (by unfold forget; rw [lab_map, lab_map]; exact e)

/-- The fields of the wedge are regular. -/
theorem ae_reg (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) {n : ℕ} (μ : Measure (Fin n → Curve)) [IsProbabilityMeasure μ] :
    ∀ᵐ r ∂rawDecorated γ W μ, RegChain γ (forget r) := S13R1.ae_forget (μ := μ) (S15B51.rep_wedge hγ hW).reg

end MoT.S28C4
