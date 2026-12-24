import MoT.S33P3BG
import MoT.S33P2A
import MoT.S33M3
import MoT.S33P3BD

/-!
# 33.P3b, part H: the law of the segments read backwards

`segs_law`: over disjoint intervals of lengths `a i` the backward records of one forest have together the law of forward records of `[0, a i]` of independent
forests.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {S : Type} [MeasurableSpace S]

/-- The backward record as a function of the marked piece. -/
theorem back_piece (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}
    (hD : Sec27.HasMarks K X D P) {l u : ℝ} (h0 : 0 ≤ l) (hu : l < u) :
    ∃ f : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 → Seg 𝓓, Measurable f ∧
      ∀ᵐ ω ∂P, f (Sec27.markedPiece (path X ω) (path D ω) (lineTime (path X ω) l) (lineTime (path X ω) u)) =
        backRec (path X ω) (path D ω) l (u - l) := by
  obtain ⟨-, -, ⟨-, f, hf, hf'⟩, -⟩ := MoT.S33M3.mirror K hp hX D hD.2 h0 (sub_pos.2 hu)
  refine ⟨fun y => f (y.2.2, y.2.1), hf.comp (measurable_snd.snd.prodMk measurable_snd.fst), ?_⟩
  filter_upwards [hf', MoT.S27F4.ae_isGoodPath hp one_pos hX, MoT.Pf.S27_F3.f3_passages hp hX] with ω h1 h2 h3
  obtain ⟨-, h4, -⟩ := h3 l h0
  obtain ⟨-, h5, h6⟩ := h3 u (h0.trans hu.le)
  have hlt : lineTime (path X ω) l < lineTime (path X ω) u := (S33P2.lineTime_mono h2 hu.le).lt_of_ne fun h => by
    rw [h, h5] at h4; linarith
  rw [← h1]
  exact congrArg f (fwd_piece h2.cadlag (path D ω) hlt (h6.trans h5.symm)).symm

variable {I : Type} {l a : I → ℝ}

/-- The segments over disjoint intervals are independent. -/
theorem segs_indep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}
    (hD : Sec27.HasMarks K X D P) {φ : 𝓓 → S} (hφ : Measurable φ) (h0 : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 < a i)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (l i) (l i + a i)) (Ioo (l j) (l j + a j))) :
    iIndepFun (fun i ω => dn φ (backRec (path X ω) (path D ω) (l i) (a i))) P := by
  refine iIndepFun_iff_finset.2 fun s => ?_
  obtain ⟨y, n, hy0, hy, hn, hyn⟩ := exists_gaps s (l := l) (u := fun i => l i + a i) (fun i _ => h0 i)
    (fun i _ => lt_add_of_pos_right _ (ha i)) fun i _ j _ => hd i j
  have h1 := (MoT.Pf.S27_F3.f3_pieces_indep hp hX hD y hy0 hy).precomp hn
  have key : ∀ i : s, ∃ f : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 → Seg 𝓓, Measurable f ∧
      ∀ᵐ ω ∂P, f (Sec27.markedPiece (path X ω) (path D ω) (lineTime (path X ω) (l i)) (lineTime (path X ω) (l i + a i))) =
        backRec (path X ω) (path D ω) (l i) (l i + a i - l i) :=
    fun i => back_piece hp hX K hD (h0 i) (lt_add_of_pos_right _ (ha i))
  choose f hf hf' using key
  refine (h1.comp (fun i => dn φ ∘ f i) fun i => (measurable_dn hφ).comp (hf i)).congr fun i => ?_
  filter_upwards [hf' i] with ω h2
  have e : l i + a i - l i = a i := by ring
  rw [e] at h2
  simp only [Function.comp_apply, (hyn i).1, (hyn i).2]
  exact congrArg (dn φ) h2

/-- **The law of the segments read backwards.** -/
theorem segs_law [Countable I] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓}
    (hD : Sec27.HasMarks K X D P) {φ : 𝓓 → S} (hφ : Measurable φ) (h0 : ∀ i, 0 ≤ l i) (ha : ∀ i, 0 < a i)
    (hd : ∀ i j, i ≠ j → Disjoint (Ioo (l i) (l i + a i)) (Ioo (l j) (l j + a j)))
    {Z : ℝ × Ω → Seg S} (hZ : Measurable Z) (hZ' : ∀ a : ℝ, 0 < a → ∀ᵐ ω ∂P, Z (a, ω) = dn φ (fwdRec (path X ω) (path D ω) 0 a))
    {j : I → ℕ} (hj : Function.Injective j) :
    IdentDistrib (fun ω i => dn φ (backRec (path X ω) (path D ω) (l i) (a i))) (fun ω' i => Z (a i, ω' (j i))) P
      (Measure.infinitePi fun _ : ℕ => P) := by
  have hid : ∀ i, IdentDistrib (fun ω => dn φ (backRec (path X ω) (path D ω) (l i) (a i))) (fun ω => Z (a i, ω)) P P := fun i =>
    ((MoT.S33M3.mirror K hp hX D hD.2 (h0 i) (ha i)).1.comp (measurable_dn hφ)).trans
      (IdentDistrib.of_ae_eq ((hZ.comp (measurable_const.prodMk measurable_id)).aemeasurable) (hZ' (a i) (ha i))).symm
  have hm : AEMeasurable (fun ω i => dn φ (backRec (path X ω) (path D ω) (l i) (a i))) P :=
    aemeasurable_pi_iff.2 fun i => (hid i).aemeasurable_fst
  have hm' : ∀ i, Measurable fun ω' : ℕ → Ω => Z (a i, ω' (j i)) := fun i =>
    hZ.comp (measurable_const.prodMk (measurable_pi_apply (j i)))
  refine ⟨hm, (measurable_pi_iff.2 hm').aemeasurable, ?_⟩
  have hi' : iIndepFun (fun i (ω' : ℕ → Ω) => Z (a i, ω' (j i))) (Measure.infinitePi fun _ : ℕ => P) := by
    have h1 : iIndepFun (fun (n : ℕ) (ω' : ℕ → Ω) => ω' n) (Measure.infinitePi fun _ : ℕ => P) :=
      iIndepFun_infinitePi (P := fun _ : ℕ => P) (X := fun _ ω => ω) fun _ => measurable_id
    exact (h1.precomp hj).comp (fun i ω => Z (a i, ω)) fun i => hZ.comp (measurable_const.prodMk measurable_id)
  rw [(iIndepFun_iff_map_fun_eq_infinitePi_map₀ hm).1 (segs_indep hp hX K hD hφ h0 ha hd),
    (iIndepFun_iff_map_fun_eq_infinitePi_map hm').1 hi']
  congr 1
  funext i
  have h2 : (Measure.infinitePi fun _ : ℕ => P).map (fun ω' => Z (a i, ω' (j i))) = P.map fun ω => Z (a i, ω) := by
    have h3 : P.map (fun ω => Z (a i, ω)) = ((Measure.infinitePi fun _ : ℕ => P).map fun ω' => ω' (j i)).map fun ω => Z (a i, ω) :=
      congrArg (Measure.map _) (Measure.infinitePi_map_eval (fun _ : ℕ => P) (j i)).symm
    have h4 : Measurable fun ω => Z (a i, ω) := hZ.comp (measurable_const.prodMk measurable_id)
    exact ((h3.trans (Measure.map_map h4 (measurable_pi_apply (j i)))).trans rfl).symm
  rw [h2]
  exact (hid i).map_eq

end MoT.S33P3B
