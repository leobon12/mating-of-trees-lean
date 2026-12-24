import MoT.S33M3L
import MoT.S33M3N
import MoT.S33M3O
import MoT.S33M3Q

/-!
# 33.M3: Lemma 33.1 (47-orient.tex 64 to 195) for the record

The backward record of a segment of a forest has the law of a forward record, forward and backward record determine one another, and all
passage times, line coordinates and heights are reflected.

Proof. For the segment `[0,a]` the rearranged records of 33.M2 have the law of the forward record and converge to the backward record (33.M1);
the passage times at rational fractions, which are Borel functions of the record, converge too (`passage_limit`, `zero_law`). The segment
`[x,x+a]` is a segment `[0,a]` of the increments after `τ_x` (27.F3), and its marked record has the same law (`Pf.S27_F3.f3_pieces_ident`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Zip MoT.Sec27

section Main

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K]

/-- The law of the segment `[x, x+a]` is that of `[0,a]`, in the words of part G. -/
theorem seg_law (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {D : ℝ≥0 → Ω → 𝓓} (hD : HasMarks K X D P) {x a : ℝ} (hx : 0 ≤ x)
    (ha : 0 < a) : IdentDistrib (fun ω => Fw (sh (path X ω) (lineTime (path X ω) x)) (fun u => path D ω (lineTime (path X ω) x + u)) a)
      (fun ω => Fw (path X ω) (path D ω) a) P P := by
  have hg : Measurable fun m : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 => ((m.2.2, m.2.1) : Rcd 𝓓) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have H := (MoT.Pf.S27_F3.f3_pieces_ident hp hX hD x 0 a hx le_rfl ha.le).comp hg
  have h0 := good_ae hp hX ha
  have h1 := good_ae hp (shift_stable hp hX hx) ha
  have e1 : ∀ᵐ ω ∂P, ((fun m : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 => ((m.2.2, m.2.1) : Rcd 𝓓)) ∘
      fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) x) (lineTime (path X ω) (x + a))) ω =
      Fw (sh (path X ω) (lineTime (path X ω) x)) (fun u => path D ω (lineTime (path X ω) x + u)) a := by
    filter_upwards [h0, h1] with ω a0 a1 using sh_piece a0.1 hx a1.1 _
  have e2 : ∀ᵐ ω ∂P, ((fun m : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 => ((m.2.2, m.2.1) : Rcd 𝓓)) ∘
      fun ω => markedPiece (path X ω) (fun r => D r ω) (lineTime (path X ω) 0) (lineTime (path X ω) (0 + a))) ω =
      Fw (path X ω) (path D ω) a := by
    filter_upwards [h0] with ω a0
    have e : sh (path X ω) (lineTime (path X ω) 0) = path X ω := by
      funext u
      rw [sh, a0.1.line0, zero_add, a0.1.good.zero, sub_zero]
    refine (sh_piece a0.1 le_rfl (by rw [e]; exact a0.1) _).trans ?_
    rw [e, a0.1.line0]
    simp only [zero_add]
    rfl
  exact ((IdentDistrib.of_ae_eq H.aemeasurable_fst e1).symm.trans H).trans (IdentDistrib.of_ae_eq H.aemeasurable_snd e2)

/-- 33.M3 for marks which are measurable in the time and the sample point. -/
theorem mirror_meas (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓) (hD : HasMarks K X D P) {x a : ℝ}
    (hx : 0 ≤ x) (ha : 0 < a) :
    let fwd := fun (y : ℝ) ω => fwdRec (path X ω) (path D ω) y a
    let back := fun ω => backRec (path X ω) (path D ω) x a
    IdentDistrib back (fwd 0) P P ∧ Recovers P back (fwd x) ∧ Recovers P (fwd x) back ∧
    ∀ᵐ ω ∂P, let X₀ := path X ω
      let X' := compPath p (back ω).2
      let S := lineTime X₀ (x + a)
      (∀ r ∈ segJumps X₀ x a, jump X' (S - circleTime X₀ r 0) = jump X₀ r ∧
        (∀ᵐ h' ∂volume.restrict (Ioo 0 (jump X₀ r)),
          circleTime X' (S - circleTime X₀ r 0) (jump X₀ r - h') = S - circleTime X₀ r h') ∧
        circleTime X' (S - circleTime X₀ r 0) 0 = S - r) ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 a), lineTime X' (a - y) = S - lineTime X₀ (x + y)) ∧
      ∀ r ∈ segJumps X₀ x a, lineCoord X' (S - circleTime X₀ r 0) = x + a - lineCoord X₀ r ∧
        ∀ s ∈ segJumps X₀ x a, r < s → s < circleTime X₀ r 0 →
          height X' (S - circleTime X₀ r 0) (S - circleTime X₀ s 0) = jump X₀ r - height X₀ r s := by
  intro fwd back
  have : Nonempty 𝓓 := nonempty_of_isProbabilityMeasure (K 0)
  have h0 := good_ae hp hX ha
  have h1 := good_ae hp (shift_stable hp hX hx) ha
  have H := seg_law hp hX hD hx ha
  obtain ⟨hL, hG, hC⟩ := zero_law K hp hX D hD.2 ha
  have hm : Measurable fun ρ : Rcd 𝓓 => dec (refl p a ρ) := measurable_dec.comp measurable_refl
  have hG' : ∀ᵐ ω ∂P, Gd p a (dec (refl p a (Fw (sh (path X ω) (lineTime (path X ω) x)) (fun u => path D ω (lineTime (path X ω) x + u)) a))) :=
    H.symm.ae_snd (p := fun ρ => Gd p a (dec (refl p a ρ))) (hm measurableSet_Gd) hG
  have hC' : ∀ᵐ ω ∂P, Cn p a (refl p a (Fw (sh (path X ω) (lineTime (path X ω) x)) (fun u => path D ω (lineTime (path X ω) x + u)) a)) :=
    H.symm.ae_snd (p := fun ρ => Cn p a (refl p a ρ)) (measurable_refl measurableSet_Cn) hC
  have eF : ∀ᵐ ω ∂P, fwd x ω = Fw (sh (path X ω) (lineTime (path X ω) x)) (fun u => path D ω (lineTime (path X ω) x + u)) a := by
    filter_upwards [h0, h1] with ω a0 a1 using sh_fwd a0.1 hx a1.1 _
  have key : ∀ᵐ ω ∂P, dec (refl p a (fwd x ω)) = back ω ∧ dec (refl p a (back ω)) = fwd x ω ∧
      Mir (sh (path X ω) (lineTime (path X ω) x)) a (compPath p (back ω).2) := by
    filter_upwards [h0, h1, hG', hC', eF] with ω a0 a1 a2 a3 a4
    obtain ⟨b1, b2, b3⟩ := a1.1.mir a1.2 a2 a3
    have b4 : back ω = _ := sh_back a0.1 hx a1.1 (path D ω)
    rw [a4, b4]
    exact ⟨b1, a1.1.refl_back b2 b3, b3⟩
  have mF : AEMeasurable (fwd x) P := H.aemeasurable_fst.congr (eF.mono fun ω h => h.symm)
  have mB : AEMeasurable back P := (hm.comp_aemeasurable mF).congr (key.mono fun ω h => h.1)
  refine ⟨?_, ⟨mB, _, hm, key.mono fun ω h => h.2.1⟩, ⟨mF, _, hm, key.mono fun ω h => h.1⟩, ?_⟩
  · have e1 : ∀ᵐ ω ∂P, back ω =
        dec (refl p a (Fw (sh (path X ω) (lineTime (path X ω) x)) (fun u => path D ω (lineTime (path X ω) x + u)) a)) := by
      filter_upwards [key, eF] with ω a1 a2
      rw [← a1.1, a2]
    exact (((IdentDistrib.of_ae_eq mB e1).trans (H.comp hm)).trans hL).trans
      (IdentDistrib.of_ae_eq hL.aemeasurable_snd (h0.mono fun ω h => (h.1.fwd_eq).symm))
  · filter_upwards [h0, h1, key] with ω a0 a1 a2 using clauses a0.1 hx a1.1 a2.2.2

end Main

/-- The records see the marks at the jumps only. -/
theorem rec_congr {𝓓 : Type*} [MeasurableSpace 𝓓] {z : ℝ≥0 → ℝ} {D D' : ℝ≥0 → 𝓓} (h : ∀ r ∈ jumps z, D' r = D r) (x a : ℝ) :
    fwdRec z D' x a = fwdRec z D x a ∧ backRec z D' x a = backRec z D x a := by
  constructor <;>
  · refine congrArg (Prod.mk _) (congrArg Measure.sum (funext fun r => ?_))
    rw [h r r.2.1]

/-- **33.M3** = Lemma 33.1 for the record, with the positions on the circles and on the line. -/
theorem mirror : ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ} {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] (K : Kernel ℝ 𝓓) [IsMarkovKernel K] (hp : 1 < p ∧ p < 2) (hX : Lev.IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path X) MeasurableSpace.pi) (fun ω => Lev.jumps (Lev.path X ω)) D
      (fun r ω => K (Lev.jump (Lev.path X ω) r))) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a),
    let fwd := fun (y : ℝ) ω => fwdRec (Lev.path X ω) (Lev.path D ω) y a
    let back := fun ω => backRec (Lev.path X ω) (Lev.path D ω) x a
    IdentDistrib back (fwd 0) P P ∧ Recovers P back (fwd x) ∧ Recovers P (fwd x) back ∧
    ∀ᵐ ω ∂P, let X₀ := Lev.path X ω
      let X' := compPath p (back ω).2
      let S := Lev.lineTime X₀ (x + a)
      (∀ r ∈ segJumps X₀ x a, Lev.jump X' (S - Lev.circleTime X₀ r 0) = Lev.jump X₀ r ∧
        (∀ᵐ h' ∂volume.restrict (Ioo 0 (Lev.jump X₀ r)),
          Lev.circleTime X' (S - Lev.circleTime X₀ r 0) (Lev.jump X₀ r - h') = S - Lev.circleTime X₀ r h') ∧
        Lev.circleTime X' (S - Lev.circleTime X₀ r 0) 0 = S - r) ∧
      (∀ᵐ y ∂volume.restrict (Ioo 0 a), Lev.lineTime X' (a - y) = S - Lev.lineTime X₀ (x + y)) ∧
      ∀ r ∈ segJumps X₀ x a, Lev.lineCoord X' (S - Lev.circleTime X₀ r 0) = x + a - Lev.lineCoord X₀ r ∧
        ∀ s ∈ segJumps X₀ x a, r < s → s < Lev.circleTime X₀ r 0 →
          Lev.height X' (S - Lev.circleTime X₀ r 0) (S - Lev.circleTime X₀ s 0) = Lev.jump X₀ r - Lev.height X₀ r s := by
  intro Ω _ P _ p X 𝓓 _ _ K _ hp hX D hD x a hx ha fwd back
  obtain ⟨D', hD', he⟩ := exists_marks hp hX hD
  obtain ⟨h1, h2, h3, h4⟩ := mirror_meas hp hX D' hD' hx ha
  have eF : ∀ y, ∀ᵐ ω ∂P, fwdRec (path X ω) (path D' ω) y a = fwd y ω := fun y => he.mono fun ω h => (rec_congr h y a).1
  have eB : ∀ᵐ ω ∂P, backRec (path X ω) (path D' ω) x a = back ω := he.mono fun ω h => (rec_congr h x a).2
  refine ⟨((IdentDistrib.of_ae_eq h1.aemeasurable_fst eB).symm.trans h1).trans (IdentDistrib.of_ae_eq h1.aemeasurable_snd (eF 0)), ?_, ?_, ?_⟩
  · obtain ⟨m, f, hf, h⟩ := h2
    refine ⟨m.congr eB, f, hf, ?_⟩
    filter_upwards [h, eB, eF x] with ω a1 a2 a3
    rw [← a2, ← a3]; exact a1
  · obtain ⟨m, f, hf, h⟩ := h3
    refine ⟨m.congr (eF x), f, hf, ?_⟩
    filter_upwards [h, eB, eF x] with ω a1 a2 a3
    rw [← a2, ← a3]; exact a1
  · filter_upwards [h4, eB] with ω a1 a2
    rw [← a2]; exact a1

end MoT.S33M3
