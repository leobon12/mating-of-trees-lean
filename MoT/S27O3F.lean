import MoT.S33M3
import MoT.S27O3B

/-!
# 27.O3, part F: all segments of length `1/N` at once

`seg_ae`: almost surely every segment `[j/N, (j+1)/N]` of the line is good and is reversed as in 33.M3. `seq_ident`: the sequence of all
backward records has the law of the sequence of all forward records (27.F3: the segments are independent).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev MoT.S33M3 MoT.Zip MoT.Sec27

section Words
variable {𝓓 : Type*} [MeasurableSpace 𝓓]

/-- The path and the marks after the passage of `j/N`. -/
abbrev yp (z : ℝ≥0 → ℝ) (N j : ℕ) : ℝ≥0 → ℝ := sh z (lineTime z ((j : ℝ) / N))
omit [MeasurableSpace 𝓓] in
abbrev dp (z : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (N j : ℕ) : ℝ≥0 → 𝓓 := fun u => D (lineTime z ((j : ℝ) / N) + u)

/-- The forward and the backward record of the segment `[j/N, (j+1)/N]`. -/
def Fs (z : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (N j : ℕ) : Rcd 𝓓 := Fw (yp z N j) (dp z D N j) (1 / N)
def Bs (z : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (N j : ℕ) : Rcd 𝓓 := backRec (yp z N j) (dp z D N j) 0 (1 / N)

/-- What is used of one segment. -/
structure Seg (p : ℝ) (z : ℝ≥0 → ℝ) (D : ℝ≥0 → 𝓓) (N j : ℕ) : Prop where
  good : Pa (yp z N j) (1 / N)
  pc : Pc p (yp z N j)
  gd : Gd p (1 / N) (Bs z D N j)
  mir : Mir (yp z N j) (1 / N) (pth p (Bs z D N j))

end Words

section Main
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K] {D : ℝ≥0 → Ω → 𝓓} {N : ℕ}

theorem seg_all [Nonempty 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (hN : 0 < N) (j : ℕ) :
    (∀ᵐ ω ∂P, Seg p (path X ω) (path D ω) N j ∧ dec (refl p (1 / N) (Fs (path X ω) (path D ω) N j)) = Bs (path X ω) (path D ω) N j) ∧
      IdentDistrib (fun ω => dec (refl p (1 / N) (Fs (path X ω) (path D ω) N j))) (fun ω => Fs (path X ω) (path D ω) N j) P P := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) < 1 / N := by positivity
  have hx : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
  have h1 := good_ae hp (shift_stable hp hX hx) ha
  have H := seg_law hp hX hD hx ha
  obtain ⟨hL, hG, hC⟩ := zero_law K hp hX D hD.2 ha
  have hm : Measurable fun ρ : Rcd 𝓓 => dec (refl p (1 / N) ρ) := measurable_dec.comp measurable_refl
  have hG' : ∀ᵐ ω ∂P, Gd p (1 / N) (dec (refl p (1 / N) (Fs (path X ω) (path D ω) N j))) :=
    H.symm.ae_snd (p := fun ρ => Gd p (1 / N) (dec (refl p (1 / N) ρ))) (hm measurableSet_Gd) hG
  have hC' : ∀ᵐ ω ∂P, Cn p (1 / N) (refl p (1 / N) (Fs (path X ω) (path D ω) N j)) :=
    H.symm.ae_snd (p := fun ρ => Cn p (1 / N) (refl p (1 / N) ρ)) (measurable_refl measurableSet_Cn) hC
  refine ⟨?_, ((H.comp hm).trans hL).trans H.symm⟩
  filter_upwards [h1, hG', hC'] with ω a1 a2 a3
  obtain ⟨b1, b2, b3⟩ := Pa.mir (D := dp (path X ω) (path D ω) N j) a1.1 a1.2 a2 a3
  rw [compPath_eq] at b3
  exact ⟨⟨a1.1, a1.2, b2, b3⟩, b1⟩

theorem seg_ae (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) :
    ∀ᵐ ω ∂P, ∀ N : ℕ, 0 < N → ∀ j, Seg p (path X ω) (path D ω) N j := by
  have : Nonempty 𝓓 := nonempty_of_isProbabilityMeasure (K 0)
  refine ae_all_iff.2 fun N => ?_
  rcases Nat.eq_zero_or_pos N with h | h
  · exact .of_forall fun ω h0 => absurd h0 (by rw [h]; exact lt_irrefl 0)
  · filter_upwards [ae_all_iff.2 fun j => (seg_all hp hX hD h j).1] with ω h1 _ j using (h1 j).1

theorem seg_indep (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (hN : 0 < N) :
    iIndepFun (fun j ω => Fs (path X ω) (path D ω) N j) P := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have ha : (0 : ℝ) < 1 / N := by positivity
  have hg : Measurable fun m : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × 𝓓) × ℝ≥0 => ((m.2.2, m.2.1) : Rcd 𝓓) :=
    (measurable_snd.comp measurable_snd).prodMk (measurable_fst.comp measurable_snd)
  have h1 := (MoT.Pf.S27_F3.f3_pieces_indep hp hX hD (fun n => (n : ℝ) / N) (by simp) fun m n h =>
    div_lt_div_of_pos_right (by exact_mod_cast h) hN').comp (fun _ m => ((m.2.2, m.2.1) : Rcd 𝓓)) fun _ => hg
  refine h1.congr fun j => ?_
  have hx : (0 : ℝ) ≤ (j : ℝ) / N := by positivity
  filter_upwards [good_ae hp hX ha, good_ae hp (shift_stable hp hX hx) ha] with ω a0 a1
  have e : ((j + 1 : ℕ) : ℝ) / N = (j : ℝ) / N + 1 / N := by push_cast; ring
  show ((_, _) : Rcd 𝓓) = _
  rw [e]
  exact sh_piece a0.1 hx a1.1 (path D ω)

/-- **All segments read backwards at once.** -/
theorem seq_ident (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hD : HasMarks K X D P) (hN : 0 < N) :
    IdentDistrib (fun ω j => Bs (path X ω) (path D ω) N j) (fun ω j => Fs (path X ω) (path D ω) N j) P P := by
  have : Nonempty 𝓓 := nonempty_of_isProbabilityMeasure (K 0)
  have hm : Measurable fun ρ : Rcd 𝓓 => dec (refl p (1 / N) ρ) := measurable_dec.comp measurable_refl
  have h := seq_law hm (seg_indep hp hX hD hN) fun j => (seg_all hp hX hD hN j).2
  refine (IdentDistrib.of_ae_eq h.aemeasurable_fst ?_).symm.trans h
  filter_upwards [ae_all_iff.2 fun j => (seg_all hp hX hD hN j).1] with ω h1
  exact funext fun j => (h1 j).2

end Main

end MoT.S27O3
