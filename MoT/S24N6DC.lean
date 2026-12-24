import MoT.Sk24b
import MoT.S04C1E
import MoT.S32LMC

/-!
# 24.N6b2, part C: one prefix cut at the tagged bead

* `split`: a sum over the entries up to `s` is the tagged entry, the entries before it and the entries after it.
* `tag_split`: for the area and the lengths of both banks: total minus tagged bead is the integral `rest` against the two remaining chains.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6D

open MoT.Lev MoT.Sk24
open MoT.S32LM (invR_mem)
open MoT.S32L6C (clock_inv)

/-! ## The sum over the entries, cut at one entry -/

theorem lintegral_point {X : Type} [MeasurableSpace X] (r : ℕ → Option X) {g : X → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂pointMeasure r = ∑' n, (r n).elim 0 g := by
  rw [pointMeasure, lintegral_sum_measure]
  refine tsum_congr fun n => ?_
  cases r n with
  | none => simp
  | some p => simp [lintegral_dirac' _ hg]

variable {D : Type} [MeasurableSpace D]

/-- The value of an entry, zero if there is none. -/
def val (g : D → ℝ≥0∞) (r : RawChain D) (n : ℕ) : ℝ≥0∞ := (r n).elim 0 fun p => g p.2

/-- The integral of `g` against the two remaining chains. -/
def rest (g : D → ℝ≥0∞) (c : Measure (ℝ × D) × Measure (ℝ × D)) : ℝ≥0∞ := ∫⁻ p, g p.2 ∂c.1 + ∫⁻ p, g p.2 ∂c.2

theorem measurable_rest {g : D → ℝ≥0∞} (hg : Measurable g) : Measurable (rest g) :=
  ((Measure.measurable_lintegral (hg.comp measurable_snd)).comp measurable_fst).add
    ((Measure.measurable_lintegral (hg.comp measurable_snd)).comp measurable_snd)

theorem split {r : RawChain D} {g : D → ℝ≥0∞} (hg : Measurable g) {L s : ℝ} (hLs : L < s) (hs : ∀ n, (r n).isSome → lab r n ≠ s)
    (h0 : ∀ n, (r n).isSome → 0 < lab r n) {n₀ : ℕ} (hn : (r n₀).isSome ∧ lab r n₀ = L) (hu : ∀ n, (r n).isSome ∧ lab r n = L → n = n₀) :
    ∑' n, (if (r n).isSome ∧ lab r n ≤ s then val g r n else 0) =
      val g r n₀ + rest g (pointMeasure (between 0 L r), pointMeasure (between L s r)) := by
  have hg' : Measurable fun p : ℝ × D => g p.2 := hg.comp measurable_snd
  rw [rest, lintegral_point _ hg', lintegral_point _ hg', ← ENNReal.tsum_add, ← tsum_ite_eq n₀ (fun _ => val g r n₀), ← ENNReal.tsum_add]
  refine tsum_congr fun n => ?_
  cases hr : r n with
  | none =>
    have : n ≠ n₀ := fun h => by rw [← h, hr] at hn; simp at hn
    simp [between, hr, this]
  | some p =>
    have hl : lab r n = p.1 := by simp [lab, hr]
    have a1 := h0 n (by simp [hr])
    have a2 := hs n (by simp [hr])
    have hv : val g r n = g p.2 := by simp [val, hr]
    rw [hl] at a1 a2 ⊢
    rcases lt_trichotomy p.1 L with h | h | h
    · have hne : n ≠ n₀ := fun e => by rw [← e, hl] at hn; exact h.ne hn.2
      simp [between, hr, hne, hv, a1, h, (h.trans hLs).le, h.not_gt]
    · have he : n = n₀ := hu n ⟨by simp [hr], by rw [hl, h]⟩
      subst he
      simp [between, hr, hv, h, hLs.le]
    · have hne : n ≠ n₀ := fun e => by rw [← e, hl] at hn; exact h.ne' hn.2
      by_cases h2 : p.1 < s
      · simp [between, hr, hne, hv, h, h2, h2.le, h.not_gt]
      · have h3 : ¬ p.1 ≤ s := fun h' => h2 (lt_of_le_of_ne h' a2)
        simp [between, hr, hne, h2, h3, h.not_gt]

/-! ## The tagged bead -/

section Tag

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {γ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {r : Ω → RawChain (Dec hWin 1)}

/-- The area of an entry. -/
def areaVal (γ : ℝ) (p : Dec hWin 1) : ℝ≥0∞ := qArea γ p.1 univ
/-- The length of a bank of an entry. -/
def bankVal (γ : ℝ) (i : Side) (p : Dec hWin 1) : ℝ≥0∞ := bankTotal γ p.1 i

theorem measurable_areaVal : Measurable (areaVal γ) := (S04C1.measurable_area γ).comp measurable_fst
theorem measurable_bankVal (i : Side) : Measurable (bankVal γ i) := (S04C1.measurable_bank γ i).comp measurable_fst

theorem real_split {t b : ℝ} {w : ℝ≥0∞} (ht : 0 ≤ t) (hb : 0 ≤ b) (h : ENNReal.ofReal t = ENNReal.ofReal b + w) : t - b = w.toReal := by
  have hw : w ≠ ⊤ := fun e => by rw [e, add_top] at h; exact ENNReal.ofReal_ne_top h
  have := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hw, ENNReal.toReal_ofReal ht, ENNReal.toReal_ofReal hb] at this
  linarith

omit mΩ in
/-- One prefix, cut at the tagged bead. -/
theorem tag_split {q : (Ω × ℝ≥0) × ℝ} (hc : IsClock (simMin (path Z q.1.1)) (path ℓ q.1.1)) (hL : Lists γ (path ℓ q.1.1) (path Z q.1.1) (r q.1.1))
    (hT : invR (path ℓ q.1.1) (ℓ q.1.2 q.1.1) = q.1.2 ∧ ℓ q.1.2 q.1.1 ∉ gapLabels (path ℓ q.1.1))
    (hin : tagLab ℓ Z q ∈ gapLabels (path ℓ q.1.1) ∧ tagClose ℓ Z q ≤ q.1.2) :
    (0 ≤ tagY ℓ Z q ∧ (bankVal γ .right (tagEntry ℓ Z r q)).toReal = tagY ℓ Z q) ∧
    (q.1.2 : ℝ) - ((tagClose ℓ Z q : ℝ) - tagOpen ℓ Z q) = (rest (areaVal γ) (chainPre ℓ Z r q, chainPost ℓ Z r q)).toReal ∧
    bankX Z q.1 - tagX ℓ Z q = (rest (bankVal γ .left) (chainPre ℓ Z r q, chainPost ℓ Z r q)).toReal ∧
    bankY Z q.1 - tagY ℓ Z q = (rest (bankVal γ .right) (chainPre ℓ Z r q, chainPost ℓ Z r q)).toReal := by
  set z := path Z q.1.1 with hz
  set l := path ℓ q.1.1 with hl
  set L := tagLab ℓ Z q with hLdef
  set s := ℓ q.1.2 q.1.1 with hs
  set R := r q.1.1 with hR
  have hLs : L < s := by
    have h1 : l (invR l L) ≤ l q.1.2 := hc.mono hin.2
    rw [clock_inv hc] at h1
    exact lt_of_le_of_ne h1 fun e => hT.2 (e ▸ hin.1)
  obtain ⟨n₀, hn, hu⟩ := hL.each L hin.1
  have hen : entryAt R L = n₀ := by
    have : {n | (R n).isSome ∧ lab R n = (L : ℝ)} = {n₀} := by
      ext n; exact ⟨fun h => hu n h, fun h => by rw [mem_singleton_iff.1 h]; exact hn⟩
    rw [entryAt, this, csInf_singleton]
  obtain ⟨⟨t, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn.1
  have ht : t = (L : ℝ) := by rw [← hn.2]; simp [lab, hp]
  subst ht
  have hE : tagEntry ℓ Z r q = p := by
    show ((R (entryAt R L)).map Prod.snd).getD _ = p
    rw [hen, hp]; rfl
  have hv : ∀ g : Dec hWin 1 → ℝ≥0∞, val g R n₀ = g p := fun g => by simp [val, hp]
  -- the coordinates decrease from the opening to the closing time
  have hcl : invR l L ∈ simMin z := invR_mem hc L
  have hle : invL l L ≤ invR l L := le_of_lt hin.1
  have hdrop := hcl _ hle
  have hTc := hT.1
  have hlabs : ∀ n, (R n).isSome → lab R n ≠ (s : ℝ) := fun n h e => by
    have := (hL.label n h).2
    rw [e, Real.toNNReal_coe] at this
    exact hT.2 this
  have hsum : ∀ {g : Dec hWin 1 → ℝ≥0∞}, Measurable g → ∑' n, (if (R n).isSome ∧ lab R n ≤ (s : ℝ) then val g R n else 0) =
      g p + rest g (chainPre ℓ Z r q, chainPost ℓ Z r q) := fun {g} hg => by
    rw [← hv g]
    exact split hg (NNReal.coe_lt_coe.2 hLs) hlabs (fun n h => (hL.label n h).1) hn hu
  have hfield : ∀ (G : HField → ℝ≥0∞), (∑' n, if (R n).isSome ∧ lab R n ≤ (s : ℝ) then G (fieldAt (forget R) n) else 0) =
      ∑' n, if (R n).isSome ∧ lab R n ≤ (s : ℝ) then val (fun p => G p.1) R n else 0 := fun G => by
    refine tsum_congr fun n => ?_
    cases hr : R n with
    | none => simp
    | some p => simp [val, fieldAt, forget, RawChain.map, hr]
  have hbank : ∀ i, bankVal γ i p = ENNReal.ofReal (Sfc.coord i (z (invL l L)) - Sfc.coord i (z (invR l L))) := fun i => by
    have := hL.bank n₀ _ p hp i
    rwa [Real.toNNReal_coe] at this
  have htot : ∀ i, 0 ≤ -Sfc.coord i (z q.1.2) ∧ ENNReal.ofReal (-Sfc.coord i (z q.1.2)) =
      bankVal γ i p + rest (bankVal γ i) (chainPre ℓ Z r q, chainPost ℓ Z r q) := fun i => by
    have h1 := hL.total s i
    rw [hTc, hfield fun h => bankTotal γ h i] at h1
    exact ⟨neg_nonneg.2 h1.1, h1.2.trans (hsum (measurable_bankVal i))⟩
  have hY : 0 ≤ tagY ℓ Z q := sub_nonneg.2 hdrop.2
  have hX : 0 ≤ tagX ℓ Z q := sub_nonneg.2 hdrop.1
  refine ⟨⟨hY, ?_⟩, ?_, ?_, ?_⟩
  · rw [hE, hbank]
    exact ENNReal.toReal_ofReal hY
  · have h1 := hL.time s
    rw [hTc, hfield fun h => qArea γ h univ, hsum (g := fun p : Dec hWin 1 => qArea γ p.1 univ) measurable_areaVal] at h1
    have h2 := hL.area n₀ _ p hp
    rw [Real.toNNReal_coe] at h2
    have h3 : (0 : ℝ) ≤ (invR l L : ℝ) - invL l L := sub_nonneg.2 (NNReal.coe_le_coe.2 hle)
    refine real_split q.1.2.2 h3 ?_
    have h4 : ENNReal.ofReal ((invR l L : ℝ) - invL l L) = (invR l L - invL l L : ℝ≥0) := by
      rw [← NNReal.coe_sub hle, ENNReal.ofReal_coe_nnreal]
    rw [ENNReal.ofReal_coe_nnreal, h1, h2]
    exact congrArg (· + rest (areaVal γ) (chainPre ℓ Z r q, chainPost ℓ Z r q)) h4.symm
  · exact real_split (htot .left).1 hX ((htot .left).2.trans (by rw [hbank]; rfl))
  · exact real_split (htot .right).1 hY ((htot .right).2.trans (by rw [hbank]; rfl))

end Tag

end MoT.S24N6D
