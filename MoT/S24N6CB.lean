import MoT.S24N6CA
import MoT.Pf.S27_G1
import MoT.Sk24b

/-!
# 24.N6b1, part B: the tag on one path

One sample is fixed, with a clock `ℓ`, a path `z` and a list `r` with the properties `Lists`. If the point at the length `u Y` of the right bank of the prefix up to
the label `s` lies in the interval of the entry `n` (`hit`), then the label, the entry, the position of the tag and the two chains are given by `n` (`val`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.Pf.S27_G1

abbrev Lst : Type := RawChain (Dec hWin 1)

/-- The object of the entry `n`. -/
def entry (r : Lst) (n : ℕ) : Dec hWin 1 := ((r n).map Prod.snd).getD (0, fun _ => default)

/-- The entry `n` is occupied. -/
def occ (r : Lst) (n : ℕ) : Prop := (r n).isSome

/-- The length of the bank `i` of the entry `n`. -/
def len (γ : ℝ) (i : Side) (r : Lst) (n : ℕ) : ℝ≥0∞ := bankTotal γ (entry r n).1 i

/-- The point measure of the entries with label in `(a,b)`, labels counted from `a`. -/
def part (r : Lst) (a b : ℝ) : Measure (ℝ × Dec hWin 1) := pointMeasure (between a b r)

/-- The right length of the entries before the entry `n`, and that up to `n`. -/
def beg (γ : ℝ) (r : Lst) (n : ℕ) : ℝ≥0∞ := below (occ r) (lab r) (len γ .right r) (lab r n)

/-- The total length of the bank `i` up to the label `s`. -/
def tot (γ : ℝ) (i : Side) (r : Lst) (s : ℝ) : ℝ≥0∞ := upto (occ r) (lab r) (len γ i r) s

/-- The tag lies in the entry `n`, and the end `s` of the prefix is no label. -/
def hit (γ : ℝ) (n : ℕ) : Set ((Lst × ℝ≥0) × ℝ) :=
  {x | occ x.1.1 n ∧ lab x.1.1 n < x.1.2 ∧ (∀ m, lab x.1.1 m ≠ x.1.2) ∧
    x.2 * (tot γ .right x.1.1 x.1.2).toReal ∈ seg (occ x.1.1) (lab x.1.1) (len γ .right x.1.1) n}

/-- (Entry, position of the tag), (chain before, chain after), if the tag lies in the entry `n`. -/
def val (γ : ℝ) (n : ℕ) (x : (Lst × ℝ≥0) × ℝ) : (Dec hWin 1 × ℝ) × (Measure (ℝ × Dec hWin 1) × Measure (ℝ × Dec hWin 1)) :=
  ((entry x.1.1 n, quant (bankLen γ (entry x.1.1 n).1 .right) (x.2 * (tot γ .right x.1.1 x.1.2).toReal - (beg γ x.1.1 n).toReal)),
    (part x.1.1 0 (lab x.1.1 n), part x.1.1 (lab x.1.1 n) x.1.2))

theorem fieldAt_forget (r : Lst) (n : ℕ) : fieldAt (forget r) n = (entry r n).1 := by
  unfold fieldAt forget RawChain.map entry
  cases r n <;> rfl

theorem eq_some {r : Lst} {n : ℕ} (h : occ r n) : r n = some (lab r n, entry r n) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.1 h
  simp [lab, entry, hp]

section Path

variable {γ : ℝ} {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} {r : Lst}

theorem lab_inj (L : Lists γ ℓ z r) (n m : ℕ) (hn : occ r n) (hm : occ r m) (h : lab r n = lab r m) : n = m := by
  obtain ⟨h1, h2⟩ := L.label n hn
  have e : ((lab r n).toNNReal : ℝ) = lab r n := Real.coe_toNNReal _ h1.le
  exact (L.each _ h2).unique ⟨hn, e.symm⟩ ⟨hm, by rw [e, h]⟩

/-- The two coordinates at the time of the label `s` are the totals. -/
theorem total_eq (L : Lists γ ℓ z r) (s : ℝ≥0) (i : Side) :
    0 ≤ -Sfc.coord i (z (invR ℓ s)) ∧ tot γ i r s = ENNReal.ofReal (-Sfc.coord i (z (invR ℓ s))) := by
  obtain ⟨h1, h2⟩ := L.total s i
  refine ⟨by linarith, h2.symm ▸ tsum_congr fun n => ?_⟩
  rw [fieldAt_forget]
  exact if_congr Iff.rfl rfl rfl

theorem tot_toReal (L : Lists γ ℓ z r) (s : ℝ≥0) (i : Side) : (tot γ i r s).toReal = -Sfc.coord i (z (invR ℓ s)) := by
  rw [(total_eq L s i).2, ENNReal.toReal_ofReal (total_eq L s i).1]

theorem tot_ne_top (L : Lists γ ℓ z r) (s : ℝ≥0) (i : Side) : tot γ i r s ≠ ⊤ := by
  rw [(total_eq L s i).2]; exact ENNReal.ofReal_ne_top

theorem len_ne_top (L : Lists γ ℓ z r) {n : ℕ} (hn : occ r n) (i : Side) : len γ i r n ≠ ⊤ := by
  rw [len, L.bank n _ _ (eq_some hn) i]; exact ENNReal.ofReal_ne_top

/-- What one knows if the tag is in the interval of `n`. -/
structure Tagged (γ : ℝ) (ℓ : ℝ≥0 → ℝ≥0) (z : ℝ≥0 → ℝ × ℝ) (r : Lst) (n : ℕ) (y : ℝ) (a : ℝ≥0) : Prop where
  lab : (a : ℝ) = lab r n
  gap : a ∈ gapLabels ℓ
  first : sInf {s | y ≤ -(z (invR ℓ s)).2} = a
  start : -(z (invL ℓ a)).2 = (beg γ r n).toReal
  stop : -(z (invR ℓ a)).2 = (beg γ r n).toReal + (len γ .right r n).toReal
  lt : -(z (invL ℓ a)).2 < y ∧ y < -(z (invR ℓ a)).2

theorem tagged (L : Lists γ ℓ z r) {n : ℕ} (hn : occ r n) {y : ℝ} (hy : y ∈ seg (occ r) (lab r) (len γ .right r) n) :
    Tagged γ ℓ z r n y (lab r n).toNNReal := by
  obtain ⟨h0, h1⟩ := L.label n hn
  set a : ℝ≥0 := (lab r n).toNNReal with ha
  have ea : (a : ℝ) = lab r n := Real.coe_toNNReal _ h0.le
  have hc : ∀ p : ℝ × ℝ, Sfc.coord .right p = p.2 := fun p => rfl
  have t1 := tot_toReal L a .right
  have t2 := tot_ne_top L a .right
  rw [hc] at t1
  have e1 : tot γ .right r a = beg γ r n + len γ .right r n := by rw [ea]; exact upto_eq (lab_inj L) hn
  have hb : beg γ r n ≠ ⊤ := ne_top_of_le_ne_top t2 (e1 ▸ le_self_add)
  have hl := len_ne_top L hn .right
  have hf : -(z (invR ℓ a)).2 = (beg γ r n).toReal + (len γ .right r n).toReal := by
    rw [← t1, e1, ENNReal.toReal_add hb hl]
  have hy2 : y < -(z (invR ℓ a)).2 := by rw [← t1, ea]; exact hy.2
  have hy1 : (beg γ r n).toReal < y := hy.1
  have hpos : 0 < (len γ .right r n).toReal := by rw [hf] at hy2; linarith
  have hg : -(z (invL ℓ a)).2 = (beg γ r n).toReal := by
    have h2 := L.bank n _ _ (eq_some hn) .right
    have h3 : (len γ .right r n).toReal = (z (invL ℓ a)).2 - (z (invR ℓ a)).2 := by
      have h4 : len γ .right r n = ENNReal.ofReal ((z (invL ℓ a)).2 - (z (invR ℓ a)).2) := h2
      rw [h4] at hpos ⊢
      exact ENNReal.toReal_ofReal (ENNReal.ofReal_pos.1 (ENNReal.toReal_pos_iff.1 hpos).1).le
    linarith
  refine ⟨ea, h1, ?_, hg, hf, hg ▸ hy1, hy2⟩
  have e2 : {s | y ≤ -(z (invR ℓ s)).2} = Ici a := by
    ext s
    have t3 := tot_toReal L s .right
    rw [hc] at t3
    simp only [mem_ofPred_eq, mem_Ici, ← t3]
    constructor
    · intro h
      by_contra hs
      have hs' : (s : ℝ) < lab r n := by rw [← ea]; exact_mod_cast not_le.1 hs
      exact absurd (h.trans (ENNReal.toReal_mono hb (upto_le_below hs'))) (not_le.2 hy1)
    · intro h
      refine hy2.le.trans ?_
      rw [← t1]
      exact ENNReal.toReal_mono (tot_ne_top L s .right) (upto_mono (by exact_mod_cast h))
  rw [e2, csInf_Ici]

end Path

/-! ## The data of the tag -/

variable {Ω : Type} {γ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {r : Ω → Lst}

/-- (Tagged entry, position of the tag), (chain before, chain after). -/
def data (γ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (r : Ω → Lst) (q : (Ω × ℝ≥0) × ℝ) :
    (Dec hWin 1 × ℝ) × (Measure (ℝ × Dec hWin 1) × Measure (ℝ × Dec hWin 1)) :=
  ((tagEntry ℓ Z r q, tagPos γ ℓ Z r q), (chainPre ℓ Z r q, chainPost ℓ Z r q))

theorem tagLab_eq {ω : Ω} {T s : ℝ≥0} {u : ℝ} (L : Lists γ (path ℓ ω) (path Z ω) (r ω)) (hT : T = invR (path ℓ ω) s) {n : ℕ}
    (h : ((r ω, s), u) ∈ hit γ n) :
    tagLab ℓ Z ((ω, T), u) = (lab (r ω) n).toNNReal ∧
      Tagged γ (path ℓ ω) (path Z ω) (r ω) n (u * bankY Z (ω, T)) (lab (r ω) n).toNNReal := by
  have e : (tot γ .right (r ω) s).toReal = bankY Z (ω, T) := by rw [hT]; exact tot_toReal L s .right
  have h1 := tagged L h.1 (show u * bankY Z (ω, T) ∈ _ from e ▸ h.2.2.2)
  exact ⟨h1.first, h1⟩

/-- **The data of the tag**, if it lies in the entry `n`. -/
theorem data_eq {F : Set ℝ≥0} {ω : Ω} {T s : ℝ≥0} {u : ℝ} (hc : IsClock F (path ℓ ω)) (L : Lists γ (path ℓ ω) (path Z ω) (r ω))
    (hT : T = invR (path ℓ ω) s) {n : ℕ} (h : ((r ω, s), u) ∈ hit γ n) :
    data γ ℓ Z r ((ω, T), u) = val γ n ((r ω, s), u) := by
  obtain ⟨h1, H⟩ := tagLab_eq L hT h
  have e : (tot γ .right (r ω) s).toReal = bankY Z (ω, T) := by rw [hT]; exact tot_toReal L s .right
  have hs : ℓ T ω = s := by rw [hT]; exact clock_invR hc s
  have he : tagEntry ℓ Z r ((ω, T), u) = entry (r ω) n := by
    have h2 : entryAt (r ω) (tagLab ℓ Z ((ω, T), u)) = n := by
      unfold entryAt
      have h3 : {m | (r ω m).isSome ∧ lab (r ω) m = tagLab ℓ Z ((ω, T), u)} = {n} := by
        ext m
        simp only [mem_ofPred_eq, mem_singleton_iff, h1, H.lab]
        refine ⟨fun h4 => lab_inj L m n h4.1 h.1 h4.2, ?_⟩
        rintro rfl; exact ⟨h.1, rfl⟩
      rw [h3, csInf_singleton]
    simp only [tagEntry, h2]; rfl
  have ho : bankY Z (ω, tagOpen ℓ Z ((ω, T), u)) = (beg γ (r ω) n).toReal := by
    simp only [tagOpen, h1]; exact H.start
  refine Prod.ext (Prod.ext he ?_) (Prod.ext ?_ ?_)
  · simp only [data, val, tagPos, he, ho, e, quant]
  · simp only [data, val, chainPre, part, h1, H.lab]
  · simp only [data, val, chainPost, part, h1, H.lab, hs]

/-- **The tag lies inside a single bead**, which is closed before the end. -/
theorem inside_of_hit {F : Set ℝ≥0} {ω : Ω} {T s : ℝ≥0} {u : ℝ} (hc : IsClock F (path ℓ ω)) (L : Lists γ (path ℓ ω) (path Z ω) (r ω))
    (hT : T = invR (path ℓ ω) s) {n : ℕ} (h : ((r ω, s), u) ∈ hit γ n) :
    tagLab ℓ Z ((ω, T), u) ∈ gapLabels (path ℓ ω) ∧ tagClose ℓ Z ((ω, T), u) ≤ T ∧
      bankY Z (ω, tagOpen ℓ Z ((ω, T), u)) < u * bankY Z (ω, T) ∧ u * bankY Z (ω, T) < bankY Z (ω, tagClose ℓ Z ((ω, T), u)) := by
  obtain ⟨h1, H⟩ := tagLab_eq L hT h
  have h2 : (lab (r ω) n).toNNReal ≤ s := by
    rw [← NNReal.coe_le_coe, H.lab]; exact h.2.1.le
  refine ⟨h1 ▸ H.gap, ?_, ?_, ?_⟩
  · simp only [tagClose, h1]; rw [hT]; exact invR_mono hc h2
  · simp only [tagOpen, h1]; exact H.lt.1
  · simp only [tagClose, h1]; exact H.lt.2

/-- The right length of a chain. -/
def rightLen (γ : ℝ) (m : Measure (ℝ × Dec hWin 1)) : ℝ≥0∞ := ∫⁻ p, bankTotal γ p.2.1 .right ∂m

end MoT.S24N6C
