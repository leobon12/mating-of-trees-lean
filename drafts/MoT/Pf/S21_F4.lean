import MoT.SfcInverse
import MoT.Pf.S21_F0
import MoT.Sec21O3
import MoT.Pf.S21_F3x
import MoT.Pf.S21_H4Def
import MoT.Pf.S21_O3
import MoT.Pf.S19_N7
import MoT.Pf.S18_main

/-!
# 21.F4: equal images are finite chains of links, and fibres are finite

`paper/proof.tex`, the theorem on the time fibres, first two sentences; `docs/reading/sections-21-22.md`, node F4.

A reduction. `fibre_links` is the argument for one sample, with every input a named hypothesis. `n21_F4` rests on
`MoT.Sfc.n21_F3` (`S21_F3x`), on the open statement `MoT.Sfc.n21_O3` (`Sec21O3`) and on the anchors `MoT.Sfc.lemma18_1`,
`MoT.Sfc.thm19_3` and `MoT.Sfc.thm20_1`. The classes of the scalar relations are 21.F0 (`S21_F0`).

The cuts are rational quantum times. A time over a point visited twice is a limit of times over it whose class has two
elements (21.F3 applied to the partition by two nearby rationals), and there are finitely many of these. Then rational
cuts between all visits give one visit to each cell, and 21.F3 says that the visits are connected by links.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Pf.S21_H4

namespace MoT.Pf.S21_F4

/-! ### Cells of a finite partition of time -/

/-- Every time is in a cell. -/
theorem exists_cellTimes {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (s : ℝ) : ∃ j, s ∈ cellTimes t j := by
  by_cases h : ∃ i, s ≤ t i
  · have hne : (Finset.univ.filter fun i => s ≤ t i).Nonempty := by
      obtain ⟨i, hi⟩ := h
      exact ⟨i, by simpa using hi⟩
    set i₀ := (Finset.univ.filter fun i => s ≤ t i).min' hne with hi₀
    have h₀ : s ≤ t i₀ := by
      simpa using (Finset.univ.filter fun i => s ≤ t i).min'_mem hne
    refine ⟨i₀.castSucc, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
    · rw [Fin.castSucc_lt_castSucc_iff] at hi
      by_contra hc
      have : i₀ ≤ i := Finset.min'_le _ _ (by simpa using (not_le.1 hc).le)
      exact absurd hi (not_lt.2 this)
    · exact h₀.trans (ht.monotone (Fin.castSucc_le_castSucc_iff.1 hi))
  · push Not at h
    exact ⟨Fin.last m, fun i => ⟨fun _ => (h i).le, fun hi =>
      absurd hi (not_le.2 (Fin.castSucc_lt_last i))⟩⟩

/-- A time which is not a cut time is in one cell only. -/
theorem cellTimes_unique {m : ℕ} {t : Fin m → ℝ} {v : ℝ} (hv : ∀ i, v ≠ t i) {j j' : Fin (m + 1)}
    (h : v ∈ cellTimes t j) (h' : v ∈ cellTimes t j') : j = j' := by
  have key : ∀ {a b : Fin (m + 1)}, v ∈ cellTimes t a → v ∈ cellTimes t b → ¬a < b := by
    intro a b ha hb hab
    have hlast : a ≠ Fin.last m := (hab.trans_le (Fin.le_last b)).ne
    have hi : (a.castPred hlast).castSucc = a := Fin.castSucc_castPred a hlast
    exact hv (a.castPred hlast) (le_antisymm ((ha _).2 hi.ge) ((hb _).1 (hi.trans_lt hab)))
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-! ### Chains of links -/

theorem linkRel_refl (z : C(ℝ, ℝ × ℝ)) (s : ℝ) : (s, s) ∈ linkRel z univ :=
  mem_iUnion.2 ⟨0, mem_univ _, rfl⟩

theorem linkRel_snoc {z : C(ℝ, ℝ × ℝ)} {s t u : ℝ} (h : (s, t) ∈ linkRel z univ) (hl : (t, u) ∈ link z univ) :
    (s, u) ∈ linkRel z univ := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  exact mem_iUnion.2 ⟨n + 1, Or.inr ⟨t, hn, hl⟩⟩

theorem eq_of_linkRel {z : C(ℝ, ℝ × ℝ)} {η : ℝ → ℂ}
    (hglue : ∀ i s t, (s, t) ∈ treeRel (fun r => coord i (z r)) → η s = η t)
    {s t : ℝ} (h : (s, t) ∈ linkRel z univ) : η s = η t := by
  obtain ⟨n, hn⟩ := mem_iUnion.1 h
  induction n generalizing t with
  | zero => exact congrArg η hn.2
  | succ n ih =>
    rcases hn with hn | ⟨u, hsu, -, -, i, hi⟩
    · exact ih (mem_iUnion.2 ⟨n, hn⟩) hn
    · exact (ih (mem_iUnion.2 ⟨n, hsu⟩) hsu).trans (hglue i u t hi)

/-! ### The argument for one sample -/

/-- The classes of colour `i` with two times over `p`. -/
def vertices (c : Contour) (z : C(ℝ, ℝ × ℝ)) (i : Side) (p : ℂ) : Set (Set ℝ) :=
  {C | C.Nontrivial ∧ (∃ u, C = {v | (u, v) ∈ treeRel (fun r => coord i (z r))}) ∧ ∃ u ∈ C, c.η u = p}

/-- The times over `p` in the classes of colour `i` with two times over `p` are at most `3 N`. -/
theorem vertices_bound {c : Contour} {z : C(ℝ, ℝ × ℝ)} {i : Side} {p : ℂ} {N : ℕ}
    (hclass : ∀ t : ℝ, {s : ℝ | (t, s) ∈ treeRel (fun r => coord i (z r))}.encard ≤ 3)
    (hN : (vertices c z i p).encard ≤ (N : ℕ∞)) :
    (⋃ C ∈ vertices c z i p, C).Finite ∧ (⋃ C ∈ vertices c z i p, C).ncard ≤ 3 * N := by
  have hfin : (vertices c z i p).Finite := finite_of_encard_le_coe hN
  have h3 : ∀ C ∈ vertices c z i p, C.Finite ∧ C.ncard ≤ 3 := by
    rintro C ⟨-, ⟨u, rfl⟩, -⟩
    have hf := finite_of_encard_le_coe (k := 3) (hclass u)
    refine ⟨hf, ?_⟩
    have := hclass u
    rw [← hf.cast_ncard_eq] at this
    exact_mod_cast this
  refine ⟨hfin.biUnion fun C hC => (h3 C hC).1, ?_⟩
  have hcard : hfin.toFinset.card ≤ N := by
    rw [← ncard_eq_toFinset_card _ hfin]
    rw [← hfin.cast_ncard_eq] at hN
    exact_mod_cast hN
  have hU : (⋃ C ∈ vertices c z i p, C) = ⋃ C ∈ hfin.toFinset, C := by simp
  rw [hU]
  calc (⋃ C ∈ hfin.toFinset, C).ncard ≤ ∑ C ∈ hfin.toFinset, C.ncard := Finset.set_ncard_biUnion_le _ _
    _ ≤ ∑ _C ∈ hfin.toFinset, 3 := Finset.sum_le_sum fun C hC => (h3 C (hfin.mem_toFinset.1 hC)).2
    _ ≤ 3 * N := by
      rw [Finset.sum_const, smul_eq_mul, mul_comm]
      exact Nat.mul_le_mul_left 3 hcard

/-- **21.F4 for one sample.** `hsingle`: rational times are visited once; `hclass`: 21.F0; `hO3`: 21.O3; `hglue`:
Theorem 20.1; `hF3`: 21.F3 at rational cuts. -/
theorem fibre_links (c : Contour) (z : C(ℝ, ℝ × ℝ)) (N : ℕ) (hN : 1 ≤ N)
    (hsingle : ∀ q : ℚ, c.η ⁻¹' {c.η q} = {(q : ℝ)})
    (hclass : ∀ (i : Side) (t : ℝ), {s : ℝ | (t, s) ∈ treeRel (fun r => coord i (z r))}.encard ≤ 3)
    (hO3 : ∀ (i : Side) (p : ℂ), (vertices c z i p).encard ≤ (N : ℕ∞))
    (hglue : ∀ i s t, (s, t) ∈ treeRel (fun r => coord i (z r)) → c.η s = c.η t)
    (hF3 : ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t → (∀ j, t j ∈ range ((↑) : ℚ → ℝ)) →
      ∀ p : ℂ, (∀ j, p ≠ c.η (t j)) → ∀ G : Set (Fin (m + 1)),
        (∃ a ∈ G, p ∈ cell c t a) → (∃ b ∉ G, p ∈ cell c t b) →
        ∃ a ∈ G, ∃ b ∉ G, ∃ u ∈ cellTimes t a, ∃ v ∈ cellTimes t b,
          (∃ i : Side, (u, v) ∈ treeRel (fun r => coord i (z r))) ∧ c.η u = p ∧ c.η v = p) :
    (∀ s t : ℝ, c.η s = c.η t ↔ (s, t) ∈ linkRel z univ) ∧
      ∀ p : ℂ, (c.η ⁻¹' {p}).encard ≤ ((6 * N : ℕ) : ℕ∞) := by
  -- A point visited twice is the image of no rational time.
  have hnot : ∀ p : ℂ, ∀ v w : ℝ, v ≠ w → c.η v = p → c.η w = p → ∀ q : ℚ, p ≠ c.η q := by
    intro p v w hvw hv hw q hq
    have h1 : v ∈ c.η ⁻¹' {c.η q} := by simp [hv, ← hq]
    have h2 : w ∈ c.η ⁻¹' {c.η q} := by simp [hw, ← hq]
    rw [hsingle q] at h1 h2
    exact hvw (h1.trans h2.symm)
  -- The fibre over a point visited twice is finite, with the stated bound.
  have hfib : ∀ p : ℂ, ∀ v w : ℝ, v ≠ w → c.η v = p → c.η w = p →
      (c.η ⁻¹' {p}).Finite ∧ (c.η ⁻¹' {p}).ncard ≤ 6 * N := by
    intro p v₀ w₀ hvw₀ hv₀ hw₀
    have hrat := hnot p v₀ w₀ hvw₀ hv₀ hw₀
    set D : Set ℝ := (⋃ C ∈ vertices c z .left p, C) ∪ ⋃ C ∈ vertices c z .right p, C with hD
    have hL := vertices_bound (hclass .left) (hO3 .left p)
    have hR := vertices_bound (hclass .right) (hO3 .right p)
    have hDfin : D.Finite := hL.1.union hR.1
    have hDcard : D.ncard ≤ 6 * N := (ncard_union_le _ _).trans (by have := hL.2; have := hR.2; omega)
    have hsub : c.η ⁻¹' {p} ⊆ D := by
      intro v hv
      rw [mem_preimage, mem_singleton_iff] at hv
      obtain ⟨w, hwv, hw⟩ : ∃ w, w ≠ v ∧ c.η w = p := by
        by_cases h : v = v₀
        · exact ⟨w₀, h ▸ hvw₀.symm, hw₀⟩
        · exact ⟨v₀, Ne.symm h, hv₀⟩
      rw [← hDfin.isClosed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      set δ := min ε |w - v| with hδ
      have hδ0 : 0 < δ := lt_min hε (abs_pos.2 (sub_ne_zero.2 hwv))
      obtain ⟨q₁, hq₁, hq₁'⟩ := exists_rat_btwn (show v - δ < v by linarith)
      obtain ⟨q₂, hq₂, hq₂'⟩ := exists_rat_btwn (show v < v + δ by linarith)
      set t : Fin 2 → ℝ := ![(q₁ : ℝ), (q₂ : ℝ)] with ht
      have htm : StrictMono t := by
        refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
        fin_cases i
        simpa [ht] using hq₁'.trans hq₂
      have htr : ∀ j, t j ∈ range ((↑) : ℚ → ℝ) := by
        intro j
        fin_cases j
        · exact ⟨q₁, by simp [ht]⟩
        · exact ⟨q₂, by simp [ht]⟩
      have htp : ∀ j, p ≠ c.η (t j) := fun j => by
        obtain ⟨q, hq⟩ := htr j
        exact hq ▸ hrat q
      have hmid : ∀ u : ℝ, u ∈ cellTimes t 1 ↔ u ∈ Icc (q₁ : ℝ) q₂ := by
        intro u
        refine ⟨fun h => ⟨?_, ?_⟩, fun h i => ?_⟩
        · simpa [ht] using (h 0).1 (by decide)
        · simpa [ht] using (h 1).2 (by decide)
        · fin_cases i
          · exact ⟨fun _ => by simpa [ht] using h.1, fun h' => absurd h' (by decide)⟩
          · exact ⟨fun h' => absurd h' (by decide), fun _ => by simpa [ht] using h.2⟩
      have hvm : v ∈ cellTimes t 1 := (hmid v).2 ⟨hq₁'.le, hq₂.le⟩
      obtain ⟨j, hj⟩ := exists_cellTimes htm w
      have hj1 : j ≠ 1 := by
        rintro rfl
        have hw' := (hmid w).1 hj
        have : |w - v| < δ := abs_lt.2 ⟨by linarith [hw'.1], by linarith [hw'.2]⟩
        exact absurd (this.trans_le (min_le_right _ _)) (lt_irrefl _)
      obtain ⟨a, ha, b, hb, u, hu, u', hu', ⟨i, hi⟩, hup, hu'p⟩ :=
        hF3 2 t htm htr p htp {1} ⟨1, rfl, v, hvm, hv⟩ ⟨j, hj1, w, hj, hw⟩
      rw [mem_singleton_iff] at ha
      subst ha
      have hne : u ≠ u' := by
        rintro rfl
        have huc : ∀ l, u ≠ t l := fun l h => htp l (h ▸ hup.symm)
        exact hb (cellTimes_unique huc hu' hu)
      have huD : u ∈ D := by
        have huu : u ∈ {v | (u, v) ∈ treeRel (fun r => coord i (z r))} := treeRel_refl (fun r => coord i (z r)) u
        have hC : {x | (u, x) ∈ treeRel (fun r => coord i (z r))} ∈ vertices c z i p :=
          ⟨⟨u, huu, u', hi, hne⟩, ⟨u, rfl⟩, u, huu, hup⟩
        have : u ∈ ⋃ C ∈ vertices c z i p, C := mem_biUnion hC huu
        cases i
        · exact Or.inl this
        · exact Or.inr this
      refine ⟨u, huD, ?_⟩
      have hu1 := (hmid u).1 hu
      have : |v - u| < δ := abs_lt.2 ⟨by linarith [hu1.2], by linarith [hu1.1]⟩
      rw [Real.dist_eq]
      exact this.trans_le (min_le_left _ _)
    exact ⟨hDfin.subset hsub, (ncard_le_ncard hsub hDfin).trans hDcard⟩
  refine ⟨fun s t => ⟨fun hst => ?_, eq_of_linkRel hglue⟩, fun p => ?_⟩
  · by_cases heq : s = t
    · exact heq ▸ linkRel_refl z s
    set p := c.η s with hp
    have htp' : c.η t = p := hst.symm
    have hrat := hnot p s t heq rfl htp'
    have hVfin := (hfib p s t heq rfl htp').1
    set V := hVfin.toFinset with hV
    have hmemV : ∀ v, v ∈ V ↔ c.η v = p := fun v => by simp [hV]
    set Q : Finset ℚ := (V ×ˢ V).image fun a =>
      if h : a.1 < a.2 then (exists_rat_btwn h).choose else 0 with hQ
    set τ : Fin Q.card → ℝ := fun j => (Q.orderEmbOfFin rfl j : ℚ) with hτ
    have hτm : StrictMono τ := fun i j hij => Rat.cast_lt.2 ((Q.orderEmbOfFin rfl).strictMono hij)
    have hτr : ∀ j, τ j ∈ range ((↑) : ℚ → ℝ) := fun j => ⟨_, rfl⟩
    have hτp : ∀ j, p ≠ c.η (τ j) := fun j => hrat _
    have hsep : ∀ v ∈ V, ∀ w ∈ V, ∀ a, v ∈ cellTimes τ a → w ∈ cellTimes τ a → ¬v < w := by
      intro v hv w hw a hva hwa hvw
      have hq := (exists_rat_btwn hvw).choose_spec
      have hqQ : (exists_rat_btwn hvw).choose ∈ Q := by
        rw [hQ, Finset.mem_image]
        exact ⟨(v, w), Finset.mem_product.2 ⟨hv, hw⟩, dite_eq_left hvw⟩
      obtain ⟨j, hj⟩ : ∃ j, Q.orderEmbOfFin rfl j = (exists_rat_btwn hvw).choose := by
        have : (exists_rat_btwn hvw).choose ∈ range (Q.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]; exact hqQ
        exact this
      have hτj : τ j = ((exists_rat_btwn hvw).choose : ℝ) := by rw [hτ]; simp [hj]
      rcases lt_or_ge j.castSucc a with h | h
      · have := (hva j).1 h
        rw [hτj] at this
        exact absurd hq.1 (not_lt.2 this)
      · have := (hwa j).2 h
        rw [hτj] at this
        exact absurd hq.2 (not_lt.2 this)
    have huniq : ∀ v ∈ V, ∀ w ∈ V, ∀ a, v ∈ cellTimes τ a → w ∈ cellTimes τ a → v = w :=
      fun v hv w hw a hva hwa => le_antisymm (not_lt.1 (hsep w hw v hv a hwa hva))
        (not_lt.1 (hsep v hv w hw a hva hwa))
    by_contra hcon
    set G : Set (Fin (Q.card + 1)) := {a | ∃ w, c.η w = p ∧ (s, w) ∈ linkRel z univ ∧ w ∈ cellTimes τ a} with hG
    obtain ⟨a₀, ha₀⟩ := exists_cellTimes hτm s
    obtain ⟨b₀, hb₀⟩ := exists_cellTimes hτm t
    have hb₀G : b₀ ∉ G := by
      rintro ⟨w, hw, hsw, hwb⟩
      exact hcon (huniq w ((hmemV w).2 hw) t ((hmemV t).2 htp') b₀ hwb hb₀ ▸ hsw)
    obtain ⟨a, ha, b, hb, u, hu, v, hv, hi, hup, hvp⟩ :=
      hF3 _ τ hτm hτr p hτp G ⟨a₀, ⟨s, rfl, linkRel_refl z s, ha₀⟩, s, ha₀, rfl⟩ ⟨b₀, hb₀G, t, hb₀, htp'⟩
    obtain ⟨w, hw, hsw, hwa⟩ := ha
    have hwu : w = u := huniq w ((hmemV w).2 hw) u ((hmemV u).2 hup) a hwa hu
    have hsv : (s, v) ∈ linkRel z univ := linkRel_snoc (hwu ▸ hsw) ⟨mem_univ _, mem_univ _, hi⟩
    exact hb ⟨v, hvp, hsv, hv⟩
  · by_cases h : (c.η ⁻¹' {p}).Subsingleton
    · refine (encard_le_one_iff_subsingleton.2 h).trans ?_
      exact_mod_cast show 1 ≤ 6 * N by omega
    obtain ⟨v, hv, w, hw, hvw⟩ := not_subsingleton_iff.1 h
    have := hfib p v w hvw hv hw
    rw [← this.1.cast_ncard_eq]
    exact_mod_cast this.2

/-! ### The theorem -/

/-- **21.F4.** -/
theorem n21_F4 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∃ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) (η x) ∧
      (∀ s t : ℝ, (η x).η s = (η x).η t ↔ (s, t) ∈ linkRel z univ) ∧
      ∀ p : ℂ, ((η x).η ⁻¹' {p}).encard ≤ ((6 * (2 * ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ - 1) : ℕ) : ℕ∞) := by
  intro η
  set N := ⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ with hNdef
  have hN : 1 ≤ N := by
    have h1 : 0 < γ ^ 2 := pow_pos hγ.1 2
    have h2 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    exact Nat.ceil_pos.2 (div_pos h1 (by linarith))
  obtain ⟨σ, r, hσ, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  have hBM := (H P h ξ hC).1
  set T : ℕ → ℝ := fun n => (((Denumerable.eqv ℚ).symm n : ℚ) : ℝ) with hT
  have hTq : ∀ q : ℚ, (q : ℝ) ∈ range T := fun q => ⟨Denumerable.eqv ℚ q, by simp [hT]⟩
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := by
    rw [volume_pi, Measure.pi_of_empty]
    exact ⟨Measure.dirac_ne_zero⟩
  filter_upwards [hBM.cont, MoT.Pf.S21_F0.classes_scalar hσ hBM,
    (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) T 0).1,
    MoT.Sfc.n21_F3 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) T 0,
    MoT.Pf.S21_O3.n21_O3 γ hγ P h ξ hC,
    thm20_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ)]
    with x hcont h0 h18 h3 hO3 h20
  refine ⟨⟨fun t => lengthPair γ (h x) (η x) t, hcont⟩, rfl, ?_⟩
  obtain ⟨s18, hgood⟩ := h18.exists
  obtain ⟨s3, hF3⟩ := h3.exists
  have key := fibre_links (η x) ⟨fun t => lengthPair γ (h x) (η x) t, hcont⟩ N hN
    (fun q => hgood.single _ (Or.inl (Or.inr (hTq q))))
    (fun i => (h0 i).1) hO3 (fun i s t hst => (h20.1 i).glue s t hst)
    (fun m t ht htr => hF3 m t ht fun j => by
      obtain ⟨q, hq⟩ := htr j
      exact Or.inl (Or.inr (hq ▸ hTq q)))
  refine ⟨key.1, fun p => (key.2 p).trans ?_⟩
  exact_mod_cast show 6 * N ≤ 6 * (2 * N - 1) by omega

end MoT.Pf.S21_F4
