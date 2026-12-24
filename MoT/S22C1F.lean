import MoT.S22C1B
import MoT.LevConeDef

/-!
# 22.C1, part F: the first and second statement for one sample

`Half.records`: the five clauses of `S22C1.c22_1`; `Half.pinch`: the formula of `S22C1.c22_1_pinch`, for a list with the given blocks (`exists_list`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Lev MoT.SkB

namespace MoT.S22C1

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
  {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

/-- The outward times at which the curve is in `U`, as in `S22C1.c22_1`. -/
def visits (η : Contour) (a : ℝ) (e : Side) (U : Region) : Set ℝ≥0 := {u | pt (η.η (a + e.sign * u)) ∈ U}

/-- The path of the half, as in `S22C1.c22_1`. -/
def half (Z : ℝ → ℝ × ℝ) (a : ℝ) (e : Side) : ℝ≥0 → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a

/-- A list of the half whose blocks are the given ones. -/
theorem exists_list (hr : IsHalf γ h η a e r) (hL : ∀ V p, IsComp (openHalf η a e) V → IsBlock γ h (outward η a e) V p →
    ∃ F b, BeadLift γ h η a e V p F b) (p : Region → Dec hWin 1)
    (hp : ∀ V, IsComp (openHalf η a e) V → IsBlock γ h (outward η a e) V (p V)) :
    ∃ r' V F b, HalfLift γ h η a e r' V F b ∧ ∀ n ∈ occ r', fieldAt (forget r') n = (p (V n)).1 := by
  obtain ⟨V, h1, h2⟩ := hr
  have key : ∀ n, ∃ (F : SphereMap) (b : ℝ → Sph), (r n).isSome → BeadLift γ h η a e (V n) (p (V n)) F b := by
    intro n
    by_cases hn : (r n).isSome
    · obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hn
      obtain ⟨F, b, H⟩ := hL (V n) _ (h1 n l q hq).1 (hp _ (h1 n l q hq).1)
      exact ⟨F, b, fun _ => H⟩
    · exact ⟨id, fun _ => pole, fun h => absurd h hn⟩
  choose F b H using key
  refine ⟨fun n => (r n).map fun q => (q.1, p (V n)), V, F, b, ⟨fun n l q hn => ?_, fun U hU => ?_⟩, fun n hn => ?_⟩
  · obtain ⟨⟨l', q'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 hn
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h4
    exact ⟨(h1 n _ _ h3).2.1, H n (by rw [h3]; rfl)⟩
  · simpa using h2 U hU
  · obtain ⟨⟨l, q⟩, hq⟩ := Option.isSome_iff_exists.1 hn
    obtain ⟨⟨l', q'⟩, h3, h4⟩ := Option.map_eq_some_iff.1 hq
    simp [fieldAt, forget, RawChain.map, h3]

theorem coord_half (i : Side) (u : ℝ≥0) : coord i (half Z a e u) = halfZ Z a e i u := rfl

namespace Half

variable (H : Half γ h η Z a e r V F b) (hk : 2 < γ ^ 2)
include H hk

/-- Opening and closing time of a component, read as in `S22C1.c22_1`. -/
theorem visits_ends {n : ℕ} (hn : n ∈ occ r) : BddAbove (visits η a e (V n)) ∧ ((sInf (visits η a e (V n)) : ℝ≥0) : ℝ) = op η a e V n ∧
    ((sSup (visits η a e (V n)) : ℝ≥0) : ℝ) = cl η a e V n := by
  obtain ⟨h0, h1, h2⟩ := read_times H.read hk hn
  have h3 : outPath η a e ⁻¹' V n ⊆ Ioo (op η a e V n) (cl η a e V n) := by rw [← read_int H.read hk hn]; exact H.read.visits n hn
  have h4 : (fun u : ℝ≥0 => (u : ℝ)) '' visits η a e (V n) = outPath η a e ⁻¹' V n := by
    ext u
    constructor
    · rintro ⟨u, hu, rfl⟩; exact hu
    · exact fun hu => ⟨⟨u, h0.le.trans (h3 hu).1.le⟩, hu, rfl⟩
  have h5 : closure (outPath η a e ⁻¹' V n) = Icc (op η a e V n) (cl η a e V n) := h2
  have hne : (outPath η a e ⁻¹' V n).Nonempty := closure_nonempty_iff.1 (by rw [h5]; exact nonempty_Icc.2 h1.le)
  refine ⟨⟨⟨cl η a e V n, (h0.trans h1).le⟩, fun u hu => ?_⟩, ?_, ?_⟩
  · have h6 : (u : ℝ) ∈ outPath η a e ⁻¹' V n := hu
    exact NNReal.coe_le_coe.1 (h3 h6).2.le
  · rw [NNReal.coe_sInf, h4]
    have h6 : IsGLB (closure (outPath η a e ⁻¹' V n)) (op η a e V n) := by rw [h5]; exact isGLB_Icc h1.le
    exact (show IsGLB _ _ by unfold IsGLB at h6 ⊢; rwa [lowerBounds_closure] at h6).csInf_eq hne
  · rw [NNReal.coe_sSup, h4]
    have h6 : IsLUB (closure (outPath η a e ⁻¹' V n)) (cl η a e V n) := by rw [h5]; exact isLUB_Icc h1.le
    exact (show IsLUB _ _ by unfold IsLUB at h6 ⊢; rwa [upperBounds_closure] at h6).csSup_eq hne

/-- **Simultaneous records are the residual times.** -/
theorem simMin_iff (t : ℝ≥0) : t ∈ simMin (half Z a e) ↔ (t : ℝ) ∈ Res (occ r) (op η a e V) (cl η a e V) := by
  constructor
  · intro ht
    refine H.record_res hk fun i => ⟨t.2, fun v hv => ?_⟩
    have h1 := ht ⟨v, hv.1⟩ (NNReal.coe_le_coe.1 hv.2)
    cases i
    · exact h1.1
    · exact h1.2
  · intro ht s hs
    have h1 := fun i => (H.res_record hk i ht).1.2 s ⟨s.2, NNReal.coe_le_coe.2 hs⟩
    exact ⟨h1 .left, h1 .right⟩

theorem comp_occ {U : Region} (hU : IsComp (openHalf η a e) U) : ∃ n ∈ occ r, V n = U := by
  obtain ⟨n, h1, -⟩ := H.lift.all U hU
  exact ⟨n, h1⟩

theorem occ_comp {n : ℕ} (hn : n ∈ occ r) : IsComp (openHalf η a e) (V n) := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  exact (H.lift.entry n l p hp).2.comp

theorem mem_Ioo_iff {n : ℕ} (hn : n ∈ occ r) (t : ℝ≥0) : t ∈ Ioo (sInf (visits η a e (V n))) (sSup (visits η a e (V n))) ↔
    (t : ℝ) ∈ Ioo (op η a e V n) (cl η a e V n) := by
  obtain ⟨-, h1, h2⟩ := H.visits_ends hk hn
  rw [mem_Ioo, mem_Ioo, ← h1, ← h2, NNReal.coe_lt_coe, NNReal.coe_lt_coe]

/-- **The clauses of `S22C1.c22_1` for one sample.** -/
theorem records :
    simMin (half Z a e) = (⋃ (U : Region) (_ : IsComp (openHalf η a e) U), Ioo (sInf (visits η a e U)) (sSup (visits η a e U)))ᶜ ∧
      (∀ U, IsComp (openHalf η a e) U → BddAbove (visits η a e U) ∧ IsGap (simMin (half Z a e)) (sInf (visits η a e U)) (sSup (visits η a e U))) ∧
      (∀ U U', IsComp (openHalf η a e) U → IsComp (openHalf η a e) U' → U ≠ U' →
        Disjoint (Ioo (sInf (visits η a e U)) (sSup (visits η a e U))) (Ioo (sInf (visits η a e U')) (sSup (visits η a e U')))) ∧
      InjOn (half Z a e) (simMin (half Z a e)) ∧
      ∀ i, volume ((fun t => coord i (half Z a e t)) '' simMin (half Z a e)) = 0 := by
  have HI := read_ivl H.read hk
  have hf : ∀ i, ∀ t ∈ Res (occ r) (op η a e V) (cl η a e V), upto (occ r) (cl η a e V) (bk γ r (bankOf e i)) t < ⊤ := fun i t ht => H.upto_lt hk i ht.1
  refine ⟨?_, fun U hU => ?_, fun U U' hU hU' hne => ?_, ?_, fun i => ?_⟩
  · ext t
    rw [H.simMin_iff hk]
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    constructor
    · intro ht U hU
      obtain ⟨n, hn, rfl⟩ := H.comp_occ hk hU
      rw [H.mem_Ioo_iff hk hn]; exact ht.2 n hn
    · exact fun ht => ⟨t.2, fun n hn => by rw [← H.mem_Ioo_iff hk hn]; exact ht _ (H.occ_comp hk hn)⟩
  · obtain ⟨n, hn, rfl⟩ := H.comp_occ hk hU
    obtain ⟨h0, h1, h2⟩ := H.visits_ends hk hn
    refine ⟨h0, NNReal.coe_lt_coe.1 (by rw [h1, h2]; exact HI.lt n hn), ?_, ?_, fun t ht h' => ?_⟩
    · rw [H.simMin_iff hk, h1]; exact HI.opening hn
    · rw [H.simMin_iff hk, h2]; exact HI.closing hn
    · exact ((H.simMin_iff hk t).1 h').2 n hn ((H.mem_Ioo_iff hk hn t).1 ht)
  · obtain ⟨n, hn, rfl⟩ := H.comp_occ hk hU
    obtain ⟨m, hm, rfl⟩ := H.comp_occ hk hU'
    refine Set.disjoint_left.2 fun t h1 h2 => ?_
    rw [H.mem_Ioo_iff hk hn] at h1
    rw [H.mem_Ioo_iff hk hm] at h2
    rcases HI.disj n hn m hm (fun h => hne (by rw [h])) with h3 | h3 <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · have key : ∀ s t : ℝ≥0, s ∈ simMin (half Z a e) → t ∈ simMin (half Z a e) → s < t → half Z a e s ≠ half Z a e t := fun s t hs ht hst heq => by
      rw [H.simMin_iff hk] at hs ht
      have h1 : halfZ Z a e .left s = halfZ Z a e .left t := congrArg (coord .left) heq
      rw [(H.res_record hk _ hs).2, (H.res_record hk _ ht).2, neg_inj] at h1
      exact ((ENNReal.toReal_lt_toReal (hf _ _ hs).ne (hf _ _ ht).ne).2 (H.upto_strict hk .left hs ht (NNReal.coe_lt_coe.2 hst))).ne h1
    intro s hs t ht heq
    rcases lt_trichotomy s t with h1 | h1 | h1
    · exact absurd heq (key s t hs ht h1)
    · exact h1
    · exact absurd heq.symm (key t s ht hs h1)
  · have h1 := HI.null_range (bk γ r (bankOf e i)) (hf i)
    rw [← Measure.measure_neg] at h1
    refine measure_mono_null ?_ h1
    rintro _ ⟨t, ht, rfl⟩
    rw [H.simMin_iff hk] at ht
    exact ⟨t, ht, by simp only [coord_half, (H.res_record hk i ht).2, neg_neg]⟩

/-- **The formula of `S22C1.c22_1_pinch` for one sample.** -/
theorem pinch {p : Region → Dec hWin 1} (hp : ∀ n ∈ occ r, fieldAt (forget r) n = (p (V n)).1) {t : ℝ≥0} (ht : t ∈ simMin (half Z a e)) (i : Side) :
    coord i (half Z a e t) ≤ 0 ∧ ENNReal.ofReal (-coord i (half Z a e t)) =
      ∑' U : {U : Region // IsComp (openHalf η a e) U ∧ sSup (visits η a e U) ≤ t}, bankTotal γ (p U.1).1 (bankOf e i) := by
  rw [H.simMin_iff hk] at ht
  have h1 := (H.res_record hk i ht).2
  have h2 := H.upto_lt hk i ht.1
  rw [coord_half, h1, neg_neg, ENNReal.ofReal_toReal h2.ne]
  refine ⟨neg_nonpos.2 ENNReal.toReal_nonneg, ?_⟩
  set B : Set ℕ := {n | n ∈ occ r ∧ cl η a e V n ≤ t} with hB
  have h3 : upto (occ r) (cl η a e V) (bk γ r (bankOf e i)) t = ∑' n : B, bk γ r (bankOf e i) n := by
    rw [tsum_subtype B]
    exact tsum_congr fun n => by simp [indicator, hB]
  rw [h3]
  have h4 : ∀ {n : ℕ}, n ∈ occ r → (sSup (visits η a e (V n)) ≤ t ↔ cl η a e V n ≤ t) := fun hn => by
    rw [← (H.visits_ends hk hn).2.2, NNReal.coe_le_coe]
  let f : B → {U : Region // IsComp (openHalf η a e) U ∧ sSup (visits η a e U) ≤ t} := fun n => ⟨V n, H.occ_comp hk n.2.1, (h4 n.2.1).2 n.2.2⟩
  have hfb : Function.Bijective f := by
    refine ⟨fun n m hnm => ?_, fun U => ?_⟩
    · have h5 : V n = V m := congrArg Subtype.val hnm
      exact Subtype.ext ((H.lift.all (V m) (H.occ_comp hk m.2.1)).unique ⟨n.2.1, h5⟩ ⟨m.2.1, rfl⟩)
    · obtain ⟨U, hU, hU'⟩ := U
      obtain ⟨n, hn, rfl⟩ := H.comp_occ hk hU
      exact ⟨⟨n, hn, (h4 hn).1 hU'⟩, rfl⟩
  rw [← (Equiv.ofBijective f hfb).tsum_eq]
  refine tsum_congr fun n => ?_
  show bankTotal γ (fieldAt (forget r) n) _ = bankTotal γ (p (V n)).1 _
  rw [hp n n.2.1]

end Half

end MoT.S22C1
