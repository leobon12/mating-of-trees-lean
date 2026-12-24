import MoT.S24N1CA
import MoT.Sk24Def

/-!
# 24.N1b1, part C: `Lists`, `Blocks` and the order, for one curve

`Path.main`: the new label of a bead is the clock at its closing time. Bank lengths are the differences of the sums of the pinch at the two
ends of the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Lev MoT.Sfc
open scoped NNReal ENNReal

namespace MoT.S24N1C

variable {γ : ℝ}

/-- One curve with its records, what is used of its field, for the record process `z`. -/
structure Path (γ : ℝ) (h : PlaneField) (η : Contour) (z : ℝ≥0 → ℝ × ℝ) : Prop where
  frame : Frame η (simMin z)
  area : ∀ V, IsComp (Half η) V → ∀ p, IsBlock γ h (outward η 0 .right) V p →
    qArea γ p.1 univ = ((sSup (Tm η V) - sInf (Tm η V) : ℝ≥0) : ℝ≥0∞)
  pinch : ∀ p : Region → Dec hWin 1, (∀ V, IsComp (Half η) V → IsBlock γ h (outward η 0 .right) V (p V)) →
    ∀ t ∈ simMin z, ∀ i, coord i (z t) ≤ 0 ∧ ENNReal.ofReal (-coord i (z t)) =
      ∑' V : {V : Region // IsComp (Half η) V ∧ sSup (Tm η V) ≤ t}, bankTotal γ (p V.1).1 i

variable {h : PlaneField} {η : Contour} {z : ℝ≥0 → ℝ × ℝ}

/-- **24.N1b1 for one curve.** -/
theorem Path.main (K : Path γ h η z) {ℓ : ℝ≥0 → ℝ≥0} (hc : IsClock (simMin z) ℓ) (hz : invR ℓ 0 = 0)
    {r₀ : RawChain (Dec hWin 1)} (hr : IsHalf γ h η 0 .right r₀) :
    ∃ f : ℕ → ℝ, Sk24.Lists γ ℓ z (fun n => (r₀ n).map fun p => (f n, p.2)) ∧
      Sk24.Blocks γ h η ℓ (fun n => (r₀ n).map fun p => (f n, p.2)) ∧
      ∀ n m, (r₀ n).isSome → (r₀ m).isSome → (lab r₀ n < lab r₀ m ↔ f n < f m) := by
  classical
  have G := K.frame
  have m0 := zero_mem_simMin z
  obtain ⟨U, h1, h2⟩ := hr
  change ∀ n l p, r₀ n = some (l, p) → IsComp (Half η) (U n) ∧ l = (outward η 0 .right).firstIn (U n) ∧
    IsBlock γ h (outward η 0 .right) (U n) p at h1
  change ∀ V, IsComp (Half η) V → ∃! n, (r₀ n).isSome ∧ U n = V at h2
  set N : Set ℕ := {n | (r₀ n).isSome} with hN
  have hU : ∀ n ∈ N, IsComp (Half η) (U n) := fun n hn => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hn
    exact (h1 n q.1 q.2 hq).1
  set c : ℕ → ℝ≥0 := fun n => sInf (Tm η (U n)) with hcdef
  set d : ℕ → ℝ≥0 := fun n => sSup (Tm η (U n)) with hddef
  have hg : ∀ n ∈ N, IsGap (simMin z) (c n) (d n) := fun n hn => (G.gap _ (hU n hn)).2
  have hl := fun n (hn : n ∈ N) => gap_label hc m0 hz (hg n hn)
  set r : RawChain (Dec hWin 1) := fun n => (r₀ n).map fun p => (((ℓ (d n) : ℝ≥0) : ℝ), p.2) with hrdef
  have rs : ∀ n, (r n).isSome ↔ n ∈ N := fun n => by simp only [hrdef, Option.isSome_map]; rfl
  have rl : ∀ n ∈ N, lab r n = ℓ (d n) := fun n hn => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hn
    simp only [lab, hrdef, hq, Option.map_some, Option.getD_some]
  have rp : ∀ n s p, r n = some (s, p) → n ∈ N ∧ s = ℓ (d n) ∧ IsBlock γ h (outward η 0 .right) (U n) p := fun n s p e => by
    have hn := (rs n).1 (by rw [e]; rfl)
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hn
    simp only [hrdef, hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at e
    exact ⟨hn, e.1.symm, e.2 ▸ (h1 n q.1 q.2 hq).2.2⟩
  set g₀ : ℕ → Dec hWin 1 := fun n => ((r₀ n).map Prod.snd).getD (0, fun _ => default) with hg₀
  have rf : ∀ n ∈ N, IsBlock γ h (outward η 0 .right) (U n) (g₀ n) ∧ fieldAt (forget r) n = (g₀ n).1 := fun n hn => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hn
    have e : g₀ n = q.2 := by simp only [hg₀, hq, Option.map_some, Option.getD_some]
    refine ⟨by rw [e]; exact (h1 n q.1 q.2 hq).2.2, ?_⟩
    rw [e]
    simp only [fieldAt, forget, RawChain.map, hrdef, hq, Option.map_some, Option.getD_some]
  -- the condition of the sums
  have cond : ∀ (s : ℝ≥0) n, ((r n).isSome ∧ lab r n ≤ s) ↔ (n ∈ N ∧ d n ≤ invR ℓ s) := fun s n => by
    rw [rs]
    refine and_congr_right fun hn => ?_
    rw [rl n hn, NNReal.coe_le_coe]
    exact label_le hc m0 (hg n hn) s
  -- the pinch, as a sum over the list
  have hpick : ∀ V, ∃ p, IsComp (Half η) V → IsBlock γ h (outward η 0 .right) V p ∧ ∀ n ∈ N, U n = V → p = g₀ n := fun V => by
    by_cases hV : IsComp (Half η) V
    · obtain ⟨n, ⟨hn, e⟩, hu⟩ := h2 V hV
      exact ⟨g₀ n, fun _ => ⟨e ▸ (rf n hn).1, fun m hm e' => by rw [hu m ⟨hm, e'⟩]⟩⟩
    · exact ⟨g₀ 0, fun hV' => absurd hV' hV⟩
  choose pk hpk using hpick
  have pin : ∀ t ∈ simMin z, ∀ i, coord i (z t) ≤ 0 ∧ ENNReal.ofReal (-coord i (z t)) =
      ∑' n, if n ∈ N ∧ d n ≤ t then bankTotal γ (fieldAt (forget r) n) i else 0 := fun t ht i => by
    obtain ⟨k1, k2⟩ := K.pinch pk (fun V hV => (hpk V hV).1) t ht i
    refine ⟨k1, k2.trans ?_⟩
    let e : {n // n ∈ {n | n ∈ N ∧ d n ≤ t}} ≃ {V : Region // IsComp (Half η) V ∧ sSup (Tm η V) ≤ t} :=
      Equiv.ofBijective (fun n => ⟨U n.1, hU n.1 n.2.1, n.2.2⟩) ⟨fun a b hab => by
        have hab' : U a.1 = U b.1 := congrArg Subtype.val hab
        exact Subtype.ext ((h2 _ (hU a.1 a.2.1)).unique ⟨a.2.1, rfl⟩ ⟨b.2.1, hab'.symm⟩), fun V => by
        obtain ⟨n, ⟨hn, e⟩, -⟩ := h2 V.1 V.2.1
        exact ⟨⟨n, hn, by show sSup (Tm η (U n)) ≤ t; rw [e]; exact V.2.2⟩, Subtype.ext e⟩⟩
    rw [← e.tsum_eq]
    refine (tsum_subtype {n | n ∈ N ∧ d n ≤ t} (fun n => bankTotal γ (pk (U n)).1 i)).trans ?_
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ N ∧ d n ≤ t
    · rw [indicator_of_mem (show n ∈ {n | n ∈ N ∧ d n ≤ t} from hn), ite_eq_left hn, (hpk _ (hU n hn.1)).2 n hn.1 rfl, (rf n hn.1).2]
    · rw [indicator_of_notMem (show n ∉ {n | n ∈ N ∧ d n ≤ t} from hn), ite_eq_right hn]
  refine ⟨fun n => ℓ (d n), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro n hn
    have hn := (rs n).1 hn
    rw [rl n hn, Real.toNNReal_coe]
    exact ⟨NNReal.coe_pos.2 (hl n hn).2.2.2, (hl n hn).1⟩
  · intro s hs
    obtain ⟨g, e⟩ := label_gap hc m0 hs
    obtain ⟨V, hV, e1, e2⟩ := G.exists_of_gap g
    obtain ⟨n, ⟨hn, rfl⟩, hu⟩ := h2 V hV
    have hd : d n = invR ℓ s := e2
    refine ⟨n, ⟨(rs n).2 hn, by rw [rl n hn, hd, e]⟩, fun m ⟨hm, hm'⟩ => hu m ⟨(rs m).1 hm, ?_⟩⟩
    have hm := (rs m).1 hm
    rw [rl m hm, NNReal.coe_inj] at hm'
    have k1 : c m = c n := by rw [(hl m hm).2.1, hm']; exact e1.symm
    have k2 : d m = d n := by rw [(hl m hm).2.2.1, hm']; exact hd.symm
    obtain ⟨u, hu1⟩ := exists_between (hg n hn).lt
    exact G.eq_of_Ioo (hU m hm) (hU n hn) (u := u) ⟨k1.trans_lt hu1.1, hu1.2.trans_eq k2.symm⟩ hu1
  · intro n s p e
    obtain ⟨hn, rfl, hb⟩ := rp n s p e
    rw [Real.toNNReal_coe, ← (hl n hn).2.1, ← (hl n hn).2.2.1]
    exact K.area _ (hU n hn) _ hb
  · intro n s p e i
    obtain ⟨hn, rfl, hb⟩ := rp n s p e
    rw [Real.toNNReal_coe, ← (hl n hn).2.1, ← (hl n hn).2.2.1]
    obtain ⟨a1, a2⟩ := pin _ (hg n hn).left i
    obtain ⟨b1, b2⟩ := pin _ (hg n hn).right i
    have hp : p.1 = fieldAt (forget r) n := by
      have e' : r n = some (((ℓ (d n) : ℝ≥0) : ℝ), p) := e
      simp only [fieldAt, forget, RawChain.map, e', Option.map_some, Option.getD_some]
    have split : ∀ m, (if m ∈ N ∧ d m ≤ d n then bankTotal γ (fieldAt (forget r) m) i else 0) =
        (if m ∈ N ∧ d m ≤ c n then bankTotal γ (fieldAt (forget r) m) i else 0) +
          (if m = n then bankTotal γ (fieldAt (forget r) n) i else 0) := fun m => by
      by_cases hmn : m = n
      · subst hmn
        rw [ite_eq_left ⟨hn, le_rfl⟩, ite_eq_right fun k => not_le.2 (hg m hn).lt k.2, ite_eq_left rfl, zero_add]
      · rw [ite_eq_right hmn, add_zero]
        refine if_congr (and_congr_right fun hm => ⟨fun k => ?_, fun k => k.trans (hg n hn).lt.le⟩) rfl rfl
        by_contra hk
        rw [not_le] at hk
        refine hmn ((h2 _ (hU n hn)).unique ⟨hm, ?_⟩ ⟨hn, rfl⟩)
        have hcd : max (c m) (c n) < d m := max_lt (hg m hm).lt hk
        obtain ⟨u, hu1, hu2⟩ := exists_between hcd
        exact G.eq_of_Ioo (hU m hm) (hU n hn) (u := u) ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
          ⟨(le_max_right _ _).trans_lt hu1, hu2.trans_le k⟩
    rw [tsum_congr split, ENNReal.tsum_add, tsum_ite_eq, ← a2] at b2
    rw [hp, show coord i (z (c n)) - coord i (z (d n)) = -coord i (z (d n)) - -coord i (z (c n)) by ring,
      ENNReal.ofReal_sub _ (neg_nonneg.2 a1), b2, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  · intro s
    rw [G.vol_eq (N := N) hU h2 (invR_mem hc s)]
    refine tsum_congr fun n => ?_
    by_cases hn : n ∈ N ∧ d n ≤ invR ℓ s
    · rw [ite_eq_left ((cond s n).2 hn), ite_eq_left hn, (rf n hn.1).2, K.area _ (hU n hn.1) _ (rf n hn.1).1]
    · rw [ite_eq_right fun k => hn ((cond s n).1 k), ite_eq_right hn]
  · intro s i
    obtain ⟨k1, k2⟩ := pin _ (invR_mem hc s) i
    refine ⟨k1, k2.trans (tsum_congr fun n => ?_)⟩
    by_cases hn : n ∈ N ∧ d n ≤ invR ℓ s
    · rw [ite_eq_left ((cond s n).2 hn), ite_eq_left hn]
    · rw [ite_eq_right fun k => hn ((cond s n).1 k), ite_eq_right hn]
  · intro n s p e
    obtain ⟨hn, rfl, hb⟩ := rp n s p e
    rw [Real.toNNReal_coe, ← (hl n hn).2.1, ← (hl n hn).2.2.1]
    exact ⟨U n, hU n hn, hb, rfl, rfl⟩
  · have ll : ∀ n ∈ N, lab r₀ n = (outward η 0 .right).firstIn (U n) := fun n hn => by
      obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hn
      simp only [lab, hq, Option.map_some, Option.getD_some]
      exact (h1 n q.1 q.2 hq).2.1
    have fwd : ∀ n ∈ N, ∀ m ∈ N, c n < c m → lab r₀ n < lab r₀ m ∧ ℓ (d n) < ℓ (d m) := fun n hn m hm hlt => by
      refine ⟨by rw [ll n hn, ll m hm]; exact G.firstIn_lt (hU n hn) (hU m hm) hlt, ?_⟩
      have h3 : d n ≤ c m := not_lt.1 fun k => (hg n hn).empty _ ⟨hlt, k⟩ (hg m hm).left
      refine (hc.mono (h3.trans (hg m hm).lt.le)).lt_of_ne fun k => ?_
      have : d n = d m := by rw [(hl n hn).2.2.1, k]; exact (hl m hm).2.2.1.symm
      exact absurd (this ▸ h3) (not_le.2 (hg m hm).lt)
    intro n m hn hm
    rw [NNReal.coe_lt_coe]
    rcases lt_trichotomy (c n) (c m) with k | k | k
    · exact iff_of_true (fwd n hn m hm k).1 (fwd n hn m hm k).2
    · have e : U n = U m := by
        obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (lt_min (hg n hn).lt (k.trans_lt (hg m hm).lt)) (lt_min (k.symm.trans_lt (hg n hn).lt) (hg m hm).lt))
        exact G.eq_of_Ioo (hU n hn) (hU m hm) (u := u) ⟨(le_max_left _ _).trans_lt hu1, hu2.trans_le (min_le_left _ _)⟩
          ⟨(le_max_right _ _).trans_lt hu1, hu2.trans_le (min_le_right _ _)⟩
      have : n = m := (h2 _ (hU m hm)).unique ⟨hn, e⟩ ⟨hm, rfl⟩
      subst this
      exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · exact iff_of_false (fwd m hm n hn k).1.not_gt (fwd m hm n hn k).2.not_gt

end MoT.S24N1C
