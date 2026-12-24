import MoT.S32L6CDef
import MoT.Sk31Def

/-!
# 32.L6c, part C: the lifetime of a cadlag path from its code
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S32L6C

open MoT.Lev MoT.Sk31

variable {V : ℝ≥0 → ℝ}

/-- The infimum over the dense times after a point. -/
theorem iInf_q {S : Set ℝ≥0} {m : ℝ≥0} (hS : ∀ r ∈ S, m ≤ r) {p : ℕ → Prop} (h1 : ∀ n, p n → ∃ r ∈ S, r ≤ q n)
    (h2 : ∀ n, m < q n → p n) : (⨅ n, if p n then (q n : ℝ≥0∞) else ⊤) = m := by
  refine le_antisymm (le_of_forall_gt fun c hc => ?_) (le_iInf fun n => ?_)
  · obtain ⟨d, hd1, hd2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hc
    obtain ⟨n, hn1, hn2⟩ := exists_q (ENNReal.coe_lt_coe.1 hd1)
    refine (iInf_le _ n).trans_lt ?_
    rw [ite_eq_left (h2 n hn1)]
    exact (ENNReal.coe_lt_coe.2 hn2).trans hd2
  · split_ifs with h
    · obtain ⟨r, hr, hrn⟩ := h1 n h
      exact ENNReal.coe_le_coe.2 ((hS r hr).trans hrn)
    · exact le_top

/-- **The lifetime from the code.** -/
theorem life_eq (hV : IsCadlag V) (hg : Good (code V)) : life V = lifeC (code V) := by
  have key : ∀ s, V s ≤ 0 → ∀ n, s < q n → code V n ≤ 0 := by
    intro s hs n hn
    by_contra hpos
    obtain ⟨m, hm1, hm2⟩ := exists_q hn
    obtain ⟨e, he, h1⟩ := hg m n hm2 (not_le.1 hpos)
    have he' : V s < q e := hs.trans_lt (by exact_mod_cast he)
    have l2 : ∀ᶠ y in 𝓝[>] s, V y < q e := (hV.1 s).tendsto (Iio_mem_nhds he')
    obtain ⟨b, hb, h2⟩ := (mem_nhdsGT_iff_exists_Ioo_subset' hm1).1 l2
    obtain ⟨l, hl1, hl2⟩ := exists_q (lt_min hb hm1)
    exact absurd (h1 l (hl2.trans_le (min_le_right _ _)).le) (not_le.2 (h2 ⟨hl1, hl2.trans_le (min_le_left _ _)⟩))
  rcases eq_empty_or_nonempty {s | V s ≤ 0} with h | h
  · have : ∀ n, ¬ code V n ≤ 0 := fun n hn => by
      have : q n ∈ {s | V s ≤ 0} := hn
      rw [h] at this; exact this
    simp [life, lifeC, h, this]
  · have hm : ∀ n, sInf {s | V s ≤ 0} < q n → code V n ≤ 0 := fun n hn => by
      obtain ⟨s, hs, hsn⟩ := exists_lt_of_csInf_lt h hn
      exact key s hs n hsn
    have e : (⨅ n, if code V n ≤ 0 then (q n : ℝ≥0∞) else ⊤) = (sInf {s | V s ≤ 0} : ℝ≥0) :=
      iInf_q (S := Ici (sInf {s | V s ≤ 0})) (fun _ h => h)
        (fun n hn => ⟨q n, csInf_le (OrderBot.bddBelow {s | V s ≤ 0}) (show V (q n) ≤ 0 from hn), le_rfl⟩) hm
    rw [lifeC, e, life, ENNReal.toNNReal_coe]

end MoT.S32L6C
