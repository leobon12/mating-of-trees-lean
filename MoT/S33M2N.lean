import MoT.S33M2M
import MoT.S33M2L

/-!
# 33.M2, part N: all steps for one path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

/-- The path after the line and the first `n` large jumps. -/
def zs (ε a : ℝ) (N : ℕ) : ℕ → (ℝ≥0 → ℝ) → ℝ≥0 → ℝ
  | 0, x => stp N (a / N) x 0
  | n + 1, x => stp N (sz ε n (zs ε a N n x) / N) (zs ε a N n x) (tm ε n (zs ε a N n x))

/-- The new time of an old time after these steps. -/
def ph (ε a : ℝ) (N : ℕ) : ℕ → (ℝ≥0 → ℝ) → ℝ≥0 → ℝ≥0
  | 0, x => tmap N (a / N) x 0
  | n + 1, x => fun t => tmap N (sz ε n (zs ε a N n x) / N) (zs ε a N n x) (tm ε n (zs ε a N n x)) (ph ε a N n x t)

/-- What is needed of the path; it holds almost surely. -/
structure Good (ε a : ℝ) (N : ℕ) (x : ℝ≥0 → ℝ) : Prop where
  reg : Reg x
  line : ∀ k < N, Lc x ((k + 1 : ℕ) * (a / N))
  regz : ∀ n, Reg (zs ε a N n x)
  tot : ∀ n, total ε (zs ε a N n x) = ⊤
  aftz : ∀ n, Reg (aft (zs ε a N n x) (tm ε n (zs ε a N n x)))
  lcz : ∀ n, Lc (aft (zs ε a N n x) (tm ε n (zs ε a N n x))) (sz ε n (zs ε a N n x))
  lca : ∀ n, Lc (zs ε a N n x) a

/-- The large jumps which are treated in the first `n` steps. -/
def Qs (ε a : ℝ) (N : ℕ) (n : ℕ) (x : ℝ≥0 → ℝ) : Set ℝ≥0 := {c | ε < jump x c ∧ ph ε a N n x c < tm ε n (zs ε a N n x)}

theorem card_Q {x z : ℝ≥0 → ℝ} {φ : ℝ≥0 → ℝ≥0} (hi : Function.Injective φ) (hs : Function.Surjective φ)
    (hj : ∀ t, jump z (φ t) = jump x t) (hz : IsCadlag z) {ε : ℝ} (hε : 0 < ε) (ht : total ε z = ⊤) (n : ℕ) :
    {c | ε < jump x c ∧ φ c < tm ε n z}.encard = n := by
  obtain ⟨r, h1, h2, h3, h4, h5⟩ := bigJump_eq hz hε ht n
  rw [h2]
  have e : φ '' {c | ε < jump x c ∧ φ c < r} = big ε r z \ {r} := by
    ext s
    constructor
    · rintro ⟨c, ⟨hc1, hc2⟩, rfl⟩
      have h6 : ε < jump z (φ c) := by rwa [hj]
      exact ⟨⟨⟨pos_of_jump (hε.trans h6).ne', hc2.le⟩, h6⟩, hc2.ne⟩
    · rintro ⟨⟨h6, h7⟩, h8⟩
      obtain ⟨c, rfl⟩ := hs s
      exact ⟨c, ⟨by rwa [← hj], lt_of_le_of_ne h6.2 h8⟩, rfl⟩
  rw [← hi.encard_image, e]
  have h6 : r ∈ big ε r z := ⟨⟨h3, le_rfl⟩, h4⟩
  have h7 := encard_sdiff_singleton_add_one h6
  rw [h5] at h7
  push_cast at h7
  exact (ENat.add_left_injective_of_ne_top ENat.one_ne_top) h7

/-- **The invariant holds after every step.** -/
theorem inv_all {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {x : ℝ≥0 → ℝ} (G : Good ε a N x) (n : ℕ) :
    Inv x a N {c | ε < jump x c} (Qs ε a N n x) (zs ε a N n x) (ph ε a N n x) := by
  have hB : {c | ε < jump x c} ⊆ jumps x := fun c hc => hε.trans hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  induction n with
  | zero =>
    have h := inv_line G.reg ha hN G.line {c | ε < jump x c} hB (aft_zero G.reg)
    have hc := card_Q h.inj h.surj h.jmp (G.regz 0).cad hε (G.tot 0) 0
    rw [Nat.cast_zero, encard_eq_zero] at hc
    have e : Qs ε a N 0 x = ∅ := hc
    rw [e]
    exact h
  | succ n ih =>
    have hzc := (G.regz n).cad
    obtain ⟨r, -, h2, h3, h4, -⟩ := bigJump_eq hzc hε (G.tot n) n
    have hsz := sz_eq hzc h3 h2
    obtain ⟨c, hc⟩ := ih.surj r
    have hjc : jump x c = jump (zs ε a N n x) r := by rw [← hc, ih.jmp]
    have hcB : c ∈ {c | ε < jump x c} := by rw [mem_ofPred_eq, hjc]; exact h4
    have hcQ : c ∉ Qs ε a N n x := fun h => by
      have := h.2
      rw [hc, h2] at this
      exact lt_irrefl _ this
    have hw := G.aftz n
    have hl := G.lcz n
    rw [h2] at hw hl
    rw [hsz] at hl
    rw [← hc] at hw
    have hl : Lc (aft (zs ε a N n x) (ph ε a N n x c)) (jump x c) := by rw [hjc, hc]; exact hl
    have h1 : ∀ r' ∈ {c | ε < jump x c}, r' ∉ Qs ε a N n x → r' ≠ c → ph ε a N n x c < ph ε a N n x r' := fun r' hr hrQ hrc => by
      have h5 : ¬ ph ε a N n x r' < tm ε n (zs ε a N n x) := fun h => hrQ ⟨hr, h⟩
      rw [h2, ← hc, not_lt] at h5
      exact lt_of_le_of_ne h5 fun e => hrc (ih.inj e.symm)
    have h2' : ∀ r' ∈ Qs ε a N n x, ph ε a N n x r' < ph ε a N n x c := fun r' hr => by
      have := hr.2
      rwa [h2, ← hc] at this
    have J := inv_circle G.reg ha hN hB ih (G.regz n) hcB hcQ h1 h2' hw hl
    have e1 : zs ε a N (n + 1) x = stp N (jump x c / N) (zs ε a N n x) (ph ε a N n x c) := by
      rw [hc, hjc, ← hsz, ← h2]; rfl
    have e2 : ph ε a N (n + 1) x = tmap N (jump x c / N) (zs ε a N n x) (ph ε a N n x c) ∘ ph ε a N n x := by
      rw [hc, hjc, ← hsz, ← h2]; rfl
    rw [← e1, ← e2] at J
    have hh : 0 < jump x c / N := div_pos (hε.trans hcB) hN'
    -- the treated jumps
    have hold : ∀ c' ∈ insert c (Qs ε a N n x), ph ε a N (n + 1) x c' = ph ε a N n x c' := fun c' hc' => by
      rw [e2]
      rcases mem_insert_iff.1 hc' with rfl | hc'
      · exact tmap_self
      · exact tmap_before (h2' c' hc')
    have hnew : ∀ c' ∈ {c | ε < jump x c}, c' ∉ insert c (Qs ε a N n x) → ph ε a N n x c < ph ε a N (n + 1) x c' := fun c' hcB' hc' => by
      rw [mem_insert_iff, not_or] at hc'
      have := tmap_lt_of_out (N := N) hw hh (h1 c' hcB' hc'.2 hc'.1) (Or.inl le_rfl)
      rw [tmap_self] at this
      rw [e2]
      exact this
    have k1 : (insert c (Qs ε a N n x)).encard = (n + 1 : ℕ) := by
      rw [encard_insert_of_notMem hcQ, Qs, card_Q ih.inj ih.surj ih.jmp hzc hε (G.tot n) n]
      push_cast; rfl
    have k2 : (Qs ε a N (n + 1) x).encard = (n + 1 : ℕ) :=
      card_Q J.inj J.surj J.jmp (G.regz (n + 1)).cad hε (G.tot (n + 1)) (n + 1)
    have hsub : insert c (Qs ε a N n x) ⊆ Qs ε a N (n + 1) x := by
      intro c' hc'
      have hcB' : ε < jump x c' := by
        rcases mem_insert_iff.1 hc' with rfl | h
        · exact hcB
        · exact h.1
      refine ⟨hcB', ?_⟩
      by_contra hlt
      rw [not_lt] at hlt
      have hle : ph ε a N (n + 1) x c' ≤ ph ε a N n x c := by
        rw [hold c' hc']
        rcases mem_insert_iff.1 hc' with rfl | h
        · exact le_rfl
        · exact (h2' c' h).le
      have h6 : Qs ε a N (n + 1) x ⊆ insert c (Qs ε a N n x) \ {c'} := by
        rintro d ⟨hd1, hd2⟩
        have h7 : ph ε a N (n + 1) x d < ph ε a N (n + 1) x c' := hd2.trans_le hlt
        refine ⟨?_, fun e => ?_⟩
        · by_contra hd
          exact absurd (h7.trans_le hle) (hnew d hd1 hd).not_gt
        · rw [mem_singleton_iff.1 e] at h7
          exact lt_irrefl _ h7
      have h8 := encard_le_encard h6
      have h9 := encard_sdiff_singleton_add_one hc'
      rw [k1] at h9
      rw [k2, ← h9] at h8
      have h10 : (insert c (Qs ε a N n x) \ {c'}).encard ≠ ⊤ := fun h => by
        rw [h, top_add] at h9
        exact ENat.coe_ne_top _ h9.symm
      exact absurd h8 (not_le.2 ((ENat.lt_add_one_iff h10).2 le_rfl))
    have e3 := (finite_of_encard_eq_coe k1).eq_of_subset_of_encard_le hsub (by rw [k1, k2])
    rw [← e3]
    exact J

/-- **The steps reach the end of the segment.** -/
theorem reach {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {x : ℝ≥0 → ℝ} (G : Good ε a N x) :
    ∀ᶠ n in atTop, lineTime x a < tm ε n (zs ε a N n x) := by
  have hf := finite_big G.reg.cad hε (lineTime x a)
  filter_upwards [eventually_gt_atTop (big ε (lineTime x a) x).ncard] with n hn
  by_contra hle
  rw [not_lt] at hle
  have I := inv_all hε ha hN G n
  have h1 : Qs ε a N n x ⊆ big ε (lineTime x a) x := fun c hc =>
    ⟨⟨pos_of_jump (hε.trans hc.1).ne', (I.le c).1 (hc.2.le.trans hle)⟩, hc.1⟩
  have h2 := encard_le_encard h1
  rw [show (Qs ε a N n x).encard = n from card_Q I.inj I.surj I.jmp (G.regz n).cad hε (G.tot n) n, ← hf.cast_ncard_eq] at h2
  exact absurd (by exact_mod_cast h2) (not_le.2 hn)

end MoT.S33M2
