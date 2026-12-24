import MoT.S33M2K

/-!
# 33.M2, part M: `Inv` after the step at one large jump
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

theorem flipQ_insert (x : ℝ≥0 → ℝ) (a : ℝ) (N : ℕ) (Q : Set ℝ≥0) (c s t : ℝ≥0) : FlipQ x a N (insert c Q) s t ↔
    FlipQ x a N Q s t ∨ (c < s ∧ 0 < height x c t ∧ ⌊N * height x c t / jump x c⌋ < ⌊N * height x c s / jump x c⌋) := by
  simp only [FlipQ, exists_mem_insert]
  rw [or_comm (a := c < s ∧ _), or_assoc]

/-- Points which land in the descent of `c` come from it. -/
theorem descent_inv {x z : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} {N : ℕ} (hN : 1 ≤ N) {B Q : Set ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (I : Inv x a N B Q z φ) (hz : Reg z) {c : ℝ≥0} (hc : c ∈ jumps x) (hcB : c ∈ B) (hcQ : c ∉ Q) (hw : Reg (aft z (φ c))) {t : ℝ≥0}
    (h3 : φ c < φ t) (h4 : φ t ≤ φ c + tk (jump x c / N) (aft z (φ c)) N) :
    ∃ v, 0 < v ∧ v ≤ tk (jump x c / N) (aft z (φ c)) N ∧ t = c + v ∧ φ t = φ c + v := by
  have hd := tk_dur hx hN I hz hc hcB hcQ hw
  obtain ⟨v, hv⟩ := exists_add_of_le h3.le
  rw [hv] at h3 h4
  have h5 : v ≤ tk (jump x c / N) (aft z (φ c)) N := le_of_add_le_add_left h4
  have h6 := (rig_c hx hN I hc hcB hcQ (v := v) (hd ▸ h5)).1
  exact ⟨v, by simpa using h3, h5, I.inj (hv.trans h6.symm), hv⟩

/-- The order of two points in the descent of `c`. -/
theorem ord_in {x z : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} {N : ℕ} (hN : 1 ≤ N) {B Q : Set ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (I : Inv x a N B Q z φ) (hz : Reg z) {c : ℝ≥0} (hc : c ∈ jumps x) (hcB : c ∈ B) (hcQ : c ∉ Q) (hw : Reg (aft z (φ c)))
    (hL : Lc (aft z (φ c)) (jump x c)) {v u : ℝ≥0} (hv0 : 0 < v) (hvN : v ≤ tk (jump x c / N) (aft z (φ c)) N)
    (hu0 : 0 < u) (huN : u ≤ tk (jump x c / N) (aft z (φ c)) N) (hv : φ (c + v) = φ c + v) (hu : φ (c + u) = φ c + u)
    (htk : ∀ k, c + v ≠ c + tk (jump x c / N) (aft z (φ c)) k) (hrj : c + u ∈ jumps x) (hvu : v ≠ u)
    (ho : φ (c + v) < φ (c + u) ↔ (c + v < c + u ∧ ¬FlipQ x a N Q (c + v) (c + u)) ∨ (c + u < c + v ∧ FlipQ x a N Q (c + u) (c + v))) :
    tmap N (jump x c / N) z (φ c) (φ (c + v)) < tmap N (jump x c / N) z (φ c) (φ (c + u)) ↔
      (c + v < c + u ∧ ¬FlipQ x a N (insert c Q) (c + v) (c + u)) ∨ (c + u < c + v ∧ FlipQ x a N (insert c Q) (c + u) (c + v)) := by
  have hl : 0 < jump x c := hc
  have hh : 0 < jump x c / N := div_pos hl (by exact_mod_cast hN)
  obtain ⟨j, hjN, h3, h4⟩ := exists_blk (tk_zero hw) hv0 hvN
  obtain ⟨k, hkN, h5, h6⟩ := exists_blk (tk_zero hw) hu0 huN
  have h4' : v < tk (jump x c / N) (aft z (φ c)) (j + 1) := h4.lt_of_ne fun e => htk (j + 1) (by rw [← e])
  have h6' : u < tk (jump x c / N) (aft z (φ c)) (k + 1) := h6.lt_of_ne fun e => by
    have h7 := pass_aft hz.cad hw hh (k + 1)
    have h8 := h7.no_jump hz.cad hz.up (by
      have : (0 : ℝ) ≤ (k + 1 : ℕ) * (jump x c / N) := by positivity
      linarith) (lt_add_of_pos_right _ (e ▸ hu0))
    rw [← e, ← hu, I.jmp] at h8
    exact (show 0 < jump x (c + u) from hrj).ne' h8
  obtain ⟨p1, f1⟩ := height_blk hx hN I hz hc hcB hcQ hw hL hjN h3 h4'
  obtain ⟨p2, f2⟩ := height_blk hx hN I hz hc hcB hcQ hw hL hkN h5 h6'
  have hcv : c < c + v := lt_add_of_pos_right _ hv0
  have hcu : c < c + u := lt_add_of_pos_right _ hu0
  have g1 : FlipQ x a N (insert c Q) (c + v) (c + u) ↔ FlipQ x a N Q (c + v) (c + u) ∨ j < k := by
    rw [flipQ_insert, f1, f2]
    have : ((N : ℤ) - 1 - k < (N : ℤ) - 1 - j) ↔ j < k := by omega
    simp only [hcv, p2, true_and, this]
  have g2 : FlipQ x a N (insert c Q) (c + u) (c + v) ↔ FlipQ x a N Q (c + u) (c + v) ∨ k < j := by
    rw [flipQ_insert, f1, f2]
    have : ((N : ℤ) - 1 - j < (N : ℤ) - 1 - k) ↔ k < j := by omega
    simp only [hcu, p1, true_and, this]
  rw [g1, g2, hv, hu, order_blocks hw hh hjN hkN hvu h5 h6 h3 h4]
  rw [hv, hu] at ho
  simp only [add_lt_add_iff_left] at ho ⊢
  generalize FlipQ x a N Q (c + v) (c + u) = F at ho ⊢
  generalize FlipQ x a N Q (c + u) (c + v) = G at ho ⊢
  clear g1 g2 f1 f2 p1 p2 h3 h4 h5 h6 h4' h6'
  rcases lt_or_gt_of_ne hvu with h9 | h9
  · have h10 : ¬ u < v := h9.not_gt
    have hF : ¬F := by tauto
    have : k < j ∨ k = j ∨ j < k := by omega
    rcases this with h | h | h
    · have := h.not_gt; tauto
    · have h11 : ¬ j < k := by omega
      have h12 : ¬ k < j := by omega
      have h13 := h.symm
      tauto
    · have := h.not_gt; have := h.ne; have := h.ne'; tauto
  · have h10 : ¬ v < u := h9.not_gt
    have hF : ¬G := by tauto
    have : k < j ∨ k = j ∨ j < k := by omega
    rcases this with h | h | h
    · have := h.not_gt; tauto
    · have h11 : ¬ j < k := by omega
      have h12 : ¬ k < j := by omega
      have h13 := h.symm
      tauto
    · have := h.not_gt; have := h.ne; have := h.ne'; tauto

/-- The order of two points which are not both in the descent of `c`. -/
theorem ord_out {x z : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} {N : ℕ} (hN : 1 ≤ N) {B Q : Set ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (I : Inv x a N B Q z φ) (hz : Reg z) {c : ℝ≥0} (hc : c ∈ jumps x) (hcB : c ∈ B) (hcQ : c ∉ Q) (hw : Reg (aft z (φ c))) {t r : ℝ≥0}
    (htr : t ≠ r) (hb : ¬ ((φ c < φ t ∧ φ t ≤ φ c + tk (jump x c / N) (aft z (φ c)) N) ∧
        (φ c < φ r ∧ φ r ≤ φ c + tk (jump x c / N) (aft z (φ c)) N)))
    (ho : φ t < φ r ↔ (t < r ∧ ¬FlipQ x a N Q t r) ∨ (r < t ∧ FlipQ x a N Q r t)) :
    tmap N (jump x c / N) z (φ c) (φ t) < tmap N (jump x c / N) z (φ c) (φ r) ↔
      (t < r ∧ ¬FlipQ x a N (insert c Q) t r) ∨ (r < t ∧ FlipQ x a N (insert c Q) r t) := by
  have hl : 0 < jump x c := hc
  have hh : 0 < jump x c / N := div_pos hl (by exact_mod_cast hN)
  have hd := tk_dur hx hN I hz hc hcB hcQ hw
  have hcT : c + tk (jump x c / N) (aft z (φ c)) N = circleTime x c 0 := by
    rw [hd]; exact add_tsub_cancel_of_le (pass_circle hx c 0).le
  have hne : φ t ≠ φ r := fun e => htr (I.inj e)
  have key : ∀ {p q : ℝ≥0}, p < q → ¬ (φ c < p ∧ q ≤ φ c + tk (jump x c / N) (aft z (φ c)) N) →
      tmap N (jump x c / N) z (φ c) p < tmap N (jump x c / N) z (φ c) q := fun hpq hnb => by
    refine tmap_lt_of_out hw hh hpq ?_
    by_contra hcon
    rw [not_or, not_le, not_lt] at hcon
    exact hnb hcon
  have e1 : tmap N (jump x c / N) z (φ c) (φ t) < tmap N (jump x c / N) z (φ c) (φ r) ↔ φ t < φ r := by
    rcases lt_or_gt_of_ne hne with h3 | h3
    · exact iff_of_true (key h3 fun h4 => hb ⟨⟨h4.1, h3.le.trans h4.2⟩, h4.1.trans h3, h4.2⟩) h3
    · exact iff_of_false (key h3 fun h4 => hb ⟨⟨h4.1.trans h3, h4.2⟩, h4.1, h3.le.trans h4.2⟩).not_gt h3.not_gt
  have h7 : ∀ y, c < y → y < c + tk (jump x c / N) (aft z (φ c)) N →
      φ c < φ y ∧ φ y ≤ φ c + tk (jump x c / N) (aft z (φ c)) N := by
    intro y h8 h9
    obtain ⟨v, rfl⟩ := exists_add_of_le h8.le
    have h10 : v < tk (jump x c / N) (aft z (φ c)) N := lt_of_add_lt_add_left h9
    rw [(rig_c hx hN I hc hcB hcQ (v := v) (hd ▸ h10.le)).1]
    exact ⟨lt_add_of_pos_right _ (by simpa using h8), add_le_add_right h10.le _⟩
  have hf : ∀ {s s' : ℝ≥0}, s < s' → ¬ ((φ c < φ s ∧ φ s ≤ φ c + tk (jump x c / N) (aft z (φ c)) N) ∧
      (φ c < φ s' ∧ φ s' ≤ φ c + tk (jump x c / N) (aft z (φ c)) N)) →
      (FlipQ x a N (insert c Q) s s' ↔ FlipQ x a N Q s s') := by
    intro s s' h3 hnb
    rw [flipQ_insert]
    refine or_iff_left ?_
    rintro ⟨h4, h5, -⟩
    have h6 : s' < c + tk (jump x c / N) (aft z (φ c)) N := by
      rw [hcT]
      by_contra hle
      rw [height_zero hx (not_lt.1 hle)] at h5
      exact lt_irrefl _ h5
    exact hnb ⟨h7 s h4 (h3.trans h6), h7 s' (h4.trans h3) h6⟩
  rw [e1, ho]
  exact or_congr (and_congr_right fun h3 => not_congr (hf h3 hb).symm) (and_congr_right fun h3 => (hf h3 fun h => hb ⟨h.2, h.1⟩).symm)

/-- **The step at the large jump `c`.** -/
theorem inv_circle {x z : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {B Q : Set ℝ≥0} {φ : ℝ≥0 → ℝ≥0}
    (hB : B ⊆ jumps x) (I : Inv x a N B Q z φ) (hz : Reg z) {c : ℝ≥0} (hcB : c ∈ B) (hcQ : c ∉ Q)
    (h1 : ∀ r ∈ B, r ∉ Q → r ≠ c → φ c < φ r) (h2 : ∀ r ∈ Q, φ r < φ c) (hw : Reg (aft z (φ c))) (hL : Lc (aft z (φ c)) (jump x c)) :
    Inv x a N B (insert c Q) (stp N (jump x c / N) z (φ c)) (tmap N (jump x c / N) z (φ c) ∘ φ) := by
  have hc : c ∈ jumps x := hB hcB
  have hl : 0 < jump x c := hc
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hh : 0 < jump x c / N := div_pos hl hN'
  have hd := tk_dur hx hN I hz hc hcB hcQ hw
  have hNl : (N : ℝ) * (jump x c / N) = jump x c := mul_div_cancel₀ _ hN'.ne'
  have hj : N * (jump x c / N) = jump z (φ c) := by rw [hNl, I.jmp]
  have hσ : 0 < φ c := pos_of_jump (x := z) (by rw [I.jmp]; exact hl.ne')
  have hcT : c + tk (jump x c / N) (aft z (φ c)) N = circleTime x c 0 := by
    rw [hd]; exact add_tsub_cancel_of_le (pass_circle hx c 0).le
  -- the interval lies before `S` or after it
  have hS : φ c ≤ lineTime x a → φ c + tk (jump x c / N) (aft z (φ c)) N ≤ lineTime x a := by
    intro hle
    have hp : IsPass z 0 (-a) (lineTime x a) := by
      have h3 := I.line N le_rfl
      have e1 : (N : ℝ) * a / N = a := by field_simp
      have e2 : lineTime x 0 = 0 := by
        have := tk_zero (h := 1) hx
        rwa [tk_line hx, Nat.cast_zero, zero_mul] at this
      rwa [e1, sub_self, e2, tsub_zero] at h3
    have h3 := I.dur c hc
    have h4 : -a ≤ Function.leftLim z (φ c) := le_leftLim hz.cad hσ fun s hs0 hs' => hp.low s hs0 (hs'.trans_le hle)
    rw [hd]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨t, h5, h6, h7⟩ := hp.dips _ (tsub_pos_of_lt hlt)
    rw [add_tsub_cancel_of_le hlt.le] at h6
    exact absurd (h3.low t (hle.trans h5) h6) (not_le.2 (h7.trans_le h4))
  have hold : ∀ {ρ : ℝ≥0}, ρ < φ c → Function.leftLim (stp N (jump x c / N) z (φ c)) ρ = Function.leftLim z ρ := fun {ρ} hρ => by
    have := jump_stp hz.cad hw hh hN ρ
    rw [tmap_before hρ] at this
    rw [leftLim_eq, leftLim_eq, this, stp_before hρ]
  have hself : Function.leftLim (stp N (jump x c / N) z (φ c)) (φ c) = z (φ c) - jump x c := by
    have := jump_stp hz.cad hw hh hN (φ c)
    rw [tmap_self] at this
    rw [leftLim_eq, this, stp_self hz.cad, I.jmp]
  refine ⟨(tmap_injective hw hh).comp I.inj, (tmap_surjective hw hh).comp I.surj, (tmap_measurePreserving hw hh).comp I.mp,
    fun t => (tmap_le_iff hw hh hS _).trans (I.le t), fun j hj' => pass_old hz.cad hw hh hN hj hσ (I.line j hj'),
    fun t => (jump_stp hz.cad hw hh hN _).trans (I.jmp t), fun r hrj => ?_, fun q hq j hjN => ?_, fun r hrB hrQ u h3 h4 => ?_,
    fun r hrj hrS => ?_⟩
  · -- durations
    have hdr := I.dur r hrj
    simp only [Function.comp]
    rcases lt_trichotomy (φ r) (φ c) with h3 | h3 | h3
    · rw [tmap_before h3, hold h3]
      exact pass_old hz.cad hw hh hN hj h3 hdr
    · obtain rfl := I.inj h3
      rw [tmap_self, hself]
      have h4 := pass_new hz.cad hw hh hN (Nat.zero_le N)
      rwa [tk_zero hw, tsub_zero, Nat.cast_zero, sub_zero, hNl, hd] at h4
    · exact (dur_after hz.cad hw hh hN hz.up h3 hdr).2
  · -- passages of the treated circles
    simp only [Function.comp]
    rcases mem_insert_iff.1 hq with rfl | hq
    · rw [tmap_self, hself]
      have h4 := pass_new hz.cad hw hh hN hjN
      have e1 : z (φ q) - ((N : ℝ) - j) * (jump x q / N) = z (φ q) - jump x q + j * jump x q / N := by
        rw [sub_mul, hNl]; ring
      have e2 : circleTime x q (jump x q - j * jump x q / N) = q + tk (jump x q / N) (aft z (φ q)) j := by
        rw [mul_div_assoc]; exact tk_circle hx hN I hz hc hcB hcQ hw hjN
      rw [e2, ← hcT, add_tsub_add_eq_tsub_left]
      rwa [e1] at h4
    · have h3 := h2 q hq
      rw [tmap_before h3, hold h3]
      exact pass_old hz.cad hw hh hN hj h3 (I.pas q hq j hjN)
  · -- descents which are not yet treated
    rw [mem_insert_iff, not_or] at hrQ
    have h5 := h1 r hrB hrQ.2 hrQ.1
    have h6 := I.rig r hrB hrQ.2 u h3 h4
    have h7 := (dur_after hz.cad hw hh hN hz.up h5 (I.dur r (hB hrB))).1 (φ u) (by rw [h6.1]; exact le_self_add)
      (by rw [h6.1]; exact add_le_add_right (tsub_le_tsub_right h4 r) _)
    simp only [Function.comp]
    refine ⟨?_, ?_⟩
    · rw [h7.1, h6.1, add_tsub_cancel_left]
    · rw [h7.2, h6.2]; ring
  · -- the order
    filter_upwards [I.ord r hrj hrS, ae_not_mem_countable (countable_singleton r),
      ae_not_mem_countable (countable_range fun k => c + tk (jump x c / N) (aft z (φ c)) k)] with t ho htr htk htS
    have ho := ho htS
    have htr : t ≠ r := htr
    simp only [Function.comp]
    by_cases hb : (φ c < φ t ∧ φ t ≤ φ c + tk (jump x c / N) (aft z (φ c)) N) ∧
        (φ c < φ r ∧ φ r ≤ φ c + tk (jump x c / N) (aft z (φ c)) N)
    · obtain ⟨v, hv0, hvN, rfl, hv⟩ := descent_inv hx hN I hz hc hcB hcQ hw hb.1.1 hb.1.2
      obtain ⟨u, hu0, huN, rfl, hu⟩ := descent_inv hx hN I hz hc hcB hcQ hw hb.2.1 hb.2.2
      exact ord_in hx hN I hz hc hcB hcQ hw hL hv0 hvN hu0 huN hv hu (fun k => fun e => htk ⟨k, by simp only [← e]⟩) hrj (fun e => htr (by rw [e])) ho
    · exact ord_out hx hN I hz hc hcB hcQ hw htr hb ho

end MoT.S33M2
