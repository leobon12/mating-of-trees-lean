import MoT.S33M2N
import MoT.Sk33Def

/-!
# 33.M2, part O: the start times and the rearranged path, for one path
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1 MoT.Zip MoT.Sk33

theorem lineTime_zero {x : ℝ≥0 → ℝ} (hx : Reg x) : lineTime x 0 = 0 := by
  have := tk_zero (h := 1) hx
  rwa [tk, Nat.cast_zero, zero_mul, LT_eq hx.cad] at this

theorem segJumps_iff {x : ℝ≥0 → ℝ} (hx : Reg x) {a : ℝ} {r : ℝ≥0} : r ∈ segJumps x 0 a ↔ r ∈ jumps x ∧ r < lineTime x a := by
  simp only [segJumps, mem_ofPred_eq, lineTime_zero hx, zero_add, mem_Ioo]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, pos_of_jump (show 0 < jump x r from h.1).ne', h.2⟩⟩

/-- In the descent of `r` the lower envelope from an earlier time does not move. -/
theorem infOn_descent {x : ℝ≥0 → ℝ} (hx : Reg x) {s r t : ℝ≥0} (hs : s < r) (hrt : r ≤ t) (ht : t < circleTime x r 0) :
    infOn x s t = infOn x s r := by
  have hp := pass_circle hx r 0
  rw [add_zero] at hp
  obtain ⟨m, hm⟩ : ∃ m, ∀ u, s ≤ u → u ≤ t → m ≤ x u := by
    obtain ⟨n, hn⟩ := tk_top hx one_pos t
    exact ⟨_, fun u _ hu => blk_low hx one_pos hn u zero_le hu⟩
  refine le_antisymm (le_infOn hs.le fun u h1 h2 => infOn_le hm h1 (h2.trans hrt)) (le_infOn (hs.le.trans hrt) fun u h1 h2 => ?_)
  have hm' : ∀ u, s ≤ u → u ≤ r → m ≤ x u := fun u h3 h4 => hm u h3 (h4.trans hrt)
  rcases le_total u r with h3 | h3
  · exact infOn_le hm' h1 h3
  · exact (le_leftLim hx.cad hs fun v h4 h5 => infOn_le hm' h4 h5.le).trans (hp.low u h3 (h2.trans_lt ht))

/-- Nothing in the descent of `r` is flipped with `r`. -/
theorem no_flip {x : ℝ≥0 → ℝ} (hx : Reg x) {a ε : ℝ} {N : ℕ} {r t : ℝ≥0} (hrt : r < t) (ht : t < circleTime x r 0) :
    ¬ Flip x a ε N r t := by
  rintro (h | ⟨c, hc, hcr, -, -, h⟩)
  · rcases eq_zero_or_pos r with rfl | hr
    · have : lineCoord x 0 = 0 := by
        rw [lineCoord, infOn, Icc_self, image_singleton, csInf_singleton, hx.zero, neg_zero]
      have h1 : circleTime x 0 0 = 0 := by
        have h2 : IsPass x 0 (Function.leftLim x 0 + 0) 0 := by
          have : Function.leftLim x 0 = 0 := by rw [leftLim_eq, jump_zero, hx.zero, sub_zero]
          rw [this, add_zero]
          exact ⟨le_rfl, fun t _ h => absurd h not_lt_zero, hx.dip⟩
        exact (circleTime_eq x 0 0).trans h2.eq
      rw [h1] at ht
      exact not_lt_zero ht
    · rw [lineCoord, lineCoord, infOn_descent hx hr hrt.le ht] at h
      exact lt_irrefl _ h
  · rw [height, height, ite_eq_right (not_lt.2 hcr.le), ite_eq_right (not_lt.2 (hcr.le.trans hrt.le)), infOn_descent hx hcr hrt.le ht] at h
    exact lt_irrefl _ h

section
variable {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) {N : ℕ} (hN : 1 ≤ N) {x : ℝ≥0 → ℝ} (G : Good ε a N x) {n : ℕ}
variable (hn : lineTime x a < tm ε n (zs ε a N n x))
include hε ha hN G

theorem flipQ_iff (hn : lineTime x a < tm ε n (zs ε a N n x)) {s t : ℝ≥0} (hs : s < lineTime x a) :
    FlipQ x a N (Qs ε a N n x) s t ↔ Flip x a ε N s t := by
  have I := inv_all hε ha hN G n
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨c, hc, h1, h2, h3⟩
    exact ⟨c, hε.trans hc.1, h1, hc.1, h2, h3⟩
  · rintro ⟨c, -, h1, h2, h3, h4⟩
    exact ⟨c, ⟨h2, ((I.le c).2 (h1.trans hs).le).trans_lt hn⟩, h1, h3, h4⟩

theorem S_eq (n : ℕ) : lineTime (zs ε a N n x) a = lineTime x a := by
  have hN' : (N : ℝ) ≠ 0 := by positivity
  have h := (inv_all hε ha hN G n).line N le_rfl
  rw [mul_div_cancel_left₀ _ hN', sub_self, lineTime_zero G.reg, tsub_zero] at h
  rw [lineTime_eq, h.eq]

theorem S_pass (n : ℕ) : IsPass (zs ε a N n x) 0 (-a) (lineTime x a) := by
  rw [← S_eq hε ha hN G n, lineTime_eq]
  exact isPass (exists_below (G.regz n) 0 _)

omit hε hN in
theorem S_pos : 0 < lineTime x a := by
  have := tk_strict G.reg ha one_pos
  rwa [tk_zero G.reg, tk, Nat.cast_one, one_mul, LT_eq G.reg.cad] at this

theorem ph_lt {r : ℝ≥0} (hr : r ∈ jumps x) : ph ε a N n x r < lineTime x a ↔ r < lineTime x a := by
  have I := inv_all hε ha hN G n
  have h0 := S_pos ha G
  have hz := G.regz n
  have h1 : ph ε a N n x r ≠ lineTime x a := fun e => by
    have h2 := (S_pass hε ha hN G n).no_jump hz.cad hz.up (by rw [hz.zero]; linarith) h0
    rw [← e, I.jmp] at h2
    exact (show 0 < jump x r from hr).ne' h2
  have h2 : r ≠ lineTime x a := fun e => by
    have h3 : IsPass x 0 (-a) (lineTime x a) := by rw [lineTime_eq]; exact isPass (exists_below G.reg 0 _)
    have h4 := h3.no_jump G.reg.cad G.reg.up (by rw [G.reg.zero]; linarith) h0
    rw [← e] at h4
    exact (show 0 < jump x r from hr).ne' h4
  rw [lt_iff_le_and_ne, I.le, lt_iff_le_and_ne]
  simp only [h1, h2, ne_eq, not_false_eq_true, and_true]

/-- **The start time in the rearrangement** is the new time after enough steps. -/
theorem start_eq (hn : lineTime x a < tm ε n (zs ε a N n x)) {r : ℝ≥0} (hr : r ∈ segJumps x 0 a) :
    rearrStart x a ε N r = ph ε a N n x r := by
  have I := inv_all hε ha hN G n
  obtain ⟨hrj, hrS⟩ := (segJumps_iff G.reg).1 hr
  have hφ := (ph_lt hε ha hN G (n := n) hrj).2 hrS
  rw [← leb_before I.mp (ph ε a N n x r), rearrStart]
  congr 1
  refine measure_congr ?_
  filter_upwards [I.ord r hrj hrS, ae_not_mem_countable (countable_singleton (lineTime x a)),
    ae_not_mem_countable (countable_singleton (circleTime x r 0))] with t h1 h2 h3
  refine propext ?_
  show ((t < r ∧ ¬ Flip x a ε N t r) ∨ (circleTime x r 0 < t ∧ t < lineTime x a ∧ Flip x a ε N r t)) ↔ ph ε a N n x t < ph ε a N n x r
  rcases lt_or_gt_of_ne (show t ≠ lineTime x a from h2) with h4 | h4
  · rw [h1 h4, flipQ_iff hε ha hN G hn h4, flipQ_iff hε ha hN G hn hrS]
    refine or_congr Iff.rfl ⟨fun h => ⟨(pass_circle G.reg r 0).le.trans_lt h.1, h.2.2⟩, fun h => ⟨?_, h4, h.2⟩⟩
    by_contra hlt
    exact no_flip G.reg h.1 (lt_of_le_of_ne (not_lt.1 hlt) h3) h.2
  · have h5 : ¬ ph ε a N n x t < ph ε a N n x r := fun h => absurd ((I.le t).1 (h.trans hφ).le) (not_le.2 h4)
    refine iff_of_false ?_ h5
    rintro (h | h)
    · exact lt_asymm h.1 (hrS.trans h4)
    · exact lt_asymm h.2.1 h4

/-- **The path of the rearranged record**: what a path has which agrees with the last path on `[0,S)`. -/
theorem path_eq (hn : lineTime x a < tm ε n (zs ε a N n x)) {x' : ℝ≥0 → ℝ} (h' : ∀ t < lineTime x a, x' t = zs ε a N n x t) :
    InjOn (rearrStart x a ε N) (segJumps x 0 a) ∧
      (∀ r ∈ segJumps x 0 a, rearrStart x a ε N r < lineTime x a ∧ jump x' (rearrStart x a ε N r) = jump x r ∧
        circleTime x' (rearrStart x a ε N r) 0 = rearrStart x a ε N r + (circleTime x r 0 - r) ∧
        (ε < jump x r → ∀ j : ℕ, j ≤ N → circleTime x' (rearrStart x a ε N r) (j * jump x r / N) =
          rearrStart x a ε N r + (circleTime x r 0 - circleTime x r (jump x r - j * jump x r / N)))) ∧
      ∀ j : ℕ, j < N → lineTime x' (j * a / N) = lineTime x a - lineTime x (a - j * a / N) := by
  have I := inv_all hε ha hN G n
  have hz := G.regz n
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨fun r hr r' hr' h => ?_, fun r hr => ?_, fun j hj => ?_⟩
  · rw [start_eq hε ha hN G hn hr, start_eq hε ha hN G hn hr'] at h
    exact I.inj h
  · obtain ⟨hrj, hrS⟩ := (segJumps_iff G.reg).1 hr
    have hφ := (ph_lt hε ha hN G (n := n) hrj).2 hrS
    rw [start_eq hε ha hN G hn hr]
    have hd := I.dur r hrj
    have hpos : 0 < ph ε a N n x r := pos_of_jump (x := zs ε a N n x) (by rw [I.jmp]; exact (show 0 < jump x r from hrj).ne')
    have hlim : Function.leftLim x' (ph ε a N n x r) = Function.leftLim (zs ε a N n x) (ph ε a N n x r) := by
      have : (𝓝[<] (ph ε a N n x r)).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hpos⟩
      refine leftLim_eq_of_tendsto ?_
      refine (tendsto_left hz.cad _).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact (h' s (lt_trans hs hφ)).symm
    -- the descent ends before `S`
    have hlt : ph ε a N n x r + (circleTime x r 0 - r) < lineTime x a := by
      have hl := G.lca n
      obtain ⟨δ, hδ, h1⟩ := hl.low hz.cad (t := ph ε a N n x r) (by rw [S_eq hε ha hN G n]; exact hφ)
      have h2 : -a + δ ≤ Function.leftLim (zs ε a N n x) (ph ε a N n x r) := le_leftLim hz.cad hpos fun s _ hs => h1 s hs.le
      have hp := S_pass hε ha hN G n
      by_contra hle
      rw [not_lt] at hle
      rcases hle.eq_or_lt with h3 | h3
      · have h4 := hp.val hz.cad hz.up (by rw [hz.zero]; linarith)
        have h5 := hd.val hz.cad hz.up (by rw [leftLim_eq]; linarith [hz.up (ph ε a N n x r)])
        rw [← h3, h4] at h5
        linarith
      · obtain ⟨t, h4, h5, h6⟩ := hp.dips _ (tsub_pos_of_lt h3)
        rw [add_tsub_cancel_of_le h3.le] at h5
        linarith [hd.low t (hφ.le.trans h4) h5]
    refine ⟨hφ, ?_, ?_, fun hrε j hj => ?_⟩
    · rw [jump, hlim, h' _ hφ]
      exact I.jmp r
    · rw [circleTime_eq, hlim, add_zero]
      exact (hd.congr h' hlt).eq
    · rw [circleTime_eq, hlim]
      have hrQ : r ∈ Qs ε a N n x := ⟨hrε, hφ.trans hn⟩
      refine ((I.pas r hrQ j hj).congr h' (lt_of_le_of_lt ?_ hlt)).eq
      exact add_le_add_right (tsub_le_tsub_left (pass_circle G.reg r _).le _) _
  · rw [lineTime_eq]
    refine ((I.line j hj.le).congr h' ?_).eq
    refine tsub_lt_self (S_pos ha G) ?_
    have h1 : 0 < a - j * a / N := by
      rw [sub_pos, div_lt_iff₀ hN', mul_comm]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) ha
    have := tk_strict G.reg h1 one_pos
    rwa [tk_zero G.reg, tk, Nat.cast_one, one_mul, LT_eq G.reg.cad] at this

end

end MoT.S33M2
