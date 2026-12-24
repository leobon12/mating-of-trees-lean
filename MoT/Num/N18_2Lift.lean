import MoT.Num.N18_2Def

/-!
# 18.2: lifts of the secants, and the lattice of the real differences

Two continuous lifts of the secants of one arc differ by a number `n` of turns (`lift_diff`), and then the offset changes by `-n P`
(`BankOffset.turn`). The real difference of two walks is in the lattice of their colours (`gap_mem`), and the local rule at a meeting puts it into
`(0, kλ/2)`, or the walks merge (`rule_pos`, `matched_of_sameOut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

namespace N18_2

/-! ## Two lifts of the secants -/

theorem secant_preconnected (s t : ℝ) : IsPreconnected (secantDomain (Icc s t)) := by
  refine Convex.isPreconnected ?_
  have : secantDomain (Icc s t) = (Icc s t ×ˢ Icc s t) ∩ {p : ℝ × ℝ | p.1 < p.2} := by
    ext p; simp only [secantDomain, mem_ofPred_eq, mem_inter_iff, mem_prod]; tauto
  rw [this]
  refine ((convex_Icc s t).prod (convex_Icc s t)).inter fun x hx y hy a b ha hb hab => ?_
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at *
  rcases ha.eq_or_lt with rfl | ha'
  · have : b = 1 := by linarith
    subst this; simpa using hy
  · nlinarith [mul_lt_mul_of_pos_left hx ha', mul_le_mul_of_nonneg_left hy.le hb]

theorem argOf_diff {x y : ℝ} {z : ℂ} (hx : ArgOf x z) (hy : ArgOf y z) : ∃ n : ℤ, x = y + 2 * π * n := by
  have h1 : cis x = cis y := by
    have h2 := hx.2.symm.trans hy.2
    exact mul_left_cancel₀ (by simpa using hx.1) h2
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
  refine ⟨n, ?_⟩
  have h3 := congrArg Complex.im hn
  simp at h3
  linarith

/-- Two continuous lifts of the secants of one arc differ by one number of turns. -/
theorem lift_diff {s t : ℝ} (hst : s < t) {v : ℝ → ℂ} {A B : ℝ → ℝ → ℝ} (hA : liftedSecants (Icc s t) v A) (hB : liftedSecants (Icc s t) v B) :
    ∃ n : ℤ, ∀ p ∈ secantDomain (Icc s t), A p.1 p.2 = B p.1 p.2 + 2 * π * n := by
  set D := secantDomain (Icc s t) with hD
  have h0 : (s, t) ∈ D := ⟨⟨le_rfl, hst.le⟩, ⟨hst.le, le_rfl⟩, hst⟩
  have h1 : ∀ p ∈ D, ∃ n : ℤ, A p.1 p.2 = B p.1 p.2 + 2 * π * n := fun p hp => argOf_diff (hA.2 p hp) (hB.2 p hp)
  obtain ⟨n, hn⟩ := h1 _ h0
  refine ⟨n, fun p hp => ?_⟩
  obtain ⟨m, hm⟩ := h1 p hp
  suffices h : m = n by rw [hm, h]
  set g : ℝ × ℝ → ℝ := fun p => (A p.1 p.2 - B p.1 p.2) / (2 * π) with hg
  have h2pi : (2 * π) ≠ 0 := by positivity
  have hc : ContinuousOn g D := (hA.1.sub hB.1).div_const _
  have hi := ((secant_preconnected s t).image g hc).ordConnected
  have gp : g p = m := by simp only [hg]; rw [hm]; field_simp; ring
  have g0 : g (s, t) = n := by simp only [hg]; rw [hn]; field_simp; ring
  have key : ∀ a b : ℤ, (a : ℝ) ∈ g '' D → (b : ℝ) ∈ g '' D → a < b → False := fun a b ha hb hab => by
    have h3 : (a : ℝ) + 1 ≤ b := by exact_mod_cast hab
    have hx : (a : ℝ) + 1 / 2 ∈ Icc (a : ℝ) b := ⟨by linarith, by linarith⟩
    obtain ⟨q, hq, hq'⟩ := hi.out ha hb hx
    obtain ⟨j, hj⟩ := h1 q hq
    have : g q = j := by simp only [hg]; rw [hj]; field_simp; ring
    rw [this] at hq'
    have h4 : (a : ℝ) < j := by linarith
    have h5 : (j : ℝ) < a + 1 := by linarith
    exact Pf.S18_N2.no_int_between h4 h5
  rcases lt_trichotomy m n with h | h | h
  · exact (key m n ⟨p, hp, gp⟩ ⟨_, h0, g0⟩ h).elim
  · exact h
  · exact (key n m ⟨_, h0, g0⟩ ⟨p, hp, gp⟩ h).elim

/-! ## Offsets of the walks -/

theorem walk_offset (k : ℝ) (z : ℂ) (i : Side) (X : Ray) : (walkPass k z i X).offset = -(colourAngle i * chi k) := by
  change -colourAngle i * chi k - ((0 : ℤ) : ℝ) * (Seed.flow k 0 0).r = _
  push_cast; ring

theorem period_eq (k : ℝ) : period k = 2 * π * chi k := rfl

/-- The real differences of two walks are in the lattice of their colours. -/
theorem gap_mem {k : ℝ} {z z' : ℂ} {i j : Side} {X Y : Ray} {s t d : ℝ} {e : Side}
    (h : (walkPass k z i X).signed (walkPass k z' j Y) k s t e d) : d ∈ gapLattice k i j := by
  obtain ⟨-, f, -, -, m, n, -, hd⟩ := h
  rw [walk_offset, walk_offset, period_eq] at hd
  unfold gapLattice
  rw [mem_ofPred_eq, period_eq]
  cases i <;> cases j
  · exact ⟨n - m, by rw [hd, ite_eq_left rfl]; push_cast; ring⟩
  · exact ⟨n - m, by rw [hd, ite_eq_right (by decide), show colourAngle .left = π / 2 from rfl, show colourAngle .right = -π / 2 from rfl]; push_cast; ring⟩
  · exact ⟨n - m - 1, by rw [hd, ite_eq_right (by decide), show colourAngle .left = π / 2 from rfl, show colourAngle .right = -π / 2 from rfl]; push_cast; ring⟩
  · exact ⟨n - m, by rw [hd, ite_eq_left rfl]; push_cast; ring⟩

theorem lattice_neg {k d : ℝ} {i j : Side} (h : d ∈ gapLattice k i j) : -d ∈ gapLattice k i j := by
  obtain ⟨n, hn⟩ := h
  by_cases hij : i = j
  · exact ⟨-n, by rw [hn, ite_eq_left hij]; push_cast; ring⟩
  · exact ⟨-n - 1, by rw [hn, ite_eq_right hij]; push_cast; ring⟩

/-- No difference of the lattice is in `(-P/2, 0)`. -/
theorem lattice_window {k d : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) {i j : Side} (h : d ∈ gapLattice k i j) : d ∉ Ioo (-(period k / 2)) 0 := by
  obtain ⟨h1, h2⟩ := Pf.S18_N2.n18_2_period k hk
  obtain ⟨n, hn⟩ := h
  have h3 := (Pf.S18_N2.n18_2 k (lam k) hk h2).1 n
  rw [← h1, neg_div] at h3
  rw [hn]
  split_ifs
  · rw [zero_add]; exact h3.1
  · exact h3.2

/-- `2λ - πχ = kλ/2` and `πχ = P/2`. -/
theorem window_eq {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) : 2 * lam k - π * chi k = k * lam k / 2 ∧ π * chi k = period k / 2 := by
  have h1 := (Pf.S18_N2.n18_2_period k hk).1
  rw [period_eq] at h1 ⊢
  constructor <;> linarith

/-- At a meeting under the rule which is not a matched continuation the reading is positive. -/
theorem rule_pos {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) {i j : Side} {a b : Passage} {s t d : ℝ} {e : Side} (hr : a.rule b k s t)
    (hd : a.signed b k s t e d) (hl : d ∈ gapLattice k i j) (hm : ¬ a.matchedOut b k s t) : e.sign * d ∈ Ioo 0 (k * lam k / 2) := by
  obtain ⟨⟨h1, h2⟩, -, -, h3, -⟩ := hr.2.1 e d hd
  obtain ⟨w1, w2⟩ := window_eq hk
  have hl' : e.sign * d ∈ gapLattice k i j := by
    cases e
    · have := lattice_neg hl; simpa [Side.sign] using this
    · simpa [Side.sign] using hl
  refine ⟨?_, by rw [← w1]; exact h2⟩
  rcases lt_trichotomy (e.sign * d) 0 with h | h | h
  · exact absurd ⟨by rw [← w2]; linarith, h⟩ (lattice_window hk hl')
  · exact absurd (h3.1 h) hm
  · exact h

/-- Under the rule a common forward piece is matched. -/
theorem matched_of_sameOut {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) {i j : Side} {a b : Passage} {s t : ℝ} (hr : a.rule b k s t)
    (hl : ∀ e d, a.signed b k s t e d → d ∈ gapLattice k i j) (hs : a.sameOut b s t) : a.matchedOut b k s t := by
  by_contra hm
  obtain ⟨e, d, hd⟩ := hr.1
  have h3 := rule_pos hk hr hd (hl e d hd) hm
  obtain ⟨N, hN, V, hV, h4⟩ := ((hr.2.1 e d hd).2.2.2.2.1 h3.1).2
  exact h4 s (mem_of_mem_nhds hN) t (mem_of_mem_nhds hV) hs

end N18_2

open N18_2

/-- A change of the lift by `n` turns subtracts `n P` from the offset. -/
theorem BankOffset.turn {k : ℝ} {h : PlaneField} {pos : ℝ → ℂ} {I : Set ℝ} {A B : ℝ → ℝ → ℝ} {e : Side} {C : ℝ} (hC : BankOffset k h pos I A e C) (n : ℤ)
    (hB : ∀ p ∈ secantDomain I, B p.1 p.2 = A p.1 p.2 + 2 * π * n) : BankOffset k h pos I B e (C - n * period k) := by
  intro r F L α σ hr hc hi hd hL hα hLα hσ hm hF hBL
  have hcis : ∀ x : ℝ, cis (x - 2 * π * n) = cis x := fun x => by
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨-n, ?_⟩
    push_cast; ring
  have hO : IsOpen (Metric.ball (0 : ℂ) r ∩ H) := Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hV : points (win (Metric.ball (0 : ℂ) r ∩ H)) = Metric.ball (0 : ℂ) r ∩ H := hO.interior_eq
  have hs : Metric.ball (0 : ℂ) r ∩ H ⊆ halfBase r := fun z hz => ⟨by simpa using hz.1, le_of_lt hz.2⟩
  have h1 := hC r F (fun z w => L z w - 2 * π * n) (fun z => α z - 2 * π * n) σ hr hc hi hd
    ⟨hL.1.sub continuousOn_const, fun z hz w hw hzw => ⟨⟨(hL.2 z hz w hw hzw).1.1, by rw [hcis]; exact (hL.2 z hz w hw hzw).1.2⟩,
      congrArg (· - 2 * π * (n : ℝ)) (hL.2 z hz w hw hzw).2⟩⟩
    ⟨hα.1.sub continuousOn_const, fun z hz => ⟨(hα.2 z hz).1, by rw [hcis]; exact (hα.2 z hz).2⟩⟩
    (fun z hz => (hLα z hz).sub_const _) hσ hm hF fun x hx y hy hxy => by
      have h2 := hB (σ x, σ y) ⟨hσ hx, hσ hy, hxy⟩
      have h3 := hBL x hx y hy hxy
      simp only at h2
      linarith
  have h4 : coordField (win (Metric.ball 0 r ∩ H)) F α (chi k) h =
      shift (coordField (win (Metric.ball 0 r ∩ H)) F (fun z => α z - 2 * π * n) (chi k) h) (-(n * period k)) := by
    refine Lib.N79_1Fst.pullAdd_const (U := (⊤ : Window)) (f := F) (g := fun z => -chi k * (α z - 2 * π * n)) (by rw [hV]; exact hd) (by rw [hV]; exact hi.mono hs) (fun z _ => Set.mem_univ (F z))
      (by rw [hV]; exact continuousOn_const.mul (hα.1.sub continuousOn_const)) _ (fun z => ?_) h
    rw [period_eq]; ring
  rw [h4, show e.sign * lam k + (C - n * period k) = e.sign * lam k + C + -(n * period k) by ring]
  exact Lib.N62_8Fin.bv_shift h1

end MoT.Num
