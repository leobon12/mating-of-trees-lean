import MoT.Pf.S27_F5

/-!
# 27.F7, deterministic half

For a good path: when a point of the looptree has only one contour time (a time at which the path is continuous and falls below
its value on both sides; the point at a passage time which the path reaches strictly from above), and the measurable form of the
first property.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_F7a

open MoT.Lev MoT.Pf.S27_F5

variable {x : ℝ≥0 → ℝ}

/-! ## The dyadic grid -/

/-- The smallest point of the grid of mesh `2^{-n}` at or after `t`. -/
def dyUp (n : ℕ) (t : ℝ≥0) : ℝ≥0 := (⌈t * 2 ^ n⌉₊ : ℝ≥0) / 2 ^ n

lemma le_dyUp (n : ℕ) (t : ℝ≥0) : t ≤ dyUp n t := by
  rw [dyUp, le_div_iff₀ (by positivity)]
  exact Nat.le_ceil _

lemma tendsto_dyUp (t : ℝ≥0) : Tendsto (fun n => dyUp n t) atTop (𝓝 t) := by
  have h1 : Tendsto (fun n : ℕ => t + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 t) := by
    simpa using tendsto_const_nhds.add
      (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0) < 1 from NNReal.half_lt_self one_ne_zero))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun n => le_dyUp n t) fun n => ?_
  have h2 : (0 : ℝ≥0) < 2 ^ n := by positivity
  show dyUp n t ≤ t + (1 / 2 : ℝ≥0) ^ n
  rw [dyUp, div_le_iff₀ h2, add_mul, div_pow, one_pow, one_div_mul_cancel h2.ne']
  exact (Nat.ceil_lt_add_one zero_le).le

lemma exists_dyadic_btwn {a b : ℝ≥0} (hab : a < b) :
    ∃ p : ℕ × ℕ, a < (p.1 : ℝ≥0) / 2 ^ p.2 ∧ (p.1 : ℝ≥0) / 2 ^ p.2 < b := by
  obtain ⟨m, h1, h2⟩ := exists_between hab
  obtain ⟨n, hn⟩ := ((tendsto_dyUp m).eventually (eventually_lt_nhds h2)).exists
  exact ⟨(⌈m * 2 ^ n⌉₊, n), h1.trans_le (le_dyUp n m), hn⟩

/-! ## Equal points -/

lemma contour_eq_iff (hx : IsGoodPath x) {s t : ℝ≥0} (hst : s < t) :
    contour x s = contour x t ↔ Function.leftLim x s = Function.leftLim x t ∧ Function.leftLim x t = infOn x s t := by
  rw [← dist_eq_zero, dist_contour hx]
  exact f5_zero hx hst

/-- A time at which the path is continuous, with smaller values arbitrarily close on both sides. -/
def Fix (x : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  Function.leftLim x t = x t ∧ (∀ s < t, infOn x s t < x t) ∧ ∀ u, t < u → infOn x t u < x t

lemma only_time (hx : IsGoodPath x) {t : ℝ≥0} (ht : 0 < t) (h : Fix x t) :
    (∀ s, contour x s = contour x t → s = t) ∧ ∀ y : ℝ, 0 ≤ y → contour x t ≠ linePt x y := by
  obtain ⟨hc, hl, hr⟩ := h
  have one : ∀ s, contour x s = contour x t → s = t := by
    intro s hs
    rcases lt_trichotomy s t with hlt | heq | hgt
    · have e := (contour_eq_iff hx hlt).1 hs
      exact absurd (hl s hlt) (by rw [← e.2, hc]; exact lt_irrefl _)
    · exact heq
    · have e := (contour_eq_iff hx hgt).1 hs.symm
      exact absurd (hr s hgt) (by rw [← e.2, ← e.1, hc]; exact lt_irrefl _)
  refine ⟨one, fun y hy hcon => ?_⟩
  have e := one (lineTime x y) hcon.symm
  obtain ⟨-, h1, h2⟩ := lineTime_spec hx hy
  rw [e] at h1 h2
  exact absurd (hl 0 ht) (by rw [h1, h2]; exact lt_irrefl _)

/-! ## Strict passage times -/

/-- The level `c` is reached at `σ`, strictly from above since `a`, and the path goes below it immediately after. -/
structure Passage (x : ℝ≥0 → ℝ) (a σ : ℝ≥0) (c : ℝ) : Prop where
  lt : a < σ
  eq : x σ = c
  above : ∀ u ∈ Ico a σ, c < x u
  fall : ∀ u, σ < u → infOn x σ u < c

lemma Passage.leftLim_eq (hx : IsGoodPath x) {a σ : ℝ≥0} {c : ℝ} (h : Passage x a σ c) : Function.leftLim x σ = c :=
  le_antisymm (h.eq ▸ leftLim_le hx σ) (le_leftLim hx h.lt fun v hv => (h.above v hv).le)

lemma Passage.sInf_eq (hx : IsGoodPath x) {a σ : ℝ≥0} {c : ℝ} (h : Passage x a σ c) : sInf {t | a ≤ t ∧ x t < c} = σ := by
  have near : ∀ u, σ < u → ∃ t ∈ {t | a ≤ t ∧ x t < c}, t < u := by
    intro u hu
    obtain ⟨m, hm1, hm2⟩ := exists_between hu
    have h1 := h.fall m hm1
    obtain ⟨_, ⟨t, ht, rfl⟩, htc⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 hm1.le).image x) h1
    exact ⟨t, ⟨h.lt.le.trans ht.1, htc⟩, ht.2.trans_lt hm2⟩
  have hne : {t | a ≤ t ∧ x t < c}.Nonempty := by
    obtain ⟨u, hu⟩ := exists_gt σ
    obtain ⟨t, ht, -⟩ := near u hu
    exact ⟨t, ht⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne (fun t ht => ?_) near
  by_contra hcon
  exact absurd (h.above t ⟨ht.1, not_le.1 hcon⟩) (not_lt.2 ht.2.le)

/-- The other contour times of the point at a strict passage time. -/
lemma Passage.contact (hx : IsGoodPath x) {a σ : ℝ≥0} {c : ℝ} (h : Passage x a σ c) {s : ℝ≥0}
    (hs : contour x s = contour x σ) :
    s = σ ∨ (s = a ∧ Function.leftLim x a = c) ∨ (s < a ∧ infOn x s σ = c ∧ Function.leftLim x s = c) := by
  have hσ := h.leftLim_eq hx
  rcases lt_trichotomy s σ with hlt | heq | hgt
  · have e := (contour_eq_iff hx hlt).1 hs
    have e1 : Function.leftLim x s = c := e.1.trans hσ
    have e2 : infOn x s σ = c := e.2.symm.trans hσ
    rcases lt_trichotomy s a with hsa | hsa | hsa
    · exact Or.inr (Or.inr ⟨hsa, e2, e1⟩)
    · exact Or.inr (Or.inl ⟨hsa, hsa ▸ e1⟩)
    · exfalso
      have habove := h.above s ⟨hsa.le, hlt⟩
      have hj : s ∈ jumps x := by
        show 0 < x s - Function.leftLim x s
        rw [e1]
        linarith
      have h1 := hx.strict s hj a hsa
      rw [e1] at h1
      refine absurd h1 (not_lt.2 (le_csInf ((nonempty_Ico.2 hsa).image x) (forall_mem_image.2 fun u hu => ?_)))
      exact (h.above u ⟨hu.1, hu.2.trans hlt⟩).le
  · exact Or.inl heq
  · exfalso
    have e := (contour_eq_iff hx hgt).1 hs.symm
    have h1 := h.fall s hgt
    rw [← e.2, ← e.1, hσ] at h1
    exact lt_irrefl _ h1

/-! ## The line -/

lemma line_of_passage (hx : IsGoodPath x) {y : ℝ} (hy : 0 < y) {σ : ℝ≥0} (h : Passage x 0 σ (-y)) :
    ∀ s, contour x s = linePt x y → s = lineTime x y := by
  have e : lineTime x y = σ := by
    have := h.sInf_eq hx
    simpa [lineTime] using this
  intro s hs
  rw [linePt, e] at hs
  rw [e]
  rcases h.contact hx hs with h1 | ⟨-, h2⟩ | ⟨h3, -⟩
  · exact h1
  · rw [leftLim_zero, hx.zero] at h2
    linarith
  · exact absurd h3 (not_lt.2 zero_le)

/-! ## The circles -/

lemma jump_add_leftLim (x : ℝ≥0 → ℝ) (r : ℝ≥0) : Function.leftLim x r + jump x r = x r := by
  unfold jump
  ring

lemma circle_of_passage (hx : IsGoodPath x) {r σ : ℝ≥0} {h : ℝ} (hr : r ∈ jumps x) (h0 : 0 ≤ h) (hl : h < jump x r)
    (H : Passage x r σ (Function.leftLim x r + h)) :
    circleTime x r h = σ ∧ ∀ s, contour x s = contour x σ → s = σ ∨ (s = r ∧ h = 0) := by
  refine ⟨H.sInf_eq hx, fun s hs => ?_⟩
  rcases H.contact hx hs with h1 | ⟨h2, h3⟩ | ⟨h4, h5, h6⟩
  · exact Or.inl h1
  · exact Or.inr ⟨h2, by linarith⟩
  · exfalso
    have h7 := infOn_le_leftLim hx h4 H.lt.le
    rw [h5] at h7
    have hh : h = 0 := le_antisymm (by linarith) h0
    have h8 := hx.strict r hr s h4
    refine absurd h8 (not_lt.2 (le_csInf ((nonempty_Ico.2 h4).image x) (forall_mem_image.2 fun u hu => ?_)))
    have := infOn_le hx (s := s) (t := σ) hu.1 (hu.2.le.trans H.lt.le)
    rw [h5] at this
    linarith

lemma root_of_passage (hx : IsGoodPath x) {r σ : ℝ≥0} (hr : r ∈ jumps x) (H : Passage x r σ (Function.leftLim x r)) :
    r ≠ circleTime x r 0 ∧ {s | contour x s = contour x r} = {r, circleTime x r 0} := by
  have H' : Passage x r σ (Function.leftLim x r + 0) := by rwa [add_zero]
  obtain ⟨e, hcon⟩ := circle_of_passage hx hr le_rfl hr H'
  have hrσ : contour x r = contour x σ := by
    refine (contour_eq_iff hx H.lt).2 ⟨(H.leftLim_eq hx).symm, ?_⟩
    rw [H.leftLim_eq hx]
    refine le_antisymm (le_infOn H.lt.le fun u hu => ?_) (H.eq ▸ infOn_le hx H.lt.le le_rfl)
    rcases hu.2.lt_or_eq with h | h
    · exact (H.above u ⟨hu.1, h⟩).le
    · rw [h, H.eq]
  refine ⟨e ▸ H.lt.ne, ?_⟩
  rw [e]
  ext s
  constructor
  · intro hs
    rcases hcon s (hs.trans hrσ) with h | ⟨h, -⟩
    · exact Or.inr h
    · exact Or.inl h
  · rintro (h | h)
    · rw [h]; rfl
    · show contour x s = contour x r
      rw [show s = σ from h, hrσ]

/-- Heights strictly inside a circle: the point has one contour time and is off the line, except for countably many. -/
lemma circle_points (hx : IsGoodPath x) {r : ℝ≥0} (hr : r ∈ jumps x) :
    ∀ᵐ h ∂(volume : Measure ℝ).restrict (Icc 0 (jump x r)),
      (∀ s, contour x s = circlePt x r h → s = circleTime x r h) ∧
        ∀ y : ℝ, 0 ≤ y → circlePt x r h ≠ linePt x y := by
  set B : Set ℝ := range fun q : ℕ × ℕ => infOn x r ((q.1 : ℝ≥0) / 2 ^ q.2) - Function.leftLim x r with hB
  have hBc : ({0, jump x r} ∪ B : Set ℝ).Countable := ((toFinite _).countable).union (countable_range _)
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae (hBc.ae_notMem volume)] with h hh hnot
  simp only [mem_union, mem_insert_iff, mem_singleton_iff, not_or] at hnot
  obtain ⟨⟨hne0, hnel⟩, hnB⟩ := hnot
  have h0 : 0 < h := lt_of_le_of_ne hh.1 (Ne.symm hne0)
  have hl : h < jump x r := lt_of_le_of_ne hh.2 hnel
  obtain ⟨-, hrσ, heq, hinf⟩ := circleTime_spec hx hh
  set σ := circleTime x r h with hσ
  set c := Function.leftLim x r + h with hc
  have hxr : c < x r := by
    have := jump_add_leftLim x r
    linarith
  have hlt : r < σ := by
    refine lt_of_le_of_ne hrσ fun e => ?_
    rw [← e] at heq
    linarith
  have H : Passage x r σ c := by
    refine ⟨hlt, heq, fun u hu => ?_, fun u hu => ?_⟩
    · have hcu : c ≤ x u := hinf ▸ infOn_le hx hu.1 hu.2.le
      refine lt_of_le_of_ne hcu fun e => hnB ?_
      -- the level is then the infimum up to a dyadic time
      obtain ⟨q, hq1, hq2⟩ := exists_dyadic_btwn hu.2
      refine ⟨q, ?_⟩
      have h1 : infOn x r ((q.1 : ℝ≥0) / 2 ^ q.2) = c := by
        refine le_antisymm (e ▸ infOn_le hx hu.1 hq1.le) (le_infOn (hu.1.trans hq1.le) fun v hv => ?_)
        exact hinf ▸ infOn_le hx hv.1 (hv.2.trans hq2.le)
      simp only [h1, hc]
      ring
    · have hne : {t | r ≤ t ∧ x t < c}.Nonempty := (circleTime_spec hx hh).1
      obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne (show sInf {t | r ≤ t ∧ x t < c} < u from hu)
      have hσt : σ ≤ t := csInf_le (OrderBot.bddBelow _) ht
      exact (infOn_le hx hσt htu.le).trans_lt ht.2
  have hcon := (circle_of_passage hx hr h0.le hl H).2
  have one : ∀ s, contour x s = contour x σ → s = σ := by
    intro s hs
    rcases hcon s hs with h | ⟨-, h⟩
    · exact h
    · exact absurd h h0.ne'
  refine ⟨one, fun y hy hcontra => ?_⟩
  have e := one (lineTime x y) hcontra.symm
  obtain ⟨-, h1, h2⟩ := lineTime_spec hx hy
  rw [e] at h1 h2
  have h3 := infOn_le_leftLim hx (s := 0) (t := σ) (jump_pos_time hr) hlt.le
  rw [h2, ← h1, heq] at h3
  linarith

/-! ## Obtaining a strict passage from the fall at the limit of the passage times just above the level -/

lemma passage_of_fall (hx : IsGoodPath x) {R : ℝ≥0} {c : ℝ} (hc : c < x R)
    (hfall : ∀ u, (⨆ n : ℕ, sInf {t | R ≤ t ∧ x t < c + 1 / (n + 1)}) < u →
      infOn x (⨆ n : ℕ, sInf {t | R ≤ t ∧ x t < c + 1 / (n + 1)}) u
        < x (⨆ n : ℕ, sInf {t | R ≤ t ∧ x t < c + 1 / (n + 1)})) :
    Passage x R (⨆ n : ℕ, sInf {t | R ≤ t ∧ x t < c + 1 / (n + 1)}) c := by
  set τ : ℕ → ℝ≥0 := fun n => sInf {t | R ≤ t ∧ x t < c + 1 / (n + 1)} with hτ
  set T := ⨆ n, τ n with hT
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n => by positivity
  have hne : ∀ b : ℝ, {t | R ≤ t ∧ x t < b}.Nonempty := by
    intro b
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := not_bddBelow_iff.1 hx.unbdd (min b (infOn x 0 R))
    refine ⟨t, ?_, ht.trans_le (min_le_left _ _)⟩
    by_contra h
    exact absurd (infOn_le hx zero_le (not_le.1 h).le) (not_le.2 (ht.trans_le (min_le_right _ _)))
  have hbdd : BddAbove (range τ) := by
    obtain ⟨t, ht⟩ := hne c
    refine ⟨t, forall_mem_range.2 fun n => csInf_le (OrderBot.bddBelow _) ⟨ht.1, ?_⟩⟩
    have := hpos n
    linarith [ht.2]
  have hmono : Monotone τ := by
    intro m n hmn
    refine csInf_le_csInf (OrderBot.bddBelow _) (hne _) fun t ht => ⟨ht.1, ht.2.trans_le ?_⟩
    have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := by gcongr
    linarith
  have hτT : ∀ n, τ n ≤ T := fun n => le_ciSup hbdd n
  have hlow : ∀ n, ∀ u ∈ Ico R (τ n), c + 1 / (n + 1) ≤ x u := by
    intro n u hu
    by_contra h
    exact absurd (csInf_le (OrderBot.bddBelow _) (show u ∈ {t | R ≤ t ∧ x t < c + 1 / (n + 1)} from
      ⟨hu.1, not_le.1 h⟩)) (not_le.2 hu.2)
  have hRτ : ∀ n, R ≤ τ n := fun n => le_csInf (hne _) fun t ht => ht.1
  -- the levels below the value at `R` are attained
  have hatt : ∀ n : ℕ, c + 1 / (n + 1) ≤ x R → x (τ n) = c + 1 / (n + 1) := fun n hn => (passage hx R _ hn).2.2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, c + 1 / (N + 1) ≤ x R := by
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (sub_pos.2 hc)
    exact ⟨N, by linarith⟩
  have hNle : ∀ n, N ≤ n → c + 1 / (n + 1) ≤ x R := by
    intro n hn
    have : (1 : ℝ) / (n + 1) ≤ 1 / (N + 1) := by gcongr
    linarith
  have habove : ∀ u ∈ Ico R T, c < x u := by
    intro u hu
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup hu.2
    have := hlow n u ⟨hu.1, hn⟩
    linarith [hpos n]
  have hstrict : ∀ n, N ≤ n → τ n < T := by
    intro n hn
    refine lt_of_le_of_ne (hτT n) fun e => ?_
    have h1 : τ (n + 1) = T := le_antisymm (hτT _) (e ▸ hmono (Nat.le_succ n))
    have h2 := hatt n (hNle n hn)
    have h3 := hatt (n + 1) (hNle _ (hn.trans (Nat.le_succ n)))
    rw [h1, ← e, h2] at h3
    have h4 : (1 : ℝ) / (((n + 1 : ℕ) : ℝ) + 1) < 1 / (n + 1) := by
      apply one_div_lt_one_div_of_lt (by positivity)
      push_cast
      linarith
    linarith
  have hRT : R < T := (hRτ N).trans_lt (hstrict N le_rfl)
  have hleft : Function.leftLim x T = c := by
    refine le_antisymm ?_ (le_leftLim hx hRT fun v hv => (habove v hv).le)
    have h1 : Tendsto τ atTop (𝓝[<] T) := by
      refine tendsto_nhdsWithin_iff.2 ⟨tendsto_atTop_ciSup hmono hbdd, ?_⟩
      exact eventually_atTop.2 ⟨N, hstrict⟩
    have h2 := (tendsto_left hx T).comp h1
    have h3 : Tendsto (fun n : ℕ => c + 1 / ((n : ℝ) + 1)) atTop (𝓝 c) := by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine le_of_tendsto_of_tendsto h2 h3 (eventually_atTop.2 ⟨N, fun n hn => ?_⟩)
    exact (hatt n (hNle n hn)).le
  have heq : x T = c := by
    refine le_antisymm (le_of_not_gt fun h => ?_) (hleft ▸ leftLim_le hx T)
    have hj : T ∈ jumps x := by
      show 0 < x T - Function.leftLim x T
      rw [hleft]
      linarith
    have h1 := hx.strict T hj R hRT
    rw [hleft] at h1
    exact absurd h1 (not_lt.2 (le_csInf ((nonempty_Ico.2 hRT).image x) (forall_mem_image.2 fun u hu => (habove u hu).le)))
  exact ⟨hRT, heq, habove, fun u hu => heq ▸ hfall u hu⟩

/-! ## The measurable form of `Fix` -/

/-- The value at `t` read from the values at dyadic times. -/
def ev (f : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limsup (fun n => f (dyUp n t)) atTop

def Reg (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  (∀ k : ℕ, ∃ m : ℕ, ∀ p : ℕ × ℕ, (p.1 : ℝ≥0) / 2 ^ p.2 < t → t < (p.1 : ℝ≥0) / 2 ^ p.2 + 1 / (m + 1) →
      |f ((p.1 : ℝ≥0) / 2 ^ p.2) - ev f t| ≤ 1 / (k + 1)) ∧
    (∀ p : ℕ × ℕ, (p.1 : ℝ≥0) / 2 ^ p.2 < t → ∃ p' : ℕ × ℕ, (p.1 : ℝ≥0) / 2 ^ p.2 ≤ (p'.1 : ℝ≥0) / 2 ^ p'.2 ∧
      (p'.1 : ℝ≥0) / 2 ^ p'.2 < t ∧ f ((p'.1 : ℝ≥0) / 2 ^ p'.2) < ev f t) ∧
    ∀ p : ℕ × ℕ, t < (p.1 : ℝ≥0) / 2 ^ p.2 → ∃ p' : ℕ × ℕ, t < (p'.1 : ℝ≥0) / 2 ^ p'.2 ∧
      (p'.1 : ℝ≥0) / 2 ^ p'.2 < (p.1 : ℝ≥0) / 2 ^ p.2 ∧ f ((p'.1 : ℝ≥0) / 2 ^ p'.2) < ev f t

lemma measurable_eval_dyUp (n : ℕ) : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => q.1 (dyUp n q.2) := by
  have h1 : Measurable fun w : (ℝ≥0 → ℝ) × ℕ => w.1 ((w.2 : ℝ≥0) / 2 ^ n) :=
    measurable_from_prod_countable_left fun k => measurable_pi_apply ((k : ℝ≥0) / 2 ^ n)
  have h2 : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => ⌈q.2 * 2 ^ n⌉₊ :=
    Nat.measurable_ceil.comp (measurable_snd.mul_const _)
  exact h1.comp (measurable_fst.prodMk h2)

lemma measurable_ev : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => ev q.1 q.2 :=
  Measurable.limsup fun n => measurable_eval_dyUp n

lemma measurableSet_reg : MeasurableSet {q : (ℝ≥0 → ℝ) × ℝ≥0 | Reg q.1 q.2} := by
  have he : ∀ d : ℝ≥0, Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => q.1 d := fun d => (measurable_pi_apply d).comp measurable_fst
  have hlt : ∀ d : ℝ≥0, Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => d < q.2 := fun d =>
    measurableSet_setOfPred.1 (measurableSet_lt measurable_const measurable_snd)
  have hgt : ∀ d : ℝ≥0, Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => q.2 < d := fun d =>
    measurableSet_setOfPred.1 (measurableSet_lt measurable_snd measurable_const)
  have hf : ∀ d : ℝ≥0, Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => q.1 d < ev q.1 q.2 := fun d =>
    measurableSet_setOfPred.1 (measurableSet_lt (he d) measurable_ev)
  refine measurableSet_setOfPred.2 (Measurable.and ?_ (Measurable.and ?_ ?_))
  · refine Measurable.forall fun k => Measurable.exists fun m => Measurable.forall fun p =>
      (hlt _).imp (Measurable.imp ?_ ?_)
    · exact measurableSet_setOfPred.1 (measurableSet_lt measurable_snd measurable_const)
    · exact measurableSet_setOfPred.1 (measurableSet_le ((he _).sub measurable_ev).norm measurable_const)
  · exact Measurable.forall fun p => (hlt _).imp (Measurable.exists fun p' => measurable_const.and ((hlt _).and (hf _)))
  · exact Measurable.forall fun p => (hgt _).imp (Measurable.exists fun p' => (hgt _).and (measurable_const.and (hf _)))

lemma tendsto_eval_dyUp {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) : Tendsto (fun n => f (dyUp n t)) atTop (𝓝 (f t)) := by
  have h1 : ContinuousWithinAt f (Ici t) t := continuousWithinAt_Ioi_iff_Ici.1 (hf.isRightContinuous t)
  exact h1.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tendsto_dyUp t, Eventually.of_forall fun n => le_dyUp n t⟩)

lemma ev_eq {f : ℝ≥0 → ℝ} (hf : IsCadlag f) (t : ℝ≥0) : ev f t = f t := (tendsto_eval_dyUp hf t).limsup_eq

/-- A dyadic time in `(u, b)` where the value is below a number above the value at `u`. -/
lemma exists_dyadic_near {f : ℝ≥0 → ℝ} (hf : IsCadlag f) {u b : ℝ≥0} {c : ℝ} (hub : u < b) (hc : f u < c) :
    ∃ p : ℕ × ℕ, u ≤ (p.1 : ℝ≥0) / 2 ^ p.2 ∧ (p.1 : ℝ≥0) / 2 ^ p.2 < b ∧ f ((p.1 : ℝ≥0) / 2 ^ p.2) < c := by
  obtain ⟨n, h1, h2⟩ := (((tendsto_dyUp u).eventually (eventually_lt_nhds hub)).and
    ((tendsto_eval_dyUp hf u).eventually (eventually_lt_nhds hc))).exists
  exact ⟨(⌈u * 2 ^ n⌉₊, n), le_dyUp n u, h1, h2⟩

lemma reg_iff_fix (hx : IsGoodPath x) {t : ℝ≥0} (ht : 0 < t) : Reg x t ↔ Fix x t := by
  have hev := ev_eq hx.cadlag t
  have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
  unfold Reg Fix
  rw [hev]
  refine and_congr ?_ (and_congr ?_ ?_)
  · constructor
    · intro h
      refine leftLim_eq_of_tendsto (Metric.tendsto_nhds.2 fun ε hε => ?_)
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
      obtain ⟨m, hm⟩ := h k
      have hpos : (0 : ℝ≥0) < 1 / (m + 1) := by positivity
      have h1 : ∀ᶠ u in 𝓝[<] t, t < u + 1 / (m + 1) := by
        have : Tendsto (fun u : ℝ≥0 => u + 1 / (m + 1)) (𝓝[<] t) (𝓝 (t + 1 / (m + 1))) :=
          (tendsto_id.mono_left nhdsWithin_le_nhds).add_const _
        exact this.eventually (eventually_gt_nhds (lt_add_of_pos_right t hpos))
      filter_upwards [h1, self_mem_nhdsWithin] with u hu (hut : u < t)
      rw [Real.dist_eq]
      refine lt_of_le_of_lt ?_ hk
      have hlim : Tendsto (fun n => |x (dyUp n u) - x t|) atTop (𝓝 |x u - x t|) :=
        ((tendsto_eval_dyUp hx.cadlag u).sub_const _).abs
      refine le_of_tendsto hlim ?_
      filter_upwards [(tendsto_dyUp u).eventually (eventually_lt_nhds hut)] with n hn
      exact hm (⌈u * 2 ^ n⌉₊, n) hn (hu.trans_le (add_le_add (le_dyUp n u) le_rfl))
    · intro h k
      have h1 : Tendsto x (𝓝[<] t) (𝓝 (x t)) := h ▸ tendsto_left hx t
      have h2 := Metric.tendsto_nhds.1 h1 (1 / (k + 1)) (by positivity)
      obtain ⟨l, hl, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 h2
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show (0 : ℝ) < t - l from sub_pos.2 (NNReal.coe_lt_coe.2 hl))
      refine ⟨m, fun p hp1 hp2 => ?_⟩
      have h3 : l < (p.1 : ℝ≥0) / 2 ^ p.2 := by
        have h4 := NNReal.coe_lt_coe.2 hp2
        rw [← NNReal.coe_lt_coe]
        push_cast at h4 ⊢
        linarith
      have := hsub ⟨h3, hp1⟩
      rw [mem_ofPred_eq, Real.dist_eq] at this
      exact this.le
  · constructor
    · intro h s hs
      obtain ⟨q, hq1, hq2⟩ := exists_dyadic_btwn hs
      obtain ⟨p', h1, h2, h3⟩ := h q hq2
      exact (infOn_le hx (hq1.le.trans h1) h2.le).trans_lt h3
    · intro h p hp
      obtain ⟨_, ⟨u, hu, rfl⟩, huc⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 hp.le).image x) (h _ hp)
      have hut : u < t := lt_of_le_of_ne hu.2 fun e => by
        rw [e] at huc
        exact lt_irrefl _ huc
      obtain ⟨p', h1, h2, h3⟩ := exists_dyadic_near hx.cadlag hut huc
      exact ⟨p', hu.1.trans h1, h2, h3⟩
  · constructor
    · intro h u hu
      obtain ⟨q, hq1, hq2⟩ := exists_dyadic_btwn hu
      obtain ⟨p', h1, h2, h3⟩ := h q hq1
      exact (infOn_le hx h1.le (h2.le.trans hq2.le)).trans_lt h3
    · intro h p hp
      obtain ⟨m, hm1, hm2⟩ := exists_between hp
      obtain ⟨_, ⟨u, hu, rfl⟩, huc⟩ := exists_lt_of_csInf_lt ((nonempty_Icc.2 hm1.le).image x) (h m hm1)
      have htu : t < u := lt_of_le_of_ne hu.1 fun e => by
        rw [← e] at huc
        exact lt_irrefl _ huc
      obtain ⟨p', h1, h2, h3⟩ := exists_dyadic_near hx.cadlag (hu.2.trans_lt hm2) huc
      exact ⟨p', htu.trans_le h1, h2, h3⟩

end MoT.Pf.S27_F7a
