import MoT.SfcCone
import IGBlueprint.Lib.CurveMeasCore

/-!
# Node 19.N19.5, helper: the increments of boundary length add up

On the event `GoodWalks γ h c S` and for three times `s, t, u ∈ S`,
`increment s u = increment s t + increment t u`.

Proof: the difference of lengths in (19.1) may be read at any common tail, since the two lengths agree on the identified
tails; and three walks of one colour have common tails at compatible positions, because a common tail after the positions
`p`, `q` restricts to a common tail after any later position of the second curve.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.CurveMeas
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5a
open MoT MoT.Sfc

/-! ### Common tails of curves -/

lemma cost_of_eq {f g : RawCurve} (h : Curve.ofRaw f = Curve.ofRaw g) : matchCost f g = 0 :=
  matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact h)

lemma aff_one {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (s : unitInterval) : (aff a 1 s : ℝ) = a + (1 - a) * s := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hm : a + (1 - a) * (s : ℝ) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · nlinarith [ha.1, ha.2]
    · nlinarith [ha.1, ha.2]
  rw [aff, projIcc_of_mem zero_le_one hm]

/-- The point `u + (1 - u) x` of the unit interval. -/
def lift (u x : unitInterval) : unitInterval :=
  ⟨u + (1 - u) * x, by
    have h0 := x.2.1
    have h1 := x.2.2
    have u0 := u.2.1
    have u1 := u.2.2
    constructor
    · nlinarith
    · nlinarith⟩

lemma le_lift (u x : unitInterval) : u ≤ lift u x := by
  show (u : ℝ) ≤ u + (1 - u) * x
  nlinarith [x.2.1, u.2.2]

/-- An order isomorphism of the unit interval that takes `u` to `v < 1` restricts to one from `[u,1]` to `[v,1]`; in
rescaled coordinates it is again an order isomorphism of the unit interval. -/
lemma exists_restrict (e : unitInterval ≃o unitInterval) {u v : unitInterval} (huv : e u = v) (hu : (u : ℝ) < 1)
    (hv : (v : ℝ) < 1) :
    ∃ f : unitInterval ≃o unitInterval, ∀ x, (e (lift u x) : ℝ) = v + (1 - v) * (f x) := by
  have hu' : 0 < 1 - (u : ℝ) := by linarith
  have hv' : 0 < 1 - (v : ℝ) := by linarith
  have hge : ∀ x, (v : ℝ) ≤ e (lift u x) := fun x => by
    have : e u ≤ e (lift u x) := e.monotone (le_lift u x)
    rw [huv] at this
    exact this
  have hmem : ∀ x, ((e (lift u x) : ℝ) - v) / (1 - v) ∈ Icc (0 : ℝ) 1 := fun x => by
    constructor
    · exact div_nonneg (by linarith [hge x]) hv'.le
    · rw [div_le_one hv']
      linarith [(e (lift u x)).2.2]
  let f : unitInterval → unitInterval := fun x => ⟨_, hmem x⟩
  have hf : StrictMono f := by
    intro x y hxy
    have h1 : lift u x < lift u y := by
      show (u : ℝ) + (1 - u) * x < u + (1 - u) * y
      have : (x : ℝ) < y := hxy
      nlinarith
    have h2 : (e (lift u x) : ℝ) < e (lift u y) := e.strictMono h1
    show ((e (lift u x) : ℝ) - v) / (1 - v) < ((e (lift u y) : ℝ) - v) / (1 - v)
    exact div_lt_div_of_pos_right (by linarith) hv'
  have hs : Function.Surjective f := by
    intro y
    set z := e.symm (lift v y) with hz
    have hzu : u ≤ z := by
      have : e.symm v ≤ e.symm (lift v y) := e.symm.monotone (le_lift v y)
      rwa [← huv, e.symm_apply_apply, huv] at this
    have hzr : (u : ℝ) ≤ z := hzu
    have hx : ((z : ℝ) - u) / (1 - u) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (by linarith) hu'.le
      · rw [div_le_one hu']
        linarith [z.2.2]
    refine ⟨⟨_, hx⟩, ?_⟩
    have hl : lift u ⟨_, hx⟩ = z := by
      apply Subtype.ext
      show (u : ℝ) + (1 - u) * (((z : ℝ) - u) / (1 - u)) = z
      rw [mul_div_cancel₀ _ hu'.ne']
      ring
    apply Subtype.ext
    show ((e (lift u ⟨_, hx⟩) : ℝ) - v) / (1 - v) = y
    rw [hl, hz, e.apply_symm_apply]
    show ((v : ℝ) + (1 - v) * y - v) / (1 - v) = y
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hv'.ne']
  refine ⟨StrictMono.orderIsoOfSurjective f hf hs, fun x => ?_⟩
  show (e (lift u x) : ℝ) = v + (1 - v) * (((e (lift u x) : ℝ) - v) / (1 - v))
  rw [mul_div_cancel₀ _ hv'.ne']
  ring

set_option maxHeartbeats 600000 in
/-- A common tail can be moved to any later position of the second curve. -/
lemma raw_tail_later (A B : RawCurve) {p q q' : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq0 : 0 ≤ q) (hqq : q ≤ q')
    (hq' : q' < 1) (h : matchCost (partOf A p 1) (partOf B q 1) = 0) :
    ∃ p' ∈ Icc p 1, matchCost (partOf A p' 1) (partOf B q' 1) = 0 := by
  have hq1 : q < 1 := lt_of_le_of_lt hqq hq'
  have hqm : q ∈ Icc (0 : ℝ) 1 := ⟨hq0, hq1.le⟩
  have hq'm : q' ∈ Icc (0 : ℝ) 1 := ⟨hq0.trans hqq, hq'.le⟩
  have hq1' : 0 < 1 - q := by linarith
  have hvm : (q' - q) / (1 - q) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) hq1'.le
    · rw [div_le_one hq1']; linarith
  set v : unitInterval := ⟨_, hvm⟩ with hvdef
  have hv1 : (v : ℝ) < 1 := by
    show (q' - q) / (1 - q) < 1
    rw [div_lt_one hq1']; linarith
  have hvq : q' = q + (1 - q) * v := by
    show q' = q + (1 - q) * ((q' - q) / (1 - q))
    rw [mul_div_cancel₀ _ hq1'.ne']; ring
  have hex : ∀ k : ℕ, ∃ e : unitInterval ≃o unitInterval, mc (partOf A p 1) (partOf B q 1) e < 1 / ((k : ℝ) + 1) :=
    fun k => exists_mc_lt (by rw [h]; positivity)
  choose e he using hex
  set u : ℕ → unitInterval := fun k => (e k).symm v with hudef
  have heu : ∀ k, e k (u k) = v := fun k => (e k).apply_symm_apply v
  have hu1 : ∀ k, (u k : ℝ) < 1 := by
    intro k
    rcases lt_or_eq_of_le (u k).2.2 with h1 | h1
    · exact h1
    · have htop : u k = ⊤ := Subtype.ext h1
      have : v = ⊤ := by rw [← heu k, htop, OrderIso.map_top]
      rw [this] at hv1
      exact absurd hv1 (lt_irrefl (1 : ℝ))
  obtain ⟨w, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := u) (fun k => mem_univ _)
  set p' : ℝ := p + (1 - p) * w with hp'
  have hp'I : p' ∈ Icc p 1 := by
    constructor
    · rw [hp']; nlinarith [hp.2, w.2.1]
    · rw [hp']; nlinarith [hp.2, w.2.2]
  have hp'm : p' ∈ Icc (0 : ℝ) 1 := ⟨hp.1.trans hp'I.1, hp'I.2⟩
  refine ⟨p', hp'I, le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)⟩
  rw [zero_add]
  have hg : Continuous fun z : unitInterval × unitInterval => sdist (A z.1) (A z.2) :=
    IGBlueprint.Lib.CurveRepMeasurable.continuous_sdist.comp
      ((A.continuous.comp continuous_fst).prodMk (A.continuous.comp continuous_snd))
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hg) (ε / 2) (by positivity)
  have h1 : ∀ᶠ k in atTop, dist (u (φ k)) w < δ := Metric.tendsto_nhds.1 hlim δ hδ
  have h2 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop).eventually (gt_mem_nhds (by positivity))
  obtain ⟨k, hk1, hk2⟩ := (h1.and h2).exists
  obtain ⟨f, hf⟩ := exists_restrict (e (φ k)) (heu (φ k)) (hu1 (φ k)) hv1
  refine (matchCost_le_mc _ _ f).trans (mc_le _ _ _ fun x => ?_)
  set y := lift (u (φ k)) x with hy
  have hB : aff q' 1 (f x) = aff q 1 (e (φ k) y) := by
    apply Subtype.ext
    rw [aff_one hq'm, aff_one hqm, hf x, hvq]
    ring
  have hA : dist (aff p' 1 x) (aff p 1 y) < δ := by
    refine lt_of_le_of_lt ?_ hk1
    show |(aff p' 1 x : ℝ) - aff p 1 y| ≤ |(u (φ k) : ℝ) - w|
    have hd : (aff p' 1 x : ℝ) - aff p 1 y = ((1 - p) * (1 - x)) * ((w : ℝ) - u (φ k)) := by
      rw [aff_one hp'm, aff_one hp]
      show p' + (1 - p') * x - (p + (1 - p) * ((u (φ k) : ℝ) + (1 - u (φ k)) * x)) = _
      rw [hp']; ring
    have hc0 : 0 ≤ (1 - p) * (1 - (x : ℝ)) := mul_nonneg (by linarith [hp.2]) (by linarith [x.2.2])
    have hc1 : (1 - p) * (1 - (x : ℝ)) ≤ 1 :=
      mul_le_one₀ (by linarith [hp.1]) (by linarith [x.2.2]) (by linarith [x.2.1])
    rw [hd, abs_mul, abs_of_nonneg hc0, abs_sub_comm (u (φ k) : ℝ)]
    exact mul_le_of_le_one_left (abs_nonneg _) hc1
  have hAs : sdist (A (aff p' 1 x)) (A (aff p 1 y)) < ε / 2 := by
    have := hunif (a := (aff p' 1 x, aff p 1 y)) (b := (aff p 1 y, aff p 1 y)) (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt hA hδ)
    rw [sdist_self, Real.dist_0_eq_abs] at this
    exact lt_of_le_of_lt (le_abs_self _) this
  have hmain : sdist (A (aff p 1 y)) (B (aff q 1 (e (φ k) y))) ≤ 1 / ((φ k : ℝ) + 1) :=
    (le_mc (partOf A p 1) (partOf B q 1) (e (φ k)) y).trans (he (φ k)).le
  show sdist (A (aff p' 1 x)) (B (aff q' 1 (f x))) ≤ ε
  rw [hB]
  calc sdist (A (aff p' 1 x)) (B (aff q 1 (e (φ k) y)))
      ≤ sdist (A (aff p' 1 x)) (A (aff p 1 y)) + sdist (A (aff p 1 y)) (B (aff q 1 (e (φ k) y))) :=
        sdist_triangle _ _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hAs.le (hmain.trans hk2.le)
    _ = ε := by ring

/-- The same for tail pairs of two curves that end at the same point and reach it only at their end. -/
lemma tail_later {a b : Curve} (ha : a.run 1 = pole) (hb : b.times pole = {1}) {p q q' : ℝ}
    (h : (p, q) ∈ a.tailPairs b) (hqq : q ≤ q') (hq' : q' < 1) :
    ∃ p' ∈ Ico p 1, (p', q') ∈ a.tailPairs b := by
  obtain ⟨hp, hq, he⟩ := h
  dsimp only at hp hq he
  rw [part_eq_partOf, part_eq_partOf] at he
  have hq'm : q' ∈ Icc (0 : ℝ) 1 := ⟨hq.1.le.trans hqq, hq'.le⟩
  obtain ⟨p', hp', hm⟩ := raw_tail_later a.rep b.rep ⟨hp.1.le, hp.2.le⟩ hq.1.le hqq hq' (cost_of_eq he)
  have heq : a.part p' 1 = b.part q' 1 := by
    rw [part_eq_partOf, part_eq_partOf]
    exact Quot.sound hm
  have hp'1 : p' < 1 := by
    rcases lt_or_eq_of_le hp'.2 with h1 | h1
    · exact h1
    · exfalso
      subst h1
      have hm' : matchCost (partOf b.rep q' 1) (partOf a.rep 1 1) = 0 := by
        apply cost_of_eq
        rw [← part_eq_partOf, ← part_eq_partOf]
        exact heq.symm
      obtain ⟨s, hs, -, -⟩ := IGBlueprint.Lib.CurveRepMeasurable.exists_match_point hm' 0
      have hb' : b.run q' = pole := by
        have e1 : (partOf b.rep q' 1) 0 = b.run q' := by
          have hz : aff q' 1 0 = ⟨q', hq'm⟩ := by
            apply Subtype.ext
            rw [aff_one hq'm]
            simp
          show b.rep (aff q' 1 0) = b.run q'
          rw [hz, Curve.run, dif_pos hq'm]
        have e2 : (partOf a.rep 1 1) s = a.run 1 := by
          have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
          have hz : aff 1 1 s = ⟨1, h1m⟩ := by
            apply Subtype.ext
            rw [aff_one h1m]
            simp
          show a.rep (aff 1 1 s) = a.run 1
          rw [hz, Curve.run, dif_pos h1m]
        rw [← e1, hs, e2, ha]
      have : q' ∈ b.times pole := ⟨hq'm, hb'⟩
      rw [hb] at this
      exact hq'.ne this
  exact ⟨p', ⟨hp'.1, hp'1⟩, ⟨lt_of_lt_of_le hp.1 hp'.1, hp'1⟩, ⟨lt_of_lt_of_le hq.1 hqq, hq'⟩, heq⟩

lemma tail_swap {a b : Curve} {p q : ℝ} (h : (p, q) ∈ a.tailPairs b) : (q, p) ∈ b.tailPairs a :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma tail_trans {a b c : Curve} {p q r : ℝ} (h : (p, q) ∈ a.tailPairs b) (h' : (q, r) ∈ b.tailPairs c) :
    (p, r) ∈ a.tailPairs c :=
  ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩

/-! ### Additivity of the increments -/

variable {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ}

lemma walk_ne (hG : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (i : Side) :
    walk (γ ^ 2) c s i ≠ walk (γ ^ 2) c t i := by
  intro he
  have h1 := (hG.ends s hs i).1
  have h2 := (hG.ends t ht i).1
  rw [he] at h1
  have h3 : c.η s = c.η t := by
    have : pt (c.η s) = pt (c.η t) := h1.symm.trans h2
    exact OnePoint.coe_injective this
  have h4 : s ∈ c.η ⁻¹' {c.η t} := h3
  rw [hG.single t ht] at h4
  exact hst h4

/-- (19.1) read at an arbitrary common tail instead of the merger. -/
theorem netLen_tail (hG : GoodWalks γ h c S) {s t : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hst : s ≠ t) (i : Side) {p q : ℝ}
    (hpq : (p, q) ∈ (walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i)) :
    netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c t i) =
      (wallLen γ h (walk (γ ^ 2) c s i) (Icc 0 p)).toReal -
        (wallLen γ h (walk (γ ^ 2) c t i) (Icc 0 q)).toReal := by
  have hm := hG.merge s hs t ht hst i
  have htails := hG.tails s hs t ht hst i (p, q) hpq
  have hcs := hG.common s hs i
  have hct := hG.common t ht i
  dsimp only at hm htails hcs hct
  have hle := hm.2 hpq
  have hmm := hm.1
  rw [netLen, if_neg (walk_ne hG hs ht hst i)]
  set A := walk (γ ^ 2) c s i with hA
  set B := walk (γ ^ 2) c t i with hB
  have split : ∀ (ν : Measure ℝ), (∀ a, ν {a} = 0) → (∀ b < 1, ν (Iic b) < ⊤) → ∀ m x : ℝ, 0 ≤ m → m ≤ x → x < 1 →
      (ν (Icc 0 x)).toReal = (ν (Icc 0 m)).toReal + (ν (Icc m x)).toReal := by
    intro ν hat hfin m x hm0 hmx hx
    have hfin' : ∀ T : Set ℝ, T ⊆ Iic x → ν T ≠ ⊤ := fun T hT =>
      (lt_of_le_of_lt (measure_mono hT) (hfin x hx)).ne
    have hIoc : ν (Ioc m x) = ν (Icc m x) := by
      refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
      have : Icc m x ⊆ {m} ∪ Ioc m x := by
        intro y hy
        rcases lt_or_eq_of_le hy.1 with h1 | h1
        · exact Or.inr ⟨h1, hy.2⟩
        · exact Or.inl h1.symm
      refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
      rw [hat, zero_add]
    have hu : Icc (0 : ℝ) m ∪ Ioc m x = Icc 0 x := Icc_union_Ioc_eq_Icc hm0 hmx
    have hd : Disjoint (Icc (0 : ℝ) m) (Ioc m x) :=
      Set.disjoint_left.2 fun y hy hy' => not_lt.2 hy.2 hy'.1
    rw [← hu, measure_union hd measurableSet_Ioc, hIoc,
      ENNReal.toReal_add (hfin' _ fun y hy => hy.2.trans hmx) (hfin' _ fun y hy => hy.2)]
  have e1 := split (wallLen γ h A) hcs.2.1 hcs.2.2.2.1 (A.merger B).1 p hmm.1.1.le hle.1 hpq.1.2
  have e2 := split (wallLen γ h B) hct.2.1 hct.2.2.2.1 (A.merger B).2 q hmm.2.1.1.le hle.2 hpq.2.1.2
  rw [e1, e2, htails]
  ring

/-- **The increments add up.** -/
theorem increment_add (hG : GoodWalks γ h c S) {s t u : ℝ} (hs : s ∈ S) (ht : t ∈ S) (hu : u ∈ S) (i : Side) :
    increment γ h c i s u = increment γ h c i s t + increment γ h c i t u := by
  by_cases hst : s = t
  · subst hst; rw [increment_self, zero_add]
  by_cases htu : t = u
  · subst htu; rw [increment_self, add_zero]
  unfold increment
  have hmS := hG.merge t ht s hs (Ne.symm hst) i
  have hmU := hG.merge u hu t ht (Ne.symm htu) i
  dsimp only at hmS hmU
  by_cases hsu : s = u
  · subst hsu
    have h1 := hmS.1
    rw [netLen_tail hG ht hs (Ne.symm hst) i h1, netLen_tail hG hs ht hst i (tail_swap h1)]
    have h0 : netLen γ h (walk (γ ^ 2) c s i) (walk (γ ^ 2) c s i) = 0 := if_pos rfl
    rw [h0]; ring
  -- common tails at compatible positions
  have key : ∃ P Q R : ℝ, (P, Q) ∈ (walk (γ ^ 2) c u i).tailPairs (walk (γ ^ 2) c t i) ∧
      (Q, R) ∈ (walk (γ ^ 2) c t i).tailPairs (walk (γ ^ 2) c s i) := by
    have h1 := hmU.1
    have h2 := hmS.1
    set p1 := ((walk (γ ^ 2) c u i).merger (walk (γ ^ 2) c t i)).1 with hp1
    set q1 := ((walk (γ ^ 2) c u i).merger (walk (γ ^ 2) c t i)).2 with hq1
    set q2 := ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c s i)).1 with hq2
    set r2 := ((walk (γ ^ 2) c t i).merger (walk (γ ^ 2) c s i)).2 with hr2
    have h1' : (p1, q1) ∈ (walk (γ ^ 2) c u i).tailPairs (walk (γ ^ 2) c t i) := h1
    have h2' : (q2, r2) ∈ (walk (γ ^ 2) c t i).tailPairs (walk (γ ^ 2) c s i) := h2
    have fin : ∀ x ∈ S, (walk (γ ^ 2) c x i).run 1 = pole := fun x hx => (hG.ends x hx i).2.1
    have tim : ∀ x ∈ S, (walk (γ ^ 2) c x i).times pole = {1} := fun x hx => (hG.ends x hx i).2.2
    rcases le_total q1 q2 with hle | hle
    · obtain ⟨p', -, hp'⟩ := tail_later (fin u hu) (tim t ht) h1' hle h2'.1.2
      exact ⟨p', q2, r2, hp', h2'⟩
    · obtain ⟨r', -, hr'⟩ := tail_later (fin s hs) (tim t ht) (tail_swap h2') hle h1'.2.1.2
      exact ⟨p1, q1, r', h1', tail_swap hr'⟩
  obtain ⟨P, Q, R, hPQ, hQR⟩ := key
  rw [netLen_tail hG hu hs (Ne.symm hsu) i (tail_trans hPQ hQR),
    netLen_tail hG ht hs (Ne.symm hst) i hQR, netLen_tail hG hu ht (Ne.symm htu) i hPQ]
  ring

end MoT.Pf.S19_N5a

