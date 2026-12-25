import MoT.Num.N24_9Order
import IGBlueprint.Lib.N59_2MobiusSphere
import IGBlueprint.Lib.N29_13FinGap

/-!
# 24.9: the turns of the arms in two half-planes

`mob_turn`: the turn of a curve about `p` and the turn of its image under a real Möbius map differ by a function `hh` of the two ends only. `colour`: take two arms of one colour in one sample and the
corresponding arms in another sample, with the same prefixes and with common tails in each sample (`Rel`); then the difference of the turns of the two arms is the same in the
two samples, up to a term which depends only on the seeds and not on the colour. `Smp.index`: the index of the loop at a seed is the difference of the turns of its two arms.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical
open IGBlueprint.Lib.ArcTurn (CTurns cturns_join)
open IGBlueprint.Lib.N68_2Fin (Lft exists_lft cturns_fun cturns_run)
open IGBlueprint.Lib.N68_3Fin (low Idx)
open IGBlueprint.Lib.N59_2 (mobiusSphere mobiusSphere_pt mobiusSphere_continuous)
open QuantumZipper.CA (realMobius)

namespace MoT.Num.N24_9

/-- A curve has at most one turn about a point. -/
theorem turn_unique {c : Curve} {v : ℂ} {x y : ℝ} (hx : CTurns c v x) (hy : CTurns c v y) : x = y := by
  obtain ⟨-, a, ha, hA, rfl⟩ := hx
  obtain ⟨-, b, hb, hB, rfl⟩ := hy
  exact WindSwap.lift_incr_eq ha hb hA hB

theorem run_ne {c : Curve} {x : Sph} (h : x ∉ c.trace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : c.run t ≠ x := fun e => h ⟨t, ht, e⟩

/-- A lift of the argument along a curve. -/
theorem curve_lft {c : Curve} {v : ℂ} (hp : pole ∉ c.trace) (hv : pt v ∉ c.trace) : ∃ A, Lft (fun t => value (c.run t)) v 0 1 A :=
  exists_lft (fun t ht => ((WindSwap.continuousAt_value (run_ne hp ht)).comp (N17_2Window.continuous_run c).continuousAt).continuousWithinAt) fun t ht e =>
    run_ne hv ht (by rw [← N74_1Full.pt_value (run_ne hp ht), e])

/-- A curve which does not meet the point has a turn about it. -/
theorem turn_exists {c : Curve} {v : ℂ} (hp : pole ∉ c.trace) (hv : pt v ∉ c.trace) : ∃ x, CTurns c v x := by
  obtain ⟨A, hA⟩ := curve_lft hp hv
  exact ⟨_, cturns_run hp hA⟩

/-- The turn of a curve is the sum over the two parts. -/
theorem turn_split {c : Curve} {v : ℂ} {t x y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hx : CTurns (c.part 0 t) v x) (hy : CTurns (c.part t 1) v y) : CTurns c v (x + y) := by
  have := cturns_join (by rw [N31_6.finish_part, N31_6.start_part]) hx hy
  rwa [N60_4Fin.join_adj c ht.1 ht.2, N60_4Fin.part_all] at this

/-- The argument of `c w + d`, up to a constant which depends on the sign of `c` only; it is continuous on the closed half-plane without the zero of `c w + d`. -/
def hh (c d : ℝ) (w : ℂ) : ℝ := ((if 0 ≤ c then -Complex.I else Complex.I) * (c * w + d)).arg

/-- The argument in `hh` is not at its jump on the closed half-plane. -/
theorem hh_slit {c d : ℝ} {w : ℂ} (hw : 0 ≤ w.im) (h : (c : ℂ) * w + d ≠ 0) : (if 0 ≤ c then -Complex.I else Complex.I) * (c * w + d) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! hn
  apply h
  split_ifs at hn with hc
  · simp at hn
    apply Complex.ext
    · simp; linarith [hn.2]
    · have := le_antisymm hn.1 (mul_nonneg hc hw); simpa using this
  · simp at hn
    apply Complex.ext
    · simp; linarith [hn.2]
    · have : c * w.im = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg (not_le.1 hc).le hw) hn.1
      simpa using this

/-- `hh` is continuous on the closed half-plane. -/
theorem hh_cont {c d : ℝ} {w : ℂ} (hw : 0 ≤ w.im) (h : (c : ℂ) * w + d ≠ 0) : ContinuousAt (hh c d) w :=
  (Complex.continuousAt_arg (hh_slit hw h)).comp (f := fun w : ℂ => (if 0 ≤ c then -Complex.I else Complex.I) * (c * w + d)) (by fun_prop)

variable {a b c d : ℝ} {p : ℂ}

/-- **The argument in the other half-plane.** -/
theorem mob_arg (hdet : 0 < a * d - b * c) (hp : p ∈ H) : ∃ κ : ℝ, ∀ (w : ℂ) (x : ℝ), 0 ≤ w.im → (c : ℂ) * w + d ≠ 0 → ArgOf x (w - p) →
    ArgOf (x + -hh c d w + κ) (realMobius a b c d w - realMobius a b c d p) := by
  set ε : ℂ := if 0 ≤ c then -Complex.I else Complex.I with hε
  have hε0 : ε ≠ 0 := by rw [hε]; split_ifs <;> simp
  have hq : (c : ℂ) * p + d ≠ 0 := QuantumZipper.CA.realMobius_denom_ne_zero hdet hp
  have hD : ((a * d - b * c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hdet.ne'
  have hk : ε * ((a * d - b * c : ℝ) : ℂ) / (c * p + d) ≠ 0 := div_ne_zero (mul_ne_zero hε0 hD) hq
  refine ⟨(ε * ((a * d - b * c : ℝ) : ℂ) / (c * p + d)).arg, fun w x hw h hx => ?_⟩
  have h1 : ArgOf (hh c d w) (ε * (c * w + d)) := N67_2Fin.argOf_arg (Complex.slitPlane_ne_zero (hh_slit hw h))
  have h2 := N25_6Fin.argOf_mul (N25_6Fin.argOf_mul hx (N25_6Fin.argOf_inv h1)) (N67_2Fin.argOf_arg hk)
  have e : realMobius a b c d w - realMobius a b c d p = (w - p) * (ε * (c * w + d))⁻¹ * (ε * ((a * d - b * c : ℝ) : ℂ) / (c * p + d)) := by
    rw [show realMobius a b c d w - realMobius a b c d p = ((a * d - b * c : ℝ) : ℂ) * (w - p) / ((c * w + d) * (c * p + d)) by
      unfold realMobius; rw [div_sub_div _ _ h hq]; push_cast; ring]
    field_simp
  rw [e]; exact h2

/-- A point which is not sent to infinity has a nonzero denominator. -/
theorem mob_denom (hdet : 0 < a * d - b * c) {w : ℂ} (h : mobiusSphere a b c d (pt w) ≠ pole) : (c : ℂ) * w + d ≠ 0 := fun e => h (by
  unfold mobiusSphere
  split_ifs with hc
  · subst hc
    have : d = 0 := by simpa using e
    subst this; simp at hdet
  · have h1 : w + ((d / c : ℝ) : ℂ) = 0 := by
      have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
      push_cast; field_simp; linear_combination e
    show translate ((a / c : ℝ) : ℂ) (dilation ((a * d - b * c) / c ^ 2) (exchange (pt (w + ((d / c : ℝ) : ℂ))))) = pole
    rw [h1, N59_2Fin.exchange_zero]; rfl)

/-- **The turn of the image.** -/
theorem mob_turn (hdet : 0 < a * d - b * c) (hp : p ∈ H) {X : Curve} (hX : X.trace ⊆ closure half) (h0 : pole ∉ X.trace) (hm : ∀ x ∈ X.trace, mobiusSphere a b c d x ≠ pole)
    (hv : pt p ∉ X.trace) {x : ℝ} (hx : CTurns X p x) :
    CTurns (X.map (mobiusSphere a b c d)) (realMobius a b c d p) (x - (hh c d (value X.finish) - hh c d (value X.start))) := by
  obtain ⟨A, hA⟩ := curve_lft h0 hv
  obtain ⟨κ, hκ⟩ := mob_arg hdet hp
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ X.trace := fun t ht => mem_image_of_mem _ ht
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (X.run t)) = X.run t := fun t ht => N74_1Full.pt_value (run_ne h0 ht)
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (value (X.run t)).im := fun t ht => N27_3.im_value_nonneg (hX (hmem t ht)) (run_ne h0 ht)
  have hden : ∀ t ∈ Icc (0 : ℝ) 1, (c : ℂ) * value (X.run t) + d ≠ 0 := fun t ht => mob_denom hdet (by rw [hval t ht]; exact hm _ (hmem t ht))
  have hL : Lft (fun t => value ((mobiusSphere a b c d ∘ X.run) t)) (realMobius a b c d p) 0 1 fun t => A t + -hh c d (value (X.run t)) + κ := by
    refine ⟨(hA.1.add (ContinuousOn.neg fun t ht => ?_)).add continuousOn_const, fun t ht => ?_⟩
    · exact (ContinuousAt.comp (f := fun t => value (X.run t)) (hh_cont (him t ht) (hden t ht)) ((WindSwap.continuousAt_value (run_ne h0 ht)).comp (N17_2Window.continuous_run X).continuousAt)).continuousWithinAt
    · have e : value ((mobiusSphere a b c d ∘ X.run) t) = realMobius a b c d (value (X.run t)) := by
        show value (mobiusSphere a b c d (X.run t)) = _
        rw [← hval t ht, mobiusSphere_pt hdet (hden t ht)]; rfl
      show ArgOf _ (value ((mobiusSphere a b c d ∘ X.run) t) - _)
      rw [e]; exact hκ _ _ (him t ht) (hden t ht) (hA.2 t ht)
  have h1 := cturns_fun (g := mobiusSphere a b c d ∘ X.run) ((mobiusSphere_continuous hdet).comp (N17_2Window.continuous_run X)).continuousOn (fun t ht => hm _ (hmem t ht)) hL
  have h2 := turn_unique hx (cturns_run h0 hA)
  have e : x - (hh c d (value X.finish) - hh c d (value X.start)) =
      A 1 + -hh c d (value (X.run 1)) + κ - (A 0 + -hh c d (value (X.run 0)) + κ) := by
    rw [h2]; show _ - (hh c d (value (X.run 1)) - hh c d (value (X.run 0))) = _; ring
  rw [e]; exact h1

/-- **The arguments at the feet.** -/
theorem mob_low (hdet : 0 < a * d - b * c) (hp : p ∈ H) {S : Set ℝ} (hS : IsPreconnected S) (hm : ∀ x ∈ S, mobiusSphere a b c d (realPt x) ≠ pole) {x y : ℝ} (hx : x ∈ S) (hy : y ∈ S) :
    low (realMobius a b c d p) (mobiusSphere a b c d (realPt x)) - low (realMobius a b c d p) (mobiusSphere a b c d (realPt y)) =
      low p (realPt x) - low p (realPt y) - (hh c d x - hh c d y) := by
  obtain ⟨κ, hκ⟩ := mob_arg hdet hp
  have hden : ∀ x ∈ S, (c : ℂ) * (x : ℂ) + d ≠ 0 := fun x hx => mob_denom hdet (hm x hx)
  have hval : ∀ x ∈ S, mobiusSphere a b c d (realPt x) = realPt ((a * x + b) / (c * x + d)) := fun x hx => by
    show mobiusSphere a b c d (pt (x : ℂ)) = pt _
    rw [mobiusSphere_pt hdet (hden x hx)]; unfold realMobius; push_cast; rfl
  have him : (realMobius a b c d p) ∈ H := by
    show 0 < (realMobius a b c d p).im
    rw [QuantumZipper.CA.realMobius_im]
    have : 0 < p.im := hp
    have := Complex.normSq_pos.2 (QuantumZipper.CA.realMobius_denom_ne_zero hdet hp)
    positivity
  have hlow : ∀ {q : ℂ} (_ : q ∈ H) (y : ℝ), ArgOf (low q (realPt y)) ((y : ℂ) - q) ∧ (y : ℂ) - q ∈ Complex.slitPlane := fun hq y =>
    N68_3Fin.low_of hq (N7_3Fin.realPt_not_half y) (OnePoint.coe_ne_infty _)
  have hr : ContinuousOn (fun x : ℝ => (a * x + b) / (c * x + d)) S := fun x hx =>
    ContinuousAt.continuousWithinAt (ContinuousAt.div (by fun_prop) (by fun_prop) fun e => hden x hx (by exact_mod_cast e))
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const (S := S) hS ⟨x, hx⟩ (f := fun x => low (realMobius a b c d p) (realPt ((a * x + b) / (c * x + d))))
    (g := fun x => low p (realPt x) + -hh c d x + κ) (B := fun x => (((a * x + b) / (c * x + d) : ℝ) : ℂ) - realMobius a b c d p)
    (fun x hx => ContinuousAt.comp_continuousWithinAt (g := fun y : ℝ => low (realMobius a b c d p) (realPt y))
      (ContinuousAt.comp (g := Complex.arg) (f := fun y : ℝ => (y : ℂ) - realMobius a b c d p) (Complex.continuousAt_arg (hlow him _).2) (by fun_prop)) (hr x hx))
    (((show Continuous fun y : ℝ => low p (realPt y) from continuous_iff_continuousAt.2 fun y =>
      ContinuousAt.comp (g := Complex.arg) (f := fun y : ℝ => (y : ℂ) - p) (Complex.continuousAt_arg (hlow hp _).2) (by fun_prop)).continuousOn.add
        (ContinuousOn.neg fun x hx => (ContinuousAt.comp (f := fun x : ℝ => (x : ℂ)) (hh_cont (by simp) (hden x hx)) (by fun_prop)).continuousWithinAt)).add continuousOn_const)
    (fun x hx => (hlow him _).1) fun x hx => by
      have := hκ x _ (by simp) (hden x hx) (hlow hp x).1
      convert this using 2
      unfold realMobius; push_cast; rfl
  have h1 := hk x hx
  have h2 := hk y hy
  rw [hval x hx, hval y hy, h1, h2]; ring

/-- **The two arms of one colour in the two samples**: in both samples the arms are the same whole arms with feet in one interval, or they have the same prefixes, and common tails after them. -/
def Rel (m : SphereMap) (A B A' B' : Curve) : Prop :=
  (A' = A.map m ∧ B' = B.map m ∧ (∀ x ∈ A.trace ∪ B.trace, m x ≠ pole) ∧ ∃ S : Set ℝ, IsPreconnected S ∧ (∀ x ∈ S, m (realPt x) ≠ pole) ∧ ∃ x ∈ S, ∃ y ∈ S, A.finish = realPt x ∧ B.finish = realPt y) ∨
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, ∃ r' ∈ Icc (0 : ℝ) 1, A.part t 1 = B.part t' 1 ∧ A'.part r 1 = B'.part r' 1 ∧
      A'.part 0 r = (A.part 0 t).map m ∧ B'.part 0 r' = (B.part 0 t').map m ∧ ∀ x ∈ (A.part 0 t).trace ∪ (B.part 0 t').trace, m x ≠ pole

/-- The turn of an arm, with the argument at its foot. -/
def Θ (p : ℂ) (A : Curve) (x : ℝ) : ℝ := x - low p A.finish

/-- **One colour.** The difference of the turns of the two arms, with the arguments at their feet, is the same in the two samples up to a term which depends only on the starts of the arms. -/
theorem colour (hdet : 0 < a * d - b * c) (hp : p ∈ H) {A B A' B' : Curve} (h : Rel (mobiusSphere a b c d) A B A' B') (hA : A.trace ⊆ closure half) (hB : B.trace ⊆ closure half)
    (pA : pole ∉ A.trace) (pB : pole ∉ B.trace) (pA' : pole ∉ A'.trace) (oA : pt p ∉ A.trace) (oB : pt p ∉ B.trace)
    (oA' : pt (realMobius a b c d p) ∉ A'.trace) {x y x' y' : ℝ} (hx : CTurns A p x) (hy : CTurns B p y)
    (hx' : CTurns A' (realMobius a b c d p) x') (hy' : CTurns B' (realMobius a b c d p) y') :
    Θ (realMobius a b c d p) A' x' - Θ (realMobius a b c d p) B' y' = Θ p A x - Θ p B y + (hh c d (value A.start) - hh c d (value B.start)) := by
  rcases h with ⟨rfl, rfl, hm, S, hS, hSm, u, hu, v, hv, e1, e2⟩ | ⟨t, ht, t', ht', r, hr, r', hr', e1, e2, e3, e4, hm⟩
  · have h1 := turn_unique hx' (mob_turn hdet hp hA pA (fun x hx => hm x (Or.inl hx)) oA hx)
    have h2 := turn_unique hy' (mob_turn hdet hp hB pB (fun x hx => hm x (Or.inr hx)) oB hy)
    have hf : ∀ X : Curve, (X.map (mobiusSphere a b c d)).finish = mobiusSphere a b c d X.finish := fun X =>
      N67_2Fin.finish_ofFun ((mobiusSphere_continuous hdet).comp (N17_2Window.continuous_run X)).continuousOn
    have h3 := mob_low hdet hp hS hSm hu hv
    unfold Θ
    rw [hf, hf, h1, h2, e1, e2]
    show _ = _ + _
    rw [show value (realPt u) = (u : ℂ) from rfl, show value (realPt v) = (v : ℂ) from rfl]
    linarith
  · have q1 := N67_1Fin.part_sub (c := A) le_rfl ht.1 ht.2
    have q2 := N67_1Fin.part_sub (c := B) le_rfl ht'.1 ht'.2
    have q3 := N67_1Fin.part_sub (c := A) ht.1 ht.2 le_rfl
    have q4 := N67_1Fin.part_sub (c := A') hr.1 hr.2 le_rfl
    obtain ⟨x₀, hx₀⟩ := turn_exists (c := A.part 0 t) (v := p) (fun h => pA (q1 h)) fun h => oA (q1 h)
    obtain ⟨y₀, hy₀⟩ := turn_exists (c := B.part 0 t') (v := p) (fun h => pB (q2 h)) fun h => oB (q2 h)
    obtain ⟨z, hz⟩ := turn_exists (c := A.part t 1) (v := p) (fun h => pA (q3 h)) fun h => oA (q3 h)
    obtain ⟨z', hz'⟩ := turn_exists (c := A'.part r 1) (v := realMobius a b c d p) (fun h => pA' (q4 h)) fun h => oA' (q4 h)
    have h1 := turn_unique hx (turn_split ht hx₀ hz)
    have h2 := turn_unique hy (turn_split ht' hy₀ (e1 ▸ hz))
    have k1 := mob_turn hdet hp (q1.trans hA) (fun h => pA (q1 h)) (fun x hx => hm x (Or.inl hx)) (fun h => oA (q1 h)) hx₀
    have k2 := mob_turn hdet hp (q2.trans hB) (fun h => pB (q2 h)) (fun x hx => hm x (Or.inr hx)) (fun h => oB (q2 h)) hy₀
    rw [← e3, N31_6.finish_part, N31_6.start_part] at k1
    rw [← e4, N31_6.finish_part, N31_6.start_part] at k2
    have h3 := turn_unique hx' (turn_split hr k1 hz')
    have h4 := turn_unique hy' (turn_split hr' k2 (e2 ▸ hz'))
    have f1 : A.finish = B.finish := by have := congrArg Curve.finish e1; rwa [N31_6.finish_part, N31_6.finish_part] at this
    have f2 : A'.finish = B'.finish := by have := congrArg Curve.finish e2; rwa [N31_6.finish_part, N31_6.finish_part] at this
    have f3 : A.run t = B.run t' := by have := congrArg Curve.start e1; rwa [N31_6.start_part, N31_6.start_part] at this
    unfold Θ
    rw [f1, f2, h1, h2, h3, h4, f3]
    show _ = _ + (hh c d (value (A.run 0)) - hh c d (value (B.run 0)))
    ring

/-- **The index is the difference of the turns.** -/
theorem Smp.index {K : ℝ} {u : ℕ → ℂ} {g : HField} (h : Smp K u g) {j : ℕ} {p : ℂ} {n : ℤ} (hp : p ∈ H) (hn : Idx K .bare g p (u j) n) {x : Side → ℝ}
    (hx : ∀ s, CTurns (stoppedArm K .bare (u j) g s) p (x s)) :
    (n : ℝ) * fullTurn = Θ p (stoppedArm K .bare (u j) g .right) (x .right) - Θ p (stoppedArm K .bare (u j) g .left) (x .left) := by
  obtain ⟨E, hE⟩ := N68_3Fin.closeStep K .bare (u j) g (h.law j)
  obtain ⟨X, hEh⟩ := h.loop hE
  have hEl := cturns_run X.pole (N68_3Fin.low_lft hp (N17_2Window.continuous_run E).continuousOn fun t ht => ⟨hEh (mem_image_of_mem _ ht), run_ne X.pole ht⟩)
  obtain ⟨m, hm, hw, -⟩ := X.index (hx .right) hEl (hx .left)
  have hv := hn E hE
  obtain ⟨-, -, α, a1, a2, a3⟩ := hw
  obtain ⟨-, -, β, b1, b2, b3⟩ := hv
  obtain ⟨k, hk⟩ := N29_13Fin.lift_const isPreconnected_Icc ⟨0, by simp⟩ a1 b1 a2 b2
  have h3 := hk 1 (by simp)
  have h4 := hk 0 (by simp)
  have e : (n : ℝ) * fullTurn = m * fullTurn := by linarith
  rw [e, ← hm]
  unfold Θ
  rw [show E.run 1 = _ from X.two, show E.run 0 = _ from X.one]
  ring

end MoT.Num.N24_9
