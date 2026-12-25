import MoT.Num.N24_9Between

/-!
# 24.9: the piece of the wall between two feet is in the image

The foot of an arm is its end on the real line, the wall of the half-plane.
`foot_turn`: the turn of an arm about a point near a real point `q` tells on which side of `q` its foot is. `early_iff`: near `q` the seeds which are visited before the seed `u i` are those for
which `q` is between the two feet of `u i`. `wall`: the real segment between the feet of two arms of one colour is in the image between the two visits.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.ArcTurn (CTurns)
open IGBlueprint.Lib.N68_2Fin (Lft cturns_run)
open IGBlueprint.Lib.N68_3Fin (low Idx)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

/-- The lift of the argument of `w - p` which starts from that of `w - q`. -/
def ang (q p w : ℂ) : ℝ := π / 2 + ((-Complex.I * (w - q)).arg + (1 - (p - q) / (w - q)).arg)

theorem slit_up {q : ℝ} {w : ℂ} (hw : 0 ≤ w.im) (h : w ≠ q) : -Complex.I * (w - q) ∈ Complex.slitPlane :=
  (N68_3Fin.upp_of (by simpa using hw) (sub_ne_zero.2 h)).2

theorem small {q p w : ℂ} (h : ‖p - q‖ < ‖w - q‖) : ‖(p - q) / (w - q)‖ < 1 := by
  rw [norm_div, div_lt_one ((norm_nonneg _).trans_lt h)]; exact h

theorem ang_arg {q : ℝ} {p w : ℂ} (hw : 0 ≤ w.im) (h : ‖p - q‖ < ‖w - q‖) : ArgOf (ang q p w) (w - p) := by
  have h0 : w - q ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt h)
  have hI : ArgOf (π / 2) Complex.I := by
    have := argOf_self Complex.I_ne_zero; rwa [Complex.arg_I] at this
  have h1 := N27_3.argOf_mul hI (N27_3.argOf_mul (argOf_self (Complex.slitPlane_ne_zero (slit_up hw (sub_ne_zero.1 h0)))) (argOf_self (Complex.slitPlane_ne_zero (N29_5Fin.one_sub_mem_slit (small h)))))
  have e : Complex.I * (-Complex.I * (w - q) * (1 - (p - q) / (w - q))) = w - p := by
    have : Complex.I * (-Complex.I * (w - q) * (1 - (p - q) / (w - q))) = -(Complex.I * Complex.I) * ((w - q) - (p - q) * ((w - q) / (w - q))) := by ring
    rw [this, div_self h0, Complex.I_mul_I]; ring
  rw [e] at h1; exact h1

/-- **The foot of an arm** as seen from a point near `q`. -/
theorem foot_turn {X : Curve} {q f x δ : ℝ} {p : ℂ} (hX : X.trace ⊆ closure half) (h0 : pole ∉ X.trace) (hp : p ∈ H) (hpq : ‖p - q‖ < δ)
    (hd : ∀ w : ℂ, pt w ∈ X.trace → δ ≤ ‖w - q‖) (hf : X.finish = realPt f) (hx : CTurns X p x) :
    Θ p X x = (if f < q then 2 * π else 0) - ang q p (value X.start) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ X.trace := fun t ht => mem_image_of_mem _ ht
  have hval : ∀ t ∈ Icc (0 : ℝ) 1, pt (value (X.run t)) = X.run t := fun t ht => N74_1Full.pt_value (run_ne h0 ht)
  have him : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ (value (X.run t)).im := fun t ht => N27_3.im_value_nonneg (hX (hmem t ht)) (run_ne h0 ht)
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ‖p - q‖ < ‖value (X.run t) - q‖ := fun t ht => hpq.trans_le (hd _ (by rw [hval t ht]; exact hmem t ht))
  have hL : Lft (fun t => value (X.run t)) p 0 1 fun t => ang q p (value (X.run t)) := by
    refine ⟨fun t ht => ?_, fun t ht => ang_arg (him t ht) (hn t ht)⟩
    have h1 : value (X.run t) - q ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt (hn t ht))
    have h2 : ContinuousAt (fun w : ℂ => ang q p w) (value (X.run t)) := by
      refine continuousAt_const.add (ContinuousAt.add ?_ ?_)
      · exact ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => -Complex.I * (w - q)) (Complex.continuousAt_arg (slit_up (him t ht) (sub_ne_zero.1 h1))) (by fun_prop)
      · exact ContinuousAt.comp (g := Complex.arg) (f := fun w : ℂ => 1 - (p - q) / (w - q)) (Complex.continuousAt_arg (N29_5Fin.one_sub_mem_slit (small (hn t ht)))) (by fun_prop (disch := exact h1))
    exact (ContinuousAt.comp (f := fun t => value (X.run t)) h2 ((WindSwap.continuousAt_value (run_ne h0 ht)).comp (N17_2Window.continuous_run X).continuousAt)).continuousWithinAt
  have h1 := turn_unique hx (cturns_run h0 hL)
  have hfn : ‖p - q‖ < ‖(f : ℂ) - q‖ := by
    have := hn 1 ⟨zero_le_one, le_rfl⟩; rwa [show X.run 1 = realPt f from hf] at this
  have hfq : f ≠ q := by rintro rfl; rw [sub_self, norm_zero] at hfn; exact absurd hfn (not_lt.2 (norm_nonneg _))
  have key : ang q p f - low p (realPt f) = if f < q then 2 * π else 0 := by
    set v : ℂ := 1 - (p - q) / (f - q) with hv
    have hz : (f : ℂ) - q ≠ 0 := by exact_mod_cast sub_ne_zero.2 hfq
    have e : (f : ℂ) - p = ((f - q : ℝ) : ℂ) * v := by rw [hv]; push_cast; field_simp; ring
    have hlow : low p (realPt f) = (((f - q : ℝ) : ℂ) * v).arg := by rw [← e]; rfl
    rw [hlow]; unfold ang
    rw [← hv]
    split_ifs with h
    · have e1 : -Complex.I * ((f : ℂ) - q) = ((q - f : ℝ) : ℂ) * Complex.I := by push_cast; ring
      have e2 : ((f - q : ℝ) : ℂ) * v = ((q - f : ℝ) : ℂ) * -v := by push_cast; ring
      have e3 : 0 < v.im := by
        have hp' : 0 < p.im := hp
        have : v = 1 - (p - q) * (((f - q)⁻¹ : ℝ) : ℂ) := by rw [hv]; push_cast; rw [div_eq_mul_inv]
        rw [this, Complex.sub_im, Complex.im_mul_ofReal, Complex.one_im, Complex.sub_im, Complex.ofReal_im]
        have : (f - q)⁻¹ < 0 := inv_lt_zero.2 (by linarith)
        nlinarith
      rw [e1, e2, Complex.arg_real_mul _ (by linarith), Complex.arg_real_mul _ (by linarith), Complex.arg_I, Complex.arg_neg_eq_arg_sub_pi_of_im_pos e3]; ring
    · have h' : 0 < f - q := by linarith [lt_of_le_of_ne (not_lt.1 h) hfq.symm]
      have e1 : -Complex.I * ((f : ℂ) - q) = ((f - q : ℝ) : ℂ) * -Complex.I := by push_cast; ring
      rw [e1, Complex.arg_real_mul _ h', Complex.arg_real_mul _ h', Complex.arg_neg_I]; ring
  unfold Θ
  rw [h1, hf, ← key, show value (X.run 1) = (f : ℂ) by rw [show X.run 1 = realPt f from hf]; rfl]
  show _ - ang q p (value (X.run 0)) - _ = _ - _ - ang q p (value (X.run 0))
  ring

variable {C : Set Sample} {K : ℝ} {u : ℕ → ℂ} {g : HField} {i j : ℕ} {s : Side}

/-- **Near a real point `q` off the arms of `u i`** the seeds before `u i` are those with `q` between the feet. -/
theorem early_iff (h : Smp K u g) {q δ a b : ℝ} (hd : ∀ s (w : ℂ), pt w ∈ (stoppedArm K .bare (u i) g s).trace → δ ≤ ‖w - q‖)
    (ha : (stoppedArm K .bare (u i) g .right).finish = realPt a) (hb : (stoppedArm K .bare (u i) g .left).finish = realPt b) (hab : a < b) {l : ℕ} (hl : ‖u l - q‖ < δ) :
    tm K (u l) g < tm K (u i) g ↔ a < q ∧ q ≤ b := by
  have li : l ≠ i := by
    rintro rfl
    exact absurd hl (not_lt.2 (hd .right _ (by rw [← h.start l .right]; exact ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)))
  choose x hx using fun s => turn_exists (h.npole i s) (h.off l i li s)
  have h1 := h.index (h.up l) (h.ind li) hx
  rw [foot_turn (h.sub i _) (h.npole i _) (h.up l) hl (hd _) ha (hx _), foot_turn (h.sub i _) (h.npole i _) (h.up l) hl (hd _) hb (hx _), h.start, h.start] at h1
  unfold fullTurn at h1
  have hπ := Real.pi_pos
  by_cases c1 : tm K (u l) g < tm K (u i) g <;> by_cases c2 : a < q <;> by_cases c3 : b < q <;> simp only [c1, c2, c3, ite_true, ite_false, true_iff, false_iff, not_le, true_and, false_and] at h1 ⊢ <;>
    first | (push_cast at h1; exfalso; linarith) | linarith

/-- **The wall between two feet of one colour is in the image.** -/
theorem wall (h : Whole C K u g) {x y r : ℝ} (hx : (stoppedArm K .bare (u i) g s).finish = realPt x) (hy : (stoppedArm K .bare (u j) g s).finish = realPt y) (hxy : x ≠ y) (hr : r ∈ uIcc x y) :
    realPt r ∈ (plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g) := by
  set J := (plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g) with hJ
  have cJ : IsClosed J := (isCompact_uIcc.image (N17_2Window.continuous_run _)).isClosed
  have cr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have W := h.smp
  -- the feet
  have foot : ∀ l, ∃ a b : ℝ, a < 0 ∧ 0 < b ∧ (stoppedArm K .bare (u l) g .right).finish = realPt a ∧ (stoppedArm K .bare (u l) g .left).finish = realPt b := fun l => by
    obtain ⟨a, ha, ea⟩ := N68_3Fin.arm_foot (W.law l) .right
    obtain ⟨b, hb, eb⟩ := N68_3Fin.arm_foot (W.law l) .left
    refine ⟨a, b, ?_, ?_, ea, eb⟩
    · have : 0 < Side.sign .left * a := ha; simp only [Side.sign] at this; linarith
    · have : 0 < Side.sign .right * b := hb; simpa only [Side.sign, one_mul] using this
  obtain ⟨a, b, ha, hb, ea, eb⟩ := foot i
  obtain ⟨a', b', ha', hb', ea', eb'⟩ := foot j
  have rat : ∀ q : ℚ, (q : ℝ) ∈ Ioo (min x y) (max x y) → realPt q ∈ J := fun q hq => by
    by_contra hn
    -- `q` is between the feet of exactly one of the two seeds
    obtain ⟨hq0, hone⟩ : (q : ℝ) ≠ 0 ∧ ¬ ((a < q ∧ (q : ℝ) ≤ b) ↔ (a' < q ∧ (q : ℝ) ≤ b')) := by
      have h1 := min_lt_iff.1 hq.1
      have h2 := lt_max_iff.1 hq.2
      cases s with
      | right =>
        obtain rfl := N7_3Fin.realPt_inj (hx.symm.trans ea)
        obtain rfl := N7_3Fin.realPt_inj (hy.symm.trans ea')
        have h3 : (q : ℝ) < 0 := by rcases h2 with h2 | h2 <;> linarith
        refine ⟨h3.ne, fun h4 => ?_⟩
        have k1 : (q : ℝ) ≤ b := by linarith
        have k2 : (q : ℝ) ≤ b' := by linarith
        simp only [k1, k2, and_true] at h4
        rcases h1 with h1 | h1
        · rcases h2 with h2 | h2 <;> linarith [h4.1 h1]
        · rcases h2 with h2 | h2 <;> linarith [h4.2 h1]
      | left =>
        obtain rfl := N7_3Fin.realPt_inj (hx.symm.trans eb)
        obtain rfl := N7_3Fin.realPt_inj (hy.symm.trans eb')
        have h3 : 0 < (q : ℝ) := by rcases h1 with h1 | h1 <;> linarith
        refine ⟨h3.ne', fun h4 => ?_⟩
        have k1 : a < q := by linarith
        have k2 : a' < q := by linarith
        simp only [k1, k2, true_and] at h4
        rcases h2 with h2 | h2
        · rcases h1 with h1 | h1 <;> linarith [h4.1 h2.le]
        · rcases h1 with h1 | h1 <;> linarith [h4.2 h2.le]
    have hq0' : q ≠ 0 := by exact_mod_cast hq0
    -- a disk about `q` off the image and the arms
    have cl : IsClosed (pt ⁻¹' (J ∪ ⋃ l ∈ ({i, j} : Set ℕ), ⋃ s, (stoppedArm K .bare (u l) g s).trace)) := by
      refine (cJ.union (Set.Finite.isClosed_biUnion (Set.toFinite _) fun l _ => isClosed_iUnion_of_finite fun s => (N4_1.isCompact_trace _).isClosed)).preimage OnePoint.continuous_coe
    have hqn : ((q : ℝ) : ℂ) ∉ pt ⁻¹' (J ∪ ⋃ l ∈ ({i, j} : Set ℕ), ⋃ s, (stoppedArm K .bare (u l) g s).trace) := by
      rintro (h1 | h1)
      · exact hn h1
      · simp only [mem_iUnion] at h1
        obtain ⟨l, -, s, h1⟩ := h1
        exact W.no_real (h.once q hq0') l s h1
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 cl.isOpen_compl _ hqn
    have hd : ∀ l ∈ ({i, j} : Set ℕ), ∀ s (w : ℂ), pt w ∈ (stoppedArm K .bare (u l) g s).trace → δ ≤ ‖w - (q : ℝ)‖ := fun l hl s w hw => by
      by_contra! hlt
      exact hball (mem_ball_iff_norm.2 hlt) (Or.inr (mem_biUnion hl (mem_iUnion.2 ⟨s, hw⟩)))
    -- a seed in this disk
    obtain ⟨p, hp, hpH⟩ : ∃ p ∈ Metric.ball ((q : ℝ) : ℂ) δ, p ∈ H := by
      refine ⟨(q : ℝ) + ((δ / 2 : ℝ) : ℂ) * Complex.I, ?_, ?_⟩
      · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
      · show 0 < Complex.im _; simp; linarith
    have hcl : p ∈ closure (range u) := by
      exact W.list.1.2 hpH
    obtain ⟨_, hl, l, rfl⟩ := mem_closure_iff.1 hcl _ Metric.isOpen_ball hp
    have hl' := mem_ball_iff_norm.1 hl
    have k1 := early_iff W (hd i (by simp)) ea eb (ha.trans hb) hl'
    have k2 := early_iff W (hd j (by simp)) ea' eb' (ha'.trans hb') hl'
    rw [← k1, ← k2] at hone
    refine hball hl (Or.inl ⟨tm K (u l) g, ?_, W.tm_run l⟩)
    rw [mem_uIcc]
    by_cases c1 : tm K (u l) g < tm K (u i) g <;> by_cases c2 : tm K (u l) g < tm K (u j) g
    · exact absurd (iff_of_true c1 c2) hone
    · exact Or.inr ⟨not_lt.1 c2, c1.le⟩
    · exact Or.inl ⟨not_lt.1 c1, c2.le⟩
    · exact absurd (iff_of_false c1 c2) hone
  have ho : min x y < max x y := min_lt_max.2 hxy
  have h1 : Icc (min x y) (max x y) ⊆ realPt ⁻¹' J := by
    rw [← closure_Ioo ho.ne]
    refine closure_minimal (fun t ht => ?_) (cJ.preimage cr)
    have h2 : Ioo (min x y) (max x y) ∩ closure (range ((↑) : ℚ → ℝ)) ⊆ realPt ⁻¹' J := by
      refine (isOpen_Ioo.inter_closure).trans (closure_minimal ?_ (cJ.preimage cr))
      rintro _ ⟨h3, q, rfl⟩; exact rat q h3
    exact h2 ⟨ht, Rat.denseRange_cast t⟩
  exact h1 hr

end MoT.Num.N24_9
