import MoT.S26TR14C
import MoT.SkBa
import MoT.Sk26Def

/-!
# 26.Tr14, part D: the visits of a boundary point (first statement)

`r(v)` and `τ(v)` are the two passages of part A.the
statement speaks of all real times, so the form 21.H3 for a half is not enough).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR14

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S21_H4
open MoT.S02C9 (Mk)

theorem corr_mem {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
  have h2 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h3 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2, h2]
  have h5 : π * γ ^ 2 / 4 < π := by nlinarith [Real.pi_pos]
  have h6 : π / 2 < π * γ ^ 2 / 4 := by nlinarith [Real.pi_pos]
  refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h6 (by linarith [Real.pi_pos])), ?_⟩
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) le_rfl h5
  rw [Real.cos_pi] at this; linarith

/-! ## The two passages -/

theorem continuous_coord (j : Side) : Continuous (coord j) := by
  cases j
  · exact continuous_fst
  · exact continuous_snd

theorem coord_sub (j : Side) (p q : ℝ × ℝ) : coord j (p - q) = coord j p - coord j q := by cases j <;> rfl

theorem gapExc_apply {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (a b u : ℝ≥0) : (gapExc z a b).1 u = z (a + min u (b - a)) - z a := by
  have hc : Continuous (piece z a b) := by unfold piece; fun_prop
  show toC (piece z a b) u = _
  rw [toC, dite_eq_left hc]; rfl

/-- `r(h)` in one gap (the first half of `Sk26JoinB.lastAt_spec`, which stands in a join file). -/
theorem lastAt_spec (q : Mk) (j : Side) {l : ℝ} (h0 : coord j (q.1 0) = 0) (hl : coord j (q.1 q.2) = l) {h : ℝ} (hh : h ∈ Ioo 0 l) :
    lastAt q j h ∈ Ioo 0 q.2 ∧ coord j (q.1 (lastAt q j h)) = h ∧ ∀ u ∈ Ioc (lastAt q j h) q.2, h < coord j (q.1 u) := by
  have hc : Continuous fun u => coord j (q.1 u) := (continuous_coord j).comp q.1.continuous
  set A : Set ℝ≥0 := {u | u ≤ q.2 ∧ coord j (q.1 u) = h} with hA
  have hcl : IsClosed A := (isClosed_le continuous_id continuous_const).inter (isClosed_eq hc continuous_const)
  have hbd : BddAbove A := ⟨q.2, fun u hu => hu.1⟩
  have hne : A.Nonempty := by
    obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ q.2) hc.continuousOn (show h ∈ Icc _ _ by
      rw [h0, hl]; exact ⟨hh.1.le, hh.2.le⟩)
    exact ⟨u, hu.2, hu'⟩
  have hmem : lastAt q j h ∈ A := hcl.csSup_mem hne hbd
  refine ⟨⟨pos_iff_ne_zero.2 fun e => ?_, lt_of_le_of_ne hmem.1 fun e => ?_⟩, hmem.2, fun u hu => ?_⟩
  · have := hmem.2; rw [e, h0] at this; exact hh.1.ne this
  · have := hmem.2; rw [e, hl] at this; exact hh.2.ne' this
  · by_contra hlt
    obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hu.2 hc.continuousOn (show h ∈ Icc _ _ by
      rw [hl]; exact ⟨not_lt.1 hlt, hh.2.le⟩)
    exact (hu.1.trans_le hv.1).not_ge (le_csSup hbd ⟨hv.2, hv'⟩)

/-- The last passage in absolute time. -/
theorem last_passage {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {j : Side} {a b : ℝ≥0} (hab : a < b) {v : ℝ}
    (hv : v ∈ Ioo 0 (coord j (z b) - coord j (z a))) :
    a + lastAt (gapExc z a b) j v ∈ Ioo a b ∧ coord j (z (a + lastAt (gapExc z a b) j v)) = coord j (z a) + v ∧
      ∀ u ∈ Ioc (a + lastAt (gapExc z a b) j v) b, coord j (z a) + v < coord j (z u) := by
  have e : a + (b - a) = b := add_tsub_cancel_of_le hab.le
  obtain ⟨h1, h2, h3⟩ := lastAt_spec (gapExc z a b) j (by rw [gapExc_apply hz, coord_sub]; simp)
    (show coord j ((gapExc z a b).1 (b - a)) = _ by rw [gapExc_apply hz, min_self, e, coord_sub]) hv
  have h4 : lastAt (gapExc z a b) j v < b - a := h1.2
  rw [gapExc_apply hz, min_eq_left h4.le, coord_sub] at h2
  refine ⟨⟨lt_add_of_pos_right a h1.1, (add_lt_add_right h4 a).trans_eq e⟩, by linarith, fun u hu => ?_⟩
  have hau : a ≤ u := le_self_add.trans hu.1.le
  have h5 : u - a ≤ b - a := tsub_le_tsub_right hu.2 a
  have h6 := h3 (u - a) ⟨lt_tsub_iff_left.2 hu.1, h5⟩
  rw [gapExc_apply hz, min_eq_left h5, add_tsub_cancel_of_le hau, coord_sub] at h6
  linarith

/-- The first passage after `b` below a level under the value at `b`. -/
theorem first_passage {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {j : Side} (hu : ∀ c, ∃ t, coord j (z t) < c) {b : ℝ≥0} {c : ℝ}
    (hc : c < coord j (z b)) :
    b < firstBelow z j b c ∧ coord j (z (firstBelow z j b c)) = c ∧ ∀ u ∈ Icc b (firstBelow z j b c), c ≤ coord j (z u) := by
  have hf : Continuous fun t => coord j (z t) := (continuous_coord j).comp hz
  set A : Set ℝ≥0 := {t | b ≤ t ∧ coord j (z t) < c} with hA
  have hne : A.Nonempty := by
    obtain ⟨m, -, hm⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := b)).exists_isMinOn ⟨0, le_rfl, zero_le⟩ hf.continuousOn
    obtain ⟨t, ht⟩ := hu (min c (coord j (z m)))
    refine ⟨t, not_lt.1 fun h => ?_, ht.trans_le (min_le_left _ _)⟩
    exact (ht.trans_le (min_le_right _ _)).not_ge (isMinOn_iff.1 hm t ⟨zero_le, h.le⟩)
  have h1 : firstBelow z j b c ∈ {t | b ≤ t ∧ coord j (z t) ≤ c} :=
    closure_minimal (s := A) (t := {t | b ≤ t ∧ coord j (z t) ≤ c}) (fun t ht => ⟨ht.1, ht.2.le⟩) ((isClosed_le continuous_const continuous_id).inter (isClosed_le hf continuous_const))
      (csInf_mem_closure hne (OrderBot.bddBelow _))
  have h2 : ∀ u ∈ Ico b (firstBelow z j b c), c ≤ coord j (z u) := fun u hu => not_lt.1 fun h =>
    (csInf_le (OrderBot.bddBelow _) (show u ∈ A from ⟨hu.1, h⟩)).not_gt hu.2
  have h3 : b < firstBelow z j b c := lt_of_le_of_ne h1.1 fun e => (h1.2.trans_lt (e ▸ hc)).false
  have h4 : ∀ u ∈ Icc b (firstBelow z j b c), c ≤ coord j (z u) := by
    have : closure (Ico b (firstBelow z j b c)) ⊆ {u | c ≤ coord j (z u)} := closure_minimal h2 (isClosed_le continuous_const hf)
    rwa [closure_Ico h3.ne] at this
  exact ⟨h3, le_antisymm h1.2 (h4 _ ⟨h3.le, le_rfl⟩), h4⟩

/-- `τ(v)` has no ancestor. -/
theorem first_ancFree {z : ℝ≥0 → ℝ × ℝ} {j : Side} {b τ : ℝ≥0} {c : ℝ} (hb : b ∈ ancFree z) (h : b < τ) (h1 : coord j (z τ) = c)
    (h2 : ∀ u ∈ Icc b τ, c ≤ coord j (z u)) : τ ∈ ancFree z := by
  intro s hs hanc
  rcases lt_or_ge s b with h3 | h3
  · exact hb s hs ⟨h3, fun r hr => hanc.2 r ⟨hr.1, hr.2.trans h.le⟩⟩
  · have h4 := hanc.2 τ ⟨hanc.1, le_rfl⟩
    have h5 : coord j (z s) < coord j (z τ) := by cases j; exacts [h4.1, h4.2]
    exact (h2 s ⟨h3, hanc.1.le⟩).not_gt (h1 ▸ h5)

/-! ## One sample -/

/-- **26.Tr14a for one sample.** `Zc` is the pair of lengths, `hF` the plane theorem 21.F4, `hN` the null set of bad levels. -/
theorem visits_of {η : Contour} (Zc : C(ℝ, ℝ × ℝ)) (hF : ∀ s t, η.η s = η.η t ↔ (s, t) ∈ linkRel Zc univ) {z : ℝ≥0 → ℝ × ℝ}
    (hz : ∀ t : ℝ≥0, z t = Zc t) (hu : ∀ j c, ∃ t, coord j (z t) < c)
    (hN : ∀ j : Side, volume ((minVals fun u => coord j (Zc u)) ∪ Bad (fun u => coord j (Zc u)) fun u => coord j.opp (Zc u)) = 0)
    {j : Side} {a b : ℝ≥0} (H : IsJumpGap z j a b) :
    let l := coord j (z b) - coord j (z a)
    let τ := fun v : ℝ => firstBelow z j b (coord j (z a) + v)
    (∀ v ∈ Ioo 0 l, τ v ∈ ancFree z ∧ b < τ v) ∧ StrictAntiOn τ (Ioo 0 l) ∧
    ∀ᵐ v ∂volume.restrict (Ioo 0 l),
      {t : ℝ | η.η t = η.η (a + lastAt (gapExc z a b) j v)} = {((a + lastAt (gapExc z a b) j v : ℝ≥0) : ℝ), (τ v : ℝ)} := by
  intro l τ
  have hzc : Continuous z := by
    rw [show z = fun t : ℝ≥0 => Zc t from funext hz]; exact Zc.continuous.comp NNReal.continuous_coe
  have hτ : ∀ v ∈ Ioo 0 l, b < τ v ∧ coord j (z (τ v)) = coord j (z a) + v ∧ ∀ u ∈ Icc b (τ v), coord j (z a) + v ≤ coord j (z u) := fun v hv =>
    first_passage hzc (hu j) (by have := hv.2; simp only [l] at this; linarith)
  refine ⟨fun v hv => ⟨first_ancFree H.1.right (hτ v hv).1 (hτ v hv).2.1 (hτ v hv).2.2, (hτ v hv).1⟩, fun v hv v' hv' hlt => ?_, ?_⟩
  · by_contra hle
    have := (hτ v' hv').2.2 (τ v) ⟨(hτ v hv).1.le, not_lt.1 hle⟩
    rw [(hτ v hv).2.1] at this; linarith
  · have h0 : ∀ᵐ v : ℝ, coord j (z a) + v ∉ (minVals fun u => coord j (Zc u)) ∪ Bad (fun u => coord j (Zc u)) fun u => coord j.opp (Zc u) :=
      measure_eq_zero_iff_ae_notMem.1 ((measurePreserving_add_left volume (coord j (z a))).quasiMeasurePreserving.preimage_null (hN j))
    filter_upwards [ae_restrict_of_ae h0, ae_restrict_mem measurableSet_Ioo] with v hgood hv
    obtain ⟨r1, r2, r3⟩ := last_passage hzc H.1.lt hv
    obtain ⟨t1, t2, t3⟩ := hτ v hv
    set r : ℝ≥0 := a + lastAt (gapExc z a b) j v with hr
    have HP : Passages Zc j r b (τ v) (coord j (z a) + v) :=
      { lt := NNReal.coe_lt_coe.2 r1.2
        lt' := NNReal.coe_lt_coe.2 t1
        left := by rw [← hz]; exact r2
        right := by rw [← hz]; exact t2
        above := fun u hu => by
          have := r3 ⟨u, r.2.trans hu.1.le⟩ ⟨NNReal.coe_lt_coe.1 hu.1, NNReal.coe_le_coe.1 hu.2⟩
          rwa [hz ⟨u, _⟩] at this
        above' := fun u hu => by
          have := t3 ⟨u, b.2.trans hu.1⟩ ⟨NNReal.coe_le_coe.1 hu.1, NNReal.coe_le_coe.1 hu.2⟩
          rwa [hz ⟨u, _⟩] at this
        good := fun h => hgood (Or.inl h)
        good' := fun h => hgood (Or.inr h) }
    have er : (r : ℝ) = a + lastAt (gapExc z a b) j v := by rw [hr]; push_cast; rfl
    ext t
    rw [mem_ofPred_eq, ← er, eq_comm, hF, HP.linkRel]
    rfl

/-! ## The theorem -/

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0}

theorem n26_Tr14a (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ j a b, IsJumpGap z j a b →
        let l := coord j (z b) - coord j (z a)
        let τ := fun v : ℝ => firstBelow z j b (coord j (z a) + v)
        (∀ v ∈ Ioo 0 l, τ v ∈ ancFree z ∧ b < τ v) ∧ StrictAntiOn τ (Ioo 0 l) ∧
        ∀ᵐ v ∂volume.restrict (Ioo 0 l),
          {t : ℝ | η.η t = η.η (a + lastAt (gapExc z a b) j v)} = {((a + lastAt (gapExc z a b) j v : ℝ≥0) : ℝ), (τ v : ℝ)} := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have := hS.coupled.prob
  obtain ⟨σ', r, hσ', hr, h19⟩ := thm19_3 γ hγ'
  have hZ := (h19 P h ξ hS.coupled).1
  -- the two laws of the future path have the same parameters
  have hr' : 0 < r ∧ r < 1 := by
    have h1 := S31B1.planar_of_pair hZ (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
    have e1 := (h1.cov₁₁ 1 1).symm.trans (hS.bm.cov₁₁ 1 1)
    have e2 := (h1.cov₁₂ 1 1).symm.trans (hS.bm.cov₁₂ 1 1)
    have hb : bmCov ((1 : ℝ≥0) : ℝ) ((1 : ℝ≥0) : ℝ) = 1 := by simp [bmCov]
    rw [hb, mul_one, mul_one] at e1 e2
    rw [← e1] at e2
    have e3 := mul_right_cancel₀ (pow_ne_zero 2 hσ'.ne') e2
    rw [e3]; exact corr_mem hγ
  obtain ⟨M, hM⟩ := SkB.n21_F4 γ hγ'
  filter_upwards [hM P h ξ hS.coupled, ae_good hσ' hr' hZ, hZ.cont, MoT.Pf.S02_C0.ae_unbounded_below hS.pos hS.bm] with x h1 h2 h3 h4
  intro η z j a b H
  refine visits_of ⟨lengthPair γ (h x) η, h3⟩ (fun s t => (h1.1 ⟨lengthPair γ (h x) η, h3⟩ rfl s t).1) (fun t => rfl) (fun j c => ?_) h2 H
  cases j
  · exact (h4 c).1
  · exact (h4 c).2

end MoT.S26TR14
