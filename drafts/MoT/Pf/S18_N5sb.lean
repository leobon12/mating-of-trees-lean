/-
The contact clauses of 18.N18.5 and the tail clause of 18.N18.6 for two walks, from the property of their two times
against the walks from points: a contact of the two walks is a contact of the first one with the walk from a point which
shares a late tail with the second.
-/
import MoT.Pf.S18_N5sa
import MoT.Pf.S18_N5b
import MoT.Pf.S18_N6a
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N27_1ShortTail
import IGBlueprint.Lib.N24_5I

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open IGBlueprint.Lib.N60_4Fin (run_cont)
open scoped unitInterval Topology ENNReal

namespace MoT.Pf.S18_N5s

/-- A curve which is at each point at countably many of its times only. -/
def Thin (A : Curve) : Prop := ∀ x : Sph, {a ∈ Ioo (0 : ℝ) 1 | A.run a = x}.Countable

lemma thinAt_iff {γ : ℝ} {c : Contour} {u : ℝ} : ThinAt γ c u ↔ ∀ i, Thin (walk (γ ^ 2) c u i) := Iff.rfl

/-- The curve ends at the point at infinity and is there at its last time only. -/
def Ended (A : Curve) : Prop := A.finish = pole ∧ A.times pole = {1}

lemma Ended.eq_one {A : Curve} (h : Ended A) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hp : A.run a = pole) : a = 1 := by
  have : a ∈ A.times pole := ⟨ha, hp⟩
  rwa [h.2] at this

/-! ### Parts -/

lemma curve_eq_of_dist {X Y : Curve} (h : dist X Y = 0) : X = Y := by
  have h' : matchCost (Quot.out X) (Quot.out Y) = 0 := h
  calc X = Curve.ofRaw (Quot.out X) := (Quot.out_eq X).symm
    _ = Curve.ofRaw (Quot.out Y) := Quot.sound h'
    _ = Y := Quot.out_eq Y

lemma run_proj (A : Curve) (a : ℝ) : A.run a = A.rep (projIcc (0 : ℝ) 1 zero_le_one a) := by
  unfold Curve.run
  split_ifs with h h0
  · rw [projIcc_of_mem zero_le_one h]
  · rw [projIcc_of_le_left zero_le_one h0.le]
    rfl
  · have h1 : (1 : ℝ) ≤ a := by
      by_contra hc
      exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
    rw [projIcc_of_right_le zero_le_one h1]
    rfl

lemma run_part_zero (A : Curve) (a b : ℝ) : (A.part a b).run 0 = A.run a := by
  rw [IGBlueprint.Lib.CurveMeas.part_eq_partOf]
  have h := IGBlueprint.Lib.N4_3Rep.start_ofRaw (IGBlueprint.Lib.CurveMeas.partOf A.rep a b)
  show (Curve.ofRaw _).start = _
  rw [h, run_proj]
  show A.rep (IGBlueprint.Lib.CurveMeas.aff a b 0) = _
  congr 1
  unfold IGBlueprint.Lib.CurveMeas.aff
  simp

lemma partOf_rep_one (A : Curve) {p : ℝ} (u : I) :
    IGBlueprint.Lib.CurveMeas.partOf A.rep p 1 u = A.run (p + (1 - p) * u) := by
  rw [run_proj]
  rfl

lemma not_const {A : Curve} (hA : Thin A) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ¬ ∀ x ∈ Icc a b, A.run x = A.run a := by
  intro h
  have hsub : Ioo a b ⊆ {x ∈ Ioo (0 : ℝ) 1 | A.run x = A.run a} := fun x hx =>
    ⟨⟨ha.trans_lt hx.1, hx.2.trans_le hb⟩, h x ⟨hx.1.le, hx.2.le⟩⟩
  have := (hA (A.run a)).mono hsub
  exact (Cardinal.Real.Ioo_countable_iff.1 this).not_gt hab

lemma nowhere_partOf {A : Curve} (hA : Thin A) {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (a b : I) (hab : a < b) :
    ¬ ∀ t ∈ Icc a b, IGBlueprint.Lib.CurveMeas.partOf A.rep p 1 t = IGBlueprint.Lib.CurveMeas.partOf A.rep p 1 a := by
  intro h
  have h1 : (0 : ℝ) < 1 - p := by linarith [hp.2]
  have hab' : (a : ℝ) < b := hab
  refine not_const hA (a := p + (1 - p) * a) (b := p + (1 - p) * b) ?_ (by nlinarith) (by nlinarith [b.2.2]) ?_
  · have := mul_nonneg h1.le a.2.1
    linarith [hp.1]
  intro x hx
  set t : ℝ := (x - p) / (1 - p) with ht
  have htab : t ∈ Icc (a : ℝ) b := by
    constructor
    · rw [ht, le_div_iff₀ h1]; linarith [hx.1]
    · rw [ht, div_le_iff₀ h1]; linarith [hx.2]
  have htI : t ∈ unitInterval := ⟨a.2.1.trans htab.1, htab.2.trans b.2.2⟩
  have := h ⟨t, htI⟩ ⟨htab.1, htab.2⟩
  rw [partOf_rep_one A, partOf_rep_one A] at this
  have e : p + (1 - p) * t = x := by rw [ht]; field_simp; ring
  rwa [e] at this

/-- **Equal tails are one path up to an increasing change of time.** -/
lemma corr {A W : Curve} (hA : Thin A) (hW : Thin W) {p q : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) (hq : q ∈ Ico (0 : ℝ) 1)
    (h : A.part p 1 = W.part q 1) :
    ∃ φ : ℝ → ℝ, StrictMonoOn φ (Icc p 1) ∧ ContinuousOn φ (Icc p 1) ∧ φ p = q ∧ φ 1 = 1 ∧
      ∀ x ∈ Icc p 1, W.run (φ x) = A.run x := by
  rw [IGBlueprint.Lib.CurveMeas.part_eq_partOf, IGBlueprint.Lib.CurveMeas.part_eq_partOf] at h
  obtain ⟨e, he⟩ := IGBlueprint.Lib.N27_1.Q025.Items.Transfer.exists_orderIso_of_matchCost
    (IGBlueprint.Lib.N24_5.matchCost_zero_of_eq h) (nowhere_partOf hA hp) (nowhere_partOf hW hq)
  have h1 : (0 : ℝ) < 1 - p := by linarith [hp.2]
  have h2 : (0 : ℝ) < 1 - q := by linarith [hq.2]
  let E : ℝ → ℝ := fun s => (e (projIcc (0 : ℝ) 1 zero_le_one s) : ℝ)
  have hE : ∀ s (hs : s ∈ unitInterval), E s = (e ⟨s, hs⟩ : ℝ) := fun s hs => by
    simp only [E, projIcc_of_mem zero_le_one hs]
  set φ : ℝ → ℝ := fun x => q + (1 - q) * E ((x - p) / (1 - p)) with hφ
  have hmem : ∀ x ∈ Icc p 1, (x - p) / (1 - p) ∈ unitInterval := fun x hx =>
    ⟨div_nonneg (by linarith [hx.1]) h1.le, (div_le_one h1).2 (by linarith [hx.2])⟩
  have e0 : e 0 = 0 := by
    have : (0 : I) = ⊥ := rfl
    rw [this, e.map_bot]
  have e1 : e 1 = 1 := by
    have : (1 : I) = ⊤ := rfl
    rw [this, e.map_top]
  refine ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    have hlt : (x - p) / (1 - p) < (y - p) / (1 - p) := by
      exact div_lt_div_of_pos_right (by linarith) h1
    have : E ((x - p) / (1 - p)) < E ((y - p) / (1 - p)) := by
      rw [hE _ (hmem x hx), hE _ (hmem y hy)]
      exact e.strictMono (show (⟨_, hmem x hx⟩ : I) < ⟨_, hmem y hy⟩ from hlt)
    simp only [hφ]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left this h2)
  · have hc : Continuous E := continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)
    exact (continuous_const.add (continuous_const.mul
      (hc.comp ((continuous_id.sub continuous_const).div_const _)))).continuousOn
  · have : E ((p - p) / (1 - p)) = 0 := by
      rw [sub_self, zero_div, hE 0 unitInterval.zero_mem]
      exact congrArg Subtype.val e0
    simp only [hφ, this, mul_zero, add_zero]
  · have : E ((1 - p) / (1 - p)) = 1 := by
      rw [div_self h1.ne', hE 1 unitInterval.one_mem]
      exact congrArg Subtype.val e1
    simp only [hφ, this]
    ring
  · intro x hx
    have hs := hmem x hx
    have := he ⟨_, hs⟩
    rw [partOf_rep_one A, partOf_rep_one W] at this
    have ex : p + (1 - p) * ((x - p) / (1 - p)) = x := by field_simp; ring
    simp only at this
    rw [ex] at this
    have ey : φ x = q + (1 - q) * (e ⟨_, hs⟩ : ℝ) := by simp only [hφ, hE _ hs]
    rw [ey, this]

/-- **A common tail goes on**: at every later time of the first curve the tails are again common. -/
lemma tail_later {A W : Curve} (hA : Thin A) (hW : Thin W) {p q x : ℝ} (h : (p, q) ∈ A.tailPairs W)
    (hx : x ∈ Ico p 1) : ∃ y, (x, y) ∈ A.tailPairs W ∧ q ≤ y ∧ (p < x → q < y) ∧ W.run y = A.run x := by
  obtain ⟨hp, hq, he⟩ := h
  obtain ⟨φ, hm, hc, h0, h1, hr⟩ := corr hA hW ⟨hp.1.le, hp.2⟩ ⟨hq.1.le, hq.2⟩ he
  have hpI : p ∈ Icc p 1 := ⟨le_rfl, hp.2.le⟩
  have hxI : x ∈ Icc p 1 := ⟨hx.1, hx.2.le⟩
  have h1I : (1 : ℝ) ∈ Icc p 1 := ⟨hp.2.le, le_rfl⟩
  have hqy : q ≤ φ x := by
    have := hm.monotoneOn hpI hxI hx.1
    rwa [h0] at this
  have hy1 : φ x < 1 := by
    have := hm hxI h1I hx.2
    rwa [h1] at this
  have hlt' : p < x → q < φ x := fun hlt => by
    have := hm hpI hxI hlt
    rwa [h0] at this
  refine ⟨φ x, ⟨⟨hp.1.trans_le hx.1, hx.2⟩, ⟨hq.1.trans_le hqy, hy1⟩, ?_⟩, hqy,
    hlt', hr x hxI⟩
  have hsub : Icc x 1 ⊆ Icc p 1 := Icc_subset_Icc_left hx.1
  have := IGBlueprint.Lib.N47_2Fin.part_of (d := W) hx.2.le
    (hc.mono hsub) (hm.monotoneOn.mono hsub) (fun t ht => hr t (hsub ht))
  rw [h1] at this
  exact this.symm

lemma tail_swap {A W : Curve} {p q : ℝ} (h : (p, q) ∈ A.tailPairs W) : (q, p) ∈ W.tailPairs A :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

lemma tail_run {A W : Curve} {p q : ℝ} (h : (p, q) ∈ A.tailPairs W) : A.run p = W.run q := by
  have := congrArg (fun c : Curve => c.run 0) h.2.2
  simpa only [run_part_zero] using this

lemma tail_trans {A B C : Curve} (hA : Thin A) (hB : Thin B) (hC : Thin C) (h : (A.tailPairs B).Nonempty)
    (h' : (B.tailPairs C).Nonempty) : (A.tailPairs C).Nonempty := by
  obtain ⟨⟨a, b⟩, hab⟩ := h
  obtain ⟨⟨b', c⟩, hbc⟩ := h'
  have hm : max b b' < 1 := max_lt hab.2.1.2 hbc.1.2
  obtain ⟨a₁, h1, -, -, -⟩ := tail_later hB hA (tail_swap hab) (x := max b b') ⟨le_max_left _ _, hm⟩
  obtain ⟨c₁, h2, -, -, -⟩ := tail_later hB hC hbc (x := max b b') ⟨le_max_right _ _, hm⟩
  exact ⟨(a₁, c₁), h1.2.1, h2.2.1, h1.2.2.symm.trans h2.2.2⟩

/-! ### The merger -/

/-- A curve has one common tail only with each of its own tails. -/
lemma tail_unique {A W : Curve} (hW : Thin W) (hE : Ended W) {p q q' : ℝ} (h : (p, q) ∈ A.tailPairs W)
    (h' : (p, q') ∈ A.tailPairs W) : q = q' := by
  by_contra hne
  wlog hlt : q < q' generalizing q q'
  · exact this h' h (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hq := h.2.1
  set Q : Set ℝ := {r ∈ Icc q 1 | MoT.Pf.S18_N6.tailGap (W, W) (r, q) = 0} with hQ
  have hQc : IsClosed Q := by
    have : Continuous fun r : ℝ => MoT.Pf.S18_N6.tailGap (W, W) (r, q) :=
      (MoT.Pf.S18_N6.continuous_tailGap (W, W)).comp (continuous_id.prodMk continuous_const)
    exact isClosed_Icc.inter (isClosed_eq this continuous_const)
  have hmemQ : ∀ r ∈ Icc q 1, W.part r 1 = W.part q 1 → r ∈ Q := fun r hr he => by
    refine ⟨hr, ?_⟩
    show dist (W.part r 1) (W.part q 1) = 0
    rw [he, dist_self]
  have heq : W.part q' 1 = W.part q 1 := h'.2.2.symm.trans h.2.2
  have hq'Q : q' ∈ Q := hmemQ q' ⟨hlt.le, h'.2.1.2.le⟩ heq
  have hbdd : BddAbove Q := ⟨1, fun r hr => hr.1.2⟩
  have hs := hQc.csSup_mem ⟨q', hq'Q⟩ hbdd
  set s := sSup Q with hsdef
  have hqs : q < s := hlt.trans_le (le_csSup hbdd hq'Q)
  have hsq : W.part s 1 = W.part q 1 := by
    have h0 : dist (W.part s 1) (W.part q 1) = 0 := hs.2
    exact curve_eq_of_dist h0
  rcases lt_or_eq_of_le hs.1.2 with hs1 | hs1
  · have hqq : (q, s) ∈ W.tailPairs W := ⟨hq, ⟨hq.1.trans hqs, hs1⟩, hsq.symm⟩
    obtain ⟨y, hy, -, hsy, -⟩ := tail_later hW hW hqq (x := s) ⟨hqs.le, hs1⟩
    have hyQ : y ∈ Q := hmemQ y ⟨(hqs.trans (hsy hqs)).le, hy.2.1.2.le⟩ (hy.2.2.symm.trans hsq)
    exact (le_csSup hbdd hyQ).not_gt (hsy hqs)
  · have hr : W.run q = W.run 1 := by
      have := congrArg (fun c : Curve => c.run 0) hsq
      simp only [run_part_zero] at this
      rw [← this, hs1]
    have : q = 1 := hE.eq_one ⟨hq.1.le, hq.2.le⟩ (hr.trans hE.1)
    exact hq.2.ne this

/-- **The merger of two walks is their least common tail**, when neither passes through the start of the other. -/
lemma isLeast_merger {A B : Curve} (hA : Thin A) (hB : Thin B) (hAe : Ended A) (hBe : Ended B)
    (hAB : A.start ∉ B.trace) (hBA : B.start ∉ A.trace) (hne : (A.tailPairs B).Nonempty) :
    IsLeast (A.tailPairs B) (A.merger B) := by
  set S : Set ℝ := Prod.fst '' A.tailPairs B with hS
  have hSne : S.Nonempty := hne.image _
  have hSb : BddBelow S := ⟨0, by rintro _ ⟨x, hx, rfl⟩; exact hx.1.1.le⟩
  set T := closure (A.tailPairs B) with hT
  have hsq : A.tailPairs B ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun x hx =>
    ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2.1⟩
  have hTc : IsCompact T := (isCompact_Icc.prod isCompact_Icc).closure_of_subset hsq
  have hgap : T ⊆ {x | MoT.Pf.S18_N6.tailGap (A, B) x = 0} := by
    refine closure_minimal (fun x hx => ?_) (isClosed_eq (MoT.Pf.S18_N6.continuous_tailGap _) continuous_const)
    show dist (A.part x.1 1) (B.part x.2 1) = 0
    rw [hx.2.2, dist_self]
  have himc : IsClosed (Prod.fst '' T) := (hTc.image continuous_fst).isClosed
  have hmem : sInf S ∈ Prod.fst '' T :=
    closure_minimal (image_mono subset_closure) himc (csInf_mem_closure hSne hSb)
  obtain ⟨⟨p, q⟩, hpq, hp⟩ := hmem
  have hp' : p = sInf S := hp
  have hbox : (p, q) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 :=
    closure_minimal hsq (isClosed_Icc.prod isClosed_Icc) hpq
  have hd := hgap hpq
  simp only [mem_ofPred_eq, MoT.Pf.S18_N6.tailGap] at hd
  have heq : A.part p 1 = B.part q 1 := curve_eq_of_dist hd
  have hrun : A.run p = B.run q := by
    have := congrArg (fun c : Curve => c.run 0) heq
    simpa only [run_part_zero] using this
  obtain ⟨x₀, hx₀⟩ := hne
  have hple : ∀ x ∈ A.tailPairs B, p ≤ x.1 := fun x hx => by
    rw [hp']
    exact csInf_le hSb (mem_image_of_mem Prod.fst hx)
  have hp1 : p < 1 := (hple x₀ hx₀).trans_lt hx₀.1.2
  have hp0 : 0 < p := by
    refine lt_of_le_of_ne hbox.1.1 fun h0 => ?_
    refine hAB ⟨q, hbox.2, ?_⟩
    rw [← hrun, ← h0]
    rfl
  have hq0 : 0 < q := by
    refine lt_of_le_of_ne hbox.2.1 fun h0 => ?_
    refine hBA ⟨p, hbox.1, ?_⟩
    rw [hrun, ← h0]
    rfl
  have hq1 : q < 1 := by
    refine lt_of_le_of_ne hbox.2.2 fun h1 => ?_
    have h2 : A.run p = pole := by
      rw [hrun, h1]
      exact hBe.1
    exact hp1.ne (hAe.eq_one hbox.1 h2)
  have hL : (p, q) ∈ A.tailPairs B := ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩, heq⟩
  have hleast : IsLeast (A.tailPairs B) (p, q) := by
    refine ⟨hL, fun x hx => ?_⟩
    have hpx : p ≤ x.1 := hple x hx
    obtain ⟨y, hy, hqy, -, -⟩ := tail_later hA hB hL (x := x.1) ⟨hpx, hx.1.2⟩
    have : y = x.2 := tail_unique hB hBe hy hx
    rw [this] at hqy
    exact ⟨hpx, hqy⟩
  unfold Curve.merger
  exact Classical.epsilon_spec (p := IsLeast (A.tailPairs B)) ⟨_, hleast⟩

/-! ### The contacts -/

section

variable {A B : Curve} {W : ℂ → Curve} {ν : Measure ℝ}

/-- Countably many points whose walks share a tail with `B` from arbitrarily early on. -/
lemma exists_seq {Good : ℂ → Prop} (hG : ∀ᵐ w : ℂ, Good w)
    (hD : ∀ δ > (0 : ℝ), volume {w : ℂ | ∃ p ∈ B.tailPairs (W w), p.1 < δ} ≠ 0) :
    ∃ w : ℕ → ℂ, (∀ n, Good (w n)) ∧ ∀ b ∈ Ioo (0 : ℝ) 1, ∃ n, ∃ p ∈ B.tailPairs (W (w n)), p.1 < b := by
  have h : ∀ n : ℕ, ∃ w, Good w ∧ ∃ p ∈ B.tailPairs (W w), p.1 < 1 / ((n : ℝ) + 1) := fun n => by
    by_contra hc
    refine hD (1 / ((n : ℝ) + 1)) (by positivity) (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [hG] with w hw hmem
    exact hc ⟨w, hw, hmem⟩
  choose w h1 h2 using h
  refine ⟨w, h1, fun b hb => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hb.1
  obtain ⟨p, hp, hlt⟩ := h2 n
  exact ⟨n, p, hp, hlt.trans hn⟩

/-- **A meeting of `A` with `B` is one with a walk from a point**, at a time of that walk which shares its tail. -/
lemma meet (hB : Thin B) (hBe : Ended B) (hAe : Ended A) {w : ℕ → ℂ} (hW : ∀ n, Thin (W (w n)))
    (hw : ∀ b ∈ Ioo (0 : ℝ) 1, ∃ n, ∃ p ∈ B.tailPairs (W (w n)), p.1 < b) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) (h : A.run a = B.run b) (h0 : A.run a ≠ B.start) :
    b ∈ Ioo (0 : ℝ) 1 ∧ ∃ n b', b' ∈ Ioo (0 : ℝ) 1 ∧ (b, b') ∈ B.tailPairs (W (w n)) ∧ A.run a = (W (w n)).run b' := by
  have hb0 : 0 < b := lt_of_le_of_ne hb.1 fun e => h0 (by rw [h, ← e]; rfl)
  have hb1 : b < 1 := by
    refine lt_of_le_of_ne hb.2 fun e => ?_
    have : A.run a = pole := by
      rw [h, e]
      exact hBe.1
    exact ha.2.ne (hAe.eq_one (Ioo_subset_Icc_self ha) this)
  refine ⟨⟨hb0, hb1⟩, ?_⟩
  obtain ⟨n, p, hp, hlt⟩ := hw b ⟨hb0, hb1⟩
  obtain ⟨y, hy, -, -, hr⟩ := tail_later hB (hW n) hp (x := b) ⟨hlt.le, hb1⟩
  exact ⟨n, y, hy.2.1, hy, h.trans hr.symm⟩

/-- **Contacts with the other colour have no length.** -/
lemma null_opp (hA : Thin A) (hB : Thin B) (hAe : Ended A) (hBe : Ended B) (hat : ∀ a, ν {a} = 0)
    (hW : ∀ᵐ w : ℂ, Thin (W w) ∧ ν (contacts A (W w) False) = 0)
    (hD : ∀ δ > (0 : ℝ), volume {w : ℂ | ∃ p ∈ B.tailPairs (W w), p.1 < δ} ≠ 0) :
    ν {a ∈ Ioo (0 : ℝ) 1 | A.run a ∈ B.trace} = 0 := by
  obtain ⟨w, hg, hw⟩ := exists_seq hW hD
  have hsub : {a ∈ Ioo (0 : ℝ) 1 | A.run a ∈ B.trace} ⊆
      {a ∈ Ioo (0 : ℝ) 1 | A.run a = B.start} ∪ ⋃ n, contacts A (W (w n)) False := by
    rintro a ⟨ha, b, hb, h⟩
    by_cases h0 : A.run a = B.start
    · exact Or.inl ⟨ha, h0⟩
    obtain ⟨-, n, b', hb', -, hr⟩ := meet hB hBe hAe (fun n => (hg n).1) hw ha hb h.symm h0
    exact Or.inr (mem_iUnion.2 ⟨n, ha, b', hb', hr, False.elim⟩)
  have hctbl : ν {a ∈ Ioo (0 : ℝ) 1 | A.run a = B.start} = 0 := by
    rw [← biUnion_of_singleton {a ∈ Ioo (0 : ℝ) 1 | A.run a = B.start}]
    exact (measure_biUnion_null_iff (hA _)).2 fun a _ => hat a
  exact measure_mono_null hsub (measure_union_null hctbl (measure_iUnion_null fun n => (hg n).2))

/-- **Contacts with the same colour, before or after the merger, have no length.** `P` says which times `b` of `B` are
looked at; no meeting at such a time is a common tail. -/
lemma null_same (hA : Thin A) (hB : Thin B) (hAe : Ended A) (hBe : Ended B) (hat : ∀ a, ν {a} = 0)
    (hW : ∀ᵐ w : ℂ, Thin (W w) ∧ ν (contacts A (W w) True) = 0)
    (hD : ∀ δ > (0 : ℝ), volume {w : ℂ | ∃ p ∈ B.tailPairs (W w), p.1 < δ} ≠ 0) (E : Set ℝ)
    (hE : ∀ a ∈ E, a ∈ Ioo (0 : ℝ) 1 ∧ ∃ b ∈ Icc (0 : ℝ) 1, A.run a = B.run b ∧ (a, b) ∉ A.tailPairs B) :
    ν E = 0 := by
  obtain ⟨w, hg, hw⟩ := exists_seq hW hD
  have hsub : E ⊆ {a ∈ Ioo (0 : ℝ) 1 | A.run a = B.start} ∪ ⋃ n, contacts A (W (w n)) True := by
    intro a haE
    obtain ⟨ha, b, hb, h, hnt⟩ := hE a haE
    by_cases h0 : A.run a = B.start
    · exact Or.inl ⟨ha, h0⟩
    obtain ⟨hb', n, b', hbI, hbt, hr⟩ := meet hB hBe hAe (fun n => (hg n).1) hw ha hb h h0
    refine Or.inr (mem_iUnion.2 ⟨n, ha, b', hbI, hr, fun _ he => hnt ?_⟩)
    exact ⟨ha, hb', he.trans hbt.2.2.symm⟩
  have hctbl : ν {a ∈ Ioo (0 : ℝ) 1 | A.run a = B.start} = 0 := by
    rw [← biUnion_of_singleton {a ∈ Ioo (0 : ℝ) 1 | A.run a = B.start}]
    exact (measure_biUnion_null_iff (hA _)).2 fun a _ => hat a
  exact measure_mono_null hsub (measure_union_null hctbl (measure_iUnion_null fun n => (hg n).2))

end

/-- A set of no common length is null in every shore chart. -/
lemma sideNull_of_null {γ : ℝ} {h : PlaneField} {A : Curve} {ν : Measure ℝ} {E : Set ℝ}
    (hν : IsCommonLength γ h A ν) (hE : ν E = 0) : MoT.Pf.S18_N5.SideNull γ h A E := by
  have hF : ν (toMeasurable ν E) = 0 := by rw [measure_toMeasurable, hE]
  refine ⟨fun _ => toMeasurable ν E, ∅, countable_empty, ?_, fun _ => measurableSet_toMeasurable _ _, fun i => ?_⟩
  · exact fun a ha => Or.inl (Or.inl (subset_toMeasurable ν E ha))
  obtain ⟨T, hT⟩ := MoT.Pf.S18_N5.exists_readCharts A i
  refine ⟨T, hT, fun c hc => ?_⟩
  have hch := hT.chart c hc
  have hJ : MeasurableSet c.2.1 := hch.isOpen.measurableSet
  have h1 := Measure.le_map_apply (hch.cont.aemeasurable (μ := qLenOn γ c.2.1 (chg γ hWin (localCoord c.1) h)) hJ)
    (toMeasurable ν E)
  rw [← (hν i).2 _ _ _ hch, Measure.restrict_apply' hJ, inter_comm] at h1
  refine le_antisymm (h1.trans ?_) zero_le
  exact (Measure.restrict_apply_le _ _).trans hF.le

end MoT.Pf.S18_N5s
