import MoT.Num.N15Labels
import MoT.Num.N15Block
import MoT.S15A4H

/-!
# 15.2 and 15.3: the chain at the contact with label `s` is the Poisson family after `s` (deterministic)

* `total`, `longer_iff`: the total left length of a chain, a Borel function; so `recordB` is Borel (`meas_recordB`), and for the thin wedge its default does not occur (`wedge_long`).
* `Sits`: the excursions of a block, in their order, are entries of the labelled family `r`, for the field with the constant `-c` added.
* `read`: then, for a label `s` which is not a label of `r`, the record `B_L` of the chain at the contact with label `s`, for the field `h + b`, is for all large `b` the record of the family after `s` with
  the constant `b + c`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6 MoT.Sk15

variable {γ w L : ℝ}

/-! ### The total length -/

/-- The total left length of a chain. -/
def total (γ : ℝ) : Chain (Bead γ) → ℝ≥0∞ := Quotient.lift (fun r => ∑' j, entry (beadLen γ .left) r j) fun _ _ h => S15A4.sum_same _ h

theorem meas_total (γ : ℝ) : Measurable (total γ) :=
  measurable_from_quotient.2 (Measurable.tsum fun j => S15A4.meas_entry (S15A4.meas_beadLen γ .left) j)

/-- "Longer than `L`" in terms of the total length. -/
theorem longer_iff {C : Chain (Bead γ)} : LongerThan γ L C ↔ ENNReal.ofReal L < total γ C := by
  constructor
  · rintro ⟨r, rfl, h⟩; exact h
  · intro h
    obtain ⟨r, rfl⟩ := Quotient.exists_rep C
    exact ⟨r, rfl, h⟩

/-- The record `B_L` is a Borel function of the chain. -/
theorem meas_recordB (γ L : ℝ) : Measurable (recordB γ L) :=
  Measurable.ite (by simp only [longer_iff]; exact measurableSet_lt measurable_const (meas_total γ)) (S15A4.meas_record γ L) measurable_const

/-- The total length of a raised family. -/
theorem total_raise (γ b : ℝ) (r : RawChain HField) : total γ (plainBeads γ (raise b r)) = ∑' j, entry (sz γ b) r j := by
  refine tsum_congr fun j => ?_
  show entry (beadLen γ .left) ((raise b r).map (Bead.of γ)) j = _
  unfold raise
  rw [entry_map', entry_map']; rfl

/-- The thin wedge is infinitely long, so its records have no default. -/
theorem wedge_long (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (L : ℝ) : ∀ᵐ C ∂wedge γ w, recordB γ L C = record γ L C := by
  have h0 := MoT.GEN.ae_wedge_area_length hγ hw
  rw [thin_eq hw'] at h0
  have h1 : ∀ᵐ r ∂thinRaw γ w, ENNReal.ofReal L < total γ (plainBeads γ r) := by
    filter_upwards [MoT.GEN.ae_thin hγ hw hw', h0] with r hr hl
    have e : total γ (plainBeads γ r) = ∑' i, if (r i).isSome then bankTotal γ (fieldAt r i) .left else 0 := by
      refine tsum_congr fun i => ?_
      show entry (beadLen γ .left) (r.map (Bead.of γ)) i = _
      rw [entry_map']
      rcases h : r i with _ | ⟨l, k⟩
      · simp [entry, h]
      · have h2 : fieldAt r i = k := by simp [fieldAt, h]
        have h3 : entry (beadLen γ .left ∘ Bead.of γ) r i = beadLen γ .left (Bead.of γ k) := by simp [entry, h]
        rw [h3, beadLen_eq fun a ha => S13R3.bank_dil (hl i l k h).2.1 ha .left, h2]; simp
    rw [e, (hr.2.2.2 .left).2]
    exact ENNReal.ofReal_lt_top
  have h2 : MeasurableSet {C : Chain (Bead γ) | ENNReal.ofReal L < total γ C} := measurableSet_lt measurable_const (meas_total γ)
  rw [show wedge γ w = (thinRaw γ w).map (plainBeads γ) by unfold wedge; rw [thin_eq hw']]
  exact ((ae_map_iff (measurable_plainBeads γ).aemeasurable h2).2 h1).mono fun C hC => ite_eq_left (longer_iff.2 hC)

/-! ### The chain at a contact -/

variable {a : Stage} {T : ℝ≥0} {k : HField} {lam : ℝ≥0 → ℝ≥0} {ρ K c : ℝ} {sz' : ArcGap a T → ℝ≥0∞} {r : RawChain HField} {e : ArcGap a T → ℕ}

/-- An excursion before `t` is one before `T`. -/
def up {t : ℝ≥0} (h : t ≤ T) (g : ArcGap a t) : ArcGap a T := ⟨g.1, g.2.1, g.2.2.trans h⟩

theorem arc_up {t : ℝ≥0} (h : t ≤ T) {g : ArcGap a t} {F : ℂ → ℂ} {x y : ℝ → ℝ} : ArcChart (up h g) F x y ↔ ArcChart g F x y :=
  ⟨fun H => ⟨H.conf, H.run, H.low, H.anti, H.cont, H.onto, H.up, H.neg, H.pos⟩,
    fun H => ⟨H.conf, H.run, H.low, H.anti, H.cont, H.onto, H.up, H.neg, H.pos⟩⟩

/-- The excursions of the block sit in the family `r`, for the field `k` with the constant `-c` added. -/
structure Sits (γ : ℝ) (a : Stage) (T : ℝ≥0) (k : HField) (c : ℝ) (lam : ℝ≥0 → ℝ≥0) (r : RawChain HField) (e : ArcGap a T → ℕ) : Prop where
  init : ∃ Λ : ℝ≥0, Anc6.Initial r Λ (range e)
  chart : ∀ g : ArcGap a T, ∃ F x y, ArcChart g F x y
  sits : ∀ (F : ArcGap a T → ℂ → ℂ) (x y : ArcGap a T → ℝ → ℝ), (∀ g, ArcChart g (F g) (x g) (y g)) →
    Anc6.SitsIn ArcGap.before (fun g => Bead.of γ (chartField γ (shift k (-c)) (F g))) r e
  label : ∀ g : ArcGap a T, (lam g.1.1 : ℝ) = lab r (e g)

/-- The hitting time of a contact is its contact time. -/
theorem hit_eq (h : Chord a) {t : ℝ≥0} (ht : t ∈ zeros a) : hitTime a (a.η t).re = t := by
  have e : {s | a.η s = ((a.η t).re : ℂ)} = {t} := by
    ext s
    rw [mem_ofPred_eq, ← real_eq ((mem_zeros h).1 ht)]
    exact h.inj.eq_iff
  unfold hitTime
  rw [e, csInf_singleton]

/-- Some excursion before the contact with label `s` has a larger label. -/
theorem gap_after (B : Block γ w a T k lam ρ K sz') {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) : ∃ g : ArcGap a T, g.1.1 < timeOf lam s := by
  by_contra! hc
  have e : ∀ ε, {g : ArcGap a T | 0 ≤ g.1.1 ∧ ENNReal.ofReal ε < sz' g} = {g | timeOf lam s ≤ g.1.1 ∧ ENNReal.ofReal ε < sz' g} := fun ε => by
    ext g; exact ⟨fun h => ⟨hc g, h.2⟩, fun h => ⟨zero_le, h.2⟩⟩
  have h1 := B.count 0 zero_le
  simp only [e] at h1
  have h2 := tendsto_nhds_unique h1 (B.count _ (timeOf_le B.zero s))
  have h3 : (lam 0 : ℝ) = lam (timeOf lam s) := h2
  rw [timeOf_eq B.cont B.zero hs] at h3
  exact hs.2.ne' h3

/-- **The record at the contact with label `s`** for a high constant. -/
theorem read (B : Block γ w a T k lam ρ K sz') (S : Sits γ a T k c lam r e) {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ))
    (hn : ∀ n, (r n).isSome → lab r n ≠ s)
    (hl : ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, ∀ᶠ b in atTop, ENNReal.ofReal L ≤ tot γ (s + δ) b (fut s r)) :
    ∀ᶠ b in atTop, recordB γ L (chainAt γ (a, k) (loc a lam s) b) = recf γ L (fut s r, b + c) := by
  set t := timeOf lam s with ht
  have hz := B.timeOf_zero hs
  have hT : t ≤ T := timeOf_le B.zero s
  have hls : (lam t : ℝ) = s := timeOf_eq B.cont B.zero hs
  let e' : ArcGap a t → ℕ := fun g => e (up hT g)
  -- the charts
  choose F₀ x₀ y₀ h₀ using S.chart
  have hsit := S.sits F₀ x₀ y₀ h₀
  have hsome : ∀ g, (r (e g)).isSome := hsit.some
  -- the numbers of the excursions before the contact
  have hsub : ∀ g : ArcGap a t, s < lab r (e' g) := fun g => by
    have h1 : lam (up hT g).1.1 = lam g.1.2 := (B.flat (up hT g) _ ⟨g.2.1.lt.le, le_rfl⟩).symm
    have h2 : s ≤ lab r (e' g) := by
      rw [← hls, ← S.label, h1]; exact NNReal.coe_le_coe.2 (B.anti g.2.2)
    exact lt_of_le_of_ne h2 (hn _ (hsome _)).symm
  obtain ⟨δ, hδ, hJ⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ n, (r n).isSome → s < lab r n → lab r n < s + δ → n ∈ range e' := by
    obtain ⟨g, hg⟩ := gap_after B hs
    have h1 : s ≤ lab r (e g) := by rw [← hls, ← S.label]; exact NNReal.coe_le_coe.2 (B.anti hg.le)
    have h2 : s < lab r (e g) := lt_of_le_of_ne h1 (hn _ (hsome _)).symm
    refine ⟨lab r (e g) - s, sub_pos.2 h2, fun n h3 h4 h5 => ?_⟩
    have h6 : n ∈ range e := by
      obtain ⟨Λ, hI⟩ := S.init
      have h7 : ENNReal.ofReal (lab r n) ≤ ENNReal.ofReal (lab r (e g)) := ENNReal.ofReal_le_ofReal (by linarith)
      have h8 : e g ∈ range e := mem_range_self g
      rcases hI with h | h <;> rw [h] at h8 ⊢
      · exact ⟨h3, h7.trans_lt h8.2⟩
      · exact ⟨h3, h7.trans h8.2⟩
    obtain ⟨g', rfl⟩ := h6
    refine ⟨⟨g'.1, g'.2.1, not_lt.1 fun h7 => ?_⟩, rfl⟩
    have h8 : t ≤ g'.1.1 := not_lt.1 fun h9 => g'.2.1.empty t ⟨h9, h7⟩ hz
    have h9 : lab r (e g') ≤ s := by rw [← S.label, ← hls]; exact NNReal.coe_le_coe.2 (B.anti h8)
    exact h9.not_gt h4
  -- the sitting of the excursions before the contact
  have hS : ∀ (F : ArcGap a t → ℂ → ℂ) (x y : ArcGap a t → ℝ → ℝ), (∀ g, ArcChart g (F g) (x g) (y g)) →
      Anc6.SitsIn ArcGap.before (fun g => Bead.of γ (chartField γ (shift k (-c)) (F g))) r e' := fun F x y hF => by
    let F' : ArcGap a T → ℂ → ℂ := fun g => if h : g.1.2 ≤ t then F ⟨g.1, g.2.1, h⟩ else F₀ g
    let x' : ArcGap a T → ℝ → ℝ := fun g => if h : g.1.2 ≤ t then x ⟨g.1, g.2.1, h⟩ else x₀ g
    let y' : ArcGap a T → ℝ → ℝ := fun g => if h : g.1.2 ≤ t then y ⟨g.1, g.2.1, h⟩ else y₀ g
    have h1 := S.sits F' x' y' fun g => by
      by_cases h : g.1.2 ≤ t
      · simp only [F', x', y', dite_eq_left h]
        exact (arc_up hT (g := ⟨g.1, g.2.1, h⟩)).2 (hF _)
      · simp only [F', x', y', dite_eq_right h]; exact h₀ g
    refine ⟨fun g g' h => ?_, fun g => h1.some _, fun g g' => h1.order (up hT g) (up hT g'), fun g => ?_⟩
    · exact Subtype.ext (congrArg (fun q : ArcGap a T => q.1) (h1.inj h))
    · have h2 := h1.mark_eq (up hT g)
      have h3 : F' (up hT g) = F g := dite_eq_left g.2.2
      rw [h3] at h2; exact h2
  have hmem : ∀ b, tot γ (s + δ) b (fut s r) ≤ ∑' j, entry (sz γ b) (restr (range e') r) j := fun b => by
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases h : s < lab r j ∧ lab r j < s + δ
    · by_cases h1 : (r j).isSome
      · rw [restr_entry (hJ j h1 h.1 h.2)]
        unfold entry; rw [fut_low, ite_eq_left h]
      · unfold entry; rw [fut_low, ite_eq_left h, Option.not_isSome_iff_eq_none.1 h1]; simp
    · unfold entry; rw [fut_low, ite_eq_right h]; simp
  have hres : restr (range e') r = restr (range e') (fut s r) := funext fun n => by
    by_cases h : n ∈ range e'
    · obtain ⟨g, rfl⟩ := h
      rw [restr_in (mem_range_self g), restr_in (mem_range_self g), fut_in (hsub g)]
    · rw [restr_out h, restr_out h]
  filter_upwards [(tendsto_atTop_add_const_right atTop c tendsto_id).eventually (hl δ hδ L),
    (tendsto_atTop_add_const_right atTop c tendsto_id).eventually (hl δ hδ (|L| + 1))] with b hb hb'
  have hb : ENNReal.ofReal L ≤ tot γ (s + δ) (b + c) (fut s r) := hb
  have hb' : ENNReal.ofReal (|L| + 1) ≤ tot γ (s + δ) (b + c) (fut s r) := hb'
  have h1 := contact_eq (γ := γ) B.ch (B.timeOf_pos hs) hz hS (b + c)
  have h2 : shift (shift k (-c)) (b + c) = shift k b := by
    rw [S11T.shift_shift]; exact congrArg _ (by ring)
  rw [h2] at h1
  have h3 : chainAt γ (a, k) (loc a lam s) b = plainBeads γ (raise (b + c) (restr (range e') r)) := by
    unfold chainAt loc
    rw [hit_eq B.ch hz]; exact h1
  have h4 : LongerThan γ L (chainAt γ (a, k) (loc a lam s) b) := by
    rw [longer_iff, h3, total_raise]
    refine lt_of_lt_of_le ?_ (hb'.trans (hmem (b + c)))
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ((le_abs_self L).trans_lt (lt_add_one _))
  have h5 : ∀ n, (fut s r n).isSome → lab (fut s r) n < s + δ → n ∈ range e' := fun n h6 h7 => by
    obtain ⟨h8, h9⟩ := fut_some.1 h6
    have h10 : lab (fut s r) n = lab r n := by unfold lab; rw [fut_in h8]
    exact hJ n h9 h8 (h10 ▸ h7)
  have h6 := record_small (J := univ) (fun n _ _ => mem_univ n) hb
  rw [restr_univ] at h6
  show (if _ then _ else _) = record γ L (plainBeads γ (raise (b + c) (fut s r)))
  rw [ite_eq_left h4, h3, hres, record_small h5 hb, h6]

end MoT.Num.N15
