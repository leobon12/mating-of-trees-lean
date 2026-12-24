import MoT.S27OCJ
import MoT.S29N2B
import MoT.S29N1L
import MoT.S33P2D

/-!
# Piece 27.O2, part K: almost every forest on a bank of the wedge is rooted

`ival`: the intervals of the beads on a bank. For a thin wedge their complement is a null set which is independent of the forest, so no disk of the forest
sits there (33.P2, `null_indep`); this is how the residual points of a thin bank are treated. `ae_rooted`: the result.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27OC

open MoT.For MoT.Lev MoT.S27F6 MoT.S29N3B

variable {γ : ℝ} {s : Side} {r r' : RawChain HField}

/-- The interval of the bead `i` on the bank `t`. -/
def ival (γ : ℝ) (t : Side) (r : RawChain HField) (i : ℕ) : ℝ × ℝ :=
  if (r i).isSome then ((before γ r t i).toReal, (before γ r t i + bankTotal γ (fieldAt r i) t).toReal) else (0, 0)

theorem measurable_ival (γ : ℝ) (t : Side) : Measurable (ival γ t) := by
  have ms : ∀ i, MeasurableSet {ρ : RawChain HField | (ρ i).isSome} := fun i => by
    have h1 : Measurable fun o : Option (ℝ × HField) => o.elim false fun _ => true := S33P1.measurable_elim measurable_const _
    have h2 := (h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) i)) (measurableSet_singleton true)
    convert h2 using 1
    ext ρ
    simp only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, Function.comp]
    cases ρ i <;> simp
  have ml : ∀ i, Measurable fun ρ : RawChain HField => lab ρ i := fun i => by
    have h1 : Measurable fun o : Option (ℝ × HField) => o.elim (0 : ℝ) Prod.fst := S33P1.measurable_elim measurable_fst _
    have h2 := h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) i)
    convert h2 using 1
    funext ρ
    simp only [Function.comp, lab]
    cases ρ i <;> rfl
  have mf : ∀ i, Measurable fun ρ : RawChain HField => fieldAt ρ i := fun i => by
    have h1 : Measurable fun o : Option (ℝ × HField) => o.elim (0 : HField) Prod.snd := S33P1.measurable_elim measurable_snd _
    have h2 := h1.comp (measurable_pi_apply (X := fun _ : ℕ => Option (ℝ × HField)) i)
    convert h2 using 1
    funext ρ
    simp only [Function.comp, fieldAt]
    cases ρ i <;> rfl
  have mt : ∀ i, Measurable fun ρ : RawChain HField => bankTotal γ (fieldAt ρ i) t := fun i => (S05M5.measurable_bank γ t).comp (mf i)
  have mb : ∀ i, Measurable fun ρ : RawChain HField => before γ ρ t i := fun i =>
    Measurable.tsum fun j => Measurable.ite ((ms j).inter (measurableSet_lt (ml j) (ml i))) (mt j) measurable_const
  exact Measurable.of_eval fun i => Measurable.ite (ms i) ((mb i).ennreal_toReal.prodMk ((mb i).add (mt i)).ennreal_toReal) measurable_const

section Small

variable (H : Good γ r) (hs : Small γ r) (t : Side)
include H hs

theorem ival_inside {y : ℝ} {i : ℕ} : y ∈ Ioo (ival γ t r i).1 (ival γ t r i).2 ↔ Inside γ r t i y ∧ 0 < y := by
  by_cases hi : (r i).isSome
  · have e : ival γ t r i = ((before γ r t i).toReal, (before γ r t i + bankTotal γ (fieldAt r i) t).toReal) := ite_eq_left hi
    have h1 := H.start t i hi
    have h2 : before γ r t i + bankTotal γ (fieldAt r i) t < ⊤ := ENNReal.add_lt_top.2 ⟨h1, hs i t hi⟩
    rw [e]
    constructor
    · rintro ⟨a, b⟩
      have hy : 0 < y := ENNReal.toReal_nonneg.trans_lt a
      exact ⟨⟨hi, (ENNReal.lt_ofReal_iff_toReal_lt h1.ne).2 a, (ENNReal.ofReal_lt_iff_lt_toReal hy.le h2.ne).2 b⟩, hy⟩
    · rintro ⟨⟨-, a, b⟩, hy⟩
      exact ⟨(ENNReal.lt_ofReal_iff_toReal_lt h1.ne).1 a, (ENNReal.ofReal_lt_iff_lt_toReal hy.le h2.ne).1 b⟩
  · have e : ival γ t r i = (0, 0) := ite_eq_right hi
    rw [e]
    exact ⟨fun h => absurd (h.1.trans h.2) (lt_irrefl _), fun h => absurd h.1.1 hi⟩

theorem ival_le (i : ℕ) : 0 ≤ (ival γ t r i).1 ∧ (ival γ t r i).1 ≤ (ival γ t r i).2 := by
  by_cases hi : (r i).isSome
  · have e : ival γ t r i = ((before γ r t i).toReal, (before γ r t i + bankTotal γ (fieldAt r i) t).toReal) := ite_eq_left hi
    rw [e]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨H.start t i hi, hs i t hi⟩).ne le_self_add⟩
  · have e : ival γ t r i = (0, 0) := ite_eq_right hi
    rw [e]; exact ⟨le_rfl, le_rfl⟩

theorem ival_disjoint : Pairwise fun m n => Disjoint (Ioo (ival γ t r m).1 (ival γ t r m).2) (Ioo (ival γ t r n).1 (ival γ t r n).2) := by
  intro m n hmn
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨⟨a1, a2, a3⟩, -⟩ := (ival_inside H hs t).1 hy
  obtain ⟨⟨b1, b2, b3⟩, -⟩ := (ival_inside H hs t).1 hy'
  rcases lt_trichotomy (lab r m) (lab r n) with h | h | h
  · exact absurd ((a3.trans_le (before_le a1 h)).trans b2) (lt_irrefl _)
  · exact hmn (H.labels m n a1 b1 h)
  · exact absurd ((b3.trans_le (before_le b1 h)).trans a2) (lt_irrefl _)

theorem ival_null : volume (S33P2.rest (fun n => (ival γ t r n).1) fun n => (ival γ t r n).2) = 0 := by
  have h1 := inside_ae (s := t) H.labels fun m hm => H.start t m hm
  rw [ae_restrict_iff' measurableSet_Ioi] at h1
  refine measure_eq_zero_iff_ae_notMem.2 ?_
  filter_upwards [h1] with y hy hmem
  rcases hy hmem.1 with ⟨n, hn⟩ | h2
  · exact hmem.2 (mem_iUnion.2 ⟨n, (ival_inside H hs t).2 ⟨hn, hmem.1⟩⟩)
  · obtain ⟨i, hi, h3⟩ := H.top t y
    exact absurd ((h2 i hi).trans h3) (lt_irrefl _)

end Small

/-- A measurable choice of a list of fields. -/
theorem exists_section (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    ∃ Φ : Chain (Bead γ) → RawChain HField, Measurable Φ ∧ ∀ᵐ x ∂wedge γ W, plainBeads γ (Φ x) = x := by
  let μ : Measure (Fin 0 → Curve) := Measure.dirac Fin.elim0
  have hm := measurable_plainBeads γ
  have e1 : (rawDecorated γ W μ).map (beads γ) = wedge γ W := by
    unfold rawDecorated wedge
    rw [Measure.map_map (measurable_beads γ 0) S15O1.measurable_attach]
    have e : beads γ ∘ attach = plainBeads γ ∘ (Prod.fst : RawChain HField × (ℕ → Fin 0 → Curve) → _) := by
      funext ⟨r, c⟩
      rw [Function.comp_apply, S16C3B.beads_zero, S16C3B.forget_attach]; rfl
    rw [e, ← Measure.map_map hm measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  obtain ⟨Ψ, hΨ, h1⟩ := S05M5.record_borel hγ hW μ
  rw [e1] at h1
  refine ⟨fun x => forget (Ψ x), (RawChain.measurable_map measurable_fst).comp hΨ, ?_⟩
  filter_upwards [h1] with x hx
  exact (S16C3B.beads_zero γ (Ψ x)).symm.trans hx.1

theorem line_pos {x : ℝ≥0 → ℝ} (hx : IsGoodPath x) (hz : lineTime x 0 = 0) {v : ℝ≥0} (hv : v ∈ jumps x) : 0 < lineCoord x v := by
  obtain ⟨-, h2, h3⟩ := S33P2.jump_inside hx hv
  refine (S33P2.lineCoord_nonneg hx v).lt_of_ne fun h => ?_
  rw [← h, hz] at h3; exact absurd h3 (not_lt.2 zero_le)

/-- **Every disk of the forest hangs off an inner point of the bank of a bead**, for almost every wedge and independent forest. -/
theorem ae_rooted (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W) (s : Side) :
    ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), ∃ r, plainBeads γ r = q.1 ∧ Good γ r ∧ Rooted γ r s q.2 := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  set P := (wedge γ W).prod (forestLaw γ s) with hP
  have q1 : Measure.QuasiMeasurePreserving Prod.fst P (wedge γ W) := Measure.quasiMeasurePreserving_fst
  have q2 : Measure.QuasiMeasurePreserving Prod.snd P (forestLaw γ s) := Measure.quasiMeasurePreserving_snd
  have hF : HasLawOn P (Prod.snd : Chain (Bead γ) × Forest γ s → Forest γ s) (forestLaw γ s) :=
    ⟨measurable_snd.aemeasurable, by rw [hP, Measure.map_snd_prod, measure_univ, one_smul]⟩
  have hX := S29N2.posStable_comp (MoT.S27FO.path_isPosStable (s := s) hγ) hF
  have f1 := q2.ae (ae_reg (s := s) hγ)
  have f2 := q2.ae (ae_good (s := s) hγ)
  have f3 := S33P2.ae_good (index_range hγ) hX
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_section hγ' hW
  have mk : ∀ {r : RawChain HField} {G : Forest γ s}, Reg G → G.Good → (∀ v ∈ jumps G.path, ∃ i, Inside γ r s.opp i (lineCoord G.path v)) → Rooted γ r s G :=
    fun a b c => ⟨a, fun u w h => S29N1.exists_jump b.2 h, c⟩
  rcases ae_Good hγ' hW with h1 | h1
  · -- one bead: every positive place is inside
    have h2 := q1.ae (S16C3B.ae_wedge_rep hγ' hW h1)
    filter_upwards [h2, f1, f2, f3] with q ⟨r, ⟨hr, hb⟩, hq⟩ a b c
    refine ⟨r, hq, hr, mk a b fun v hv => ?_⟩
    obtain ⟨i, hi, -⟩ := hr.top .left 0
    obtain ⟨k1, k2⟩ := hb i s.opp hi
    exact ⟨i, hi, by rw [k1]; exact ENNReal.ofReal_pos.2 (line_pos c.1 c.2 hv), by rw [k2, add_top]; exact ENNReal.ofReal_lt_top⟩
  · have h2 : ∀ᵐ x ∂wedge γ W, plainBeads γ (Φ x) = x ∧ Good γ (Φ x) ∧ Small γ (Φ x) := by
      filter_upwards [S16C3B.ae_wedge_rep hγ' hW h1, hΦ'] with x ⟨r, ⟨a, b⟩, c⟩ d
      exact ⟨d, a.same (c.trans d.symm), b.same a (c.trans d.symm)⟩
    have h3 := q1.ae h2
    let ξ : Chain (Bead γ) × Forest γ s → ℕ → ℝ × ℝ := fun q => ival γ s.opp (Φ q.1)
    have hξ : Measurable fun x => ival γ s.opp (Φ x) := (measurable_ival γ s.opp).comp hΦ
    have hi : IndepFun ξ (Lev.path fun t (q : Chain (Bead γ) × Forest γ s) => q.2.path t) P :=
      indepFun_prod (X := fun x => ival γ s.opp (Φ x)) (Y := Forest.path) hξ S29N2.measurable_fpath
    have h4 := S33P2.null_indep (index_range hγ) hX (hξ.comp measurable_fst).aemeasurable hi (by
      filter_upwards [h3] with q hq using ival_null hq.2.1 hq.2.2 s.opp)
    filter_upwards [h3, h4, f1, f2, f3] with q ⟨d1, d2, d3⟩ k a b c
    refine ⟨Φ q.1, d1, d2, mk a b fun v hv => ?_⟩
    have hM := (S33P2.clk c.1 c.2).null (S33P2.tau c.1) (fun _ => rfl) k
    obtain ⟨n, hn, -⟩ := (S33P2.clauses (ival_le d2 d3 s.opp) (ival_disjoint d2 d3 s.opp) c.1 hM c.2).1 v hv
    exact ⟨n, ((ival_inside d2 d3 s.opp).1 hn).1⟩

end MoT.S27OC
