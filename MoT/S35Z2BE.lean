import MoT.S35Z2BD
import MoT.S35Z2BB
import MoT.S35Z2BC

/-!
# Piece 35.Z2b, part E: clause 2

`code_read`: the figure read from the shifted code has the shifted code. By `transfer` the two codes agree on countably many Borel functions; by parts A and
B almost all marks are read by a Borel normal form; so the codes are equal by part C.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2B

open MoT.For MoT.Zip MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- The normal form of part A with countably many Borel sets which separate the fields. -/
theorem exists_tests (hγ : Range γ) : ∃ (N : RDisk γ → HField) (S : ℕ → Set HField), Measurable N ∧ (∀ n, MeasurableSet (S n)) ∧
    (∀ g g', (∀ n, g ∈ S n ↔ g' ∈ S n) → g = g') ∧
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → HField) (c : Ω → Curve) (F : (e : Side) → Ω → For.Forest γ e.opp),
      Full γ P h c F → ∀ᵐ ω ∂P, ∀ e t, RDisk.mk γ (N (((figOf h c F ω).code e).mark t)) = ((figOf h c F ω).code e).mark t := by
  obtain ⟨A, N, a1, hN, b1, b2, a4, a5, n1, n2⟩ := exists_nf hγ
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨S, hS, sep⟩ := exists_seq_separating HField (p := MeasurableSet) MeasurableSet.empty univ
  exact ⟨N, S, hN, hS, fun g g' h => sep g (mem_univ _) g' (mem_univ _) h, fun Ω _ P h c F H => mark_read hγ H a1 b1 b2 a4 a5 n1 n2⟩

/-- One test of the marks: a rational interval of times, a rational size, a set of fields. -/
def testBox (N : RDisk γ → HField) (S : ℕ → Set HField) (i : ℚ × ℚ × ℚ × ℕ) : Set (ℝ × ℝ × RDisk γ) :=
  Ioo (i.1 : ℝ) i.2.1 ×ˢ (Ioi (i.2.2.1 : ℝ) ×ˢ (N ⁻¹' S i.2.2.2))

theorem meas_box {N : RDisk γ → HField} {S : ℕ → Set HField} (hN : Measurable N) (hS : ∀ n, MeasurableSet (S n)) (i : ℚ × ℚ × ℚ × ℕ) :
    MeasurableSet (testBox N S i) := measurableSet_Ioo.prod (measurableSet_Ioi.prod (hN (hS _)))

/-- One sample: a code `s'` which passes the tests of the shift of `s` is the shift of `s`. -/
theorem shift_eq {N : RDisk γ → HField} {S : ℕ → Set HField} (hN : Measurable N) (hS : ∀ n, MeasurableSet (S n))
    (sep : ∀ g g', (∀ n, g ∈ S n ↔ g' ∈ S n) → g = g') {s s' : Code γ} (u : ℝ)
    (k1 : ∀ e, ∀ q : ℚ, (s' e).path q = (s.shift u e).path q) (k2 : ∀ e i, (s' e).list (testBox N S i) = (s.shift u e).list (testBox N S i))
    (k3 : ∀ e, IsCadlag (s e).path) (k3' : ∀ e, IsCadlag (s' e).path) (k4 : ∀ e t, RDisk.mk γ (N ((s e).mark t)) = (s e).mark t)
    (k4' : ∀ e t, RDisk.mk γ (N ((s' e).mark t)) = (s' e).mark t) (k5 : ∀ e t, t ∉ falls (s e).path → (s e).mark t = default)
    (k5' : ∀ e t, t ∉ falls (s' e).path → (s' e).mark t = default) : s' = s.shift u := by
  funext e
  refine side_eq hN hS sep (k3' e) (jump_shift _ (k3 e) u 0).1 (k1 e) (fun a b ε n => k2 e (a, b, ε, n)) (k4' e) (fun t => k4 e (u + t))
    (k5' e) fun t ht => k5 e (u + t) fun h => ht ?_
  show Lev.jump (fun t => (s e).path (u + t) - (s e).path u) t < 0
  rw [(jump_shift _ (k3 e) u t).2]; exact h

/-- **35.Z2b, clause 2**: the figure read from the shifted code has the shifted code. -/
theorem code_read (hγ : Range γ) {R : Code γ → Fig γ} (hR : IsReader γ R) (H : Full γ P h c F) (u : ℝ) :
    ∀ᵐ ω ∂P, (R ((figOf h c F ω).code.shift u)).code = (figOf h c F ω).code.shift u := by
  obtain ⟨N, S, hN, hS, sep, hr⟩ := exists_tests hγ
  have H' := read_full hγ hR H u
  have r1 := hr Ω _ P h c F H
  have r2 := hr Ω _ P _ _ _ H'
  have o1 := mark_off hγ H
  have o2 := mark_off hγ H'
  have c1 := (MoT.S35J1.code_law hγ H).2.1
  have c2 := (MoT.S35J1.code_law hγ H').2.1
  filter_upwards [same_path hγ hR H u, same_list hγ hR H u (meas_box hN hS), c1, c2, r1, r2, o1, o2] with ω k1 k2 k3 k3' k4 k4' k5 k5'
  exact shift_eq hN hS sep u k1 k2 (fun e => (k3 e).2.1) (fun e => (k3' e).2.1) k4 k4' k5 k5'

end MoT.S35Z2B
