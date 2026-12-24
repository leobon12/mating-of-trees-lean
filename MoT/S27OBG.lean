import IGBlueprint.Lib.N79_1Standard
import MoT.S27OBDef
import MoT.S33P5AB
import MoT.S32L4C

/-!
# Piece 27.O1b, part G: the order, the clock and the list of the times are Borel

`x a` is a pair of paths, right continuous with left limits, Borel in the parameter `a` at each fixed time. All words are evaluated at Borel times. The
quantifier over the disks and the sums over them run over the enumeration of the jumps of 27.F1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.Pf.S27_F1 MoT.S33P5A MoT.S32L4

section Sums

theorem mem_enum {x : ℝ≥0 → ℝ} (hx : IsCadlag x) {P : ℝ≥0 → Prop} : (∃ v ∈ jumps x, P v) ↔ ∃ p : ℕ × ℕ, p ∈ idx x ∧ P (tmP p x) := by
  constructor
  · rintro ⟨v, hv, h⟩
    obtain ⟨p, ⟨h1, rfl⟩, -⟩ := idx_bij hx hv
    exact ⟨p, h1, h⟩
  · rintro ⟨p, h1, h⟩
    exact ⟨_, idx_mem hx h1, h⟩

theorem tsum_Jm {x : Side → ℝ≥0 → ℝ} (hx : ∀ e, IsCadlag (x e)) (f : Dsk → ℝ≥0∞) :
    ∑' q : Jm x, f q = ∑' e : Side, ∑' p : ℕ × ℕ, if p ∈ idx (x e) then f (e, tmP p (x e)) else 0 := by
  let φ : (Σ e : Side, jumps (x e)) ≃ Jm x :=
    ⟨fun z => ⟨(z.1, z.2.1), z.2.2⟩, fun q => ⟨q.1.1, q.1.2, q.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [← φ.tsum_eq, ENNReal.tsum_sigma']
  exact tsum_congr fun e => (tsum_idx (hx e) fun v => f (e, v)).symm

end Sums

variable {α : Type} [MeasurableSpace α] {x : α → Side → ℝ≥0 → ℝ} {σ τ : α → ℝ≥0} {e e' : Side}

/-- A Borel family of pairs of paths. -/
structure Fam (x : α → Side → ℝ≥0 → ℝ) : Prop where
  meas : ∀ e u, Measurable fun a => x a e u
  cad : ∀ a e, IsCadlag (x a e)

theorem Fam.comp {β : Type} [MeasurableSpace β] (X : Fam x) {f : β → α} (hf : Measurable f) : Fam fun b => x (f b) :=
  ⟨fun e u => (X.meas e u).comp hf, fun _ e => X.cad _ e⟩

theorem Fam.path (X : Fam x) (e : Side) : Measurable fun a => x a e := measurable_pi_iff.2 (X.meas e)

theorem Fam.time (X : Fam x) (e : Side) (p : ℕ × ℕ) : Measurable fun a => tmP p (x a e) := (measurable_tmP p).comp (X.path e)

theorem Fam.occ (X : Fam x) (e : Side) (p : ℕ × ℕ) : MeasurableSet {a | p ∈ idx (x a e)} := X.path e (measurableSet_idx p)

theorem Fam.siz (X : Fam x) (e : Side) (hσ : Measurable σ) : Measurable fun a => siz (x a) (e, σ a) :=
  (meas_eval (X.meas e) (fun a => X.cad a e) hσ).sub (meas_leftLim (X.meas e) (fun a => X.cad a e) hσ)

theorem Fam.bas (X : Fam x) (e : Side) (hσ : Measurable σ) : Measurable fun a => bas (x a) (e, σ a) :=
  (meas_infOn (X.meas e) (fun a => X.cad a e) measurable_const hσ fun _ => zero_le).neg

theorem Fam.height (X : Fam x) (e : Side) (hσ : Measurable σ) (hτ : Measurable τ) : Measurable fun a => height (x a e) (σ a) (τ a) := by
  have h : (fun a => Lev.height (x a e) (σ a) (τ a)) = fun a => if τ a < σ a then 0 else
      max (infOn (x a e) (σ a) (max (σ a) (τ a)) - Function.leftLim (x a e) (σ a)) 0 := funext fun a => by
    unfold Lev.height
    split_ifs with h
    · rfl
    · rw [max_eq_right (not_lt.1 h)]
  rw [h]
  exact Measurable.ite (measurableSet_lt hτ hσ) measurable_const
    (((meas_infOn (X.meas e) (fun a => X.cad a e) hσ (hσ.max hτ) fun a => le_max_left _ _).sub
      (meas_leftLim (X.meas e) (fun a => X.cad a e) hσ)).max measurable_const)

theorem Fam.plc (X : Fam x) (e e' : Side) (hσ : Measurable σ) (hτ : Measurable τ) : Measurable fun a => plc (x a) (e, σ a) (e', τ a) := by
  cases e
  · exact (X.siz .left hσ).sub (X.height .left hσ hτ)
  · exact X.height .right hσ hτ

theorem Fam.nr (X : Fam x) (e e' : Side) (hσ : Measurable σ) (hτ : Measurable τ) : MeasurableSet {a | Nr (x a) (e, σ a) (e', τ a)} :=
  (MeasurableSet.const (e' = e)).inter ((measurableSet_lt measurable_const (X.height e hσ hτ)).inter
    (measurableSet_lt (X.height e hσ hτ) (X.siz e hσ)))

theorem Fam.bf (X : Fam x) (s e e' : Side) (hσ : Measurable σ) (hτ : Measurable τ) : MeasurableSet {a | Bf s (x a) (e, σ a) (e', τ a)} := by
  have h1 : ∀ a, (∃ d ∈ Jm (x a), Nr (x a) d (e, σ a) ∧ Nr (x a) d (e', τ a) ∧
      s.select (S27OB.plc (x a) d (e, σ a) < S27OB.plc (x a) d (e', τ a)) (S27OB.plc (x a) d (e', τ a) < S27OB.plc (x a) d (e, σ a))) ↔
      ∃ c : Side, ∃ p : ℕ × ℕ, p ∈ idx (x a c) ∧ Nr (x a) (c, tmP p (x a c)) (e, σ a) ∧ Nr (x a) (c, tmP p (x a c)) (e', τ a) ∧
        s.select (S27OB.plc (x a) (c, tmP p (x a c)) (e, σ a) < S27OB.plc (x a) (c, tmP p (x a c)) (e', τ a))
          (S27OB.plc (x a) (c, tmP p (x a c)) (e', τ a) < S27OB.plc (x a) (c, tmP p (x a c)) (e, σ a)) := fun a => by
    rw [Prod.exists]
    exact exists_congr fun c => mem_enum (X.cad a c)
  simp only [Bf, h1]
  refine (measurableSet_lt (X.bas e hσ) (X.bas e' hτ)).union ((measurableSet_lt (X.bas e' hτ) (X.bas e hσ)).compl.inter
    ((X.nr e e' hσ hτ).union ?_))
  have h2 : ∀ (c : Side) (p : ℕ × ℕ), MeasurableSet {a | p ∈ idx (x a c) ∧ Nr (x a) (c, tmP p (x a c)) (e, σ a) ∧ Nr (x a) (c, tmP p (x a c)) (e', τ a) ∧
      s.select (S27OB.plc (x a) (c, tmP p (x a c)) (e, σ a) < S27OB.plc (x a) (c, tmP p (x a c)) (e', τ a))
        (S27OB.plc (x a) (c, tmP p (x a c)) (e', τ a) < S27OB.plc (x a) (c, tmP p (x a c)) (e, σ a))} := fun c p => by
    have ht := X.time c p
    refine (X.occ c p).inter ((X.nr c e ht hσ).inter ((X.nr c e' ht hτ).inter ?_))
    cases s
    · exact measurableSet_lt (X.plc c e ht hσ) (X.plc c e' ht hτ)
    · exact measurableSet_lt (X.plc c e' ht hτ) (X.plc c e ht hσ)
  have h3 := MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun p => h2 c p
  refine Eq.mpr (congrArg MeasurableSet (Set.ext fun a => ?_)) h3
  simp only [mem_iUnion]
  rfl

theorem Fam.tau (X : Fam x) (p : ℝ) (s e : Side) (hσ : Measurable σ) : Measurable fun a => tau p s (x a) (e, σ a) := by
  refine (Measurable.limsup fun n => ?_).ennreal_toNNReal
  unfold cnt
  refine Measurable.const_mul ?_ _
  have h : ∀ a, (∑' q' : Jm (x a), if (Bf s (x a) q' (e, σ a) ∨ (q' : Dsk) = (e, σ a)) ∧ (1 / 2 : ℝ) ^ n < S27OB.siz (x a) q' then (1 : ℝ≥0∞) else 0) = _ :=
    fun a => tsum_Jm (X.cad a) fun q' => if (Bf s (x a) q' (e, σ a) ∨ q' = (e, σ a)) ∧ (1 / 2 : ℝ) ^ n < S27OB.siz (x a) q' then 1 else 0
  simp only [h]
  refine Measurable.tsum fun c => Measurable.tsum fun i => ?_
  have ht := X.time c i
  refine Measurable.ite (X.occ c i) (Measurable.ite ?_ measurable_const measurable_const) measurable_const
  refine ((X.bf s c e ht hσ).union ?_).inter (measurableSet_lt measurable_const (X.siz c ht))
  have h : {a | (c, tmP i (x a c)) = (e, σ a)} = {_a | c = e} ∩ {a | tmP i (x a c) = σ a} := by
    ext a; exact Prod.mk_inj
  exact Eq.mpr (congrArg MeasurableSet h) ((MeasurableSet.const _).inter (measurableSet_eq_fun ht hσ))

/-- The list of the times and sizes is Borel. -/
theorem Fam.tsl (X : Fam x) (p : ℝ) (s : Side) : Measurable fun a => tsl p s (x a) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have h : ∀ a, S27OB.tsl p s (x a) B = ∑' c : Side, ∑' i : ℕ × ℕ, if i ∈ idx (x a c) then
      B.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (S27OB.tau p s (x a) (c, tmP i (x a c)), S27OB.siz (x a) (c, tmP i (x a c))) else 0 := fun a => by
    rw [← tsum_Jm (X.cad a) fun q => B.indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (S27OB.tau p s (x a) q, S27OB.siz (x a) q), S27OB.tsl, Measure.sum_apply _ hB]
    exact tsum_congr fun q => Measure.dirac_apply' _ hB
  simp only [h]
  refine Measurable.tsum fun c => Measurable.tsum fun i => ?_
  have ht := X.time c i
  exact Measurable.ite (X.occ c i) ((measurable_one.indicator hB).comp ((X.tau p s c ht).prodMk (X.siz c ht))) measurable_const

end MoT.S27OB
