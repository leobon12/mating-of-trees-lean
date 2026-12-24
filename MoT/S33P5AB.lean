import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.Pf.S27_F1a

/-!
# 33.P5a, part B: the marked jumps of a path, enumerated

`tmP p x`, `idx x`: the enumeration of the upward jumps of a path (`Pf/S27_F1a`), Borel in the path. `atT`: the value of a path at a given time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.Lev MoT.Pf.S27_F1

/-- Time and size of the entry `p` of the enumeration of the jumps. -/
def tmP (p : ℕ × ℕ) (x : ℝ≥0 → ℝ) : ℝ≥0 := tm (lev p.1) p.2 x
def szP (p : ℕ × ℕ) (x : ℝ≥0 → ℝ) : ℝ := sz (lev p.1) p.2 x

theorem measurable_tmP (p : ℕ × ℕ) : Measurable (tmP p) := measurable_tm _ _
theorem measurable_szP (p : ℕ × ℕ) : Measurable (szP p) := measurable_sz _ _

section enum
variable {x : ℝ≥0 → ℝ} (hx : IsCadlag x)
include hx

theorem idx_spec {p : ℕ × ℕ} (hp : p ∈ idx x) : 0 < tmP p x ∧ szP p x = jump x (tmP p x) ∧ lev p.1 < jump x (tmP p x) := by
  obtain ⟨r, hr0, h1, -, htm⟩ := exists_nth hx (lev_pos p.1) hp.1
  have hsz := sz_eq hx hr0 htm
  unfold tmP szP
  rw [htm]
  exact ⟨hr0, hsz, h1⟩

theorem idx_mem {p : ℕ × ℕ} (hp : p ∈ idx x) : tmP p x ∈ jumps x := (lev_pos _).trans (idx_spec hx hp).2.2

/-- Every jump has exactly one place in the enumeration. -/
theorem idx_bij {r : ℝ≥0} (hr : r ∈ jumps x) : ∃! p, p ∈ idx x ∧ tmP p x = r := by
  have hA : MeasurableSet ({r} ×ˢ univ : Set (ℝ≥0 × ℝ)) := (measurableSet_singleton r).prod MeasurableSet.univ
  have h1 : markMeasure (jumps x) (jump x) ({r} ×ˢ univ) = 1 := by
    rw [markMeasure, Measure.sum_apply _ hA, tsum_eq_single (⟨r, hr⟩ : jumps x)]
    · rw [Measure.dirac_apply' _ hA, indicator_of_mem (show (r, jump x r) ∈ ({r} ×ˢ univ : Set (ℝ≥0 × ℝ)) from ⟨rfl, mem_univ _⟩)]; rfl
    · intro s hs
      rw [Measure.dirac_apply' _ hA, indicator_of_notMem fun h => hs (Subtype.ext h.1)]
  rw [← Psi_eq hx, Psi_apply _ hA] at h1
  set f : ℕ × ℕ → ℝ≥0∞ := fun p => {x | p ∈ idx x}.indicator (fun x => ({r} ×ˢ univ : Set (ℝ≥0 × ℝ)).indicator (1 : ℝ≥0 × ℝ → ℝ≥0∞) (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x)) x with hf
  have h2 : ∀ p, p ∈ idx x → tmP p x = r → f p = 1 := by
    intro p h h'
    rw [hf]; dsimp only
    rw [indicator_of_mem (show x ∈ {x | p ∈ idx x} from h), indicator_of_mem (show (tm (lev p.1) p.2 x, sz (lev p.1) p.2 x) ∈ ({r} ×ˢ univ : Set (ℝ≥0 × ℝ)) from ⟨h', mem_univ _⟩)]; rfl
  have h3 : ∃ p, f p ≠ 0 := by
    by_contra h
    push Not at h
    have : ∑' p, f p = 0 := ENNReal.tsum_eq_zero.2 h
    exact zero_ne_one (this.symm.trans h1)
  obtain ⟨p, hp⟩ := h3
  have h4 : p ∈ idx x := by
    by_contra h
    exact hp (indicator_of_notMem (show x ∉ {x | p ∈ idx x} from h) _)
  have h5 : tmP p x = r := by
    by_contra h
    refine hp ?_
    rw [hf]; dsimp only
    rw [indicator_of_mem (show x ∈ {x | p ∈ idx x} from h4)]
    exact indicator_of_notMem (fun h' => h h'.1) _
  refine ⟨p, ⟨h4, h5⟩, fun q hq => ?_⟩
  by_contra hne
  have h6 : f q + f p ≤ ∑' p, f p := by
    have := ENNReal.sum_le_tsum (f := f) {q, p}
    rwa [Finset.sum_pair hne] at this
  rw [h1, h2 q hq.1 hq.2, h2 p h4 h5] at h6
  norm_num at h6

theorem idx_inj {p q : ℕ × ℕ} (hp : p ∈ idx x) (hq : q ∈ idx x) (h : tmP p x = tmP q x) : p = q :=
  (idx_bij hx (idx_mem hx hq)).unique ⟨hp, h⟩ ⟨hq, rfl⟩

/-- A sum over the jumps is a sum over the enumeration. -/
theorem tsum_idx (f : ℝ≥0 → ℝ≥0∞) : ∑' p : ℕ × ℕ, (if p ∈ idx x then f (tmP p x) else 0) = ∑' r : jumps x, f r := by
  let φ : idx x → jumps x := fun p => ⟨tmP p.1 x, idx_mem hx p.2⟩
  have hφ : Function.Bijective φ := ⟨fun p q h => Subtype.ext (idx_inj hx p.2 q.2 (congrArg Subtype.val h)), fun r => by
    obtain ⟨p, ⟨h1, h2⟩, -⟩ := idx_bij hx r.2
    exact ⟨⟨p, h1⟩, Subtype.ext h2⟩⟩
  rw [← (Equiv.ofBijective φ hφ).tsum_eq]
  refine Eq.trans (tsum_congr fun p => ?_) (tsum_subtype (idx x) fun p => f (tmP p x)).symm
  by_cases h : p ∈ idx x <;> simp [indicator, h]

end enum

attribute [irreducible] tmP szP

/-! ## Values at a given time -/

/-- The dyadic point of level `m` just after `t`. -/
def up (t : ℝ≥0) (m : ℕ) : ℝ≥0 := (⌈t * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m

theorem le_up (t : ℝ≥0) (m : ℕ) : t ≤ up t m := (le_div_iff₀ (by positivity)).2 (Nat.le_ceil _)

theorem up_lt (t : ℝ≥0) (m : ℕ) : up t m < t + 1 / 2 ^ m := by
  unfold up
  rw [div_lt_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
  exact Nat.ceil_lt_add_one zero_le

theorem tendsto_half : Tendsto (fun m : ℕ => (1 : ℝ≥0) / 2 ^ m) atTop (𝓝 0) := by
  have := NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (show (1 / 2 : ℝ≥0) < 1 by rw [one_div]; exact inv_lt_one_of_one_lt₀ one_lt_two)
  simpa only [one_div_pow] using this

theorem tendsto_up (t : ℝ≥0) : Tendsto (up t) atTop (𝓝[≥] t) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall (le_up t)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h := fun m => t + 1 / 2 ^ m) ?_ (le_up t) fun m => (up_lt t m).le
  simpa using tendsto_half.const_add t

/-- The value of the path at the time `t`, as a Borel function of both. -/
def atT (x : ℝ≥0 → ℝ) (t : ℝ≥0) : ℝ := limUnder atTop fun m : ℕ => x (up t m)

theorem atT_eq {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) : atT x t = x t := by
  have h4 : Tendsto x (𝓝[≥] t) (𝓝 (x t)) := continuousWithinAt_Ioi_iff_Ici.1 (hx.isRightContinuous t)
  exact (h4.comp (tendsto_up t)).limUnder_eq

theorem measurable_atT : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => atT q.1 q.2 := by
  refine (StronglyMeasurable.limUnder fun m : ℕ => Measurable.stronglyMeasurable ?_).measurable
  have h : Measurable fun p : ℕ × (ℝ≥0 → ℝ) => p.2 ((p.1 : ℝ≥0) / 2 ^ m) :=
    measurable_from_prod_countable_right fun k => measurable_pi_apply ((k : ℝ≥0) / 2 ^ m)
  have hc : Measurable fun q : (ℝ≥0 → ℝ) × ℝ≥0 => ⌈q.2 * 2 ^ m⌉₊ := (measurable_snd.mul_const _).nat_ceil
  exact h.comp (hc.prodMk measurable_fst)

end MoT.S33P5A
