import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.LevTreeDef

/-!
# 27.O3, part D: the enumeration by decreasing size in each band

`Bands x`: every band `m ≤ b < m+1` has infinitely many jumps, of different sizes, finitely many above each positive size. Then
`bandJump x (m,k)` is the jump of the band `m` with exactly `k` larger ones, and the enumeration is a bijection.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S27O3

open MoT.Lev

/-- **Enumeration by size.** -/
theorem rank {J : Set ℝ≥0} {l : ℝ≥0 → ℝ} (hinj : InjOn l J) (hfin : ∀ s ∈ J, {r | r ∈ J ∧ l s < l r}.Finite) (hinf : J.Infinite) :
    (∀ s ∈ J, {r | r ∈ J ∧ {r' | r' ∈ J ∧ l r < l r'}.Finite ∧ {r' | r' ∈ J ∧ l r < l r'}.ncard = {r' | r' ∈ J ∧ l s < l r'}.ncard} = {s}) ∧
      ∀ k, ∃ s ∈ J, {r' | r' ∈ J ∧ l s < l r'}.ncard = k := by
  set L : ℝ≥0 → Set ℝ≥0 := fun s => {r | r ∈ J ∧ l s < l r} with hL
  have lt : ∀ s ∈ J, ∀ r ∈ J, l s < l r → (L r).ncard < (L s).ncard := fun s hs r hr h =>
    ncard_lt_ncard ⟨fun _ hx => ⟨hx.1, h.trans hx.2⟩, fun hsub => lt_irrefl _ (hsub (show r ∈ L s from ⟨hr, h⟩)).2⟩ (hfin s hs)
  have inj : InjOn (fun s => (L s).ncard) J := by
    intro s hs r hr (h : (L s).ncard = (L r).ncard)
    rcases lt_trichotomy (l s) (l r) with h1 | h1 | h1
    · exact absurd h (lt s hs r hr h1).ne'
    · exact hinj hs hr h1
    · exact absurd h (lt r hr s hs h1).ne
  have down : ∀ n k, ∀ s ∈ J, (L s).ncard = k + n → ∃ r ∈ J, (L r).ncard = k := by
    intro n
    induction n with
    | zero => exact fun k s hs h => ⟨s, hs, h⟩
    | succ n ih =>
      intro k s hs h
      have hne : (L s).Nonempty := nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨r, hr, hmin⟩ := (hfin s hs).exists_minimalFor l _ hne
      refine ih k r hr.1 ?_
      have e : L r = L s \ {r} := by
        ext x
        constructor
        · exact fun hx => ⟨⟨hx.1, hr.2.trans hx.2⟩, fun e : x = r => lt_irrefl _ (e ▸ hx.2)⟩
        · rintro ⟨hx, hxr⟩
          refine ⟨hx.1, lt_of_le_of_ne ?_ fun e => hxr (hinj hr.1 hx.1 e).symm⟩
          exact (le_total (l r) (l x)).elim id fun h => hmin hx h
      rw [e, ncard_sdiff_singleton_of_mem hr, h]
      omega
  refine ⟨fun s hs => ?_, fun k => ?_⟩
  · ext r
    constructor
    · exact fun h => inj h.1 hs h.2.2
    · rintro rfl
      exact ⟨hs, hfin _ hs, rfl⟩
  · obtain ⟨m, ⟨s, hs, rfl⟩, hm⟩ := (hinf.image inj).exists_gt k
    exact down ((L s).ncard - k) k s hs (by dsimp only at hm; omega)

/-- The jumps with line coordinate in `[m,m+1)`. -/
def bnd (x : ℝ≥0 → ℝ) (m : ℕ) : Set ℝ≥0 := {r | r ∈ jumps x ∧ (m : ℝ) ≤ lineCoord x r ∧ lineCoord x r < m + 1}

structure Bands (x : ℝ≥0 → ℝ) : Prop where
  inj : InjOn (jump x) (jumps x)
  fin : ∀ m, ∀ δ : ℝ, 0 < δ → {r | r ∈ bnd x m ∧ δ < jump x r}.Finite
  inf : ∀ m, (bnd x m).Infinite
  nonneg : ∀ r ∈ jumps x, 0 ≤ lineCoord x r

variable {x : ℝ≥0 → ℝ}

theorem Bands.rank (h : Bands x) (m : ℕ) :
    (∀ s ∈ bnd x m, {r | r ∈ bnd x m ∧ {r' | r' ∈ bnd x m ∧ jump x r < jump x r'}.Finite ∧
      {r' | r' ∈ bnd x m ∧ jump x r < jump x r'}.ncard = {r' | r' ∈ bnd x m ∧ jump x s < jump x r'}.ncard} = {s}) ∧
      ∀ k, ∃ s ∈ bnd x m, {r' | r' ∈ bnd x m ∧ jump x s < jump x r'}.ncard = k :=
  S27O3.rank (J := bnd x m) (l := jump x) (h.inj.mono fun _ hr => hr.1) (fun s hs => h.fin m _ hs.1) (h.inf m)

/-- **The jump `(m,k)`.** -/
theorem Bands.spec (h : Bands x) (i : ℕ × ℕ) : bandJump x i ∈ bnd x i.1 ∧
    {r | r ∈ bnd x i.1 ∧ jump x (bandJump x i) < jump x r}.ncard = i.2 := by
  obtain ⟨s, hs, hk⟩ := (h.rank i.1).2 i.2
  have h1 := (h.rank i.1).1 s hs
  rw [hk] at h1
  have e : bandJump x i = s := (congrArg sInf h1).trans (csInf_singleton s)
  rw [e]
  exact ⟨hs, hk⟩

theorem Bands.surj (h : Bands x) {m : ℕ} {s : ℝ≥0} (hs : s ∈ bnd x m) : ∃ k, bandJump x (m, k) = s :=
  ⟨_, (congrArg sInf ((h.rank m).1 s hs)).trans (csInf_singleton s)⟩

theorem mem_band {r : ℝ≥0} (hr : r ∈ jumps x) (h0 : 0 ≤ lineCoord x r) : r ∈ bnd x ⌊lineCoord x r⌋₊ :=
  ⟨hr, Nat.floor_le h0, Nat.lt_floor_add_one _⟩

theorem band_uniq {r : ℝ≥0} {m n : ℕ} (h : r ∈ bnd x m) (h' : r ∈ bnd x n) : m = n := by
  have h1 : (m : ℝ) < n + 1 := h.2.1.trans_lt h'.2.2
  have h2 : (n : ℝ) < m + 1 := h'.2.1.trans_lt h.2.2
  have h1 : m < n + 1 := by exact_mod_cast h1
  have h2 : n < m + 1 := by exact_mod_cast h2
  omega

theorem Bands.bij (h : Bands x) : BijOn (bandJump x) univ (jumps x) := by
  refine ⟨fun i _ => (h.spec i).1.1, fun i _ j _ hij => ?_, fun r hr => ?_⟩
  · have h1 := h.spec i
    have h2 := h.spec j
    rw [← hij] at h2
    have h3 := band_uniq h1.1 h2.1
    refine Prod.ext h3 ?_
    rw [← h1.2, ← h2.2, h3]
  · obtain ⟨k, hk⟩ := h.surj (mem_band hr (h.nonneg r hr))
    exact ⟨_, mem_univ _, hk⟩

end MoT.S27O3
