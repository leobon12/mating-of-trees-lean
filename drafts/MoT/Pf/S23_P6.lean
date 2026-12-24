/-
Crossings (deterministic): a curve of large diameter which contains no disk of a given radius passes
through many squares of a lattice, and on a piece of time in each of them it keeps both properties at
the smaller scale.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false

open Set Filter Topology

namespace MoT.Pf.S23_P6

/-- The centre of the square `[m s, (m+1) s] × [n s, (n+1) s]`. -/
noncomputable def centre (s : ℝ) (q : ℤ × ℤ) : ℂ := ⟨((q.1 : ℝ) + 1 / 2) * s, ((q.2 : ℝ) + 1 / 2) * s⟩

/-- The closed square. -/
def square (s : ℝ) (q : ℤ × ℤ) : Set ℂ :=
  {z | z.re ∈ Icc ((q.1 : ℝ) * s) (((q.1 : ℝ) + 1) * s) ∧ z.im ∈ Icc ((q.2 : ℝ) * s) (((q.2 : ℝ) + 1) * s)}

/-- Neighbours, the diagonal ones included. -/
def Adjacent (q q' : ℤ × ℤ) : Prop := q ≠ q' ∧ |q.1 - q'.1| ≤ 1 ∧ |q.2 - q'.2| ≤ 1

/-- `K` contains no open disk of radius `a`. -/
def NoDisk (K : Set ℂ) (a : ℝ) : Prop := ∀ z : ℂ, ¬ Metric.ball z a ⊆ K

private lemma isClosed_square (s : ℝ) (q : ℤ × ℤ) : IsClosed (square s q) :=
  (isClosed_Icc.preimage Complex.continuous_re).inter (isClosed_Icc.preimage Complex.continuous_im)

private lemma norm_le_add (z w : ℂ) (x y : ℝ) (hre : |z.re - w.re| ≤ x) (him : |z.im - w.im| ≤ y) :
    dist z w ≤ x + y := by
  rw [dist_eq_norm]
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  rw [Complex.sub_re, Complex.sub_im]
  exact add_le_add hre him

private lemma abs_sub_centre (s : ℝ) (m : ℤ) (x : ℝ) (h : x ∈ Icc ((m : ℝ) * s) (((m : ℝ) + 1) * s)) :
    |x - ((m : ℝ) + 1 / 2) * s| ≤ s / 2 := by
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

private lemma mem_square_floor (s : ℝ) (hs : 0 < s) (z : ℂ) :
    z ∈ square s (⌊z.re / s⌋, ⌊z.im / s⌋) := by
  have h : ∀ x : ℝ, x ∈ Icc ((⌊x / s⌋ : ℝ) * s) (((⌊x / s⌋ : ℝ) + 1) * s) := by
    intro x
    constructor
    · rw [← le_div_iff₀ hs]
      exact Int.floor_le _
    · rw [← div_le_iff₀ hs]
      exact (Int.lt_floor_add_one _).le
  exact ⟨h z.re, h z.im⟩

/-- Two closed squares which meet have indices differing by at most one. -/
private lemma abs_index_le (s : ℝ) (hs : 0 < s) (m n : ℤ) (x : ℝ)
    (hm : x ∈ Icc ((m : ℝ) * s) (((m : ℝ) + 1) * s))
    (hn : x ∈ Icc ((n : ℝ) * s) (((n : ℝ) + 1) * s)) : |m - n| ≤ 1 := by
  have h1 : (m : ℝ) ≤ (n : ℝ) + 1 := le_of_mul_le_mul_right (hm.1.trans hn.2) hs
  have h2 : (n : ℝ) ≤ (m : ℝ) + 1 := le_of_mul_le_mul_right (hn.1.trans hm.2) hs
  have h3 : m ≤ n + 1 := by exact_mod_cast h1
  have h4 : n ≤ m + 1 := by exact_mod_cast h2
  rw [abs_le]
  omega

private lemma finite_meeting (s : ℝ) (hs : 0 < s) (K : Set ℂ) (hK : K ⊆ Metric.closedBall 0 2) :
    {q : ℤ × ℤ | (square s q ∩ K).Nonempty}.Finite := by
  set N : ℤ := ⌈2 / s⌉ + 1 with hN
  refine ((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).subset ?_
  rintro q ⟨z, hz, hzK⟩
  have hz2 : ‖z‖ ≤ 2 := mem_closedBall_zero_iff.1 (hK hzK)
  have h : ∀ (m : ℤ) (x : ℝ), |x| ≤ 2 → x ∈ Icc ((m : ℝ) * s) (((m : ℝ) + 1) * s) →
      m ∈ Icc (-N) N := by
    intro m x hx hm
    have hc : 2 / s ≤ (⌈2 / s⌉ : ℝ) := Int.le_ceil _
    have h1 : (m : ℝ) ≤ 2 / s := by
      rw [le_div_iff₀ hs]
      linarith [hm.1, (abs_le.1 hx).2]
    have h2 : -(2 / s) ≤ (m : ℝ) + 1 := by
      rw [← neg_div, div_le_iff₀ hs]
      linarith [hm.2, (abs_le.1 hx).1]
    constructor
    · have : (-N : ℝ) ≤ (m : ℝ) := by
        rw [hN]; push_cast; linarith
      exact_mod_cast this
    · have : (m : ℝ) ≤ (N : ℝ) := by
        rw [hN]; push_cast; linarith
      exact_mod_cast this
  exact ⟨h q.1 z.re ((Complex.abs_re_le_norm z).trans hz2) hz.1,
    h q.2 z.im ((Complex.abs_im_le_norm z).trans hz2) hz.2⟩

/-- A path of distinct neighbouring squares, all meeting `K`, between two points of `K`. -/
private lemma square_path (s : ℝ) (hs : 0 < s) (K : Set ℂ) (hK : IsPreconnected K)
    (hK2 : K ⊆ Metric.closedBall 0 2) (x y : ℂ) (hx : x ∈ K) (hy : y ∈ K) :
    ∃ (n : ℕ) (q : Fin n → ℤ × ℤ), dist x y ≤ 2 * s * n ∧ Function.Injective q ∧
      (∀ i, (square s (q i) ∩ K).Nonempty) ∧
      ∀ i j : Fin n, (j : ℕ) = i + 1 → Adjacent (q i) (q j) := by
  classical
  set V : Set (ℤ × ℤ) := {q | (square s q ∩ K).Nonempty} with hV
  have hVfin : V.Finite := finite_meeting s hs K hK2
  set G : SimpleGraph V := SimpleGraph.fromRel fun a b : V => Adjacent a.1 b.1 with hG
  have hGadj : ∀ a b : V, G.Adj a b → Adjacent a.1 b.1 := by
    intro a b h
    rcases h.2 with h' | h'
    · exact h'
    · exact ⟨h'.1.symm, by rw [abs_sub_comm]; exact h'.2.1, by rw [abs_sub_comm]; exact h'.2.2⟩
  let a : V := ⟨(⌊x.re / s⌋, ⌊x.im / s⌋), ⟨x, mem_square_floor s hs x, hx⟩⟩
  let b : V := ⟨(⌊y.re / s⌋, ⌊y.im / s⌋), ⟨y, mem_square_floor s hs y, hy⟩⟩
  have hreach : G.Reachable a b := by
    by_contra hb
    set A : Set ℂ := ⋃ q ∈ {q ∈ V | ∃ h : q ∈ V, G.Reachable a ⟨q, h⟩}, square s q with hA
    set B : Set ℂ := ⋃ q ∈ {q ∈ V | ∃ h : q ∈ V, ¬ G.Reachable a ⟨q, h⟩}, square s q with hB
    have hAc : IsClosed A :=
      (hVfin.subset (sep_subset _ _)).isClosed_biUnion fun q _ => isClosed_square s q
    have hBc : IsClosed B :=
      (hVfin.subset (sep_subset _ _)).isClosed_biUnion fun q _ => isClosed_square s q
    have hcov : K ⊆ A ∪ B := by
      intro z hz
      have hzq := mem_square_floor s hs z
      have hq : (⌊z.re / s⌋, ⌊z.im / s⌋) ∈ V := ⟨z, hzq, hz⟩
      by_cases h : G.Reachable a ⟨_, hq⟩
      · exact Or.inl (mem_biUnion ⟨hq, hq, h⟩ hzq)
      · exact Or.inr (mem_biUnion ⟨hq, hq, h⟩ hzq)
    have hAne : (K ∩ A).Nonempty :=
      ⟨x, hx, mem_biUnion (x := a.1) ⟨a.2, a.2, SimpleGraph.Reachable.refl _⟩
        (mem_square_floor s hs x)⟩
    have hBne : (K ∩ B).Nonempty :=
      ⟨y, hy, mem_biUnion (x := b.1) ⟨b.2, b.2, hb⟩ (mem_square_floor s hs y)⟩
    obtain ⟨z, hzK, hzA, hzB⟩ := isPreconnected_closed_iff.1 hK A B hAc hBc hcov hAne hBne
    obtain ⟨q, ⟨_, hqV, hq⟩, hzq⟩ := mem_iUnion₂.1 hzA
    obtain ⟨q', ⟨_, hqV', hq'⟩, hzq'⟩ := mem_iUnion₂.1 hzB
    have hne : (⟨q, hqV⟩ : V) ≠ ⟨q', hqV'⟩ := fun h => hq' (h ▸ hq)
    have hne' : q ≠ q' := fun h => hne (Subtype.ext h)
    have hadj : G.Adj ⟨q, hqV⟩ ⟨q', hqV'⟩ :=
      ⟨hne, Or.inl ⟨hne', abs_index_le s hs _ _ _ hzq.1 hzq'.1,
        abs_index_le s hs _ _ _ hzq.2 hzq'.2⟩⟩
    exact hq' (hq.trans hadj.reachable)
  obtain ⟨p, hp⟩ := hreach.exists_isPath
  refine ⟨p.length + 1, fun i => (p.getVert i).1, ?_, ?_, fun i => (p.getVert i).2, ?_⟩
  · have hstep : ∀ m ≤ p.length,
        |(centre s (p.getVert m).1).re - (centre s a.1).re| ≤ m * s ∧
          |(centre s (p.getVert m).1).im - (centre s a.1).im| ≤ m * s := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 := ih (by omega)
        have h2 := hGadj _ _ (p.adj_getVert_succ (i := m) (by omega))
        have h3 : ∀ u v : ℤ, |u - v| ≤ 1 →
            |((v : ℝ) + 1 / 2) * s - ((u : ℝ) + 1 / 2) * s| ≤ s := by
          intro u v huv
          have : |((v : ℝ) - u)| ≤ 1 := by
            rw [abs_sub_comm]; exact_mod_cast huv
          rw [show ((v : ℝ) + 1 / 2) * s - ((u : ℝ) + 1 / 2) * s = ((v : ℝ) - u) * s by ring,
            abs_mul, abs_of_pos hs]
          exact mul_le_of_le_one_left hs.le this
        push_cast
        rw [add_mul, one_mul, add_comm ((m : ℝ) * s)]
        exact ⟨(abs_sub_le _ (centre s (p.getVert m).1).re _).trans
            (add_le_add (h3 _ _ h2.2.1) h1.1),
          (abs_sub_le _ (centre s (p.getVert m).1).im _).trans
            (add_le_add (h3 _ _ h2.2.2) h1.2)⟩
    have hlast := hstep p.length le_rfl
    rw [p.getVert_length] at hlast
    have hxa := mem_square_floor s hs x
    have hyb := mem_square_floor s hs y
    have hre : |x.re - y.re| ≤ ((p.length : ℝ) + 1) * s := by
      have e1 : |x.re - (centre s a.1).re| ≤ s / 2 := abs_sub_centre s _ _ hxa.1
      have e2 : |y.re - (centre s b.1).re| ≤ s / 2 := abs_sub_centre s _ _ hyb.1
      rw [abs_sub_comm] at e2
      have t1 := abs_sub_le x.re (centre s a.1).re y.re
      have t2 := abs_sub_le (centre s a.1).re (centre s b.1).re y.re
      have e3 := hlast.1
      rw [abs_sub_comm] at e3
      linarith
    have him : |x.im - y.im| ≤ ((p.length : ℝ) + 1) * s := by
      have e1 : |x.im - (centre s a.1).im| ≤ s / 2 := abs_sub_centre s _ _ hxa.2
      have e2 : |y.im - (centre s b.1).im| ≤ s / 2 := abs_sub_centre s _ _ hyb.2
      rw [abs_sub_comm] at e2
      have t1 := abs_sub_le x.im (centre s a.1).im y.im
      have t2 := abs_sub_le (centre s a.1).im (centre s b.1).im y.im
      have e3 := hlast.2
      rw [abs_sub_comm] at e3
      linarith
    have := norm_le_add x y _ _ hre him
    push_cast
    linarith
  · intro i j h
    have hi : (i : ℕ) ∈ {i | i ≤ p.length} := Nat.le_of_lt_succ i.2
    have hj : (j : ℕ) ∈ {i | i ≤ p.length} := Nat.le_of_lt_succ j.2
    exact Fin.ext (hp.getVert_injOn hi hj (Subtype.ext h))
  · intro i j hij
    have hj := j.2
    have := hGadj _ _ (p.adj_getVert_succ (i := i) (by omega))
    simp only [hij]
    exact this

/-- **P6, the path of squares.** -/
theorem P6_crossing (c : ℝ → ℂ) (hc : Continuous c) (s a Δ σ τ : ℝ) (hs : 0 < s) (hστ : σ < τ)
    (hΔ : 4 * s < Δ) (hB : c '' Icc σ τ ⊆ Metric.closedBall 0 2)
    (hd : Δ ≤ Metric.diam (c '' Icc σ τ)) (ha : NoDisk (c '' Icc σ τ) a)
    (S : Set ℝ) (hS : Dense S) :
    ∃ (n : ℕ) (q : Fin n → ℤ × ℤ), Δ / (2 * s) ≤ n ∧ Function.Injective q ∧
      (∀ i : Fin n, (square s (q i) ∩ Metric.closedBall 0 2).Nonempty) ∧
      (∀ i j : Fin n, (j : ℕ) = i + 1 → Adjacent (q i) (q j)) ∧
      ∀ i, ∃ t ∈ S ∩ Icc σ τ, ∃ t' ∈ S ∩ Icc σ τ, t < t' ∧
        c '' Icc t t' ⊆ Metric.ball (centre s (q i)) (3 * s) ∧
        s / 2 ≤ Metric.diam (c '' Icc t t') ∧ NoDisk (c '' Icc t t') a := by
  set K := c '' Icc σ τ with hKdef
  have hKc : IsCompact K := isCompact_Icc.image hc
  have hKpre : IsPreconnected K := isPreconnected_Icc.image c hc.continuousOn
  have hKne : K.Nonempty := (nonempty_Icc.2 hστ.le).image c
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hKc.prod hKc).exists_isMaxOn (hKne.prod hKne)
    (continuous_dist.continuousOn)
  have hxy : Δ ≤ dist x y :=
    hd.trans (Metric.diam_le_of_forall_dist_le dist_nonneg fun u hu v hv =>
      hmax (show (u, v) ∈ K ×ˢ K from ⟨hu, hv⟩))
  obtain ⟨n, q, hlen, hinj, hmeet, hadj⟩ := square_path s hs K hKpre hB x y hx hy
  refine ⟨n, q, ?_, hinj, fun i => (hmeet i).mono (inter_subset_inter_right _ hB), hadj, fun i => ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨z, hzq, u, hu, rfl⟩ := hmeet i
  set o := centre s (q i) with ho
  set f : ℝ → ℝ := fun r => dist (c r) o with hf
  have hfc : Continuous f := hc.dist continuous_const
  have hfu : f u ≤ s := by
    have := norm_le_add (c u) o (s / 2) (s / 2) (abs_sub_centre s _ _ hzq.1)
      (abs_sub_centre s _ _ hzq.2)
    simp only [hf]
    linarith
  -- a time at distance more than `2 s` from the centre
  obtain ⟨v, hv, hfv⟩ : ∃ v ∈ Icc σ τ, 2 * s < f v := by
    by_contra h
    have h' : ∀ v ∈ Icc σ τ, f v ≤ 2 * s := fun v hv => not_lt.1 fun hlt => h ⟨v, hv, hlt⟩
    have : Metric.diam K ≤ 4 * s := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
      have h1 : dist (c v) o ≤ 2 * s := h' v hv
      have h2 : dist (c w) o ≤ 2 * s := h' w hw
      have := dist_triangle_right (c v) (c w) o
      linarith
    linarith
  -- the first time on the way from `u` to `v` at distance `2 s`
  set g : ℝ → ℝ := fun l => u + l * (v - u) with hg
  have hgc : Continuous g := continuous_const.add (continuous_id.mul continuous_const)
  set L : Set ℝ := Icc 0 1 ∩ {l | 2 * s ≤ f (g l)} with hL
  have hLc : IsCompact L :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (hfc.comp hgc))
  have hLne : L.Nonempty := ⟨1, ⟨zero_le_one, le_rfl⟩, by
    change 2 * s ≤ f (u + 1 * (v - u))
    rw [one_mul, add_sub_cancel]
    exact hfv.le⟩
  set l₀ := sInf L with hl₀
  have hl₀L : l₀ ∈ L := hLc.sInf_mem hLne
  have hg0 : g 0 = u := by simp [hg]
  have hbefore : ∀ l ∈ Icc (0 : ℝ) l₀, f (g l) ≤ 2 * s := by
    have hlt : ∀ l ∈ Ico (0 : ℝ) l₀, f (g l) ≤ 2 * s := by
      intro l hl
      refine le_of_not_gt fun h => ?_
      have : l₀ ≤ l := csInf_le hLc.bddBelow ⟨⟨hl.1, hl.2.le.trans hl₀L.1.2⟩, h.le⟩
      exact absurd hl.2 (not_lt.2 this)
    have h0 : (0 : ℝ) ≠ l₀ := by
      intro h
      have h2 : 2 * s ≤ f (g l₀) := hl₀L.2
      rw [← h, hg0] at h2
      linarith
    intro l hl
    have hcl : IsClosed {l | f (g l) ≤ 2 * s} := isClosed_le (hfc.comp hgc) continuous_const
    have h1 : closure (Ico (0 : ℝ) l₀) ⊆ {l | f (g l) ≤ 2 * s} := closure_minimal hlt hcl
    rw [closure_Ico h0] at h1
    exact h1 hl
  set w := g l₀ with hw
  have hfw : 2 * s ≤ f w := hl₀L.2
  have hwI : w ∈ Icc σ τ := by
    have h := (convex_Icc σ τ).add_smul_sub_mem hu hv hl₀L.1
    simpa [hw, hg, smul_eq_mul] using h
  have huw : u ≠ w := fun h => by rw [← h] at hfw; linarith
  have hseg : ∀ r ∈ uIcc u w, f r ≤ 2 * s := by
    intro r hr
    have hsub : uIcc u w ⊆ g '' Icc 0 l₀ := by
      have hconn : IsPreconnected (g '' Icc 0 l₀) := isPreconnected_Icc.image g hgc.continuousOn
      exact hconn.ordConnected.uIcc_subset ⟨0, left_mem_Icc.2 hl₀L.1.1, hg0⟩
        ⟨l₀, right_mem_Icc.2 hl₀L.1.1, rfl⟩
    obtain ⟨l, hl, rfl⟩ := hsub hr
    exact hbefore l hl
  set lo := min u w with hlo
  set hi := max u w with hhi
  have hlohi : lo < hi := min_lt_max.2 huw
  have hloI : lo ∈ Icc σ τ := ⟨le_min hu.1 hwI.1, min_le_of_left_le hu.2⟩
  have hhiI : hi ∈ Icc σ τ := ⟨le_max_of_le_left hu.1, max_le hu.2 hwI.2⟩
  have hends : s ≤ dist (c lo) (c hi) := by
    have h1 : s ≤ dist (c u) (c w) := by
      have h2 := dist_triangle (c w) (c u) o
      rw [dist_comm (c w) (c u)] at h2
      change 2 * s ≤ dist (c w) o at hfw
      change dist (c u) o ≤ s at hfu
      linarith
    rcases le_total u w with h | h
    · rwa [hlo, hhi, min_eq_left h, max_eq_right h]
    · rwa [hlo, hhi, min_eq_right h, max_eq_left h, dist_comm]
  -- times of `S` near the two ends
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc σ τ) hc.continuousOn) (s / 4)
    (by positivity)
  set η := min δ ((hi - lo) / 2) with hη
  have hη0 : 0 < η := lt_min hδ (by linarith)
  have hηδ : η ≤ δ := min_le_left _ _
  have hηh : η ≤ (hi - lo) / 2 := min_le_right _ _
  have hnear : ∀ e ∈ Icc σ τ, ∃ t ∈ S ∩ Icc σ τ, |t - e| < η := by
    intro e he
    have hne : (Ioo σ τ ∩ Ioo (e - η) (e + η)).Nonempty := by
      rw [Ioo_inter_Ioo, nonempty_Ioo, max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨hστ, by linarith [he.1]⟩, by linarith [he.2], by linarith⟩
    obtain ⟨t, ht, htS⟩ := hS.inter_open_nonempty _ (isOpen_Ioo.inter isOpen_Ioo) hne
    refine ⟨t, ⟨htS, Ioo_subset_Icc_self ht.1⟩, ?_⟩
    rw [abs_lt]
    exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
  obtain ⟨t, ht, htlo⟩ := hnear lo hloI
  obtain ⟨t', ht', hthi⟩ := hnear hi hhiI
  have h1 := abs_lt.1 htlo
  have h2 := abs_lt.1 hthi
  have htt : t < t' := by linarith
  have hsubI : Icc t t' ⊆ Icc σ τ := Icc_subset_Icc ht.2.1 ht'.2.2
  refine ⟨t, ht, t', ht', htt, ?_, ?_, fun z' hz' => ha z' (hz'.trans (image_mono hsubI))⟩
  · rintro _ ⟨r, hr, rfl⟩
    set r' := max lo (min r hi) with hr'
    have hr'u : r' ∈ uIcc u w := ⟨le_max_left _ _, max_le hlohi.le (min_le_right _ _)⟩
    have hr'I : r' ∈ Icc σ τ :=
      ⟨hloI.1.trans (le_max_left _ _), max_le hloI.2 ((min_le_right _ _).trans hhiI.2)⟩
    have hrr : dist r r' < δ := by
      refine lt_of_lt_of_le ?_ hηδ
      rw [Real.dist_eq, abs_lt]
      rcases le_total r lo with h | h
      · have e : r' = lo := by
          rw [hr', max_eq_left ((min_le_left _ _).trans h)]
        rw [e]
        exact ⟨by linarith [hr.1], by linarith⟩
      rcases le_total r hi with h' | h'
      · have e : r' = r := by rw [hr', min_eq_left h', max_eq_right h]
        rw [e, sub_self]
        exact ⟨by linarith, hη0⟩
      · have e : r' = hi := by rw [hr', min_eq_right h', max_eq_right hlohi.le]
        rw [e]
        exact ⟨by linarith, by linarith [hr.2]⟩
    have h3 := huc r (hsubI hr) r' hr'I hrr
    have h4 : dist (c r') o ≤ 2 * s := hseg r' hr'u
    have h5 := dist_triangle (c r) (c r') o
    rw [Metric.mem_ball]
    linarith
  · have h3 := huc t ht.2 lo hloI (lt_of_lt_of_le (by rw [Real.dist_eq]; exact htlo) hηδ)
    have h4 := huc t' ht'.2 hi hhiI (lt_of_lt_of_le (by rw [Real.dist_eq]; exact hthi) hηδ)
    have h5 := dist_triangle4 (c lo) (c t) (c t') (c hi)
    rw [dist_comm (c lo) (c t)] at h5
    have h6 : dist (c t) (c t') ≤ Metric.diam (c '' Icc t t') :=
      Metric.dist_le_diam_of_mem (isCompact_Icc.image hc).isBounded
        (mem_image_of_mem c (left_mem_Icc.2 htt.le)) (mem_image_of_mem c (right_mem_Icc.2 htt.le))
    linarith

/-- **P6, separated centres.** -/
theorem P6_separated (s : ℝ) (hs : 0 < s) (Q : Finset (ℤ × ℤ)) :
    ∃ Q' ⊆ Q, Q.card ≤ 169 * Q'.card ∧
      (Q' : Set (ℤ × ℤ)).Pairwise fun q q' => Disjoint (Metric.closedBall (centre s q) (6 * s))
        (Metric.closedBall (centre s q') (6 * s)) := by
  classical
  set col : ℤ × ℤ → ZMod 13 × ZMod 13 := fun q => ((q.1 : ZMod 13), (q.2 : ZMod 13)) with hcol
  obtain ⟨k, hk⟩ : ∃ k, Q.card ≤ 169 * (Q.filter fun q => col q = k).card := by
    by_contra h
    have h' : ∀ k, 169 * (Q.filter fun q => col q = k).card < Q.card :=
      fun k => not_le.1 fun hle => h ⟨k, hle⟩
    have h1 := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty (α := ZMod 13 × ZMod 13))
      fun k _ => h' k
    rw [← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise fun q _ => Finset.mem_univ (col q),
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, ZMod.card, smul_eq_mul] at h1
    omega
  refine ⟨Q.filter fun q => col q = k, Finset.filter_subset _ _, hk, ?_⟩
  intro q hq q' hq' hne
  have hcq : col q = col q' := (Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm
  have h13 : ∀ m n : ℤ, (m : ZMod 13) = (n : ZMod 13) → m ≠ n →
      13 * s ≤ |((m : ℝ) + 1 / 2) * s - ((n : ℝ) + 1 / 2) * s| := by
    intro m n h hmn
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h
    have h2 : (13 : ℤ) ≤ |n - m| := Int.le_of_dvd (by simpa [sub_eq_zero] using hmn.symm)
      ((dvd_abs _ _).2 (by exact_mod_cast h))
    have h3 : (13 : ℝ) ≤ |(m : ℝ) - n| := by
      rw [abs_sub_comm]; exact_mod_cast h2
    rw [show ((m : ℝ) + 1 / 2) * s - ((n : ℝ) + 1 / 2) * s = ((m : ℝ) - n) * s by ring,
      abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_right h3 hs.le
  have hfar : 13 * s ≤ dist (centre s q) (centre s q') := by
    rw [dist_eq_norm]
    by_cases h1 : q.1 = q'.1
    · have h2 : q.2 ≠ q'.2 := fun h2 => hne (Prod.ext h1 h2)
      refine (h13 _ _ (congrArg Prod.snd hcq) h2).trans ?_
      exact Complex.abs_im_le_norm (centre s q - centre s q')
    · refine (h13 _ _ (congrArg Prod.fst hcq) h1).trans ?_
      exact Complex.abs_re_le_norm (centre s q - centre s q')
  exact Metric.closedBall_disjoint_closedBall (by linarith)

end MoT.Pf.S23_P6

#print axioms MoT.Pf.S23_P6.P6_crossing
#print axioms MoT.Pf.S23_P6.P6_separated
