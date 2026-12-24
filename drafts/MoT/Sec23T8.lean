/- 23.T8: the record of an interval is a function of the increments of the pair on it.

The words are `intervalRec`, `capacity` of `MoT.Sec23Words`, `incr`, `xRec` of
`drafts/MoT/Sec23Records.lean` and `LocRemHomeo` of `drafts/MoT/Anc12Def`.

`q` are the time labels of the record, any countable family with dense range (the rationals, or `s`
plus the rationals, so that the record `recAt` of 26.1 is a case). `e` is the enumeration of times used
by the normalization. The interval `[a, b]` is any one; no stationarity is used to move it to `[-T, T]`.
What is asked of the curve `η` and of the pair `Z` are the nodes this one rests on, each in the form in
which it is used, almost surely:

* `h0`, `hp`, `hs` (node I5): `Z 0 = 0`, and `η` is proper and onto;
* `hsol`, `hcut`, `hsc` (node 23.T2, `t23_2_topology`, `t23_2_component`): every interval image is the
  closure of its interior, past and future at different times have no common area, and every component
  of the interior of an interval image is simply connected;
* `hF` (node I2, Theorem 21.2): equal times of `η` are a relation `Fib` of `Z`;
* `hI1` (node I1): countably many records of intervals before a cut are independent of countably many
  records of intervals after it, the form of `t23_3_indep`;
* `hrem` (node I3): at each fixed time, the common points of past and future, without the value of the
  curve there, are locally removable, the form of `t23_5b`;
* `hC4` (node 23.C4, Statement 23.2): the conclusion of `c4_sum_cubes`, for every `T > 0`: along
  partitions of `[-T, T]` with mesh to `0`, the sum of the cubes of the diameters, divided by the
  capacity of `η [-T, T]`, is measurable and its expectation goes to `0`.

The sample space is standard Borel, as in `t23_5b`. Nothing else is asked of `Z`; in particular not
that it is a Brownian motion. -/
import MoT.Sec23Records
import MoT.Anc12Def

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Sec23 MoT.Anc
open scoped ENNReal

theorem t23_8 {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : ι → ℝ) (hq : DenseRange q)
    (e : ℕ → ℝ) (he : DenseRange e) (η : Ω → ℝ → ℂ)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : Measurable Z) (h0 : ∀ᵐ ω ∂P, Z ω 0 = 0)
    (hp : ∀ᵐ ω ∂P, Tendsto (η ω) (cocompact ℝ) (cocompact ℂ))
    (hs : ∀ᵐ ω ∂P, Function.Surjective (η ω))
    (hsol : ∀ᵐ ω ∂P, ∀ u v, u < v → η ω '' Icc u v = closure (interior (η ω '' Icc u v)))
    (hcut : ∀ᵐ ω ∂P, ∀ u v, u < v → volume (η ω '' Iic u ∩ η ω '' Ici v) = 0)
    (hsc : ∀ᵐ ω ∂P, ∀ u v, ∀ x ∈ interior (η ω '' Icc u v),
      IsSimplyConnected (connectedComponentIn (interior (η ω '' Icc u v)) x))
    (Fib : C(ℝ, ℝ × ℝ) → Set (ℝ × ℝ))
    (hF : ∀ᵐ ω ∂P, ∀ s s', η ω s = η ω s' ↔ (s, s') ∈ Fib (Z ω))
    (hI1 : ∀ (c : ℝ) (A B : ℕ → ℝ × ℝ), (∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c) →
      (∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) →
      IndepFun (fun ω m => xRec q (A m).1 (A m).2 (η ω) (Z ω))
        (fun ω m => xRec q (B m).1 (B m).2 (η ω) (Z ω)) P)
    (hrem : ∀ t : ℝ, ∀ᵐ ω ∂P, LocRemHomeo {η ω t}ᶜ (η ω '' Iic t ∩ η ω '' Ici t))
    (hC4 : ∀ T : ℝ, 0 < T → ∀ (N : ℕ → ℕ) (t : (n : ℕ) → Fin (N n + 1) → ℝ),
      (∀ n, Monotone (t n)) → (∀ n, t n 0 = -T) → (∀ n, t n (Fin.last (N n)) = T) →
      (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ i : Fin (N n), t n i.succ - t n i.castSucc ≤ ε) →
      let S : ℕ → Ω → ℝ := fun n ω => ∑ i : Fin (N n),
        (Metric.diam (η ω '' Icc (t n i.castSucc) (t n i.succ)) / capacity e T (η ω)) ^ 3
      (∀ n, AEMeasurable (S n) P) ∧ Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (S n ω) ∂P) atTop (𝓝 0))
    (a b : ℝ) (hab : a < b) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ι × ι × ι → OnePoint ℂ),
      Measurable Φ ∧ ∀ᵐ ω ∂P, intervalRec q a b (η ω) = Φ (incr a b (Z ω)) := by
  sorry
