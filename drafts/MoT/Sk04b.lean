import MoT.Sk04Def
import MoT.Anc_4_text2
import MoT.Anc_4_text3
import MoT.SrfOpen
import MoT.Sk04S4
import MoT.Sk04bDef

/-!
# The skeleton of Section 4, part 2: the bead, the chain, disks and spheres (rows 4.C1, 4.C2, 4.C3)

Statements only. Missing pieces found by the join: 4.J0 (the explicit sample is a Poisson process), 4.J1 (the law of a chain depends only on the
intensity). Rows 4.S1 and 4.S2 are glue and are proved in `Sk04JoinB.lean`; row 4.S4 is `SRO3` and `Sk04S4`.

**Range.** Lengths and sphere areas have moments of all orders `q < 4/k`. For `q ≤ 1` this follows from the first moment. For `1 < q < 4/k` one needs 3.A7
(optional: only disks and spheres with `k ≤ 2` use it). So the tails and the disintegrations are stated for every exponent, with the finite moment as the only
condition, and the moments apart: `n4_C1b` (`q ≤ 1`) and `n4_C3o` (`1 < q < 4/k`, optional).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk04

variable {γ : ℝ}

/-! ## The two pieces about enumerations -/

/-- **4.J0** (`isPoisson_poissonSeq` of `SrfOpen.lean`; no row of the table names it): the explicit sample is a Poisson process. Supplier: 2.B1a
(`POIA`, whose existence proof uses the same construction). -/
theorem n4_J0 : type_of% @isPoisson_poissonSeq := by sorry

/-- **4.J1, the law of an unordered collection depends only on the intensity.** `r` lists the points of a Poisson process of intensity `μ`, in any enumeration;
`Q` does not see the enumeration (`SamePoints`). Then `Q(r)` has the law of `Q` under the explicit sample `poissonSeq μ`. With `Q = plainBeads γ` this identifies a thin
wedge from its Poisson process: `eq:poisaction` for the wedge (4.S2), 6.P9 (last clause), 13.T. Proof: a Borel choice of an enumeration from the point measure (send `X`
into `ℝ` by a Borel injection; in each of countably many disjoint sets of finite intensity list the atoms, with multiplicity, in increasing order), then uniqueness of the
law of the point measure. Suppliers: 4.J0, 2.B1a (`POIA.identDistrib`). -/
theorem n4_J1 {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Inhabited X] {μ : Measure X} [SigmaFinite μ]
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {r : Ω → ℕ → Option X} (hr : AEMeasurable r P)
    (hN : Lev.IsPoisson (fun ω => pointMeasure (r ω)) μ P) {Y : Type} [MeasurableSpace Y] {Q : (ℕ → Option X) → Y} (hQ : Measurable Q)
    (hinv : ∀ r s, SamePoints r s → Q r = Q s) :
    HasLawOn P (fun ω => Q (r ω)) ((poissonSeq μ).map Q) := by sorry

/-! ## 4.C1: one bead -/

/-- **4.C1a, symmetries of bead and sphere, and `S_b`.** Text 06-levels 357-366, report docs/reading/sections-03-06.md §3 C1 (a), (b). Suppliers: 4.B2 (c), (d), 3.F3 (symmetries of the lateral
fields), 4.S4. -/
theorem n4_C1a : type_of% @Anc.anc_4_text_beadSymm := by sorry

/-- **4.C1b, the tails** `eq:tails`. Text 06-levels 367-383, report docs/reading/sections-03-06.md §3 C1 (c). `D₀` is the size under the law `maxZero` with maximum zero.
(a) For every `c > 0` and `z > 0`: `n(D > z) = E D₀^{c/λ_D} · z^{-c/λ_D}`, as an identity in `[0,∞]`, for the length of each bank, the perimeter, the area and the lifetime.
(b) The sizes are positive and finite almost everywhere, for `n` and for the law with maximum zero.
(c) Moments of `D₀`: banks (the same for both) and perimeter for `0 < q ≤ 1`, area for `0 < q < min(1, 2/k)`, lifetime for all `q > 0`.
Suppliers: 4.B2 (d), 4.S4, 3.A2, 3.S2 (`D = e^{λm} D₀`, one event for all `m`), 3.A6, 3.A5, 4.L5a, 3.F3. -/
theorem n4_C1b (hγ : γ ∈ Ioo 0 2) :
    (∀ c : ℝ, 0 < c → ∀ z : ℝ, 0 < z →
      (∀ s : Side, beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h s} =
        (∫⁻ h, bankTotal γ h s ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ)))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < bankTotal γ h .left + bankTotal γ h .right} =
        (∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ (2 * c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(2 * c / γ))) ∧
      beadMeasure γ c {h | ENNReal.ofReal z < qArea γ h univ} =
        (∫⁻ h, qArea γ h univ ^ (c / γ) ∂Anc.maxZero γ c) * ENNReal.ofReal (z ^ (-(c / γ))) ∧
      twoSided.prod (maxInt 2 c) {q | ENNReal.ofReal z < Anc.lifetime γ c q} =
        (∫⁻ b, Anc.lifetime γ c (b, 0) ^ (c / γ) ∂twoSided) * ENNReal.ofReal (z ^ (-(c / γ)))) ∧
    (∀ c : ℝ, 0 < c →
      (∀ᵐ h ∂beadMeasure γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      (∀ᵐ h ∂Anc.maxZero γ c, 0 < qArea γ h univ ∧ qArea γ h univ < ⊤ ∧ ∀ s, 0 < bankTotal γ h s ∧ bankTotal γ h s < ⊤) ∧
      ∀ᵐ q ∂twoSided.prod (maxInt 2 c), 0 < Anc.lifetime γ c q ∧ Anc.lifetime γ c q < ⊤) ∧
    ∀ c : ℝ, 0 < c →
      (∀ q ∈ Ioc (0 : ℝ) 1, ∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
      (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
      (∀ q ∈ Ioo (0 : ℝ) (min 1 (2 / γ ^ 2)), 0 < ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c ∧
        ∫⁻ h, qArea γ h univ ^ q ∂Anc.maxZero γ c < ⊤) ∧
      ∀ q : ℝ, 0 < q → 0 < ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided ∧ ∫⁻ b, Anc.lifetime γ c (b, 0) ^ q ∂twoSided < ⊤ := by sorry

/-! ## 4.C2: the Poisson chain of beads -/

section Chain

variable {w : ℝ}

/-- **4.C2a, labels, sizes, sums.** Text 06-levels 377-383, report docs/reading/sections-03-06.md §3 C2 (a), (b). Almost surely: labels are positive, different and dense; each bead has positive finite
area and banks; the sum of the areas, and of the lengths on each bank, over the beads with label at most `T` is finite for all `T` at once; the whole sums are infinite.
Suppliers: 4.J0, 2.B1a (`ae_lintegral_lt_top`, `void`), 4.C1b, 4.S4. -/
theorem n4_C2a (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w,
      (∀ i, (r i).isSome → 0 < lab r i ∧ ∀ g : Anc.Gauge, 0 < g.total γ (fieldAt r i) ∧ g.total γ (fieldAt r i) < ⊤) ∧
      (∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j) ∧
      (∀ a b : ℝ, 0 ≤ a → a < b → ∃ i, (r i).isSome ∧ lab r i ∈ Ioo a b) ∧
      ∀ g : Anc.Gauge, (∀ T : ℝ, (∑' i, if (r i).isSome ∧ lab r i ≤ T then g.total γ (fieldAt r i) else 0) < ⊤) ∧
        (∑' i, if (r i).isSome then g.total γ (fieldAt r i) else 0) = ⊤ := by sorry

/-- **4.C2b, the cumulative sizes are stable subordinators.** Text 06-levels 383-386, report docs/reading/sections-03-06.md §3 C2 (b). Suppliers: 4.C2a, 4.J0, 2.B1a (`laplace_real`,
`iIndepFun_restrict`), 4.C1b. -/
theorem n4_C2b : type_of% @Anc.anc_4_text_subord := by sorry

/-- **4.C2c, the labels are read off from any size** `D` with a power tail. Text 06-levels 394-397, report docs/reading/sections-03-06.md §3 C2 (d). For the four sizes the tail is 4.C1b; 6.P9 uses
it also for the lifetime. Suppliers: 4.C0 (`S04C0.strongLaw_ennreal`), 4.J0, 4.S4, 4.C2a (labels are different: `<` and `≤` differ by one point). -/
theorem n4_C2c (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {D : HField → ℝ≥0∞} (hD : Measurable D) {K β : ℝ} (hK : 0 < K) (hβ : 0 < β)
    (hT : ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ w) {h | ENNReal.ofReal ε < D h} = ENNReal.ofReal (K * ε ^ (-β))) :
    ∀ᵐ r ∂thinRaw γ w, (∀ ε : ℝ, 0 < ε → ∀ S : ℝ, {i | (r i).isSome ∧ lab r i ≤ S ∧ ENNReal.ofReal ε < D (fieldAt r i)}.Finite) ∧
      ∀ S : ℝ, TendstoUniformlyOn
        (fun ε v => ({i | (r i).isSome ∧ lab r i < v ∧ ENNReal.ofReal ε < D (fieldAt r i)}.ncard : ℝ) / (K * ε ^ (-β)))
        (fun v => v) (𝓝[>] 0) (Icc 0 S) := by sorry

/-- **4.C2d, the change of labels** `eq:poisaction`. Text 06-levels 398-401, report docs/reading/sections-03-06.md §3 C2 (e). Suppliers: 4.C1a (`S_b n = e^{cb} n`), 4.J0, 2.B1a
(`isPoisson_map`, `identDistrib`), 4.S4. -/
theorem n4_C2d : type_of% @Anc.anc_4_text_poisaction := by sorry

/-- **4.C2e, the pinches.** Text 06-levels 384-393, report docs/reading/sections-03-06.md §3 C2 (c). Deterministic from 4.C2a: for a family with the properties stated there the prefix sums have
null complement, and the end points of the beads determine the order isomorphism. Supplier: 4.C2a. -/
theorem n4_C2e : type_of% @Anc.anc_4_text_pinch := by sorry

/-- **4.C2f, the lists.** Report docs/reading/sections-03-06.md §3 C2 (f); the use is 6.P8 (09-marks 280-310). `ν` is any measure on fields, `A 0 ⊆ A 1 ⊆ …` sets of positive finite measure whose
union has full measure, with `∑ 1/ν(A n) < ∞` (in the use: `A n = {H ≥ -n}`, `ν(A n) = e^{cn}`). For the Poisson collection `r` of intensity `ds ⊗ ν`: (1) the marks in `A n`, listed in
the order of the labels, are independent with the law `ν( · | A n)`; (2) the list for `n` is a sublist of the list for `n+1`; (3) one Borel map `Φ` gives back the collection,
labels included, from all lists. Proof of (3): the label of an entry is the limit of (its number in the list `m`)/`ν(A m)`; Chebyshev and Borel-Cantelli, as the
variances are summable (`S04C0A.lintegral_count_sq`). Suppliers: 4.J0, 2.B1a, 4.C0. -/
theorem n4_C2f {ν : Measure HField} [SigmaFinite ν] {A : ℕ → Set HField} (hA : ∀ n, MeasurableSet (A n)) (hm : Monotone A) (h0 : ∀ n, 0 < ν (A n))
    (h1 : ∀ n, ν (A n) < ⊤) (hu : ν (⋃ n, A n)ᶜ = 0) (hs : ∑' n, (ν (A n))⁻¹ < ⊤) :
    (∀ n, HasLawOn (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν)) (fun r => nthIn r (A n))
      (Measure.infinitePi fun _ : ℕ => (cond ν (A n)).map some)) ∧
    (∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν), ∀ n, nthOf (nthIn r (A (n + 1))) (A n) = nthIn r (A n)) ∧
    ∃ Φ : (ℕ → ℕ → Option HField) → RawChain HField, Measurable Φ ∧
      ∀ᵐ r ∂poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod ν), SamePoints (Φ fun n => nthIn r (A n)) r := by sorry

/-- **4.C2g, restriction and concatenation.** Row 4.C2; text 06-levels 377-383 ("independent increments"); used by 9e (a late block), 15.A6 (the germ at the label `0`). For a fixed `T ≥ 0`: the
beads with label at most `T` and those after `T` are independent; the beads after `T`, labels counted from `T`, are again the whole collection in law; the beads up to `T`, followed by an
independent copy, are the whole collection in law. As in `eq:poisaction` the collections are read as point measures (as sequences the two parts are not independent: they share the places
of the enumeration); 4.J1 then gives the law of the chain. Suppliers: 4.J0, 2.B1a (`isPoisson_restrict`, `indepFun_restrict`, `isPoisson_map`, `isPoisson_add`, `identDistrib`), 4.S4. -/
theorem n4_C2g (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) {T : ℝ} (hT : 0 ≤ T) :
    IndepFun (fun r => pointMeasure (upTo T r)) (fun r => pointMeasure (after T r)) (thinRaw γ w) ∧
    HasLawOn (thinRaw γ w) (fun r => pointMeasure (after T r)) ((thinRaw γ w).map pointMeasure) ∧
    HasLawOn ((thinRaw γ w).prod (thinRaw γ w)) (fun q => pointMeasure (putAfter T q.1 q.2)) ((thinRaw γ w).map pointMeasure) := by sorry

end Chain

/-! ## 4.C3: disks and spheres of given size -/

/-- **4.C3a, disks of given perimeter**, for every weight for which the biasing moment is finite. Text 06-levels 484-498 (`eq:diskexact`), report docs/reading/sections-03-06.md §3 C3. (1) For all `l > 0`
the law `diskAt γ W l` is a probability measure and has perimeter `l`; (2) it is a measurable function of `l` (without this `bind` says nothing), and the disk measure is the integral of
these laws with the density `a E P₀^a l^{-a-1}`, `a = 2c/γ`; (3) scaling (without the condition on the moment). Suppliers: 4.B2 (d), 4.S4, 3.A2, 3.S2 (`P = e^{γm/2} P₀`), 4.C1b (b).
By 4.C1b (c) the moment is finite for `a ≤ 1`, that is `W ≤ k`; this contains the disk `W = 2`, `2 ≤ k < 4`, the only one used after Section 4. -/
theorem n4_C3a (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 < W) :
    (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂Anc.maxZero γ (wedgeDrift γ W) < ⊤ →
      (∀ l : ℝ, 0 < l → IsProbabilityMeasure (diskAt γ W l) ∧ ∀ᵐ h ∂diskAt γ W l, perimeter γ h = l) ∧
      AEMeasurable (diskAt γ W) (volume.restrict (Ioi 0)) ∧
      diskField γ W = ((volume.restrict (Ioi 0)).withDensity fun l =>
        (∫⁻ h, ENNReal.ofReal (perimeter γ h) ^ (2 * wedgeDrift γ W / γ) ∂Anc.maxZero γ (wedgeDrift γ W)) *
          ENNReal.ofReal (2 * wedgeDrift γ W / γ * l ^ (-(2 * wedgeDrift γ W / γ) - 1))).bind (diskAt γ W)) ∧
    ∀ l : ℝ, 0 < l → diskAt γ W l = (diskAt γ W 1).map fun h => shift h (2 / γ * Real.log l) := by sorry

/-- **4.C3b, spheres of given area**, `a = 2c/γ = W/k`. Text 06-levels 484-498, report docs/reading/sections-03-06.md §3 C3. As 4.C3a; in addition the area of a sphere is positive and finite, also with maximum zero, and
has moments of order `q ≤ 1`. Suppliers: 4.B2 (d), 4.S4, 3.A2, 3.S2, 3.A6 (unit band of the cylinder), 4.L5a (exponential decay), 3.A5, 3.F3. -/
theorem n4_C3b (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) :
    (∀ᵐ h ∂sphereField γ W, 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ᵐ h ∂Anc.maxZeroC γ (coneDrift γ W), 0 < planeArea γ h univ ∧ planeArea γ h univ < ⊤) ∧
    (∀ q ∈ Ioc (0 : ℝ) 1, 0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤) ∧
    (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂Anc.maxZeroC γ (coneDrift γ W) < ⊤ →
      (∀ A : ℝ, 0 < A → IsProbabilityMeasure (sphereAt γ W A) ∧ ∀ᵐ h ∂sphereAt γ W A, sphereArea γ h = A) ∧
      AEMeasurable (sphereAt γ W) (volume.restrict (Ioi 0)) ∧
      sphereField γ W = ((volume.restrict (Ioi 0)).withDensity fun A =>
        (∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ (2 * coneDrift γ W / γ) ∂Anc.maxZeroC γ (coneDrift γ W)) *
          ENNReal.ofReal (2 * coneDrift γ W / γ * A ^ (-(2 * coneDrift γ W / γ) - 1))).bind (sphereAt γ W)) ∧
    ∀ A : ℝ, 0 < A → sphereAt γ W A = (sphereAt γ W 1).map fun h => shift h (γ⁻¹ * Real.log A) := by sorry

/-- **4.C3o, moments of order between `1` and `4/k`** (OPTIONAL; not used after Section 4 for `2 < k < 4`). Text 06-levels 436-483. Suppliers: 3.A7 (optional), 4.L5a (exponential decay for
`c > 0`; triangle inequality in `L^q`), 3.F3. -/
theorem n4_C3o (hγ : γ ∈ Ioo 0 2) {c : ℝ} (hc : 0 < c) {q : ℝ} (hq : 1 < q) (hq' : q < 4 / γ ^ 2) :
    (∃ K : ℝ≥0∞, 0 < K ∧ K < ⊤ ∧ ∀ s : Side, ∫⁻ h, bankTotal γ h s ^ q ∂Anc.maxZero γ c = K) ∧
    (0 < ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c ∧
      ∫⁻ h, (bankTotal γ h .left + bankTotal γ h .right) ^ q ∂Anc.maxZero γ c < ⊤) ∧
    0 < ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ c ∧
      ∫⁻ h, ENNReal.ofReal (sphereArea γ h) ^ q ∂Anc.maxZeroC γ c < ⊤ := by sorry

end MoT.Sk04
