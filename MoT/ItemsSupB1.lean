import MoT.ItemsB

/-!
# Supplements to the list of Section 1 (`Items.lean`): 1.13 and 1.15

* `item_1_13_words`: Proposition 1.13 with the paper's own definition of a stable process, and with all constants chosen before the
  probability space. `item_1_13_brownian_words`: the same for any planar Brownian motion with this correlation.
* `item_1_15_unique`: the pair of forested lines in Theorem 1.15 is the only one.

The words are those of the table in `Items.lean`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

open MoT.Sfc MoT.Full MoT.For

/-! ## One constant for all probability spaces -/

namespace Sup

/-- The constant of a positive stable process is read from its law at time one. -/
theorem speed_eq {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'} {p c c' : ℝ} {X : ℝ≥0 → Ω → ℝ}
    {X' : ℝ≥0 → Ω' → ℝ} (h : Lev.IsPosStable p c X P) (h' : Lev.IsPosStable p c' X' Q) {f : Ω → Ω'} (hf : Measurable f) (hl : P.map f = Q)
    (e : ∀ᵐ ω ∂P, X 1 ω = X' 1 (f ω)) : c = c' := by
  have h1 := h.laplace 1 1 zero_le_one
  have h2 := h'.laplace 1 1 zero_le_one
  have h3 : AEStronglyMeasurable (fun y => Real.exp (-1 * X' 1 y)) (P.map f) := by
    rw [hl]; exact (((h'.meas 1).const_mul (-1)).exp).aestronglyMeasurable
  rw [← hl, integral_map hf.aemeasurable h3, ← integral_congr_ae (e.mono fun ω k => by show Real.exp (-1 * X 1 ω) = _; rw [k])] at h2
  have := Real.exp_injective (h1.symm.trans h2)
  simpa using this

/-- **1.13 for a Brownian motion, with one constant `c` for all probability spaces.** The local time is a function of the path (`GapClock`), and two such
Brownian motions have the same law on the space of paths. -/
theorem brownian_constant {K σ : ℝ} (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℝ × ℝ),
      Lev.IsPlanarBM σ (-Real.cos (4 * π / K)) Z P →
      ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, Lev.IsClock (Lev.ancFree (Lev.path Z ω)) (Lev.path ℓ ω)) ∧
        (∀ᵐ ω ∂P, Lev.GapClock (K / 8) (Lev.ancFree (Lev.path Z ω)) (Lev.path ℓ ω)) ∧
        ∀ a : ℝ≥0, 0 < a → Lev.IsPosStablePair (K / 4) (c / a) (fun s ω => Z (Lev.invR (fun u => a * ℓ u ω) s) ω) P := by
  by_cases hex : ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀) (Z₀ : ℝ≥0 → Ω₀ → ℝ × ℝ),
      Lev.IsPlanarBM σ (-Real.cos (4 * π / K)) Z₀ P₀
  swap
  · exact ⟨1, one_pos, fun {Ω _} P _ Z hZ => absurd ⟨Ω, _, P, ‹_›, Z, hZ⟩ hex⟩
  obtain ⟨Ω₀, _, P₀, _, Z₁, hB₀⟩ := hex
  obtain ⟨Z₀, hm₀, hc₀, -, hae₀⟩ := Pf.S02_C0.exists_cont_version hB₀
  have hZ₀ := Pf.S02_C0.isPlanarBM_congr hB₀ hae₀
  have hYm := Pf.S02_C5.measurable_pathC hc₀ hm₀
  set μ := P₀.map (Pf.S02_C5.pathC Z₀ hc₀) with hμ
  have hprob : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff hYm.aemeasurable).2 inferInstance
  let ev : ℝ≥0 → C(ℝ≥0, ℝ × ℝ) → ℝ × ℝ := fun t y => y t
  have hevm : ∀ t, Measurable (ev t) := fun t => ContinuousMap.measurable_iff_eval.1 measurable_id t
  have hE : Lev.IsPlanarBM σ (-Real.cos (4 * π / K)) ev μ :=
    (S27UB.bm_iff (f := Pf.S02_C5.pathC Z₀ hc₀) ⟨hYm, rfl⟩ hevm fun y => y.continuous).1 hZ₀
  obtain ⟨l, -, -, l3, c, hc, l4⟩ := Full.item1_13 hK hσ hE
  refine ⟨c, hc, fun {Ω _} P _ Z hZ => ?_⟩
  obtain ⟨ℓ, k1, k2, k3, c', -, k4⟩ := Full.item1_13 hK hσ hZ
  refine ⟨ℓ, k1, k2, k3, ?_⟩
  obtain ⟨Z', hm', hc', -, hae'⟩ := Pf.S02_C0.exists_cont_version hZ
  have hY'm := Pf.S02_C5.measurable_pathC hc' hm'
  have hlaw : P.map (Pf.S02_C5.pathC Z' hc') = μ := S27UB.path_law (Pf.S02_C0.isPlanarBM_congr hZ hae') hZ₀ hm' hm₀ hc' hc₀
  have key : c' = c := by
    have := speed_eq (k4 1 one_pos).fst (l4 1 one_pos).fst hY'm hlaw ?_
    · simpa using this
    filter_upwards [ae_of_ae_map hY'm.aemeasurable (hlaw.symm ▸ l3), hae', k3] with ω a1 a2 a3
    have e : Lev.path ev (Pf.S02_C5.pathC Z' hc' ω) = Lev.path Z ω := funext a2
    rw [e] at a1
    have e2 : Lev.path l (Pf.S02_C5.pathC Z' hc' ω) = Lev.path ℓ ω := S31B1.gapClock_unique a1 a3
    have e3 : (fun u => 1 * ℓ u ω) = fun u => 1 * l u (Pf.S02_C5.pathC Z' hc' ω) := funext fun u => congrArg (1 * ·) (congrFun e2 u).symm
    show (Z (Lev.invR (fun u => 1 * ℓ u ω) 1) ω).1 = (Lev.path ev (Pf.S02_C5.pathC Z' hc' ω) (Lev.invR (fun u => 1 * l u _) 1)).1
    rw [e, e3]; rfl
  exact fun a ha => key ▸ k4 a ha

/-- A process with `E e^{-λ X_t} = e^{c t λ^p}` in the words of the paper: Lévy, scaling, jumps of one sign, not zero. -/
theorem stable_words {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p c : ℝ} {X : ℝ≥0 → Ω → ℝ} (hp : 1 < p ∧ p < 2)
    (hc : 0 < c) (h : Lev.IsPosStable p c X P) : Lev.IsLevy X P ∧
      (∀ t : ℝ≥0, 0 < t → IdentDistrib (fun ω => (t : ℝ) ^ (-1 / p) * X t ω) (X 1) P P) ∧
      (∀ᵐ ω ∂P, ∀ t, 0 ≤ Lev.jump (Lev.path X ω) t) ∧ ¬ ∀ᵐ ω ∂P, X 1 ω = 0 :=
  have k := SGAP.isAsymStable_of_isPosStable hp hc h
  ⟨k.toIsLevy, k.scale, k.jumps, k.nontriv⟩

/-- The pair of forests is unique for every random chain with the law of the wedge of 1.15, with curves from the opening to the closing point. -/
theorem unique_crit {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → RawChain (Dec hWin 1)) (hm : HasLawOn P (fun ω => beads γ (m ω)) ((Sk28.critOut γ).map (beads γ))) :
    ∀ᵐ ω ∂P, ∃! F, IsWelded γ (m ω) F := by
  have h0 := Sk28.gt_of_range hγ
  have h1 : ∀ᵐ r ∂Sk28.critOut γ, ∃! F, IsWelded γ r F := by
    refine (Zip.HasLawOn.ae (Sk28.critOut_eq hγ) (MoT.Sk27.join27_3 γ hγ).1).mono fun r h => ?_
    rwa [Sk28.outwards_outwards] at h
  refine MoT.S16RA.every_presentation h0 (S28C4.midW_pos h0) _ P m hm (fun r => ∃! F, IsWelded γ r F) ?_
  filter_upwards [h1, MoT.S16RB.weld_presentation γ hγ] with r ⟨F, a, b⟩ hJ r' hr'
  exact ⟨F, (hJ r' hr' F).2 a, fun G hG => b G ((hJ r' hr' G).1 hG)⟩

end Sup

/-! ## Proposition 1.13 -/

/-- **Proposition 1.13 in the words of the paper, for a Brownian motion** (page 30: "The processes `L_{t(s)}` and `R_{t(s)}` parameterized by time
`s` are independent totally asymmetric `κ'/4`-stable processes"). Let `4 < K < 8` and `σ > 0`. There is one constant `c > 0`, which depends on `K` and
`σ` only, such that for every planar Brownian motion `Z = (L, R)` on `[0,∞)` with variance `σ²` and the covariance of (1.8) for `κ' = K`, on any
probability space, there is a local time `ℓ` of the set of the ancestor free times with, for every multiple `a ℓ`, `a > 0`, and
`t(s) = inf {u : a ℓ_u > s}`:
1. each of the two processes `X_s = L_{t(s)}` and `X_s = R_{t(s)}` is a Lévy process, `t^{-4/K} X_t` has the law of `X_1` for all `t > 0`, almost surely
   all of its jumps are upwards, and it is not zero. This is the definition of a totally asymmetric `K/4`-stable process on page 30;
2. the two processes are independent;
3. they have the same law, with `E e^{-λ X_s} = e^{(c/a) s λ^{K/4}}`.

*In addition to `item_1_13_brownian`:* the definition of a stable process is written out, and `c` stands before the probability space. -/
theorem item_1_13_brownian_words {K σ : ℝ} (hK : 4 < K ∧ K < 8) (hσ : 0 < σ) : ∃ c : ℝ, 0 < c ∧
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (Z : ℝ≥0 → Ω → ℝ × ℝ),
      Lev.IsPlanarBM σ (-Real.cos (4 * π / K)) Z P →
      ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ ω ∂P, Lev.IsClock (Lev.ancFree (Lev.path Z ω)) (Lev.path ℓ ω)) ∧
        (∀ᵐ ω ∂P, Lev.GapClock (K / 8) (Lev.ancFree (Lev.path Z ω)) (Lev.path ℓ ω)) ∧
        ∀ a : ℝ≥0, 0 < a →
          let X : Side → ℝ≥0 → Ω → ℝ := fun i s ω => coord i (Z (sInf {u | s < a * ℓ u ω}) ω)
          (∀ i, Lev.IsLevy (X i) P ∧ (∀ t : ℝ≥0, 0 < t → IdentDistrib (fun ω => (t : ℝ) ^ (-1 / (K / 4)) * X i t ω) (X i 1) P P) ∧
            (∀ᵐ ω ∂P, ∀ t, 0 ≤ Lev.jump (Lev.path (X i) ω) t) ∧ ¬ ∀ᵐ ω ∂P, X i 1 ω = 0) ∧
          IndepFun (Lev.path (X .left)) (Lev.path (X .right)) P ∧
          ∀ i (s : ℝ≥0) (l : ℝ), 0 ≤ l → ∫ ω, Real.exp (-l * X i s ω) ∂P = Real.exp (c / a * s * l ^ (K / 4)) := by
  obtain ⟨c, hc, H⟩ := Sup.brownian_constant hK hσ
  refine ⟨c, hc, fun P _ Z hZ => ?_⟩
  obtain ⟨ℓ, h1, h2, h3, h4⟩ := H P Z hZ
  have hp : 1 < K / 4 ∧ K / 4 < 2 := ⟨by linarith [hK.1], by linarith [hK.2]⟩
  refine ⟨ℓ, h1, h2, h3, fun a ha => ?_⟩
  have k := h4 a ha
  have hca : 0 < c / a := div_pos hc ha
  refine ⟨fun i => ?_, k.indep, fun i s l hl => ?_⟩
  · cases i
    exacts [Sup.stable_words hp hca k.fst, Sup.stable_words hp hca k.snd]
  · cases i
    exacts [k.fst.laplace s l hl, k.snd.laplace s l hl]

/-- **Proposition 1.13 in the words of the paper** (page 30). Let `√2 < γ < 2` and let `(L, R)` be the pair of boundary lengths of Theorem 1.9. "The
processes `L_{t(s)}` and `R_{t(s)}` parameterized by time `s` are independent totally asymmetric `κ'/4`-stable processes."

*In Lean:* there are constants `v > 0` and `c > 0` which depend on `γ` only, such that for every probability space and every embedding of the cone, with
`Z_t = (L, R)(v t)`:
1. `v` is the speed of Theorem 1.9: `Z` is the two-sided planar Brownian motion with `var = |t|` and `cov = -cos(4π/κ') |t|`.
2. There is a local time `ℓ` of the set of the ancestor free times of `Z` (`IsClock`, `GapClock`, as in `item_1_13`), such that for every multiple
   `a ℓ`, `a > 0`, and `t(s) = inf {u : a ℓ_u > s}`:
   (a) each of `X_s = L_{t(s)}` and `X_s = R_{t(s)}` is a Lévy process, `t^{-1/α} X_t` has the law of `X_1` for all `t > 0`, `α = κ'/4`, almost surely all
   of its jumps are upwards, and it is not zero (the definition of a totally asymmetric `α`-stable process on page 30);
   (b) the two processes are independent;
   (c) they have the same law, with `E e^{-λ X_s} = e^{(c/a) s λ^{κ'/4}}`.

*In addition to `item_1_13`:* the definition of a stable process is written out, `c` stands before the probability space, and `v` is the speed of
Theorem 1.9. -/
theorem item_1_13_words (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) :
    ∃ v > 0, ∃ c : ℝ, 0 < c ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
      let LR := fun (t : ℝ) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (v * t)
      let Z := fun (t : ℝ≥0) x => LR t x
      BrownianPair 1 (-Real.cos (4 * π / kappa' γ)) LR P ∧
      ∃ ℓ : ℝ≥0 → Ω → ℝ≥0, (∀ t, AEMeasurable (ℓ t) P) ∧ (∀ᵐ x ∂P, Lev.IsClock (Lev.ancFree (Lev.path Z x)) (Lev.path ℓ x)) ∧
        (∀ᵐ x ∂P, Lev.GapClock (kappa' γ / 8) (Lev.ancFree (Lev.path Z x)) (Lev.path ℓ x)) ∧
        ∀ a : ℝ≥0, 0 < a →
          let X : Side → ℝ≥0 → Ω → ℝ := fun i s x => coord i (Z (sInf {u | s < a * ℓ u x}) x)
          (∀ i, Lev.IsLevy (X i) P ∧ (∀ t : ℝ≥0, 0 < t → IdentDistrib (fun x => (t : ℝ) ^ (-1 / (kappa' γ / 4)) * X i t x) (X i 1) P P) ∧
            (∀ᵐ x ∂P, ∀ t, 0 ≤ Lev.jump (Lev.path (X i) x) t) ∧ ¬ ∀ᵐ x ∂P, X i 1 x = 0) ∧
          IndepFun (Lev.path (X .left)) (Lev.path (X .right)) P ∧
          ∀ i (s : ℝ≥0) (l : ℝ), 0 ≤ l → ∫ x, Real.exp (-l * X i s x) ∂P = Real.exp (c / a * s * l ^ (kappa' γ / 4)) := by
  obtain ⟨v, hv, B⟩ := Full.item1_10_any γ ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨c, hc, H⟩ := item_1_13_brownian_words (kappa'_range hγ) one_pos
  refine ⟨v, hv, c, hc, fun P h ξ hC => ?_⟩
  have := hC.prob
  have hb := (B P h ξ hC).1
  exact ⟨hb, H P _ (S31B1.planar_of_pair hb (by rw [abs_neg]; exact Real.abs_cos_le_one _))⟩

/-! ## Theorem 1.15 -/

/-- **Theorem 1.15, "`η'` divides `𝒲` into two independent forested lines"** (page 32): the two forested lines are the only ones. In the setting of
`item_1_15` (any embedding of the wedge of weight `2 - γ²/2` with its curves), almost surely there is exactly one pair of forested lines whose gluing at
equal natural times is the wedge with the reversed curves, and it is the pair `forestsOf`, which `item_1_15` uses.

*In addition to `item_1_15`:* there `forestsOf` is only some such pair. -/
theorem item_1_15_unique (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → RawChain (Dec hWin 1)) (hm : HasLawOn P (fun ω => beads γ (m ω)) ((critWedge γ).map (beads γ))) :
    ∀ᵐ ω ∂P, ∀ F : (s : Side) → Forest γ s, IsWelded γ (outwards (m ω)) F ↔ F = forestsOf γ (outwards (m ω)) := by
  have ht := Sk28.measurable_chainMap (Sk28.measurable_turn γ)
  have h2 : HasLawOn P (fun ω => beads γ (outwards (m ω))) ((Sk28.critOut γ).map (beads γ)) := by
    have e : ((critWedge γ).map (beads γ)).map (Sk28.chainMap (Sk28.turn γ)) = (Sk28.critOut γ).map (beads γ) := by
      rw [← (Sk28.critOut_eq hγ).2, Measure.map_map ht (measurable_beads γ 1),
        Measure.map_map (ht.comp (measurable_beads γ 1)) Sk28.measurable_outwards]
      congr 1; funext r
      show Sk28.chainMap (Sk28.turn γ) (beads γ (outwards r)) = beads γ r
      rw [Sk28.chainMap_turn, Sk28.outwards_outwards]
    have := Zip.HasLawOn.trans' hm ⟨ht.aemeasurable, e⟩
    simpa only [Sk28.chainMap_turn] using this
  filter_upwards [Sup.unique_crit hγ P (fun ω => outwards (m ω)) h2] with ω ⟨F, a, b⟩ G
  have e : forestsOf γ (outwards (m ω)) = F := forestsOf_eq a b
  rw [e]
  exact ⟨fun h => b G h, fun h => h ▸ a⟩

end MoT.Items
