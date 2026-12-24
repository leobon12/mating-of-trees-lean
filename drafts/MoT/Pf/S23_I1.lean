/- 23.I1: for a fixed time `c`, records of intervals before `c` are independent of records of
intervals after `c`.

The inputs are hypotheses: the two halves at `c` are independent (`h191`), each half determines the
increments of the pair (`h193`), and each half determines the records of the intervals it contains
(`hread`). Here they are put together.

Named need, not part of this node: versions of the quantum curve and of the pair which are
measurable at each time and continuous for every `ω` (`i23_1_versions`), as `t23_3_indep` and
`t23_3_cond` ask for them. -/
import MoT.SfcCone
import MoT.Sec23Records

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set IGBlueprint MoT MoT.Sec23 MoT.Sfc

/-- A continuous path is a Borel function of its values at the rational times. -/
theorem MoT.Sec23.exists_of_rat :
    ∃ L : (ℚ → ℝ × ℝ) → C(ℝ, ℝ × ℝ), Measurable L ∧ ∀ z : C(ℝ, ℝ × ℝ), L (fun s => z s) = z := by
  have hm : Measurable fun (z : C(ℝ, ℝ × ℝ)) (s : ℚ) => z s :=
    Measurable.of_eval fun s => (continuous_eval_const (s : ℝ)).measurable
  have hi : Function.Injective fun (z : C(ℝ, ℝ × ℝ)) (s : ℚ) => z s := fun z w h =>
    DFunLike.coe_injective <| Rat.denseRange_cast.equalizer z.continuous w.continuous h
  obtain ⟨L, hL, hLz⟩ := (hm.measurableEmbedding hi).exists_measurable_extend
    (g := id) measurable_id fun _ => ⟨0⟩
  exact ⟨L, hL, fun z => congrFun hLz z⟩

variable {Ω ι : Type} [MeasurableSpace Ω]

/-- The record of an interval, with the increments, is a Borel function of the beads of a half that
contains it. -/
private theorem xRec_read (q : ι → ℝ) (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour)
    (h193 : ∀ (a : ℝ) (e : Side), ∃ g : Chain (DBead γ 1) → ℝ → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r → ∀ u, 0 ≤ u →
        g (beads γ r) u = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (a + e.sign * u) -
          lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) a)
    (hread : ∀ (a b c : ℝ) (e : Side), a < b → e.select (b ≤ c) (c ≤ a) →
      ∃ g : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ), Measurable g ∧
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
          g (beads γ r) = intervalRec q a b (quantumCurve γ (h x) (ξ x)).η)
    (η : Ω → ℝ → ℂ) (hη : ∀ᵐ x ∂P, η x = (quantumCurve γ (h x) (ξ x)).η)
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (Z x))
    (a b c : ℝ) (e : Side) (hab : a < b) (he : e.select (b ≤ c) (c ≤ a)) :
    ∃ F : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ), Measurable F ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
        F (beads γ r) = xRec q a b (η x) (Z x) := by
  obtain ⟨g, hg, hgx⟩ := hread a b c e hab he
  obtain ⟨w, hw, hwx⟩ := h193 c e
  obtain ⟨L, hL, hLz⟩ := exists_of_rat
  -- the outward time of the half at which the curve is at the time `t`
  let u : ℝ → ℝ := fun t => e.sign * (t - c)
  have hu : ∀ t ∈ Icc a b, 0 ≤ u t ∧ c + e.sign * u t = t := by
    intro t ht
    cases e <;> simp only [u, Side.sign, Side.select, reduceCtorEq, ite_eq_left, ite_eq_right,
      not_false_eq_true] at he ⊢
    · exact ⟨by linarith [ht.2], by ring⟩
    · exact ⟨by linarith [ht.1], by ring⟩
  refine ⟨fun y => (g y, L fun s : ℚ => w y (u (max a (min (s : ℝ) b))) - w y (u a)),
    hg.prodMk (hL.comp (Measurable.of_eval fun s =>
      ((measurable_pi_apply _).comp hw).sub ((measurable_pi_apply _).comp hw))), ?_⟩
  filter_upwards [hgx, hwx, hη, hZ] with x hgx hwx hη hZ r hr
  refine Prod.ext ?_ ?_
  · rw [hgx r hr, ← hη]
    rfl
  · have hv : ∀ t ∈ Icc a b, w (beads γ r) (u t) = Z x t - Z x c := by
      intro t ht
      rw [hwx r hr _ (hu t ht).1, (hu t ht).2, lengthPair_eq hZ]
    refine Eq.trans (congrArg L (funext fun s => ?_)) (hLz (incr a b (Z x)))
    rw [hv _ ⟨le_max_left _ _, max_le hab.le (min_le_right _ _)⟩, hv a (left_mem_Icc.2 hab.le),
      sub_sub_sub_cancel_right]
    rfl

theorem i23_1 [Countable ι] (q : ι → ℝ) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ)
    (h191 : ∀ c : ℝ, ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ))
    (h193 : ∀ (a : ℝ) (e : Side), ∃ g : Chain (DBead γ 1) → ℝ → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r → ∀ u, 0 ≤ u →
        g (beads γ r) u = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (a + e.sign * u) -
          lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) a)
    (hread : ∀ (a b c : ℝ) (e : Side), a < b → e.select (b ≤ c) (c ≤ a) →
      ∃ g : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ), Measurable g ∧
        ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
          g (beads γ r) = intervalRec q a b (quantumCurve γ (h x) (ξ x)).η)
    (η : Ω → ℝ → ℂ) (hη : ∀ᵐ x ∂P, η x = (quantumCurve γ (h x) (ξ x)).η)
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (Z x))
    (c : ℝ) (A B : ℕ → ℝ × ℝ) (hA : ∀ m, (A m).1 < (A m).2 ∧ (A m).2 ≤ c)
    (hB : ∀ m, c ≤ (B m).1 ∧ (B m).1 < (B m).2) :
    IndepFun (fun x m => xRec q (A m).1 (A m).2 (η x) (Z x))
      (fun x m => xRec q (B m).1 (B m).2 (η x) (Z x)) P := by
  have := hC.prob
  obtain ⟨r, hrm, hrh, hmap⟩ := h191 c
  have hY : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e =>
    (measurable_beads γ 1).comp_aemeasurable (hrm e)
  -- the two halves are independent
  have : IsFiniteMeasure (halfLaw γ) := by unfold halfLaw; infer_instance
  have hone : halfLaw γ univ = 1 := by
    have h2 := congrArg (fun μ => μ univ) hmap
    rw [Measure.map_apply_of_aemeasurable ((hY .left).prodMk (hY .right)) .univ, preimage_univ,
      measure_univ, ← univ_prod_univ, Measure.prod_prod, ← pow_two] at h2
    exact ENNReal.pow_right_strictMono two_ne_zero |>.injective (h2.symm.trans (one_pow 2).symm)
  have : IsProbabilityMeasure (halfLaw γ) := ⟨hone⟩
  have hind : IndepFun (fun x => beads γ (r .left x)) (fun x => beads γ (r .right x)) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hY .left) (hY .right)]
    have hl : P.map (fun x => beads γ (r .left x)) = halfLaw γ := by
      have := congrArg Measure.fst hmap
      rwa [Measure.fst_map_prodMk₀ (hY .left) (hY .right), Measure.fst_prod] at this
    have hr : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
      have := congrArg Measure.snd hmap
      rwa [Measure.snd_map_prodMk₀ (hY .left) (hY .right), Measure.snd_prod] at this
    rw [hl, hr, hmap]
  have hF := fun m => xRec_read q γ P h ξ h193 hread η hη Z hZ (A m).1 (A m).2 c .left (hA m).1
    (by simpa [Side.select] using (hA m).2)
  have hG := fun m => xRec_read q γ P h ξ h193 hread η hη Z hZ (B m).1 (B m).2 c .right (hB m).2
    (by simpa [Side.select] using (hB m).1)
  choose F hFm hFx using hF
  choose G hGm hGx using hG
  refine (hind.comp (Measurable.of_eval hFm) (Measurable.of_eval hGm)).congr ?_ ?_
  · filter_upwards [hrh, ae_all_iff.2 hFx] with x hx hf
    exact funext fun m => hf m _ (hx .left)
  · filter_upwards [hrh, ae_all_iff.2 hGx] with x hx hg
    exact funext fun m => hg m _ (hx .right)
