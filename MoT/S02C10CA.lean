import MoT.Sk02xDef
import MoT.S32L5M

/-!
# 2.C10c, part A: the intensity of the points ((label, jump), mark), and the jump at a label chosen by the point measure

`mk3 (v,q) = ((v, J(q)), q)`. `intensity`: if `n` has the polar form `IsShape`, then the image of `dv n(dq)` under `mk3` is
`M(d(v,w)) shapeLaw μ w (dq)`, with `M = dv × (law of J under n)`. `sel u b μ`: the coordinate `b` of the point of `μ` with label `u μ`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.S02C9 MoT.Pf.S02_C0 MoT.Pf.S27_F1 MoT.Sk02x
open scoped NNReal ENNReal

namespace MoT.S02C10C

/-- The point ((label, jump), mark) of a marked label. -/
def mk3 (x : ℝ≥0 × Mk) : (ℝ≥0 × (ℝ × ℝ)) × Mk := ((x.1, endp x.2), x.2)

lemma measurable_mk3 : Measurable mk3 :=
  (measurable_fst.prodMk (measurable_endp.comp measurable_snd)).prodMk measurable_snd

lemma measurable_axPt (b : Bool) : Measurable (axPt b) := by
  cases b
  · exact measurable_const.prodMk measurable_id
  · exact measurable_id.prodMk measurable_const

lemma embedding_axPt (b : Bool) : MeasurableEmbedding (axPt b) := by
  refine (measurable_axPt b).measurableEmbedding fun x y h => ?_
  cases b
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst h

lemma endp_scale {c : ℝ≥0} (hc : 0 < c) (q : Mk) : endp (scaleMark c q) = (c : ℝ) • endp q := by
  rw [scaleMark_eq]
  have h : c ^ 2 * q.2 / c ^ 2 = q.2 := mul_div_cancel_left₀ _ (pow_pos hc 2).ne'
  show (c : ℝ) • q.1 (c ^ 2 * q.2 / c ^ 2) = _
  rw [h]; rfl

variable {ρ c : ℝ} {n : Measure Mk} {μ : Bool → Measure Mk}

/-- Under the law at the point `l e_b` the end point is `l e_b`. -/
lemma endp_shape (hμ : IsShape ρ c n μ) (b : Bool) {l : ℝ} (hl : 0 < l) : ∀ᵐ q ∂shapeLaw μ (axPt b l), endp q = axPt b l := by
  rw [shapeLaw_axPt μ b hl]
  refine (ae_map_iff (measurable_scaleMark _).aemeasurable (measurable_endp (measurableSet_singleton (axPt b l)))).2 ?_
  filter_upwards [hμ.endpt b] with q hq
  change endp _ = _
  rw [endp_scale (Real.toNNReal_pos.2 hl), hq, Real.coe_toNNReal l hl.le]
  cases b <;> simp [axPt]

/-- The law of the jump under `n`. -/
lemma law_J (hμ : IsShape ρ c n μ) : n.map endp = (PiSt c (expo ρ)).map (axPt true) + (PiSt c (expo ρ)).map (axPt false) := by
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  rw [lintegral_map hg measurable_endp, hμ.decomp (fun q => g (endp q)) (hg.comp measurable_endp), lintegral_add_measure,
    lintegral_map hg (measurable_axPt _), lintegral_map hg (measurable_axPt _), Fintype.sum_bool]
  have h : ∀ b, ∫⁻ l in Ioi (0 : ℝ), ENNReal.ofReal (c * cStable (expo ρ) * l ^ (-1 - expo ρ)) * ∫⁻ q, g (endp q) ∂shapeLaw μ (axPt b l) =
      ∫⁻ l, g (axPt b l) ∂PiSt c (expo ρ) := fun b => by
    rw [PiSt, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (g := fun l => g (axPt b l)) (hg.comp (measurable_axPt b))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    have := isProbabilityMeasure_shapeLaw μ hμ.prob (axPt b l)
    dsimp only [Pi.mul_apply, Function.comp]
    rw [lintegral_congr_ae ((endp_shape hμ b hl).mono fun q hq => congrArg g hq), lintegral_const, measure_univ, mul_one]
  rw [h, h]

lemma sigmaFinite_J (hμ : IsShape ρ c n μ) : SigmaFinite (n.map endp) := by
  have h : ∀ b, SigmaFinite ((PiSt c (expo ρ)).map (axPt b)) := fun b => (embedding_axPt b).sigmaFinite_map
  have := h true
  have := h false
  rw [law_J hμ]
  infer_instance

/-- The kernel: at the point (label, `w`) the law `shapeLaw μ w`. -/
def ker (hμ : IsShape ρ c n μ) : Kernel (ℝ≥0 × (ℝ × ℝ)) Mk where
  toFun x := shapeLaw μ x.2
  measurable' := by
    have := hμ.prob
    exact (measurable_shapeLaw μ).comp measurable_snd

lemma ker_apply (hμ : IsShape ρ c n μ) (x : ℝ≥0 × (ℝ × ℝ)) : ker hμ x = shapeLaw μ x.2 := rfl

instance (hμ : IsShape ρ c n μ) : IsMarkovKernel (ker hμ) := ⟨fun x => isProbabilityMeasure_shapeLaw μ hμ.prob x.2⟩

/-- **The intensity of the points ((label, jump), mark).** -/
theorem intensity [SigmaFinite n] (hμ : IsShape ρ c n μ) : (leb.prod n).map mk3 = (leb.prod (n.map endp)) ⊗ₘ ker hμ := by
  have := sigmaFinite_J hμ
  refine Measure.ext_of_lintegral _ fun f hf => ?_
  have hG : Measurable fun x : ℝ≥0 × (ℝ × ℝ) => ∫⁻ q, f (x, q) ∂ker hμ x := hf.lintegral_kernel_prod_right'
  rw [lintegral_map hf measurable_mk3, Measure.lintegral_compProd hf, lintegral_prod (fun x => f (mk3 x)) (hf.comp measurable_mk3).aemeasurable,
    lintegral_prod _ hG.aemeasurable]
  refine lintegral_congr fun v => ?_
  have hg : Measurable fun w : ℝ × ℝ => ∫⁻ q, f ((v, w), q) ∂ker hμ (v, w) := hG.comp measurable_prodMk_left
  have hf1 : Measurable fun q : Mk => f (mk3 (v, q)) := (hf.comp measurable_mk3).comp measurable_prodMk_left
  rw [lintegral_map hg measurable_endp, hμ.decomp _ hf1, 
    hμ.decomp (fun a => ∫⁻ q, f ((v, endp a), q) ∂ker hμ (v, endp a)) (hg.comp measurable_endp)]
  refine Finset.sum_congr rfl fun b _ => setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
  have := isProbabilityMeasure_shapeLaw μ hμ.prob (axPt b l)
  congr 1
  rw [lintegral_congr_ae ((endp_shape hμ b hl).mono fun q hq =>
      congrArg (fun w => ∫⁻ q, f ((v, w), q) ∂ker hμ (v, w)) hq), lintegral_const, measure_univ, mul_one]
  exact lintegral_congr_ae ((endp_shape hμ b hl).mono fun q hq => congrArg (fun w => f ((v, w), q)) hq)

/-! ## The jump at a chosen label -/

/-- Points with label at most `k` and coordinate `b` larger than `1/(k+1)`. -/
def blk (b : Bool) (k : ℕ) : Set (ℝ≥0 × (ℝ × ℝ)) := {x | x.1 ≤ k ∧ ((1 / (k + 1) : ℝ≥0) : ℝ) < cr b x.2}

lemma measurableSet_blk (b : Bool) (k : ℕ) : MeasurableSet (blk b k) :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const ((cr b).measurable.comp measurable_snd))

/-- Coordinate `b` of the points of `m` with label `u m`. -/
def selF (u : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0) (b : Bool) (x : ℝ≥0 × (ℝ × ℝ)) (m : Measure (ℝ≥0 × (ℝ × ℝ))) : ℝ≥0∞ :=
  {y : (ℝ≥0 × (ℝ × ℝ)) × Measure (ℝ≥0 × (ℝ × ℝ)) | y.1.1 = u y.2}.indicator (fun y => ENNReal.ofReal (cr b y.1.2)) (x, m)

lemma measurable_selF {u : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0} (hu : Measurable u) (b : Bool) : Measurable (Function.uncurry (selF u b)) :=
  (ENNReal.measurable_ofReal.comp ((cr b).measurable.comp (measurable_snd.comp measurable_fst))).indicator
    (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (hu.comp measurable_snd))

/-- The coordinate `b` of the point of `m` with label `u m`. -/
def sel (u : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0) (b : Bool) (m : Measure (ℝ≥0 × (ℝ × ℝ))) : ℝ :=
  (⨆ k : ℕ, m (blk b k) * ∫⁻ x, selF u b x m ∂POIA.nrm (blk b k) (measurableSet_blk b k) m).toReal

lemma measurable_sel {u : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0} (hu : Measurable u) (b : Bool) : Measurable (sel u b) :=
  (Measurable.iSup fun k => POIA.measurable_nrm (measurableSet_blk b k) (measurable_selF hu b)).ennreal_toReal

lemma sel_eq {u : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0} (hu : Measurable u) (b : Bool) {J : Set ℝ≥0} {j : ℝ≥0 → ℝ × ℝ}
    (hfin : ∀ k, markMeasure J j (blk b k) ≠ ⊤) (hJ : u (markMeasure J j) ∈ J) (h0 : 0 ≤ cr b (j (u (markMeasure J j)))) :
    sel u b (markMeasure J j) = cr b (j (u (markMeasure J j))) := by
  set m := markMeasure J j with hm
  set v := u m with hv
  have h1 : ∀ k, m (blk b k) * ∫⁻ x, selF u b x m ∂POIA.nrm (blk b k) (measurableSet_blk b k) m =
      (blk b k).indicator (fun x => ENNReal.ofReal (cr b x.2)) (v, j v) := fun k => by
    have hF : Measurable fun x => selF u b x m := (measurable_selF hu b).comp measurable_prodMk_right
    rw [POIA.lintegral_nrm _ (hfin k), ← lintegral_indicator (measurableSet_blk b k), hm,
      S32L5.lintegral_markMeasure _ _ (hF.indicator (measurableSet_blk b k)), tsum_eq_single (⟨v, hJ⟩ : J)]
    · by_cases hx : (v, j v) ∈ blk b k
      · rw [indicator_of_mem hx, indicator_of_mem hx]
        exact indicator_of_mem (s := {y : (ℝ≥0 × (ℝ × ℝ)) × Measure (ℝ≥0 × (ℝ × ℝ)) | y.1.1 = u y.2}) (a := ((v, j v), m)) rfl _
      · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    · intro w hw
      refine indicator_apply_eq_zero.2 fun _ => ?_
      exact indicator_of_notMem (s := {y : (ℝ≥0 × (ℝ × ℝ)) × Measure (ℝ≥0 × (ℝ × ℝ)) | y.1.1 = u y.2}) (a := ((↑w, j w), m))
        (fun hx => hw (Subtype.ext hx)) _
  have h2 : (⨆ k : ℕ, (blk b k).indicator (fun x : ℝ≥0 × (ℝ × ℝ) => ENNReal.ofReal (cr b x.2)) (v, j v)) =
      ENNReal.ofReal (cr b (j v)) := by
    refine le_antisymm (iSup_le fun k => indicator_le_self _ _ _) ?_
    rcases h0.eq_or_lt with h | h
    · rw [← h]; simp
    · obtain ⟨k1, hk1⟩ := exists_nat_ge v
      obtain ⟨k2, hk2⟩ := exists_nat_one_div_lt h
      have hx : (v, j v) ∈ blk b (max k1 k2) := by
        refine ⟨hk1.trans (Nat.cast_le.2 (le_max_left _ _)), lt_of_le_of_lt ?_ hk2⟩
        push_cast
        have : (k2 : ℝ) ≤ max (k1 : ℝ) k2 := le_max_right _ _
        gcongr
      exact le_iSup_of_le (max k1 k2) (by rw [indicator_of_mem hx])
  rw [sel, iSup_congr h1, h2, ENNReal.toReal_ofReal h0]

end MoT.S02C10C
