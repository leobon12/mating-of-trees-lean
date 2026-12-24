import MoT.ZipItemsDef

/-!
# Tests for the zipper: the hypotheses can be met, and the formulas agree with one another (everything proved here)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Zip

variable {γ : ℝ}

/-! ## The hypotheses can be met -/

/-- The range of the parameter is not empty, and in it every constant is where the text has it. -/
theorem range_facts : Range (√3) ∧ ∀ γ, Range γ → 4 < ctr γ ∧ ctr γ < 8 ∧ 1 < pIdx γ ∧ pIdx γ < 2 ∧ γ ^ 2 / 2 < topW γ ∧
    0 < γ ^ 2 - 2 ∧ γ ^ 2 - 2 < γ ^ 2 / 2 := by
  refine ⟨⟨Real.sqrt_lt_sqrt (by norm_num) (by norm_num), ?_⟩, fun γ hγ => ?_⟩
  · rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · obtain ⟨-, h1, h2⟩ := sq_range hγ
    exact ⟨(ctr_range hγ).1, (ctr_range hγ).2, (pIdx_eq hγ).2.1, (pIdx_eq hγ).2.2, by unfold topW; linarith, by linarith, by linarith⟩

section Setting
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- In the setting the chord almost surely has a capacity time, so `capOf`, `cutAt`, `IsBubble` speak of the actual chord. -/
theorem Setting.ae_drives (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, Drives (capOf (c ω)) (c ω) := by
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h1 : ∀ᵐ x ∂((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)), ∃ a, Drives a x.2 :=
    Measure.quasiMeasurePreserving_snd.ae (Zip.ae_drives (ctr_range hγ).1)
  filter_upwards [HasLawOn.ae H.law h1] with ω hω using capOf_spec hω

end Setting

/-! ## Consistency of the formulas -/

/-- **(slidepass) on the negative side is the passage rule of the added forest.** For a right-continuous path `X^-` with left limits and
a jump `v`, and `0 < z < l`: with `Y_s = X^-_{(-s)-}` the time `sup {s < -v : Y_s < Y_{-v} + z}` of (slidepass) is minus the time
`τ_v(z)` at which the contour of the forest is at height `z` of the circle of `v`. This fixes the direction of `z` for `r < 0`. -/
theorem slidepass_below {X : ℝ≥0 → ℝ} (hX : IsCadlag X) {v : ℝ≥0} {z : ℝ} (hz : z < Lev.jump X v)
    (hne : {t | v ≤ t ∧ X t < Function.leftLim X v + z}.Nonempty) {Y : ℝ → ℝ}
    (hY : ∀ s ≤ 0, Y s = Function.leftLim X (-s).toNNReal) :
    sSup {s : ℝ | s < -(v : ℝ) ∧ Y s < Y (-(v : ℝ)) + z} = -(Lev.circleTime X v z : ℝ) := by
  set A := {t : ℝ≥0 | v ≤ t ∧ X t < Function.leftLim X v + z} with hA
  have hYv : Y (-(v : ℝ)) = Function.leftLim X v := by rw [hY _ (by simp), neg_neg, Real.toNNReal_coe]
  have hz' : z < X v - Function.leftLim X v := hz
  have hlt : ∀ t ∈ A, v < t := fun t ht => lt_of_le_of_ne ht.1 fun h => by
    have := ht.2; rw [← h] at this; linarith
  have hlim : ∀ t, Tendsto X (𝓝[<] t) (𝓝 (Function.leftLim X t)) := fun t => by
    obtain ⟨l, hl⟩ := hX.2 t
    exact tendsto_leftLim_of_tendsto ⟨l, hl⟩
  have hbdd : BddBelow A := OrderBot.bddBelow _
  have key : ∀ t ∈ A, ∀ ε : ℝ, 0 < ε → ∃ s : ℝ, (s < -(v : ℝ) ∧ Y s < Y (-(v : ℝ)) + z) ∧ -(t : ℝ) - ε ≤ s := fun t ht ε hε => by
    obtain ⟨m', hm1, hm2⟩ := exists_between ht.2
    have h2 : ∀ᶠ s in 𝓝[>] t, X s < m' := (hX.1 t).eventually (gt_mem_nhds hm1)
    obtain ⟨δ, hδ, h3⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h2
    have hεn : 0 < ε.toNNReal := Real.toNNReal_pos.2 hε
    obtain ⟨s, hs1, hs2⟩ := exists_between (lt_min hδ (lt_add_of_pos_right t hεn))
    have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨t, hs1⟩
    have h4 : Function.leftLim X s ≤ m' := le_of_tendsto (hlim s) (Filter.mem_of_superset (Ioo_mem_nhdsLT hs1)
      fun w hw => le_of_lt (show X w < m' from h3 ⟨hw.1, hw.2.trans (hs2.trans_le (min_le_left _ _))⟩))
    have h5 : (s : ℝ) < t + ε := by
      have := NNReal.coe_lt_coe.2 (hs2.trans_le (min_le_right _ _))
      rwa [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at this
    refine ⟨-(s : ℝ), ⟨neg_lt_neg (NNReal.coe_lt_coe.2 (ht.1.trans_lt hs1)), ?_⟩, by linarith⟩
    rw [hYv, hY _ (by simp), neg_neg, Real.toNNReal_coe]
    exact h4.trans_lt hm2
  have hne' : {s : ℝ | s < -(v : ℝ) ∧ Y s < Y (-(v : ℝ)) + z}.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    obtain ⟨s, hs, -⟩ := key t ht 1 one_pos
    exact ⟨s, hs⟩
  refine IsLUB.csSup_eq ⟨fun s hs => ?_, fun b hb => ?_⟩ hne'
  · -- an element of the set gives earlier elements of `A`
    have hs0 : s < 0 := hs.1.trans_le (by simp)
    set t : ℝ≥0 := (-s).toNNReal with ht
    have htr : (t : ℝ) = -s := Real.coe_toNNReal _ (by linarith)
    have hvt : v < t := by rw [← NNReal.coe_lt_coe, htr]; linarith [hs.1]
    have h1 : Function.leftLim X t < Function.leftLim X v + z := by rw [← hYv, ← hY s hs0.le]; exact hs.2
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨v, hvt⟩
    obtain ⟨w, hw, hw2⟩ := (((hlim t).eventually (gt_mem_nhds h1)).and (Ioo_mem_nhdsLT hvt)).exists
    have h2 : Lev.circleTime X v z ≤ w := csInf_le hbdd ⟨hw2.1.le, hw⟩
    have h3 : (Lev.circleTime X v z : ℝ) ≤ t := NNReal.coe_le_coe.2 (h2.trans hw2.2.le)
    linarith
  · -- each element of `A` is a limit of elements of the set
    have h1 : ∀ t ∈ A, -(t : ℝ) ≤ b := fun t ht => by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨s, hs, h2⟩ := key t ht ε hε
      linarith [hb hs]
    have h5 : (Lev.circleTime X v z : ℝ) = sInf ((fun t : ℝ≥0 => (t : ℝ)) '' A) := by
      unfold Lev.circleTime; rw [NNReal.coe_sInf]
    rw [h5]
    have : -b ≤ sInf ((fun t : ℝ≥0 => (t : ℝ)) '' A) := by
      refine le_csInf (hne.image _) ?_
      rintro _ ⟨t, ht, rfl⟩
      linarith [h1 t ht]
    linarith

end MoT.Zip
