import MoT.Pf.S19_N7d

/-!
# 19.N19.7: Theorem 19.3

The statement is that of `MoT.Sfc.thm19_3`. It rests on the open statements which the parts of this proof import.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc MoT.Pf.S19_N7o MoT.Pf.S19_N6
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N7

theorem thm19_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ σ r : ℝ, 0 < σ ∧ r ∈ Ioo (-1 : ℝ) 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        BrownianPair σ r (fun t x => Z x t) P ∧ (∀ᵐ x ∂P, IsPair γ (h x) (η x) (Z x)) ∧
          (∀ t, ∀ᵐ x ∂P, ∀ i, coord i (Z x t) = increment γ (h x) (η x) i 0 t) ∧
          ∀ (a : ℝ) (e : Side), ∃ g : Chain (DBead γ 1) → ℝ → ℝ × ℝ, Measurable g ∧
            ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
              ∀ u, 0 ≤ u → g (beads γ r) u = Z x (a + e.sign * u) - Z x a := by
  by_cases hE : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ
  swap
  · refine ⟨1, 0, one_pos, ⟨by norm_num, one_pos⟩, ?_⟩
    intro Ω _ P h ξ hC
    exact absurd ⟨Ω, ‹_›, P, h, ξ, hC⟩ hE
  -- the constants, from the product setting
  obtain ⟨Ω₀, m₀, P₀, h₀, ξ₀, hC₀⟩ := hE
  have C0 := coupled_canon hC₀
  have := C0.prob
  obtain ⟨Y0, v, v₂, c, -, hv, hv₂, hc, hnn, Ycont, Yzero, Ymeas, Yver, -, Yind0, -, Ylaw, -⟩ :=
    n19_6 (P0 γ) (Dx γ Prod.fst Prod.snd) (statIncr hγ C0)
  obtain rfl : v₂ = v := by rw [hv₂, hv]; exact (var_eq hγ C0).symm
  have nondeg : ∀ a b : ℝ, (a, b) ≠ (0, 0) → 0 < a ^ 2 * v₂ + 2 * a * b * c + b ^ 2 * v₂ := by
    intro a b hab
    refine lt_of_le_of_ne (hnn a b) fun h0 => ?_
    have hab' : a ≠ 0 ∨ b ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hab (by rw [hcon.1, hcon.2])
    have hzero : ∀ t, ∀ᵐ x ∂P0 γ, a * (Y0 t x).1 + b * (Y0 t x).2 = 0 := by
      intro t
      have key : ∀ s t', s ≤ t' → ∀ᵐ x ∂P0 γ, a * (Y0 t' x - Y0 s x).1 + b * (Y0 t' x - Y0 s x).2 = 0 := by
        intro s t' hst
        have hl := Ylaw s t' hst a b
        rw [← h0, mul_zero, Real.toNNReal_zero, gaussianReal_zero_var] at hl
        have hm : AEMeasurable (fun x => a * (Y0 t' x - Y0 s x).1 + b * (Y0 t' x - Y0 s x).2) (P0 γ) :=
          ((((Ymeas t').sub (Ymeas s)).fst).const_mul a).add ((((Ymeas t').sub (Ymeas s)).snd).const_mul b)
        have h1 : ∀ᵐ y ∂(P0 γ).map (fun x => a * (Y0 t' x - Y0 s x).1 + b * (Y0 t' x - Y0 s x).2), y = 0 := by
          rw [hl, ae_dirac_eq]
          exact rfl
        exact ae_of_ae_map hm h1
      rcases le_total 0 t with ht | ht
      · filter_upwards [key 0 t ht] with x hx
        simpa [Yzero x] using hx
      · filter_upwards [key t 0 ht] with x hx
        simp only [Yzero x, zero_sub, Prod.fst_neg, Prod.snd_neg] at hx
        linarith
    refine degenerate_false hγ hab' C0 ?_
    have hrat : ∀ᵐ x ∂P0 γ, ∀ q : ℚ, a * (Y0 q x).1 + b * (Y0 q x).2 = 0 := ae_all_iff.2 fun q => hzero q
    filter_upwards [hrat, ae_ae_eq hγ C0 Y0 Ycont Ymeas Yver] with x hx hY
    have hall : (fun t => a * (Y0 t x).1 + b * (Y0 t x).2) = fun _ => (0 : ℝ) :=
      Rat.denseRange_cast.equalizer
        ((continuous_const.mul (Ycont x).fst).add (continuous_const.mul (Ycont x).snd)) continuous_const
        (funext hx)
    filter_upwards [hY] with u hu
    have := congrFun hall u
    rw [hu] at this
    exact this
  obtain ⟨hσ, hr, -⟩ := brownianPair_of_cov (P0 γ) Y0 v₂ c Ymeas (Eventually.of_forall Yzero)
    (Eventually.of_forall Ycont) Yind0 Ylaw nondeg
  refine ⟨√v₂, c / v₂, hσ, hr, ?_⟩
  intro Ω _ P h ξ hC
  simp only
  have := hC.prob
  obtain ⟨Y, w₁, w₂, c', -, hw₁, hw₂, hc', -, Ycont', Yzero', Ymeas', Yver', Yinc, Yind, -, Ylaw', -⟩ :=
    n19_6 P (Dx γ h ξ) (statIncr hγ hC)
  have hid : IdentDistrib (Dx γ h ξ 0 1) (Dx γ Prod.fst Prod.snd 0 1) P (P0 γ) :=
    identDistrib_Dx hγ hC C0 zero_le_one rfl
  have e1 : w₁ = v₂ := by
    rw [hw₁, hv]
    exact (hid.comp (measurable_fst.pow_const 2)).integral_eq
  have e2 : w₂ = v₂ := by
    rw [hw₂, hv₂]
    exact (hid.comp (measurable_snd.pow_const 2)).integral_eq
  have e3 : c' = c := by
    rw [hc', hc]
    exact (hid.comp (measurable_fst.mul measurable_snd)).integral_eq
  rw [e1, e2, e3] at Ylaw'
  have hBP := (brownianPair_of_cov P Y v₂ c Ymeas' (Eventually.of_forall Yzero') (Eventually.of_forall Ycont')
    Yind Ylaw' nondeg).2.2
  have hZ : ∀ᵐ x ∂P, IsPair γ (h x) (quantumCurve γ (h x) (ξ x)) (fun t => Y t x) ∧
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) = fun t => Y t x := by
    filter_upwards [ae_ae_eq hγ hC Y Ycont' Ymeas' Yver'] with x hx
    have hp := isPair_of_version γ (h x) (quantumCurve γ (h x) (ξ x)) (fun t => Y t x) (Ycont' x) hx
    exact ⟨hp, lengthPair_eq hp⟩
  have hZt : ∀ t, Y t =ᵐ[P] fun x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t := fun t =>
    hZ.mono fun x hx => (congrFun hx.2 t).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact
      { prob := hBP.prob
        meas := fun t => (hBP.meas t).congr (hZt t)
        zero := by filter_upwards [hBP.zero, hZt 0] with x h1 h2 using h2.symm.trans h1
        cont := hZ.mono fun x hx => by rw [hx.2]; exact Ycont' x
        indep := fun n t ht => (hBP.indep n t ht).congr fun i => by
          filter_upwards [hZt (t i.succ), hZt (t i.castSucc)] with x h1 h2
          rw [h1, h2]
        law := fun s t hst a b => by
          rw [← hBP.law s t hst a b]
          refine Measure.map_congr ?_
          filter_upwards [hZt s, hZt t] with x h1 h2
          rw [h1, h2] }
  · exact hZ.mono fun x hx => by rw [hx.2]; exact hx.1
  · intro t
    filter_upwards [hZt t, Yver' t] with x h1 h2 i
    rw [← h1, h2]
    cases i <;> rfl
  · intro a e
    have hq : ∀ n k : ℕ, (0 : ℝ) ≤ k / (n + 1) := fun n k => by positivity
    choose G hGm hG using fun n k : ℕ => exists_reads hγ e _ (hq n k)
    refine ⟨fun B u => limUnder atTop fun n : ℕ => G n ⌈u * (n + 1)⌉₊ B, ?_, ?_⟩
    · refine measurable_pi_iff.2 fun u => ?_
      exact (StronglyMeasurable.limUnder fun n => (hGm n _).stronglyMeasurable).measurable
    have hread : ∀ᵐ x ∂P, ∀ n k : ℕ, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r →
        ∀ i, coord i (G n k (beads γ r))
          = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i a (a + e.sign * (k / (n + 1))) :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => hG n k P h ξ hC a
    have hinc : ∀ᵐ x ∂P, ∀ n k : ℕ, Dx γ h ξ a (a + e.sign * (k / (n + 1))) x
        = Y (a + e.sign * (k / (n + 1))) x - Y a x :=
      ae_all_iff.2 fun n => ae_all_iff.2 fun k => Yinc _ _
    filter_upwards [hread, hinc, hZ] with x h1 h2 h3 r hr' u hu
    rw [h3.2]
    have hk : Tendsto (fun n : ℕ => (⌈u * ((n : ℝ) + 1)⌉₊ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 u) :=
      (tendsto_nat_ceil_mul_div_atTop hu).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
    have hlim : Tendsto (fun n : ℕ => Y (a + e.sign * ((⌈u * ((n : ℝ) + 1)⌉₊ : ℝ) / ((n : ℝ) + 1))) x - Y a x) atTop
        (𝓝 (Y (a + e.sign * u) x - Y a x)) :=
      (((Ycont' x).tendsto _).comp (tendsto_const_nhds.add (tendsto_const_nhds.mul hk))).sub_const _
    refine (hlim.congr fun n => ?_).limUnder_eq
    rw [← h2]
    refine coord_ext fun i => ?_
    rw [h1 n _ r hr' i]
    cases i <;> rfl

end MoT.Pf.S19_N7
