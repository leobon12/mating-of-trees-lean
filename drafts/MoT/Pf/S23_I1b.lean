/- A Borel function of a decorated field which does not change under dilations is a Borel function of
the bead (23.I1). The invariant points need not form a Borel set; instead the values are averaged
over longer and longer ranges of the logarithm of the dilation. -/
import MoT.SfcCone
import MoT.Sec23Records
import MoT.SrfGroup
import IGBlueprint.Lib.ExtWangWuLevelEqui

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint MoT MoT.Sec23 MoT.Sfc
open scoped ENNReal

namespace MoT.Sec23

private theorem conf_exp (t : ℝ) : Conf (mulChart (Real.exp t : ℂ)) hWin hWin :=
  conf_mul_half (Real.exp_pos t)

private theorem cexp_ne (t : ℝ) : (Real.exp t : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'

private theorem mulDec_exp_exp (γ : ℝ) (s t : ℝ) (p : Dec hWin 1) :
    mulDec γ (Real.exp t : ℂ) (mulDec γ (Real.exp s : ℂ) p)
      = mulDec γ (Real.exp (s + t) : ℂ) p := by
  rw [mulDec_mul γ (cexp_ne s) (cexp_ne t) (conf_exp s) (conf_exp t), Real.exp_add,
    Complex.ofReal_mul]

attribute [local irreducible] chg pullAdd corr Curve.map in
/-- The dilation by `e^t` is Borel in `t` and the decorated field together. -/
private theorem measurable_mulDec_exp (γ : ℝ) :
    Measurable fun p : ℝ × Dec hWin 1 => mulDec γ (Real.exp p.1 : ℂ) p.2 := by
  have hcorr : ∀ t : ℝ, corr γ (mulChart (Real.exp t : ℂ)) = fun _ => Q γ * t := by
    intro t
    funext z
    have hd : deriv (mulChart (Real.exp t : ℂ)) z = (Real.exp t : ℂ) := by
      unfold mulChart
      rw [deriv_const_mul_field, deriv_id'', mul_one]
    rw [corr, hd, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos t).le, Real.log_exp]
  have hfld : Measurable fun p : ℝ × Fld hWin =>
      chg γ hWin (mulChart (Real.exp p.1 : ℂ)) p.2 := by
    unfold chg
    refine Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := ℝ) (U := hWin) (V := hWin)
      (F := fun t => mulChart (Real.exp t : ℂ)) (G := fun t z => z / (Real.exp t : ℂ))
      (b := fun t => corr γ (mulChart (Real.exp t : ℂ)))
      (fun t => (conf_exp t).diff) (fun t => (conf_exp t).inj) (fun t => (conf_exp t).maps)
      (fun t => (conf_exp t).corr_cont γ) (fun t z _ => mul_div_cancel_left₀ z (cexp_ne t))
      ?_ (fun z => by fun_prop) ?_
    · intro z
      have hmem : ∀ t : ℝ, z ∈ mulChart (Real.exp t : ℂ) '' points hWin ↔ 0 < z.im := by
        intro t
        constructor
        · rintro ⟨y, hy, rfl⟩
          exact (conf_exp t).maps hy
        · intro hz
          refine ⟨z / (Real.exp t : ℂ), ?_, mul_div_cancel₀ z (cexp_ne t)⟩
          show 0 < (z / (Real.exp t : ℂ)).im
          rw [Complex.div_ofReal_im]
          exact div_pos hz (Real.exp_pos t)
      simp only [hmem]
      exact MeasurableSet.const _
    · simp only [hcorr]
      exact measurable_const.mul measurable_fst
  have hmap : ∀ t : ℝ, atInfinity (mulChart (Real.exp t : ℂ)⁻¹) = dilation (Real.exp (-t)) := by
    intro t
    rw [Real.exp_neg, ← Complex.ofReal_inv]
    rfl
  refine Measurable.prodMk ?_ (Measurable.of_eval fun i => ?_)
  · exact hfld.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  · have hc : Measurable fun p : ℝ × Dec hWin 1 => (p.1, p.2.2 i) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd))
    have h := Measurable.comp (g := fun q : ℝ × Curve => q.2.map (dilation (Real.exp (-q.1))))
      Lib.ExtWangWuLevel.measurable_map_dilation_exp hc
    simp only [hmap]
    exact h

/-- Averages of a bounded function over `(-N, N]` and over its translate differ by `O(1/N)`. -/
private theorem lintegral_shift_le {φ : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : ∀ t, φ t ≤ C) (s N : ℝ) :
    ∫⁻ t in Ioc (-N) N, φ (s + t) ≤
      (∫⁻ t in Ioc (-N) N, φ t) + C * ENNReal.ofReal (2 * |s|) := by
  have h1 : ∫⁻ t in Ioc (-N) N, φ (s + t) = ∫⁻ u in Ioc (s + -N) (s + N), φ u := by
    have h := (measurePreserving_add_left (volume : Measure ℝ) s).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.addLeft s).measurableEmbedding φ (Ioc (s + -N) (s + N))
    rwa [preimage_const_add_Ioc, add_sub_cancel_left, add_sub_cancel_left] at h
  have hsub : Ioc (s + -N) (s + N) ⊆ Ioc (-N) N ∪ (Ioc (-N - |s|) (-N) ∪ Ioc N (N + |s|)) := by
    intro u hu
    have hs1 := le_abs_self s
    have hs2 := neg_abs_le s
    rcases le_or_gt u (-N) with h | h
    · exact Or.inr (Or.inl ⟨by linarith [hu.1], h⟩)
    rcases le_or_gt u N with h' | h'
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr (Or.inr ⟨h', by linarith [hu.2]⟩)
  have hsmall : ∀ a b : ℝ, b - a = |s| → ∫⁻ u in Ioc a b, φ u ≤ C * ENNReal.ofReal |s| := by
    intro a b hab
    refine (lintegral_mono hC).trans_eq ?_
    rw [setLIntegral_const, Real.volume_Ioc, hab]
  rw [h1]
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ?_)
  refine add_le_add le_rfl ((lintegral_union_le _ _ _).trans ?_)
  rw [two_mul, ENNReal.ofReal_add (abs_nonneg s) (abs_nonneg s), mul_add]
  exact add_le_add (hsmall _ _ (by ring)) (hsmall _ _ (by ring))

end MoT.Sec23

open MoT.Sec23

attribute [local irreducible] mulDec in
theorem i23_1_descend (γ : ℝ) {X : Type} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
    (F : Dec hWin 1 → X) (hF : Measurable F) :
    ∃ g : DBead γ 1 → X, Measurable g ∧
      ∀ p, (∀ a : ℝ, 0 < a → F (mulDec γ (a : ℂ) p) = F p) → g (DBead.mk γ p) = F p := by
  -- a bounded embedding of the values in the line
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real X
  have he : MeasurableEmbedding fun x => Real.arctan (f x) :=
    (Real.continuous_arctan.measurableEmbedding Real.arctan_injective).comp hf
  set e : X → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.arctan (f x) + Real.pi / 2) with hedef
  have hepos : ∀ x, 0 ≤ Real.arctan (f x) + Real.pi / 2 := fun x => by
    have := Real.neg_pi_div_two_lt_arctan (f x)
    linarith
  set C : ℝ≥0∞ := ENNReal.ofReal Real.pi with hCdef
  have heC : ∀ x, e x ≤ C := fun x => by
    refine ENNReal.ofReal_le_ofReal ?_
    have := Real.arctan_lt_pi_div_two (f x)
    linarith
  have hem : Measurable e := (he.measurable.add_const _).ennreal_ofReal
  -- the averages
  set φ : Dec hWin 1 → ℝ → ℝ≥0∞ := fun p t => e (F (mulDec γ (Real.exp t : ℂ) p)) with hφdef
  set N : ℕ → ℝ := fun n => n + 1 with hNdef
  have hN : ∀ n, 0 < N n := fun n => Nat.cast_add_one_pos n
  set A : ℕ → Dec hWin 1 → ℝ≥0∞ := fun n p =>
    (∫⁻ t in Ioc (-N n) (N n), φ p t) / ENNReal.ofReal (2 * N n) with hAdef
  set G0 : Dec hWin 1 → ℝ≥0∞ := fun p => liminf (fun n => A n p) atTop with hG0def
  have hφm : Measurable fun q : Dec hWin 1 × ℝ => φ q.1 q.2 :=
    hem.comp (hF.comp ((measurable_mulDec_exp γ).comp measurable_swap))
  have hG0m : Measurable G0 := by
    refine Measurable.liminf fun n => ?_
    exact (Measurable.lintegral_prod_right'
      (ν := (volume : Measure ℝ).restrict (Ioc (-N n) (N n))) hφm).div_const _
  -- one inequality under a dilation
  have hle : ∀ (s : ℝ) (p : Dec hWin 1), G0 (mulDec γ (Real.exp s : ℂ) p) ≤ G0 p := by
    intro s p
    set d : ℕ → ℝ≥0∞ := fun n => C * ENNReal.ofReal (2 * |s|) / ENNReal.ofReal (2 * N n)
      with hddef
    have hd : Tendsto d atTop (𝓝 0) := by
      have hNt : Tendsto (fun n => ENNReal.ofReal (2 * N n)) atTop (𝓝 ⊤) :=
        ENNReal.tendsto_ofReal_atTop.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
      have h := ENNReal.Tendsto.const_div (a := C * ENNReal.ofReal (2 * |s|)) hNt
        (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
      rwa [ENNReal.div_top] at h
    have hA : ∀ n, A n (mulDec γ (Real.exp s : ℂ) p) ≤ A n p + d n := by
      intro n
      have hshift : ∀ t, φ (mulDec γ (Real.exp s : ℂ) p) t = φ p (s + t) := fun t => by
        simp only [hφdef, mulDec_exp_exp]
      simp only [hAdef, hddef, hshift]
      rw [← ENNReal.add_div]
      exact ENNReal.div_le_div_right
        (lintegral_shift_le (φ := φ p) (fun t => heC _) s (N n)) _
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    have hev : ∀ᶠ n in atTop, A n (mulDec γ (Real.exp s : ℂ) p) ≤ A n p + ε :=
      (hd.eventually_le_const (ENNReal.coe_pos.2 hε)).mono fun n hn =>
        (hA n).trans (add_le_add le_rfl hn)
    refine (liminf_le_liminf hev).trans_eq ?_
    exact liminf_add_const atTop (fun n => A n p) (ε : ℝ≥0∞) (by isBoundedDefault)
      (by isBoundedDefault)
  have hinv : ∀ (s : ℝ) (p : Dec hWin 1), G0 (mulDec γ (Real.exp s : ℂ) p) = G0 p := by
    intro s p
    refine le_antisymm (hle s p) ?_
    have h := hle (-s) (mulDec γ (Real.exp s : ℂ) p)
    rwa [mulDec_exp_exp, add_neg_cancel, Real.exp_zero, Complex.ofReal_one, mulDec_one] at h
  -- back to the values
  set back : ℝ≥0∞ → X := fun r => he.invFun (r.toReal - Real.pi / 2) with hbdef
  have hback : Measurable back :=
    he.measurable_invFun.comp (ENNReal.measurable_toReal.sub_const _)
  have hGinv : ∀ p q, SameDisk γ p q → back (G0 p) = back (G0 q) := by
    rintro p q ⟨a, ha, rfl⟩
    rw [← Real.exp_log ha, hinv]
  refine ⟨Quot.lift (fun p => back (G0 p)) hGinv, fun T hT => hback.comp hG0m hT, fun p hp => ?_⟩
  show back (G0 p) = F p
  have hconst : ∀ t, φ p t = e (F p) := fun t => by
    simp only [hφdef, hp _ (Real.exp_pos t)]
  have hAc : ∀ n, A n p = e (F p) := by
    intro n
    have h2 : ENNReal.ofReal (2 * N n) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (mul_pos two_pos (hN n))).ne'
    simp only [hAdef, hconst]
    rw [setLIntegral_const, Real.volume_Ioc, sub_neg_eq_add, ← two_mul]
    exact ENNReal.mul_div_cancel_right h2 ENNReal.ofReal_ne_top
  have hG : G0 p = e (F p) := by
    simp only [hG0def, hAc]
    exact liminf_const _
  rw [hG, hbdef]
  simp only [hedef, ENNReal.toReal_ofReal (hepos _), add_sub_cancel_right]
  exact he.leftInverse_invFun (F p)
