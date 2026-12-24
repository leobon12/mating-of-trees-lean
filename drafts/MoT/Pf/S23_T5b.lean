/- The normalized curve is a Borel function of the records: two samples with the same records have
the same pair, hence the same equal times, so they differ by an affine map of the plane and have the
same normalized curve. Independent conditional copies of the sample given the records then give the
Borel function. -/
import MoT.Pf.S23_T3
import MoT.Pf.S23_T4
import MoT.Pf.S23_T5a

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open MoT.Sec23 MoT.Anc

namespace MoT.Pf.S23_T5b

/-- On a standard Borel sample space, if two good samples with the same value of `R` have the same
value of `N`, and almost every sample is good, then `N` is almost surely a Borel function of `R`. -/
theorem exists_measurable_of_determined {Ω β γ : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    [MeasurableSpace β] [MeasurableSpace γ] [StandardBorelSpace γ] [Nonempty γ]
    (P : Measure Ω) [IsProbabilityMeasure P] (R : Ω → β) (hR : Measurable R)
    (N : Ω → γ) (hN : Measurable N) (hdiag : MeasurableSet {p : β × Ω | R p.2 = p.1})
    (G : Ω → Prop) (hG : ∀ᵐ ω ∂P, G ω)
    (hdet : ∀ ω ω', G ω → G ω' → R ω = R ω' → N ω = N ω') :
    ∃ Φ : β → γ, Measurable Φ ∧ ∀ᵐ ω ∂P, Φ (R ω) = N ω := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨S, hSG, hSm, hS⟩ : ∃ S : Set Ω, S ⊆ {ω | G ω} ∧ MeasurableSet S ∧ ∀ᵐ ω ∂P, ω ∈ S := by
    refine ⟨(toMeasurable P {ω | ¬G ω})ᶜ, fun ω hω => ?_, (measurableSet_toMeasurable _ _).compl,
      ?_⟩
    · exact not_not.1 fun h => hω (subset_toMeasurable P _ h)
    · refine measure_eq_zero_iff_ae_notMem.1 ?_
      rw [measure_toMeasurable]
      exact ae_iff.1 hG
  set κ := condDistrib id R P with hκ
  have hdis : (P.map R) ⊗ₘ κ = P.map (fun ω => (R ω, ω)) :=
    compProd_map_condDistrib hR.aemeasurable aemeasurable_id
  have hpair : Measurable fun ω => (R ω, ω) := hR.prodMk measurable_id
  have h1 : ∀ᵐ r ∂P.map R, ∀ᵐ ω ∂κ r, R ω = r ∧ ω ∈ S := by
    refine Measure.ae_ae_of_ae_compProd (p := fun p : β × Ω => R p.2 = p.1 ∧ p.2 ∈ S) ?_
    rw [hdis]
    refine (ae_map_iff hpair.aemeasurable (hdiag.inter (hSm.preimage measurable_snd))).2 ?_
    filter_upwards [hS] with ω hω
    exact ⟨rfl, hω⟩
  obtain ⟨g, hg⟩ := exists_measurableEmbedding_real γ
  have hf : Measurable fun ω => Real.arctan (g (N ω)) :=
    Real.continuous_arctan.measurable.comp (hg.measurable.comp hN)
  set Φ : β → γ := fun r => hg.invFun (Real.tan (∫ ω, Real.arctan (g (N ω)) ∂κ r)) with hΦ
  have hΦm : Measurable Φ := by
    have hi : Measurable fun r => ∫ ω, Real.arctan (g (N ω)) ∂κ r :=
      (hf.stronglyMeasurable.integral_kernel (κ := κ)).measurable
    have ht : Measurable Real.tan := by
      have : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
      rw [this]
      exact Real.measurable_sin.div Real.measurable_cos
    exact hg.measurable_invFun.comp (ht.comp hi)
  refine ⟨Φ, hΦm, ?_⟩
  have h2 : ∀ᵐ r ∂P.map R, ∀ᵐ ω ∂κ r, Φ r = N ω := by
    filter_upwards [h1] with r hr
    obtain ⟨ω₀, h₀⟩ := hr.exists
    have hc : ∀ᵐ ω ∂κ r, N ω = N ω₀ := by
      filter_upwards [hr] with ω hω
      exact hdet ω ω₀ (hSG hω.2) (hSG h₀.2) (hω.1.trans h₀.1.symm)
    have hval : Φ r = N ω₀ := by
      have hint : ∫ ω, Real.arctan (g (N ω)) ∂κ r = Real.arctan (g (N ω₀)) := by
        rw [integral_congr_ae (g := fun _ => Real.arctan (g (N ω₀)))
          (hc.mono fun ω h => by rw [h]), integral_const, probReal_univ, one_smul]
      simp only [hΦ, hint, Real.tan_arctan]
      exact hg.leftInverse_invFun _
    filter_upwards [hc] with ω hω
    rw [hval, hω]
  have h3 : ∀ᵐ p ∂(P.map R) ⊗ₘ κ, Φ p.1 = N p.2 :=
    (Measure.ae_compProd_iff (measurableSet_eq_fun (hΦm.comp measurable_fst)
      (hN.comp measurable_snd))).2 h2
  rw [hdis] at h3
  exact ae_of_ae_map hpair.aemeasurable h3

/-- The increments over the cells and over the exterior intervals, and the value at time zero,
determine the pair. -/
theorem eq_of_incr {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (z z' : C(ℝ, ℝ × ℝ))
    (h0 : z 0 = 0) (h0' : z' 0 = 0)
    (hcell : ∀ i : Fin n, incr (t i.castSucc) (t i.succ) z = incr (t i.castSucc) (t i.succ) z')
    (hpast : ∀ m : ℕ, incr (t 0 - (m + 1)) (t 0) z = incr (t 0 - (m + 1)) (t 0) z')
    (hfut : ∀ m : ℕ, incr (t (Fin.last n)) (t (Fin.last n) + (m + 1)) z =
      incr (t (Fin.last n)) (t (Fin.last n) + (m + 1)) z') : z = z' := by
  set a := t 0 with ha
  set b := t (Fin.last n) with hb
  have hab : a ≤ b := ht.monotone (Fin.zero_le _)
  -- over `J` the increments are the sum of those of the cells
  set τ : ℕ → ℝ := fun i => t ⟨min i n, Nat.lt_succ_of_le (min_le_right _ _)⟩ with hτ
  have hτm : Monotone τ := fun i j hij => ht.monotone (min_le_min_right n hij)
  have hτ0 : τ 0 = a := by
    simp only [hτ, ha]
    exact congrArg t (Fin.ext (Nat.zero_min n))
  have hτn : τ n = b := by
    simp only [hτ, hb]
    exact congrArg t (Fin.ext (min_self n))
  have hJ : incr a b z = incr a b z' := by
    rw [← hτ0, ← hτn, ← MoT.Pf.S23_T3.sum_incr hτm z n, ← MoT.Pf.S23_T3.sum_incr hτm z' n]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have e1 : τ i = t (⟨i, hi⟩ : Fin n).castSucc :=
      congrArg t (Fin.ext (min_eq_left hi.le))
    have e2 : τ (i + 1) = t (⟨i, hi⟩ : Fin n).succ :=
      congrArg t (Fin.ext (min_eq_left (Nat.succ_le_of_lt hi)))
    rw [e1, e2]
    exact hcell _
  have key : ∀ c d : ℝ, incr c d z = incr c d z' → ∀ x, c ≤ x → x ≤ d →
      z x - z c = z' x - z' c := fun c d h x h1 h2 => by
    have := DFunLike.congr_fun h x
    rwa [MoT.Pf.S23_T3.incr_apply, MoT.Pf.S23_T3.incr_apply, min_eq_left h2, max_eq_right h1]
      at this
  have hrel : ∀ x, z x - z a = z' x - z' a := by
    intro x
    rcases le_total x a with h | h
    · obtain ⟨m, hm⟩ := exists_nat_ge (a - x)
      have hx : a - (m + 1) ≤ x := by linarith
      have h1 := key _ _ (hpast m) x hx h
      have h2 := key _ _ (hpast m) a (hx.trans h) le_rfl
      rw [← sub_sub_sub_cancel_right (z x) (z a) (z (a - (m + 1))), h1, h2,
        sub_sub_sub_cancel_right]
    rcases le_total x b with h' | h'
    · exact key _ _ hJ x h h'
    · obtain ⟨m, hm⟩ := exists_nat_ge (x - b)
      have h1 := key _ _ (hfut m) x h' (by linarith)
      have h2 := key _ _ hJ b hab le_rfl
      rw [← sub_add_sub_cancel (z x) (z b) (z a), h1, h2, sub_add_sub_cancel]
  have ha0 : z a = z' a := by
    have := hrel 0
    rwa [h0, h0', zero_sub, zero_sub, neg_inj] at this
  ext1 x
  have := hrel x
  rwa [ha0, sub_left_inj] at this

theorem t23_5b {Ω ι : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Countable ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (q : ι → ℝ) (hq : DenseRange q)
    (e : ℕ → ℝ) (he : DenseRange e) (T : ℝ) (η : Ω → ℝ → ℂ)
    (hm : ∀ s, Measurable fun ω => η ω s) (hc : ∀ ω, Continuous (η ω))
    (Z : Ω → C(ℝ, ℝ × ℝ)) (hZ : Measurable Z) (h0 : ∀ᵐ ω ∂P, Z ω 0 = 0)
    (hp : ∀ᵐ ω ∂P, Tendsto (η ω) (cocompact ℝ) (cocompact ℂ))
    (hs : ∀ᵐ ω ∂P, Function.Surjective (η ω))
    (hsc : ∀ᵐ ω ∂P, ∀ a b, ∀ x ∈ interior (η ω '' Icc a b),
      IsSimplyConnected (connectedComponentIn (interior (η ω '' Icc a b)) x))
    (hn : ∀ᵐ ω ∂P, (η ω '' Icc (-T) T).Nontrivial)
    (Fib : C(ℝ, ℝ × ℝ) → Set (ℝ × ℝ))
    (hF : ∀ᵐ ω ∂P, ∀ s s', η ω s = η ω s' ↔ (s, s') ∈ Fib (Z ω))
    {n : ℕ} (t : Fin (n + 1) → ℝ) (ht : StrictMono t) (_ht0 : t 0 = -T)
    (_ht1 : t (Fin.last n) = T)
    (hrem : ∀ i, ∀ᵐ ω ∂P,
      LocRemHomeo {η ω (t i)}ᶜ (η ω '' Iic (t i) ∩ η ω '' Ici (t i))) :
    ∃ Φ : (Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
          (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
          (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) → C(ℝ, ℂ),
      Measurable Φ ∧ ∀ᵐ ω ∂P,
        ⇑(Φ (fun i => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω),
          fun m => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω),
          fun m => xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω))) =
        normCurve e T (η ω) := by
  set R : Ω → (Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
      (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
      (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) := fun ω =>
    (fun i => xRec q (t i.castSucc) (t i.succ) (η ω) (Z ω),
      fun m => xRec q (t 0 - (m + 1)) (t 0) (η ω) (Z ω),
      fun m => xRec q (t (Fin.last n)) (t (Fin.last n) + (m + 1)) (η ω) (Z ω)) with hRdef
  have hx := MoT.Pf.S23_T3.measurable_xRec q η hm hc Z hZ
  have hR : Measurable R :=
    (measurable_pi_iff.2 fun _ => hx _ _).prodMk
      ((measurable_pi_iff.2 fun _ => hx _ _).prodMk (measurable_pi_iff.2 fun _ => hx _ _))
  have hcont : ∀ ω, Continuous (normCurve e T (η ω)) := fun ω =>
    ((hc ω).sub continuous_const).div_const _
  set N : Ω → C(ℝ, ℂ) := fun ω => ⟨normCurve e T (η ω), hcont ω⟩ with hNdef
  have hN : Measurable N :=
    MoT.Pf.S23_T1.measurable_path (fun ω => normCurve e T (η ω))
      (MoT.Pf.S23_T1.t23_1_norm e T η hm hc).2.2 hcont
  have hgood : ∀ᵐ ω ∂P, Z ω 0 = 0 ∧ Tendsto (η ω) (cocompact ℝ) (cocompact ℂ) ∧
      Function.Surjective (η ω) ∧
      (∀ a b, ∀ x ∈ interior (η ω '' Icc a b),
        IsSimplyConnected (connectedComponentIn (interior (η ω '' Icc a b)) x)) ∧
      (η ω '' Icc (-T) T).Nontrivial ∧
      (∀ s s', η ω s = η ω s' ↔ (s, s') ∈ Fib (Z ω)) ∧
      ∀ i, LocRemHomeo {η ω (t i)}ᶜ (η ω '' Iic (t i) ∩ η ω '' Ici (t i)) := by
    filter_upwards [h0, hp, hs, hsc, hn, hF, eventually_all.2 hrem] with ω a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  have : StandardBorelSpace ((ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) := inferInstance
  have : StandardBorelSpace (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) :=
    StandardBorelSpace.pi_countable
  have : StandardBorelSpace (Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) :=
    StandardBorelSpace.pi_countable
  have hdiag : MeasurableSet {p : ((Fin n → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
      (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ)) ×
      (ℕ → (ι × ι × ι → OnePoint ℂ) × C(ℝ, ℝ × ℝ))) × Ω | R p.2 = p.1} :=
    measurableSet_eq_fun (hR.comp measurable_snd) measurable_fst
  obtain ⟨Φ, hΦ, hae⟩ := exists_measurable_of_determined P R hR N hN hdiag _ hgood (by
      rintro ω ω' ⟨z0, pr, su, sc, nt, fib, rem⟩ ⟨z0', pr', su', -, -, fib', -⟩ hRR
      simp only [hRdef, Prod.mk.injEq] at hRR
      obtain ⟨hcell, hpast, hfut⟩ := hRR
      have hZZ : Z ω = Z ω' :=
        eq_of_incr t ht _ _ z0 z0' (fun i => congrArg Prod.snd (congrFun hcell i))
          (fun m => congrArg Prod.snd (congrFun hpast m))
          (fun m => congrArg Prod.snd (congrFun hfut m))
      obtain ⟨c, d, hc0, haff⟩ := MoT.Pf.S23_T4.t23_4_affine q hq (η ω) (η ω') (hc ω) (hc ω')
        pr pr' su su' (fun s s' => by rw [fib, fib', hZZ]) sc t ht rem
        (funext fun m => congrArg Prod.fst (congrFun hpast m))
        (funext fun m => congrArg Prod.fst (congrFun hfut m))
        (fun i => congrArg Prod.fst (congrFun hcell i))
      set U : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ c hc0).trans (Homeomorph.addRight d) with hU
      have hUd : Differentiable ℂ U :=
        (differentiable_id.const_mul c).add_const d
      exact DFunLike.coe_injective (MoT.Pf.S23_T5a.t23_5a_none e he T (η ω) (η ω') (hc ω) su nt U
        (fun s => (haff s).symm) hUd))
  refine ⟨Φ, hΦ, ?_⟩
  filter_upwards [hae] with ω hω
  exact congrArg DFunLike.coe hω

end MoT.Pf.S23_T5b
