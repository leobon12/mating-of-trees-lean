import MoT.Pf.S17_N7c
import MoT.SrfOpen
import MoT.SfcOpen
import MoT.Pf.S17_N17_2
import MoT.Pf.S17_main

/-!
# 17.N17.7: a scale invariant property at almost every time holds at every time

`n17_7_meas`, `n17_7_time`, `n17_7_pair`, `n17_7_tuple`.

The proofs are REDUCTIONS to statements which are not yet proved: 17.N17.6 (`MoT.Sfc.thm17_1`), 17.N17.3
(`MoT.Sfc.quantum_clock`), 17.N17.2 (`MoT.Sfc.curveLaw_dilate`), 4.L4 (`MoT.cone_shift`), 3.1 (`MoT.Anc.anc_3_1`) and
`MoT.Anc.anc_3_text_fields`. Through `MoT.Sfc.curveLaw_good` (32.2 of the blueprint) they also rest on two results of the
literature which are assumed there: `IGBlueprint.External.WangWuLevel.two_level_lines` and `IGBlueprint.External.Yu.prop_2_1`.

The point of the two times statement: the probability `f u` of the property at the difference `u` does not change under
`u ↦ e^{γ b} u`, since adding `b` to the field multiplies the clock by `e^{γ b}`, the property is kept and the law of the field
is that of `h` up to a similarity. Since `f = 1` almost everywhere, `f = 1` at every `u ≠ 0`; then stationarity moves the
time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S17_N7

open MoT MoT.Sfc MoT.Anc

/-! ### Functions of the field of the cone which do not see similarities -/

theorem volume_preimage_mul {b : ℂ} (hb : b ≠ 0) (s : Set ℂ) :
    volume (mulChart b ⁻¹' s) = 0 ↔ volume s = 0 := by
  have hd : LinearMap.det (LinearMap.mulLeft ℝ b) = Complex.normSq b := by
    rw [← Algebra.norm_complex_apply, Algebra.norm_apply]
    rfl
  have hd0 : LinearMap.det (LinearMap.mulLeft ℝ b) ≠ 0 := by
    rw [hd]
    exact (Complex.normSq_pos.2 hb).ne'
  have h := Measure.addHaar_preimage_linearMap (volume : Measure ℂ) hd0 s
  change volume (LinearMap.mulLeft ℝ b ⁻¹' s) = 0 ↔ _
  rw [h, mul_eq_zero, ENNReal.ofReal_eq_zero]
  exact or_iff_right (not_le.2 (abs_pos.2 (inv_ne_zero hd0)))

theorem chg_chg (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (g : PlaneField) :
    (chg γ ⊤ (mulChart a) (chg γ ⊤ (mulChart b) g) : PlaneField) = chg γ ⊤ (mulChart (b * a)) g := by
  rw [chg_comp γ (conf_mul_plane hb) (conf_mul_plane ha)]
  congr 1
  funext z
  exact (mul_assoc b a z).symm

theorem measurable_chg_mul (γ : ℝ) :
    Measurable fun p : ℂ × PlaneField => (chg γ ⊤ (mulChart (if p.1 = 0 then 1 else p.1)) p.2 : PlaneField) := by
  set F : ℂ → ℂ → ℂ := fun a z => (if a = 0 then 1 else a) * z with hF
  have hne : ∀ a : ℂ, (if a = 0 then (1 : ℂ) else a) ≠ 0 := fun a => by
    split_ifs with h
    exacts [one_ne_zero, h]
  have hcorr : ∀ a : ℂ, corr γ (F a) = fun _ => Q γ * Real.log ‖if a = 0 then (1 : ℂ) else a‖ := fun a => by
    funext z
    have : deriv (F a) z = if a = 0 then 1 else a := by
      simpa [hF] using ((hasDerivAt_id z).const_mul (if a = 0 then (1 : ℂ) else a)).deriv
    rw [corr, this]
  have hm : Measurable fun a : ℂ => if a = 0 then (1 : ℂ) else a :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_id
  have e : (fun p : ℂ × PlaneField => (chg γ ⊤ (mulChart (if p.1 = 0 then 1 else p.1)) p.2 : PlaneField)) =
      fun p => pullAdd ⊤ (F p.1) (fun _ => Q γ * Real.log ‖if p.1 = 0 then (1 : ℂ) else p.1‖) p.2 := by
    funext p
    rw [chg]
    exact congrArg (fun c => pullAdd ⊤ (F p.1) c p.2) (hcorr p.1)
  rw [e]
  refine Lib.N4_6FieldRandom.measurable_pullAdd_family (Ω := ℂ) (U := ⊤) (V := ⊤) (F := F)
    (G := fun a w => (if a = 0 then 1 else a)⁻¹ * w)
    (b := fun a _ => Q γ * Real.log ‖if a = 0 then (1 : ℂ) else a‖)
    (fun a => (differentiable_id.const_mul _).differentiableOn) (fun a => (mul_right_injective₀ (hne a)).injOn)
    (fun a _ _ => trivial) (fun _ => continuousOn_const)
    (fun a z _ => inv_mul_cancel_left₀ (hne a) z) (fun z => ?_) (fun z => hm.inv.mul measurable_const)
    ((measurable_const.mul (Real.measurable_log.comp hm.norm)).comp measurable_fst)
  have e2 : {a : ℂ | z ∈ F a '' points (⊤ : Window)} = univ :=
    eq_univ_of_forall fun a => ⟨(if a = 0 then 1 else a)⁻¹ * z, trivial, mul_inv_cancel_left₀ (hne a) z⟩
  rw [e2]
  exact MeasurableSet.univ

/-- A function of the field which is almost surely unchanged by every similarity, both at `h` and at `h + b`, has the same law
at `h` and at `h + b`. -/
theorem map_shift_eq {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (b : ℝ) (F : PlaneField → ℝ≥0∞) (hF : Measurable F)
    (h0 : ∀ᵐ g ∂coneField γ (4 - γ ^ 2), ∀ a : ℂ, a ≠ 0 → F (chg γ ⊤ (mulChart a) g) = F g)
    (hb : ∀ᵐ g ∂coneField γ (4 - γ ^ 2),
      ∀ a : ℂ, a ≠ 0 → F (chg γ ⊤ (mulChart a) (shift g b)) = F (shift g b)) :
    (coneField γ (4 - γ ^ 2)).map (fun g => F (shift g b)) = (coneField γ (4 - γ ^ 2)).map F := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set H := coneField γ (4 - γ ^ 2) with hH
  have msh : Measurable fun g : PlaneField => shift g b := Lib.N25_2.measurable_add_fld _
  refine Measure.ext fun T hT => ?_
  rw [Measure.map_apply (f := fun g => F (shift g b)) (hF.comp msh) hT, Measure.map_apply hF hT]
  -- the fields for which `F` takes a value in `T` after many similarities
  set E : PlaneField → Set ℂ := fun g => {a | a ≠ 0 ∧ F (chg γ ⊤ (mulChart a) g) ∈ T} with hE
  set A : Set PlaneField := {g | volume (E g) ≠ 0} with hA
  have mA : MeasurableSet A := by
    set S : Set (PlaneField × ℂ) := {p | p.2 ≠ 0 ∧
      F (chg γ ⊤ (mulChart (if p.2 = 0 then 1 else p.2)) p.1) ∈ T} with hS
    have mS : MeasurableSet S :=
      (measurable_snd (measurableSet_singleton (0 : ℂ))).compl.inter
        ((hF.comp ((measurable_chg_mul γ).comp measurable_swap)) hT)
    have e : A = (fun g => volume (Prod.mk g ⁻¹' S)) ⁻¹' {0}ᶜ := by
      ext g
      have : E g = Prod.mk g ⁻¹' S := by
        ext a
        by_cases ha : a = 0
        · simp [hE, hS, ha]
        · simp [hE, hS, ha]
      simp [hA, this]
    rw [e]
    exact measurable_measure_prodMk_left mS (measurableSet_singleton 0).compl
  have invA : ∀ (c : ℂ), c ≠ 0 → ∀ g, (chg γ ⊤ (mulChart c) g : PlaneField) ∈ A ↔ g ∈ A := by
    intro c hc g
    have e : E (chg γ ⊤ (mulChart c) g) = mulChart c ⁻¹' E g := by
      ext a
      by_cases ha : a = 0
      · simp [hE, ha, mulChart]
      · simp only [hE, mem_setOf_eq, mem_preimage]
        rw [chg_chg γ ha hc]
        simp [mulChart, ha, hc]
    simp only [hA, mem_setOf_eq, e, ne_eq, volume_preimage_mul hc]
  have mem : ∀ g : PlaneField, (∀ a : ℂ, a ≠ 0 → F (chg γ ⊤ (mulChart a) g) = F g) →
      (g ∈ A ↔ F g ∈ T) := by
    intro g hg
    by_cases ht : F g ∈ T
    · have e : E g = ({0} : Set ℂ)ᶜ := by
        ext a
        simp only [hE, mem_setOf_eq, mem_compl_iff, mem_singleton_iff, and_iff_left_iff_imp]
        intro ha
        rwa [hg a ha]
      have : volume (E g) ≠ 0 := by
        rw [e, measure_compl (measurableSet_singleton 0) (by simp), measure_singleton, tsub_zero]
        exact NeZero.ne _
      exact iff_of_true this ht
    · have e : E g = ∅ := by
        refine eq_empty_of_forall_notMem fun a ha => ht ?_
        rw [← hg a ha.1]
        exact ha.2
      have : volume (E g) = 0 := by rw [e, measure_empty]
      exact iff_of_false (fun h => h this) ht
  have e1 : H ((fun g => F (shift g b)) ⁻¹' T) = H ((fun g => shift g b) ⁻¹' A) := by
    refine measure_congr ?_
    filter_upwards [hb] with g hg
    exact propext (mem _ hg).symm
  have e2 : H (F ⁻¹' T) = H A := by
    refine measure_congr ?_
    filter_upwards [h0] with g hg
    exact propext (mem _ hg).symm
  rw [e1, e2]
  -- `A` is an event of the surface
  set φ : DSphere γ 0 → Prop := Quot.lift (fun p : Dec ⊤ 0 => p.1 ∈ A) (by
    rintro p q ⟨c, hc, rfl⟩
    exact propext (invA c hc p.1).symm) with hφ
  have mφ : MeasurableSet {y : DSphere γ 0 | φ y} := by
    change MeasurableSet (Prod.fst ⁻¹' A : Set (Dec ⊤ 0))
    exact measurable_fst mA
  have key : ∀ c : ℝ, H ((fun g => shift g c) ⁻¹' A) = cone γ (4 - γ ^ 2) {y | φ y} := by
    intro c
    have h4 := cone_shift hγ hW c
    rw [← h4.2, Measure.map_apply_of_aemeasurable h4.1 mφ]
    rfl
  have e3 : H A = H ((fun g => shift g 0) ⁻¹' A) := by
    congr 1
    ext g
    simp only [mem_preimage, Lib.N21_2.shift_zero]
  rw [key b, e3, key 0]

/-! ### The probability of the property at a given difference -/

theorem measurable_shift_field (b : ℝ) : Measurable fun g : PlaneField => shift g b :=
  Lib.N25_2.measurable_add_fld _

theorem n17_7_pair {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (G : Set (Dec ⊤ 1 × ℝ)) (hG : MeasurableSet G)
    (hsim : ∀ a : ℂ, a ≠ 0 → ∀ (p : Dec ⊤ 1) (u : ℝ), (p, u) ∈ G ↔ (mulDec γ a p, u) ∈ G) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ b u : ℝ, ∀ᵐ x ∂P, ((dec (h x) (η x), u) ∈ G ↔
        (dec (shift (h x) b) (retime (η x) fun t => Real.exp (-γ * b) * t), Real.exp (γ * b) * u) ∈ G)) →
      (∀ᵐ x ∂P, ∀ᵐ u : ℝ, (dec (h x) (η x), u) ∈ G) →
        ∀ s u : ℝ, u ≠ 0 → ∀ᵐ x ∂P, (rooted γ (h x) (η x) s, u) ∈ G := by
  intro η hconst hfull s u hu
  haveI := hC.prob
  set H := coneField γ (4 - γ ^ 2) with hH
  set L := curveLaw γ with hL
  have hLP : IsProbabilityMeasure L := by
    rw [hL, ← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 hC.prob
  have mh := hC.field.1
  have mξ := hC.curve.1
  have hlaw : P.map (fun x => (h x, ξ x)) = H.prod L := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map mh mξ).1 hC.indep, hC.field.2, hC.curve.2]
  -- the surface as a measurable function of the field and the path
  let Ψ : PlaneField × Contour → Dec ⊤ 1 := fun p => dec p.1 (qc γ p.1 p.2)
  have mΨ : Measurable Ψ :=
    measurable_dec _ _ measurable_fst (fun p => proper_qc _ _ _) fun t ht =>
      measurable_qc_eval hγ _ _ measurable_fst measurable_snd t ht
  have mset : MeasurableSet {q : (PlaneField × ℝ) × Contour | (Ψ (q.1.1, q.2), q.1.2) ∈ G} :=
    ((mΨ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)) hG
  let F : ℝ → PlaneField → ℝ≥0∞ := fun v g => L {c | (Ψ (g, c), v) ∈ G}
  have mF2 : Measurable fun q : PlaneField × ℝ => F q.2 q.1 := measurable_measure_prodMk_left mset
  have mF : ∀ v, Measurable (F v) := fun v => mF2.comp (measurable_id.prodMk measurable_const)
  have mE : ∀ v, MeasurableSet {p : PlaneField × Contour | (Ψ p, v) ∈ G} := fun v =>
    (mΨ.prodMk measurable_const) hG
  let f : ℝ → ℝ≥0∞ := fun v => ∫⁻ g, F v g ∂H
  have hf : ∀ v, P {x | (Ψ (h x, ξ x), v) ∈ G} = f v := fun v => by
    have := Measure.map_apply_of_aemeasurable (mh.prodMk mξ) (mE v)
    rw [hlaw, Measure.prod_apply (mE v)] at this
    exact this.symm
  -- what holds almost surely
  have hmov : ∀ᵐ x ∂P, Moves γ (h x) :=
    ae_of_ae_map mh (by rw [hC.field.2]; exact ae_moves hγ)
  have hgood := ae_good hγ hC
  have hΨ : ∀ᵐ x ∂P, Ψ (h x, ξ x) = dec (h x) (η x) := by
    filter_upwards [hgood] with x hx
    simp only [Ψ, qc_good hx, η]
  -- the regular fields
  have mgood : MeasurableSet {p : PlaneField × Contour | Good γ p.1 p.2} :=
    measurableSet_good hγ _ _ measurable_fst measurable_snd
  have hreg : ∀ᵐ g ∂H, Moves γ g ∧ ∀ᵐ c ∂L, Good γ g c := by
    have h1 : ∀ᵐ p ∂(H.prod L), Good γ p.1 p.2 := by
      rw [← hlaw]
      exact (ae_map_iff (mh.prodMk mξ) mgood).2 hgood
    exact (ae_moves hγ).and (Measure.ae_ae_of_ae_prod h1)
  have inv : ∀ (v : ℝ) (g : PlaneField), Moves γ g → (∀ᵐ c ∂L, Good γ g c) →
      ∀ a : ℂ, a ≠ 0 → F v (chg γ ⊤ (mulChart a) g) = F v g := by
    intro v g hm hg a ha
    have hD := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ a⁻¹ (inv_ne_zero ha)
    set g' : PlaneField := chg γ ⊤ (mulChart a) g with hg'
    have msec : ∀ k : PlaneField, MeasurableSet {c | (Ψ (k, c), v) ∈ G} := fun k =>
      measurable_prodMk_left (x := k) (mE v)
    have e1 : F v g' = L {c | (Ψ (g', clocked volume (dilate a⁻¹ c)), v) ∈ G} := by
      change L {c | (Ψ (g', c), v) ∈ G} = _
      conv_lhs => rw [hL, ← hD.2]
      exact Measure.map_apply_of_aemeasurable hD.1 (msec g')
    rw [e1]
    refine measure_congr ?_
    filter_upwards [hg, curveLaw_good hγ] with c hc hat
    refine propext ?_
    have hd := good_dil hm hc ha
    have e2 : Ψ (g', clocked volume (dilate a⁻¹ c)) = mulDec γ a (Ψ (g, c)) := by
      change dec g' (qc γ g' (clocked volume (dilate a⁻¹ c))) = mulDec γ a (dec g (qc γ g c))
      rw [clocked_dil hat.1 ha, qc_good hd.1, hd.2, qc_good hc]
      refine dec_dil γ g _ ?_ ha
      rw [← qc_good hc]
      exact proper_qc _ _ _
    change (Ψ (g', clocked volume (dilate a⁻¹ c)), v) ∈ G ↔ (Ψ (g, c), v) ∈ G
    rw [e2]
    exact (hsim a ha _ v).symm
  -- adding a constant
  have shiftF : ∀ b v : ℝ, ∫⁻ g, F v (shift g b) ∂H = f v := by
    intro b v
    have h1 : H.map (fun g => F v (shift g b)) = H.map (F v) := by
      refine map_shift_eq hγ b (F v) (mF v) ?_ ?_
      · filter_upwards [hreg] with g hg a ha
        exact inv v g hg.1 hg.2 a ha
      · filter_upwards [hreg] with g hg a ha
        refine inv v _ (hg.1.shift b) ?_ a ha
        filter_upwards [hg.2] with c hc
        exact (good_shift hg.1 hc b).1
    have m2 : Measurable fun g => F v (shift g b) := (mF v).comp (measurable_shift_field b)
    have e1 := lintegral_map (μ := H) measurable_id m2
    have e2 := lintegral_map (μ := H) measurable_id (mF v)
    simp only [id_eq] at e1 e2
    change _ = ∫⁻ g, F v g ∂H
    rw [← e1, ← e2, h1]
  have scale : ∀ b v : ℝ, f v = f (Real.exp (γ * b) * v) := by
    intro b v
    set w : ℝ := Real.exp (γ * b) * v with hw
    rw [← shiftF b w]
    have msh : Measurable fun p : PlaneField × Contour => (shift p.1 b, p.2) :=
      ((measurable_shift_field b).comp measurable_fst).prodMk measurable_snd
    have mE' : MeasurableSet {p : PlaneField × Contour | (Ψ (shift p.1 b, p.2), w) ∈ G} := msh (mE w)
    have e1 : P {x | (Ψ (shift (h x) b, ξ x), w) ∈ G} = ∫⁻ g, F w (shift g b) ∂H := by
      have := Measure.map_apply_of_aemeasurable (mh.prodMk mξ) mE'
      rw [hlaw, Measure.prod_apply mE'] at this
      exact this.symm
    rw [← e1, ← hf v]
    refine measure_congr ?_
    filter_upwards [hconst b v, hgood, hmov, hΨ] with x hx hg hm hp
    refine propext ?_
    have hs := good_shift hm hg b
    have e2 : Ψ (shift (h x) b, ξ x) = dec (shift (h x) b) (retime (η x) fun t => Real.exp (-γ * b) * t) := by
      simp only [Ψ, qc_good hs.1, hs.2, η]
    change (Ψ (h x, ξ x), v) ∈ G ↔ (Ψ (shift (h x) b, ξ x), w) ∈ G
    rw [hp, e2]
    exact hx
  -- the value one
  have hae : ∀ᵐ v : ℝ, f v = 1 := by
    have mP : AEMeasurable (fun x => Ψ (h x, ξ x)) P := mΨ.comp_aemeasurable (mh.prodMk mξ)
    have h1 : ∀ᵐ x ∂P, ∀ᵐ v : ℝ, (mP.mk _ x, v) ∈ G := by
      filter_upwards [hfull, hΨ, mP.ae_eq_mk] with x hx hp hk
      rw [← hk, hp]
      exact hx
    have mk2 : MeasurableSet {q : Ω × ℝ | (mP.mk _ q.1, q.2) ∈ G} :=
      ((mP.measurable_mk.comp measurable_fst).prodMk measurable_snd) hG
    have h2 := (Measure.ae_ae_comm (p := fun x v => (mP.mk _ x, v) ∈ G) mk2).1 h1
    filter_upwards [h2] with v hv
    rw [← hf v]
    have h3 : ∀ᵐ x ∂P, x ∈ {x | (Ψ (h x, ξ x), v) ∈ G} := by
      filter_upwards [hv, mP.ae_eq_mk] with x hx hk
      change (Ψ (h x, ξ x), v) ∈ G
      rw [hk]
      exact hx
    exact (measure_congr (eventuallyEq_univ.2 h3)).trans measure_univ
  have pick : ∀ I : Set ℝ, volume I ≠ 0 → ∃ v ∈ I, f v = 1 := by
    intro I hI
    by_contra hc
    push Not at hc
    exact hI (measure_mono_null hc (ae_iff.1 hae))
  have one : f u = 1 := by
    have go : ∀ v : ℝ, 0 < u / v → f v = 1 → f u = 1 := by
      intro v huv hv
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at huv
      have e : Real.exp (γ * (Real.log (u / v) / γ)) * v = u := by
        rw [mul_div_cancel₀ _ hγ.1.ne', Real.exp_log huv, div_mul_cancel₀ _ hv0]
      have := scale (Real.log (u / v) / γ) v
      rw [e] at this
      rw [← this, hv]
    rcases hu.lt_or_gt with h | h
    · obtain ⟨v, hv, h1⟩ := pick (Iio 0) (by simp)
      exact go v (div_pos_of_neg_of_neg h hv) h1
    · obtain ⟨v, hv, h1⟩ := pick (Ioi 0) (by simp)
      exact go v (div_pos h hv) h1
  have at0 : ∀ᵐ x ∂P, (dec (h x) (η x), u) ∈ G := by
    have mP : AEMeasurable (fun x => Ψ (h x, ξ x)) P := mΨ.comp_aemeasurable (mh.prodMk mξ)
    have h1 : P {x | (mP.mk _ x, u) ∈ G} = 1 := by
      rw [← one, ← hf u]
      refine measure_congr ?_
      filter_upwards [mP.ae_eq_mk] with x hk
      change ((mP.mk _ x, u) ∈ G) = ((Ψ (h x, ξ x), u) ∈ G)
      rw [hk]
    have m1 : MeasurableSet {x | (mP.mk _ x, u) ∈ G} := (mP.measurable_mk.prodMk measurable_const) hG
    have h2 := (mem_ae_iff_prob_eq_one m1).2 h1
    filter_upwards [h2, mP.ae_eq_mk, hΨ] with x hx hk hp
    rw [← hp, hk]
    exact hx
  -- stationarity
  set Fu : Set (DSphere γ 1) := {y | Quot.lift (fun p : Dec ⊤ 1 => (p, u) ∈ G)
    (by
      rintro p q ⟨c, hc, rfl⟩
      exact propext (hsim c hc p u)) y} with hFu
  have mFu : MeasurableSet Fu := by
    change MeasurableSet {p : Dec ⊤ 1 | (p, u) ∈ G}
    exact measurable_prodMk_right hG
  have h17 := MoT.Pf.S17_main.thm17_1 γ hγ P h ξ hC s
  have hX : ∀ᵐ y ∂(P.map fun x => onSphere₁ γ (h x) (η x)), y ∈ Fu :=
    (ae_map_iff h17.1 mFu).2 at0
  rw [show (P.map fun x => onSphere₁ γ (h x) (η x)) =
    P.map fun x => onSphere₁ γ (rerootField γ (h x) (η x) s) (reroot (η x) s) from h17.2.2] at hX
  exact (ae_map_iff h17.2.1 mFu).1 hX

theorem n17_7_tuple {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (G : Set (Dec ⊤ 1 × ℝ)) (hG : MeasurableSet G)
    (hsim : ∀ a : ℂ, a ≠ 0 → ∀ (p : Dec ⊤ 1) (u : ℝ), (p, u) ∈ G ↔ (mulDec γ a p, u) ∈ G) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ b u : ℝ, ∀ᵐ x ∂P, ((dec (h x) (η x), u) ∈ G ↔
        (dec (shift (h x) b) (retime (η x) fun t => Real.exp (-γ * b) * t), Real.exp (γ * b) * u) ∈ G)) →
      (∀ᵐ x ∂P, ∀ᵐ u : ℝ, (dec (h x) (η x), u) ∈ G) →
        ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∀ i j, i ≠ j → (rooted γ (h x) (η x) (s i), s j - s i) ∈ G := by
  intro η hconst hfull
  haveI := hC.prob
  have pair := n17_7_pair γ hγ P h ξ hC G hG hsim hconst hfull
  obtain ⟨V⟩ := exists_version hγ hC
  have key : ∀ i j : Fin n, i ≠ j →
      ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, (rooted γ (h x) (η x) (s i), s j - s i) ∈ G := by
    intro i j hij
    have mset : MeasurableSet {q : Ω × (Fin n → ℝ) | (V.surf (q.1, q.2 i), q.2 j - q.2 i) ∈ G} := by
      have mi : Measurable fun q : Ω × (Fin n → ℝ) => q.2 i := (measurable_pi_apply i).comp measurable_snd
      have mj : Measurable fun q : Ω × (Fin n → ℝ) => q.2 j := (measurable_pi_apply j).comp measurable_snd
      exact ((V.measurable_surf.comp (measurable_fst.prodMk mi)).prodMk (mj.sub mi)) hG
    have hne : ∀ᵐ s : Fin n → ℝ, s j - s i ≠ 0 := by
      set W : Submodule ℝ (Fin n → ℝ) := LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j -
        LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i) with hW
      have hW' : W ≠ ⊤ := by
        intro h
        have : Pi.single j (1 : ℝ) ∈ W := h ▸ Submodule.mem_top
        simp [hW, hij] at this
      have h0 := Measure.addHaar_submodule (volume : Measure (Fin n → ℝ)) W hW'
      refine measure_mono_null (fun s hs => ?_) h0
      simpa [hW] using not_not.1 hs
    have h1 : ∀ᵐ s : Fin n → ℝ, ∀ᵐ x ∂P, (V.surf (x, s i), s j - s i) ∈ G := by
      filter_upwards [hne] with s hs
      filter_upwards [pair (s i) (s j - s i) hs, V.ae_surf] with x hx hv
      rwa [← hv (s i)]
    have h2 := (Measure.ae_ae_comm (p := fun x (s : Fin n → ℝ) => (V.surf (x, s i), s j - s i) ∈ G) mset).2 h1
    filter_upwards [h2, V.ae_surf] with x hx hv
    filter_upwards [hx] with s hs
    change (rooted γ (h x) (quantumCurve γ (h x) (ξ x)) (s i), s j - s i) ∈ G
    rwa [hv (s i)]
  have all : ∀ᵐ x ∂P, ∀ i j : Fin n, i ≠ j → ∀ᵐ s : Fin n → ℝ, (rooted γ (h x) (η x) (s i), s j - s i) ∈ G := by
    refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
    by_cases hij : i = j
    · exact ae_of_all _ fun _ h => absurd hij h
    · filter_upwards [key i j hij] with x hx _
      exact hx
  filter_upwards [all] with x hx
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ?_
  by_cases hij : i = j
  · exact ae_of_all _ fun _ h => absurd hij h
  · filter_upwards [hx i j hij] with s hs _
    exact hs

end MoT.Pf.S17_N7
