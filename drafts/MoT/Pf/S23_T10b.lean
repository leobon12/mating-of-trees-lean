import MoT.Pf.S23_T10a
import MoT.SrfGroup
import MoT.Pf.S23_T11
import IGBlueprint.S32Contour
import IGBlueprint.Lib.N32_3FinAsm
import MoT.Pf.S17_N17_3
import MoT.Pf.S19_N7
import MoT.Pf.S19_mainA

/-!
# 23.T10, assembly

`T10_half_decoder_of` is the theorem from four inputs, taken as hypotheses:

* `h9` (23.T9, part (i), `MoT.Pf.S23_T11.T9`): curve and field, turned by the argument of `η(1)`, are a Borel function of
  the two-sided path;
* `hread` (19.N19.5 with one function for all times): the increments over a given time are one Borel function of the chain
  of beads of the half;
* `hadd`: the increments are additive over three fixed times;
* `hsep`: the chains of beads of the halves are separated by countably many Borel sets (`S23_T10c.lean`).

No re-rooting (17.1) is used. The proof works on one sample on a standard Borel space. There the path, up to a rotation,
carries field and curve (`h9`), so the two halves are functions of their own paths taken together; they are independent
(19.1), so each is a function of its own path. `hsep` turns this from a statement about events into one about points, and
19.1 at another time, with `hread`, carries the function to every setting and every time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped unitInterval

namespace MoT.Pf.S23_T10

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin

/-- A section of `X` over its own values, with values in a given set of full measure. -/
theorem exists_section {Ω Y : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace Y]
    [StandardBorelSpace Y] (P : Measure Ω) [IsProbabilityMeasure P] {X : Ω → Y} (hX : Measurable X) {A : Set Ω}
    (hA : MeasurableSet A) (hAae : ∀ᵐ x ∂P, x ∈ A) :
    ∃ s : Y → Ω, Measurable s ∧ (∀ z, s z ∈ A) ∧ ∀ᵐ x ∂P, X (s (X x)) = X x := by
  classical
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  obtain ⟨w0, hw0⟩ : A.Nonempty := hAae.exists
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  obtain ⟨f, hf, hfκ⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib id X P)
  have hF : Measurable fun p : Y × I => (p.1, f p.1 p.2) := measurable_fst.prodMk hf
  have hjoint : ((P.map X).prod volume).map (fun p : Y × I => (p.1, f p.1 p.2)) = P.map fun x => (X x, x) := by
    have h1 : (P.map X) ⊗ₘ condDistrib id X P = P.map fun x => (X x, x) :=
      compProd_map_condDistrib hX.aemeasurable aemeasurable_id
    rw [← h1]
    ext T hT
    rw [Measure.map_apply hF hT, Measure.prod_apply (hF hT), Measure.compProd_apply hT]
    refine lintegral_congr fun z => ?_
    have hfz : Measurable (f z) := hf.comp (measurable_const.prodMk measurable_id)
    rw [← hfκ z, Measure.map_apply hfz (measurable_prodMk_left hT)]
    rfl
  have hT : MeasurableSet {p : Y × Ω | p.2 ∈ A ∧ X p.2 = p.1} :=
    (measurable_snd hA).inter (measurableSet_eq_fun (hX.comp measurable_snd) measurable_fst)
  have h1 : ∀ᵐ p ∂(P.map fun x => (X x, x)), p.2 ∈ A ∧ X p.2 = p.1 := by
    rw [ae_map_iff (show Measurable fun x => (X x, x) from hX.prodMk measurable_id).aemeasurable hT]
    filter_upwards [hAae] with x hx
    exact ⟨hx, rfl⟩
  rw [← hjoint, ae_map_iff hF.aemeasurable hT] at h1
  have h2 : ∀ᵐ u ∂(volume : Measure I), ∀ᵐ z ∂(P.map X), f z u ∈ A ∧ X (f z u) = z :=
    (Measure.ae_ae_comm (p := fun z u => f z u ∈ A ∧ X (f z u) = z) (hF hT)).1 (Measure.ae_ae_of_ae_prod h1)
  obtain ⟨u0, hu0⟩ := h2.exists
  have hfu : Measurable fun z => f z u0 := hf.comp (measurable_id.prodMk measurable_const)
  refine ⟨fun z => if f z u0 ∈ A then f z u0 else w0, Measurable.ite (hfu hA) hfu measurable_const,
    fun z => ?_, ?_⟩
  · show (if f z u0 ∈ A then f z u0 else w0) ∈ A
    split_ifs with h
    exacts [h, hw0]
  · filter_upwards [ae_of_ae_map hX.aemeasurable hu0] with x hx
    rw [ite_eq_left hx.1]
    exact hx.2

/-- A function of two things which is independent of the second is a function of the first. -/
theorem exists_reader_of_indep {Ω Y V C : Type} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace V]
    [MeasurableSpace C] [StandardBorelSpace C] (P : Measure Ω) [IsProbabilityMeasure P] {c : Ω → C} {y : Ω → Y}
    {v : Ω → V} (hc : Measurable c) (hy : Measurable y) (hv : Measurable v)
    (hind : IndepFun (fun x => (c x, y x)) v P) {φ : Y × V → C} (hφ : Measurable φ)
    (h : ∀ᵐ x ∂P, c x = φ (y x, v x)) : ∃ ψ : Y → C, Measurable ψ ∧ ∀ᵐ x ∂P, c x = ψ (y x) := by
  have hcy : Measurable fun x => (c x, y x) := hc.prodMk hy
  have : IsProbabilityMeasure (P.map v) := (Measure.isProbabilityMeasure_map_iff hv.aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (P.map fun x => (c x, y x)) := (Measure.isProbabilityMeasure_map_iff hcy.aemeasurable).2 inferInstance
  have hT : MeasurableSet {p : (C × Y) × V | p.1.1 = φ (p.1.2, p.2)} :=
    measurableSet_eq_fun (measurable_fst.comp measurable_fst)
      (hφ.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hlaw := (indepFun_iff_map_prod_eq_prod_map_map hcy.aemeasurable hv.aemeasurable).1 hind
  have h1 : ∀ᵐ p ∂(P.map fun x => ((c x, y x), v x)), p.1.1 = φ (p.1.2, p.2) := by
    rw [ae_map_iff (hcy.prodMk hv).aemeasurable hT]
    exact h
  rw [hlaw] at h1
  have h2 : ∀ᵐ b ∂(P.map v), ∀ᵐ w ∂(P.map fun x => (c x, y x)), w.1 = φ (w.2, b) :=
    (Measure.ae_ae_comm (p := fun (w : C × Y) (b : V) => w.1 = φ (w.2, b)) hT).1 (Measure.ae_ae_of_ae_prod h1)
  obtain ⟨b, hb⟩ := h2.exists
  exact ⟨fun a => φ (a, b), hφ.comp (measurable_id.prodMk measurable_const), ae_of_ae_map hcy.aemeasurable hb⟩

instance : StandardBorelSpace (Fld ⊤) := LQGMetric.standardBorelSpace_distOn _

/-- One sample of field and curve, on a standard Borel space. -/
abbrev Sam : Type := PlaneField × Fld ⊤

def samLaw (γ : ℝ) : Measure Sam :=
  (coneField γ (4 - γ ^ 2)).prod ((wpField (period (γ ^ 2))).map fun z => z.rep)

def samCurve (γ : ℝ) (p : Sam) : Contour := planeContour (γ ^ 2) (reduceField (period (γ ^ 2)) p.2)

theorem coupled_sam {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Coupled γ (samLaw γ) Prod.fst (samCurve γ) := by
  have hk := flowing_sq hγ
  have hr : 0 < period (γ ^ 2) := by
    have := Lib.N21_2.seed_r_pos (good hk)
    rwa [sd_r hk] at this
  have hw : IsProbabilityMeasure (wpField (period (γ ^ 2))) := by
    have := (Lib.N22_1Fin.isWPField_wpField (Lib.N21_2.seed_r_pos (good hk))).1
    rwa [sd_r hk] at this
  have hrep : Measurable fun z : WPField (period (γ ^ 2)) => z.rep := Lib.N21_2Fin.measurable_rep hr
  have hred : Measurable (reduceField (U := ⊤) (period (γ ^ 2))) := Lib.N21_2Fin.measurable_reduce _
  have hpc : Measurable (planeContour (γ ^ 2)) := (n32_2 _ hk).1.1
  have : IsProbabilityMeasure ((wpField (period (γ ^ 2))).map fun z => z.rep) :=
    (Measure.isProbabilityMeasure_map_iff hrep.aemeasurable).2 inferInstance
  have hsnd : Measurable (samCurve γ) := hpc.comp (hred.comp measurable_snd)
  refine ⟨by unfold samLaw; infer_instance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨hsnd.aemeasurable, ?_⟩, ?_⟩
  · simp [samLaw, Measure.map_fst_prod]
  · have h2 : (samLaw γ).map Prod.snd = (wpField (period (γ ^ 2))).map fun z => z.rep := by
      simp [samLaw, Measure.map_snd_prod]
    have e : samCurve γ = (planeContour (γ ^ 2) ∘ reduceField (period (γ ^ 2))) ∘ Prod.snd := rfl
    rw [e, ← Measure.map_map (hpc.comp hred) measurable_snd, h2, ← Measure.map_map hpc hred, Lib.N21_2Fin.map_rep_map_reduce hr]
    rfl
  · exact indepFun_prod measurable_id (hpc.comp hred)

instance (γ : ℝ) : IsProbabilityMeasure (halfLaw γ) := by
  unfold halfLaw
  exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance

/-- The two halves of `prop19_1`, one by one. -/
theorem map_side {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (P : Measure Ω) (H : Side → Ω → Chain (DBead γ 1))
    (hH : ∀ e, AEMeasurable (H e) P)
    (hlaw : P.map (fun x => (H .left x, H .right x)) = (halfLaw γ).prod (halfLaw γ)) (e : Side) :
    P.map (H e) = halfLaw γ := by
  have hp : AEMeasurable (fun x => (H .left x, H .right x)) P := (hH .left).prodMk (hH .right)
  cases e
  · have := AEMeasurable.map_map_of_aemeasurable (g := Prod.fst) measurable_fst.aemeasurable hp
    rw [show H .left = Prod.fst ∘ fun x => (H .left x, H .right x) from rfl, ← this, hlaw]
    simp [Measure.map_fst_prod]
  · have := AEMeasurable.map_map_of_aemeasurable (g := Prod.snd) measurable_snd.aemeasurable hp
    rw [show H .right = Prod.snd ∘ fun x => (H .left x, H .right x) from rfl, ← this, hlaw]
    simp [Measure.map_snd_prod]

theorem similar_similar (γ : ℝ) {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (p : PlaneField × Contour) :
    similar γ a (similar γ b p) = similar γ (b * a) p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (mulChart a⁻¹) (chg γ ⊤ (mulChart b⁻¹) p.1) = chg γ ⊤ (mulChart (b * a)⁻¹) p.1
    rw [chg_comp γ (conf_mul_plane (inv_ne_zero hb)) (conf_mul_plane (inv_ne_zero ha))]
    congr 1
    funext z
    show b⁻¹ * (a⁻¹ * z) = (b * a)⁻¹ * z
    rw [mul_inv, mul_assoc]
  · show dilate a (dilate b p.2) = dilate (b * a) p.2
    simp [dilate, mul_assoc, mul_comm]

theorem similar_one (γ : ℝ) (p : PlaneField × Contour) : similar γ 1 p = p := by
  refine Prod.ext ?_ ?_
  · show chg γ ⊤ (fun z => (1 : ℂ)⁻¹ * z) p.1 = p.1
    have : (fun z : ℂ => (1 : ℂ)⁻¹ * z) = id := by funext z; simp
    rw [this, chg_id]
  · show dilate 1 p.2 = p.2
    simp [dilate]

/-- A turn which is known is undone by a rotation. -/
theorem undo (γ : ℝ) {v : ℂ} (hv : v ≠ 0) {p q : PlaneField × Contour}
    (h : similar γ ((starRingEnd ℂ) v / (‖v‖ : ℂ)) p = q) : ∃ θ : ℝ, p = similar γ (cis θ) q := by
  set u : ℂ := (starRingEnd ℂ) v / (‖v‖ : ℂ) with hu
  have hn : ‖u‖ = 1 := by
    rw [hu, norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 hv)]
  have h0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
  have hc : cis u⁻¹.arg = u⁻¹ := by
    have := Complex.norm_mul_exp_arg_mul_I u⁻¹
    rw [norm_inv, hn, inv_one, Complex.ofReal_one, one_mul] at this
    simpa [cis] using this
  refine ⟨u⁻¹.arg, ?_⟩
  rw [hc, ← h, similar_similar γ (inv_ne_zero h0) h0, mul_inv_cancel₀ h0, similar_one]

/-- **23.T10** from 23.T9, the reader of the increments, their additivity and the separation of the halves. -/
theorem T10_half_decoder_of (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2) (h9 : MoT.Pf.S23_T11.T9)
    (hread : ∀ (e : Side) (u : ℝ), 0 ≤ u → ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u))
    (hadd : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ s t u : ℝ, ∀ᵐ x ∂P, ∀ i, increment γ (h x) (quantumCurve γ (h x) (ξ x)) i s u
        = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i s t
          + increment γ (h x) (quantumCurve γ (h x) (ξ x)) i t u)
    (hsep : ∃ F : Chain (DBead γ 1) → (ℕ → Bool), Measurable F ∧ ∃ S : Set (Chain (DBead γ 1)), InjOn F S ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (t : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r,
          IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e r → beads γ r ∈ S) :
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  classical
  obtain ⟨F, hF, S, hSinj, hSae⟩ := hsep
  choose g hg hgr using hread
  obtain ⟨sg, rh, -, -, h19⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  -- the path at the rational times of one side
  let k : Side → Chain (DBead γ 1) → ({q : ℚ // 0 ≤ q} → ℝ × ℝ) :=
    fun e H q => g e (q.1 : ℝ) (by exact_mod_cast q.2) H
  have hk : ∀ e, Measurable (k e) := fun e => measurable_pi_iff.2 fun q => hg e _ _
  have own : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r →
        k e (beads γ r) = fun q : {q : ℚ // 0 ≤ q} =>
          lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (a + e.sign * (q.1 : ℝ))
            - lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) a := by
    intro Ω _ P h ξ hC a e
    have h1 := ae_all_iff.2 fun q : {q : ℚ // 0 ≤ q} =>
      hgr e (q.1 : ℝ) (by exact_mod_cast q.2) P h ξ hC a
    have h2 := ae_all_iff.2 fun q : {q : ℚ // 0 ≤ q} => (h19 P h ξ hC).2.2.1 (a + e.sign * (q.1 : ℝ))
    have h3 := (h19 P h ξ hC).2.2.1 a
    have h4 := ae_all_iff.2 fun q : {q : ℚ // 0 ≤ q} => hadd P h ξ hC 0 a (a + e.sign * (q.1 : ℝ))
    filter_upwards [h1, h2, h3, h4] with x h1 h2 h3 h4 r hr
    funext q
    refine coord_ext fun i => ?_
    have e1 : coord i (k e (beads γ r) q)
        = increment γ (h x) (quantumCurve γ (h x) (ξ x)) i a (a + e.sign * (q.1 : ℝ)) := h1 q r hr i
    have e2 := h2 q i
    have e3 := h3 i
    have e4 := h4 q i
    have e5 : ∀ p p' : ℝ × ℝ, coord i (p - p') = coord i p - coord i p' := fun p p' => by
      cases i <;> rfl
    rw [e1, e5, e2, e3, e4]
    ring
  -- the sample
  have hC := coupled_sam hγ
  have := hC.prob
  obtain ⟨r0, hr0m, hr0, hlaw⟩ := MoT.Pf.S19_mainA.prop19_1 γ hγ (samLaw γ) Prod.fst (samCurve γ) hC 0
  let R : Side → Sam → RawChain (Dec hWin 1) := fun e => (hr0m e).mk (r0 e)
  have hR : ∀ e, Measurable (R e) := fun e => (hr0m e).measurable_mk
  have hRae : ∀ᵐ x ∂samLaw γ, ∀ e, R e x = r0 e x := by
    have h1 := (hr0m .left).ae_eq_mk
    have h2 := (hr0m .right).ae_eq_mk
    filter_upwards [h1, h2] with x h1 h2 e
    cases e
    exacts [h1.symm, h2.symm]
  let H : Side → Sam → Chain (DBead γ 1) := fun e x => beads γ (R e x)
  have hH : ∀ e, Measurable (H e) := fun e => (measurable_beads γ 1).comp (hR e)
  have hHlaw : (samLaw γ).map (fun x => (H .left x, H .right x)) = (halfLaw γ).prod (halfLaw γ) := by
    rw [← hlaw]
    refine Measure.map_congr ?_
    filter_upwards [hRae] with x hx
    simp only [H, hx]
  have hHside : ∀ e, (samLaw γ).map (H e) = halfLaw γ := map_side γ _ H (fun e => (hH e).aemeasurable) hHlaw
  have hind : IndepFun (H .left) (H .right) (samLaw γ) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hH .left).aemeasurable (hH .right).aemeasurable, hHlaw, hHside,
      hHside]
  let z : Side → Sam → ({q : ℚ // 0 ≤ q} → ℝ × ℝ) := fun e x => k e (H e x)
  have hz : ∀ e, Measurable (z e) := fun e => (hk e).comp (hH e)
  let η : Sam → Contour := fun x => quantumCurve γ x.1 (samCurve γ x)
  let Z : Sam → ℝ → ℝ × ℝ := fun x => lengthPair γ x.1 (η x)
  obtain ⟨G9, -, H9⟩ := h9 γ hγ
  have hG9 : ∀ᵐ x ∂samLaw γ, ∃ θ : ℝ, (x.1, η x) = similar γ (cis θ) (G9 (Z x)) :=
    (H9 (samLaw γ) Prod.fst (samCurve γ) hC).mono fun x hx => undo γ hx.1 hx.2
  have hZ0 : ∀ᵐ x ∂samLaw γ, Z x 0 = 0 := by
    filter_upwards [(h19 _ _ _ hC).2.2.1 0, hadd _ _ _ hC 0 0 0] with x h1 h2
    refine coord_ext fun i => ?_
    have h3 := h2 i
    have e0 : coord i (0 : ℝ × ℝ) = 0 := by cases i <;> rfl
    rw [show coord i (Z x 0) = _ from h1 i, e0]
    linarith
  -- the points of the sample used below
  let good : Sam → Prop := fun x =>
    (∀ e, IsHalf γ x.1 (η x) 0 e (R e x)) ∧
    (∀ e r r', IsHalf γ x.1 (η x) 0 e r → IsHalf γ x.1 (η x) 0 e r' → beads γ r = beads γ r') ∧
    (∃ θ : ℝ, (x.1, η x) = similar γ (cis θ) (G9 (Z x))) ∧ Continuous (Z x) ∧ Z x 0 = 0 ∧ (η x).proper ∧
    (∀ e, z e x = fun q : {q : ℚ // 0 ≤ q} => Z x (0 + e.sign * (q.1 : ℝ)) - Z x 0) ∧ ∀ e, H e x ∈ S
  have hgood : ∀ᵐ x ∂samLaw γ, good x := by
    have h1 : ∀ᵐ x ∂samLaw γ, ∀ e, IsHalf γ x.1 (η x) 0 e (R e x) := by
      filter_upwards [hr0, hRae] with x h1 h2 e
      rw [h2 e]
      exact h1 e
    have h2 : ∀ e : Side, ∀ᵐ x ∂samLaw γ, ∀ r r', IsHalf γ x.1 (η x) 0 e r → IsHalf γ x.1 (η x) 0 e r' →
        beads γ r = beads γ r' := fun e =>
      MoT.Pf.S19_N19_U.isHalf_unique γ hγ _ _ _ hC 0 e
    have h7 : ∀ e : Side, ∀ᵐ x ∂samLaw γ, ∀ r, IsHalf γ x.1 (η x) 0 e r →
        k e (beads γ r) = fun q : {q : ℚ // 0 ≤ q} => Z x (0 + e.sign * (q.1 : ℝ)) - Z x 0 := fun e =>
      own _ _ _ hC 0 e
    have h8 : ∀ e : Side, ∀ᵐ x ∂samLaw γ, ∀ r, IsHalf γ x.1 (η x) 0 e r → beads γ r ∈ S := fun e =>
      hSae _ _ _ hC 0 e
    have all : ∀ {p : Side → Sam → Prop}, (∀ e, ∀ᵐ x ∂samLaw γ, p e x) → ∀ᵐ x ∂samLaw γ, ∀ e, p e x := by
      intro p hp
      filter_upwards [hp .left, hp .right] with x h1 h2 e
      cases e
      exacts [h1, h2]
    filter_upwards [h1, all h2, hG9, (h19 _ _ _ hC).2.1, hZ0, MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ hC, all h7, all h8]
      with x h1 h2 h3 h4 h5 h6 h7 h8
    exact ⟨h1, h2, h3, h4.1, h5, h6.2.1, fun e => h7 e _ (h1 e), fun e => h8 e _ (h1 e)⟩
  obtain ⟨A, hAm, hAae, hAg⟩ : ∃ A : Set Sam, MeasurableSet A ∧ (∀ᵐ x ∂samLaw γ, x ∈ A) ∧ ∀ x ∈ A, good x := by
    refine ⟨(toMeasurable (samLaw γ) {x | ¬ good x})ᶜ, (measurableSet_toMeasurable _ _).compl, ?_, ?_⟩
    · refine compl_mem_ae_iff.2 ?_
      rw [measure_toMeasurable]
      exact ae_iff.1 hgood
    · intro x hx
      by_contra h
      exact hx (subset_toMeasurable _ _ h)
  -- the two paths carry the two halves
  have key : ∀ x ∈ A, ∀ x' ∈ A, (∀ e, z e x = z e x') → ∀ e, H e x = H e x' := by
    intro x hx x' hx' hzz e
    obtain ⟨hh, -, ⟨θ, hθ⟩, hc, h0, hp, hz1, -⟩ := hAg x hx
    obtain ⟨hh', hu', ⟨θ', hθ'⟩, hc', h0', -, hz1', -⟩ := hAg x' hx'
    have hval : ∀ (y : Sam), Z y 0 = 0 →
        (∀ e, z e y = fun q : {q : ℚ // 0 ≤ q} => Z y (0 + e.sign * (q.1 : ℝ)) - Z y 0) →
        ∀ (e : Side) (q : {q : ℚ // 0 ≤ q}), Z y (e.sign * (q.1 : ℝ)) = z e y q := by
      intro y hy0 hy e q
      rw [hy e]
      simp only [zero_add, hy0, sub_zero]
    have hZZ : Z x = Z x' := by
      refine Continuous.ext_on Rat.denseRange_cast hc hc' ?_
      rintro _ ⟨q, rfl⟩
      rcases le_total 0 q with hq | hq
      · have h1 := hval x h0 hz1 .right ⟨q, hq⟩
        have h2 := hval x' h0' hz1' .right ⟨q, hq⟩
        simp only [Side.sign, one_mul] at h1 h2
        rw [h1, h2, hzz]
      · have h1 := hval x h0 hz1 .left ⟨-q, neg_nonneg.2 hq⟩
        have h2 := hval x' h0' hz1' .left ⟨-q, neg_nonneg.2 hq⟩
        simp only [Side.sign, Rat.cast_neg, neg_mul_neg, one_mul] at h1 h2
        rw [h1, h2, hzz]
    have hrot : IsHalf γ x'.1 (η x') 0 e (R e x) := by
      have h1 := isHalf_rot (θ' - θ) hp (hh e)
      have hcis : cis (θ' - θ) * cis θ = cis θ' := by
        unfold cis
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      have ha : ∀ φ : ℝ, cis φ ≠ 0 := fun φ => by simp [cis]
      have e1 : chg γ ⊤ (fun w => (cis (θ' - θ))⁻¹ * w) x.1 = x'.1 := by
        have hx1 : x.1 = chg γ ⊤ (fun w => (cis θ)⁻¹ * w) (G9 (Z x)).1 := congrArg Prod.fst hθ
        have hx2 : x'.1 = chg γ ⊤ (fun w => (cis θ')⁻¹ * w) (G9 (Z x')).1 := congrArg Prod.fst hθ'
        rw [hx1, hx2, ← hZZ, chg_comp γ (conf_rot (inv_ne_zero (ha θ))) (conf_rot (inv_ne_zero (ha _)))]
        congr 1
        funext w
        show (cis θ)⁻¹ * ((cis (θ' - θ))⁻¹ * w) = (cis θ')⁻¹ * w
        rw [← hcis, mul_inv]
        ring
      have e2 : dilate (cis (θ' - θ)) (η x) = η x' := by
        have hx1 : η x = dilate (cis θ) (G9 (Z x)).2 := congrArg Prod.snd hθ
        have hx2 : η x' = dilate (cis θ') (G9 (Z x')).2 := congrArg Prod.snd hθ'
        rw [hx1, hx2, ← hZZ, ← hcis]
        unfold dilate
        congr 1
        funext s
        exact (mul_assoc _ _ _).symm
      rwa [e1, e2] at h1
    exact hu' e _ _ hrot (hh' e)
  -- each half is a function of its own path
  have dec : ∀ e : Side, ∃ Ge : ({q : ℚ // 0 ≤ q} → ℝ × ℝ) → Chain (DBead γ 1), Measurable Ge ∧
      (∀ w, Ge w ∈ S) ∧ ∀ᵐ x ∂samLaw γ, Ge (z e x) = H e x := by
    intro e
    let X : Sam → ({q : ℚ // 0 ≤ q} → ℝ × ℝ) × ({q : ℚ // 0 ≤ q} → ℝ × ℝ) := fun x => (z .left x, z .right x)
    have hX : Measurable X := (hz .left).prodMk (hz .right)
    have : StandardBorelSpace ({q : ℚ // 0 ≤ q} → ℝ × ℝ) := inferInstance
    have : StandardBorelSpace (({q : ℚ // 0 ≤ q} → ℝ × ℝ) × ({q : ℚ // 0 ≤ q} → ℝ × ℝ)) := StandardBorelSpace.prod
    obtain ⟨s, hs, hsA, hsX⟩ := exists_section (samLaw γ) hX hAm hAae
    have hHs : ∀ᵐ x ∂samLaw γ, H e x = H e (s (X x)) := by
      filter_upwards [hsX, hAae] with x h1 h2
      have h3 := Prod.ext_iff.1 h1
      refine key x h2 (s (X x)) (hsA _) (fun e' => ?_) e
      cases e'
      exacts [h3.1.symm, h3.2.symm]
    -- the other side
    obtain ⟨e', hee, hsw⟩ : ∃ e' : Side, IndepFun (H e) (H e') (samLaw γ) ∧
        ∃ sw : ({q : ℚ // 0 ≤ q} → ℝ × ℝ) × ({q : ℚ // 0 ≤ q} → ℝ × ℝ) → ({q : ℚ // 0 ≤ q} → ℝ × ℝ) × ({q : ℚ // 0 ≤ q} → ℝ × ℝ),
          Measurable sw ∧ ∀ x, sw (z e x, z e' x) = X x := by
      cases e
      · exact ⟨.right, hind, id, measurable_id, fun _ => rfl⟩
      · exact ⟨.left, hind.symm, Prod.swap, measurable_swap, fun _ => rfl⟩
    obtain ⟨sw, hswm, hswX⟩ := hsw
    have hsHm : Measurable fun w => F (H e (s (sw w))) := hF.comp ((hH e).comp (hs.comp hswm))
    have hi : IndepFun (fun x => (F (H e x), z e x)) (z e') (samLaw γ) :=
      hee.comp (hF.prodMk (hk e)) (hk e')
    obtain ⟨ψ, hψ, hψae⟩ := exists_reader_of_indep (samLaw γ) (hF.comp (hH e)) (hz e) (hz e') hi hsHm (by
      filter_upwards [hHs] with x hx
      show F (H e x) = F (H e (s (sw (z e x, z e' x))))
      rw [hswX, ← hx])
    have hBm : MeasurableSet (A ∩ {x | F (H e x) = ψ (z e x)}) :=
      hAm.inter (measurableSet_eq_fun (hF.comp (hH e)) (hψ.comp (hz e)))
    have hBae : ∀ᵐ x ∂samLaw γ, x ∈ A ∩ {x | F (H e x) = ψ (z e x)} := by
      filter_upwards [hAae, hψae] with x h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨t, ht, htB, htz⟩ := exists_section (samLaw γ) (hz e) hBm hBae
    have hS : ∀ x ∈ A, H e x ∈ S := fun x hx => (hAg x hx).2.2.2.2.2.2.2 e
    refine ⟨fun w => H e (t w), (hH e).comp ht, fun w => hS _ (htB w).1, ?_⟩
    filter_upwards [htz, hBae] with x h1 h2
    refine hSinj (hS _ (htB _).1) (hS x h2.1) ?_
    rw [(htB (z e x)).2, h2.2, h1]
  choose Ge hGm hGS hGae using dec
  have hM : ∀ e, ∀ᵐ c ∂halfLaw γ, F (Ge e (k e c)) = F c := by
    intro e
    rw [← hHside e]
    have hm : MeasurableSet {c | F (Ge e (k e c)) = F c} := measurableSet_eq_fun (hF.comp ((hGm e).comp (hk e))) hF
    refine (ae_map_iff (hH e).aemeasurable hm).2 ?_
    filter_upwards [hGae e] with x hx
    show F (Ge e (z e x)) = F (H e x)
    rw [hx]
  refine ⟨fun e w => Ge e fun q => w (q.1 : ℝ), fun e =>
    (hGm e).comp (measurable_pi_iff.2 fun q => measurable_pi_apply _), ?_⟩
  intro Ω _ P h ξ hC' η' Z' a e
  obtain ⟨r', hr'm, hr', hlaw'⟩ := MoT.Pf.S19_mainA.prop19_1 γ hγ P h ξ hC' a
  have hb : ∀ e, AEMeasurable (fun x => beads γ (r' e x)) P := fun e =>
    (measurable_beads γ 1).comp_aemeasurable (hr'm e)
  have hside := map_side γ P (fun e x => beads γ (r' e x)) hb hlaw' e
  have hMx : ∀ᵐ x ∂P, F (Ge e (k e (beads γ (r' e x)))) = F (beads γ (r' e x)) :=
    ae_of_ae_map (hb e) (hside.symm ▸ hM e)
  filter_upwards [hr', MoT.Pf.S19_N19_U.isHalf_unique γ hγ P h ξ hC' a e, hSae P h ξ hC' a e, hMx,
    own P h ξ hC' a e] with x h1 h2 h3 h4 h5 r hr
  rw [h2 r (r' e x) hr (h1 e)]
  have h6 : Ge e (k e (beads γ (r' e x))) = beads γ (r' e x) := hSinj (hGS e _) (h3 _ (h1 e)) h4
  have h7 : (fun q : {q : ℚ // 0 ≤ q} =>
      (if 0 ≤ (q.1 : ℝ) then Z' x (a + e.sign * (q.1 : ℝ)) - Z' x a else 0)) = k e (beads γ (r' e x)) := by
    rw [h5 _ (h1 e)]
    funext q
    exact ite_eq_left (by exact_mod_cast q.2)
  exact (h6.symm.trans (congrArg (Ge e) h7.symm))

end MoT.Pf.S23_T10
