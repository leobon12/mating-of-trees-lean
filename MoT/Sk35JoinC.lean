import MoT.Sk35JoinA
import MoT.Sk35

/-!
# The join, part C: 35.2 (zipping, all origins at once, the net lengths)

`n35_Z2'` is the row 35.Z2' of the table: it is *proved* here, from 35.Z2 and 34.Z1'.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}
  {F : (e : Side) → Ω → For.Forest γ e.opp}

theorem code_path_nonneg (q : Fig γ) (e : Side) (u : ℝ≥0) : (q.code e).path u = Zip.netPath γ q.1 e u := by
  show (if (0 : ℝ) ≤ u then _ else _) = _
  rw [ite_eq_left (NNReal.coe_nonneg u), Real.toNNReal_coe]

theorem code_path_neg (q : Fig γ) (e : Side) {t : ℝ} (ht : t < 0) :
    (q.code e).path t = Function.leftLim (q.low e).path (-t).toNNReal := ite_eq_right (not_le.2 ht)

/-- Proposition 34.2 for the word `netChange`. -/
theorem ae_netChange (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e u, Zip.netChange γ (h ω, c ω) e u = Zip.netPath γ (h ω, c ω) e u := by
  filter_upwards [n34_Z1' hγ H] with ω hω e u
  exact (hω e u _ (lt_add_one _)).2.2

/-- The figure zipped up by `w`: its cut at `w` is the given figure. -/
theorem ae_slid_neg (hγ : Zip.Range γ) {R : Zip.Code γ → Fig γ} (hR : IsReader γ R) (H : Zip.Full γ P h c F) (w : ℝ≥0) :
    ∀ᵐ ω ∂P, (slid R h c F (-w) ω).code = (figOf h c F ω).code.shift (-w) ∧
      Zip.deco γ (Zip.cutNat γ (slid R h c F (-w) ω).1 w) = Zip.deco γ (h ω, c ω) ∧
      ((slid R h c F (-w) ω).code.shift w = (figOf h c F ω).code) ∧
      ∀ e, ∀ u : ℝ≥0, Zip.netChange γ (slid R h c F (-w) ω).1 e u =
        ((figOf h c F ω).code e).path (-w + u) - ((figOf h c F ω).code e).path (-w) := by
  have H' := slid_full hγ hR H (-w)
  filter_upwards [ae_slid hγ hR H (-w), (MoT.S35Z2B.shifted_code hγ hR H').1 w, hR.reads Ω _ P h c F H, (MoT.S35J1.code_law hγ H).2.1, ae_netChange hγ H'.setting] with
    ω h1 h2 h3 h4 h5
  have h6 : (slid R h c F (-w) ω).code.shift w = (figOf h c F ω).code := by
    rw [h1.1, code_shift_shift, neg_add_cancel, code_shift_zero fun e => (h4 e).1]
  refine ⟨h1.1, ?_, h6, fun e u => ?_⟩
  · have h7 : Zip.deco γ (R ((slid R h c F (-w) ω).code.shift w)).1 = Zip.deco γ (Zip.cutNat γ (slid R h c F (-w) ω).1 w) := h2
    rw [h6, h3] at h7
    exact h7.symm
  · have h7 := h5 e u
    have h8 : Zip.netChange γ (slid R h c F (-w) ω).1 e u = Zip.netPath γ (slid R h c F (-w) ω).1 e u := h7
    rw [h8, ← code_path_nonneg, h1.1]; rfl

/-- **Theorem 35.2, zipping**, exactly as in `ZipSlide`. -/
theorem thm35_2_zip : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Full γ P h c F) (w : ℝ≥0),
    ∃ (h' : Ω → HField) (c' : Ω → Curve) (F' : (e : Side) → Ω → For.Forest γ e.opp), MoT.Zip.Full γ P h' c' F' ∧
      Recovers P (fun ω => (MoT.Zip.deco γ (h ω, c ω), F .left ω, F .right ω)) (fun ω => ((h' ω, c' ω), F' .left ω, F' .right ω)) ∧
      ∀ᵐ ω ∂P, let s := MoT.Zip.codeOf γ (h ω, c ω) (fun e => F e ω)
        let x' := (h' ω, c' ω)
        MoT.Zip.codeOf γ x' (fun e => F' e ω) = s.shift (-w) ∧ MoT.Zip.deco γ (MoT.Zip.cutNat γ x' w) = MoT.Zip.deco γ (h ω, c ω) ∧
          (∀ e, MoT.Zip.lower ((MoT.Zip.codeOf γ x' (fun e => F' e ω)).shift w) e = F e ω) ∧
          ∀ e, ∀ v ≤ w, MoT.Zip.netChange γ x' e (w - v) - MoT.Zip.netChange γ x' e w = (s e).path (-(v : ℝ)) - (s e).path 0 := by
  intro γ Ω _ P h c F hγ H w
  obtain ⟨⟨R, hR⟩, hG⟩ := MoT.S35Z2A.reads_figure hγ
  obtain ⟨a1, g, a2, a3⟩ := hG Ω _ P h c F H
  refine ⟨_, _, _, slid_full hγ hR H (-w), ⟨a1, fun q => R ((g q).shift (-w)), hR.meas.comp ((measurable_shift _).comp a2), ?_⟩, ?_⟩
  · filter_upwards [a3] with ω hω
    show R ((g (figOf h c F ω).surf).shift (-w)) = slid R h c F (-w) ω
    rw [hω]; rfl
  · filter_upwards [ae_slid_neg hγ hR H w, Full.ae_good hγ H, (MoT.S35J1.code_law hγ H).2.1] with ω h1 h2 h3
    obtain ⟨b1, b2, b3, b4⟩ := h1
    intro s x'
    have hs : s = (figOf h c F ω).code := (figOf_code h c F ω).symm
    refine ⟨?_, b2, fun e => ?_, fun e v hv => ?_⟩
    · rw [hs]; exact b1
    · have b5 : (Zip.codeOf γ x' fun e => (slid R h c F (-w) ω).low e).shift w = s := by rw [hs]; exact b3
      rw [b5]
      exact Zip.lower_codeOf γ (h ω, c ω) (fun e => F e ω) e (h2 e).1.cadlag
    · have b6 := b4 e (w - v)
      have b7 := b4 e w
      rw [NNReal.coe_sub hv] at b6
      rw [hs]
      show Zip.netChange γ (slid R h c F (-w) ω).1 e (w - v) - Zip.netChange γ (slid R h c F (-w) ω).1 e w = _
      rw [b6, b7, neg_add_cancel, show -(w : ℝ) + (w - v) = -v by ring]; ring

/-! ## The net lengths -/

theorem posStable_comp {Z : Type} [MeasurableSpace Z] {ν : Measure Z} {p a : ℝ} {X : ℝ≥0 → Z → ℝ} (hX : Lev.IsPosStable p a X ν)
    [IsProbabilityMeasure P] {f : Ω → Z} (hf : HasLawOn P f ν) : Lev.IsPosStable p a (fun t ω => X t (f ω)) P := by
  obtain ⟨hf1, rfl⟩ := hf
  have : IsProbabilityMeasure (P.map f) :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hf1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hm : ∀ t, AEMeasurable (fun ω => X t (f ω)) P := fun t => (hX.meas t).comp_aemeasurable hf1
  have hmap : ∀ {B : Type} [MeasurableSpace B] {g : Z → B}, AEMeasurable g (P.map f) → (P.map f).map g = P.map fun ω => g (f ω) :=
    fun hg => AEMeasurable.map_map_of_aemeasurable hg hf1
  refine { meas := hm, zero := ae_of_ae_map hf1 hX.zero, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := ae_of_ae_map hf1 hX.cadlag, laplace := fun t l hl => ?_ }
  · have h1 := hX.indep n t ht
    have h2 : ∀ i : Fin n, AEMeasurable (fun z => X (t i.succ) z - X (t i.castSucc) z) (P.map f) := fun i => (hX.meas _).sub (hX.meas _)
    rw [iIndepFun_iff_map_fun_eq_pi_map h2] at h1
    refine (iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) ω => X (t i.succ) (f ω) - X (t i.castSucc) (f ω))
      fun i => (hm _).sub (hm _)).2 ?_
    rw [hmap (aemeasurable_pi_iff.2 h2)] at h1
    refine h1.trans (congrArg Measure.pi (funext fun i => hmap (h2 i)))
  · exact ⟨(hm t).sub (hm s), hm _, (hmap (g := fun z => X t z - X s z) ((hX.meas t).sub (hX.meas s))).symm.trans
      ((hX.stat s t hst).map_eq.trans (hmap (hX.meas _)))⟩
  · rw [← hX.laplace t l hl, integral_map hf1]
    exact (Real.measurable_exp.comp_aemeasurable ((hX.meas t).const_mul _)).aestronglyMeasurable

theorem posStable_congr {p a : ℝ} {X X' : ℝ≥0 → Ω → ℝ} (hX : Lev.IsPosStable p a X P) (he : ∀ᵐ ω ∂P, ∀ t, X t ω = X' t ω) :
    Lev.IsPosStable p a X' P := by
  have h1 : ∀ t, X t =ᵐ[P] X' t := fun t => by filter_upwards [he] with ω hω using hω t
  have hm : ∀ t, AEMeasurable (X' t) P := fun t => (hX.meas t).congr (h1 t)
  refine { meas := hm, zero := ?_, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := ?_, laplace := fun t l hl => ?_ }
  · filter_upwards [hX.zero, h1 0] with ω a b using b ▸ a
  · exact (hX.indep n t ht).congr fun i => (h1 _).sub (h1 _)
  · exact ⟨(hm t).sub (hm s), hm _, (Measure.map_congr ((h1 t).sub (h1 s)).symm).trans
      ((hX.stat s t hst).map_eq.trans (Measure.map_congr (h1 _)))⟩
  · filter_upwards [hX.cadlag, he] with ω a b
    have : Lev.path X' ω = Lev.path X ω := funext fun t => (b t).symm
    rw [this]; exact a
  · rw [← hX.laplace t l hl]
    refine integral_congr_ae ?_
    filter_upwards [h1 t] with ω hω
    rw [hω]

theorem measurable_sidePath : Measurable fun s : Zip.SideCode γ => s.path :=
  measurable_fst.comp (comap_measurable fun s : Zip.SideCode γ => (s.path, s.list))

theorem measurable_forestPath {s : Side} : Measurable fun G : For.Forest γ s => G.path :=
  (measurable_fst.comp measurable_fst).comp
    (comap_measurable fun G : For.Forest γ s => ((G.path, Lev.markMeasure (Lev.jumps G.path) G.disk), IsCadlag G.path))

theorem Full.forest_indep (hγ : Zip.Range γ) (H : Zip.Full γ P h c F) : IndepFun (F .left) (F .right) P := by
  have := H.prob
  have hch := Zip.isProb_chord (show 0 < Zip.ctr γ by linarith [(Zip.ctr_range hγ).1])
  have hl := Full.forest_law hγ H .left
  have hr := Full.forest_law hγ H .right
  rw [indepFun_iff_map_prod_eq_prod_map_map hl.1 hr.1, hl.2, hr.2]
  have h1 := AEMeasurable.map_map_of_aemeasurable (g := fun q : Fig γ => q.2) measurable_snd.aemeasurable H.law.1
  rw [H.law.2, Measure.map_snd_prod, measure_univ, one_smul] at h1
  exact h1.symm

/-- **Theorem 35.2, the net lengths**, exactly as in `ZipSlide`. -/
theorem thm35_2_lengths : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Full γ P h c F),
    let Y := fun ω e => (MoT.Zip.codeOf γ (h ω, c ω) (fun e => F e ω) e).path
    let Xm := fun ω e (v : ℝ≥0) => Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    Lev.IsPosStablePair (MoT.Zip.pIdx γ) 1 (fun u ω => (-Y ω .left u, -Y ω .right u)) P ∧
    (∀ᵐ ω ∂P, ∀ e, Y ω e 0 = 0 ∧ ∀ u : ℝ≥0, MoT.Zip.netChange γ (h ω, c ω) e u = Y ω e u) ∧
    Lev.IsPosStablePair (MoT.Zip.pIdx γ) 1 (fun v ω => (Xm ω .left v, Xm ω .right v)) P ∧
    (∀ v : ℝ≥0, ∀ᵐ ω ∂P, ∀ e, Y ω e (-(v : ℝ)) - Y ω e 0 = Xm ω e v) ∧
    ∀ᵐ ω ∂P, ∀ e v, Xm ω e v = (Y ω e (-(v : ℝ)) - Y ω e 0) - Lev.jump (Y ω e) (-(v : ℝ)) ∧
      (0 < v → Y ω e (-(v : ℝ)) - Y ω e 0 = Function.leftLim (Xm ω e) v) := by
  intro γ Ω _ P h c F hγ H Y Xm
  have := H.prob
  obtain ⟨p1, -⟩ := MoT.Sk33.n33_2 hγ H.setting
  obtain ⟨-, j2, j3, j4, -⟩ := MoT.S35J1.code_law hγ H
  have hY : ∀ ω e, Y ω e = ((figOf h c F ω).code e).path := fun ω e => by rw [figOf_code]
  have hYn : ∀ ω e (u : ℝ≥0), Y ω e u = Zip.netPath γ (h ω, c ω) e u := fun ω e u => by rw [hY]; exact code_path_nonneg _ e u
  have hX : ∀ᵐ ω ∂P, ∀ e, Y ω e 0 = 0 ∧ Xm ω e = (F e ω).path := by
    filter_upwards [j2, Full.ae_good hγ H] with ω h1 h2 e
    have h0 : Y ω e 0 = 0 := by rw [hY]; exact (h1 e).1
    refine ⟨h0, funext fun v => ?_⟩
    show Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0 = _
    rw [h0, sub_zero]
    exact Zip.leftLim_leftLim (h2 e).1.cadlag v fun t ht => by rw [hY, code_path_neg _ _ ht, congrFun (figOf_low h c F ω) e]
  have hS : ∀ e, Lev.IsPosStable (Zip.pIdx γ) 1 (fun v ω => Xm ω e v) P := fun e =>
    posStable_congr (posStable_comp (MoT.S27FO.path_isPosStable (s := e.opp) hγ) (Full.forest_law hγ H e))
      (by filter_upwards [hX] with ω h1 t using (congrFun (h1 e).2 t).symm)
  refine ⟨⟨posStable_congr (p1 .left) (ae_of_all _ fun ω t => congrArg Neg.neg (hYn ω _ t).symm), posStable_congr (p1 .right) (ae_of_all _ fun ω t => congrArg Neg.neg (hYn ω _ t).symm), ?_⟩,
    ?_, ⟨hS .left, hS .right, ?_⟩, fun v => ?_, ?_⟩
  · have hφ : Measurable fun (s : Zip.SideCode γ) (u : ℝ≥0) => -s.path u :=
      measurable_pi_iff.2 fun u => ((measurable_pi_apply _).comp measurable_sidePath).neg
    have h1 := j4.comp hφ hφ
    refine h1.congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
    · funext u; show -((figOf h c F ω).code .left).path u = -Y ω .left u; rw [hY]
    · funext u; show -((figOf h c F ω).code .right).path u = -Y ω .right u; rw [hY]
  · filter_upwards [hX, ae_netChange hγ H.setting] with ω h1 h2 e
    exact ⟨(h1 e).1, fun u => by rw [h2, hYn]⟩
  · refine ((Full.forest_indep hγ H).comp measurable_forestPath measurable_forestPath).congr ?_ ?_
    · filter_upwards [hX] with ω h1 using (h1 .left).2.symm
    · filter_upwards [hX] with ω h1 using (h1 .right).2.symm
  · filter_upwards [j3 (-(v : ℝ))] with ω h1 e
    have h2 : Y ω e (-(v : ℝ)) - Function.leftLim (Y ω e) (-(v : ℝ)) = 0 := by rw [hY]; exact h1 e
    show _ = Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0
    linarith
  · filter_upwards [hX] with ω h1 e v
    refine ⟨?_, fun hv => ?_⟩
    · show Function.leftLim (Y ω e) (-(v : ℝ)) - Y ω e 0 = _ - (Y ω e (-(v : ℝ)) - Function.leftLim (Y ω e) (-(v : ℝ)))
      ring
    · rw [(h1 e).2, (h1 e).1, sub_zero, hY, code_path_neg _ _ (by simpa using hv), neg_neg, Real.toNNReal_coe,
        congrFun (figOf_low h c F ω) e]

end MoT.Sk35
