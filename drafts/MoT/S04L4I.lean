import MoT.S04L4G
import QuantumZipper.LQG.WedgeProcess

/-!
# L4, part I: the wedge process of the zipper library, and the end of statement (c)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S04L4

open Anc

section
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {B B' : ℝ≥0 → Ω → ℝ}

theorem toC_ae (hB : IsBrownianReal B P) : ∀ᵐ ω ∂P, ∀ t, Lev.toC (B · ω) t = B t ω :=
  hB.cont.mono fun ω h t => by rw [S04L1.toC_apply h]

theorem aem_toC (hB : IsBrownianReal B P) : AEMeasurable (fun ω => Lev.toC (B · ω)) P :=
  S04B1.aemeasurable_path _ fun t => (hB.toIsPreBrownianReal.aemeasurable t).congr ((toC_ae hB).mono fun _ h => (h t).symm)

theorem map_toC (hB : IsBrownianReal B P) : P.map (fun ω => Lev.toC (B · ω)) = wiener := by
  have hF := aem_toC hB
  have hG : IsPreBrownianReal (fun t ω => hF.mk _ ω t) P := hB.toIsPreBrownianReal.congr fun t => by
    filter_upwards [toC_ae hB, hF.ae_eq_mk] with ω h1 h2
    rw [← h2, h1 t]
  rw [Measure.map_congr hF.ae_eq_mk]
  exact (S04B1.map_toPath_eq_wiener hG (fun t => (ContinuousMap.measurable_eval t).comp hF.measurable_mk) fun _ _ => rfl).2

omit [MeasurableSpace Ω] in
/-- The σ-algebra of a random path is the one of its values. -/
theorem comap_path_le (F : Ω → HalfPath) : MeasurableSpace.comap F inferInstance ≤
    MeasurableSpace.comap (fun ω (t : ℝ≥0) => F ω t) MeasurableSpace.pi := by
  rw [S04L1.measurableSpace_eq, MeasurableSpace.comap_comp]
  have h : Measurable[MeasurableSpace.comap (fun ω (t : ℝ≥0) => F ω t) MeasurableSpace.pi]
      ((fun (w : HalfPath) (t : {t : ℝ≥0 // 0 < t}) => w t) ∘ F) :=
    (measurable_pi_iff.2 fun t : {t : ℝ≥0 // 0 < t} => measurable_pi_apply (X := fun _ : ℝ≥0 => ℝ) t.1).comp
      (comap_measurable (fun ω (t : ℝ≥0) => F ω t))
  exact h.comap_le

theorem map_toC_pair (hB : IsBrownianReal B P) (hB' : IsBrownianReal B' P)
    (hI : IndepFun (QuantumZipper.pathOf B) (QuantumZipper.pathOf B') P) :
    P.map (fun ω => (Lev.toC (B' · ω), Lev.toC (B · ω))) = wiener.prod wiener := by
  have : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have h1 : IndepFun (fun ω (t : ℝ≥0) => Lev.toC (B · ω) t) (fun ω (t : ℝ≥0) => Lev.toC (B' · ω) t) P :=
    hI.congr ((toC_ae hB).mono fun ω h => (funext h).symm) ((toC_ae hB').mono fun ω h => (funext h).symm)
  have h2 : IndepFun (fun ω => Lev.toC (B · ω)) (fun ω => Lev.toC (B' · ω)) P :=
    (IndepFun_iff_Indep _ _ _).2 (indep_of_indep_of_le_right (indep_of_indep_of_le_left ((IndepFun_iff_Indep _ _ _).1 h1)
      (comap_path_le _)) (comap_path_le _))
  rw [(indepFun_iff_map_prod_eq_prod_map_map (aem_toC hB') (aem_toC hB)).1 h2.symm, map_toC hB, map_toC hB']

end

/-- The last zero of the zipper library. -/
theorem lastZero_real {p : HalfPath} (h : S04L3.Good p) {f : ℝ → ℝ} (hf : ∀ s : ℝ≥0, f s = p s) :
    QuantumZipper.lastZero f = Lev.lastVisit p 0 := by
  refine IsGreatest.csSup_eq (s := {s | 0 ≤ s ∧ f s = 0}) ⟨⟨NNReal.coe_nonneg _, by rw [hf]; exact h.apply_zero⟩, ?_⟩
  rintro s ⟨hs, h0⟩
  lift s to ℝ≥0 using hs
  rw [hf] at h0
  exact NNReal.coe_le_coe.2 (le_csSup (h.bdd 0) h0)

/-- The two halves of the wedge process, from the two Brownian motions. -/
def wh (d : ℝ) (q : HalfPath × HalfPath) : HalfPath × HalfPath := (S04L3.post 0 (S04L1.lin 2 d 0 q.1), S04L1.lin 2 d 0 (-q.2))

theorem mp_lin (v d : ℝ) : MeasurePreserving (S04L1.lin v d 0) wiener (Dl v d) :=
  ⟨S04L1.measurable_lin_right v d 0, by rw [S04L1.wiener_eq]; exact (S04L1.driftLaw_eq v d 0).symm⟩

theorem mp_wh {d : ℝ} (hd : 0 < d) : MeasurePreserving (wh d) (wiener.prod wiener) ((Cl 2 d).prod (Dl 2 d)) :=
  ((⟨S04L3.measurable_post0, S04L3.map_post two_pos hd⟩ : MeasurePreserving (S04L3.post 0) (Dl 2 d) (Cl 2 d)).comp (mp_lin 2 d)).prod
    ((mp_lin 2 d).comp mp_neg)

theorem wedgePath_eq {α Q : ℝ} {w w' : HalfPath} (h0 : w 0 = 0) (hg : S04L3.Good (S04L1.lin 2 (Q - α) 0 w')) {b b' : ℝ≥0 → ℝ}
    (hb : ∀ t, w t = b t) (hb' : ∀ t, w' t = b' t) :
    (fun x => QuantumZipper.wedgePath α Q b b' (-x)) = two (wh (Q - α) (w', w)) := by
  set p := S04L1.lin 2 (Q - α) 0 w' with hp
  have hf : ∀ s : ℝ≥0, √2 * b' (s : ℝ).toNNReal - (α - Q) * s = p s := fun s => by
    show _ = 0 + √2 * w' s + (Q - α) * s
    rw [Real.toNNReal_coe, hb']; ring
  have hL := lastZero_real hg (f := fun s : ℝ => √2 * b' s.toNNReal - (α - Q) * s) hf
  have h1 : (wh (Q - α) (w', w)).1 0 = 0 := by
    show p (Lev.lastVisit p 0 + 0) - 0 = 0
    rw [add_zero, sub_zero, hg.apply_zero]
  have h2 : (wh (Q - α) (w', w)).2 0 = 0 := by
    show 0 + √2 * -w 0 + (Q - α) * ((0 : ℝ≥0) : ℝ) = 0
    rw [h0]; simp
  funext x
  unfold QuantumZipper.wedgePath
  simp only [hL]
  split_ifs with hx
  · refine Eq.trans ?_ (two_nonpos (p := (wh (Q - α) (w', w)).1) (r := (wh (Q - α) (w', w)).2) h1 (by linarith : x ≤ 0)).symm
    show _ = -(0 + √2 * -w (-x).toNNReal + (Q - α) * ((-x).toNNReal : ℝ))
    rw [Real.coe_toNNReal (-x) hx, hb]; ring
  · have hx' : 0 ≤ x := by linarith [not_le.1 hx]
    refine Eq.trans ?_ (two_nonneg (p := (wh (Q - α) (w', w)).1) (r := (wh (Q - α) (w', w)).2) h2 hx').symm
    show _ = p (Lev.lastVisit p 0 + x.toNNReal) - 0
    rw [← hf, NNReal.coe_add, Real.coe_toNNReal x hx', neg_neg, sub_zero, add_comm x]

/-- **The wedge process.** -/
theorem wedgeProcess_aux {γ α : ℝ} (hα : α < Q γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {A : ℝ → Ω → ℝ}
    (hA : QuantumZipper.IsWedgeProcess α (Q γ) A P) :
    (∀ᵐ ω ∂P, Continuous fun x => A (-x) ω) ∧
    HasLawOn P (fun ω => toR fun x => A (-x) ω) (twoSided.map fun b => toR (Anc.lastZero 2 (Q γ - α) b)) := by
  obtain ⟨B, B', hB, hB', hI, hAe⟩ := hA
  have hd : 0 < Q γ - α := sub_pos.2 hα
  let F : Ω → HalfPath × HalfPath := fun ω => (Lev.toC (B' · ω), Lev.toC (B · ω))
  have hF : AEMeasurable F P := (aem_toC hB').prodMk (aem_toC hB)
  have hFl : P.map F = wiener.prod wiener := map_toC_pair hB hB' hI
  have hgood : ∀ᵐ ω ∂P, S04L3.Good (S04L1.lin 2 (Q γ - α) 0 (F ω).1) ∧ (F ω).2 0 = 0 := by
    have h : ∀ᵐ q ∂wiener.prod wiener, S04L3.Good (S04L1.lin 2 (Q γ - α) 0 q.1) ∧ q.2 0 = 0 :=
      (Measure.quasiMeasurePreserving_fst.ae ((mp_lin 2 (Q γ - α)).quasiMeasurePreserving.ae (S04L3.ae_good' 2 hd))).and
        (Measure.quasiMeasurePreserving_snd.ae S04B1.isPreBrownianReal_coord.eval_zero_ae_eq_zero)
    rw [← hFl] at h
    exact ae_of_ae_map hF h
  have hE : ∀ᵐ ω ∂P, (fun x => A (-x) ω) = two (wh (Q γ - α) (F ω)) := by
    filter_upwards [hgood, toC_ae hB, toC_ae hB'] with ω hg h1 h2
    rw [← wedgePath_eq hg.2 hg.1 h1 h2]
    funext x; exact hAe ω (-x)
  have hM := (mp_two _ _).comp (mp_wh hd)
  have hE' : (fun ω => toR fun x => A (-x) ω) =ᵐ[P] (two ∘ wh (Q γ - α)) ∘ F := hE.mono fun ω h => by
    show toR (fun x => A (-x) ω) = _
    rw [h, toR_coe]; rfl
  refine ⟨hE.mono fun ω h => by rw [h]; exact ContinuousMap.continuous _, (hM.measurable.comp_aemeasurable hF).congr hE'.symm, ?_⟩
  have hR := (mp_two _ _).comp (mp_hz 2 (Q γ - α))
  have hR' : (fun b => toR (Anc.lastZero 2 (Q γ - α) b)) =ᵐ[twoSided] two ∘ hz 2 (Q γ - α) :=
    (S04B1.ae_zero 2 (Q γ - α)).mono fun b h => by
      show toR (Anc.lastZero 2 (Q γ - α) b) = _
      rw [lastZero_eq h, toR_coe]; rfl
  rw [Measure.map_congr hE', Measure.map_congr hR', hR.map_eq, ← AEMeasurable.map_map_of_aemeasurable hM.measurable.aemeasurable hF, hFl,
    hM.map_eq]

end MoT.S04L4
