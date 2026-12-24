import MoT.S27CDC
import MoT.S26TR15D
import MoT.SfcItems
import MoT.Sk26a

/-!
# 27.C4, part D: the two forests of one sample

`half_law`: for one coupled cone and curve there are a clock of the ancestor-free set and `κ > 0` such that the two forests in the clock `ℓ/κ` are
independent forested lines. `κ = 1/c`, `c` the speed of the sampled path (2.C9).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CD

open MoT.For MoT.Lev MoT.Sfc MoT.Sk26 MoT.Sk27 MoT.Sk26t
open MoT.Sk33 (encList)
open MoT.S02C9 (Mk endp Ax measurable_crJ measurableSet_Ax)
open MoT.Pf.S02_C0 (cr)
open MoT.S26TR6 (ax)
open MoT.Zip (pIdx)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem corr_pos (hγ : γ ∈ Ioo (√2) 2) : 0 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := by
  have h0 := pos_range hγ
  have hs : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    exact ⟨by nlinarith [hγ.1, Real.sqrt_nonneg 2], by nlinarith [hγ.2, h0.1]⟩
  refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_), ?_⟩
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]
  · have h := (correlation_mem h0).2.2
    rwa [(correlation_mem h0).1] at h

theorem expo_corr (hγ : γ ∈ Ioo (√2) 2) : expo (Sk26t.corr γ) = pIdx γ := by
  have h0 := pos_range hγ
  exact Lev.expo_eq ⟨by have := h0.1; positivity, by nlinarith [h0.1, h0.2]⟩

/-- **The two forests of one coupled cone and curve.** -/
theorem half_law (hγ : γ ∈ Ioo (√2) 2) (hσ : 0 < σ) (hC : Coupled γ P h ξ)
    (hZ : IsPlanarBM σ (Sk26t.corr γ) (fun t x => futPath γ (h x) (quantumCurve γ (h x) (ξ x)) t) P) :
    ∃ κ : ℝ≥0, 0 < κ ∧ ∃ ℓ : ℝ≥0 → Ω → ℝ≥0,
      (∀ᵐ x ∂P, GapClock (2 / γ ^ 2) (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) (path ℓ x)) ∧
      HasLawOn P (fun x => halfPair γ κ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x)) ((forestLaw γ .left).prod (forestLaw γ .right)) := by
  have := hC.prob
  have hρ := corr_pos hγ
  have hρ' : -1 < Sk26t.corr γ ∧ Sk26t.corr γ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  have hp := expo_corr hγ
  -- a measurable version of the path, its clock, the Poisson process of the marks
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 (Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖)
  obtain ⟨n, hn0, hβ, hS⟩ := S02C9.exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  obtain ⟨c, hc, hex⟩ := S02C9.exists_exit hS.hG hσ hS.hρ' hS.hp
  have hpair := S02C9.pair hS hc hex
  obtain ⟨μ, hμ⟩ := S02C10A.n2_C10a hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hS.hn hc hpair
  have hpol : Polar σ (Sk26t.corr γ) c n := fun f hf => by
    rw [hμ.decomp f hf]
    refine Finset.sum_congr rfl fun b _ => setLIntegral_congr_fun measurableSet_Ioi fun l hl => ?_
    rw [S24J.coneExc_eq hσ hρ (Sk02x.axPt_mem b hl) (S02C10B.n2_C10b hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ hS.hn hc hμ b hl)]
  have hpath : ∀ᵐ x ∂P, path Z' x = futPath γ (h x) (quantumCurve γ (h x) (ξ x)) := hae.mono fun x hx => funext hx
  have hgap : ∀ᵐ x ∂P, GapClock (2 / γ ^ 2) (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) (path ℓ x) := by
    filter_upwards [hpath, hℓ.gaps hS.h1] with x e h2
    rw [e, hβ, hp] at h2
    rwa [show 2 / γ ^ 2 = pIdx γ / 2 by unfold pIdx; ring]
  have hclk : ∀ᵐ x ∂P, IsClock (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) (path ℓ x) := by
    filter_upwards [hpath, hℓ.clock] with x e h2
    rwa [e] at h2
  have hSm : Sample γ σ P h ξ ℓ := ⟨hC, hσ, hZ, fun t => ((hℓ.adapted t).mono (𝓖.le t) le_rfl).aemeasurable, hclk, hgap⟩
  -- the decoder
  obtain ⟨Ψ, hΨ, hdec⟩ := Sk26.n26_Tr7 γ hγ
  have hdec' : Decodes γ P h ξ Ψ := ⟨hΨ, (hdec P h ξ hC).mono fun x hx a b hab => (hx a b hab).1⟩
  have hgood : ∀ᵐ x ∂P, GoodOne γ (h x) (quantumCurve γ (h x) (ξ x)) (path ℓ x) Ψ := by
    filter_upwards [hpath, hS.good, hclk, S02C9.invR_zero hS, S02C9.jumps hS, hdec'.reads] with x e a1 a2 a3 a4 a5
    refine ⟨e ▸ a1.1, a2, a3, fun v hv => ?_, a5⟩
    have := (a4 v).2.1 hv
    rwa [e] at this
  -- the constant
  set a : ℝ≥0 := ⟨c, hc.le⟩ with ha
  have ha0 : 0 < a := NNReal.coe_pos.1 hc
  set κ : ℝ≥0 := a⁻¹ with hκd
  have hκ : 0 < κ := inv_pos.2 ha0
  have hκc : (κ : ℝ) * c = 1 := by
    rw [hκd, NNReal.coe_inv]; exact inv_mul_cancel₀ hc.ne'
  set F : (s : Side) → Ω → Forest γ s := fun s x => halfForest γ (h x) (quantumCurve γ (h x) (ξ x)) (slow κ (path ℓ x)) s with hF
  -- the paths
  have hst : ∀ s, IsPosStable (pIdx γ) 1 (fun t x => (F s x).path t) P := fun s => by
    have h2 := S02C9.pair_speed hpair ha0
    rw [hp, show c / (a : ℝ) = 1 from div_self hc.ne'] at h2
    have h3 : IsPosStable (pIdx γ) 1 (fun v x => cr (ax s) (S02C9.smp Z' ℓ (v / a) x)) P := by
      cases s
      · exact h2.fst
      · exact h2.snd
    refine S33J2.posStable_congr h3 ?_
    filter_upwards [hpath] with x e
    funext v
    show cr (ax s) (path Z' x (invR (path ℓ x) (v / a))) = coord s (futPath γ (h x) (quantumCurve γ (h x) (ξ x)) (invR (slow κ (path ℓ x)) v))
    rw [e, S26TR6.coord_eq, invR_slow hκ, div_eq_inv_mul]
  -- the lists
  have hT := fun s => measurable_toPt γ κ hΨ (ax s)
  have hAm : ∀ s : Side, MeasurableSet ((univ : Set ℝ≥0) ×ˢ Ax (ax s)) := fun s => MeasurableSet.univ.prod (measurableSet_Ax (ax s))
  have hlist : ∀ s, (fun x => encList (F s x)) =ᵐ[P] fun x =>
      ((S02C9.pts (path Z' x) (path ℓ x)).restrict (univ ×ˢ Ax (ax s))).map (toPt γ κ Ψ (ax s)) := fun s => by
    filter_upwards [hgood, hpath] with x h2 e
    rw [e]
    exact h2.list_eq hΨ hκ s
  have hread : ∀ s : Side, Measurable fun m : Measure (ℝ≥0 × Mk) => (m.restrict (univ ×ˢ Ax (ax s))).map (toPt γ κ Ψ (ax s)) := fun s =>
    (Measure.measurable_map _ (hT s)).comp (Measure.measurable_of_measurable_coe _ fun B hB => by
      simp only [Measure.restrict_apply hB]
      exact Measure.measurable_coe (hB.inter (hAm s)))
  have hlm : ∀ s, AEMeasurable (fun x => encList (F s x)) P := fun s =>
    ((hread s).comp_aemeasurable hS.aem).congr (hlist s).symm
  have hR : ∀ s, ∀ᵐ l ∂volume.restrict (Ioi (0 : ℝ)), (coneExc σ (Sk26t.corr γ) (jumpVec s l)).map (fun q => (Ψ q).disk γ) = rootedAt γ l :=
    fun s => MoT.S26TR15.n26_Tr15a hγ hSm s hdec'
  have hlP : ∀ s, IsPoisson (fun x => encList (F s x)) (lineInt hγ) P := fun s => by
    have h2 := POIA.isPoisson_map (POIA.isPoisson_restrict hS.hn (hAm s)) (hT s)
    rw [intensity hγ hσ hρ hp hpol hκ hκc hΨ s (hR s)] at h2
    exact POIA.isPoisson_of_identDistrib h2 (IdentDistrib.of_ae_eq ((hread s).comp_aemeasurable hS.aem) (hlist s).symm)
  have hdis : Disjoint ((univ : Set ℝ≥0) ×ˢ Ax (ax .left)) (univ ×ˢ Ax (ax .right)) :=
    disjoint_left.2 fun x h1 h2 => h1.2.1.ne' h2.2.2
  have hind : IndepFun (fun x => encList (F .left x)) (fun x => encList (F .right x)) P :=
    ((POIA.indepFun_restrict hS.hn hS.aem (hAm .left) (hAm .right) hdis).comp (Measure.measurable_map _ (hT .left))
      (Measure.measurable_map _ (hT .right))).congr (hlist .left).symm (hlist .right).symm
  -- the law
  have hL := law_of_list hγ (hst .left) (hlm .left) (hlP .left)
  have hRr := law_of_list hγ (hst .right) (hlm .right) (hlP .right)
  refine ⟨κ, hκ, ℓ, hgap, hL.1.prodMk hRr.1, ?_⟩
  have h2 := (indepFun_iff_map_prod_eq_prod_map_map hL.1 hRr.1).1 (indep_of_list hγ (hst .left) (hst .right) hind)
  rw [hL.2, hRr.2] at h2
  exact h2

end MoT.S27CD
