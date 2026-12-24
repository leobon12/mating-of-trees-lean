import MoT.Pf.S19_mainDef
import MoT.Pf.S19_N19_3f
import MoT.Pf.S19_N19_3g
import MoT.S17BR1
import MoT.S19BRBA
import MoT.Sec23Records

/-!
# Joining, part J: `halvesMove`

The statement at the time `t` from the statement at the time zero, for the coupling of 17.N17.6 (`S17BR.n17_6`, proved): the pair re-rooted at `t` is, sample by
sample, a similarity of the pair of a new coupling. The lists of the halves of the new pair at the time zero (`Pf.S19_main.halvesZero`) are, with other
labels, lists of the halves of the old pair at the time `t` (`Pf.S19_N19_3.isHalf_carry`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT.Sfc MoT.S19BRB MoT.Pf.S19_N19_3 IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin

variable {γ : ℝ}

/-- The field in a chart followed by an affine map. -/
theorem chg_affine {s b : ℂ} (hs : s ≠ 0) (h : PlaneField) {F : SphereMap} {U : Region} (hF : Extended F half U) (hUp : pole ∉ U) :
    chg γ hWin (localCoord (af s b ∘ F)) h = chg γ hWin (localCoord F) (chg γ ⊤ (fun z => s * z + b) h) := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hF
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz h => hUp (h ▸ hb.mapsTo (hH z hz))
  have hval : ∀ z ∈ points hWin, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    show _ = pt (value (F (pt z)))
    rw [← hw]; rfl
  have hc : Conf (localCoord F) hWin ⊤ := by
    refine ⟨fun z hz => (hd z (hH z hz) (hfin z hz)).differentiableWithinAt, fun z hz w hw hzw => ?_, fun _ _ => trivial⟩
    have h1 : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw]; exact congrArg pt hzw
    exact OnePoint.coe_injective (hb.injOn (hH z hz) (hH w hw) h1)
  have he : EqOn (localCoord (af s b ∘ F)) (fn s b ∘ localCoord F) (points hWin) := fun z hz => coord_af (hfin z hz)
  have e1 : chg γ hWin (localCoord (af s b ∘ F)) h = chg γ hWin (fn s b ∘ localCoord F) h :=
    N21_2Fin.pullAdd_congr_window h he fun z hz => by
      show Q γ * Real.log ‖deriv _ z‖ = Q γ * Real.log ‖deriv _ z‖
      rw [he.deriv hWin.isOpen hz]
  rw [e1]
  exact (chg_comp γ (S17BR.conf_aff hs b) hc h).symm

/-- **A half carried by an affine map**: `c(t + u) = s c'(u) + b`, and `h'` is `h` in the chart `z ↦ s z + b`. -/
theorem half_affine {h h' : PlaneField} {c c' : Contour} (hc : c.proper) (hc' : c'.proper) (hF : MoT.ContourFacts c') {s b : ℂ} (hs : s ≠ 0) {t : ℝ}
    (hη : ∀ u, c.η (t + u) = s * c'.η u + b) (hh : h' = chg γ ⊤ (fun z => s * z + b) h) {e : Side} {r : RawChain (Dec hWin 1)}
    (hr : IsHalf γ h' c' 0 e r) :
    IsHalf γ h c t e (relabel (theta (outRaw c hc t e) (outRaw c' hc' 0 e)) r) ∧
      beads γ (relabel (theta (outRaw c hc t e) (outRaw c' hc' 0 e)) r) = beads γ r := by
  have hpole : ∀ U, IsComp (onSphere (win (halfImage c' 0 e))) U → pole ∉ U := by
    rintro U ⟨z, -, rfl⟩ hmem
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
    exact OnePoint.coe_ne_infty w hw
  have himg : halfImage c t e = (fun z => s * z + b) '' halfImage c' 0 e := by
    have key : ∀ S : Set ℝ, c.η '' ((fun u => t + u) '' S) = (fun z => s * z + b) '' (c'.η '' S) := fun S => by
      rw [image_image, image_image]; exact image_congr fun u _ => hη u
    cases e
    · show c.η '' Iic t = _ '' (c'.η '' Iic 0)
      rw [← key, image_const_add_Iic, add_zero]
    · show c.η '' Ici t = _ '' (c'.η '' Ici 0)
      rw [← key, image_const_add_Ici, add_zero]
  refine isHalf_carry hc hc' (Φ := ah s b hs) (fun u => ?_) ?_ (fun U hU => ?_) (fun U p hU hb hin => ?_) hr
  · by_cases hu : (u : ℝ) < 1
    · rw [outRaw_lt hc t e hu, outRaw_lt hc' 0 e hu, hη, zero_add]; rfl
    · have h1 : ∀ (d : Contour) (hd : d.proper) (t : ℝ), outRaw d hd t e u = pole := fun d hd t => ite_eq_right hu
      rw [h1, h1]; rfl
  · rw [himg]
    have h1 : interior ((fun z => s * z + b) '' halfImage c' 0 e) = (fun z => s * z + b) '' interior (halfImage c' 0 e) :=
      (((Homeomorph.mulLeft₀ s hs).trans (Homeomorph.addRight b)).image_interior _).symm
    show pt '' interior _ = _ '' (pt '' interior _)
    rw [h1, image_image, image_image]; rfl
  · obtain ⟨z, hz, hU'⟩ := id hU
    refine ⟨MoT.Pf.S19_N19_8.isOpen_of_isComp isOpen_interior hU, ?_, ?_⟩
    · obtain ⟨w, hw, rfl⟩ := hz
      obtain ⟨v, hv0, hv⟩ : ∃ v, 0 ≤ v ∧ c'.η (0 + e.sign * v) = w := by
        have hw' := interior_subset hw
        cases e
        · obtain ⟨v, hv, rfl⟩ := hw'
          exact ⟨-v, neg_nonneg.2 hv, by simp [Side.sign]⟩
        · obtain ⟨v, hv, rfl⟩ := hw'
          exact ⟨v, hv, by simp [Side.sign]⟩
      refine ⟨par v, ?_⟩
      show outRaw c' hc' 0 e (par v) ∈ U
      rw [outRaw_par hc' 0 e hv0, hv, hU']
      exact mem_connectedComponentIn ⟨w, hw, rfl⟩
    · intro h0
      have h1 : outRaw c' hc' 0 e 0 = pt (c'.η 0) := by
        rw [outRaw_lt hc' 0 e (by simp)]; congr 2; simp
      rw [h1, hU'] at h0
      obtain ⟨w, hw, hw'⟩ := connectedComponentIn_subset _ _ h0
      obtain rfl : w = c'.η 0 := OnePoint.coe_injective hw'
      have := pos_of_mem hF hw
      simp at this
  · obtain ⟨F, x, y, ⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := hb
    refine ⟨af s b ∘ F, af s b x, af s b y, ⟨extended_af hs h1, congrArg _ h2, congrArg _ h3⟩, ?_, h5, h6, h7, ?_⟩
    · rw [chg_affine hs h h1 (hpole U hU), ← hh, h4]
    · refine Eq.trans ?_ hin.symm
      rw [← h8]
      refine (N60_4Fin.map_comp ?_ ?_).symm
      · rw [h7]; exact h1.2
      · exact (af_cont hs).continuousOn

/-- The outward curve as a raw curve, a constant outside of `Gd`. -/
def rawOut (t : ℝ) (e : Side) (c : Contour) : RawCurve := if h : c ∈ Gd then outRaw c h.1 t e else ContinuousMap.const _ pole

theorem meas_rawOut (t : ℝ) (e : Side) : Measurable (rawOut t e) := by
  refine ContinuousMap.measurable_iff_eval.2 fun u => ?_
  have h : (fun c => rawOut t e c u) = fun c => if c ∈ Gd then (if (u : ℝ) < 1 then pt (c.η (t + e.sign * u / (1 - u))) else pole) else pole := by
    funext c
    unfold rawOut
    split_ifs with h1 h2
    · exact ite_eq_left h2
    · exact ite_eq_right h2
    · rfl
  rw [h]
  refine Measurable.ite meas_gd ?_ measurable_const
  split_ifs
  · exact PathMeasurable.measurable_pt.comp (Pf.S19_N19_3.meas_eval _)
  · exact measurable_const

/-- **The statement of Proposition 19.1 moves from the time zero to the time `t`.** -/
theorem halvesMove : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (h171 : let η := fun x => quantumCurve γ (h x) (ξ x)
      let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y)
    (h0 : ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ)),
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  intro Ω _ γ hγ P h ξ hC t _ _
  have := hC.prob
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := S17BR.n17_6 γ hγ P h ξ hC (fun _ => t) aemeasurable_const (indepFun_const_left _ _)
  obtain ⟨r, r1, r2, r3⟩ := Pf.S19_main.halvesZero γ hγ P h' ξ' hC'
  have key : ∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e
        (relabel (theta (rawOut t e (quantumCurve γ (h x) (ξ x))) (rawOut 0 e (quantumCurve γ (h' x) (ξ' x)))) (r e x)) ∧
      beads γ (relabel (theta (rawOut t e (quantumCurve γ (h x) (ξ x))) (rawOut 0 e (quantumCurve γ (h' x) (ξ' x)))) (r e x)) = beads γ (r e x) := by
    filter_upwards [H, r2, Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, Pf.S17_N17_3.quantum_clock γ hγ P h' ξ' hC',
      Pf.S17_N17_3.n17_3_area γ hγ P h' ξ' hC'] with x hx hr c1 c2 a2 e
    set η := quantumCurve γ (h x) (ξ x)
    set η' := quantumCurve γ (h' x) (ξ' x)
    have g1 : η ∈ Gd := ⟨c1.2.1, c1.2.2.1⟩
    have g2 : η' ∈ Gd := ⟨c2.2.1, c2.2.2.1⟩
    have hs0 : (s x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs x).ne'
    have hcu : ∀ u, η.η (t + u) = (s x : ℂ) * η'.η u + η.η t := fun u => by
      have h1 : η.η (t + u) - η.η t = (s x : ℂ) * η'.η u := congrFun (congrArg Contour.η (congrArg Prod.snd hx)) u
      rw [← h1, sub_add_cancel]
    have hfe : h' x = chg γ ⊤ (fun z => (s x : ℂ) * z + η.η t) (h x) := by
      have h1 : chg γ ⊤ (fun z => z + η.η t) (h x) = chg γ ⊤ (fun z => (s x : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst hx
      have h2 := congrArg (chg γ ⊤ (fun z : ℂ => (s x : ℂ) * z)) h1
      rw [chg_comp γ (S17BR.conf_mul (inv_ne_zero hs0)) (S17BR.conf_mul hs0), chg_comp γ (S17BR.conf_add _) (S17BR.conf_mul hs0),
        show (fun z : ℂ => (s x : ℂ)⁻¹ * z) ∘ (fun z => (s x : ℂ) * z) = id from funext fun z => inv_mul_cancel_left₀ hs0 z, chg_id] at h2
      exact h2.symm
    have e1 : rawOut t e η = outRaw η g1.1 t e := dite_eq_left g1
    have e2 : rawOut 0 e η' = outRaw η' g2.1 0 e := dite_eq_left g2
    rw [e1, e2]
    exact half_affine g1.1 g2.1 a2.2.1 hs0 hcu hfe (hr e)
  have m1 : AEMeasurable (fun x => quantumCurve γ (h x) (ξ x)) P := by
    have h2 := S17BR.pair_law hC
    have h3 := (S17BR.n17_6_meas γ hγ).1
    rw [← S17BR.pairLaw, ← h2.2] at h3
    exact h3.comp_aemeasurable h2.1
  have m2 : AEMeasurable (fun x => quantumCurve γ (h' x) (ξ' x)) P := by
    have h2 := S17BR.pair_law hC'
    have h3 := (S17BR.n17_6_meas γ hγ).1
    rw [← S17BR.pairLaw, ← h2.2] at h3
    exact h3.comp_aemeasurable h2.1
  refine ⟨fun e x => relabel (theta (rawOut t e (quantumCurve γ (h x) (ξ x))) (rawOut 0 e (quantumCurve γ (h' x) (ξ' x)))) (r e x),
    fun e => aemeasurable_relabel ((meas_rawOut t e).comp_aemeasurable m1) ((meas_rawOut 0 e).comp_aemeasurable m2) (r1 e),
    key.mono fun x hx e => (hx e).1, ?_⟩
  rw [← r3]
  exact Measure.map_congr (key.mono fun x hx => Prod.ext (hx .left).2 (hx .right).2)

end MoT.JNH
