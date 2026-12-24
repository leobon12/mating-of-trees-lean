/-
Proposition 19.1 with the statement of `MoT/SfcCone.lean`, from `fillings` (19.N19.2), `n19_1_law_of` (19.N19.1),
Theorem 15.4, with `decorationLaw` and `halvesMove` (`MoT.Pf.S19_maino`). Open: see `MoT.Pf.S19_maino`
(`MoT.Pf.S19_maino`).
-/
import MoT.SfcCone
import MoT.Anc_15_4
import MoT.Anc_15_text
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_main
import MoT.Pf.S18_N7
import MoT.Pf.S19_maino
import MoT.Pf.S19_N19_2
import MoT.Pf.S19_N19_2a
import MoT.Pf.S19_N19_2k
import MoT.Pf.S19_N19_3
import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N5_2P

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology unitInterval

namespace MoT.Pf.S19_mainA

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Proposition 19.1 -/

/-- The outward curve from the time `0` does not depend on the clock. -/
theorem outward_retime {c : Contour} (hc : c.proper) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) :
    outward (retime c τ) 0 e = outward c 0 e := by
  have hc' : (retime c τ).proper := MoT.Pf.S19_N19_3.proper_retime hc τ
  set tf : ℝ → ℝ := fun s => e.sign * τ (e.sign * s) with htf
  set tg : ℝ → ℝ := fun s => e.sign * τ.symm (e.sign * s) with htg
  have hsq : ∀ z : ℝ, e.sign * (e.sign * z) = z := fun z => by cases e <;> simp [Side.sign]
  have hfg : ∀ s, tf (tg s) = s := fun s => by simp only [htf, htg, hsq, τ.apply_symm_apply]
  have hgf : ∀ s, tg (tf s) = s := fun s => by simp only [htf, htg, hsq, τ.symm_apply_apply]
  have hmono : StrictMono tf := by
    intro a b hab
    cases e
    · have := τ.strictMono (show -b < -a by linarith)
      simp only [htf, Side.sign, neg_one_mul]
      linarith
    · simpa [htf, Side.sign] using τ.strictMono hab
  have htf0 : tf 0 = 0 := by simp [htf, h0]
  have htg0 : tg 0 = 0 := by
    have := hgf 0
    rwa [htf0] at this
  have htgmono : ∀ a b, a ≤ b → tg a ≤ tg b := fun a b hab => by
    rw [← hmono.le_iff_le, hfg, hfg]
    exact hab
  have htfnn : ∀ s, 0 ≤ s → 0 ≤ tf s := fun s hs => htf0 ▸ hmono.monotone hs
  have htgnn : ∀ s, 0 ≤ s → 0 ≤ tg s := fun s hs => htg0 ▸ htgmono 0 s hs
  have hdiv : ∀ u : I, (u : ℝ) < 1 → (0 : ℝ) ≤ (u : ℝ) / (1 - u) := fun u hu =>
    div_nonneg u.2.1 (by linarith)
  have hpar1 : ∀ s : ℝ, 0 ≤ s → (MoT.Pf.S19_N19_3.par s : ℝ) < 1 := fun s hs => by
    rw [MoT.Pf.S19_N19_3.par_coe hs, div_lt_one (by linarith)]
    linarith
  have hparm : ∀ a b : ℝ, 0 ≤ a → a ≤ b → MoT.Pf.S19_N19_3.par a ≤ MoT.Pf.S19_N19_3.par b := by
    intro a b ha hab
    show (MoT.Pf.S19_N19_3.par a : ℝ) ≤ MoT.Pf.S19_N19_3.par b
    rw [MoT.Pf.S19_N19_3.par_coe ha, MoT.Pf.S19_N19_3.par_coe (ha.trans hab),
      div_le_div_iff₀ (by linarith) (by linarith [ha.trans hab])]
    nlinarith
  set ψ : I → I := fun u => if (u : ℝ) < 1 then MoT.Pf.S19_N19_3.par (tf ((u : ℝ) / (1 - u))) else 1 with hψ
  have hψm : Monotone ψ := by
    intro u v huv
    have huv' : (u : ℝ) ≤ v := huv
    by_cases hv : (v : ℝ) < 1
    · have hu : (u : ℝ) < 1 := huv'.trans_lt hv
      simp only [hψ, if_pos hu, if_pos hv]
      refine hparm _ _ (htfnn _ (hdiv u hu)) (hmono.monotone ?_)
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · simp only [hψ, if_neg hv]
      exact unitInterval.le_one'
  have hψs : Function.Surjective ψ := by
    intro w
    by_cases hw : (w : ℝ) < 1
    · set s' : ℝ := (w : ℝ) / (1 - w) with hs'
      have hs0 : 0 ≤ s' := hdiv w hw
      have hs := htgnn s' hs0
      refine ⟨MoT.Pf.S19_N19_3.par (tg s'), ?_⟩
      have hu := hpar1 _ hs
      have hq : (MoT.Pf.S19_N19_3.par (tg s') : ℝ) / (1 - MoT.Pf.S19_N19_3.par (tg s')) = tg s' := by
        rw [MoT.Pf.S19_N19_3.par_coe hs]
        have : (1 : ℝ) + tg s' ≠ 0 := by linarith
        field_simp
        ring
      simp only [hψ, if_pos hu, hq, hfg]
      refine Subtype.ext ?_
      rw [MoT.Pf.S19_N19_3.par_coe hs0, hs']
      have : (1 : ℝ) - w ≠ 0 := by linarith
      field_simp
      ring
    · have hw1 : w = 1 := Subtype.ext (le_antisymm w.2.2 (not_lt.1 hw))
      exact ⟨1, by simp [hψ, hw1]⟩
  have hψc : Continuous ψ := hψm.continuous_of_surjective hψs
  rw [MoT.Pf.S19_N19_3.outward_eq hc', MoT.Pf.S19_N19_3.outward_eq hc]
  refine IGBlueprint.Lib.N6_3.ofRaw_comp_mono hψc hψm ?_ ?_ ?_
  · have h00 : ((0 : I) : ℝ) < 1 := by norm_num
    simp only [hψ, if_pos h00]
    refine Subtype.ext ?_
    have e0 : ((0 : I) : ℝ) / (1 - ((0 : I) : ℝ)) = 0 := by norm_num
    rw [e0, htf0, MoT.Pf.S19_N19_3.par_coe le_rfl]
    norm_num
  · simp [hψ]
  · intro u
    by_cases hu : (u : ℝ) < 1
    · have hs := htfnn _ (hdiv u hu)
      simp only [hψ, if_pos hu]
      rw [MoT.Pf.S19_N19_3.outRaw_lt hc' 0 e hu, MoT.Pf.S19_N19_3.outRaw_par hc 0 e hs]
      simp only [zero_add, retime, Function.comp_apply, htf, hsq]
    · have hu1 : u = 1 := Subtype.ext (le_antisymm u.2.2 (not_lt.1 hu))
      subst hu1
      have h11 : ¬((1 : I) : ℝ) < 1 := by norm_num
      simp only [hψ, if_neg h11]
      show MoT.Pf.S19_N19_U.outFun (retime c τ) 0 e ((1 : I) : ℝ) = MoT.Pf.S19_N19_U.outFun c 0 e ((1 : I) : ℝ)
      simp [MoT.Pf.S19_N19_U.outFun]

theorem isHalf_retime {γ : ℝ} {h : PlaneField} {c : Contour} (hc : c.proper) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) {e : Side}
    {r : RawChain (Dec hWin 1)} : IsHalf γ h (retime c τ) 0 e r ↔ IsHalf γ h c 0 e r := by
  have hhalf : halfImage (retime c τ) 0 e = halfImage c 0 e := by
    cases e
    · show (c.η ∘ τ) '' Iic 0 = c.η '' Iic 0
      rw [image_comp, τ.image_Iic, h0]
    · show (c.η ∘ τ) '' Ici 0 = c.η '' Ici 0
      rw [image_comp, τ.image_Ici, h0]
  unfold IsHalf
  rw [hhalf, outward_retime hc h0]

theorem thm154 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : MoT.Pf.S19_N1.Thm154 γ := by
  have hW : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  exact ⟨(anc_15_4 γ _ _ hγ hW hW).1, fun P _ X c hX hc => (anc_15_text_kernel γ _ _ hγ hW hW P X c hX hc).1⟩

/-- Proposition 19.1 at the time `0`. -/
theorem halvesZero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) := by
  have := hC.prob
  have hW : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨r, hr, hhalf, hlaw⟩ := MoT.Pf.S19_N19_2.fillings γ hγ P h ξ hC
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have hq : ∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) 0 e (r e x) := by
    filter_upwards [hclock, hhalf] with x hx hh e
    obtain ⟨-, hc, -, -, -, τ, -, hτ0, hξ⟩ := hx
    have := hh e
    rw [hξ] at this
    exact (isHalf_retime hc hτ0).1 this
  refine ⟨r, hr, hq, ?_⟩
  have hgood : MoT.Pf.S19_N1.RootGood γ P h ξ := by
    filter_upwards [MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0] with x hx
    have : NeZero (volume : Measure (Fin 0 → ℝ)) := by
      rw [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) (fun a => a.elim0)]
      exact ⟨Measure.dirac_ne_zero⟩
    obtain ⟨s, hs⟩ := hx.exists
    exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩
  have h191 := MoT.Pf.S19_N1.n19_1_law_of γ P h ξ hC hgood (MoT.Pf.S19_main.coneBeads γ hγ P h ξ hC) (thm154 γ hγ)
  have hfields := MoT.Pf.S19_main.halfFields γ hγ P h ξ hC
  -- the fields of the blocks
  have hfm : ∀ e, AEMeasurable (fun x => forget (r e x)) P := fun e =>
    (RawChain.measurable_map measurable_fst).comp_aemeasurable (hr e)
  have hFm : AEMeasurable (fun x e => forget (r e x)) P := AEMeasurable.of_eval hfm
  set ν := P.map (fun x e => forget (r e x)) with hν
  have : IsProbabilityMeasure ν := (Measure.isProbabilityMeasure_map_iff hFm).2 inferInstance
  have hpm : Measurable fun x : Side → RawChain HField => (plainBeads γ (x .left), plainBeads γ (x .right)) :=
    ((measurable_plainBeads γ).comp (measurable_pi_apply _)).prodMk
      ((measurable_plainBeads γ).comp (measurable_pi_apply _))
  have hνlaw : ν.map (fun x => (plainBeads γ (x .left), plainBeads γ (x .right))) =
      (wedge γ (2 - γ ^ 2 / 2)).prod (wedge γ (2 - γ ^ 2 / 2)) := by
    rw [hν, AEMeasurable.map_map_of_aemeasurable hpm.aemeasurable hFm, ← h191.2]
    refine Measure.map_congr ?_
    filter_upwards [hq, hfields] with x hx hf
    exact Prod.ext (hf .left (r .left x) (hx .left)) (hf .right (r .right x) (hx .right))
  have hdec := MoT.Pf.S19_main.decorationLaw γ hγ _ hW ν hνlaw
  change _ = (halfLaw γ).prod (halfLaw γ) at hdec
  rw [← hdec]
  -- the law of the decorated blocks
  have hξ : AEMeasurable ξ P := hC.curve.1
  have hw : AEMeasurable (fun x => rootWalks (γ ^ 2) (ξ x)) P :=
    (MoT.Pf.S19_N19_2.rootWalks_spec (flowing_sq hγ)).1.comp_aemeasurable hξ
  set A := fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x)) with hA
  set B := fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x)) with hB
  have hAm : AEMeasurable A P := (hC.field.1.prodMk hw).prodMk hFm
  have hbm : AEMeasurable (fun x e => beads γ (r e x)) P :=
    AEMeasurable.of_eval fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have hBm : AEMeasurable B P := (hC.field.1.prodMk hw).prodMk hbm
  set fl : Measure (Side × ℕ → Fin 1 → Curve) := Measure.infinitePi fun _ : Side × ℕ => fillLaw γ with hfl
  set D := fun (q : (Side → RawChain HField) × (Side × ℕ → Fin 1 → Curve)) (e : Side) =>
    beads γ (attach (q.1 e, fun n => q.2 (e, n))) with hD
  have hDm : Measurable D := by
    refine Measurable.of_eval fun e => (measurable_beads γ 1).comp ?_
    refine MoT.Pf.S19_N19_2.measurable_attach (w := fun q : (Side → RawChain HField) × (Side × ℕ → Fin 1 → Curve) =>
      q.1 e) ((measurable_pi_apply e).comp measurable_fst) ?_
    exact Measurable.of_eval fun n => (measurable_pi_apply (e, n)).comp measurable_snd
  have hmain : P.map (fun x e => beads γ (r e x)) = (ν.prod fl).map D := by
    have h1 : P.map (fun x e => beads γ (r e x)) = (P.map B).map Prod.snd := by
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hBm]
      rfl
    have h2 : (P.map B) = ((P.map A).prod fl).map (fun q => (q.1.1, D (q.1.2, q.2))) := hlaw
    have hm2 : Measurable fun q : ((PlaneField × Curve × Curve) × (Side → RawChain HField)) ×
        (Side × ℕ → Fin 1 → Curve) => (q.1.1, D (q.1.2, q.2)) :=
      (measurable_fst.comp measurable_fst).prodMk
        (hDm.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
    have h3 : ν.prod fl = ((P.map A).prod fl).map (Prod.map Prod.snd id) := by
      have e1 : ν = (P.map A).map Prod.snd := by
        rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable hAm]
        rfl
      have : IsProbabilityMeasure (P.map A) := (Measure.isProbabilityMeasure_map_iff hAm).2 inferInstance
      rw [e1, ← Measure.map_prod_map _ _ measurable_snd measurable_id, Measure.map_id]
    rw [h1, h2, Measure.map_map measurable_snd hm2, h3, Measure.map_map hDm (measurable_snd.prodMap measurable_id)]
    rfl
  have hpair : Measurable fun f : Side → Chain (DBead γ 1) => (f .left, f .right) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have h4 : P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) =
      (P.map (fun x e => beads γ (r e x))).map (fun f => (f .left, f .right)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hpair.aemeasurable hbm]
    rfl
  rw [h4, hmain, Measure.map_map hpair hDm]
  rfl

theorem prop19_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    ∃ r : Side → Ω → RawChain (Dec hWin 1), (∀ e, AEMeasurable (r e) P) ∧
      (∀ᵐ x ∂P, ∀ e, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e (r e x)) ∧
      P.map (fun x => (beads γ (r .left x), beads γ (r .right x))) = (halfLaw γ).prod (halfLaw γ) :=
  MoT.Pf.S19_main.halvesMove γ hγ P h ξ hC t (MoT.Pf.S17_main.thm17_1 γ hγ P h ξ hC t) (halvesZero γ hγ P h ξ hC)

/-! ### The statements are those of `MoT/SfcCone.lean` -/

example : type_of% @MoT.Sfc.prop19_1 := @prop19_1

end MoT.Pf.S19_mainA
