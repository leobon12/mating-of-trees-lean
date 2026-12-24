/-
Theorem 17.1, Lemma 18.1, Proposition 19.1, Lemma 19.2 (both forms) and Theorem 19.3, with the statements of
`MoT/SfcCone.lean`, assembled from the typed pieces. The clauses without a piece are in `MoT.Pf.S19_maino`.

* 17.1: from 17.N17.6 (`invariance`, `Z_law`, `reroot_eq`); no open statement is used here.
* 18.1: `goodWalks` (18.N7) and `n18_7m_of`; open: `jointWalkLength`.
* 19.1: `fillings` (19.N19.2), `n19_1_law_of` (19.N19.1) and Theorem 15.4; open: `coneBeads`, `halfFields`,
  `decorationLaw`, `halvesMove`.
* 19.2: `MoT.Pf.S19_N5.lemma19_2_one`; for one bead, `increment_add` and `readingMeasurable`.
* 19.3: `S19_N7.thm19_3`.
-/
import MoT.SfcCone
import MoT.Anc_15_4
import MoT.Anc_15_text
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N17_6
import MoT.Pf.S18_N7
import MoT.Pf.S19_maino
import MoT.Pf.S19_N19_2
import MoT.Pf.S19_N19_2a
import MoT.Pf.S19_N19_2k
import MoT.Pf.S19_N19_3
import MoT.Pf.S19_N5a
import MoT.Pf.S19_N7
import MoT.Pf.S19_N5
import IGBlueprint.Lib.N25_6CurveRead
import IGBlueprint.Lib.N32_3FinMe
import IGBlueprint.Lib.N6_3Cut
import IGBlueprint.Lib.N5_2P

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory IGBlueprint
open scoped Real ENNReal NNReal Topology unitInterval

namespace MoT.Pf.S19_main

open MoT MoT.Sfc MoT.Anc MoT.S19

variable {Ω : Type} [MeasurableSpace Ω]

/-! ### Theorem 17.1 -/

theorem loop_dilate {c : Contour} (hc : c.proper) {a : ℂ} (ha : a ≠ 0) :
    loop (dilate a⁻¹ c) = (loop c).map (atInfinity (mulChart a⁻¹)) := by
  have hg : Continuous (atInfinity (mulChart a⁻¹)) := by
    have e : atInfinity (mulChart a⁻¹) =
        (Homeomorph.onePointCongr (Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha)) : Sph → Sph) := by
      funext z
      rfl
    rw [e]
    exact Homeomorph.continuous _
  have hF : ContinuousOn (fun u : ℝ => if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (Real.log (u / (1 - u)))) else pole)
      unitInterval := by
    rw [continuousOn_iff_continuous_restrict]
    exact (MoT.Pf.S19_N19_3.loopRaw c hc).continuous
  unfold loop
  rw [IGBlueprint.Lib.N5_2.map_ofFun hF hg]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  simp only [Function.comp_apply]
  split_ifs with hu
  · rfl
  · rfl

theorem thm17_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    let X := fun x => onSphere₁ γ (h x) (η x)
    let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
    AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y := by
  intro η X Y
  obtain ⟨hZm, hZ⟩ := MoT.Pf.S17_N17_6.Z_law hγ hC
  have hinv := MoT.Pf.S17_N17_6.invariance hγ hC t
  set μ := (MoT.Pf.S17_N17_6a.pairLaw γ).map (MoT.Pf.S17_N17_6.qp γ) with hμ
  set Z := fun x => (h x, η x) with hZdef
  change AEMeasurable Z P at hZm
  change P.map Z = μ at hZ
  have hclock := MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC
  have hprop : ∀ᵐ x ∂P, (η x).proper ∧ Function.Surjective (η x).η := by
    filter_upwards [hclock] with x hx
    exact ⟨hx.2.1, hx.2.2.1⟩
  have hprμ : ∀ᵐ p ∂μ, p.2.proper := by
    have h1 : ∀ᵐ p ∂μ, p.2 ∈ IGBlueprint.Lib.N32_3Fin.Gd := by
      rw [← hZ, ae_map_iff hZm (p := fun p => p.2 ∈ IGBlueprint.Lib.N32_3Fin.Gd)
        (measurable_snd IGBlueprint.Lib.N32_3Fin.meas_gd)]
      exact hprop
    exact h1.mono fun p hp => hp.1
  set F : PlaneField × Contour → DSphere γ 1 := fun p => DSphere.mk γ (p.1, fun _ => loop p.2) with hFdef
  have hloop : AEMeasurable (fun p : PlaneField × Contour => loop p.2) μ := by
    refine IGBlueprint.Lib.N25_6.aemeasurable_curve_ofFun (P := μ)
      (f := fun p u => if u ∈ Ioo (0 : ℝ) 1 then pt (p.2.η (Real.log (u / (1 - u)))) else pole) ?_ ?_
    · filter_upwards [hprμ] with p hp
      exact (MoT.Pf.S19_N19_3.loopRaw p.2 hp).continuous
    · intro u
      by_cases hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1
      · simp only [if_pos hu]
        exact (OnePoint.continuous_coe.measurable.comp
          ((IGBlueprint.Lib.N32_2Fin.meas_eval _).comp measurable_snd)).aemeasurable
      · simp only [if_neg hu]
        exact aemeasurable_const
  have hF : AEMeasurable F μ := by
    refine (DSphere.measurable_mk γ 1).comp_aemeasurable (measurable_fst.aemeasurable.prodMk ?_)
    exact AEMeasurable.of_eval fun _ => hloop
  have hXF : X = F ∘ Z := rfl
  have hX : AEMeasurable X P := by
    rw [hXF]
    exact (hZ ▸ hF).comp_aemeasurable hZm
  have hΦ : MeasurePreserving (MoT.Pf.S17_N17_6.Phi γ t) μ μ := hinv
  have hFΦ : AEMeasurable (F ∘ MoT.Pf.S17_N17_6.Phi γ t) μ :=
    AEMeasurable.comp_aemeasurable (by rw [hΦ.map_eq]; exact hF) hΦ.measurable.aemeasurable
  have hY0 : Y =ᵐ[P] (F ∘ MoT.Pf.S17_N17_6.Phi γ t) ∘ Z := by
    filter_upwards [hprop] with x hx
    have hr : (reroot (η x) t).proper := MoT.Pf.S19_N19_3.proper_reroot hx.1 t
    have he := MoT.Pf.S17_N17_6.reroot_eq γ t (Z x)
    set a : ℂ := (Real.exp (MoT.Pf.S17_N17_6.sig γ t (Z x)) : ℂ) with ha
    have ha0 : a ≠ 0 := by
      rw [ha]
      exact_mod_cast (Real.exp_pos _).ne'
    show Y x = F (MoT.Pf.S17_N17_6.Phi γ t (Z x))
    rw [← he]
    refine (DSphere.mk_eq_iff γ _ _).2 ⟨a, ha0, ?_⟩
    refine Prod.ext rfl (funext fun _ => ?_)
    exact loop_dilate hr ha0
  have hY : AEMeasurable Y P := by
    refine AEMeasurable.congr ?_ hY0.symm
    exact (hZ ▸ hFΦ).comp_aemeasurable hZm
  have hF' : AEMeasurable F (P.map Z) := by rw [hZ]; exact hF
  have hFΦ' : AEMeasurable (F ∘ MoT.Pf.S17_N17_6.Phi γ t) (P.map Z) := by rw [hZ]; exact hFΦ
  refine ⟨hX, hY, ?_⟩
  rw [Measure.map_congr hY0, hXF, ← AEMeasurable.map_map_of_aemeasurable hFΦ' hZm,
    ← AEMeasurable.map_map_of_aemeasurable hF' hZm, hZ,
    ← AEMeasurable.map_map_of_aemeasurable (by rw [hΦ.map_eq]; exact hF) hΦ.measurable.aemeasurable,
    hΦ.map_eq]

/-! ### Lemma 18.1 -/

theorem hasWalkLength_of {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) {t : ℝ}
    (ht : t ∈ S) (i : Side) : MoT.Pf.S18_N7m.HasWalkLength γ h c t i :=
  ⟨(hG.ends t ht i).2.1, _, (hG.common t ht i).1⟩

theorem lemma18_1 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    (∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, GoodWalks γ (h x) (η x) (markTimes (η x) z ∪ range T ∪ range s)) ∧
      (∀ t i, AEMeasurable (fun x => (walk (γ^2) (η x) t i, wallLen γ (h x) (walk (γ^2) (η x) t i))) P) ∧
      ∀ i, AEMeasurable (fun p : Ω × ℝ =>
        (walk (γ^2) (η p.1) p.2 i, wallLen γ (h p.1) (walk (γ^2) (η p.1) p.2 i))) (P.prod volume) := by
  intro η
  refine ⟨MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC z T n,
    MoT.Pf.S18_N7m.n18_7m_of γ hγ P h ξ hC ⟨fun t i => ?_, jointWalkLength γ hγ P h ξ hC⟩⟩
  filter_upwards [MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC (fun _ => 0) (fun _ => t) 0] with x hx
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := by
    rw [volume_pi, Measure.pi_of_empty (fun _ : Fin 0 => (volume : Measure ℝ)) (fun a => a.elim0)]
    exact ⟨Measure.dirac_ne_zero⟩
  obtain ⟨s, hs⟩ := hx.exists
  exact hasWalkLength_of hs (Or.inl (Or.inr ⟨0, rfl⟩)) i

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
  have h191 := MoT.Pf.S19_N1.n19_1_law_of γ P h ξ hC hgood (coneBeads γ hγ P h ξ hC) (thm154 γ hγ)
  have hfields := halfFields γ hγ P h ξ hC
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
  have hdec := decorationLaw γ hγ _ hW ν hνlaw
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
  halvesMove γ hγ P h ξ hC t (thm17_1 γ hγ P h ξ hC t) (halvesZero γ hγ P h ξ hC)

/-! ### Lemma 19.2 -/

theorem lemma19_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  obtain ⟨g, hg, H⟩ := MoT.Pf.S19_N5.lemma19_2_one γ hγ e u hu
  exact ⟨g, hg, H P h ξ hC a⟩

/-- One bead of a half can be replaced by any other chart of it. -/
theorem isHalf_update {γ : ℝ} {h : PlaneField} {c : Contour} {t : ℝ} {e : Side} {r : RawChain (Dec hWin 1)}
    (hr : IsHalf γ h c t e r) {V : Region} (hV : IsComp (onSphere (win (halfImage c t e))) V) {p : Dec hWin 1}
    (hp : IsBlock γ h (outward c t e) V p) :
    ∃ (n : ℕ) (r' : RawChain (Dec hWin 1)), IsHalf γ h c t e r' ∧ r' n = some ((outward c t e).firstIn V, p) := by
  obtain ⟨W, h1, h2⟩ := hr
  obtain ⟨n, ⟨hn, hWn⟩, -⟩ := h2 V hV
  set r' := Function.update r n (some ((outward c t e).firstIn V, p)) with hr'
  have hsome : ∀ m, (r' m).isSome = (r m).isSome := by
    intro m
    by_cases hm : m = n
    · subst hm
      simp only [hr', Function.update_self, Option.isSome_some, hn]
    · simp only [hr', Function.update_of_ne hm]
  refine ⟨n, r', ⟨W, ?_, ?_⟩, by simp [hr']⟩
  · intro m l q hm
    by_cases hmn : m = n
    · subst hmn
      simp only [hr', Function.update_self, Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl⟩ := hm
      rw [hWn]
      exact ⟨hV, rfl, hp⟩
    · simp only [hr', Function.update_of_ne hmn] at hm
      exact h1 m l q hm
  · intro U hU
    simp only [hsome]
    exact h2 U hU

theorem lemma19_2_bead (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
          ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
            ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
              coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) := by
  obtain ⟨F, hF, H⟩ := readingMeasurable γ hγ
  refine ⟨fun e p => (F e .left p, F e .right p), fun e => (hF e .left).prodMk (hF e .right), fun a e => ?_⟩
  obtain ⟨r, -, hr, -⟩ := prop19_1 γ hγ P h ξ hC a
  have hG := (lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => a) 2).1
  filter_upwards [H P h ξ hC a e, hr, hG] with x hx hrx hGx
  intro η V p hV hp
  obtain ⟨n, r', hr', hn⟩ := isHalf_update (hrx e) hV hp
  -- the walks at the two times
  have hτ : ∀ᵐ q : ℝ × ℝ, GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
      (markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪ range (fun _ : ℕ => a) ∪
        range ![a + e.sign * q.1, a + e.sign * q.2]) := by
    have haff : MeasurePreserving (fun u : ℝ => a + e.sign * u) volume volume := by
      refine (measurePreserving_add_left volume a).comp ?_
      cases e
      · have : (HMul.hMul Side.left.sign : ℝ → ℝ) = Neg.neg := funext fun u => by simp [Side.sign]
        rw [this]
        exact Measure.measurePreserving_neg (volume : Measure ℝ)
      · have : (HMul.hMul Side.right.sign : ℝ → ℝ) = id := funext fun u => by simp [Side.sign]
        rw [this]
        exact MeasurePreserving.id (volume : Measure ℝ)
    have h2 : MeasurePreserving (fun q : ℝ × ℝ => ![a + e.sign * q.1, a + e.sign * q.2]) volume volume := by
      have h3 := (volume_preserving_finTwoArrow ℝ).symm
      have h4 := h3.comp (haff.prod haff)
      exact h4
    exact h2.quasiMeasurePreserving.ae hGx
  have h1 : ∀ i : Side, ∀ᵐ u : ℝ, 0 < u → pt (η.η (a + e.sign * u)) ∈ V →
      increment γ (h x) η i a (a + e.sign * u) =
        F e i (DBead.mk γ p, filledIn γ (h x) η a e V u) - (prefixLen γ (forget r') (e.select i.opp i) n).toReal :=
    fun i => hx r' hr' n _ p V hn hV rfl hp i
  have hall : ∀ᵐ u : ℝ, ∀ i : Side, 0 < u → pt (η.η (a + e.sign * u)) ∈ V →
      increment γ (h x) η i a (a + e.sign * u) =
        F e i (DBead.mk γ p, filledIn γ (h x) η a e V u) - (prefixLen γ (forget r') (e.select i.opp i) n).toReal := by
    filter_upwards [h1 .left, h1 .right] with u hl hr i
    cases i
    exacts [hl, hr]
  filter_upwards [hτ, (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := volume)).ae hall,
    (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := volume)).ae hall] with q hq hq1 hq2
  intro p1 p2 m1 m2 i
  have ha : a ∈ markTimes (quantumCurve γ (h x) (ξ x)) (fun _ => 0) ∪ range (fun _ : ℕ => a) ∪
      range ![a + e.sign * q.1, a + e.sign * q.2] := Or.inl (Or.inr ⟨0, rfl⟩)
  have hadd := MoT.Pf.S19_N5a.increment_add hq (s := a) (t := a + e.sign * q.1) (u := a + e.sign * q.2) ha
    (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩) i
  have e1 := hq1 i p1 m1
  have e2 := hq2 i p2 m2
  change increment γ (h x) η i a (a + e.sign * q.2) =
    increment γ (h x) η i a (a + e.sign * q.1) + increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) at hadd
  have hc : ∀ (w : DBead γ 1 × ℝ), coord i (F e .left w, F e .right w) = F e i w := fun w => by cases i <;> rfl
  rw [hc, hc]
  linarith

/-! ### Theorem 19.3 -/

theorem thm19_3 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    type_of% (MoT.Sfc.thm19_3 γ hγ) :=
  MoT.Pf.S19_N7.thm19_3 γ hγ

/-! ### The statements are those of `MoT/SfcCone.lean` -/

example : type_of% @MoT.Sfc.thm17_1 := @thm17_1
example : type_of% @MoT.Sfc.lemma18_1 := @lemma18_1
example : type_of% @MoT.Sfc.prop19_1 := @prop19_1
example : type_of% @MoT.Sfc.lemma19_2 := @lemma19_2
example : type_of% @MoT.Sfc.lemma19_2_bead := @lemma19_2_bead
example : type_of% @MoT.Sfc.thm19_3 := @thm19_3

end MoT.Pf.S19_main
