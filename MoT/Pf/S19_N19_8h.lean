import MoT.Pf.S19_N19_8fill

/-!
# 19.N19.8: the filling of a component starts once

Almost surely, for every component of either half at time `0` and every chart of it with a filling `b`, the filling is
at `0` at time `0` only. It is the middle clause of the goodness of a bead: the proof repeats the inner step of
`S19_N19_8fill.n19_8_filling`, which shows that the filling is a dilation of a good curve.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint MoT MoT.Sfc IGBlueprint.Lib.N36_2Fin

namespace MoT.Pf.S19_N19_8h

open MoT.Pf.S19_N19_8f MoT.Pf.S19_N19_8fill

theorem n19_8_startOnce (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → b.times (pt 0) = {0} := by
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.Pf.S19_N19_2.fillings γ hγ P h ξ hC
  have hk : flowing (γ ^ 2) := ⟨pow_pos hγ.1 2, by nlinarith [hγ.1, hγ.2]⟩
  have hZ : AEMeasurable (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) P := by
    refine (hC.field.1.prodMk ?_).prodMk (aemeasurable_pi_iff.2 fun e => ?_)
    · exact (MoT.Pf.S19_N19_2.rootWalks_spec hk).1.comp_aemeasurable hC.curve.1
    · exact (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have hgood := beads_good γ hγ P h ξ hC r hZ hlaw
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs, hr, hgood] with x hx hbx hrx hgx
  intro η e V f b hV hb
  obtain ⟨-, hp, hs, -, -, τ, -, hτ0, hξ⟩ := hx
  have hbη : ∀ s t : ℝ, s < t → ∃ z, ∃ ρ > 0, η.η ⁻¹' Metric.ball z ρ ⊆ Ioo s t := by
    intro s t hst
    obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm s) (τ.symm t) (τ.symm.strictMono hst)
    refine ⟨z, ρ, hρ, fun u hu => ?_⟩
    have h1 : τ.symm u ∈ Ioo (τ.symm s) (τ.symm t) := by
      refine hsub ?_
      show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
      rw [hξ]
      show η.η (τ (τ.symm u)) ∈ Metric.ball z ρ
      rw [τ.apply_symm_apply]
      exact hu
    exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩
  have eA : outward (ξ x) 0 e = outward η 0 e := by rw [hξ]; exact outward_retime η hp τ hτ0 e
  have eW : halfImage (ξ x) 0 e = halfImage η 0 e := by rw [hξ]; exact past_retime η τ hτ0 e
  obtain ⟨Vs, h1, h2⟩ := hrx e
  obtain ⟨n, ⟨hn, hVn⟩, -⟩ := h2 V (by rw [eW]; exact hV)
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨-, -, hbl⟩ := h1 n l p hlp
  rw [hVn, eA] at hbl
  have hpg : Good (p.2 0) := hgx e n l p hlp
  have hpole : pole ∉ V := by
    obtain ⟨z, -, hz⟩ := hV
    intro hmem
    rw [hz] at hmem
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
    exact OnePoint.coe_ne_infty w hw
  have htrace := MoT.Pf.S19_N19_U.trace_inBlock hbl
  have hent := MoT.Pf.S19_N19_U.enters_inBlock hp hs hbη 0 e htrace
  obtain ⟨f', x', y', hf', -, p0, p1, pt', pm⟩ := hbl
  obtain ⟨⟨x₁, y₁, hf⟩, b0, b1, bt, bm⟩ := hb
  obtain ⟨v, hv, -, hbv⟩ := MoT.Pf.S19_N19_U.chart_unique hf'.1 hf.1 hpole p0 p1 pt' b0 b1 bt
    (pm.trans bm.symm) (fun G hG => hent G (hG.trans bm))
  have hbg : Good b := by
    rw [hbv, dil_mulChart]
    exact good_dil (inv_pos.2 hv) hpg
  exact hbg.2.1

end MoT.Pf.S19_N19_8h
