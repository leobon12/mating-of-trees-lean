import MoT.S25FL3B
import MoT.S25BRC

/-!
# 25.Fl3: the chord has no quantum area, a filling interval lasts the area of its component

Text `38-flats` 88-97.

The filling of a bead determines its chord by one Borel map of chains (`S25BRB.n25_Fl2_read`), so the half with its chords has the law of the wedge
with independent critical chords; there the chord misses each prescribed point (`n35_4`), and Tonelli applies (`crit_null`). The boundary
of the bead is on the cut at the time `a`, which is null by 17.N17.3. The rest is the occupation formula (`occupation`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL3

open MoT.Sfc MoT.For MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- A block can be put into the list of its half. -/
theorem put_block {h : PlaneField} {c : Contour} {a : ℝ} {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c a .right r) {D : Region}
    {p : Dec hWin 1} (hD : IsComp (openHalf c a) D) (hp : Sfc.IsBlock γ h (outward c a .right) D p) :
    ∃ r' n l, IsHalf γ h c a .right r' ∧ r' n = some (l, p) := by
  obtain ⟨V, h1, h2⟩ := hr
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := h2 D hD
  refine ⟨Function.update r n (some ((outward c a .right).firstIn (V n), p)), n, _, ⟨V, fun m l q hm => ?_, fun U hU => ?_⟩,
    Function.update_self _ _ _⟩
  · by_cases hmn : m = n
    · subst hmn
      rw [Function.update_self] at hm
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj hm)
      exact ⟨hD, rfl, hp⟩
    · rw [Function.update_of_ne hmn] at hm
      exact h1 m l q hm
  · have hs : ∀ m, (Function.update r n (some ((outward c a .right).firstIn (V n), p)) m).isSome ↔ (r m).isSome := fun m => by
      by_cases hmn : m = n
      · subst hmn; rw [Function.update_self]; exact ⟨fun _ => hn, fun _ => rfl⟩
      · rw [Function.update_of_ne hmn]
    obtain ⟨m, ⟨hm, hVm⟩, hu⟩ := h2 U hU
    exact ⟨m, ⟨(hs m).2 hm, hVm⟩, fun m' hm' => hu m' ⟨(hs m').1 hm'.1, hm'.2⟩⟩

/-- **The chords of all beads are null**, as decorations of the actual half. -/
theorem ae_chord_null (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, ∀ D p, IsComp (openHalf (quantumCurve γ (h x) (ξ x)) a) D →
      Sfc.IsBlock γ (h x) (outward (quantumCurve γ (h x) (ξ x)) a .right) D p →
        (p.1, fun _ : Fin 1 => (inChord p).map exchange) ∈ Null γ := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨C, hCm, hClaw, -, hCr⟩ := MoT.S25BRB.n25_Fl2_read hγ
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.SkB.prop19_1 γ hγ' P h ξ hC a
  have hb : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have hprob : IsProbabilityMeasure (halfLaw γ) := by unfold halfLaw; infer_instance
  have h1 : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
    have h2 := congrArg (Measure.map Prod.snd) hlaw
    rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hb _).prodMk (hb _)), ← Measure.snd, Measure.snd_prod] at h2
    exact h2
  have h2 : ∀ᵐ x ∂P, C (beads γ (r .right x)) ∈ AllNull γ := by
    refine ae_of_ae_map (hb .right) (p := fun c => C c ∈ AllNull γ) ?_
    rw [h1]
    refine ae_of_ae_map hCm.aemeasurable (p := fun c => c ∈ AllNull γ) ?_
    rw [hClaw]
    exact (ae_map_iff (measurable_beads γ 1).aemeasurable (meas_all γ)).2 (crit_null hγ)
  filter_upwards [h2, hr, hCr P h ξ hC a, Pf.S19_N19_U.isHalf_unique γ hγ' P h ξ hC a .right] with x hx hrx hCx hux D p hD hp
  obtain ⟨r', n, l, hr', hn⟩ := put_block (hrx .right) hD hp
  rw [hux _ _ (hrx .right) hr', hCx r' hr'] at hx
  exact beads_mem.1 hx n l _ (by show (r' n).map _ = _; rw [hn]; rfl)

/-- **25.Fl3.** The chord, with the boundary of its bead, has quantum area zero; the filling interval of a component lasts the quantum area of the
component, which is positive; the occupation of the block is the quantum area on the component. -/
theorem flat_area : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        planeArea γ (h x) (pt ⁻¹' (F '' (inChord p).trace)) = 0 ∧
        ∀ V ∈ (inChord p).faces, fillStart β V < fillEnd β V ∧
          planeArea γ (h x) (pt ⁻¹' (F '' V)) = ENNReal.ofReal (fillEnd β V - fillStart β V) ∧
          (volume.restrict (Icc (fillStart β V) (fillEnd β V))).map (fun u => η.η (a + u)) =
            (planeArea γ (h x)).restrict (pt ⁻¹' (F '' V)) := by
  intro γ Ω _ hγ P h ξ hC a
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [ae_chord_null hγ P h ξ hC a, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC,
    Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC, ae_of_ae_map hC.field.1 (hC.field.2.symm ▸ good_cone hγ' (4 - γ ^ 2))]
    with x hnull hbeads hclock harea hgood
  intro η D p F o e β hb
  obtain ⟨-, -, hbeads⟩ := hbeads
  obtain ⟨-, -, -, hfr, -, ⟨T, hT, -⟩, hV⟩ := hbeads D p F o e β hb
  obtain ⟨hμ, hfacts, -, hcut⟩ := harea
  have hη : Continuous η.η := hclock.2.1.1
  have hD : pole ∉ D := by
    obtain ⟨z, -, e'⟩ := hb.bead.comp
    rw [e']
    intro hp
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hp
    exact OnePoint.coe_ne_infty w hw
  have hF : Extended F half D := hb.chart.1
  have hΓ : (inChord p).trace ⊆ closure half := (trace_sub hT).trans (trace_readIn hb.bead.trace)
  -- the chord has no area
  have hzero : planeArea γ (h x) (pt ⁻¹' (F '' (inChord p).trace)) = 0 := by
    obtain ⟨u, v, hch⟩ := hb.bead.chart
    have hconf : Conf (localCoord (F ∘ exchange)) hWin ⊤ := by
      have h1 := Lib.N13_1Fin.cc_conformal hD hch
      exact ⟨h1.1, h1.2.2.1, fun _ _ => mem_univ _⟩
    have h1 := hnull D p hb.bead.comp hb.bead.isBlock
    rw [hb.bead.field] at h1
    refine measure_mono_null (fun w hw => ?_) (measure_union_null (plane_null hγ' hgood hconf h1) (hcut a))
    obtain ⟨y, hy, hyw⟩ := hw
    by_cases hyh : y ∈ half
    · obtain ⟨z, hz, hzy⟩ : exchange y ∈ half := Lib.N16_1Fin.mob_exchange.half.mapsTo hyh
      refine Or.inl ⟨z, ⟨?_, hz⟩, ?_⟩
      · show pt z ∈ ((inChord p).map exchange).trace
        rw [Lib.N30_2Trace.trace_map _ Lib.N17_2Rev.continuous_exchange]
        exact ⟨y, hy, hzy.symm⟩
      · show value (F (exchange (pt z))) = w
        rw [show pt z = exchange y from hzy, Lib.N3_2.exchange_exchange, hyw]; rfl
    · exact Or.inr (bdry_cut hfacts hb.bead.comp hF (hΓ hy) hyh hyw.symm)
  refine ⟨hzero, fun V hVf => ?_⟩
  have hB := (hV V hVf).1
  have hVs : V ⊆ half \ (inChord p).trace := by obtain ⟨z, -, rfl⟩ := hVf; exact connectedComponentIn_subset _ _
  have hO : IsOpen (half \ (inChord p).trace) := Pf.S19_N19_U.isOpen_half.sdiff (Lib.N9_8.isClosed_trace _)
  have hVo : IsOpen V := by obtain ⟨z, -, rfl⟩ := hVf; exact hO.connectedComponentIn
  have hin : ∀ u, β u ∈ closure half := fun u => hb.inside ▸ mem_range_self u
  refine ⟨hB.lt, occupation hη hμ hF hD (I := Icc (o : ℝ) e) isClosed_Icc hin hb.lift
    (fun t ht => hb.times ▸ time_mem hb.bead.comp ht) (fun y hy => (hVs hy).1) hVo hB (fun u hu => ?_) ?_⟩
  · have hu' := (hVs hu).1
    refine ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩
    · rw [hb.before u h1.le] at hu'; exact Pf.S19_N19_U.pole_not_half hu'
    · rw [hb.after u h1.le] at hu'; exact Pf.S19_N19_U.pt_zero_not_half hu'
  · refine measure_mono_null (preimage_mono (image_mono fun y hy => ?_)) hzero
    by_contra hn
    refine hy.2 (comp_closed hO hVf hy.1 ⟨?_, hn⟩)
    by_contra hyh
    exact hn (hfr ⟨closure_mono (fun y hy => (hVs hy).1) hy.1, fun h1 => hyh (interior_subset h1)⟩)

end MoT.S25FL3
