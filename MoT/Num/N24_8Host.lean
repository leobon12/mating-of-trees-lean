import MoT.Num.N24_8View
import IGBlueprint.Lib.N72_6FinFibTrn

/-!
# 24.8: the two views of a disk host

For a host `E` with ends `a`, `b` the view `B` is the chart `E.f` (the end `b` is at infinity) with the word `bare.complement K` and the field `exchangeSigned K g`; the view `A` is
`E.f ∘ exchange` (the end `a` is at infinity) with the word `bare` and the field `g`. Both views read the same field `nrm E K W g` of the disk (`rdA`, `rdB`), and the arm `DiskHost.arm`
is the image of the stopped arm in both views (`armA`, `armB`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_8

variable {E : DiskHost} {K : ℝ} {W : Window} {g : HField}

/-- The inverse chart of the view `A`. -/
def ivA (E : DiskHost) : ℂ → ℂ := fun w => -(E.back w)⁻¹

/-- The lift of the view `A`. -/
def liA (E : DiskHost) : ℂ → ℝ := fun w => E.α w + π - 2 * (E.back w).arg

theorem viewB (h : E.Valid) : Vw E.f E.back E.α 0 :=
  ⟨h.chart.1.1, h.chart.2, (N49_2Fin.chart_ext h.chart.1.1).2.2.2.2.1, h.lift.1, fun z hz => by rw [add_zero]; exact h.lift.2 z hz⟩

theorem argOf_self {z : ℂ} (hz : z ≠ 0) : ArgOf z.arg z := ⟨hz, by unfold cis; exact (Complex.norm_mul_exp_arg_mul_I z).symm⟩

theorem exch_half {x : Sph} (hx : x ∈ half) : exchange x ∈ half := by
  obtain ⟨z, hz, rfl⟩ := hx
  rw [N59_2Fin.exchange_of_ne (N7_1F.ne_zero_of_mem hz)]; exact ⟨_, N57_2Fin.neg_inv_mem hz, rfl⟩

theorem ext_exch {f : SphereMap} {V : Region} (h : Extended f half V) : Extended (f ∘ exchange) half V := by
  let S : Sph ≃ₜ Sph := ⟨⟨exchange, exchange, N3_2.exchange_exchange, N3_2.exchange_exchange⟩, N17_2Rev.continuous_exchange, N17_2Rev.continuous_exchange⟩
  have hS : S '' half = half := by
    refine Subset.antisymm ?_ fun x hx => ⟨exchange x, exch_half hx, N3_2.exchange_exchange x⟩
    rintro _ ⟨x, hx, rfl⟩; exact exch_half hx
  refine HydroBdry.extended_comp (S := S) h hS HydroBdry.isRegion_half' fun z hz => ?_
  obtain ⟨y, hy, e⟩ := hz
  obtain rfl : y = z := OnePoint.coe_injective e
  have hy0 : y ≠ 0 := N7_1F.ne_zero_of_mem hy
  refine ⟨-y⁻¹, N59_2Fin.exchange_of_ne hy0, ?_⟩
  refine ((differentiableAt_inv hy0).neg).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hy0] with v hv
  show value (exchange (pt v)) = _
  rw [N59_2Fin.exchange_of_ne hv]; rfl

theorem back_up (h : E.Valid) {w : ℂ} (hw : w ∈ points dWin) : E.back w ∈ H := (viewB h).gb.mapsTo hw

theorem viewA (h : E.Valid) : Vw (E.f ∘ exchange) (ivA E) (liA E) (-π) := by
  have hB := viewB h
  refine ⟨ext_exch h.chart.1.1, h.chart.2.comp (N7_1C.exchange_injective.injOn) N43_3Fin.maps_exchange, fun z hz => ?_, ?_, fun z hz => ?_⟩
  · have h1 : localCoord (E.f ∘ exchange) z = localCoord E.f (-z⁻¹) := by
      show value (E.f (exchange (pt z))) = value (E.f (pt (-z⁻¹)))
      rw [N59_2Fin.exchange_of_ne (N7_1F.ne_zero_of_mem hz)]
    rw [h1]
    show -(E.back _)⁻¹ = z
    rw [hB.inv _ (N57_2Fin.neg_inv_mem hz)]; exact neg_inv_neg_inv z
  · exact (hB.cont.add continuousOn_const).sub (continuousOn_const.mul (N57_2Fin.arg_contH.comp hB.gd.continuousOn fun w hw => back_up h hw))
  · have h0 : E.back z ≠ 0 := N7_1F.ne_zero_of_mem (back_up h hz)
    have h1 : HasDerivAt E.back (deriv E.back z) z := ((hB.gd z hz).differentiableAt (dWin.isOpen.mem_nhds hz)).hasDerivAt
    have h2 : deriv (ivA E) z = deriv E.back z / E.back z / E.back z := by
      have h3 : HasDerivAt (ivA E) (-(-deriv E.back z / E.back z ^ 2)) z := (h1.inv h0).neg
      rw [h3.deriv]; field_simp
    rw [h2]
    have h4 := argOf_div (argOf_div (h.lift.2 z hz) (argOf_self h0)) (argOf_self h0)
    rwa [show E.α z - (E.back z).arg - (E.back z).arg = liA E z + -π by unfold liA; ring] at h4

/-- Minus the restriction of the field. -/
def nrm (E : DiskHost) (K : ℝ) (W : Window) (g : HField) : Fld W := -restrictField W (E.field K g)

theorem out_exch (K : ℝ) (g : HField) : centeredOut (dual K) (exchangeSigned K g) = -g := by
  rw [N67_1Fin.centered_eq]
  unfold exchangeSigned
  rw [neg_neg, N43_3Fin.exch_exch]

theorem rdB (h : E.Valid) (hK : 0 < K) (hW : W ≤ dWin) (g : HField) : Rd (dual K) W E.back E.α (centeredOut (dual K) (exchangeSigned K g)) (nrm E K W g) := by
  have hB := viewB h
  have hc : ContinuousOn (fun z => -chi K * E.α z) (points dWin) := continuousOn_const.mul hB.cont
  unfold Rd nrm
  have h1 : restrictField W (E.field K g) = pullAdd W E.back (fun z => -chi K * E.α z) g :=
    N21_2.restrictField_pullAdd (U := hWin) hW hB.gd hB.gb.injOn hB.gb.mapsTo hc g
  rw [h1, N72_6Fin.Fib.neg_pull (U := hWin) (hB.gd.mono hW) (hB.gb.injOn.mono hW) (hB.gb.mapsTo.mono_left hW) (hc.mono hW), out_exch]
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _
  show -(-chi K * E.α z) = -chi (dual K) * E.α z
  rw [N72_10.chi_dual_eq_neg hK]; ring

theorem rdA (h : E.Valid) (hK : 0 < K) (hW : W ≤ dWin) (g : HField) : Rd (dual K) W (ivA E) (liA E) (centeredOut (dual K) g) (nrm E K W g) := by
  have hB := viewB h
  have h1 := rdB h hK hW g
  unfold Rd at h1 ⊢
  have h2 : centeredOut (dual K) (exchangeSigned K g) = exchangeField (dual K) (centeredOut (dual K) g) := by
    rw [N67_1Fin.exch_signed K g, N43_3Fin.exch_exch]
  have hc : ContinuousOn (fun z : ℂ => 2 * chi (dual K) * z.arg - period (dual K) / 2) H := (continuousOn_const.mul N57_2Fin.arg_contH).sub continuousOn_const
  rw [h1, h2]
  unfold exchangeField
  rw [N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (f := fun z => -z⁻¹) (a := fun z => 2 * chi (dual K) * z.arg - period (dual K) / 2) (b := fun v => -chi (dual K) * E.α v)
    N7_1F.differentiableOn_J N7_1F.injOn_J N7_1F.mapsTo_J hc (hB.gd.mono hW) (hB.gb.injOn.mono hW) (hB.gb.mapsTo.mono_left hW) (continuousOn_const.mul (hB.cont.mono hW))]
  refine N14_1.pullAdd_congrOn (fun _ _ => rfl) (fun z _ => ?_) _
  show 2 * chi (dual K) * (E.back z).arg - period (dual K) / 2 + -chi (dual K) * E.α z = -chi (dual K) * (E.α z + π - 2 * (E.back z).arg)
  unfold period; ring

/-! ### The arms -/

theorem armA {s : Side} {z : ℂ} (h : E.Valid) (hs : ((stoppedArm K .bare (E.back z) g s.opp).map exchange).trace ⊆ closure half) :
    E.arm K s z g = ((stoppedArm K .bare (-(ivA E z)⁻¹) g s.opp).map exchange).map (E.f ∘ exchange) := by
  have e : -(ivA E z)⁻¹ = E.back z := neg_inv_neg_inv _
  rw [e]
  have hc := (viewA h).ext.2
  rw [N67_1Fin.map_map' N17_2Rev.continuous_exchange.continuousOn (hc.mono (by rw [← N67_1Fin.trace_map' N17_2Rev.continuous_exchange.continuousOn]; exact hs))]
  show (stoppedArm K .bare (E.back z) g s.opp).map E.f = _
  congr 1
  funext x; show E.f x = E.f (exchange (exchange x)); rw [N3_2.exchange_exchange]

theorem armB {s : Side} {z : ℂ} (hz : E.back z ∈ H) (hx : stopsExchange K .bare (E.back z) g) :
    E.arm K s z g = ((stoppedArm K (Word.bare.complement K) (-(E.back z)⁻¹) (exchangeSigned K g) s).map exchange).map E.f := by
  have h1 := hx s.opp
  have e : localCoord exchange (E.back z) = -(E.back z)⁻¹ := by
    show value (exchange (pt (E.back z))) = _
    rw [N59_2Fin.exchange_of_ne (N7_1F.ne_zero_of_mem hz)]; rfl
  rw [e, show s.opp.opp = s by cases s <;> rfl] at h1
  rw [h1, N67_1Fin.ex_ex']; rfl

end MoT.Num.N24_8
