import MoT.S27UCF
import MoT.S26TR7D

/-!
# 27.U3a, part G: the untimed curve of one gap (deterministic)

`block_curve`: the block of the filling in a component is the timed curve of the bead, read backwards on the filling interval. `gap_filled`: if this block is
`X` in the chart of the component, the timed disk is the centred field with the curve `X` in the centred chart, timed by its area (`IsFilled`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.S27CB MoT.S26DA MoT.S26TR7
open MoT.Sec25Comp hiding IsBlock
open MoT.Pf.S24_N10 (chart medIm medRe IsHalfArea IsBalanced)

variable {γ : ℝ} {h : PlaneField} {c : Contour} {D V : Region} {p : Dec hWin 1} {F χ : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph} {a b : ℝ≥0} {q : TDisk}

/-- **The block of a component is its piece of the timed curve**, read backwards. -/
theorem block_curve (hb : BeadPath γ h c 0 D p F o e β) (hB : Sec25Comp.IsBlock β V) (hne : ∃ x ∈ closure V, ∃ y ∈ closure V, x ≠ y) :
    (readIn p).inBlock V = Curve.ofFun fun s => β (fillEnd β V - s * (fillEnd β V - fillStart β V)) := by
  obtain ⟨ψ, hc, hm, hI, hs, hr⟩ := S25J.exists_clock hb
  set A := readIn p
  have hreg : A.inRegion V = ψ '' (β ⁻¹' V) := by
    ext t
    constructor
    · rintro ⟨ht, hV⟩
      obtain ⟨u, -, rfl⟩ := hs ht
      exact ⟨u, by show β u ∈ V; rw [← hr]; exact hV, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hI u, by rw [hr]; exact hu⟩
  have h1 : A.firstIn V = ψ (fillEnd β V) := by
    unfold Curve.firstIn fillEnd
    rw [hreg]
    exact (Antitone.map_csSup_of_continuousAt hc.continuousAt hm hB.nonempty hB.above).symm
  have h2 : A.lastIn V = ψ (fillStart β V) := by
    unfold Curve.lastIn fillStart
    rw [hreg]
    exact (Antitone.map_csInf_of_continuousAt hc.continuousAt hm hB.nonempty hB.below).symm
  set x := fillStart β V
  set y := fillEnd β V
  have hxy : x < y := hB.lt
  have hlt : ψ y < ψ x := by
    refine (hm hxy.le).lt_of_ne fun he => ?_
    have hconst : ∀ u ∈ Icc x y, β u = β x := fun u hu => by
      rw [← hr, ← hr, le_antisymm (hm hu.1) (he ▸ hm hu.2)]
    obtain ⟨z, hz, w, hw, hzw⟩ := hne
    rw [← hB.image] at hz hw
    obtain ⟨u, hu, rfl⟩ := hz
    obtain ⟨v, hv, rfl⟩ := hw
    exact hzw ((hconst u hu).trans (hconst v hv).symm)
  have hle : ∀ s ∈ Icc (0 : ℝ) 1, y - s * (y - x) ∈ Icc x y := fun s hs => ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  unfold Curve.inBlock
  rw [h1, h2]
  refine N60_3Fin.part_clk A hlt (κ := fun s => ψ (y - s * (y - x))) (fun s _ t _ hst => hm ?_) (fun s hs => ⟨hm (hle s hs).2, hm (hle s hs).1⟩)
    (fun t ht => ?_) fun t _ => hr _
  · show y - t * (y - x) ≤ y - s * (y - x)
    nlinarith
  · obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc' hxy.le hc.continuousOn ht
    have hd : y - x ≠ 0 := (sub_pos.2 hxy).ne'
    refine ⟨(y - u) / (y - x), ⟨div_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hxy).le, (div_le_one (sub_pos.2 hxy)).2 (by linarith [hu.1])⟩, ?_⟩
    show ψ (y - (y - u) / (y - x) * (y - x)) = ψ u
    rw [div_mul_cancel₀ _ hd, sub_sub_cancel]

theorem med_closed (γ : ℝ) (g : HField) : med γ g '' closure half = closure half := by
  unfold med
  split_ifs with h0
  · exact (aff_auto _ _ h0).img_cl
  · simp

/-- **The timed disk from the field and the untimed curve in the chart.** -/
theorem gap_filled (hB : Sec25Comp.IsBlock β V) (hb : BeadPath γ h c 0 D p F o e β) (hχ : Extended χ half V) (hi : InjOn χ (closure half)) {g : HField}
    (hq1 : q.1 = cen γ g) (hv : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → β (a + u) = χ (med γ g (q.2 u)))
    (ha : (a : ℝ) = fillStart β V) (hbe : (b : ℝ) = fillEnd β V) (hq : IsTimedDisk γ h c a b q) (hend : q.2 (b - a) = pole)
    (hdc : DiskCurve (b - a) 0 (b - a) q.curve) {X : Curve} (hX : X.trace ⊆ closure half) (hbl : (readIn p).inBlock V = X.map χ) :
    IsFilled γ (cen γ g) (X.map (med γ g).symm) q := by
  have hlt : a < b := NNReal.coe_lt_coe.1 hq.lt
  have hlen : ((b - a : ℝ≥0) : ℝ) = b - a := NNReal.coe_sub hlt.le
  have ht : tot γ (cen γ g) = b - a := hq1 ▸ timed_tot hq
  have hstop : ∀ u, b - a ≤ u → q.2 u = pole := fun u hu => by
    have h1 : (b : ℝ) - a ≤ u := by rw [← hlen]; exact NNReal.coe_le_coe.2 hu
    rw [hq.stop u h1, ← hlen, Real.toNNReal_coe, hend]
  have hmem : ∀ u, q.2 u ∈ closure half := fun u => by
    rcases le_total u (b - a) with hu | hu
    · exact hq.onto ▸ mem_image_of_mem q.2 (show (u : ℝ) ≤ b - a by rw [← hlen]; exact NNReal.coe_le_coe.2 hu)
    · rw [hstop u hu]; exact N1_1.pole_mem_closure_half
  have hpos : 0 < b - a := tsub_pos_of_lt hlt
  set S := med γ g
  have hS : ∀ x ∈ closure half, S x ∈ closure half := fun x hx => med_closed γ g ▸ mem_image_of_mem S hx
  have hxy : ∃ x ∈ closure V, ∃ y ∈ closure V, x ≠ y := by
    have hm : ∀ z ∈ half, χ z ∈ closure V := fun z hz => subset_closure (hχ.1.2.2.1.mapsTo hz)
    have h1 : pt Complex.I ∈ half := ⟨Complex.I, by show (0 : ℝ) < Complex.I.im; simp, rfl⟩
    have h2 : pt (2 * Complex.I) ∈ half := ⟨2 * Complex.I, by show (0 : ℝ) < (2 * Complex.I).im; simp, rfl⟩
    refine ⟨_, hm _ h1, _, hm _ h2, fun he => ?_⟩
    have h3 := OnePoint.coe_injective (hi (subset_closure h1) (subset_closure h2) he)
    have h4 := congrArg Complex.im h3
    simp at h4
  have hbr := continuous_backRun (b - a) q.2
  refine ⟨hq1, by rw [ht]; exact hpos, ?_, fun s => ?_, ?_, fun u hu => hstop u (ht ▸ hu)⟩
  · -- the curve
    rw [ht]
    have hY : backCurve (b - a) q.2 = Curve.ofFun (backRun (b - a) q.2) := rfl
    have h1 : (backCurve (b - a) q.2).map S = Curve.ofFun fun s => S (backRun (b - a) q.2 s) :=
      N62_7Fin.map_ofFun hbr.continuousOn (S.continuous.comp hbr).continuousOn
    have hcS : Continuous fun s => S (backRun (b - a) q.2 s) := S.continuous.comp hbr
    have hin : ∀ s, S (backRun (b - a) q.2 s) ∈ closure half := fun s => hS _ (hmem _)
    have hcχ : ContinuousOn (fun s => χ (S (backRun (b - a) q.2 s))) (Icc 0 1) :=
      hχ.2.comp hcS.continuousOn fun s _ => hin s
    have h2 : ((backCurve (b - a) q.2).map S).map χ = X.map χ := by
      rw [h1, N62_7Fin.map_ofFun hcS.continuousOn hcχ, ← hbl, block_curve hb hB hxy]
      refine N5_2.ofFun_congr fun s hs => ?_
      have h3 : ((((b - a) * (1 - s).toNNReal : ℝ≥0)) : ℝ) = (b - a) * (1 - s) := by
        rw [NNReal.coe_mul, hlen, Real.coe_toNNReal _ (by linarith [hs.2])]
      have h4 := hv ((b - a) * (1 - s).toNNReal) (by rw [h3]; nlinarith [hs.1, hs.2, hq.lt])
      show χ (S (q.2 ((b - a) * (1 - s).toNNReal))) = _
      rw [← h4, h3, ← ha, ← hbe]
      congr 1; ring
    have h5 : (backCurve (b - a) q.2).map S = X := by
      refine N68_1Fin.map_cancel isClosed_closure.isCompact hχ.2 hi ?_ hX h2
      rw [h1]
      obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := fun s => S (backRun (b - a) q.2 s)) hcS.continuousOn
      rw [hφ.trace]
      rintro _ ⟨s, -, rfl⟩
      exact hin s
    rw [← h5, N17_3Fin.map_map_all, Homeomorph.self_trans_symm]
    exact (N15_8Fin.map_ident _ fun _ => rfl).symm
  · rw [ht, timed_occ hq, hq1]
  · rw [ht]
    have h1 := (disk_iff (x := ((0, b - a), q.2)) hmem hpos hq.start hstop).1 (by
      show DiskCurve ((b - a : ℝ≥0) : ℝ) 0 ((b - a : ℝ≥0) : ℝ) (crv q.2)
      rw [hlen]; exact hdc)
    exact h1.2.1

end MoT.S27UC
