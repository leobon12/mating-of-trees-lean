import IGBlueprint.Lib.N72_8FinGorHelMir
import IGBlueprint.Lib.N11_4Shields
import MoT.S26J3C
import MoT.S13XB

/-!
# 26.J3, part D: the lengths and the walks in the mirror

`common_mir`: the lengths of the mirrored curve for the mirrored field are the lengths of the curve, with the banks exchanged; so `netLen_mir`: the net
length does not change. `increment_mir`: the increments of the mirrored curve are those of the curve, with the colours exchanged.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26J3

open MoT.Sfc MoT.S13X IGBlueprint.Lib
open IGBlueprint.Lib.N72_8Fin.Mi (fM lc_fM)

theorem pm_pm (h : PlaneField) : pm (pm h) = h := Mir.ext mi_top (mir_pm _) (mir_pm h).symm

/-! ## Charts -/

/-- A chart of a component which does not contain `∞`, in the plane. -/
theorem conf_ext {F : SphereMap} {V : Region} (hF : Extended F half V) (hV : pole ∉ V) : Conf (localCoord F) hWin ⊤ := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hF
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz h => hV (h ▸ hb.mapsTo (hH z hz))
  have hval : ∀ z ∈ points hWin, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    show _ = pt (value (F (pt z)))
    rw [← hw]; rfl
  refine ⟨fun z hz => (hd z (hH z hz) (hfin z hz)).differentiableWithinAt, fun z hz w hw hzw => ?_, fun _ _ => trivial⟩
  have h1 : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw]; exact congrArg pt hzw
  exact OnePoint.coe_injective (hb.injOn (hH z hz) (hH w hw) h1)

theorem ext_mir {F : SphereMap} {V : Region} (hF : Extended F half V) (hV : pole ∉ V) : Extended (fM F) half (mirror '' V) :=
  (N72_8Fin.Mi.chord_mir ⟨hF, rfl, rfl⟩ hV).1

/-- The field in the mirrored chart. -/
theorem chg_mir (γ : ℝ) {F : SphereMap} {V : Region} (hF : Extended F half V) (hV : pole ∉ V) (h : PlaneField) :
    Mir (chg γ hWin (localCoord (fM F)) (pm h)) (chg γ hWin (localCoord F) h) := by
  have h1 := Mir.chg (γ := γ) mi_half mi_top (mir_pm h).symm (conf_ext hF hV)
  rw [← lc_mir] at h1
  exact h1.symm

/-! ## Shores -/

variable {γ : ℝ} {A B : Curve}

theorem comps_mir {U : Region} (hU : U ∈ componentsOf A.traceᶜ) : mirror '' U ∈ componentsOf (A.map mirror).traceᶜ := by
  have h := comp_mir hU
  have e : mirror '' A.traceᶜ = (mirror '' A.trace)ᶜ := image_compl_eq N5_4.mirrorHomeo.bijective
  rwa [e, ← N15_5.trace_mirror] at h

theorem pole_mir (hA : pole ∈ A.trace) : pole ∈ (A.map mirror).trace := by
  rw [N15_5.trace_mirror]; exact ⟨pole, hA, N1_1.mirror_pole⟩

theorem off_pole (hA : pole ∈ A.trace) {U : Region} (hU : U ∈ componentsOf A.traceᶜ) : pole ∉ U := by
  obtain ⟨z, hz, rfl⟩ := hU
  exact fun h => connectedComponentIn_subset _ _ h hA

theorem neg_img (u : ℝ → ℝ) (J : Set ℝ) : (fun x => u (-x)) '' (-J) = u '' J := by
  ext t; constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩; exact ⟨-x, by simpa using hx, by simp⟩

/-- A shore chart in the mirror: the other bank. -/
theorem shore_mir (hA : pole ∈ A.trace) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    ShoreChart (A.map mirror) i.opp (fM F) (-J) fun x => u (-x) where
  comp := by
    obtain ⟨U, hU, hF⟩ := h.comp
    exact ⟨_, comps_mir hU, ext_mir hF (off_pole hA hU)⟩
  isOpen := h.isOpen.neg
  conn := by
    have := h.conn
    refine ⟨fun x hx y hy z hz => ?_⟩
    exact this.out (x := -y) hy (y := -x) hx ⟨neg_le_neg hz.2, neg_le_neg hz.1⟩
  cont := h.cont.comp continuous_neg.continuousOn fun _ hx => hx
  mono := by
    have hm := h.mono
    cases i
    · have hm : StrictMonoOn u J := by simpa [Side.select] using hm
      have : StrictAntiOn (fun x => u (-x)) (-J) := fun x hx y hy hxy => hm hy hx (neg_lt_neg hxy)
      simpa [Side.select, Side.opp] using this
    · have hm : StrictAntiOn u J := by simpa [Side.select] using hm
      have : StrictMonoOn (fun x => u (-x)) (-J) := fun x hx y hy hxy => hm hy hx (neg_lt_neg hxy)
      simpa [Side.select, Side.opp] using this
  maps x hx := h.maps (x := -x) hx
  value x hx := by
    show mirror (F (mirror (realPt x))) = _
    rw [mir_real, h.value (-x) hx, mir_run]

theorem seen_mir (hA : pole ∈ A.trace) {i : Side} {t : ℝ} (h : t ∈ seen A i) : t ∈ seen (A.map mirror) i.opp := by
  obtain ⟨F, J, u, h1, h2⟩ := h
  exact ⟨_, _, _, shore_mir hA h1, by rwa [neg_img]⟩

/-! ## Lengths -/

theorem common_mir (hA : pole ∈ A.trace) {h : PlaneField} {m : Measure ℝ} (hm : IsCommonLength γ h A m) :
    IsCommonLength γ (pm h) (A.map mirror) m := by
  intro i
  have hA' := pole_mir hA
  have hs : seen A i.opp ⊆ seen (A.map mirror) i := fun t h1 => by
    have := seen_mir hA h1
    rwa [opp_opp] at this
  refine ⟨measure_mono_null (compl_subset_compl.2 hs) (hm i.opp).1, fun F J u hF => ?_⟩
  · have h1 := shore_mir hA' hF
    rw [mir_mir] at h1
    have h2 := (hm i.opp).2 _ _ _ h1
    rw [neg_img] at h2
    obtain ⟨U, hU, hE⟩ := hF.comp
    have h3 := chg_mir γ hE (off_pole hA' hU) (pm h)
    rw [pm_pm] at h3
    rw [h2, qLenOn_mir hF.isOpen.neg h3, neg_neg]
    have e : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (MeasurableEquiv.neg ℝ).measurableEmbedding
    rw [e.restrict_map]
    have e2 : Neg.neg ⁻¹' (-J) = J := by ext x; simp
    rw [e2]
    have hu : AEMeasurable (fun x => u (-x)) (((qLenOn γ J (chg γ hWin (localCoord F) (pm h))).restrict J).map Neg.neg) := by
      have h4 : AEMeasurable u ((qLenOn γ J (chg γ hWin (localCoord F) (pm h))).restrict J) := hF.cont.aemeasurable hF.isOpen.measurableSet
      refine e.aemeasurable_map_iff.2 ?_
      refine h4.congr (Eventually.of_forall fun x => ?_)
      simp
    rw [AEMeasurable.map_map_of_aemeasurable hu e.measurable.aemeasurable]
    congr 1
    funext x; simp

theorem common_iff (hA : pole ∈ A.trace) (h : PlaneField) (m : Measure ℝ) :
    IsCommonLength γ (pm h) (A.map mirror) m ↔ IsCommonLength γ h A m :=
  ⟨fun H => by have := common_mir (pole_mir hA) H; rwa [pm_pm, mir_mir] at this, common_mir hA⟩

theorem wallLen_mir (hA : pole ∈ A.trace) (h : PlaneField) : wallLen γ (pm h) (A.map mirror) = wallLen γ h A :=
  congrArg Classical.epsilon (funext fun m => propext (common_iff hA h m))

theorem merger_mir : (A.map mirror).merger (B.map mirror) = A.merger B := by
  have e : (A.map mirror).tailPairs (B.map mirror) = A.tailPairs B := by
    ext p
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ?_, N72_8Fin.part_mirror⟩
    have := N72_8Fin.part_mirror h
    rwa [mir_mir, mir_mir] at this
  unfold Curve.merger; rw [e]

/-- **The net length in the mirror.** -/
theorem netLen_mir (hA : pole ∈ A.trace) (hB : pole ∈ B.trace) (h : PlaneField) :
    netLen γ (pm h) (A.map mirror) (B.map mirror) = netLen γ h A B := by
  have e : A.map mirror = B.map mirror ↔ A = B :=
    ⟨fun h => by have := congrArg (Curve.map · mirror) h; simpa only [mir_mir] using this, fun h => by rw [h]⟩
  unfold netLen
  rw [wallLen_mir hA, wallLen_mir hB, merger_mir]
  simp only [e]

/-! ## Walks -/

/-- The curve re-rooted at `t`, in area time, has mirrored walks. -/
def GoodAt (k : ℝ) (c : Contour) (t : ℝ) : Prop := WalkMir k (clocked volume (reroot c t))

theorem pole_tr {C : Curve} (hC : pole ∈ C.trace) (z : ℂ) : pole ∈ (C.map (translate z)).trace := by
  rw [N11_4F.trace_map_on (N43_3Fin.Mir.trans_cont z).continuousOn]
  exact ⟨pole, hC, rfl⟩

theorem walk_mir {k : ℝ} {c : Contour} {t : ℝ} (h : GoodAt k c t) (i : Side) :
    walk k (mc c) t i = (walk k c t i.opp).map mirror ∧ pole ∈ (walk k c t i).trace := by
  obtain ⟨h1, h2, h3⟩ := h
  have e : clocked volume (reroot (mc c) t) = mc (clocked volume (reroot c t)) := by rw [reroot_mc, clocked_mc vol_sg]
  constructor
  · unfold walk
    dsimp only
    rw [e, h1, ← N43_3Fin.Mir.trans_mir]
    cases i <;> rfl
  · cases i
    · exact pole_tr h2 _
    · exact pole_tr h3 _

/-- **The increments in the mirror**: the colours are exchanged. -/
theorem increment_mir {c : Contour} {s t : ℝ} (hs : GoodAt (γ ^ 2) c s) (ht : GoodAt (γ ^ 2) c t) (h : PlaneField) (i : Side) :
    increment γ (pm h) (mc c) i s t = increment γ h c i.opp s t := by
  unfold increment
  rw [(walk_mir hs i).1, (walk_mir ht i).1]
  exact netLen_mir (walk_mir ht i.opp).2 (walk_mir hs i.opp).2 h

end MoT.S26J3
