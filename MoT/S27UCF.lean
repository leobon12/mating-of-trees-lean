import MoT.S27UCE
import MoT.S26DAI

/-!
# 27.U3a, part F: the timed disk of one gap in the chart of its component (deterministic)

`bead_chart`: the curve of the closed bead is the curve of the timed disk, moved by the affine map `med` of the medians of the field in the chart; so this
affine map depends on the field in the chart only. `timed_occ`: the clock of a timed disk is its area.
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

theorem med_eq {g : HField} (hg : IsHalfArea (qArea γ g)) : med γ g = aff (medIm (qArea γ g)) (medRe (qArea γ g)) (Pf.S24_N10.medIm_pos hg) :=
  dite_eq_left (Pf.S24_N10.medIm_pos hg)

/-- The timed disk in the chart of the component. -/
theorem bead_chart (hγ : γ ∈ Ioo 0 2) (hg : Sk03.AreaGood γ (restrictField deletedPlane h)) (hη : ContourFacts c) (hcont : Continuous c.η) (h0 : c.η 0 = 0)
    (hb : BeadPath γ h c 0 D p F o e β) (hV : V ∈ (inChord p).faces) (hB : Sec25Comp.IsBlock β V) (H : RootChart (inChord p) V χ)
    (hroot : β (fillStart β V) = χ pole) (hvis : ∀ t, pt (c.η t) ∈ F '' V → t - 0 ∈ Ioo (fillStart β V) (fillEnd β V))
    (hfr : ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (c.η (0 + u)) = y)
    (hocc : (volume.restrict (Icc (fillStart β V) (fillEnd β V))).map (fun u => c.η (0 + u)) = (planeArea γ h).restrict (pt ⁻¹' (F '' V)))
    (ha : (a : ℝ) = fillStart β V) (hbe : (b : ℝ) = fillEnd β V) (hq : IsTimedDisk γ h c a b q) :
    Cl γ (chg γ hWin (localCoord (F ∘ χ)) h) ∧ q.1 = cen γ (chg γ hWin (localCoord (F ∘ χ)) h) ∧
      ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → β (a + u) = χ (med γ (chg γ hWin (localCoord (F ∘ χ)) h) (q.2 u)) := by
  have R := raw_of hη h0 hb hV hB H hroot hvis hfr hocc (ha ▸ a.2)
  set g := chg γ hWin (localCoord (F ∘ χ)) h with hgd
  have hA : Sk03.AreaGood γ g := (R.area hγ hg hcont).1
  have hs : V ⊆ half := fun x hx => (N49_3Fin.face_sub hV hx).1
  have hi := S25FL10.fill_inside hb hV hB.lt
  have hD := S25J.pole_notMem hb
  have hO : IsOpen (F '' V) := (S25FL4.plane_open hb.chart.1 hD hs H.ext.1.2.1.1).2
  have hreg := region_eq hη hb hV hB hO hfr
  obtain ⟨S, m, hS, hc, hf⟩ := disk_lift (A := (a : ℝ)) (B := (b : ℝ)) hb H.ext hs (ha ▸ hi.1) (hbe ▸ hi.2) (by rw [zero_add, zero_add, ha, hbe]; exact hreg)
    (by rw [zero_add, zero_add]; exact hq)
  -- the automorphism is affine
  have hpc : pole ∈ closure half := N1_1.pole_mem_closure_half
  have hSp : S pole = pole := by
    have h1 := hc 0 (by simpa using hq.lt.le)
    rw [NNReal.coe_zero, add_zero, hq.start, ha, hroot] at h1
    exact (H.inj hpc (hS.img_cl ▸ mem_image_of_mem S hpc) h1).symm
  obtain ⟨p', q', r', s', hdet, hE⟩ := S34J1.mob_between (U := IGBlueprint.H) (φ := id) (ψ := m) ⟨differentiableOn_id, bijOn_id _⟩ ⟨hS.conf.diff, hS.bij⟩
  obtain ⟨r, t, hr, hat⟩ := S26DU.affine_of_pole hdet (S := S) (fun z hz => by rw [hS.eq z hz, hE hz]; rfl) hSp
  have hSa : ∀ x ∈ closure half, S x = aff r t hr x := by
    have h2 : EqOn S (aff r t hr) (closure half) := by
      refine EqOn.closure (fun x hx => ?_) S.continuous (aff r t hr).continuous
      obtain ⟨z, hz, rfl⟩ := hx
      rw [hat z hz]; rfl
    exact h2
  have hm : EqOn m (chart r t) IGBlueprint.H := fun z hz => OnePoint.coe_injective ((hS.eq z hz).symm.trans (hat z hz))
  have hq1 : q.1 = chg γ hWin (chart r t) g := by
    have hcf : Conf (localCoord (F ∘ χ)) hWin ⊤ := ⟨R.conf.diff, R.conf.inj, fun _ _ => trivial⟩
    rw [hf, hgd, chg_comp γ hcf (S26B.conf_chart t hr)]
    refine chg_congr (fun z hz => ?_) h
    have h3 := hS.local (F ∘ χ) hz
    have h4 : m z = chart r t z := hm hz
    rw [Function.comp_apply, ← h4]
    exact h3
  -- the area
  have hH : IsHalfArea (qArea γ g) := by
    have h1 := hq.area
    rw [hq1, S26B.area_aff hγ hA t hr] at h1
    have h2 := Pf.S24_N10.isHalfArea_map (t := t) h1 hr
    rw [Measure.map_map (by unfold chart; fun_prop) (by unfold chart; fun_prop)] at h2
    convert h2 using 1
    rw [show (chart r t ∘ chart r⁻¹ (-t / r)) = id from funext fun z => by
      have : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      simp only [chart, Function.comp, id]; push_cast; field_simp; ring, Measure.map_id]
  have hC : Cl γ g := ⟨hA, hH⟩
  obtain ⟨e1, e2⟩ := centre_unique hγ hC hr (hq1 ▸ hq.centred)
  refine ⟨hC, ?_, fun u hu => ?_⟩
  · rw [hq1]; unfold cen; rw [scl_eq hH, ← e1, ← e2]
  · rw [hc u hu, med_eq hH, hSa _ (hq.onto ▸ mem_image_of_mem _ hu)]
    subst e1; subst e2; rfl

/-- **The clock of a timed disk which ends at its root is its area.** -/
theorem timed_occ (hq : IsTimedDisk γ h c a b q) : occ (b - a) q.2 = qArea γ q.1 := by
  have hlt : a < b := NNReal.coe_lt_coe.1 hq.lt
  have hlen : ((b - a : ℝ≥0) : ℝ) = b - a := NNReal.coe_sub hlt.le
  have hnull : leb {u | u ≤ b - a ∧ q.2 u ∉ half} = 0 := by
    have h1 := hq.bdry
    have e : {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∉ half} = {u | u ≤ b - a ∧ q.2 u ∉ half} := by
      ext u; rw [mem_ofPred_eq, mem_ofPred_eq, ← hlen, NNReal.coe_le_coe]
    rwa [e] at h1
  have hh : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have hm := measurable_val q.2
  ext B hB
  rw [S26TR7.occ, Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  have h1 : qArea γ q.1 B = qArea γ q.1 (B ∩ points hWin) := (measure_inter_conull (Pf.S24_N11.qArea_props γ q.1).1).symm
  rw [h1, ← hq.occ _ inter_subset_right (hB.inter hh)]
  have h2 : {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' (B ∩ points hWin)} =
      ((fun u => value (q.2 u)) ⁻¹' B ∩ Iic (b - a)) \ {u | u ≤ b - a ∧ q.2 u ∉ half} := by
    ext u
    show ((u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' (B ∩ points hWin)) ↔ (value (q.2 u) ∈ B ∧ u ≤ b - a) ∧ ¬ (u ≤ b - a ∧ q.2 u ∉ half)
    rw [← hlen, NNReal.coe_le_coe]
    constructor
    · rintro ⟨hu, z, ⟨hz, hz'⟩, e⟩
      rw [← e]
      exact ⟨⟨hz, hu⟩, fun hn => hn.2 ⟨z, hz', rfl⟩⟩
    · rintro ⟨⟨hz, hu⟩, hn⟩
      obtain ⟨z, hz', e⟩ : q.2 u ∈ half := by_contra fun h => hn ⟨hu, h⟩
      rw [← e] at hz ⊢
      exact ⟨hu, z, ⟨hz, hz'⟩, rfl⟩
  rw [h2, measure_sdiff_null hnull]

/-- The whole area is the duration. -/
theorem timed_tot (hq : IsTimedDisk γ h c a b q) : tot γ q.1 = b - a := by
  unfold tot
  rw [← timed_occ hq, S26TR7.occ, Measure.map_apply (measurable_val q.2) MeasurableSet.univ, preimage_univ, Measure.restrict_apply MeasurableSet.univ,
    univ_inter]
  have h1 := leb_icc (zero_le (a := b - a))
  have e : (Iic (b - a) : Set ℝ≥0) = Icc 0 (b - a) := by ext u; simp
  rw [e, h1]
  simp

end MoT.S27UC
