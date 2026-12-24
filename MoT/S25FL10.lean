import MoT.S25FL10A
import MoT.S25FL7
import MoT.S25FL9
import MoT.S25JC

/-!
# 25.Fl10: the outward chord is the curve on the ancestor-free set (the chord and the ends of the beads)

Text `38-flats` 155-162, 236-238.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25FL10

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp MoT.Sk25

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-- The closed traversal intervals of different beads of the future half are disjoint. -/
theorem beads_disjoint (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D D', IsComp (openHalf η a) D → IsComp (openHalf η a) D' → ∀ u, u ∈ SkB.beadTimes η a .right D → u ∈ SkB.beadTimes η a .right D' →
        D = D' := by
  filter_upwards [MoT.S19BRA.n19_3_lift γ hγ P h ξ hC a .right, MoT.S19BRA.n19_3_read γ hγ P h ξ hC a .right] with x h1 h2
  intro η D D' hD hD' u hu hu'
  obtain ⟨⟨r, hr⟩, hL⟩ := h1
  obtain ⟨V, F, b, H⟩ := SkB.exists_halfLift hL hr
  have R := h2 r V F b H
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := H.all D hD
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := H.all D' hD'
  by_contra hne
  exact disjoint_left.1 (R.disjoint n m hn hm fun h => hne (h ▸ rfl)) hu hu'

/-- **25.Fl10**: the ends of the beads are in `F`; in each bead the chord, read outwards, is the curve at the times of `F` with the two ends of each
gap identified. -/
theorem n25_Fl10 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let A := ancFree (incrZ (lengthPair γ (h x) η) a)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → o ∈ A ∧ e ∈ A ∧
        ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc o e) ∧ AntitoneOn θ (Icc o e) ∧ θ o = 1 ∧ θ e = 0 ∧
          (∀ u ∈ A, o ≤ u → u ≤ e → β u = (inChord p).run (θ u)) ∧
          ∀ u v : ℝ≥0, o ≤ u → u < v → v ≤ e → (θ u = θ v ↔ ∃ c d, IsGap A c d ∧ c ≤ u ∧ v ≤ d) := by
  intro γ Ω _ hγ P h ξ hC a
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨σ, r, -, -, h19⟩ := MoT.SkB.thm19_3 γ hγ'
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, MoT.S25J.n25_J1 hγ P h ξ hC a, MoT.S25FL7.n25_Fl7 hγ P h ξ hC a, MoT.S25FL9.n25_Fl9 hγ P h ξ hC a, MoT.S25J.n25_J2 hγ P h ξ hC a,
    beads_disjoint hγ' P h ξ hC a, (h19 P h ξ hC).2.1] with x hF2 hJ1 hF7 hF9 hJ2 hdis hZ
  intro η A D p F o e β hb
  have hcl : IsClosed A := Pf.S02_C4.isClosed_ancFree
    ((hZ.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have h0 : (0 : ℝ≥0) ∈ A := Pf.S02_C4.zero_mem_ancFree
  -- a time of the closed bead outside `F` lies in a filling interval of a chart of this bead
  have hown : ∀ t : ℝ≥0, (t : ℝ) ∈ Icc (o : ℝ) e → t ∉ A → ∃ p' F' o' e' β', BeadPath γ (h x) η a D p' F' o' e' β' ∧
      ∃ V ∈ (inChord p').faces, (t : ℝ) ∈ Ioo (fillStart β' V) (fillEnd β' V) := by
    intro t ht htA
    obtain ⟨D', p', F', o', e', β', hb', V, hV, hin⟩ := hF7 t (pos_iff_ne_zero.2 fun h => htA (h ▸ h0)) htA
    have hi := fill_inside hb' hV (hin.1.trans hin.2)
    obtain rfl : D = D' := hdis D D' hb.bead.comp hb'.bead.comp t (hb.times ▸ ht)
      (hb'.times ▸ ⟨hi.1.trans hin.1.le, hin.2.le.trans hi.2⟩)
    exact ⟨p', F', o', e', β', hb', V, hV, hin⟩
  have hends : ∀ t : ℝ≥0, t = o ∨ t = e → t ∈ A := by
    intro t ht
    by_contra htA
    have hoe : (o : ℝ) ≤ e := NNReal.coe_le_coe.2 hb.lt.le
    obtain ⟨p', F', o', e', β', hb', V, hV, hin⟩ := hown t
      (by rcases ht with rfl | rfl; exacts [left_mem_Icc.2 hoe, right_mem_Icc.2 hoe]) htA
    have hi := fill_inside hb' hV (hin.1.trans hin.2)
    have hI : Icc (o : ℝ) e = Icc (o' : ℝ) e' := hb.times.symm.trans hb'.times
    obtain ⟨g1, g2⟩ := (Icc_eq_Icc_iff hoe).1 hI
    rcases ht with rfl | rfl
    · linarith [hin.1, hi.1]
    · linarith [hin.2, hi.2]
  have hoA := hends o (Or.inl rfl)
  have heA := hends e (Or.inr rfl)
  obtain ⟨-, -, -, -, -, ⟨T, hT, -⟩, -⟩ := hF2.2.2 D p F o e β hb
  obtain ⟨θ, k1, k2, k3, k4, k5, k6⟩ := exists_theta hb hT
  -- strictly inside a flat of the clock there is no time of `F`
  have hflat : ∀ u v w : ℝ, u ∈ Icc (o : ℝ) e → v ∈ Icc (o : ℝ) e → u < w → w < v → θ u = θ v →
      ∃ V ∈ (inChord p).faces, w ∈ Ioo (fillStart β V) (fillEnd β V) := fun u v w hu hv h1 h2 he =>
    (hJ1 D p F o e β hb w ⟨hu.1.trans_lt h1, h2.trans_le hv.2⟩).1 ⟨u, v, hu.1, h1, h2, hv.2, (k6 u hu v hv).1 he⟩
  refine ⟨hoA, heA, θ, k1, k2, k3, k4, ?_, ?_⟩
  · intro u hu hou hue
    refine k5 u ⟨NNReal.coe_le_coe.2 hou, NNReal.coe_le_coe.2 hue⟩ ?_
    rintro ⟨v, hv, w, hw, h1, h2, h3⟩
    obtain ⟨V, hV, hin⟩ := hflat v w u hv hw h1 h2 h3
    exact hF9 D p F o e β hb V hV u hu hin
  · intro u v hou huv hve
    have hu : (u : ℝ) ∈ Icc (o : ℝ) e := ⟨NNReal.coe_le_coe.2 hou, NNReal.coe_le_coe.2 (huv.le.trans hve)⟩
    have hv : (v : ℝ) ∈ Icc (o : ℝ) e := ⟨NNReal.coe_le_coe.2 (hou.trans huv.le), NNReal.coe_le_coe.2 hve⟩
    have huv' : (u : ℝ) < v := NNReal.coe_lt_coe.2 huv
    constructor
    · intro he
      refine exists_gap hcl hoA heA hou huv hve fun w hw hwA => ?_
      obtain ⟨V, hV, hin⟩ := hflat u v w hu hv (NNReal.coe_lt_coe.2 hw.1) (NNReal.coe_lt_coe.2 hw.2) he
      exact hF9 D p F o e β hb V hV w hwA hin
    · rintro ⟨c, d, hg, hcu, hvd⟩
      have hsub : Icc (u : ℝ) v ⊆ Icc (o : ℝ) e := Icc_subset_Icc hu.1 hv.2
      -- `θ` is locally constant between `u` and `v`
      have hloc : ∀ w ∈ Ioo (u : ℝ) v, ∀ᶠ w' in 𝓝 w, θ w' = θ w := by
        intro w hw
        have hw0 : 0 ≤ w := u.2.trans hw.1.le
        have hwA : (⟨w, hw0⟩ : ℝ≥0) ∉ A := hg.empty _
          ⟨hcu.trans_lt (NNReal.coe_lt_coe.1 hw.1), (NNReal.coe_lt_coe.1 hw.2 : (⟨w, hw0⟩ : ℝ≥0) < v).trans_le hvd⟩
        obtain ⟨p', F', o', e', β', hb', V, hV, hin⟩ := hown ⟨w, hw0⟩ (hsub ⟨hw.1.le, hw.2.le⟩) hwA
        obtain ⟨s, hs, hβ, -, -, hf⟩ := hJ2 D p F o e β p' F' o' e' β' hb hb'
        have hinj : Function.Injective (dilation s) := by
          have hne : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
          intro y z hyz
          induction y using OnePoint.rec <;> induction z using OnePoint.rec
          · rfl
          · exact absurd hyz (OnePoint.infty_ne_coe _)
          · exact absurd hyz (OnePoint.coe_ne_infty _)
          · exact congrArg _ (mul_left_cancel₀ hne (OnePoint.coe_injective hyz))
        have hpre : β ⁻¹' (dilation s '' V) = β' ⁻¹' V := by
          ext t
          rw [mem_preimage, mem_preimage, hβ, hinj.mem_set_image]
        have hin' : w ∈ Ioo (fillStart β (dilation s '' V)) (fillEnd β (dilation s '' V)) := by
          rw [fillStart, fillEnd, hpre]; exact hin
        obtain ⟨c', d', g1, g2, g3, g4, g5⟩ := (hJ1 D p F o e β hb w ⟨hu.1.trans_lt hw.1, hw.2.trans_le hv.2⟩).2
          ⟨_, (hf V).1 hV, hin'⟩
        have hc' : c' ∈ Icc (o : ℝ) e := ⟨g1, (g2.trans g3).le.trans g4⟩
        have hd' : d' ∈ Icc (o : ℝ) e := ⟨g1.trans (g2.trans g3).le, g4⟩
        have he := (k6 c' hc' d' hd').2 g5
        have hcon : ∀ t ∈ Icc c' d', θ t = θ c' := fun t ht => by
          have htI : t ∈ Icc (o : ℝ) e := ⟨g1.trans ht.1, ht.2.trans g4⟩
          exact le_antisymm (k2 hc' htI ht.1) (he.trans_le (k2 htI hd' ht.2))
        filter_upwards [Ioo_mem_nhds g2 g3] with t ht
        rw [hcon t (Ioo_subset_Icc_self ht), hcon w ⟨g2.le, g3.le⟩]
      -- so it is constant there, and by continuity up to the ends
      obtain ⟨m, hm⟩ := exists_between huv'
      have hconst : ∀ w ∈ Ioo (u : ℝ) v, θ w = θ m := by
        intro w hw
        have hder : ∀ t ∈ Ioo (u : ℝ) v, HasDerivAt θ 0 t := fun t ht => (hasDerivAt_const t (θ t)).congr_of_eventuallyEq (hloc t ht)
        exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
          (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt) (fun t ht => (hder t ht).deriv) hw hm
      have hcl' : ∀ w ∈ Icc (u : ℝ) v, θ w = θ m := by
        have h1 : EqOn θ (fun _ => θ m) (closure (Ioo (u : ℝ) v)) :=
          EqOn.of_subset_closure (s := Ioo (u : ℝ) v) (fun w hw => hconst w hw)
            (by rw [closure_Ioo huv'.ne]; exact k1.mono hsub) continuousOn_const subset_closure Subset.rfl
        rwa [closure_Ioo huv'.ne] at h1
      rw [hcl' u ⟨le_rfl, huv'.le⟩, hcl' v ⟨huv'.le, le_rfl⟩]

end MoT.S25FL10
