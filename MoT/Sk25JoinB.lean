import MoT.S25FL10

/-!
# Section 25: Proposition 25.2 from the pieces

`38-flats.tex` 155-162. The gaps of `F` are the filling intervals: 25.Fl7, 25.Fl9, 25.J2; the chord: 25.Fl10. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk25

open MoT.Sfc MoT.Lev MoT.For MoT.Sec25Comp

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

theorem comp_eq {A U V : Region} (hU : IsComp A U) (hV : IsComp A V) {y : Sph} (h1 : y ∈ U) (h2 : y ∈ V) : U = V := by
  obtain ⟨v, -, rfl⟩ := hU
  obtain ⟨w, -, rfl⟩ := hV
  exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h2).symm

theorem dilation_injective {c : ℝ} (hc : 0 < c) : Function.Injective (dilation c) := by
  have hne : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  intro x y hxy
  induction x using OnePoint.rec <;> induction y using OnePoint.rec
  · rfl
  · exact absurd hxy (OnePoint.infty_ne_coe _)
  · exact absurd hxy (OnePoint.coe_ne_infty _)
  · exact congrArg _ (mul_left_cancel₀ hne (OnePoint.coe_injective hxy))

theorem face_subset {Γ : Curve} {V : Region} (hV : V ∈ Γ.faces) : V ⊆ half := by
  obtain ⟨v, -, rfl⟩ := hV
  exact (connectedComponentIn_subset _ _).trans sdiff_subset

/-- At a time at which the lifted curve is in a component, the plane curve is in the bead. -/
theorem mem_bead {h : PlaneField} {η : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (hb : BeadPath γ h η a D p F o e β) {u : ℝ} (hu : β u ∈ half) : pt (η.η (a + u)) ∈ D := by
  have hp : β u ≠ pole := fun h => IGBlueprint.Lib.N17_2Comp.pole_not_mem_half (h ▸ hu)
  have h0 : β u ≠ pt 0 := by
    intro h
    obtain ⟨w, hw, he⟩ := h ▸ hu
    have : w = 0 := OnePoint.coe_injective he
    exact lt_irrefl (0 : ℝ) (by simpa [this] using (show 0 < w.im from hw))
  have h1 : (o : ℝ) < u := not_le.1 fun h => hp (hb.before u h)
  have h2 : u < e := not_le.1 fun h => h0 (hb.after u h)
  rw [← hb.lift u ⟨h1.le, h2.le⟩]
  exact hb.chart.1.1.2.2.1.mapsTo hu

/-- What the gap argument uses of 25.Fl2: each component is open and has one block. -/
def Blocks (Γ : Curve) (β : ℝ → Sph) : Prop := ∀ V ∈ Γ.faces, IsOpen V ∧ Sec25Comp.IsBlock β V

/-- Two filling intervals of the half which overlap are equal, whatever the beads and the charts. -/
theorem same_interval {h : PlaneField} {η : Contour} {a : ℝ}
    (hB : ∀ D p F o e β, BeadPath γ h η a D p F o e β → Blocks (inChord p) β)
    (hJ : ∀ D p F o e β p' F' o' e' β', BeadPath γ h η a D p F o e β → BeadPath γ h η a D p' F' o' e' β' →
        ∃ c : ℝ, 0 < c ∧ (∀ u, β u = dilation c (β' u)) ∧ ∀ V, V ∈ (inChord p').faces ↔ dilation c '' V ∈ (inChord p).faces)
    {D p F o e β V D' p' F' o' e' β' V'} (hb : BeadPath γ h η a D p F o e β) (hb' : BeadPath γ h η a D' p' F' o' e' β')
    (hV : V ∈ (inChord p).faces) (hV' : V' ∈ (inChord p').faces) {l r : ℝ} (hlr : l < r)
    (h1 : Ioo l r ⊆ Icc (fillStart β V) (fillEnd β V)) (h2 : Ioo l r ⊆ Icc (fillStart β' V') (fillEnd β' V')) :
    fillStart β V = fillStart β' V' ∧ fillEnd β V = fillEnd β' V' := by
  obtain ⟨m, hm⟩ := exists_between hlr
  obtain ⟨hVo, hVb⟩ := hB _ _ _ _ _ _ hb V hV
  obtain ⟨-, hVb'⟩ := hB _ _ _ _ _ _ hb' V' hV'
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 (hVb.dense ▸ h1 hm : m ∈ closure (β ⁻¹' V)) _ isOpen_Ioo hm
  obtain ⟨v, ⟨-, hv2⟩, hv3⟩ := mem_closure_iff.1 (hVb'.dense ▸ h2 hu1 : u ∈ closure (β' ⁻¹' V')) _
    (isOpen_Ioo.inter (hVo.preimage hb.cont)) ⟨hu1, hu2⟩
  obtain rfl : D = D' := comp_eq hb.bead.comp hb'.bead.comp (mem_bead hb (face_subset hV hv2)) (mem_bead hb' (face_subset hV' hv3))
  obtain ⟨c, hc, hβ, hf⟩ := hJ _ _ _ _ _ _ _ _ _ _ _ hb hb'
  have hVV : V = dilation c '' V' := comp_eq hV ((hf V').1 hV') hv2 (hβ v ▸ mem_image_of_mem _ hv3)
  have hpre : β ⁻¹' V = β' ⁻¹' V' := by
    ext t
    rw [mem_preimage, mem_preimage, hβ, hVV, (dilation_injective hc).mem_set_image]
  exact ⟨by rw [fillStart, fillStart, hpre], by rw [fillEnd, fillEnd, hpre]⟩

/-- **The gaps of `F` are the filling intervals**, from 25.Fl2, Fl7, Fl9, J2 and the continuity of `Z` (19.3). -/
theorem gaps_iff (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ c d : ℝ≥0, IsGap (ancFree (incrZ (lengthPair γ (h x) η) a)) c d ↔ ∃ D p F o e β, BeadPath γ (h x) η a D p F o e β ∧
        ∃ V ∈ (inChord p).faces, (c : ℝ) = fillStart β V ∧ (d : ℝ) = fillEnd β V := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨σ, r, -, -, h19⟩ := MoT.SkB.thm19_3 γ hγ'
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, MoT.S25FL7.n25_Fl7 hγ P h ξ hC a, MoT.S25FL9.n25_Fl9 hγ P h ξ hC a, MoT.S25J.n25_J2 hγ P h ξ hC a,
    (h19 P h ξ hC).2.1] with x hF2 hF7 hF9 hJ hZ
  intro η c d
  set A := ancFree (incrZ (lengthPair γ (h x) η) a) with hA
  have hcl : IsClosed A := Pf.S02_C4.isClosed_ancFree
    ((hZ.1.comp (continuous_const.add NNReal.continuous_coe)).sub continuous_const)
  have h0 : (0 : ℝ≥0) ∈ A := Pf.S02_C4.zero_mem_ancFree
  have hB : ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → Blocks (inChord p) β := fun D p F o e β hb V hV => by
    obtain ⟨-, -, -, -, -, -, g⟩ := hF2.2.2 D p F o e β hb
    obtain ⟨g1, s, φ, u, g2, -⟩ := g V hV
    exact ⟨g2.chart.1.2.1.1, g1⟩
  have hJ' : ∀ D p F o e β p' F' o' e' β', BeadPath γ (h x) η a D p F o e β → BeadPath γ (h x) η a D p' F' o' e' β' →
      ∃ c : ℝ, 0 < c ∧ (∀ u, β u = dilation c (β' u)) ∧ ∀ V, V ∈ (inChord p').faces ↔ dilation c '' V ∈ (inChord p).faces := by
    intro D p F o e β p' F' o' e' β' hb hb'
    obtain ⟨c, k1, k2, -, -, k3⟩ := hJ D p F o e β p' F' o' e' β' hb hb'
    exact ⟨c, k1, k2, k3⟩
  -- a filling interval is a gap
  have key : ∀ D p F o e β V, BeadPath γ (h x) η a D p F o e β → V ∈ (inChord p).faces → ∀ c d : ℝ≥0,
      (c : ℝ) = fillStart β V → (d : ℝ) = fillEnd β V → IsGap A c d := by
    intro D p F o e β V hb hV c d hc hd
    have hlt : c < d := NNReal.coe_lt_coe.1 (by rw [hc, hd]; exact (hB _ _ _ _ _ _ hb V hV).2.lt)
    have hend : ∀ w : ℝ≥0, w = c ∨ w = d → w ∈ A := by
      intro w hw
      by_contra hwA
      have hw0 : 0 < w := pos_iff_ne_zero.2 fun h => hwA (h ▸ h0)
      obtain ⟨D', p', F', o', e', β', hb', V', hV', hin⟩ := hF7 w hw0 hwA
      have hcd : (c : ℝ) < d := NNReal.coe_lt_coe.2 hlt
      rcases hw with rfl | rfl
      · have := same_interval hB hJ' hb hb' hV hV' (l := w) (r := min d (fillEnd β' V')) (lt_min hcd hin.2)
          (fun t ht => ⟨hc ▸ ht.1.le, hd ▸ (ht.2.trans_le (min_le_left _ _)).le⟩)
          (fun t ht => ⟨(hin.1.trans ht.1).le, (ht.2.trans_le (min_le_right _ _)).le⟩)
        exact absurd (this.1 ▸ hc) hin.1.ne'
      · have := same_interval hB hJ' hb hb' hV hV' (l := max c (fillStart β' V')) (r := w) (max_lt hcd hin.1)
          (fun t ht => ⟨hc ▸ ((le_max_left _ _).trans_lt ht.1).le, hd ▸ ht.2.le⟩)
          (fun t ht => ⟨((le_max_right _ _).trans_lt ht.1).le, (ht.2.trans hin.2).le⟩)
        exact absurd (this.2 ▸ hd) hin.2.ne
    exact ⟨hlt, hend c (Or.inl rfl), hend d (Or.inr rfl), fun t ht htA => hF9 D p F o e β hb V hV t htA
      ⟨hc ▸ NNReal.coe_lt_coe.2 ht.1, hd ▸ NNReal.coe_lt_coe.2 ht.2⟩⟩
  constructor
  · intro hg
    obtain ⟨t, ht1, ht2⟩ := exists_between hg.lt
    obtain ⟨D, p, F, o, e, β, hb, V, hV, hin⟩ := hF7 t (pos_of_gt ht1) (hg.empty t ⟨ht1, ht2⟩)
    have hs0 : 0 ≤ fillStart β V := by
      by_contra hneg
      exact hF9 D p F o e β hb V hV 0 h0 ⟨by simpa using hneg, by simpa using t.2.trans_lt hin.2⟩
    have hg' := key D p F o e β V hb hV ⟨_, hs0⟩ ⟨_, hs0.trans (hin.1.trans hin.2).le⟩ rfl rfl
    have h1 : (⟨_, hs0⟩ : ℝ≥0) < t := hin.1
    have h2 : t < (⟨_, hs0.trans (hin.1.trans hin.2).le⟩ : ℝ≥0) := hin.2
    have e1 : c = ⟨_, hs0⟩ := le_antisymm (not_lt.1 fun hlt => hg'.empty c ⟨hlt, ht1.trans h2⟩ hg.left)
      (not_lt.1 fun hlt => hg.empty _ ⟨hlt, h1.trans ht2⟩ hg'.left)
    have e2 : d = ⟨_, hs0.trans (hin.1.trans hin.2).le⟩ := le_antisymm (not_lt.1 fun hlt => hg.empty _ ⟨ht1.trans h2, hlt⟩ hg'.right)
      (not_lt.1 fun hlt => hg'.empty d ⟨h1.trans ht2, hlt⟩ hg.right)
    exact ⟨D, p, F, o, e, β, hb, V, hV, congrArg NNReal.toReal e1, congrArg NNReal.toReal e2⟩
  · rintro ⟨D, p, F, o, e, β, hb, V, hV, hc, hd⟩
    exact key D p F o e β V hb hV c d hc hd

/-- **Proposition 25.2** for the future half at the time `a`: the open filling intervals are exactly the gaps of the ancestor-free set `F`; in each
bead the time reversal of the critical chord is traced by the curve at the times of `F`, the two ends of every gap being identified. -/
theorem thm25_2 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let A := ancFree (incrZ (lengthPair γ (h x) η) a)
      (∀ c d : ℝ≥0, IsGap A c d ↔ ∃ D p F o e β, BeadPath γ (h x) η a D p F o e β ∧
        ∃ V ∈ (inChord p).faces, (c : ℝ) = fillStart β V ∧ (d : ℝ) = fillEnd β V) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → o ∈ A ∧ e ∈ A ∧
        ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc o e) ∧ AntitoneOn θ (Icc o e) ∧ θ o = 1 ∧ θ e = 0 ∧
          (∀ u ∈ A, o ≤ u → u ≤ e → β u = (inChord p).run (θ u)) ∧
          ∀ u v : ℝ≥0, o ≤ u → u < v → v ≤ e → (θ u = θ v ↔ ∃ c d, IsGap A c d ∧ c ≤ u ∧ v ≤ d) := by
  filter_upwards [gaps_iff hγ P h ξ hC a, MoT.S25FL10.n25_Fl10 hγ P h ξ hC a] with x h1 h2 using ⟨h1, h2⟩

end MoT.Sk25
