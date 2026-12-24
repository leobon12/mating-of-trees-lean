import MoT.Sk27Def
import MoT.S25FL7
import MoT.S25FL9
import MoT.S25FL10A
import MoT.S25JC

/-!
# 27.C2, part B: the gaps are the filling intervals of the listed beads

`gaps`: the gaps of the ancestor-free set are the filling intervals (the argument of `Sk25JoinB.gaps_iff`, which is in a join file and not imported).
`bead_order`: the beads are ordered by their labels and by their times (19.N19.3). `ae_list`: both, for the beads of a list `r` of the half with a
lift `b` of the curve; each filling interval belongs to one entry and one component.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CB

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.Sec25Comp

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

/-! ## The gaps -/

/-- What the gap argument uses of 25.Fl2: each component is open and has one block. -/
def Blocks (Γ : Curve) (β : ℝ → Sph) : Prop := ∀ V ∈ Γ.faces, IsOpen V ∧ Sec25Comp.IsBlock β V

section Meet

variable {h : PlaneField} {η : Contour} {a : ℝ} {D D' V V' : Region} {p p' : Dec hWin 1} {F F' : SphereMap} {o e o' e' : ℝ≥0} {β β' : ℝ → Sph}

/-- Two filling intervals which overlap have a common visit, so they are in one bead. -/
theorem meet (hb : BeadPath γ h η a D p F o e β) (hb' : BeadPath γ h η a D' p' F' o' e' β') (hB : Blocks (inChord p) β)
    (hB' : Blocks (inChord p') β') (hV : V ∈ (inChord p).faces) (hV' : V' ∈ (inChord p').faces) {l r : ℝ} (hlr : l < r)
    (h1 : Ioo l r ⊆ Icc (fillStart β V) (fillEnd β V)) (h2 : Ioo l r ⊆ Icc (fillStart β' V') (fillEnd β' V')) :
    D = D' ∧ ∃ t, β t ∈ V ∧ β' t ∈ V' := by
  obtain ⟨m, hm⟩ := exists_between hlr
  obtain ⟨u, hu1, hu2⟩ := mem_closure_iff.1 ((hB V hV).2.dense ▸ h1 hm : m ∈ closure (β ⁻¹' V)) _ isOpen_Ioo hm
  obtain ⟨v, ⟨-, hv2⟩, hv3⟩ := mem_closure_iff.1 ((hB' V' hV').2.dense ▸ h2 hu1 : u ∈ closure (β' ⁻¹' V')) _
    (isOpen_Ioo.inter ((hB V hV).1.preimage hb.cont)) ⟨hu1, hu2⟩
  have key : ∀ {D p F o e β V}, BeadPath γ h η a D p F o e β → V ∈ (inChord p).faces → β v ∈ V → pt (η.η (a + v)) ∈ D := by
    intro D p F o e β V hb hV hv
    have hh : β v ∈ half := (N49_3Fin.face_sub hV hv).1
    have h3 : (o : ℝ) < v := not_le.1 fun h => N17_2Comp.pole_not_mem_half (hb.before v h ▸ hh)
    have h4 : v < e := not_le.1 fun h => by
      obtain ⟨w, hw, he⟩ := hb.after v h ▸ hh
      have : w = 0 := OnePoint.coe_injective he
      exact lt_irrefl (0 : ℝ) (by simpa [this] using (show 0 < w.im from hw))
    rw [← hb.lift v ⟨h3.le, h4.le⟩]
    exact hb.chart.1.1.2.2.1.mapsTo hh
  obtain ⟨x, -, rfl⟩ := hb.bead.comp
  obtain ⟨y, -, rfl⟩ := hb'.bead.comp
  exact ⟨(connectedComponentIn_eq (key hb hV hv2)).trans (connectedComponentIn_eq (key hb' hV' hv3)).symm, v, hv2, hv3⟩

/-- Two components which share a visit, in two charts of one bead, have the same filling interval. -/
theorem same_fill {s : ℝ} (hs : 0 < s) (hβ : ∀ u, β u = dilation s (β' u))
    (hf : ∀ V, V ∈ (inChord p').faces ↔ dilation s '' V ∈ (inChord p).faces) (hV : V ∈ (inChord p).faces) (hV' : V' ∈ (inChord p').faces)
    {t : ℝ} (h1 : β t ∈ V) (h2 : β' t ∈ V') : fillStart β V = fillStart β' V' ∧ fillEnd β V = fillEnd β' V' := by
  have hVV : V = dilation s '' V' := by
    have h3 : β t ∈ dilation s '' V' := hβ t ▸ mem_image_of_mem _ h2
    obtain ⟨x, -, rfl⟩ := hV
    obtain ⟨y, -, e⟩ := (hf V').1 hV'
    rw [e] at h3 ⊢
    exact (connectedComponentIn_eq h1).trans (connectedComponentIn_eq h3).symm
  have hpre : β ⁻¹' V = β' ⁻¹' V' := by
    ext t
    rw [mem_preimage, mem_preimage, hβ, hVV, (S25J.dil_inj hs).mem_set_image]
  exact ⟨by rw [fillStart, fillStart, hpre], by rw [fillEnd, fillEnd, hpre]⟩

end Meet

/-- **The gaps are the filling intervals**, in the form of `Sk25JoinB.gaps_iff`; and the components are open and have blocks. -/
theorem gaps (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → Blocks (inChord p) β) ∧
      ∀ c d : ℝ≥0, IsGap (ancFree (incrZ (lengthPair γ (h x) η) a)) c d ↔ ∃ D p F o e β, BeadPath γ (h x) η a D p F o e β ∧
        ∃ V ∈ (inChord p).faces, (c : ℝ) = fillStart β V ∧ (d : ℝ) = fillEnd β V := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨σ, r, -, -, h19⟩ := MoT.SkB.thm19_3 γ hγ'
  filter_upwards [MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC a, S25FL7.n25_Fl7 hγ P h ξ hC a, S25FL9.n25_Fl9 hγ P h ξ hC a, S25J.n25_J2 hγ P h ξ hC a,
    (h19 P h ξ hC).2.1] with x hF2 hF7 hF9 hJ hZ
  intro η
  have hB : ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → Blocks (inChord p) β := fun D p F o e β hb V hV => by
    obtain ⟨-, -, -, -, -, -, g⟩ := hF2.2.2 D p F o e β hb
    exact ⟨N49_3Fin.face_open hV, (g V hV).1⟩
  refine ⟨hB, fun c d => ?_⟩
  set A := ancFree (incrZ (lengthPair γ (h x) η) a) with hA
  have h0 : (0 : ℝ≥0) ∈ A := Pf.S02_C4.zero_mem_ancFree
  -- filling intervals which overlap are equal
  have hsame : ∀ {D p F o e β V D' p' F' o' e' β' V'}, BeadPath γ (h x) η a D p F o e β → BeadPath γ (h x) η a D' p' F' o' e' β' →
      V ∈ (inChord p).faces → V' ∈ (inChord p').faces → ∀ {l r : ℝ}, l < r → Ioo l r ⊆ Icc (fillStart β V) (fillEnd β V) →
      Ioo l r ⊆ Icc (fillStart β' V') (fillEnd β' V') → fillStart β V = fillStart β' V' ∧ fillEnd β V = fillEnd β' V' := by
    intro D p F o e β V D' p' F' o' e' β' V' hb hb' hV hV' l r hlr h1 h2
    obtain ⟨rfl, t, ht, ht'⟩ := meet hb hb' (hB _ _ _ _ _ _ hb) (hB _ _ _ _ _ _ hb') hV hV' hlr h1 h2
    obtain ⟨s, k1, k2, -, -, k3⟩ := hJ _ _ _ _ _ _ _ _ _ _ _ hb hb'
    exact same_fill k1 k2 k3 hV hV' ht ht'
  -- a filling interval is a gap
  have key : ∀ D p F o e β V, BeadPath γ (h x) η a D p F o e β → V ∈ (inChord p).faces → ∀ c d : ℝ≥0,
      (c : ℝ) = fillStart β V → (d : ℝ) = fillEnd β V → IsGap A c d := by
    intro D p F o e β V hb hV c d hc hd
    have hlt : c < d := NNReal.coe_lt_coe.1 (by rw [hc, hd]; exact (hB _ _ _ _ _ _ hb V hV).2.lt)
    have hcd : (c : ℝ) < d := NNReal.coe_lt_coe.2 hlt
    have hend : ∀ w : ℝ≥0, w = c ∨ w = d → w ∈ A := by
      intro w hw
      by_contra hwA
      obtain ⟨D', p', F', o', e', β', hb', V', hV', hin⟩ := hF7 w (pos_iff_ne_zero.2 fun h => hwA (h ▸ h0)) hwA
      rcases hw with rfl | rfl
      · have := hsame hb hb' hV hV' (l := w) (r := min d (fillEnd β' V')) (lt_min hcd hin.2)
          (fun t ht => ⟨hc ▸ ht.1.le, hd ▸ (ht.2.trans_le (min_le_left _ _)).le⟩)
          (fun t ht => ⟨(hin.1.trans ht.1).le, (ht.2.trans_le (min_le_right _ _)).le⟩)
        exact absurd (this.1 ▸ hc) hin.1.ne'
      · have := hsame hb hb' hV hV' (l := max c (fillStart β' V')) (r := w) (max_lt hcd hin.1)
          (fun t ht => ⟨hc ▸ ((le_max_left _ _).trans_lt ht.1).le, hd ▸ ht.2.le⟩)
          (fun t ht => ⟨((le_max_right _ _).trans_lt ht.1).le, (ht.2.trans hin.2).le⟩)
        exact absurd (this.2 ▸ hd) hin.2.ne
    exact ⟨hlt, hend c (Or.inl rfl), hend d (Or.inr rfl), fun t ht htA => hF9 D p F o e β hb V hV t htA
      ⟨hc ▸ NNReal.coe_lt_coe.2 ht.1, hd ▸ NNReal.coe_lt_coe.2 ht.2⟩⟩
  constructor
  · intro hg
    obtain ⟨t, ht1, ht2⟩ := exists_between hg.lt
    obtain ⟨D, p, F, o, e, β, hb, V, hV, hin⟩ := hF7 t (pos_of_gt ht1) (hg.empty t ⟨ht1, ht2⟩)
    have hs0 : 0 ≤ fillStart β V := o.2.trans (S25FL10.fill_inside hb hV (hin.1.trans hin.2)).1
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ≥0, (c' : ℝ) = fillStart β V := ⟨⟨_, hs0⟩, rfl⟩
    obtain ⟨d', hd'⟩ : ∃ d' : ℝ≥0, (d' : ℝ) = fillEnd β V := ⟨⟨_, hs0.trans (hin.1.trans hin.2).le⟩, rfl⟩
    have hg' := key D p F o e β V hb hV c' d' hc' hd'
    have h1 : c' < t := NNReal.coe_lt_coe.1 (hc' ▸ hin.1)
    have h2 : t < d' := NNReal.coe_lt_coe.1 (hd' ▸ hin.2)
    obtain rfl : c = c' := le_antisymm (not_lt.1 fun hlt => hg'.empty c ⟨hlt, ht1.trans h2⟩ hg.left)
      (not_lt.1 fun hlt => hg.empty _ ⟨hlt, h1.trans ht2⟩ hg'.left)
    obtain rfl : d = d' := le_antisymm (not_lt.1 fun hlt => hg.empty _ ⟨ht1.trans h2, hlt⟩ hg'.right)
      (not_lt.1 fun hlt => hg'.empty d ⟨h1.trans ht2, hlt⟩ hg.right)
    exact ⟨D, p, F, o, e, β, hb, V, hV, hc', hd'⟩
  · rintro ⟨D, p, F, o, e, β, hb, V, hV, hc, hd⟩
    exact key D p F o e β V hb hV c d hc hd

/-! ## The order of the beads -/

/-- Two beads are ordered in the same way by their labels and by their times. -/
theorem bead_order (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D D', IsComp (openHalf η a) D → IsComp (openHalf η a) D' → D ≠ D' →
        ((outward η a .right).firstIn D < (outward η a .right).firstIn D' ∧
          ∀ u ∈ SkB.beadTimes η a .right D, ∀ v ∈ SkB.beadTimes η a .right D', u < v) ∨
        ((outward η a .right).firstIn D' < (outward η a .right).firstIn D ∧
          ∀ u ∈ SkB.beadTimes η a .right D', ∀ v ∈ SkB.beadTimes η a .right D, u < v) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have h2 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  filter_upwards [MoT.S19BRA.n19_3_lift γ hγ' P h ξ hC a .right, MoT.S19BRA.n19_3_read γ hγ' P h ξ hC a .right] with x h1 h3
  intro η D D' hD hD' hne
  obtain ⟨⟨r, hr⟩, hL⟩ := h1
  obtain ⟨V, F, b, H⟩ := SkB.exists_halfLift hL hr
  have R := h3 r V F b H
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := H.all D hD
  obtain ⟨m, ⟨hm, rfl⟩, -⟩ := H.all D' hD'
  have hl : ∀ n, (r n).isSome → lab r n = (outward η a .right).firstIn (V n) := fun n hn => by
    obtain ⟨⟨l, p⟩, e⟩ := Option.isSome_iff_exists.1 hn
    rw [← (H.entry n l p e).1]; simp [lab, e]
  have hdis := R.disjoint n m hn hm fun h => hne (h ▸ rfl)
  have o1 := R.order n m hn hm
  have o2 := R.order m n hm hn
  rw [hl n hn, hl m hm] at o1 o2
  obtain ⟨s, t, -, hst, e1⟩ := (R.thin h2).1 n hn
  obtain ⟨s', t', -, hst', e2⟩ := (R.thin h2).1 m hm
  rw [e1, e2] at hdis o1 o2 ⊢
  rcases le_total s s' with hs | hs
  · have hlt : t < s' := by
      by_contra hc
      exact disjoint_left.1 hdis ⟨hs, not_lt.1 hc⟩ ⟨le_rfl, hst'.le⟩
    have : ∀ u ∈ Icc s t, ∀ v ∈ Icc s' t', u < v := fun u hu v hv => hu.2.trans_lt (hlt.trans_le hv.1)
    exact Or.inl ⟨o1.2 this, this⟩
  · have hlt : t' < s := by
      by_contra hc
      exact disjoint_left.1 hdis ⟨le_rfl, hst.le⟩ ⟨hs, not_lt.1 hc⟩
    have : ∀ u ∈ Icc s' t', ∀ v ∈ Icc s t, u < v := fun u hu v hv => hu.2.trans_lt (hlt.trans_le hv.1)
    exact Or.inr ⟨o2.2 this, this⟩

/-! ## The list -/

/-- **The beads of a list `r` of the half with a lift `b`**: their charts and curves, their order, and the gaps as filling intervals. -/
structure ListRead (γ : ℝ) (h : PlaneField) (η : Contour) (r : RawChain (Dec hWin 1)) (b : ℝ≥0 → Pos) (D : ℕ → Region) (F : ℕ → SphereMap)
    (o e : ℕ → ℝ≥0) (β : ℕ → ℝ → Sph) : Prop where
  bead : ∀ i l p, r i = some (l, p) → BeadPath γ h η 0 (D i) p (F i) (o i) (e i) (β i) ∧ ∀ u : ℝ≥0, (b u).2.1 i = exchange (β i u)
  order : ∀ i l p j l' p', r i = some (l, p) → r j = some (l', p') → i ≠ j → (l < l' ∧ e i < o j) ∨ (l' < l ∧ e j < o i)
  comp : ∀ s t, IsGap (ancFree (futPath γ h η)) s t → ∃ i l p, r i = some (l, p) ∧ ∃ V ∈ (inChord p).faces,
    (s : ℝ) = fillStart (β i) V ∧ (t : ℝ) = fillEnd (β i) V
  gap : ∀ i l p, r i = some (l, p) → ∀ V ∈ (inChord p).faces, ∃ s t, IsGap (ancFree (futPath γ h η)) s t ∧
    (s : ℝ) = fillStart (β i) V ∧ (t : ℝ) = fillEnd (β i) V
  uniq : ∀ i l p V i' l' p' V', r i = some (l, p) → V ∈ (inChord p).faces → r i' = some (l', p') → V' ∈ (inChord p').faces →
    fillStart (β i) V = fillStart (β i') V' → fillEnd (β i) V = fillEnd (β i') V' → i = i' ∧ V = V'

/-- The ancestor-free set does not change under a translation of the path. -/
theorem ancFree_incr (Z : ℝ → ℝ × ℝ) : ancFree (incrZ Z 0) = ancFree fun t : ℝ≥0 => Z t := by
  have h : ∀ s t, IsAnc (incrZ Z 0) s t ↔ IsAnc (fun t : ℝ≥0 => Z t) s t := fun s t => by
    simp [IsAnc, incrZ]
  ext t
  simp only [ancFree, mem_ofPred_eq, h]

theorem ae_list (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ r, IsHalf γ (h x) η 0 .right r → ∀ b, Sk27.Lift γ (h x) η r b → ∃ D F o e β, ListRead γ (h x) η r b D F o e β := by
  filter_upwards [gaps hγ P h ξ hC 0, bead_order hγ P h ξ hC 0, S25J.n25_J2 hγ P h ξ hC 0] with x hG hO hJ
  intro η r hr b hb
  obtain ⟨hB, hG⟩ := hG
  have hA : ancFree (incrZ (lengthPair γ (h x) η) 0) = ancFree (futPath γ (h x) η) := ancFree_incr _
  have hG : ∀ s t : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) s t ↔ ∃ D p F o e β, BeadPath γ (h x) η 0 D p F o e β ∧
      ∃ V ∈ (inChord p).faces, (s : ℝ) = fillStart β V ∧ (t : ℝ) = fillEnd β V := fun s t => by rw [← hA]; exact hG s t
  have key : ∀ i, ∃ D F o e β, ∀ l p, r i = some (l, p) → l = (outward η 0 .right).firstIn D ∧ BeadPath γ (h x) η 0 D p F o e β ∧
      ∀ u : ℝ≥0, (b u).2.1 i = exchange (β u) := by
    intro i
    rcases hi : r i with _ | ⟨l, p⟩
    · exact ⟨∅, id, 0, 0, fun _ => pole, fun l p h => by simp at h⟩
    · obtain ⟨D, F, o, e, β, h1, h2, h3⟩ := hb.bead i l p hi
      refine ⟨D, F, o, e, β, fun l' p' h' => ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj h')
      exact ⟨h1, h2, h3⟩
  choose D F o e β H using key
  -- the beads are those of `IsHalf`
  obtain ⟨V, hV1, hV2⟩ := hr
  have hDV : ∀ i l p, r i = some (l, p) → D i = V i := fun i l p hi => by
    obtain ⟨h1, h2, -⟩ := H i l p hi
    obtain ⟨g1, g2, -⟩ := hV1 i l p hi
    by_contra hne
    rcases hO _ _ h2.bead.comp g1 hne with h3 | h3
    · exact absurd (h1.symm.trans g2) h3.1.ne
    · exact absurd (h1.symm.trans g2) h3.1.ne'
  have hinj : ∀ i l p j l' p', r i = some (l, p) → r j = some (l', p') → D i = D j → i = j := fun i l p j l' p' hi hj he => by
    obtain ⟨n, -, hn⟩ := hV2 _ (hV1 j l' p' hj).1
    rw [hn i ⟨by rw [hi]; rfl, (hDV i l p hi).symm.trans (he.trans (hDV j l' p' hj))⟩, hn j ⟨by rw [hj]; rfl, rfl⟩]
  refine ⟨D, F, o, e, β, fun i l p hi => (H i l p hi).2, fun i l p j l' p' hi hj hij => ?_, fun s t hst => ?_, fun i l p hi W hW => ?_,
    fun i l p W i' l' p' W' hi hW hi' hW' e1 e2 => ?_⟩
  · obtain ⟨h1, h2, -⟩ := H i l p hi
    obtain ⟨g1, g2, -⟩ := H j l' p' hj
    have hoe := NNReal.coe_le_coe.2 h2.lt.le
    have hoe' := NNReal.coe_le_coe.2 g2.lt.le
    have h3 := hO _ _ h2.bead.comp g2.bead.comp fun he => hij (hinj i l p j l' p' hi hj he)
    rw [h2.times, g2.times, ← h1, ← g1] at h3
    exact h3.imp (fun h => ⟨h.1, NNReal.coe_lt_coe.1 (h.2 _ (right_mem_Icc.2 hoe) _ (left_mem_Icc.2 hoe'))⟩)
      fun h => ⟨h.1, NNReal.coe_lt_coe.1 (h.2 _ (right_mem_Icc.2 hoe') _ (left_mem_Icc.2 hoe))⟩
  · obtain ⟨D', p', F', o', e', β', hb', W, hW, h1, h2⟩ := (hG s t).1 hst
    obtain ⟨i, ⟨hi, rfl⟩, -⟩ := hV2 D' hb'.bead.comp
    obtain ⟨⟨l, p⟩, hi⟩ := Option.isSome_iff_exists.1 hi
    have hbi := (H i l p hi).2.1
    rw [← hDV i l p hi] at hb'
    obtain ⟨c, k1, k2, -, -, k3⟩ := hJ _ _ _ _ _ _ _ _ _ _ _ hbi hb'
    obtain ⟨u, hu⟩ := (hB _ _ _ _ _ _ hb' W hW).2.nonempty
    have := same_fill k1 k2 k3 ((k3 W).1 hW) hW (t := u) (k2 u ▸ mem_image_of_mem _ hu) hu
    exact ⟨i, l, p, hi, _, (k3 W).1 hW, h1.trans this.1.symm, h2.trans this.2.symm⟩
  · have hbi := (H i l p hi).2.1
    have hlt := (hB _ _ _ _ _ _ hbi W hW).2.lt
    have hs0 : 0 ≤ fillStart (β i) W := (o i).2.trans (S25FL10.fill_inside hbi hW hlt).1
    exact ⟨⟨_, hs0⟩, ⟨_, hs0.trans hlt.le⟩, (hG _ _).2 ⟨_, _, _, _, _, _, hbi, W, hW, rfl, rfl⟩, rfl, rfl⟩
  · have hbi := (H i l p hi).2.1
    have hbi' := (H i' l' p' hi').2.1
    have hBi := hB _ _ _ _ _ _ hbi
    obtain ⟨h1, t, h2, h3⟩ := meet hbi hbi' hBi (hB _ _ _ _ _ _ hbi') hW hW' (hBi W hW).2.lt Ioo_subset_Icc_self
      (by rw [← e1, ← e2]; exact Ioo_subset_Icc_self)
    obtain rfl := hinj _ _ _ _ _ _ hi hi' h1
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (Option.some.inj (hi.symm.trans hi'))
    refine ⟨rfl, ?_⟩
    obtain ⟨x, -, rfl⟩ := hW
    obtain ⟨y, -, rfl⟩ := hW'
    exact (connectedComponentIn_eq h2).trans (connectedComponentIn_eq h3).symm

end MoT.S27CB
