import MoT.S25BRC

/-!
# 25.J1: the flats of the domain left over are the filling intervals

`flats`: the deterministic part. That every open time interval of the filling visits a component is the density of the visits of a dense list
(`denseVisits`, from `n48_5`), each point of which is in its cell (`chordInsertions`, from 25.Fl1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal Real Classical

namespace MoT.S25J

open MoT.Sfc MoT.Sk25 MoT.Sec25Comp IGBlueprint.Lib

/-! ## The visits of the components are dense in the filling -/

/-- Between any two times the curve `A` visits a component of `Γ`. -/
def OftenIn (A Γ : Curve) : Prop :=
  ∀ s t : ℝ, s ∈ unitInterval → t ∈ unitInterval → s < t → ∃ r ∈ Ioo s t, ∃ V ∈ Γ.faces, A.run r ∈ V

/-- What the auxiliary field must satisfy. -/
def GoodField (K : ℝ) (g : HField) : Prop :=
  (∀ c : ℝ, 0 < c → chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c)) ∧
    ∃ z : SeedList, (pairedFill K g).denseVisits z ∧ ∀ i, ∃ V ∈ (graphPath K (criticalPair K) g).faces, pt (z i) ∈ V

open scoped ENNReal in
theorem ae_goodField (hCh : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) (K : ℝ) (hK : narrow K) : ∀ᵐ g ∂(criticalPair K).field K, GoodField K g := by
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  have h1 : FillingGraph K (criticalPair K) (pairedFill K) := (n48_5 K hK).2.1.1.1
  filter_upwards [hCh K hK, h1.2.2.2.2 z hz, Pf.S25_Fl1.chordInsertions_pairedFill K hK z hz] with g g1 g2 g3
  refine ⟨fun c hc => (g1 c hc).2, z, g2, fun i => ?_⟩
  obtain ⟨-, -, -, hfaces, T, -, hall⟩ := g3
  exact ⟨_, hfaces ▸ mem_range_self i, (hall i).1.1.1.2.2.1⟩

/-- In every chart of the bead the filling visits components all the time. -/
theorem GoodField.often {K : ℝ} {g : HField} (hg : GoodField K g) {c : ℝ} (hc : 0 < c) :
    OftenIn ((pairedFill K g).map (dilation c)) (chordOf ((pairedFill K g).map (dilation c))) := by
  obtain ⟨g1, z, ⟨hz1, hz2⟩, hz3⟩ := hg
  rw [g1 c hc]
  set B := pairedFill K g
  have hq : Continuous (dilation c ∘ B.run) := (dil_cont hc).comp (N17_2Window.continuous_run B)
  obtain ⟨φ, h1, h2, h3⟩ := N5_2Fin.exists_clock hq.continuousOn
  have hφ : Continuous φ := h1.continuous_of_surjective h2
  have hθ : Continuous fun r : ℝ => (φ (projIcc 0 1 zero_le_one r) : ℝ) := by fun_prop
  intro s t hs ht hst
  obtain ⟨m, hm⟩ := h2 ⟨(s + t) / 2, ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩⟩
  have hop : IsOpen ((fun r : ℝ => (φ (projIcc 0 1 zero_le_one r) : ℝ)) ⁻¹' Ioo s t) := isOpen_Ioo.preimage hθ
  have hmem : (m : ℝ) ∈ (fun r : ℝ => (φ (projIcc 0 1 zero_le_one r) : ℝ)) ⁻¹' Ioo s t := by
    simp only [mem_preimage, projIcc_val, hm]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨_, hr, i, rfl⟩ := mem_closure_iff.1 (hz2 m.2) _ hop hmem
  obtain ⟨u, ⟨hu, hu'⟩, -⟩ := hz1 i
  obtain ⟨k1, k2⟩ := _root_.IGBlueprint.Lib.N17_2Step.firstTime_spec (c := B) (z := pt (z i)) ⟨u, hu, hu'⟩
  obtain ⟨V, hV, hzV⟩ := hz3 i
  refine ⟨_, hr, dilation c '' V, (faces_dil hc _ V).1 hV, ?_⟩
  simp only [projIcc_of_mem zero_le_one k1]
  have h4 := h3 ⟨_, k1⟩
  rw [show B.map (dilation c) = Curve.ofFun (dilation c ∘ B.run) from rfl, h4]
  exact ⟨_, hzV, (congrArg (dilation c) k2).symm⟩

/-! ## The deterministic part -/

/-- **The flats are the filling intervals**, for one bead. -/
theorem flats {A Γ : Curve} {β : ℝ → Sph} {ψ T : ℝ → ℝ} {o e : ℝ}
    (hc : Continuous ψ) (hm : Antitone ψ) (hI : ∀ u, ψ u ∈ unitInterval) (hs : SurjOn ψ (Icc o e) unitInterval)
    (hr : ∀ u, A.run (ψ u) = β u) (hin : ∀ u, β u ∈ half → u ∈ Icc o e)
    (hne : ∀ u v, o ≤ u → u < v → v ≤ e → ¬∀ w ∈ Icc u v, β w = β u)
    (hT : A.collapse half pole Γ T)
    (hV : ∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧ ∃ t, ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V))
    (hd : OftenIn A Γ) (u : ℝ) :
    (∃ c d, o ≤ c ∧ c < u ∧ u < d ∧ d ≤ e ∧ leftOver β c = leftOver β d) ↔
      ∃ V ∈ Γ.faces, u ∈ Ioo (fillStart β V) (fillEnd β V) := by
  have hl : ∀ c d, leftOver β c = leftOver β d ↔ T (ψ c) = T (ψ d) := fun c d => by
    have hs' : ∀ r ∈ unitInterval, ∃ v, ψ v = r := fun r h => (hs h).imp fun _ h => h.2
    rw [leftOver_eq hm hI hs' hr, leftOver_eq hm hI hs' hr]
    exact ((hT.2.2.2 _ (hI c)).2.2 _ (hI d)).symm
  have hsub : ∀ V ∈ Γ.faces, β ⁻¹' V ⊆ Icc o e := fun V hV' v hv => hin v (by
    obtain ⟨x, -, rfl⟩ := hV'
    exact (connectedComponentIn_subset _ _ hv).1)
  have hbb : ∀ V, BddBelow (A.inRegion V) := fun V => bddBelow_Icc.mono fun t ht => ht.1
  have hba : ∀ V, BddAbove (A.inRegion V) := fun V => bddAbove_Icc.mono fun t ht => ht.1
  have hvis : ∀ V v, β v ∈ V → ψ v ∈ A.inRegion V := fun V v hv => ⟨hI v, by rw [hr]; exact hv⟩
  constructor
  · rintro ⟨c, d, h1, h2, h3, h4, h5⟩
    -- the clock moves on `[c, d]`
    have hstay : ∀ x y, o ≤ x → x < y → y ≤ e → ψ y < ψ x := fun x y hx hxy hy => by
      refine (hm hxy.le).lt_of_ne fun h => hne x y hx hxy hy fun w hw => ?_
      rw [← hr w, ← hr x, le_antisymm (hm hw.1) (h ▸ hm hw.2)]
    obtain ⟨r, hr', V, hVf, hrV⟩ := hd _ _ (hI d) (hI c) (hstay c d h1 (h2.trans h3) h4)
    obtain ⟨v, -, rfl⟩ := hs (show r ∈ unitInterval from ⟨(hI d).1.trans hr'.1.le, hr'.2.le.trans (hI c).2⟩)
    have hcv : c < v := not_le.1 fun h => absurd (hm h) (not_le.2 hr'.2)
    have hvd : v < d := not_le.1 fun h => absurd (hm h) (not_le.2 hr'.1)
    have hvV : v ∈ β ⁻¹' V := by rw [hr] at hrV; exact hrV
    obtain ⟨hB, t, ht⟩ := hV V hVf
    -- the two ends have the clock value of `V`
    have hTv : T (ψ v) = t := (ht _ (hI v)).2 ⟨csInf_le (hbb V) (hvis V v hvV), le_csSup (hba V) (hvis V v hvV)⟩
    have hTcd := (hl c d).1 h5
    have hTd : T (ψ d) = t := by
      refine le_antisymm (hTv ▸ hT.1.2.1 (hI d) (hI v) hr'.1.le) ?_
      rw [← hTcd, ← hTv]; exact hT.1.2.1 (hI v) (hI c) hr'.2.le
    have hc1 := (ht _ (hI c)).1 (hTcd.trans hTd)
    have hd1 := (ht _ (hI d)).1 hTd
    have hne' : (A.inRegion V).Nonempty := ⟨_, hvis V v hvV⟩
    refine ⟨V, hVf, lt_of_le_of_lt (not_lt.1 fun hlt => ?_) h2, h3.trans_le (not_lt.1 fun hlt => ?_)⟩
    · have hfv : fillStart β V ≤ v := csInf_le hB.below hvV
      refine absurd (hstay c _ h1 hlt (hfv.trans (hvd.le.trans h4))) (not_lt.2 (hc1.2.trans (csSup_le hne' fun r hr2 => ?_)))
      obtain ⟨w, -, rfl⟩ := hs hr2.1
      exact hm (csInf_le hB.below (show w ∈ β ⁻¹' V by rw [mem_preimage, ← hr]; exact hr2.2))
    · have hfv : v ≤ fillEnd β V := le_csSup hB.above hvV
      refine absurd (hstay _ d (h1.trans (hcv.le.trans hfv)) hlt h4) (not_lt.2 (le_trans (le_csInf hne' fun r hr2 => ?_) hd1.1))
      obtain ⟨w, -, rfl⟩ := hs hr2.1
      exact hm (le_csSup hB.above (show w ∈ β ⁻¹' V by rw [mem_preimage, ← hr]; exact hr2.2))
  · rintro ⟨V, hVf, hu⟩
    obtain ⟨hB, t, ht⟩ := hV V hVf
    have hcl : Icc (fillStart β V) (fillEnd β V) ⊆ Icc o e := hB.dense ▸ closure_minimal (hsub V hVf) isClosed_Icc
    have hcl' : ∀ w ∈ Icc (fillStart β V) (fillEnd β V), T (ψ w) = t := fun w hw => by
      refine (ht _ (hI w)).2 ?_
      have : closure (β ⁻¹' V) ⊆ ψ ⁻¹' Icc (A.firstIn V) (A.lastIn V) :=
        closure_minimal (fun v hv => ⟨csInf_le (hbb V) (hvis V v hv), le_csSup (hba V) (hvis V v hv)⟩) (isClosed_Icc.preimage hc)
      exact this (hB.dense ▸ hw)
    have h1 := left_mem_Icc.2 hB.lt.le
    have h2 := right_mem_Icc.2 hB.lt.le
    exact ⟨_, _, (hcl h1).1, hu.1, hu.2, (hcl h2).2, (hl _ _).2 ((hcl' _ h1).trans (hcl' _ h2).symm)⟩

/-! ## The piece -/

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω]

open scoped ENNReal in
theorem n25_J1_of (hB : (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (∀ D, IsComp (openHalf η a) D → ∃ p, Sfc.IsBlock γ (h x) (outward η a .right) D p) ∧
      (∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ F o e β, BeadPath γ (h x) η a D p F o e β) ∧
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β →
        let A := readIn p
        let Γ := inChord p
        Γ.start = pt 0 ∧ Γ.finish = pole ∧ Γ.singleBirths ∧ frontier half ⊆ Γ.trace ∧ A.projectsTo half pole Γ ∧
        (∃ T, A.collapse half pole Γ T ∧ ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧
          ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V)) ∧
        ∀ V ∈ Γ.faces, Sec25Comp.IsBlock β V ∧
          ∃ s φ u, IsSwallowed (bigK γ) Γ A V s φ u ∧ fillRoot β V = φ pole)) (hTr : (∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ)
    (Q : HField → Prop) (hQ : ∀ᵐ g ∂noise γ, Q g),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p, IsComp (openHalf η a) D → Sfc.IsBlock γ (h x) (outward η a .right) D p →
        ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ readIn p = (pairedFill (bigK γ) g).map (dilation c))) (hCh : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c)))
    (hQ : type_of% @Pf.S17_N17_3.quantum_clock) (hAr : type_of% @Pf.S17_N17_3.n17_3_area)
    (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ u ∈ Ioo (o : ℝ) e,
        (∃ c d, (o : ℝ) ≤ c ∧ c < u ∧ u < d ∧ d ≤ e ∧ leftOver β c = leftOver β d) ↔
          ∃ V ∈ (inChord p).faces, u ∈ Ioo (fillStart β V) (fillEnd β V) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  filter_upwards [hB hγ P h ξ hC a, hTr hγ P h ξ hC a _ (ae_goodField hCh _ (narrow_bigK hγ)),
    hQ γ hγ' P h ξ hC, hAr γ hγ' P h ξ hC] with x h1 h2 h3 h4
  intro _ D p F o e β H u _
  obtain ⟨ψ, k1, k2, k3, k4, k5⟩ := exists_clock H
  obtain ⟨-, -, -, -, -, ⟨T, hT, hT'⟩, hV⟩ := h1.2.2 D p F o e β H
  obtain ⟨c, hc, g, hg, hA⟩ := h2 D p H.bead.comp H.bead.isBlock
  refine flats k1 k2 k3 k4 k5 (fun v hv => ⟨not_lt.1 fun hlt => ?_, not_lt.1 fun hlt => ?_⟩)
    (fun u v hu huv hv => not_const H h3.2.2.1 h4.2.1.balls hu huv hv) hT
    (fun V hVf => ⟨(hV V hVf).1, (hT' V hVf).imp fun _ h => h.2⟩) ?_ u
  · exact Pf.S19_N19_U.pole_not_half (H.before v hlt.le ▸ hv)
  · exact Pf.S19_N19_U.pt_zero_not_half (H.after v hlt.le ▸ hv)
  · show OftenIn (readIn p) (chordOf (readIn p))
    rw [hA]; exact hg.often hc

/-- **25.J1, flats**: in every bead the filling intervals of the components of the chord are exactly the interiors of the nondegenerate intervals of
constancy of the domain left over. -/
theorem n25_J1 (hγ : γ ∈ Ioo (√2) 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ D p F o e β, BeadPath γ (h x) η a D p F o e β → ∀ u ∈ Ioo (o : ℝ) e,
        (∃ c d, (o : ℝ) ≤ c ∧ c < u ∧ u < d ∧ d ≤ e ∧ leftOver β c = leftOver β d) ↔
          ∃ V ∈ (inChord p).faces, u ∈ Ioo (fillStart β V) (fillEnd β V) :=
  n25_J1_of MoT.S25BRC.n25_Fl2_beads MoT.S25BRB.n25_Fl2_transfer MoT.S25BRA.n25_Fl2_chord Pf.S17_N17_3.quantum_clock Pf.S17_N17_3.n17_3_area hγ P h ξ hC a

end MoT.S25J
