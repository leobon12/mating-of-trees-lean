import MoT.Pf.S21_H1
import MoT.Pf.S21_H2d

/-!
# 21.H2: records are the banks

At a record time of colour `i` the curve is on the bank of colour `i` of the chart of the block which is being traversed, at
the point where the total bank length of the earlier blocks plus the length of the bank from `0` is the level of the record;
at a pinch the level is the total bank length of the closed blocks. Every point of every bank is so reached. From the one
open statement `h21_2_banks` (the banks at a time), 19.N19.3 (`n19_3_blocks`), 18.1, 20.1 and 21.H1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H2

open MoT MoT.Sfc MoT.Sec21H MoT.Pf.S21_H1

/-- On one event, at every listed or rational cut and for every choice of charts, the facts of part b. -/
lemma setting_ae (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      (∀ V, Blk η a e V → ∃ f b, BlockChart (outward η a e) V f b) ∧
      ∀ F : Region → SphereMap, (∀ V, Blk η a e V → ∃ b, BlockChart (outward η a e) V (F V) b) →
        Setting γ (h x) η a e F := by
  obtain ⟨σ, r, hσ, -, H⟩ := thm19_3 γ hγ
  have hBM := (H P h ξ hC).1
  obtain ⟨T', hT'⟩ : ∃ T' : ℕ → ℝ, range T' = range T ∪ range ((↑) : ℚ → ℝ) := by
    refine ⟨Sum.elim T ((↑) : ℚ → ℝ) ∘ (Denumerable.eqv (ℕ ⊕ ℚ)).symm, ?_⟩
    rw [(Denumerable.eqv (ℕ ⊕ ℚ)).symm.surjective.range_comp, Sum.elim_range]
  have : NeZero (volume : Measure (Fin 0 → ℝ)) := ⟨by
    rw [volume_pi, Measure.pi_of_empty]
    exact Measure.dirac_ne_zero⟩
  filter_upwards [MoT.Pf.S21_F0.classes_scalar hσ hBM, (lemma18_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) T' 0).1,
    thm20_1 γ hγ P h ξ hC (TopologicalSpace.denseSeq ℂ) (TopologicalSpace.denseRange_denseSeq ℂ),
    ae_all_iff.2 fun n => MoT.S19.n19_3_blocks γ hγ P h ξ hC (T' n), quantum_clock γ hγ P h ξ hC,
    h21_1_in γ hγ P h ξ hC T, h21_2_banks γ hγ P h ξ hC T]
    with x hF h18 h20 hbl hq h1 h2 a ha e
  intro η
  refine ⟨(h2 a ha e).1, fun F hch => ?_⟩
  have hbank := (h2 a ha e).2 F hch
  have h1' := h1 a ha e (fun V f => f = F V) (fun U hU => let ⟨b, hb⟩ := hch U hU; ⟨F U, b, rfl, hb⟩)
  rw [← hT'] at ha
  obtain ⟨n, rfl⟩ := ha
  obtain ⟨s, hs⟩ := h18.exists
  have hunb := fun i => (hF i).2.2.2.1
  exact
    { conts := hq.2.1.1
      zcont := fun i => (h20.1 i).cont
      unb := hunb
      walkc := fun i => ((h20.1 i).walks _).1
      walktop := fun i => ((h20.1 i).walks _).2.2
      glue := fun i => (h20.1 i).glue
      pass := fun i => one_passage hs (subset_union_left.trans subset_union_left) h20.1
        (fun j M t => (hunb j M t).2) (Or.inl (Or.inr (mem_range_self n))) i
      chart := fun V hV => let ⟨_, ⟨_, _, hc⟩, _⟩ := hch V hV; hc.1
      bank := fun i => (hbank i).1
      fill := fun i => (hbank i).2
      clos := fun U hU s₁ s₂ a1 a2 a3 a4 => ((hbl n e).1 U hU).2.1 s₁ ⟨a1, a2⟩ s₂ ⟨a3, a4⟩
      dense := (hbl n e).2.2.2
      same := h1' }

/-- **21.H2, where a record is.** Every block has a chart; for every choice `F` of charts, at a record time `τ` of colour `i`
at level `-x`: (a) if `τ` is inside the traversal of a block `V`, the curve is on the bank of colour `i` of its chart, and `x`
is the total bank length of the earlier blocks plus the length of the bank from `0` to that point; (b) if `τ` is inside no
traversal (a pinch), `x` is the total bank length of the blocks already closed. -/
theorem h21_2_record (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S := timesIn η a e
      (∀ V, IsComp W V → ∃ f b, BlockChart (outward η a e) V f b) ∧
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, BlockChart (outward η a e) V (F V) b) →
        ∀ (i : Side) (τ : ℝ), IsRec z i τ →
          let σ := chartSide e i
          let g := fun V => chg γ hWin (localCoord (F V)) (h x)
          (∀ V, IsComp W V → (∃ u ∈ S V, u < τ) → (∃ u ∈ S V, τ < u) →
            ∃ r : ℝ, 0 ≤ r ∧ (realPt (σ.sign * r), τ) ∈ landing η a e (F V) ∧
              ENNReal.ofReal (-coord i (z τ)) =
                (∑' V' : {V' : Region // IsComp W V' ∧ V' ≠ V ∧ ∀ u ∈ S V', ∀ v ∈ S V, u < v},
                    bankTotal γ (g V'.1) σ) + bankLen γ (g V) σ (Ioc 0 r)) ∧
          ((∀ V, IsComp W V → (∀ u ∈ S V, u ≤ τ) ∨ (∀ u ∈ S V, τ ≤ u)) →
            ENNReal.ofReal (-coord i (z τ)) =
              ∑' V : {V : Region // IsComp W V ∧ ∀ u ∈ S V, u ≤ τ}, bankTotal γ (g V.1) σ) := by
  filter_upwards [setting_ae γ hγ P h ξ hC T] with x hx a ha e
  intro η Z z W S
  obtain ⟨hch, hset⟩ := hx a ha e
  refine ⟨hch, fun F hF i τ hτ => ?_⟩
  have H := hset F hF
  have hz : ∀ s, coord i (z s) = yo γ (h x) η a e i s := fun s => by cases i <;> rfl
  set l := -(yo γ (h x) η a e i τ) with hl
  have hR : Rec (yo γ (h x) η a e i) l τ := by
    refine ⟨hτ.1, fun s hs => ?_, (neg_neg _).symm⟩
    have := hτ.2 s hs
    rw [hz, hz] at this
    linarith
  have hl0 : 0 ≤ l := by
    have := hR.2.1 0 ⟨le_rfl, hτ.1⟩
    rw [Setting.yo_zero] at this
    linarith
  intro σ g
  have hlz : -coord i (z τ) = l := by rw [hz]
  refine ⟨fun V hV h1 h2 => ?_, fun hp => ?_⟩
  · obtain ⟨u₁, hu1, h1⟩ := h1
    obtain ⟨u₂, hu2, h2⟩ := h2
    obtain ⟨r, hr, hq, hland⟩ := H.record_inside i hV hl0 hR hu1 h1 hu2 h2
    refine ⟨r, hr, hland, ?_⟩
    rw [hlz, ← hq]
    unfold qv Pb
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (H.bank i V hV).before.ne, ENNReal.ofReal_toReal (H.len_fin i hV r).ne]
    rfl
  · rw [hlz]
    exact H.record_pinch i hl0 hR hp

/-- **21.H2, continuous and onto the bank.** On each bank of each block the length from `0` is finite, continuous and strictly
increasing (so the point at a given length is a continuous function of the length), and each of its points is reached at a
record time of its colour, at the level given by that length. -/
theorem h21_2_onto (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, ∀ a ∈ range T ∪ range ((↑) : ℚ → ℝ), ∀ (e : Side),
      let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      let z : ℝ → ℝ × ℝ := fun u => Z (a + e.sign * u) - Z a
      let W := onSphere (win (halfImage η a e))
      let S := timesIn η a e
      ∀ F : Region → SphereMap, (∀ V, IsComp W V → ∃ b, BlockChart (outward η a e) V (F V) b) →
        ∀ (i : Side) (V : Region), IsComp W V →
          let σ := chartSide e i
          let g := fun V => chg γ hWin (localCoord (F V)) (h x)
          let len := fun r : ℝ => bankLen γ (g V) σ (Ioc 0 r)
          (∀ r, len r < ⊤) ∧ ContinuousOn len (Ici 0) ∧ StrictMonoOn len (Ici 0) ∧
          ∀ r : ℝ, 0 ≤ r → ∃ τ : ℝ, IsRec z i τ ∧ (realPt (σ.sign * r), τ) ∈ landing η a e (F V) ∧
            ENNReal.ofReal (-coord i (z τ)) =
              (∑' V' : {V' : Region // IsComp W V' ∧ V' ≠ V ∧ ∀ u ∈ S V', ∀ v ∈ S V, u < v},
                  bankTotal γ (g V'.1) σ) + len r := by
  filter_upwards [setting_ae γ hγ P h ξ hC T] with x hx a ha e
  intro η Z z W S F hF i V hV σ g len
  have H := (hx a ha e).2 F hF
  have hz : ∀ s, coord i (z s) = yo γ (h x) η a e i s := fun s => by cases i <;> rfl
  refine ⟨fun r => H.len_fin i hV r, (H.bank i V hV).cont, H.len_strict i hV, fun r hr => ?_⟩
  have hq0 := Setting.qv_nonneg (γ := γ) (h := h x) (η := η) (a := a) (e := e) (F := F) i (V := V) r
  have hR := rec_last (H.yo_cont i) (Setting.yo_zero i) (H.yo_unb i) hq0
  refine ⟨_, ⟨hR.1, fun s hs => ?_⟩, H.land_last i hV hr, ?_⟩
  · rw [hz, hz, hR.2.2]
    exact hR.2.1 s hs
  · rw [hz, hR.2.2, neg_neg]
    unfold qv Pb
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (H.bank i V hV).before.ne, ENNReal.ofReal_toReal (H.len_fin i hV r).ne]
    rfl

end MoT.Pf.S21_H2
