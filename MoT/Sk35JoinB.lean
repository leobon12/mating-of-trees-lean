import MoT.Sk35

/-!
# The join, part B: Lemma 34.1, its arcs, Proposition 34.2
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk35

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- **Proposition 34.2**, exactly as in `ZipSlide`. -/
theorem prop34_2 : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e u y, MoT.Zip.outer (MoT.Zip.capOf x.2) e (MoT.Zip.qnt γ x u) < y → bankLen γ x.1 e (Ioc 0 y) < ⊤ ∧
        bankLen γ (MoT.Zip.cutNat γ x u).1 e (Ioc 0 (MoT.Zip.imgPos (MoT.Zip.capOf x.2) e (MoT.Zip.qnt γ x u) y)) < ⊤ ∧
        MoT.Zip.bankDiff γ x e (MoT.Zip.qnt γ x u) y = MoT.Zip.netPath γ x e u := by
  intro γ Ω _ P h c hγ H
  exact n34_Z1' hγ H

/-! ## The arcs at all times -/

theorem ae_cadlag_net (hγ : Zip.Range γ) (H : Zip.Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, IsCadlag (Zip.netPath γ (h ω, c ω) e) := by
  refine ae_all_iff.2 fun e => ?_
  filter_upwards [((MoT.Sk33.n33_2 hγ H).1 e).cadlag] with ω hω
  have : Zip.netPath γ (h ω, c ω) e = fun t => -(Lev.path (fun u ω => -Zip.netPath γ (h ω, c ω) e u) ω t) := by
    funext t; simp [Lev.path]
  rw [this]
  exact hω.continuous_comp continuous_neg

theorem bddBelow_net {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (a b : ℝ) : BddBelow ((fun t : ℝ => y t.toNNReal) '' Ico a b) := by
  have h1 := (isBounded_image_of_isCadlag_of_isCompact hy (isCompact_Icc (a := (0 : ℝ≥0)) (b := b.toNNReal))).bddBelow
  refine h1.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨t.toNNReal, ⟨bot_le, Real.toNNReal_le_toNNReal ht.2.le⟩, rfl⟩

/-- `z < d_r(u)` against the two clauses of 35.S3b. -/
theorem lt_realLen {y : ℝ≥0 → ℝ} (hy : IsCadlag y) {r u z : ℝ} (hu : 0 ≤ u) (hur : u < r)
    (hz : z ≠ Zip.realLen (fun t => y t.toNNReal) r u)
    (hab : ∀ v ∈ Ioo u r, y r.toNNReal + z ≤ y v.toNNReal) : z < Zip.realLen (fun t => y t.toNNReal) r u := by
  have h0 : y r.toNNReal + z ≤ y u.toNNReal := by
    have h1 : Tendsto y (𝓝[>] u.toNNReal) (𝓝 (y u.toNNReal)) := hy.1 _
    have h2 : u.toNNReal < r.toNNReal := (Real.toNNReal_lt_toNNReal_iff (hu.trans_lt hur)).2 hur
    refine ge_of_tendsto h1 (Filter.mem_of_superset (Ioo_mem_nhdsGT h2) fun v hv => ?_)
    have h3 := hab v ⟨(Real.toNNReal_lt_iff_lt_coe hu).1 hv.1, Real.lt_toNNReal_iff_coe_lt.1 hv.2⟩
    rwa [Real.toNNReal_coe] at h3
  refine lt_of_le_of_ne (le_max_of_le_left ?_) hz
  have h4 : y r.toNNReal + z ≤ sInf ((fun t : ℝ => y t.toNNReal) '' Ico u r) := by
    refine le_csInf ⟨_, u, ⟨le_rfl, hur⟩, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    rcases eq_or_lt_of_le hv.1 with rfl | h5
    · exact h0
    · exact hab v ⟨h5, hv.2⟩
  linarith

/-- **Lemma 34.1, the arcs at all times**, exactly as in `ZipSlide`. -/
theorem lemma34_1_arcs : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : MoT.Zip.Range γ) (H : MoT.Zip.Setting γ P h c),
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      ∀ e U b, MoT.Zip.IsBubble (MoT.Zip.capOf x.2) e U b → ∀ u < MoT.Zip.closeNat γ x U, ∀ᵐ y ∂For.rootLen γ (MoT.Zip.bubbleField γ x.1 b),
        ((((MoT.Zip.along e y : ℝ) : EReal) < b.op ∨ (b.op < (MoT.Zip.along e y : ℝ) ∧ MoT.Zip.natClock γ x (b.T y) ≤ u)) ↔
          MoT.Zip.zCoord γ e (MoT.Zip.bubbleField γ x.1 b) y < MoT.Zip.realLen (MoT.Zip.netReal γ x e) (MoT.Zip.closeNat γ x U) u) := by
  intro γ Ω _ P h c hγ H
  filter_upwards [MoT.S34J1.visit_times' hγ H, ae_cadlag_net hγ H] with ω h1 h2
  intro x e U b hb u hu
  obtain ⟨g1, g2⟩ := h1 e U b hb
  have hy := h2 e
  have hur : (u : ℝ) < Zip.closeNat γ x U := NNReal.coe_lt_coe.2 hu
  have g3 : ∀ᵐ y ∂For.rootLen γ (Zip.bubbleField γ x.1 b),
      Zip.zCoord γ e (Zip.bubbleField γ x.1 b) y ≠ Zip.realLen (Zip.netReal γ x e) (Zip.closeNat γ x U) u := by
    have := g2 (Zip.realLen (Zip.netReal γ x e) (Zip.closeNat γ x U) u)
    exact measure_eq_zero_iff_ae_notMem.1 this
  filter_upwards [g1, g3] with y h3 h4
  rcases h3 with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · refine iff_of_true (Or.inl a1) (lt_realLen hy u.2 hur h4 fun v hv => a2 v ⟨u.2.trans hv.1.le, hv.2⟩)
  · have h5 : (¬ ((Zip.along e y : ℝ) : EReal) < b.op) := not_lt.2 a1.le
    simp only [h5, a1, true_and, false_or]
    rw [← NNReal.coe_le_coe, a2]
    set r : ℝ := (Zip.closeNat γ x U : ℝ)
    set z := Zip.zCoord γ e (Zip.bubbleField γ x.1 b) y
    have hbd : BddAbove {v : ℝ | 0 ≤ v ∧ v < r ∧ Zip.netReal γ x e v < Zip.netReal γ x e r + z} := ⟨r, fun v hv => hv.2.1.le⟩
    constructor
    · intro h6
      refine lt_realLen hy u.2 hur h4 fun v hv => ?_
      by_contra h7
      exact absurd (le_csSup hbd ⟨u.2.trans hv.1.le, hv.2, not_le.1 h7⟩) (not_le.2 (h6.trans_lt hv.1))
    · intro h6
      refine Real.sSup_le (fun v hv => ?_) u.2
      by_contra h7
      have h7' := not_le.1 h7
      have hz0 : 0 ≤ z := ENNReal.toReal_nonneg
      have h8 : z < sInf (Zip.netReal γ x e '' Ico (u : ℝ) r) - Zip.netReal γ x e r := by
        rcases lt_max_iff.1 h6 with h | h
        · exact h
        · exact absurd h (not_lt.2 hz0)
      have h9 := csInf_le (bddBelow_net hy u r) ⟨v, ⟨h7'.le, hv.2.1⟩, rfl⟩
      have h10 : sInf (Zip.netReal γ x e '' Ico (u : ℝ) r) ≤ Zip.netReal γ x e v := h9
      linarith [hv.2.2]

end MoT.Sk35
