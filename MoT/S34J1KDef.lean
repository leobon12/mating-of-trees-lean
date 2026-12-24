import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S34J1J
import MoT.LevGood
import MoT.Sk28Def
import MoT.Sk33b

/-! # Definitions and lemmas for `S34J1K` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33

variable {γ : ℝ} {e : Side}

/-! ## The process of a side -/

section Shape
variable {ch : RawChain HField} {F : Forest γ e}

theorem before_bead (S : SideShape γ e ch F) {i : ℕ} (hi : (ch i).isSome) {v : ℝ≥0} (hv : v < Lev.lineTime F.path (gluedEnd γ e ch i)) :
    sideProc γ e ch F (Lev.lineTime F.path (gluedEnd γ e ch i)) + bankD γ e (fieldAt ch i) ≤ sideProc γ e ch F v := by
  set Y := sideProc γ e ch F
  set τ := fun j => Lev.lineTime F.path (gluedEnd γ e ch j)
  set d := fun j => bankD γ e (fieldAt ch j)
  have hd : ∀ j, 0 ≤ d j := fun j => ENNReal.toReal_nonneg
  have h1 : ∀ u, HasSum ({j | (ch j).isSome ∧ τ j ≤ u}.indicator d) (-Lev.infOn Y 0 u) := fun u =>
    hasSum_subtype_iff_indicator.1 (S.removed u)
  have h2 : Lev.infOn Y 0 (τ i) = Y (τ i) := by
    refine IsLeast.csInf_eq ⟨mem_image_of_mem _ ⟨zero_le, le_rfl⟩, ?_⟩
    rintro _ ⟨w, hw, rfl⟩
    rcases hw.2.lt_or_eq with h | h
    · exact (S.bead_min i hi w h).le
    · rw [h]
  have h3 : Lev.infOn Y 0 v ≤ Y v :=
    csInf_le ((isBounded_image_of_isCadlag_of_isCompact S.cadlag isCompact_Icc).bddBelow) (mem_image_of_mem _ ⟨zero_le, le_rfl⟩)
  have h4 := hasSum_le (fun j => ?_) ((h1 v).add (hasSum_ite_eq i (d i))) (h1 (τ i))
  · rw [h2] at h4
    show Y (τ i) + d i ≤ Y v
    linarith
  · by_cases hj : j = i
    · subst hj
      rw [indicator_of_notMem (fun h => absurd h.2 (not_le.2 hv)), indicator_of_mem (s := {k | (ch k).isSome ∧ τ k ≤ τ j}) ⟨hi, le_rfl⟩]
      simp
    · rw [ite_eq_right hj, add_zero]
      have hsub : {k | (ch k).isSome ∧ τ k ≤ v} ⊆ {k | (ch k).isSome ∧ τ k ≤ τ i} := fun k hk => ⟨hk.1, hk.2.trans hv.le⟩
      exact indicator_le_indicator_of_subset hsub hd j

end Shape

/-- The last time in real numbers. -/
theorem sup_real {Y : ℝ≥0 → ℝ} {w r : ℝ≥0} {m : ℝ} (h : w = sSup {v | v < r ∧ Y v < m}) :
    (w : ℝ) = sSup {v : ℝ | 0 ≤ v ∧ v < r ∧ Y v.toNNReal < m} := by
  rw [h, NNReal.coe_sSup]
  congr 1
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u.2, NNReal.coe_lt_coe.2 hu.1, by rw [Real.toNNReal_coe]; exact hu.2⟩
  · rintro ⟨h0, h1, h2⟩
    exact ⟨v.toNNReal, ⟨(Real.toNNReal_lt_iff_lt_coe h0).2 h1, h2⟩, Real.coe_toNNReal _ h0⟩

/-! ## One sample -/

/-- What is known on one sample. -/
structure Visits (γ : ℝ) (x : HField × Curve) (e : Side) (d : CutData) : Prop where
  circ : CircleSweepBy γ (natClock γ x) x e
  ext : ExteriorSweepBy γ (natClock γ x) x e
  chart : ∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
    perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b') ∧ openLen γ e x.1 b = openLen γ e x.1 b'
  close : ∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U'
  mat : Matches γ x e d.out (forestOf γ x e)
  shape : SideShape γ e d.out (forestOf γ x e)
  proc : netPath γ x e = sideProc γ e d.out (forestOf γ x e)
  good : Lev.IsGoodPath (forestOf γ x e).path
  nice : ∀ U b, IsBubble (capOf x.2) e U b → Nice γ (bubbleField γ x.1 b)

variable {x : HField × Curve} {d : CutData} {U : Set ℂ} {b : Sweep}

theorem bubble_sub (hb : IsBubble (capOf x.2) e U b) : U ⊆ IGBlueprint.H := fun _ hz => (S29N0.comp_sub hb.comp hz).1

/-- A circle disk. -/
theorem visit_circle (V : Visits γ x e d) (hb : IsBubble (capOf x.2) e U b) (ho : b.op = ⊥) :
    ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), natClock γ x (b.T y) = sSup {w | w < closeNat γ x U ∧
      netPath γ x e w < netPath γ x e (closeNat γ x U) + zCoord γ e (bubbleField γ x.1 b) y} := by
  have H := V.nice U b hb
  obtain ⟨v, hv, ht⟩ := (V.mat.all U b hb).1 ho
  obtain ⟨U', b', hb', ho', ht', -, hl, hy⟩ := V.circ.1 v hv
  obtain rfl : U' = U := V.close _ _ _ _ hb' hb (ht'.trans ht.symm)
  have hl' : perim γ (bubbleField γ x.1 b) = Lev.jump (forestOf γ x e).path v := (V.chart _ _ _ hb hb').1.trans hl
  have h1 := V.shape.circle_pass v hv
  rw [← hl'] at h1
  filter_upwards [same_circle (bubble_sub hb) hb hb' ho ho' H hy, H.z_ae (e := e) h1] with y ⟨y', k1, k2, k3⟩ hz
  rw [k2, k1, ← k3, V.proc, ht, ← hl']
  exact hz

/-- An exterior bead. -/
theorem visit_bead (V : Visits γ x e d) (hb : IsBubble (capOf x.2) e U b) (ho : b.op ≠ ⊥) :
    ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b),
      (((along e y : ℝ) : EReal) < b.op ∧ ∀ w < closeNat γ x U,
        netPath γ x e (closeNat γ x U) + zCoord γ e (bubbleField γ x.1 b) y ≤ netPath γ x e w) ∨
      (b.op < (along e y : ℝ) ∧ natClock γ x (b.T y) = sSup {w | w < closeNat γ x U ∧
        netPath γ x e w < netPath γ x e (closeNat γ x U) + zCoord γ e (bubbleField γ x.1 b) y}) := by
  have H := V.nice U b hb
  obtain ⟨i, hi, ht⟩ := (V.mat.all U b hb).2 ho
  obtain ⟨U', b', hb', -, ht', -, hl, hD⟩ := V.mat.bead i hi
  obtain rfl : U' = U := V.close _ _ _ _ hb' hb (ht'.trans ht.symm)
  obtain ⟨c1, c2⟩ := V.chart _ _ _ hb hb'
  have hl' := c1.trans hl
  have hD' := c2.trans hD
  obtain ⟨-, g0, A, hA, hT, hy⟩ := V.ext _ b hb ho
  have hA0 : 0 ≤ A := hA.nonneg fun q => (V.ext _ _ q.2.1.choose_spec.1 q.2.1.choose_spec.2).2.1.le
  have hG : A + gluedLen γ e x.1 b = gluedEnd γ e d.out i := by
    have p1 := (V.good.core.line_passage _ (add_nonneg hA0 g0.le)).2
    have p2 := (V.good.core.line_passage (gluedEnd γ e d.out i) ENNReal.toReal_nonneg).2
    have : Lev.lineTime (forestOf γ x e).path (A + gluedLen γ e x.1 b) = Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i) := hT.symm.trans ht
    rw [this, p2] at p1
    linarith
  obtain ⟨o, hoo⟩ : ∃ o : ℝ, b.op = ((along e o : ℝ) : EReal) := by
    lift b.op to ℝ using ⟨hb.op_lt.ne, ho⟩ with t
    obtain ⟨o, h⟩ := along_surj e t
    exact ⟨o, by rw [h]⟩
  have hoL : openLen γ e x.1 b = zCoord γ e (bubbleField γ x.1 b) o := by
    unfold openLen zCoord; rw [hoo]; simp only [EReal.coe_le_coe_iff]
  have h1 := V.shape.bead_pass i hi
  have h2 : ∀ᵐ z ∂volume.restrict (Ioo 0 (perim γ (bubbleField γ x.1 b))), bankD γ e (fieldAt d.out i) < z →
      Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i - perim γ (fieldAt d.out i) + z) =
        sSup {w | w < Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i) ∧ sideProc γ e d.out (forestOf γ x e) w <
          sideProc γ e d.out (forestOf γ x e) (Lev.lineTime (forestOf γ x e).path (gluedEnd γ e d.out i)) + z} := by
    rw [ae_restrict_iff' measurableSet_Ioo] at h1 ⊢
    filter_upwards [h1] with z hz h3 h4
    exact hz ⟨h4, h3.2.trans_eq hl'⟩
  have h0 : ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b), y ≠ o := measure_mono_null (fun z hz => not_not.1 hz) (H.diffuse.1 o)
  filter_upwards [hy, H.z_ae (e := e) h2, h0] with y k1 k2 k3
  rcases lt_trichotomy (along e y) (along e o) with h | h | h
  · refine Or.inl ⟨by rw [hoo]; exact EReal.coe_lt_coe_iff.2 h, fun w hw => ?_⟩
    have h3 := H.z_lt h
    rw [← hoL, hD'] at h3
    rw [ht] at hw
    have h4 := before_bead V.shape hi hw
    rw [V.proc, ht]; linarith
  · exact absurd (along_inj h) k3
  · have h5 : b.op < ((along e y : ℝ) : EReal) := by rw [hoo]; exact EReal.coe_lt_coe_iff.2 h
    refine Or.inr ⟨h5, ?_⟩
    have h3 := H.z_lt h
    rw [← hoL, hD'] at h3
    rw [(k1 h5).2, V.proc, ht, ← k2 h3]
    congr 1
    unfold gluedLen at hG
    linarith

end MoT.S34J1
