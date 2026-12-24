import MoT.SfcSides
import MoT.SfcTree
import MoT.SrfMeas

/-!
# Quantum clock, length of the frontier walks, the pair of boundary lengths

Text: (17.2) (clock), Section 18 first paragraph (length of a ray), (19.1) (the net length), Theorem 19.3 (the continuous
version). The area and the length on the line are those of the drafts of the surfaces (`planeArea`, `qLenOn`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.Sfc

/-- The curve in the clock of the quantum area, `η(0) = 0` and `μ_h(η([s,t])) = t - s`; (17.2). -/
def quantumCurve (γ : ℝ) (h : PlaneField) (c : Contour) : Contour := clocked (planeArea γ h) c

/-! ### Length along a walk -/

/-- `m` is the quantum length of the directed curve `A`, measured from its open side `i`, as a measure on the time of `A`: in
every shore chart it is the length on the line of the field in this chart, and the times not seen from this side have no
mass ("its length on the open sides after cutting at that ray, giving the omitted times zero mass"). -/
def IsShoreLength (γ : ℝ) (h : PlaneField) (A : Curve) (i : Side) (m : Measure ℝ) : Prop :=
  m (seen A i)ᶜ = 0 ∧ ∀ F J u, ShoreChart A i F J u →
    m.restrict (u '' J) = ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J).map u

/-- One measure is the length from both sides. -/
def IsCommonLength (γ : ℝ) (h : PlaneField) (A : Curve) (m : Measure ℝ) : Prop := ∀ i, IsShoreLength γ h A i m

/-- The quantum length of a walk, on its time. -/
def wallLen (γ : ℝ) (h : PlaneField) (A : Curve) : Measure ℝ := Classical.epsilon (IsCommonLength γ h A)

/-- (19.1): the length of `A` up to its permanent merger with `B`, minus that of `B` up to there. -/
def netLen (γ : ℝ) (h : PlaneField) (A B : Curve) : ℝ :=
  if A = B then 0 else
    (wallLen γ h A (Icc 0 (A.merger B).1)).toReal - (wallLen γ h B (Icc 0 (A.merger B).2)).toReal

/-- `D_i(s,t)` of (19.1): the change of the length of the boundary of colour `i` between the times `s` and `t`. -/
def increment (γ : ℝ) (h : PlaneField) (c : Contour) (i : Side) (s t : ℝ) : ℝ :=
  netLen γ h (walk (γ ^ 2) c t i) (walk (γ ^ 2) c s i)

/-- `z` is the continuous version of `t ↦ D(0,t)`. There is at most one, `isPair_unique`. -/
def IsPair (γ : ℝ) (h : PlaneField) (c : Contour) (z : ℝ → ℝ × ℝ) : Prop :=
  Continuous z ∧ ∀ᵐ t, ∀ i, coord i (z t) = increment γ h c i 0 t

/-- The pair `Z = (L, R)` of boundary length processes, as a function of the field and of the curve. -/
def lengthPair (γ : ℝ) (h : PlaneField) (c : Contour) : ℝ → ℝ × ℝ := Classical.epsilon (IsPair γ h c)

/-! ### First tests -/

theorem coord_ext {p q : ℝ × ℝ} (h : ∀ i, coord i p = coord i q) : p = q :=
  Prod.ext (by simpa [coord, Side.select] using h .left) (by simpa [coord, Side.select] using h .right)

theorem isPair_unique {γ : ℝ} {h : PlaneField} {c : Contour} {z w : ℝ → ℝ × ℝ} (hz : IsPair γ h c z)
    (hw : IsPair γ h c w) : z = w :=
  Continuous.ae_eq_iff_eq volume hz.1 hw.1 |>.1 <| by
    filter_upwards [hz.2, hw.2] with t h1 h2
    exact coord_ext fun i => (h1 i).trans (h2 i).symm

theorem lengthPair_eq {γ : ℝ} {h : PlaneField} {c : Contour} {z : ℝ → ℝ × ℝ} (hz : IsPair γ h c z) :
    lengthPair γ h c = z :=
  isPair_unique (Classical.epsilon_spec ⟨z, hz⟩) hz

theorem increment_self (γ : ℝ) (h : PlaneField) (c : Contour) (i : Side) (t : ℝ) : increment γ h c i t t = 0 := by
  simp [increment, netLen]

/-- The times read by a shore chart are an open set. -/
theorem ShoreChart.isOpen_image {A : Curve} {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (h : ShoreChart A i F J u) : IsOpen (u '' J) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 h.isOpen x hx
  have hs : Icc (x - ε / 2) (x + ε / 2) ⊆ J := fun y hy => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have ha : x - ε / 2 ∈ J := hs ⟨le_rfl, by linarith⟩
  have hc : x + ε / 2 ∈ J := hs ⟨by linarith, le_rfl⟩
  have h1 : uIcc (u (x - ε / 2)) (u (x + ε / 2)) ⊆ u '' J :=
    (intermediate_value_uIcc (h.cont.mono (by rwa [uIcc_of_le (by linarith)]))).trans
      (image_mono (by rwa [uIcc_of_le (by linarith)]))
  have hm := h.mono
  refine mem_of_superset ?_ h1
  cases i
  · have hm : StrictMonoOn u J := by simpa [Side.select] using hm
    have h2 := hm ha hx (by linarith)
    have h3 := hm hx hc (by linarith)
    rw [uIcc_of_le (h2.trans h3).le]; exact Icc_mem_nhds h2 h3
  · have hm : StrictAntiOn u J := by simpa [Side.select] using hm
    have h2 := hm ha hx (by linarith)
    have h3 := hm hx hc (by linarith)
    rw [uIcc_of_ge (h3.trans h2).le]; exact Icc_mem_nhds h3 h2

/-- The length of a walk from one side is unique: the seen times are covered by countably many charts. -/
theorem isShoreLength_unique {γ : ℝ} {h : PlaneField} {A : Curve} {i : Side} {m m' : Measure ℝ}
    (hm : IsShoreLength γ h A i m) (hm' : IsShoreLength γ h A i m') : m = m' := by
  let S := {p : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i p.1 p.2.1 p.2.2}
  let V : S → Set ℝ := fun p => p.1.2.2 '' p.1.2.1
  have ho : ∀ p : S, IsOpen (V p) := fun p => p.2.isOpen_image
  have hU : seen A i = ⋃ p : S, V p := by
    ext t
    simp only [seen, mem_ofPred, mem_iUnion]
    exact ⟨fun ⟨F, J, u, h1, h2⟩ => ⟨⟨(F, J, u), h1⟩, h2⟩, fun ⟨p, hp⟩ => ⟨_, _, _, p.2, hp⟩⟩
  obtain ⟨T, hT, hTe⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have hs : seen A i = ⋃ p ∈ T, V p := hU.trans hTe.symm
  have hms : MeasurableSet (seen A i) := hU ▸ (isOpen_iUnion ho).measurableSet
  have h1 : m.restrict (seen A i) = m'.restrict (seen A i) := by
    rw [hs, Measure.restrict_biUnion_congr hT]
    exact fun p _ => (hm.2 _ _ _ p.2).trans (hm'.2 _ _ _ p.2).symm
  rw [← Measure.restrict_add_restrict_compl (μ := m) hms, ← Measure.restrict_add_restrict_compl (μ := m') hms, h1,
    Measure.restrict_eq_zero.2 hm.1, Measure.restrict_eq_zero.2 hm'.1]

theorem wallLen_eq {γ : ℝ} {h : PlaneField} {A : Curve} {m : Measure ℝ} (hm : IsCommonLength γ h A m) :
    wallLen γ h A = m :=
  isShoreLength_unique (Classical.epsilon_spec ⟨m, hm⟩ .left) (hm .left)

end MoT.Sfc
