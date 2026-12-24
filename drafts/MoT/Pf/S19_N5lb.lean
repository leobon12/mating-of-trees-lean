/-
19.N19.5, the length of the arc read in the chart.

`Lam γ h' α` is read from a field `h'` on the half plane and an arc `α` alone: the measure on the time of `α` which in every
conformal parametrisation of a small half disk next to the arc is the quantum length of the edge.  `keyb` says that it gives
the length of a walk `B` when `α` is the part of `B` up to a time `M`, seen in a chart whose domain `B` does not meet after
`M`; what is used of the field is the rule of the length in every chart of a shore of `B`.
-/
import MoT.SfcLength
import MoT.SrfGroup
import MoT.Anc3Test
import MoT.Pf.S19_N5la
import MoT.Pf.S19_N5rb
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N4_3Rep
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.HydroBdry
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N17_2Window

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.Pf.S19_N5lb

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5la

local notation "I₀" => unitInterval

/-! ### Small lemmas -/

theorem invholob {φ h k : ℂ → ℂ} {U s : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U) (hi : InjOn φ U)
    (hs : IsOpen s) (hhd : DifferentiableOn ℂ h s) (hk : ∀ z ∈ s, k z ∈ U ∧ φ (k z) = h z) :
    DifferentiableOn ℂ k s := by
  set g := QuantumZipper.CA.univalentOPH hU hd hi with hg
  have hsrc : g.source = U := rfl
  have hco : ∀ w, g w = φ w := fun _ => rfl
  have htar : ∀ z ∈ s, h z ∈ g.target := fun z hz => by
    rw [← (hk z hz).2, ← hco]; exact g.map_source (hsrc ▸ (hk z hz).1)
  have hks : ∀ z ∈ s, k z = g.symm (h z) := fun z hz => by
    rw [← (hk z hz).2, ← hco, g.left_inv (hsrc ▸ (hk z hz).1)]
  refine DifferentiableOn.congr (f := fun z => g.symm (h z)) (fun z hz => ?_) hks
  have hz' := htar z hz
  have hmem : g.symm (h z) ∈ U := hsrc ▸ g.map_target hz'
  have hd1 : HasDerivAt g (deriv φ (g.symm (h z))) (g.symm (h z)) :=
    (hd.differentiableAt (hU.mem_nhds hmem)).hasDerivAt
  have hne : deriv φ (g.symm (h z)) ≠ 0 := QuantumZipper.CA.deriv_ne_zero_of_injOn hU hd hi hmem
  exact ((g.hasDerivAt_symm hz' hne hd1).differentiableAt.comp z
    (hhd.differentiableAt (hs.mem_nhds hz))).differentiableWithinAt

theorem invlimb {φ h k : ℂ → ℂ} {U s : Set ℂ} (hU : IsOpen U) (hd : DifferentiableOn ℂ φ U) (hi : InjOn φ U)
    (hk : ∀ z ∈ s, k z ∈ U ∧ φ (k z) = h z) {x w : ℂ} (hw : w ∈ U) (hlim : Tendsto h (𝓝[s] x) (𝓝 (φ w))) :
    Tendsto k (𝓝[s] x) (𝓝 w) := by
  set g := QuantumZipper.CA.univalentOPH hU hd hi with hg
  have hsrc : g.source = U := rfl
  have hco : ∀ w, g w = φ w := fun _ => rfl
  have hwt : φ w ∈ g.target := by rw [← hco]; exact g.map_source (hsrc ▸ hw)
  have hsw : g.symm (φ w) = w := by rw [← hco, g.left_inv (hsrc ▸ hw)]
  have h1 := (g.symm.continuousAt (show φ w ∈ g.symm.source from hwt)).tendsto.comp hlim
  rw [hsw] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Function.comp_apply, ← (hk z hz).2, ← hco, g.left_inv (hsrc ▸ (hk z hz).1)]

theorem isOpen_imageb {u : ℝ → ℝ} {J : Set ℝ} (i : Side) (ho : IsOpen J) (hc : ContinuousOn u J)
    (hm : i.select (StrictMonoOn u J) (StrictAntiOn u J)) : IsOpen (u '' J) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho x hx
  have hs : Icc (x - ε / 2) (x + ε / 2) ⊆ J := fun y hy => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have ha : x - ε / 2 ∈ J := hs ⟨le_rfl, by linarith⟩
  have hcc : x + ε / 2 ∈ J := hs ⟨by linarith, le_rfl⟩
  have h1 : uIcc (u (x - ε / 2)) (u (x + ε / 2)) ⊆ u '' J :=
    (intermediate_value_uIcc (hc.mono (by rwa [uIcc_of_le (by linarith)]))).trans
      (image_mono (by rwa [uIcc_of_le (by linarith)]))
  refine mem_of_superset ?_ h1
  cases i
  · have hm : StrictMonoOn u J := by simpa [Side.select] using hm
    have h2 := hm ha hx (by linarith)
    have h3 := hm hx hcc (by linarith)
    rw [uIcc_of_le (h2.trans h3).le]; exact Icc_mem_nhds h2 h3
  · have hm : StrictAntiOn u J := by simpa [Side.select] using hm
    have h2 := hm ha hx (by linarith)
    have h3 := hm hx hcc (by linarith)
    rw [uIcc_of_ge (h3.trans h2).le]; exact Icc_mem_nhds h3 h2

theorem invcontb {g gi : ℝ → ℝ} {J : Set ℝ} (ho : IsOpen J) (hm : StrictMonoOn g J) (hgc : ContinuousOn g J)
    (hgi : ∀ x ∈ J, gi (g x) = x) : ContinuousOn gi (g '' J) := by
  rintro _ ⟨x, hx, rfl⟩
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun ε hε => ?_)
  rw [hgi x hx]
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 ho x hx
  set η := min (δ / 2) (ε / 2) with hη
  have hη0 : 0 < η := lt_min (half_pos hδ) (half_pos hε)
  have h1 : η ≤ δ / 2 := min_le_left _ _
  have h2 : η ≤ ε / 2 := min_le_right _ _
  have hs : Icc (x - η) (x + η) ⊆ J := fun y hy => hb (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])
  have ha : x - η ∈ J := hs ⟨le_rfl, by linarith⟩
  have hc : x + η ∈ J := hs ⟨by linarith, le_rfl⟩
  have l1 := hm ha hx (by linarith)
  have l2 := hm hx hc (by linarith)
  refine mem_of_superset (Ioo_mem_nhds l1 l2) fun y hy => ?_
  obtain ⟨z, hz, rfl⟩ := intermediate_value_Ioo (by linarith : x - η ≤ x + η) (hgc.mono hs) hy
  have hzJ : z ∈ J := hs (Ioo_subset_Icc_self hz)
  show dist (gi (g z)) x < ε
  rw [hgi z hzJ, Real.dist_eq, abs_lt]
  constructor <;> linarith [hz.1, hz.2]

/-! ### The charts next to the arc, and the length read from them -/

/-- The half disk, as a window. -/
def win (y r : ℝ) : Window := ⟨hda y r, isOpen_hda y r⟩

/-- A conformal parametrisation `F` of the half disk next to the arc `α`, on its side `i`, whose diameter runs along `α`
with the time `u`. -/
structure Chart (α : Curve) (i : Side) (y r : ℝ) (F : ℂ → ℂ) (u : ℝ → ℝ) : Prop where
  conf : Conf F (win y r) hWin
  cont : ContinuousOn u (Ioo (y - r) (y + r))
  mono : i.select (StrictMonoOn u (Ioo (y - r) (y + r))) (StrictAntiOn u (Ioo (y - r) (y + r)))
  maps : MapsTo u (Ioo (y - r) (y + r)) (Ioo 0 1)
  off : ∀ z ∈ hda y r, pt (F z) ∉ α.trace
  bdry : ∀ x ∈ Ioo (y - r) (y + r), ∃ w : ℂ, 0 < w.im ∧ pt w = α.run (u x) ∧ Tendsto F (𝓝[hda y r] (x : ℂ)) (𝓝 w)

/-- The times of `α` which the charts on the side `i` see. -/
def seenC (α : Curve) (i : Side) : Set ℝ := {t | ∃ y r F u, Chart α i y r F u ∧ t ∈ u '' Ioo (y - r) (y + r)}

/-- `m` is the length on the time of `α`: in every chart, near every point of the diameter. -/
def LocalLen (γ : ℝ) (h' : HField) (α : Curve) (m : Measure ℝ) : Prop :=
  ∀ i, m (seenC α i)ᶜ = 0 ∧ ∀ y r F u, Chart α i y r F u → ∀ x ∈ Ioo (y - r) (y + r), ∃ δ₀ > 0, ∀ δ, 0 < δ → δ < δ₀ →
    m.restrict (u '' Ioo (x - δ) (x + δ)) =
      ((edgeLen γ (Ioo (x - δ) (x + δ)) (chg γ (win x δ) F h')).restrict (Ioo (x - δ) (x + δ))).map u

/-- The length of the arc `α` in the field `h'`. -/
def Lam (γ : ℝ) (h' : HField) (α : Curve) : ℝ≥0∞ := (Classical.epsilon (LocalLen γ h' α)) univ

theorem small_sub {y r x : ℝ} (hx : x ∈ Ioo (y - r) (y + r)) :
    ∃ δ₁ > 0, ∀ δ, δ < δ₁ → Ioo (x - δ) (x + δ) ⊆ Ioo (y - r) (y + r) := by
  refine ⟨min (x - (y - r)) (y + r - x), lt_min (by linarith [hx.1]) (by linarith [hx.2]), fun δ hδ t ht => ?_⟩
  have h1 := hδ.trans_le (min_le_left _ _)
  have h2 := hδ.trans_le (min_le_right _ _)
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

theorem side_monob {u : ℝ → ℝ} {s t : Set ℝ} (i : Side) (h : i.select (StrictMonoOn u s) (StrictAntiOn u s)) (hts : t ⊆ s) :
    i.select (StrictMonoOn u t) (StrictAntiOn u t) := by
  cases i
  · have h : StrictMonoOn u s := by simpa [Side.select] using h
    simpa [Side.select] using h.mono hts
  · have h : StrictAntiOn u s := by simpa [Side.select] using h
    simpa [Side.select] using h.mono hts

theorem localLen_uniqueb {γ : ℝ} {h' : HField} {α : Curve} {m m' : Measure ℝ} (hm : LocalLen γ h' α m)
    (hm' : LocalLen γ h' α m') : m = m' := by
  refine Measure.ext fun B _ => ?_
  suffices H : m = m' by rw [H]
  have i : Side := .left
  -- the sets on which both formulas hold are open and cover the seen times
  let S := {p : ℝ × ℝ × (ℂ → ℂ) × (ℝ → ℝ) × ℝ × ℝ // Chart α i p.1 p.2.1 p.2.2.1 p.2.2.2.1 ∧
    Ioo (p.2.2.2.2.1 - p.2.2.2.2.2) (p.2.2.2.2.1 + p.2.2.2.2.2) ⊆ Ioo (p.1 - p.2.1) (p.1 + p.2.1) ∧
    m.restrict (p.2.2.2.1 '' Ioo (p.2.2.2.2.1 - p.2.2.2.2.2) (p.2.2.2.2.1 + p.2.2.2.2.2)) =
      m'.restrict (p.2.2.2.1 '' Ioo (p.2.2.2.2.1 - p.2.2.2.2.2) (p.2.2.2.2.1 + p.2.2.2.2.2))}
  let V : S → Set ℝ := fun p =>
    p.1.2.2.2.1 '' Ioo (p.1.2.2.2.2.1 - p.1.2.2.2.2.2) (p.1.2.2.2.2.1 + p.1.2.2.2.2.2)
  have ho : ∀ p : S, IsOpen (V p) := fun p =>
    isOpen_imageb i isOpen_Ioo (p.2.1.cont.mono p.2.2.1) (side_monob i p.2.1.mono p.2.2.1)
  have hU : seenC α i = ⋃ p : S, V p := by
    ext t
    simp only [mem_iUnion]
    constructor
    · rintro ⟨y, r, F, u, hch, x, hx, rfl⟩
      obtain ⟨δ₀, h0, H⟩ := (hm i).2 y r F u hch x hx
      obtain ⟨δ₀', h0', H'⟩ := (hm' i).2 y r F u hch x hx
      obtain ⟨δ₁, h1, H1⟩ := small_sub hx
      set δ := min δ₀ (min δ₀' δ₁) / 2 with hδ
      have hmin : 0 < min δ₀ (min δ₀' δ₁) := lt_min h0 (lt_min h0' h1)
      have hδ0 : 0 < δ := half_pos hmin
      have hlt : δ < min δ₀ (min δ₀' δ₁) := half_lt_self hmin
      have a1 : δ < δ₀ := hlt.trans_le (min_le_left _ _)
      have a2 : δ < δ₀' := hlt.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have a3 : δ < δ₁ := hlt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      exact ⟨⟨(y, r, F, u, x, δ), hch, H1 δ a3, (H δ hδ0 a1).trans (H' δ hδ0 a2).symm⟩, x,
        ⟨by linarith, by linarith⟩, rfl⟩
    · rintro ⟨p, x, hx, rfl⟩
      exact ⟨_, _, _, _, p.2.1, x, p.2.2.1 hx, rfl⟩
  obtain ⟨T, hT, hTe⟩ := TopologicalSpace.isOpen_iUnion_countable V ho
  have hs : seenC α i = ⋃ p ∈ T, V p := hU.trans hTe.symm
  have hms : MeasurableSet (seenC α i) := hU ▸ (isOpen_iUnion ho).measurableSet
  have h1 : m.restrict (seenC α i) = m'.restrict (seenC α i) := by
    rw [hs, Measure.restrict_biUnion_congr hT]
    exact fun p _ => p.2.2.2
  rw [← Measure.restrict_add_restrict_compl (μ := m) hms, ← Measure.restrict_add_restrict_compl (μ := m') hms, h1,
    Measure.restrict_eq_zero.2 (hm i).1, Measure.restrict_eq_zero.2 (hm' i).1]

theorem lam_eqb {γ : ℝ} {h' : HField} {α : Curve} {m : Measure ℝ} (hm : LocalLen γ h' α m) : Lam γ h' α = m univ := by
  unfold Lam
  rw [localLen_uniqueb (Classical.epsilon_spec ⟨m, hm⟩) hm]

end MoT.Pf.S19_N5lb
