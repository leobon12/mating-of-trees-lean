import MoT.Num.N23_C9
import IGBlueprint.Lib.N14_2Chord
import IGBlueprint.Lib.N14_2FinTest
import IGBlueprint.Lib.N23_1Chordal
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N6_3Cut

/-! # Arcs of the chord and changes of clock

Facts which are used twice: the chord runs in the open half-plane at interior times; the scaled area of an arc along the radii
`2^{-n}` is a Borel function of the curve and gives the content where that exists; the clock of the curve of a raw curve `p` is a
monotone continuous surjective function of the clock of `p`, so the arcs of the two are the same sets. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open IGBlueprint

namespace MoT.N23.C8

local notation "I" => unitInterval

/-- The chord is simple, runs from `0` to `∞` in the closed half-plane and meets the real line only at `0`. -/
def Shape (A : Curve) : Prop := A.Simple ∧ halfChord A ∧ A.realTrace = {0}

theorem ae_shape {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, Shape A := by
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk : ordinary (γ ^ 2) := ⟨pow_pos hγ.1 2, h4.le⟩
  have h1 := Lib.N14_2Fin.ae_good (a := 0) (b := 0) hk (by norm_num) (by norm_num)
  have h2 := Lib.N23_1.ae_chordal_one_simple_and_avoid (p := ⟨γ ^ 2, 0, 0⟩) ⟨hk.1, by norm_num⟩ h4 .left (x := 0)
    (mem_insert _ _)
  have h3 : adjLaw (γ ^ 2) 0 0 = chordal (γ ^ 2) (.one .left 0 0) := by
    simpa [Side.select] using Lib.N14_2.one_pair hk.1 .left 0
  have h2' : ∀ᵐ A ∂adjLaw (γ ^ 2) 0 0, A.realTrace = {0} := by
    rw [h3]
    filter_upwards [h2] with A hA
    refine hA.2 ?_
    show avoid (γ ^ 2) ≤ 0
    unfold avoid
    linarith
  filter_upwards [h1, h2'] with A hA hB
  exact ⟨hA.1, hA.2.1, hB⟩

theorem closure_half_im {x : Sph} (hx : x ∈ closure half) (h : x ≠ pole) : ∃ z : ℂ, 0 ≤ z.im ∧ x = pt z := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  refine ⟨z, ?_, rfl⟩
  by_contra hz
  push Not at hz
  have hO : IsOpen (pt '' {w : ℂ | w.im < 0}) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  obtain ⟨_, ⟨w, hw, rfl⟩, ⟨v, hv, hvw⟩⟩ := mem_closure_iff.1 hx _ hO ⟨z, hz, rfl⟩
  have e : v = w := OnePoint.coe_injective hvw
  have hw' : w.im < 0 := hw
  have hv' : 0 < v.im := hv
  rw [e] at hv'
  exact lt_asymm hw' hv'

/-- At interior times the chord is at a point of the open half-plane. -/
theorem Shape.run {A : Curve} (h : Shape A) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    A.run u = pt (point A u) ∧ 0 < (point A u).im := by
  obtain ⟨hs, ⟨h0, h1, hc⟩, hr⟩ := h
  have hI := Ioo_subset_Icc_self hu
  have hp : A.run u ≠ pole := fun e => hu.2.ne (hs hI ⟨zero_le_one, le_rfl⟩ (e.trans h1.symm))
  obtain ⟨z, hz, e⟩ := closure_half_im (hc ⟨u, hI, rfl⟩) hp
  have e2 : point A u = z := by unfold point; rw [e]; rfl
  rw [e2]
  refine ⟨e, hz.lt_of_ne fun h2 => ?_⟩
  have h3 : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← h2])
  have h4 : z.re ∈ A.realTrace := ⟨u, hI, by rw [e]; exact congrArg pt h3⟩
  rw [hr, mem_singleton_iff] at h4
  rw [h4, Complex.ofReal_zero] at h3
  have h5 : A.run u = A.run 0 := e.trans ((congrArg pt h3).trans h0.symm)
  exact hu.1.ne' (hs hI ⟨le_rfl, zero_le_one⟩ h5)

theorem Shape.continuousOn {A : Curve} (h : Shape A) : ContinuousOn (point A) (Ioo 0 1) := fun u hu => by
  have h1 : ContinuousAt value (A.run u) := by
    rw [(h.run hu).1]
    exact (OnePoint.continuousAt_coe).2 continuousAt_id
  exact (ContinuousAt.comp (f := A.run) h1 (Lib.N17_2Window.continuous_run A).continuousAt).continuousWithinAt

theorem Shape.arc_eq {A : Curve} (h : Shape A) {s t : ℝ} (hs : 0 < s) (ht : t < 1) : arc A s t = point A '' Icc s t := by
  ext z
  constructor
  · rintro ⟨u, hu, e⟩
    exact ⟨u, hu, by unfold point; rw [e]; rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, (h.run ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩).1⟩

/-! ### The scaled area of an arc -/

/-- The upper limit of the scaled areas of the arc along the radii `2^{-n}`. -/
def ac (d : ℝ) (B : Curve) (s t : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ => volume (Metric.cthickening ((1 / 2 : ℝ) ^ n) (arc B s t)) *
    ENNReal.ofReal (((1 / 2 : ℝ) ^ n) ^ (d - 2))) atTop

theorem ac_eq {d : ℝ} {B : Curve} {s t : ℝ} {c : ℝ≥0∞} (h : HasContent d (arc B s t) c) : ac d B s t = c := by
  have h2 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
      Eventually.of_forall fun n => (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)⟩
  exact (h.comp h2).limsup_eq

theorem measurable_ac (d s t : ℝ) : Measurable fun B : Curve => ac d B s t :=
  Measurable.limsup fun _ => (measurable_volume_cthickening_arc _ s t).mul_const _

/-! ### Change of clock -/

theorem exists_clock (p : RawCurve) {u : I} (hu : p u ≠ p 0) : ∃ Φ : I → I, Monotone Φ ∧ Continuous Φ ∧
    Function.Surjective Φ ∧ Φ 0 = 0 ∧ Φ 1 = 1 ∧ ∀ v, (Curve.ofRaw p).rep (Φ v) = p v := by
  have hL := Lib.N6_3.clock_pos_of_ne hu
  exact ⟨Lib.N4_3Rep.Phi p, Lib.N4_3Rep.Phi_mono p, Lib.N4_3Rep.Phi_continuous p, Lib.N4_3Rep.Phi_surj p hL,
    Lib.N4_3Rep.Phi_zero p hL, Lib.N4_3Rep.Phi_one p hL, fun v => by
      rw [Lib.N6_3.rep_ofRaw p hL, Lib.N4_3Rep.q_Phi]⟩

theorem run_image {p : RawCurve} {Φ : I → I} (hm : Monotone Φ) (hs : Function.Surjective Φ)
    (h : ∀ v, (Curve.ofRaw p).rep (Φ v) = p v) {a b : I} (hab : a ≤ b) :
    (Curve.ofRaw p).run '' Icc (Φ a : ℝ) (Φ b) = p '' Icc a b := by
  ext x
  constructor
  · rintro ⟨s, ⟨h1, h2⟩, rfl⟩
    have hsI : s ∈ I := ⟨(Φ a).2.1.trans h1, h2.trans (Φ b).2.2⟩
    obtain ⟨v, hv⟩ := hs ⟨s, hsI⟩
    have e : (Curve.ofRaw p).run s = p v := by
      rw [← h, hv]
      exact Lib.N1_2.run_eq_rep _ ⟨s, hsI⟩
    rw [e]
    have h1' : Φ a ≤ Φ v := by rw [hv]; exact h1
    have h2' : Φ v ≤ Φ b := by rw [hv]; exact h2
    rcases lt_or_ge v a with ha | ha
    · exact ⟨a, ⟨le_rfl, hab⟩, by rw [← h a, ← h v, le_antisymm (hm ha.le) h1']⟩
    rcases lt_or_ge b v with hb | hb
    · exact ⟨b, ⟨hab, le_rfl⟩, by rw [← h b, ← h v, le_antisymm h2' (hm hb.le)]⟩
    · exact ⟨v, ⟨ha, hb⟩, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨Φ v, ⟨hm hv.1, hm hv.2⟩, by rw [Lib.N1_2.run_eq_rep, h]⟩

end MoT.N23.C8
