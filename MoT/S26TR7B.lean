import MoT.S26J1
import MoT.S26TR4A
import MoT.S26TR2
import MoT.S26DU
import MoT.Pf.S24_L3

/-!
# 26.Tr7, part B: two curves of the closed disk with the same mark and the same records are equal

`same_curve` is Lemma 26.2 for a constant sequence (24.L3 with 26.J1); it is the theorem of this name in `Sk26Join`, proved again here because pieces do not
import a join file. `eq_of_mob`: if the two curves are at the root `∞` at the time `0` and both occupations are balanced, the automorphism is the identity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal

namespace MoT.S26TR7

open MoT.Sfc MoT.Sk26 MoT.Lev
open MoT.Pf.S24_L3 (mob)
open MoT.Pf.S24_N10

/-- **Lemma 26.2 for a constant sequence** (`39-transfer` 270-277). -/
theorem same_curve {ι : Type} (lab : ι → ℝ) (hlab : DenseRange lab) (ζ l : ℝ) (hl : 0 < l) (j : Side) (M : ℕ)
    (e : ℝ → ℝ × ℝ) (hec : ContinuousOn e (Icc 0 ζ)) (he0 : e 0 = 0) (hej : coord j (e ζ) = l) (hei : coord j.opp (e ζ) = 0)
    (hpos : ∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s))
    (hE : ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord j (e s) ≤ coord j (e u)) → coord j (e s) < l)
    (α β : ℝ → ℂ) (hα : DiskCurve ζ 0 ζ α) (hβ : DiskCurve ζ 0 ζ β) (hαe : α ζ = α 0) (hα1 : volume {t ∈ Icc 0 ζ | ‖α t‖ = 1} = 0)
    (hN : ∀ x : ℂ, ‖x‖ = 1 → x ≠ α 0 → {t ∈ Icc 0 ζ | α t = x}.Finite) (hF : FibreBound M e 0 ζ β)
    (hrec : ∀ i i', 0 < lab i → lab i < lab i' → lab i' < ζ →
      Sec23.intervalRec lab (lab i) (lab i') α = Sec23.intervalRec lab (lab i) (lab i') β) :
    ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧ ∀ t ∈ Icc 0 ζ, β t = mob a c (α t) := by
  have hζ : 0 < ζ := hα.lt
  have hu : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hβm : AEMeasurable β (volume.restrict (Icc 0 ζ)) := hβ.cont.aemeasurable measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) ζ)) := ⟨by simp⟩
  have : IsFiniteMeasure ((volume.restrict (Icc 0 ζ)).map β) := Measure.isFiniteMeasure_map _ _
  have hd : ∀ x : ℂ, (volume.restrict (Icc 0 ζ)).map β {x} = 0 := fun x => by
    rw [Measure.map_apply_of_aemeasurable hβm (measurableSet_singleton x), Measure.restrict_apply' measurableSet_Icc]
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    by_cases hx : ∃ s ∈ Icc 0 ζ, β s = x
    · obtain ⟨s, hs, hsx⟩ := hx
      filter_upwards [hβ.once, Measure.ae_ne volume s] with t h1 h2 ht
      exact h2 (h1 ht.2 s hs (hsx.trans (show β t = x from ht.1).symm)).symm
    · exact Eventually.of_forall fun t ht => hx ⟨t, ht.2, ht.1⟩
  have hR : ∀ u ∈ Ioo 0 (ζ / 2), EndsMatch ζ u (ζ - u) α β := by
    intro u hu
    obtain ⟨i, hi⟩ := hlab.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 hu.1)
    obtain ⟨i', hi'⟩ := hlab.exists_mem_open isOpen_Ioo (nonempty_Ioo.2 (show ζ - u < ζ by linarith [hu.1]))
    exact S26J1.n26_J1 lab hlab ζ 0 ζ 0 ζ α β hα hβ (lab i) (lab i') hi.1 hi'.2
      (hrec i i' hi.1 (by linarith [hi.2, hi'.1, hu.2]) hi'.2) u (ζ - u) hi.2.le (by linarith [hu.2]) hi'.1.le
  have hUs : ∀ δ > 0, ∃ u ∈ Ioo 0 (ζ / 2), u ∈ Ioo 0 δ := fun δ hδ => by
    obtain ⟨u, hu0, hu1⟩ := exists_between (lt_min hδ (half_pos hζ))
    exact ⟨u, ⟨hu0, hu1.trans_le (min_le_right _ _)⟩, hu0, hu1.trans_le (min_le_left _ _)⟩
  have hterm : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc (ζ - 1 / ((n : ℝ) + 1)) ζ, dist (e t) (e ζ) < ε := by
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.continuousWithinAt_iff.1 (hec ζ ⟨hζ.le, le_rfl⟩) ε hε
    filter_upwards [hu.eventually_lt_const hδ, hu.eventually_lt_const hζ] with n h1 h2 t ht
    refine h ⟨by linarith [ht.1], ht.2⟩ ?_
    rw [Real.dist_eq, abs_of_nonpos (by linarith [ht.2])]
    linarith [ht.1]
  obtain ⟨ψ, hψ, a, c, ha, hc, hlim, -⟩ := MoT.Pf.S24_L3.uniform_convergence ζ l hl j M (α 0) hα.first e hec he0 hej hei hpos hE α
    hα.cont hα.onto rfl hαe hα1 hN (fun _ => 0) (fun _ => ζ) _ (fun _ => ⟨le_rfl, hζ, le_rfl⟩) tendsto_const_nhds tendsto_const_nhds hu
    (fun _ => β) (fun _ => hβ.cont) (fun _ => hβ.onto) (fun _ => hβ.before) (fun _ => hβ.after) (fun _ => hβ.first) (fun _ => hβ.last)
    (fun _ => e) (fun _ => hec) (fun _ _ _ => rfl) hterm (fun _ => hF) (Ioo 0 (ζ / 2)) hUs (fun u hu => Eventually.of_forall fun _ => hR u hu)
    ((volume.restrict (Icc 0 ζ)).map β) hd (fun g hg => by
      rw [integral_map hβm hg.aestronglyMeasurable, intervalIntegral.integral_of_le hζ.le, integral_Icc_eq_integral_Ioc]
      exact tendsto_const_nhds) (fun _ => hβ.dense)
  exact ⟨a, c, ha, hc, fun t ht => tendsto_nhds_unique tendsto_const_nhds (hlim.tendsto_at ht)⟩

/-- The curve in the closed unit disk, with real time. -/
def crv (β : C(ℝ≥0, Sph)) (u : ℝ) : ℂ := cayley (β u.toNNReal)

/-- The occupation of the finite points up to the time `ζ`. -/
def occ (ζ : ℝ≥0) (β : C(ℝ≥0, Sph)) : Measure ℂ := (leb.restrict (Iic ζ)).map fun u => value (β u)

theorem measurable_val (β : C(ℝ≥0, Sph)) : Measurable fun u => value (β u) :=
  Lib.N34_4.OfChordMeas.measurable_value.comp β.continuous.measurable

theorem rootAt_cayley {z : ℂ} (hz : 0 < z.im) : rootAt 1 (cayley (pt z)) = z := by
  have h0 : z + Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have h1 : (1 : ℂ) - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by field_simp; ring
  have h2 : (1 : ℂ) + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) := by field_simp; ring
  show Complex.I * (1 + (z - Complex.I) / (z + Complex.I)) / (1 - (z - Complex.I) / (z + Complex.I)) = z
  rw [h1, h2]
  field_simp

theorem norm_cayley {p : Sph} (hp : p ∈ half) : ‖cayley p‖ < 1 := by
  obtain ⟨z, hz, rfl⟩ := hp
  refine S26TR4.norm_lt_of_rootAt (x := 1) (by simp) ?_
  rw [rootAt_cayley hz]; exact hz

theorem half_of_norm {p : Sph} (hp : p ∈ closure half) (h : ‖cayley p‖ < 1) : p ∈ half :=
  (S26TR2.mem_half hp (mem_ball_zero_iff.2 h)).1

/-- **The automorphism is the identity.** -/
theorem eq_of_mob {ζ : ℝ≥0} {α β : C(ℝ≥0, Sph)} (hβ : ∀ u, β u ∈ closure half)
    (hα0 : α 0 = pole) (hβ0 : β 0 = pole) (hαs : ∀ u, ζ ≤ u → α u = pole) (hβs : ∀ u, ζ ≤ u → β u = pole)
    (hαn : leb {u | u ≤ ζ ∧ α u ∉ half} = 0) (hαa : IsHalfArea (occ ζ α)) (hαb : IsBalanced (occ ζ α)) (hβb : IsBalanced (occ ζ β))
    {a c : ℂ} (ha : ‖a‖ < 1) (hc : ‖c‖ = 1) (h : ∀ t ∈ Icc (0 : ℝ) ζ, crv β t = mob a c (crv α t)) : β = α := by
  have h1 : mob a c 1 = 1 := by
    have := h 0 ⟨le_rfl, ζ.2⟩
    simpa [crv, hα0, hβ0, cayley, pole] using this.symm
  have h1a : (1 : ℂ) - a ≠ 0 := sub_ne_zero.2 fun h => by rw [← h, norm_one] at ha; exact lt_irrefl _ ha
  have hp : 0 < Complex.normSq (1 - a) / (1 - Complex.normSq a) := by
    refine div_pos (Complex.normSq_pos.2 h1a) ?_
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  set p := Complex.normSq (1 - a) / (1 - Complex.normSq a) with hpd
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ w : ℂ, ‖w‖ < 1 → rootAt 1 (mob a c w) = chart p T (rootAt 1 w) :=
    ⟨_, fun w hw => by have := S26TR4.rootAt_mob (x := 1) (by simp) ha hc hw; rwa [h1] at this⟩
  -- at the times of the open half-plane
  have key : ∀ u ≤ ζ, α u ∈ half → β u = pt (chart p T (value (α u))) := by
    rintro u hu ⟨z, hz, hzu⟩
    have hz' : 0 < z.im := hz
    have h2 := h u ⟨u.2, hu⟩
    simp only [crv, Real.toNNReal_coe] at h2
    have hw : ‖cayley (α u)‖ < 1 := norm_cayley ⟨z, hz, hzu⟩
    have h3 := hT _ hw
    rw [← h2, ← hzu, rootAt_cayley hz'] at h3
    have hv : value (pt z) = z := rfl
    have h4 : 0 < (chart p T z).im := by rw [chart_im]; exact mul_pos hp hz'
    have h5 : β u ∈ half := by
      refine half_of_norm (hβ u) (S26TR4.norm_lt_of_rootAt (x := 1) (by simp) ?_)
      rw [h3]; exact h4
    obtain ⟨w, hw', hwu⟩ := h5
    rw [← hwu, rootAt_cayley hw'] at h3
    rw [← hwu, ← hzu, hv, h3]
  have hoc : occ ζ β = (occ ζ α).map (chart p T) := by
    unfold occ
    rw [Measure.map_map (continuous_chart_map _ _).measurable (measurable_val α)]
    refine Measure.map_congr ?_
    have : ∀ᵐ u ∂leb, ¬ (u ≤ ζ ∧ α u ∉ half) := measure_eq_zero_iff_ae_notMem.1 hαn
    refine (ae_restrict_iff' measurableSet_Iic).2 (this.mono fun u hu hle => ?_)
    have h2 := key u hle (by by_contra hn; exact hu ⟨hle, hn⟩)
    show value (β u) = chart p T (value (α u))
    rw [h2]; rfl
  obtain ⟨-, -, huq⟩ := existsUnique_chart _ hαa
  have e1 := huq p T hp (hoc ▸ hβb)
  have hid : chart 1 0 = id := funext fun z => by simp [chart]
  have e2 := huq 1 0 one_pos (by rw [hid, Measure.map_id]; exact hαb)
  have hpT : chart p T = id := by rw [e1.1.trans e2.1.symm, e1.2.trans e2.2.symm, hid]
  have hd : Iic ζ ⊆ closure ({u | α u ∈ half} ∩ Iic ζ) := by
    rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ ζ) with h0 | h0
    · exfalso
      have : occ ζ α univ = 0 := by
        unfold occ
        rw [Measure.map_apply (measurable_val α) MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
        have : (Iic ζ : Set ℝ≥0) = {0} := by rw [← h0]; ext; simp
        rw [this]
        unfold leb
        rw [Measure.map_apply measurable_real_toNNReal (measurableSet_singleton 0), Measure.restrict_apply' measurableSet_Ici]
        refine measure_mono_null (t := {0}) (fun x hx => ?_) (by simp)
        exact le_antisymm (Real.toNNReal_eq_zero.1 hx.1) hx.2
      exact univ_ne_zero hαa this
    · exact S26DU.dense_times h0 (by simpa using hαn)
  have hle : EqOn β α (Iic ζ) := by
    have hcl : IsClosed {u : ℝ≥0 | β u = α u} := isClosed_eq β.continuous α.continuous
    refine hd.trans (closure_minimal ?_ hcl)
    rintro u ⟨hu, hu'⟩
    show β u = α u
    rw [key u hu' hu, hpT]
    obtain ⟨z, -, hz⟩ := hu
    rw [← hz]; rfl
  ext u
  rcases le_total u ζ with hu | hu
  · exact hle hu
  · rw [hαs u hu, hβs u hu]

end MoT.S26TR7
