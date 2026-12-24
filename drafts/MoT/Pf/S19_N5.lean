import MoT.Pf.S19_N5a
import MoT.Pf.S19_N5h
import MoT.Pf.S19_N5j
import MoT.Pf.S19_N19_U
import MoT.Pf.S17_N17_3
import MoT.Pf.S18_main
import MoT.Pf.S17_N1

/-!
# Node 19.N19.5: the half determines the increments of length

`lemma19_2`, `lemma19_2_one` (one function for all settings and all times) and `lemma19_2_bead`.

The lengths of the two walks are used through one measurable version of them which is continuous in probability
(`LengthJoint`, proved as `length_joint`). No continuity of the paths is used, so `item1_10` is not used.
The function of `lemma19_2_one` is a lower limit of averages of the arctangent of the reading just after the local time,
along times chosen once, at the time `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g

/-- The quantum contour of the canonical data. -/
abbrev etaZ (γ : ℝ) (z : Z0) : Contour := quantumCurve γ (hZ z) (ξZ z)

/-! ### The data of the canonical space -/

/-- **Part A** for the canonical data: a measurable version of the lengths which is
continuous in probability. -/
def LengthJoint (γ : ℝ) : Prop :=
  ∃ zm : Z0 × ℝ → ℝ × ℝ, Measurable zm ∧
    (∀ a : ℝ, ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i, coord i (zm (z, t)) - coord i (zm (z, a)) =
      increment γ (hZ z) (etaZ γ z) i a t) ∧
    (∀ a b : ℝ, ∀ᵐ z ∂m0 γ, ∀ i, coord i (zm (z, b)) - coord i (zm (z, a)) =
      increment γ (hZ z) (etaZ γ z) i a b) ∧
    ∀ (a : ℝ) (i : Side) (ε : ℝ), 0 < ε →
      Tendsto (fun s : ℝ => m0 γ {z | ε < |coord i (zm (z, a + s)) - coord i (zm (z, a))|}) (𝓝 0) (𝓝 0)

/-- **Part B**: the reading of a bead, from a measurable version of the lengths. -/
def WalkReading (γ : ℝ) : Prop :=
  ∀ zm : Z0 × ℝ → ℝ × ℝ, Measurable zm →
    (∀ a : ℝ, ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i, coord i (zm (z, t)) - coord i (zm (z, a)) =
      increment γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) i a t) →
    ∃ H : Side → Side → DBead γ 1 × ℝ → ℝ, (∀ e i, Measurable (H e i)) ∧
      ∀ (a : ℝ) (e : Side), ∃ R : Z0 → RawChain (Dec hWin 1), Measurable R ∧
        (m0 γ).map (fun z => beads γ (R z)) = halfLaw γ ∧
        ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
          IsHalf γ (hZ z) η a e (R z) ∧
          (∀ n l q V, R z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
            l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
            beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
            (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
                before γ (beadArea γ) (R z) n ≠ ⊤ ∧
                filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R z) n).toReal ∧
                  0 < v - (before γ (beadArea γ) (R z) n).toReal ∧
                  ENNReal.ofReal (v - (before γ (beadArea γ) (R z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
              ∀ᵐ v : ℝ, before γ (beadArea γ) (R z) n < ENNReal.ofReal v →
                ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q) →
                0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V) ∧
          (∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, R z n = some (l, q) ∧
            before γ (beadArea γ) (R z) n < ENNReal.ofReal v ∧
            ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q)) ∧
          ∀ n l q, R z n = some (l, q) → ∀ i, ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
            Dfun γ a e i zm z (R z) n w = H e i (DBead.mk γ q, w)

/-- Part A holds. -/
lemma lengthJoint (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC0 : Coupled γ (m0 γ) hZ ξZ) : LengthJoint γ :=
  MoT.Pf.S19_N5j.length_joint hγ hC0

/-- Part B holds. -/
lemma walkReading (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC0 : Coupled γ (m0 γ) hZ ξZ) : WalkReading γ :=
  fun _ hzm hzi => MoT.Pf.S19_N5h.walk_reading γ hγ hC0 hzm hzi

lemma core (γ : ℝ) (hA : LengthJoint γ) (hB : WalkReading γ) :
    ∃ (zm : Z0 × ℝ → ℝ × ℝ) (H : Side → Side → DBead γ 1 × ℝ → ℝ),
      Measurable zm ∧
      (∀ a b : ℝ, ∀ᵐ z ∂m0 γ, ∀ i, coord i (zm (z, b)) - coord i (zm (z, a)) =
        increment γ (hZ z) (etaZ γ z) i a b) ∧
      (∀ a : ℝ, ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i, coord i (zm (z, t)) - coord i (zm (z, a)) =
        increment γ (hZ z) (etaZ γ z) i a t) ∧
      (∀ (a : ℝ) (i : Side) (ε : ℝ), 0 < ε →
        Tendsto (fun s : ℝ => m0 γ {z | ε < |coord i (zm (z, a + s)) - coord i (zm (z, a))|}) (𝓝 0) (𝓝 0)) ∧
      (∀ e i, Measurable (H e i)) ∧
      ∀ (a : ℝ) (e : Side), ∃ R : Z0 → RawChain (Dec hWin 1), Measurable R ∧
        (m0 γ).map (fun z => beads γ (R z)) = halfLaw γ ∧
        ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
          IsHalf γ (hZ z) η a e (R z) ∧
          (∀ n l q V, R z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
            l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
            beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
            (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
                before γ (beadArea γ) (R z) n ≠ ⊤ ∧
                filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R z) n).toReal ∧
                  0 < v - (before γ (beadArea γ) (R z) n).toReal ∧
                  ENNReal.ofReal (v - (before γ (beadArea γ) (R z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
              ∀ᵐ v : ℝ, before γ (beadArea γ) (R z) n < ENNReal.ofReal v →
                ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q) →
                0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V) ∧
          (∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, R z n = some (l, q) ∧
            before γ (beadArea γ) (R z) n < ENNReal.ofReal v ∧
            ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q)) ∧
          ∀ n l q, R z n = some (l, q) → ∀ i, ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
            Dfun γ a e i zm z (R z) n w = H e i (DBead.mk γ q, w) := by
  obtain ⟨zm, hzm, hzi, hzf, hzp⟩ := hA
  obtain ⟨H, hHm, hH⟩ := hB zm hzm hzi
  exact ⟨zm, H, hzm, hzf, hzi, hzp, hHm, hH⟩

/-! ### The value at a fixed time of a function which is continuous in probability -/

lemma lipschitz_arctan : LipschitzWith 1 Real.arctan :=
  lipschitzWith_of_nnnorm_deriv_le Real.differentiable_arctan fun x => by
    rw [Real.deriv_arctan, ← NNReal.coe_le_coe, coe_nnnorm, Real.norm_of_nonneg (by positivity),
      NNReal.coe_one, div_le_one (by positivity)]
    nlinarith

lemma abs_arctan_le (x : ℝ) : |Real.arctan x| ≤ π / 2 :=
  abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩

lemma abs_arctan_sub_le (x y : ℝ) : |Real.arctan x - Real.arctan y| ≤ π ∧
    |Real.arctan x - Real.arctan y| ≤ |x - y| := by
  refine ⟨?_, ?_⟩
  · have h1 := abs_sub (Real.arctan x) (Real.arctan y)
    linarith [abs_arctan_le x, abs_arctan_le y]
  · have h1 := lipschitz_arctan.dist_le_mul x y
    simpa [Real.dist_eq] using h1

/-- The average of `arctan f` just after `u`. -/
def avgA (ε u : ℝ) (f : ℝ → ℝ) : ℝ := ε⁻¹ * ∫ v in Ioc u (u + ε), Real.arctan (f v)

lemma abs_avgA_le {ε : ℝ} (hε : 0 < ε) (u : ℝ) (f : ℝ → ℝ) : |avgA ε u f| ≤ π / 2 := by
  have h1 : ‖∫ v in Ioc u (u + ε), Real.arctan (f v)‖ ≤ π / 2 * volume.real (Ioc u (u + ε)) :=
    norm_setIntegral_le_of_norm_le_const (by simp) fun v _ => abs_arctan_le _
  rw [Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, Real.norm_eq_abs] at h1
  unfold avgA
  rw [abs_mul, abs_inv, abs_of_pos hε, inv_mul_le_iff₀ hε]
  linarith

lemma integrable_of_abs_le {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (h : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf C (Eventually.of_forall h)

lemma tendsto_avgA {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {F : Ω × ℝ → ℝ}
    (hF : Measurable F) (u : ℝ)
    (h : ∀ η : ℝ, 0 < η → Tendsto (fun s : ℝ => P {x | η < |F (x, u + s) - F (x, u)|}) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun ε : ℝ => ∫ x, |avgA ε u (fun v => F (x, v)) - Real.arctan (F (x, u))| ∂P) (𝓝[>] 0) (𝓝 0) := by
  set g : Ω × ℝ → ℝ := fun p => |Real.arctan (F p) - Real.arctan (F (p.1, u))| with hg
  have hgm : Measurable g :=
    ((Real.continuous_arctan.measurable.comp hF).sub
      (Real.continuous_arctan.measurable.comp (hF.comp (measurable_fst.prodMk measurable_const)))).norm
  have hgb : ∀ p, |g p| ≤ π := fun p => by
    rw [hg, abs_abs]
    exact (abs_arctan_sub_le _ _).1
  have hsec : ∀ v : ℝ, Integrable (fun x => g (x, v)) P := fun v =>
    integrable_of_abs_le (hgm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      fun x => hgb _
  -- the mean distance of the values at `u + s` and at `u`
  have hD : ∀ η : ℝ, 0 < η → ∀ᶠ s in 𝓝[>] (0 : ℝ), ∫ x, g (x, u + s) ∂P ≤ η := by
    intro η hη
    have hπ := Real.pi_pos
    have h1 : Tendsto (fun s : ℝ => P.real {x | η / 2 < |F (x, u + s) - F (x, u)|}) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (h (η / 2) (by positivity))
      exact h2
    filter_upwards [h1.eventually (gt_mem_nhds (show 0 < η / 2 / π by positivity))] with s hs
    set A := {x | η / 2 < |F (x, u + s) - F (x, u)|} with hA
    have hAm : MeasurableSet A := measurableSet_lt measurable_const
      ((hF.comp (measurable_id.prodMk measurable_const)).sub
        (hF.comp (measurable_id.prodMk measurable_const))).norm
    have hle : ∀ x, g (x, u + s) ≤ η / 2 + A.indicator (fun _ => π) x := by
      intro x
      by_cases hx : x ∈ A
      · rw [indicator_of_mem hx]
        linarith [(abs_arctan_sub_le (F (x, u + s)) (F (x, u))).1]
      · rw [indicator_of_notMem hx, add_zero]
        exact (abs_arctan_sub_le _ _).2.trans (not_lt.1 hx)
    have hi : Integrable (fun x => η / 2 + A.indicator (fun _ => π) x) P :=
      (integrable_const _).add ((integrable_const _).indicator hAm)
    refine (integral_mono (hsec _) hi hle).trans ?_
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hAm), integral_const,
      integral_indicator_const _ hAm]
    simp only [probReal_univ, one_smul, smul_eq_mul]
    have h3 : P.real A * π ≤ η / 2 := by
      rw [← le_div_iff₀ hπ]
      exact hs.le
    linarith
  refine Metric.tendsto_nhds.2 fun η hη => ?_
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hD (η / 2) (by positivity))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < δ from hδ)] with ε hε
  have hε0 : 0 < ε := hε.1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  have hpt : ∀ x, |avgA ε u (fun v => F (x, v)) - Real.arctan (F (x, u))| ≤
      ε⁻¹ * ∫ v in Ioc u (u + ε), g (x, v) := by
    intro x
    have hi : Integrable (fun v => Real.arctan (F (x, v))) (volume.restrict (Ioc u (u + ε))) :=
      integrable_of_abs_le (Real.continuous_arctan.measurable.comp
        (hF.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable fun v =>
        abs_arctan_le _
    have h1 : avgA ε u (fun v => F (x, v)) - Real.arctan (F (x, u)) =
        ε⁻¹ * ∫ v in Ioc u (u + ε), (Real.arctan (F (x, v)) - Real.arctan (F (x, u))) := by
      rw [integral_sub hi (integrable_const _), setIntegral_const,
        Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul, mul_sub,
        inv_mul_cancel_left₀ hε0.ne']
      rfl
    rw [h1, abs_mul, abs_inv, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
  have hprod : Integrable g (P.prod (volume.restrict (Ioc u (u + ε)))) :=
    integrable_of_abs_le hgm.aestronglyMeasurable hgb
  have hint : Integrable (fun x => ε⁻¹ * ∫ v in Ioc u (u + ε), g (x, v)) P :=
    hprod.integral_prod_left.const_mul _
  have hleft : Integrable (fun x => |avgA ε u (fun v => F (x, v)) - Real.arctan (F (x, u))|) P := by
    refine integrable_of_abs_le (C := π) ?_ fun x => ?_
    · have h1 : StronglyMeasurable fun x => ∫ v in Ioc u (u + ε), Real.arctan (F (x, v)) :=
        (Real.continuous_arctan.measurable.comp hF).stronglyMeasurable.integral_prod_right'
          (ν := volume.restrict (Ioc u (u + ε)))
      exact ((h1.measurable.const_mul _).sub (Real.continuous_arctan.measurable.comp
        (hF.comp (measurable_id.prodMk measurable_const)))).norm.aestronglyMeasurable
    · rw [abs_abs]
      have h1 := abs_sub (avgA ε u fun v => F (x, v)) (Real.arctan (F (x, u)))
      linarith [abs_avgA_le hε0 u fun v => F (x, v), abs_arctan_le (F (x, u))]
  refine lt_of_le_of_lt (integral_mono hleft hint hpt) ?_
  rw [integral_const_mul, integral_integral_swap (f := fun x v => g (x, v)) hprod]
  have h2 : ∫ v in Ioc u (u + ε), ∫ x, g (x, v) ∂P ≤ ∫ _ in Ioc u (u + ε), η / 2 := by
    refine setIntegral_mono_on hprod.integral_prod_right (integrableOn_const (by simp)) measurableSet_Ioc
      fun v hv => ?_
    have h3 := hsub (show v - u ∈ Ioo 0 δ from ⟨sub_pos.2 hv.1, by
      have := hv.2
      have := hε.2
      linarith⟩)
    simpa only [mem_setOf_eq, add_sub_cancel] using h3
  rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), add_sub_cancel_left, smul_eq_mul] at h2
  calc ε⁻¹ * ∫ v in Ioc u (u + ε), ∫ x, g (x, v) ∂P ≤ ε⁻¹ * (ε * (η / 2)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = η / 2 := inv_mul_cancel_left₀ hε0.ne' _
    _ < η := by linarith

/-- A sequence of bounded readings of a random object which is summably close to some variable for one
coupling converges for the law of the object. -/
lemma ae_converges {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → X) (hc : Measurable c) (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) {C : ℝ}
    (hfb : ∀ n x, |f n x| ≤ C) (G : Ω → ℝ) (hG : Measurable G) (hGb : ∀ x, |G x| ≤ C)
    (h : ∀ n, ∫ x, |f n (c x) - G x| ∂P ≤ (1 / 2) ^ n) :
    ∀ᵐ y ∂P.map c, Tendsto (fun n => f n y) atTop (𝓝 (liminf (fun n => f n y) atTop)) := by
  have hdm : ∀ n, Measurable fun y => |f (n + 1) y - f n y| := fun n => ((hf _).sub (hf n)).norm
  have hi : ∀ n, Integrable (fun x => |f n (c x) - G x|) P := fun n => by
    refine integrable_of_abs_le (C := C + C) (((hf n).comp hc).sub hG).norm.aestronglyMeasurable fun x => ?_
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add (hfb _ _) (hGb _))
  have hbound : ∀ n, ∫⁻ y, ENNReal.ofReal |f (n + 1) y - f n y| ∂P.map c ≤
      ENNReal.ofReal (2 * (1 / 2) ^ n) := by
    intro n
    have hi2 : Integrable (fun x => |f (n + 1) (c x) - f n (c x)|) P := by
      refine integrable_of_abs_le (C := C + C) ((hdm n).comp hc).aestronglyMeasurable fun x => ?_
      rw [abs_abs]
      exact (abs_sub _ _).trans (add_le_add (hfb _ _) (hfb _ _))
    rw [lintegral_map (hdm n).ennreal_ofReal hc,
      ← ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun _ => abs_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∀ x, |f (n + 1) (c x) - f n (c x)| ≤ |f (n + 1) (c x) - G x| + |f n (c x) - G x| := fun x => by
      rw [abs_sub_comm (f n (c x))]
      exact abs_sub_le _ _ _
    refine (integral_mono hi2 ((hi _).add (hi _)) h1).trans ?_
    rw [integral_add' (hi _) (hi _)]
    have h2 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) n.le_succ
    linarith [h (n + 1), h n]
  have hsum : ∫⁻ y, ∑' n, ENNReal.ofReal |f (n + 1) y - f n y| ∂P.map c ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hdm n).ennreal_ofReal.aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hbound)
    exact (summable_geometric_two.mul_left 2).tsum_ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum fun n => (hdm n).ennreal_ofReal) hsum] with y hy
  have h1 : Summable fun n => |f (n + 1) y - f n y| := by
    refine (ENNReal.summable_toReal hy.ne).congr fun n => ?_
    exact ENNReal.toReal_ofReal (abs_nonneg _)
  have h2 : CauchySeq fun n => f n y := by
    refine cauchySeq_of_summable_dist (h1.congr fun n => ?_)
    rw [dist_comm, Real.dist_eq]
  obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete h2
  rwa [hl.liminf_eq]

/-- If readings converge for the law of the object and tend in mean to `G` for a coupling with this
law, their limit is `G`. -/
lemma ae_limit_eq {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] (P : Measure Ω) [IsProbabilityMeasure P]
    (c : Ω → X) (hc : Measurable c) (f : ℕ → X → ℝ) (hf : ∀ n, Measurable (f n)) {C : ℝ}
    (hfb : ∀ n x, |f n x| ≤ C) (G : Ω → ℝ) (hG : Measurable G) (hGb : ∀ x, |G x| ≤ C)
    (hconv : ∀ᵐ y ∂P.map c, Tendsto (fun n => f n y) atTop (𝓝 (liminf (fun n => f n y) atTop)))
    (h : Tendsto (fun n => ∫ x, |f n (c x) - G x| ∂P) atTop (𝓝 0)) :
    ∀ᵐ x ∂P, liminf (fun n => f n (c x)) atTop = G x := by
  set L : Ω → ℝ := fun x => liminf (fun n => f n (c x)) atTop with hL
  have hLm : Measurable L := Measurable.liminf fun n => (hf n).comp hc
  have hae := ae_of_ae_map hc.aemeasurable hconv
  have hb : ∀ n x, |f n (c x) - G x| ≤ C + C := fun n x =>
    (abs_sub _ _).trans (add_le_add (hfb _ _) (hGb _))
  have h1 : Tendsto (fun n => ∫ x, |f n (c x) - G x| ∂P) atTop (𝓝 (∫ x, |L x - G x| ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C + C)
      (fun n => (((hf n).comp hc).sub hG).norm.aestronglyMeasurable) (integrable_const _)
      (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [Real.norm_eq_abs, abs_abs]
      exact hb n x
    · filter_upwards [hae] with x hx
      exact (hx.sub_const (G x)).abs
  have h0 : ∫ x, |L x - G x| ∂P = 0 := tendsto_nhds_unique h1 h
  have hLb : ∀ᵐ x ∂P, |L x| ≤ C := by
    filter_upwards [hae] with x hx
    exact le_of_tendsto' hx.abs fun n => hfb _ _
  have hi : Integrable (fun x => |L x - G x|) P := by
    refine Integrable.of_bound (hLm.sub hG).norm.aestronglyMeasurable (C + C) ?_
    filter_upwards [hLb] with x hx
    rw [Real.norm_eq_abs, abs_abs]
    exact (abs_sub _ _).trans (add_le_add hx (hGb _))
  have h2 := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg _) hi).1 h0
  filter_upwards [h2] with x hx
  exact sub_eq_zero.1 (abs_eq_zero.1 hx)

/-! ### The function on chains -/

/-- The sum of `f` over the beads before the bead `n`. -/
def bef (γ : ℝ) (f : DBead γ 1 → ℝ≥0∞) (r : RawChain (DBead γ 1)) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r n then (r j).elim 0 (fun q => f q.2) else 0

lemma bef_map (γ : ℝ) (f : DBead γ 1 → ℝ≥0∞) (r : RawChain (Dec hWin 1)) (n : ℕ) :
    bef γ f (r.map (DBead.mk γ)) n = before γ f r n := by
  unfold bef before
  refine tsum_congr fun j => ?_
  have hlab : ∀ m, lab (r.map (DBead.mk γ)) m = lab r m := fun m => by
    unfold lab RawChain.map
    cases r m <;> rfl
  rw [hlab, hlab]
  cases hj : r j <;> simp [RawChain.map, hj]

/-- The term of the bead `n` at the local time `v` of the half. -/
def term (γ : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) (r : RawChain (DBead γ 1)) (v : ℝ) (n : ℕ) : ℝ :=
  (r n).elim 0 fun q =>
    if bef γ A r n < ENNReal.ofReal v ∧ ENNReal.ofReal v < bef γ A r n + A q.2 then
      H (q.2, v - (bef γ A r n).toReal) - (bef γ B r n).toReal else 0

/-- The reading of the half at the local time `v`. -/
def Gf (γ : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) (r : RawChain (DBead γ 1)) (v : ℝ) : ℝ :=
  (∑' n, ENNReal.ofReal (term γ A B H r v n)).toReal - (∑' n, ENNReal.ofReal (-term γ A B H r v n)).toReal

lemma tsum_same {X : Type} {r s : RawChain X} (E : {n // (r n).isSome} ≃ {n // (s n).isSome}) (g g' : ℕ → ℝ≥0∞)
    (hg : ∀ j, ¬(r j).isSome → g j = 0) (hg' : ∀ j, ¬(s j).isSome → g' j = 0)
    (h : ∀ k : {n // (r n).isSome}, g k.1 = g' (E k).1) : ∑' j, g j = ∑' j, g' j := by
  have h1 : ∑' k : {n // (r n).isSome}, g k.1 = ∑' j, g j :=
    tsum_subtype_eq_of_support_subset (s := {n | (r n).isSome}) fun j hj => by
      by_contra hc
      exact hj (hg j hc)
  have h2 : ∑' k : {n // (s n).isSome}, g' k.1 = ∑' j, g' j :=
    tsum_subtype_eq_of_support_subset (s := {n | (s n).isSome}) fun j hj => by
      by_contra hc
      exact hj (hg' j hc)
  rw [← h1, ← h2, ← E.tsum_eq (fun k => g' k.1)]
  exact tsum_congr h

lemma Gf_same (γ : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) {r s : RawChain (DBead γ 1)}
    (h : SameChain r s) (v : ℝ) : Gf γ A B H r v = Gf γ A B H s v := by
  obtain ⟨E, h1, h2⟩ := h
  have hget : ∀ k : {n // (r n).isSome}, ∃ x y, r k.1 = some x ∧ s (E k).1 = some y ∧ x.2 = y.2 ∧
      lab r k.1 = x.1 ∧ lab s (E k).1 = y.1 := by
    intro k
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 k.2
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 (E k).2
    have h3 := h1 k
    rw [Option.get_of_eq_some _ hx, Option.get_of_eq_some _ hy] at h3
    refine ⟨x, y, hx, hy, h3, ?_, ?_⟩
    · unfold lab
      rw [hx]
      rfl
    · unfold lab
      rw [hy]
      rfl
  have hlt : ∀ k n : {n // (r n).isSome}, lab r k.1 < lab r n.1 ↔ lab s (E k).1 < lab s (E n).1 := by
    intro k n
    have h3 := h2 k n
    obtain ⟨x, y, hx, hy, -, hlx, hly⟩ := hget k
    obtain ⟨x', y', hx', hy', -, hlx', hly'⟩ := hget n
    rw [Option.get_of_eq_some _ hx, Option.get_of_eq_some _ hy, Option.get_of_eq_some _ hx',
      Option.get_of_eq_some _ hy'] at h3
    rw [hlx, hly, hlx', hly']
    exact h3
  have hbef : ∀ (f : DBead γ 1 → ℝ≥0∞) (n : {n // (r n).isSome}), bef γ f r n.1 = bef γ f s (E n).1 := by
    intro f n
    refine tsum_same E _ _ (fun j hj => if_neg fun hc => hj hc.1) (fun j hj => if_neg fun hc => hj hc.1) fun k => ?_
    obtain ⟨x, y, hx, hy, hxy, -, -⟩ := hget k
    have hiff : ((r k.1).isSome ∧ lab r k.1 < lab r n.1) ↔ ((s (E k).1).isSome ∧ lab s (E k).1 < lab s (E n).1) := by
      simp only [k.2, (E k).2, true_and]
      exact hlt k n
    have hv : (r k.1).elim 0 (fun q => f q.2) = (s (E k).1).elim 0 (fun q => f q.2) := by
      rw [hx, hy]
      show f x.2 = f y.2
      rw [hxy]
    simp only [hiff, hv]
  have hterm : ∀ n : {n // (r n).isSome}, term γ A B H r v n.1 = term γ A B H s v (E n).1 := by
    intro n
    obtain ⟨x, y, hx, hy, hxy, -, -⟩ := hget n
    unfold term
    rw [hbef A n, hbef B n, hx, hy]
    show (if _ ∧ _ < _ + A x.2 then H (x.2, _) - _ else 0) = if _ ∧ _ < _ + A y.2 then H (y.2, _) - _ else 0
    rw [hxy]
  have hnone : ∀ (t : RawChain (DBead γ 1)) n, ¬(t n).isSome → term γ A B H t v n = 0 := by
    intro t n hn
    unfold term
    rw [Option.not_isSome_iff_eq_none.1 hn]
    rfl
  unfold Gf
  congr 2
  · refine tsum_same E _ _ (fun j hj => ?_) (fun j hj => ?_) fun k => by rw [hterm k]
    · rw [hnone r j hj, ENNReal.ofReal_zero]
    · rw [hnone s j hj, ENNReal.ofReal_zero]
  · refine tsum_same E _ _ (fun j hj => ?_) (fun j hj => ?_) fun k => by rw [hterm k]
    · rw [hnone r j hj, neg_zero, ENNReal.ofReal_zero]
    · rw [hnone s j hj, neg_zero, ENNReal.ofReal_zero]

lemma measurable_bef (γ : ℝ) {f : DBead γ 1 → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable fun r => bef γ f r n := by
  refine Measurable.ennreal_tsum fun j => Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_isSome j).inter (measurableSet_lt (measurable_lab j) (measurable_lab n))
  · exact measurable_option_elim (measurable_pi_apply j)
      (ψ := fun p : RawChain (DBead γ 1) × (ℝ × DBead γ 1) => f p.2.2)
      (hf.comp (measurable_snd.comp measurable_snd)) 0

lemma measurable_Gf (γ : ℝ) {A B : DBead γ 1 → ℝ≥0∞} {H : DBead γ 1 × ℝ → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hH : Measurable H) :
    Measurable fun p : RawChain (DBead γ 1) × ℝ => Gf γ A B H p.1 p.2 := by
  have hterm : ∀ n, Measurable fun p : RawChain (DBead γ 1) × ℝ => term γ A B H p.1 p.2 n := by
    intro n
    have hbA : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => bef γ A x.1.1 n :=
      (measurable_bef γ hA n).comp (measurable_fst.comp measurable_fst)
    have hbB : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => bef γ B x.1.1 n :=
      (measurable_bef γ hB n).comp (measurable_fst.comp measurable_fst)
    have hv : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => x.1.2 :=
      measurable_snd.comp measurable_fst
    have hd : Measurable fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) => x.2.2 :=
      measurable_snd.comp measurable_snd
    exact measurable_option_elim ((measurable_pi_apply n).comp measurable_fst)
      (ψ := fun x : (RawChain (DBead γ 1) × ℝ) × (ℝ × DBead γ 1) =>
        if bef γ A x.1.1 n < ENNReal.ofReal x.1.2 ∧ ENNReal.ofReal x.1.2 < bef γ A x.1.1 n + A x.2.2 then
          H (x.2.2, x.1.2 - (bef γ A x.1.1 n).toReal) - (bef γ B x.1.1 n).toReal else 0)
      (Measurable.ite ((measurableSet_lt hbA (ENNReal.measurable_ofReal.comp hv)).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp hv) (hbA.add (hA.comp hd))))
        ((hH.comp (hd.prodMk (hv.sub (ENNReal.measurable_toReal.comp hbA)))).sub
          (ENNReal.measurable_toReal.comp hbB)) measurable_const) 0
  exact (ENNReal.measurable_toReal.comp (Measurable.ennreal_tsum fun n =>
    ENNReal.measurable_ofReal.comp (hterm n))).sub
    (ENNReal.measurable_toReal.comp (Measurable.ennreal_tsum fun n =>
      ENNReal.measurable_ofReal.comp (hterm n).neg))

/-- The average of the reading just after the local time `u`, on chains. -/
def gc (γ u ε : ℝ) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ) : Chain (DBead γ 1) → ℝ :=
  Quotient.lift (fun r => avgA ε u (Gf γ A B H r)) fun r s h => by
    have h' : Gf γ A B H r = Gf γ A B H s := funext fun v => Gf_same γ A B H h v
    show avgA ε u (Gf γ A B H r) = avgA ε u (Gf γ A B H s)
    rw [h']

lemma measurable_gc (γ u ε : ℝ) {A B : DBead γ 1 → ℝ≥0∞} {H : DBead γ 1 × ℝ → ℝ} (hA : Measurable A)
    (hB : Measurable B) (hH : Measurable H) : Measurable (gc γ u ε A B H) := by
  have h1 : Measurable fun r : RawChain (DBead γ 1) => avgA ε u (Gf γ A B H r) := by
    unfold avgA
    exact measurable_const.mul (((Real.continuous_arctan.measurable.comp
      (measurable_Gf γ hA hB hH)).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioc u (u + ε)))).measurable)
  exact fun _ ht => h1 ht

lemma abs_gc_le (γ u : ℝ) {ε : ℝ} (hε : 0 < ε) (A B : DBead γ 1 → ℝ≥0∞) (H : DBead γ 1 × ℝ → ℝ)
    (c : Chain (DBead γ 1)) : |gc γ u ε A B H c| ≤ π / 2 := by
  induction c using Quotient.inductionOn with
  | h r => exact abs_avgA_le hε u _

/-- The reading of a half is the shifted length. -/
lemma Gf_eq (γ : ℝ) (a : ℝ) (e i : Side) (zm : Z0 × ℝ → ℝ × ℝ) (H : DBead γ 1 × ℝ → ℝ) (z : Z0)
    (r : RawChain (Dec hWin 1))
    (htile : ∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, r n = some (l, q) ∧ before γ (beadArea γ) r n < ENNReal.ofReal v ∧
      ENNReal.ofReal v < before γ (beadArea γ) r n + beadArea γ (DBead.mk γ q))
    (hread : ∀ n l q, r n = some (l, q) → ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
      Dfun γ a e i zm z r n w = H (DBead.mk γ q, w)) :
    ∀ᵐ v : ℝ, 0 < v → Gf γ (beadArea γ) (beadBank γ (e.select i.opp i)) H (r.map (DBead.mk γ)) v =
      coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) := by
  have hshift : ∀ n, ∀ᵐ v : ℝ, ∀ l q, r n = some (l, q) → 0 < v - (before γ (beadArea γ) r n).toReal →
      ENNReal.ofReal (v - (before γ (beadArea γ) r n).toReal) < beadArea γ (DBead.mk γ q) →
      Dfun γ a e i zm z r n (v - (before γ (beadArea γ) r n).toReal) =
        H (DBead.mk γ q, v - (before γ (beadArea γ) r n).toReal) := by
    intro n
    cases hn : r n with
    | none => exact Eventually.of_forall fun v l q h => absurd h (by simp)
    | some x =>
      have h := (measurePreserving_sub_right volume (before γ (beadArea γ) r n).toReal).quasiMeasurePreserving.ae
        (hread n x.1 x.2 hn)
      filter_upwards [h] with v hv l q hlq h1 h2
      rw [Option.some.injEq] at hlq
      rw [hlq] at hv
      exact hv h1 h2
  filter_upwards [htile, ae_all_iff.2 hshift] with v ht hs hv
  obtain ⟨n, ⟨l, q, hn, hlo, hhi⟩, huniq⟩ := ht hv
  have htop : before γ (beadArea γ) r n ≠ ⊤ := ne_top_of_lt hlo
  set S := (before γ (beadArea γ) r n).toReal with hS
  have hSo : ENNReal.ofReal S = before γ (beadArea γ) r n := ENNReal.ofReal_toReal htop
  have hw0 : 0 < v - S := by
    rw [← hSo] at hlo
    exact sub_pos.2 (ENNReal.ofReal_lt_ofReal_iff'.1 hlo).1
  have hw : ENNReal.ofReal (v - S) < beadArea γ (DBead.mk γ q) := by
    rw [ENNReal.ofReal_sub _ (by rw [hS]; exact ENNReal.toReal_nonneg), hSo]
    refine ENNReal.sub_lt_of_lt_add ?_ (by rwa [add_comm] at hhi)
    rw [← hSo]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hD := hs n l q hn hw0 hw
  rw [← hS] at hD
  have hmap : ∀ m, (r.map (DBead.mk γ)) m = (r m).map fun p => (p.1, DBead.mk γ p.2) := fun m => rfl
  have hother : ∀ m, m ≠ n → term γ (beadArea γ) (beadBank γ (e.select i.opp i)) H (r.map (DBead.mk γ)) v m = 0 := by
    intro m hm
    unfold term
    rw [hmap]
    cases hrm : r m with
    | none => rfl
    | some x =>
      show (if _ then _ else _) = (0 : ℝ)
      refine if_neg fun hc => hm (huniq m ⟨x.1, x.2, hrm, ?_⟩)
      rwa [bef_map] at hc
  have hn' : term γ (beadArea γ) (beadBank γ (e.select i.opp i)) H (r.map (DBead.mk γ)) v n =
      coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) := by
    unfold term
    rw [hmap, hn]
    show (if _ then _ else _) = _
    rw [if_pos (by rw [bef_map]; exact ⟨hlo, hhi⟩), bef_map, bef_map, ← hS, ← hD]
    unfold Dfun
    rw [← hS, add_sub_cancel, add_sub_cancel_right]
  unfold Gf
  rw [tsum_eq_single n (fun m hm => by rw [hother m hm, ENNReal.ofReal_zero]),
    tsum_eq_single n (fun m hm => by rw [hother m hm, neg_zero, ENNReal.ofReal_zero]), hn',
    ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', max_zero_sub_max_neg_zero_eq_self]

/-! ### The statements -/

/-- The contour of a coupled setting is proper, onto and passes through balls in order. -/
lemma clock_props (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, (quantumCurve γ (h x) (ξ x)).proper ∧ Function.Surjective (quantumCurve γ (h x) (ξ x)).η ∧
      ∀ s t : ℝ, s < t → ∃ z, ∃ r > 0, (quantumCurve γ (h x) (ξ x)).η ⁻¹' Metric.ball z r ⊆ Ioo s t := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs] with x hx hbx
  obtain ⟨-, hp, hs, -, -, τ, -, -, hξ⟩ := hx
  refine ⟨hp, hs, fun a b hab => ?_⟩
  obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm a) (τ.symm b) (τ.symm.strictMono hab)
  refine ⟨z, ρ, hρ, fun u hu => ?_⟩
  have h1 : τ.symm u ∈ Ioo (τ.symm a) (τ.symm b) := by
    refine hsub ?_
    show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
    rw [hξ]
    show (quantumCurve γ (h x) (ξ x)).η (τ (τ.symm u)) ∈ Metric.ball z ρ
    rw [τ.apply_symm_apply]
    exact hu
  exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩

/-- **Lemma 19.2 with one function** for all coupled settings and all times. -/
theorem lemma19_2_one (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ a : ℝ, ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  by_cases hex : Coupled γ (m0 γ) hZ ξZ
  swap
  · refine ⟨fun _ => 0, measurable_const, fun P h ξ hC => absurd (canonical hγ hC).1 hex⟩
  have := hex.prob
  obtain ⟨zm, H, hzm, hzf, -, hzp, hHm, hH⟩ := core γ (lengthJoint γ hγ hex) (walkReading γ hγ hex)
  have hA := measurable_beadArea hγ
  have hB : ∀ i : Side, Measurable (beadBank γ (e.select i.opp i)) := fun i => measurable_beadBank hγ _
  choose R hRm hRlaw hRae using fun a => hH a e
  -- the length from the time `a`, at the local time `v` of the half
  set F : ℝ → Side → Z0 × ℝ → ℝ := fun a i p =>
    coord i (zm (p.1, a + e.sign * p.2)) - coord i (zm (p.1, a)) with hFdef
  have hF : ∀ a i, Measurable (F a i) := fun a i =>
    ((continuous_coord i).measurable.comp (hzm.comp (measurable_fst.prodMk
        (measurable_const.add (measurable_const.mul measurable_snd))))).sub
      ((continuous_coord i).measurable.comp (hzm.comp (measurable_fst.prodMk measurable_const)))
  have hmean : ∀ a i, Tendsto (fun ε : ℝ => ∫ z, |avgA ε u (fun v => F a i (z, v)) -
      Real.arctan (F a i (z, u))| ∂m0 γ) (𝓝[>] 0) (𝓝 0) := by
    intro a i
    refine tendsto_avgA (m0 γ) (hF a i) u fun η hη => ?_
    have h1 : Tendsto (fun s : ℝ => e.sign * s) (𝓝[>] 0) (𝓝 0) := by
      have h2 := (continuous_const_mul e.sign).tendsto (0 : ℝ)
      rw [mul_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    refine ((hzp (a + e.sign * u) i η hη).comp h1).congr fun s => ?_
    show m0 γ _ = m0 γ _
    congr 1
    ext z
    simp only [mem_setOf_eq, hFdef]
    rw [show a + e.sign * (u + s) = a + e.sign * u + e.sign * s by ring, sub_sub_sub_cancel_right]
  -- times along which the means are summable, chosen at the time `0`
  have hchoose : ∀ (i : Side) (n : ℕ), ∃ ε : ℝ, (0 < ε ∧ ε < 1 / ((n : ℝ) + 1)) ∧
      ∫ z, |avgA ε u (fun v => F 0 i (z, v)) - Real.arctan (F 0 i (z, u))| ∂m0 γ ≤ (1 / 2) ^ n := by
    intro i n
    have h1 := (hmean 0 i).eventually (ge_mem_nhds (show (0 : ℝ) < (1 / 2) ^ n by positivity))
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioo (0 : ℝ) (1 / ((n : ℝ) + 1)) :=
      Ioo_mem_nhdsGT (by positivity)
    obtain ⟨ε, h3, h4⟩ := (h2.and h1).exists
    exact ⟨ε, h3, h4⟩
  choose ε hε hεm using hchoose
  have hε0 : ∀ i, Tendsto (ε i) atTop (𝓝[>] (0 : ℝ)) := fun i =>
    tendsto_nhdsWithin_iff.2 ⟨squeeze_zero (fun n => (hε i n).1.le) (fun n => (hε i n).2.le)
      tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall fun n => (hε i n).1⟩
  -- the readings on chains
  set f : Side → ℕ → Chain (DBead γ 1) → ℝ := fun i n =>
    gc γ u (ε i n) (beadArea γ) (beadBank γ (e.select i.opp i)) (H e i) with hfdef
  have hfm : ∀ i n, Measurable (f i n) := fun i n => measurable_gc γ u _ hA (hB i) (hHm e i)
  have hfb : ∀ i n c, |f i n c| ≤ π / 2 := fun i n c => abs_gc_le γ u (hε i n).1 _ _ _ c
  have hcm : ∀ a, Measurable fun z => beads γ (R a z) := fun a => (measurable_beads γ 1).comp (hRm a)
  have hGm : ∀ a i, Measurable fun z => Real.arctan (F a i (z, u)) := fun a i =>
    Real.continuous_arctan.measurable.comp ((hF a i).comp (measurable_id.prodMk measurable_const))
  have hread : ∀ a i, ∀ᵐ z ∂m0 γ, ∀ n, f i n (beads γ (R a z)) = avgA (ε i n) u (fun v => F a i (z, v)) := by
    intro a i
    filter_upwards [hRae a] with z hz n
    obtain ⟨-, -, htile, hr⟩ := hz
    have h1 := Gf_eq γ a e i zm (H e i) z (R a z) htile fun m l q hm => hr m l q hm i
    show avgA _ u (Gf γ _ _ _ ((R a z).map (DBead.mk γ))) = _
    unfold avgA
    congr 1
    refine setIntegral_congr_ae measurableSet_Ioc (h1.mono fun v hv hmem => ?_)
    rw [hv (lt_of_le_of_lt hu hmem.1)]
  have hL1 : ∀ a i n, ∫ z, |f i n (beads γ (R a z)) - Real.arctan (F a i (z, u))| ∂m0 γ =
      ∫ z, |avgA (ε i n) u (fun v => F a i (z, v)) - Real.arctan (F a i (z, u))| ∂m0 γ := by
    intro a i n
    refine integral_congr_ae ((hread a i).mono fun z hz => ?_)
    simp only [hz n]
  have hconv : ∀ i, ∀ᵐ c ∂halfLaw γ,
      Tendsto (fun n => f i n c) atTop (𝓝 (liminf (fun n => f i n c) atTop)) := by
    intro i
    rw [← hRlaw 0]
    exact ae_converges (m0 γ) _ (hcm 0) (f i) (hfm i) (hfb i) _ (hGm 0 i) (fun z => abs_arctan_le _)
      fun n => (hL1 0 i n).le.trans (hεm i n)
  have hlim : ∀ a i, ∀ᵐ z ∂m0 γ,
      liminf (fun n => f i n (beads γ (R a z))) atTop = Real.arctan (F a i (z, u)) := by
    intro a i
    refine ae_limit_eq (m0 γ) _ (hcm a) (f i) (hfm i) (hfb i) _ (hGm a i) (fun z => abs_arctan_le _)
      ((hRlaw a).symm ▸ hconv i) ?_
    exact ((hmean a i).comp (hε0 i)).congr fun n => (hL1 a i n).symm
  set g1 : Side → Chain (DBead γ 1) → ℝ := fun i c => Real.tan (liminf (fun n => f i n c) atTop) with hg1
  have hg1m : ∀ i, Measurable (g1 i) := fun i => by
    have h1 : Measurable Real.tan := by
      have h2 : Real.tan = fun x => Real.sin x / Real.cos x := funext Real.tan_eq_sin_div_cos
      rw [h2]
      exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
    exact h1.comp (Measurable.liminf (hfm i))
  refine ⟨fun c => (g1 .left c, g1 .right c), (hg1m .left).prodMk (hg1m .right), ?_⟩
  intro Ω _ P h ξ hC a
  refine pull hγ hC (Φ := fun h ξ => ∀ r, IsHalf γ h (quantumCurve γ h ξ) a e r → ∀ i,
    coord i (g1 .left (beads γ r), g1 .right (beads γ r)) =
      increment γ h (quantumCurve γ h ξ) i a (a + e.sign * u)) ?_
  filter_upwards [hRae a, ae_all_iff.2 fun i : Fin 2 => hlim a (if i = 0 then .left else .right),
    hzf a (a + e.sign * u), isHalf_new γ hγ hex a e] with z hz hl hf huniq r hr i
  obtain ⟨hhalf, -⟩ := hz
  have hcoord : coord i (g1 .left (beads γ r), g1 .right (beads γ r)) = g1 i (beads γ r) := by
    cases i <;> rfl
  have hli : liminf (fun n => f i n (beads γ (R a z))) atTop = Real.arctan (F a i (z, u)) := by
    cases i
    · simpa using hl 0
    · simpa using hl 1
  rw [hcoord, huniq r (R a z) hr hhalf, ← hf i, hg1]
  show Real.tan (liminf (fun n => f i n (beads γ (R a z))) atTop) = _
  rw [hli, Real.tan_arctan]
where
  isHalf_new (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ (m0 γ) hZ ξZ) (a : ℝ) (e : Side) :
      ∀ᵐ z ∂m0 γ, ∀ r r', IsHalf γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a e r →
        IsHalf γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a e r' → beads γ r = beads γ r' :=
    MoT.Pf.S19_N19_U.isHalf_unique γ hγ (m0 γ) hZ ξZ hC a e

/-- **Lemma 19.2.** -/
theorem lemma19_2 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) (u : ℝ) (hu : 0 ≤ u) :
    ∃ g : Chain (DBead γ 1) → ℝ × ℝ, Measurable g ∧
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ i, coord i (g (beads γ r)) = increment γ (h x) η i a (a + e.sign * u) := by
  obtain ⟨g, hg, hgr⟩ := lemma19_2_one γ hγ e u hu
  exact ⟨g, hg, hgr P h ξ hC a⟩

/-- **Lemma 19.2 for one bead.** -/
theorem lemma19_2_bead {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) :
    ∃ g : Side → DBead γ 1 × ℝ → ℝ × ℝ, (∀ e, Measurable (g e)) ∧
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
          ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
            ∀ i, increment γ (h x) η i (a + e.sign * q.1) (a + e.sign * q.2) =
              coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.2)) -
                coord i (g e (DBead.mk γ p, filledIn γ (h x) η a e V q.1)) := by
  have hC0 := (canonical hγ hC).1
  obtain ⟨zm, H, -, -, hzi, -, hHm, hH⟩ := core γ (lengthJoint γ hγ hC0) (walkReading γ hγ hC0)
  refine ⟨fun e d => (H e .left d, H e .right d), fun e => (hHm e .left).prodMk (hHm e .right), fun a e => ?_⟩
  refine pull hγ hC (Φ := fun h ξ => let η := quantumCurve γ h ξ
    ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ h (outward η a e) V p →
      ∀ᵐ q : ℝ × ℝ, 0 < q.1 → 0 < q.2 → pt (η.η (a + e.sign * q.1)) ∈ V → pt (η.η (a + e.sign * q.2)) ∈ V →
        ∀ i, increment γ h η i (a + e.sign * q.1) (a + e.sign * q.2) =
          coord i (H e .left (DBead.mk γ p, filledIn γ h η a e V q.2),
              H e .right (DBead.mk γ p, filledIn γ h η a e V q.2)) -
            coord i (H e .left (DBead.mk γ p, filledIn γ h η a e V q.1),
              H e .right (DBead.mk γ p, filledIn γ h η a e V q.1))) ?_
  obtain ⟨R, -, -, hR⟩ := hH a e
  have hadd := (MoT.Pf.S18_main.lemma18_1 γ hγ (m0 γ) hZ ξZ hC0 (fun _ => 0) (fun _ => a) 2).1
  filter_upwards [hR, hzi a, clock_props γ hγ (m0 γ) hZ ξZ hC0, hadd] with z hz hzz hclock hG
  intro η V p hV hp
  obtain ⟨hhalf, hgeo, -, hread⟩ := hz
  obtain ⟨hpr, hsu, hbl⟩ := hclock
  obtain ⟨U, h1, h2⟩ := hhalf
  obtain ⟨n, ⟨hsome, hUn⟩, -⟩ := h2 V hV
  obtain ⟨⟨l, q'⟩, hn⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hcomp, hl, hblk⟩ := h1 n l q' hn
  rw [hUn] at hcomp hl hblk
  have hpole : pole ∉ V := by
    obtain ⟨w0, -, hw0⟩ := hV
    intro hmem
    rw [hw0] at hmem
    obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
    exact OnePoint.coe_ne_infty w hw
  have hmk : DBead.mk γ p = DBead.mk γ q' := Quot.sound
    (MoT.Pf.S19_N19_U.isBlock_sameDisk hpole
      (MoT.Pf.S19_N19_U.enters_inBlock hpr hsu hbl a e (MoT.Pf.S19_N19_U.trace_inBlock hp)) hp hblk)
  obtain ⟨-, hv, -⟩ := hgeo n l q' V hn hcomp hl hblk
  -- the increments add up at almost every pair of times
  have hmp : ∀ᵐ q : ℝ × ℝ, GoodWalks γ (hZ z) η
      (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => a) ∪ range ![a + e.sign * q.1, a + e.sign * q.2]) := by
    have h1 := MeasureTheory.QuasiMeasurePreserving.prodMap (qmp_side a e) (qmp_side a e)
    have h2 := ((volume_preserving_finTwoArrow ℝ).symm _).quasiMeasurePreserving
    have h3 := (h2.comp h1).ae hG
    filter_upwards [h3] with q hq
    exact hq
  have hzq : ∀ᵐ v : ℝ, ∀ i, coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) =
      increment γ (hZ z) η i a (a + e.sign * v) := (qmp_side a e).ae hzz
  have hz1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hzq
  have hz2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hzq
  -- the reading of the bead at almost every time
  set S := (before γ (beadArea γ) (R z) n).toReal with hS
  have : Countable Side := ⟨⟨fun s => match s with | .left => 0 | .right => 1, fun a b => by
    cases a <;> cases b <;> simp⟩⟩
  have hshift : ∀ᵐ v : ℝ, ∀ i, 0 < v - S → ENNReal.ofReal (v - S) < beadArea γ (DBead.mk γ q') →
      Dfun γ a e i zm z (R z) n (v - S) = H e i (DBead.mk γ q', v - S) := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_sub_right volume S).quasiMeasurePreserving.ae (hread n l q' hn i)
  have hs1 := (Measure.quasiMeasurePreserving_fst (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hshift
  have hs2 := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))).ae hshift
  rw [← Measure.volume_eq_prod] at hz1 hz2 hs1 hs2
  filter_upwards [hmp, hz1, hz2, hs1, hs2] with q hg e1 e2 f1 f2 hq1 hq2 hm1 hm2 i
  have key : ∀ t : ℝ, 0 < t → pt (η.η (a + e.sign * t)) ∈ V →
      (∀ i, 0 < t - S → ENNReal.ofReal (t - S) < beadArea γ (DBead.mk γ q') →
        Dfun γ a e i zm z (R z) n (t - S) = H e i (DBead.mk γ q', t - S)) →
      H e i (DBead.mk γ p, filledIn γ (hZ z) η a e V t) =
        coord i (zm (z, a + e.sign * t)) - coord i (zm (z, a)) +
          (before γ (beadBank γ (e.select i.opp i)) (R z) n).toReal := by
    intro t ht hmem hf
    obtain ⟨-, hfill, hw0, hw⟩ := hv t ⟨ht, hmem⟩
    rw [hmk, hfill, ← hf i hw0 hw]
    unfold Dfun
    rw [← hS, add_sub_cancel]
  have hcoord : ∀ w : ℝ, coord i (H e .left (DBead.mk γ p, w), H e .right (DBead.mk γ p, w)) =
      H e i (DBead.mk γ p, w) := fun w => by cases i <;> rfl
  rw [hcoord, hcoord, key q.1 hq1 hm1 f1, key q.2 hq2 hm2 f2]
  have hinc := MoT.Pf.S19_N5a.increment_add hg (s := a) (t := a + e.sign * q.1) (u := a + e.sign * q.2)
    (Or.inl (Or.inr ⟨0, rfl⟩)) (Or.inr ⟨0, rfl⟩) (Or.inr ⟨1, rfl⟩) i
  rw [← e1 i, ← e2 i] at hinc
  linarith

end MoT.Pf.S19_N5
