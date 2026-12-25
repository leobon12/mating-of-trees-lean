import MoT.Num.N23_4_Map
import MoT.Pf.S20_N20_3e

/-! # 23.4 (d): two consecutive equal steps have images in one direction

With `F x = ξ'(T_x)`, `T_x` the first visit of `x` by `ξ`: re-rooting at `T_a` replaces `F x` by `F (a+x) - F a`, and the
dilation by `2` replaces `F (2x)` by `2 F x`. So `E‖F 2b‖ = 2 E‖F b‖ = E‖F b‖ + E‖F 2b - F b‖`, and the triangle
inequality is an equality almost surely. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical Pointwise
open IGBlueprint

namespace MoT.N23.PlaneMap

open MoT.N23

lemma bddBelow_fibre {c : Contour} (ha : c.atArea) (x : ℂ) : BddBelow {t | c.η t = x} := by
  have h : ∀ᶠ t in cocompact ℝ, c.η t ∈ ({x} : Set ℂ)ᶜ :=
    (tendsto_cocompact ha).eventually (isCompact_singleton.compl_mem_cocompact)
  rw [cocompact_eq_atBot_atTop, eventually_sup, eventually_atBot] at h
  obtain ⟨a, ha'⟩ := h.1
  exact ⟨a, fun t ht => le_of_lt (lt_of_not_ge fun hta => ha' t hta ht)⟩

lemma hit_reroot {c : Contour} (ha : c.atArea) (a x : ℂ) :
    hit (Sfc.reroot c (hit c a)) x = hit c (a + x) - hit c a := by
  set T := hit c a with hT
  have hTa : c.η T = a := hit_spec ha a
  set U : Set ℝ := {t | c.η t = a + x} with hU
  have ne : U.Nonempty := ha.2.1 _
  have e : {s | (Sfc.reroot c T).η s = x} = OrderIso.addRight (-T) '' U := by
    ext s
    simp only [Sfc.reroot, mem_ofPred_eq, mem_image, OrderIso.addRight_apply, hTa, hU]
    constructor
    · intro h
      exact ⟨T + s, by rw [← h]; ring, by ring⟩
    · rintro ⟨t, ht, rfl⟩
      rw [show T + (t + -T) = t by ring, ht]
      ring
  have := (OrderIso.addRight (-T)).map_csInf' ne (bddBelow_fibre ha (a + x))
  unfold hit at *
  rw [e, ← this, OrderIso.addRight_apply, sub_eq_add_neg]

lemma hit_scale (c : Contour) (x : ℂ) : hit (scale 2 c) (2 * x) = 4 * hit c x := by
  have e : {t | (scale 2 c).η t = 2 * x} = (4 : ℝ) • {s | c.η s = x} := by
    ext t
    rw [mem_smul_set]
    simp only [scale, mem_ofPred_eq, Complex.ofReal_ofNat, smul_eq_mul]
    constructor
    · intro h
      refine ⟨t / 4, ?_, by ring⟩
      have h' := mul_left_cancel₀ (two_ne_zero' ℂ) h
      norm_num at h'
      exact h'
    · rintro ⟨s, hs, rfl⟩
      rw [show (4 : ℝ) * s / 2 ^ 2 = s by ring, hs]
  unfold hit
  rw [e, Real.sInf_smul_of_nonneg (by norm_num), smul_eq_mul]

variable {γ : ℝ} {A : Contour → ℝ → ℝ × ℝ} {Q : Measure (Contour × Contour)}

/-- The value of a curve at a time, set to zero if the curve is not continuous. -/
def ev (t : ℝ) (c : Contour) : ℂ := if Continuous c.η then c.η t else 0

lemma measurable_ev : Measurable (Function.uncurry ev) := by
  have cm : MeasurableSet {c : Contour | Continuous c.η} := by
    have h : Measurable fun c : Contour => decide (Continuous c.η) :=
      measurable_snd.comp (comap_measurable _)
    have := h (measurableSet_singleton true)
    simpa [preimage, decide_eq_true_eq] using this
  refine (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (u := ev) (fun c => ?_)
    (fun t => ?_)).measurable
  · by_cases h : Continuous c.η
    · have e : (fun t => ev t c) = c.η := funext fun t => by unfold ev; rw [if_pos h]
      rw [e]
      exact h
    · have e : (fun t => ev t c) = fun _ => (0 : ℂ) := funext fun t => by unfold ev; rw [if_neg h]
      rw [e]
      exact continuous_const
  · exact Measurable.stronglyMeasurable
      (Measurable.ite cm (MoT.Pf.S20_N20_3.measurable_value t) measurable_const)

lemma aemeas_hit (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) (x : ℂ) :
    AEMeasurable (fun p : Contour × Contour => hit p.1 x) Q := by
  have good := MoT.Sfc.curveLaw_good hγ
  have h := MoT.Pf.S20_N20_3.aemeas_through (μ := Sfc.curveLaw γ) (good.mono fun c h => h.1) x
  rw [← (marginals hγ hQ).1] at h
  exact h.comp_measurable measurable_fst

/-- `p ↦ ξ'(T_x)` is a measurable function up to a null set. -/
lemma aemeas_image (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) (x : ℂ) :
    AEMeasurable (fun p : Contour × Contour => p.2.η (hit p.1 x)) Q := by
  have good := MoT.Sfc.curveLaw_good hγ
  have h1 : AEMeasurable (fun p : Contour × Contour => ev (hit p.1 x) p.2) Q :=
    measurable_ev.comp_aemeasurable ((aemeas_hit hγ hQ x).prodMk measurable_snd.aemeasurable)
  refine h1.congr ?_
  filter_upwards [ae_snd hγ hQ good] with p hp
  simp only [ev, if_pos hp.1.1.1]

/-- Re-rooting a continuous curve at a random time is a measurable operation, up to a null set. -/
lemma aemeas_reroot (T : Contour × Contour → ℝ) (hT : AEMeasurable T Q) (pr : Contour × Contour → Contour)
    (hpr : Measurable pr) (hc : ∀ᵐ p ∂Q, Continuous (pr p).η) :
    AEMeasurable (fun p => Sfc.reroot (pr p) (T p)) Q := by
  set T' := hT.mk T with hT'
  set g : Contour × Contour → Contour := fun p => ⟨fun s => ev (T' p + s) (pr p) - ev (T' p) (pr p)⟩ with hg
  have co : ∀ p, Continuous (g p).η := by
    intro p
    by_cases h : Continuous (pr p).η
    · have e : (g p).η = fun s => (pr p).η (T' p + s) - (pr p).η (T' p) := funext fun s => by
        simp only [hg, ev, if_pos h]
      rw [e]
      exact (h.comp (continuous_const.add continuous_id)).sub continuous_const
    · have e : (g p).η = fun _ => 0 := funext fun s => by
        simp only [hg, ev, if_neg h, sub_self]
      rw [e]
      exact continuous_const
  have gm : Measurable g := by
    refine measurable_comap_iff.2 (Measurable.prodMk (measurable_pi_iff.2 fun s => ?_) ?_)
    · exact (measurable_ev.comp ((hT.measurable_mk.add_const s).prodMk hpr)).sub
        (measurable_ev.comp (hT.measurable_mk.prodMk hpr))
    · have e : (fun p => decide (Continuous (g p).η)) = fun _ => true := funext fun p => decide_eq_true (co p)
      change Measurable fun p => decide (Continuous (g p).η)
      rw [e]
      exact measurable_const
  refine ⟨g, gm, ?_⟩
  filter_upwards [hT.ae_eq_mk, hc] with p h1 h2
  simp only [hg, Sfc.reroot, ev, if_pos h2, hT', ← h1]

/-- The statement of the root, from the parts of it which are used. -/
theorem ray (hγ : γ ∈ Ioo 0 2) (hQ : IsResample γ A Q) (hI : PairInvariant Q)
    (hD : ∀ b : ℂ, ∫⁻ p, ‖p.2.η (hit p.1 b)‖ₑ ∂Q < ⊤) (a b : ℂ) :
    ∀ᵐ p ∂Q, SameRay ℝ (p.2.η (hit p.1 (a + b)) - p.2.η (hit p.1 a))
      (p.2.η (hit p.1 (a + 2 * b)) - p.2.η (hit p.1 (a + b))) := by
  have := hQ.prob
  set F : ℂ → Contour × Contour → ℂ := fun x p => p.2.η (hit p.1 x) with hF
  have Fm : ∀ x, AEMeasurable (F x) Q := fun x => aemeas_image hγ hQ x
  have good := MoT.Sfc.curveLaw_good hγ
  have G : ∀ᵐ p ∂Q, (p.1.atArea ∧ p.1.centered) ∧ (p.2.atArea ∧ p.2.centered) :=
    (ae_fst hγ hQ good).and (ae_snd hγ hQ good)
  set R : ℂ → Contour × Contour → Contour × Contour :=
    fun a p => (Sfc.reroot p.1 (hit p.1 a), Sfc.reroot p.2 (hit p.1 a)) with hR
  have Rmap : ∀ a, Q.map (R a) = Q := fun a => hI.root a
  have cont1 : ∀ᵐ p ∂Q, Continuous p.1.η := G.mono fun p h => h.1.1.1.1
  have cont2 : ∀ᵐ p ∂Q, Continuous p.2.η := G.mono fun p h => h.2.1.1.1
  have Rm : ∀ a, AEMeasurable (R a) Q := fun a =>
    (aemeas_reroot _ (aemeas_hit hγ hQ a) _ measurable_fst cont1).prodMk
      (aemeas_reroot _ (aemeas_hit hγ hQ a) _ measurable_snd cont2)
  have Rval : ∀ a x : ℂ, ∀ᵐ p ∂Q, F x (R a p) = F (a + x) p - F a p := by
    intro a x
    filter_upwards [G] with p hp
    simp only [hF, hR, hit_reroot hp.1.1]
    simp only [Sfc.reroot]
    rw [add_sub_cancel]
  set S : Contour × Contour → Contour × Contour := fun p => (scale 2 p.1, scale 2 p.2) with hS
  have Smap : Q.map S = Q := hI.dilation 2 two_pos
  have scm : Measurable (scale 2) := by
    refine measurable_comap_iff.2 (Measurable.prodMk (measurable_pi_iff.2 fun t => ?_) ?_)
    · exact measurable_const.mul (MoT.Pf.S20_N20_3.measurable_value _)
    · have e : (fun c : Contour => decide (Continuous (scale 2 c).η)) = fun c => decide (Continuous c.η) := by
        funext c
        refine decide_eq_decide.2 ⟨fun h => ?_, fun h => ?_⟩
        · have h2 : c.η = fun t => (2 : ℂ)⁻¹ * (scale 2 c).η (4 * t) := by
            funext t
            have e4 : 4 * t / (2 : ℝ) ^ 2 = t := by ring
            simp only [scale, e4, Complex.ofReal_ofNat]
            rw [inv_mul_cancel_left₀ two_ne_zero]
          rw [h2]
          exact continuous_const.mul (h.comp (continuous_const.mul continuous_id))
        · exact continuous_const.mul (h.comp (continuous_id.div_const _))
      change Measurable fun c : Contour => decide (Continuous (scale 2 c).η)
      rw [e]
      exact measurable_snd.comp (comap_measurable _)
  have Sm : AEMeasurable S Q := ((scm.comp measurable_fst).prodMk (scm.comp measurable_snd)).aemeasurable
  have Sval : ∀ x p, F (2 * x) (S p) = 2 * F x p := by
    intro x p
    simp only [hF, hS, hit_scale]
    simp only [scale, Complex.ofReal_ofNat]
    rw [show (4 : ℝ) * hit p.1 x / 2 ^ 2 = hit p.1 x by ring]
  have push : ∀ (T : Contour × Contour → Contour × Contour), AEMeasurable T Q → Q.map T = Q → ∀ x : ℂ,
      ∫⁻ p, ‖F x p‖ₑ ∂Q = ∫⁻ p, ‖F x (T p)‖ₑ ∂Q := by
    intro T Tm Tmap x
    conv_lhs => rw [← Tmap]
    exact lintegral_map' (by rw [Tmap]; exact (Fm x).enorm) Tm
  have base : ∀ᵐ p ∂Q, SameRay ℝ (F b p) (F (2 * b) p - F b p) := by
    have i2 : ∫⁻ p, ‖F (2 * b) p‖ₑ ∂Q = 2 * ∫⁻ p, ‖F b p‖ₑ ∂Q := by
      rw [push S Sm Smap, ← lintegral_const_mul' _ _ (by norm_num)]
      refine lintegral_congr fun p => ?_
      rw [Sval, enorm_mul]
      congr 1
      rw [← ofReal_norm_eq_enorm]
      norm_num
    have id : ∫⁻ p, ‖F (2 * b) p - F b p‖ₑ ∂Q = ∫⁻ p, ‖F b p‖ₑ ∂Q := by
      rw [push (R b) (Rm b) (Rmap b) b]
      refine lintegral_congr_ae ?_
      filter_upwards [Rval b b] with p hp
      rw [hp, two_mul]
    have le : ∀ᵐ p ∂Q, ‖F (2 * b) p‖ₑ ≤ ‖F b p‖ₑ + ‖F (2 * b) p - F b p‖ₑ := by
      refine Eventually.of_forall fun p => ?_
      have := enorm_add_le (F b p) (F (2 * b) p - F b p)
      rwa [add_sub_cancel] at this
    have fin : ∫⁻ p, ‖F (2 * b) p‖ₑ ∂Q ≠ ⊤ := by
      rw [i2]
      exact ENNReal.mul_ne_top (by norm_num) (hD b).ne
    have eq : (fun p => ‖F (2 * b) p‖ₑ) =ᵐ[Q] fun p => ‖F b p‖ₑ + ‖F (2 * b) p - F b p‖ₑ := by
      refine ae_eq_of_ae_le_of_lintegral_le le fin ((Fm b).enorm.add ((Fm _).sub (Fm b)).enorm) ?_
      rw [lintegral_add_left' (Fm b).enorm, id, i2, two_mul]
    filter_upwards [eq] with p hp
    rw [sameRay_iff_norm_add, add_sub_cancel]
    simp only [← ofReal_norm_eq_enorm] at hp
    rw [← ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)] at hp
    exact (ENNReal.ofReal_eq_ofReal_iff (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).1 hp
  have moved : ∀ᵐ p ∂Q, SameRay ℝ (F b (R a p)) (F (2 * b) (R a p) - F b (R a p)) :=
    ae_of_ae_map (p := fun q => SameRay ℝ (F b q) (F (2 * b) q - F b q)) (Rm a) (by rw [Rmap]; exact base)
  filter_upwards [moved, Rval a b, Rval a (2 * b)] with p hp h1 h2
  rw [h1, h2, sub_sub_sub_cancel_right] at hp
  exact hp

end MoT.N23.PlaneMap

namespace MoT.N23

variable (γ : ℝ) (hγ : γ ∈ Ioo 0 2)

include hγ

variable (A : Contour → ℝ → ℝ × ℝ) (hAm : Measurable A) (hAc : ∀ c, Continuous (A c))
  (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
    Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x))

include hAm hAc hA

/-- (d) Two consecutive equal steps have images in one direction: equality in the triangle inequality. -/
theorem n23_4_ray (Q : Measure (Contour × Contour)) (hQ : IsResample γ A Q) (hI : PairInvariant Q)
    (hD : ∀ b : ℂ, ∫⁻ p, ‖p.2.η (hit p.1 b)‖ₑ ∂Q < ⊤) (a b : ℂ) :
    ∀ᵐ p ∂Q, SameRay ℝ (p.2.η (hit p.1 (a + b)) - p.2.η (hit p.1 a))
      (p.2.η (hit p.1 (a + 2 * b)) - p.2.η (hit p.1 (a + b))) :=
  PlaneMap.ray hγ hQ hI hD a b

end MoT.N23
