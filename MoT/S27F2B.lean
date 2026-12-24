import MoT.Sec27b
import MoT.Pf.S27_F1

/-!
# 27.F2, part B: tools for the marked jumps of the stable process

Sums over the jumps are integrals for the point measure, the points after `t` are those of the path after `t`, and the path strictly
before the time has a version which is predictable for the filtration of the marked points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S27F2

open MoT.Lev MoT.Sec27 MoT.Pf.S27_F1

variable {Ω 𝓓 S : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace 𝓓] [MeasurableSpace S] {P : Measure Ω} {p : ℝ}
  {X : ℝ≥0 → Ω → ℝ}

/-- An integral for the point measure is the sum over the points. -/
lemma lintegral_markMeasure (J : Set ℝ≥0) (m : ℝ≥0 → S) {G : ℝ≥0 × S → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q ∂markMeasure J m = ∑' r : J, G (r, m r) := by
  rw [markMeasure, lintegral_sum_measure]
  exact tsum_congr fun r => lintegral_dirac' _ hG

lemma markMeasure_apply (J : Set ℝ≥0) (m : ℝ≥0 → S) {B : Set (ℝ≥0 × S)} (hB : MeasurableSet B) :
    markMeasure J m B = ∑' r : ℝ≥0, J.indicator (fun r => B.indicator 1 (r, m r)) r := by
  rw [markMeasure, Measure.sum_apply _ hB, ← tsum_subtype J fun r => B.indicator (1 : ℝ≥0 × S → ℝ≥0∞) (r, m r)]
  exact tsum_congr fun r => Measure.dirac_apply' _ hB

/-- Jumps of the path after the time `t`. -/
lemma jump_after {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) {u : ℝ≥0} (hu : 0 < u) :
    jump (fun u => x (t + u) - x t) u = jump x (t + u) := by
  have hne : (𝓝[<] u).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hu⟩
  have h1 : Tendsto (fun v : ℝ≥0 => t + v) (𝓝[<] u) (𝓝[<] (t + u)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto u).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with v hv using add_lt_add_right (mem_Iio.1 hv) t⟩
  have h2 := ((hx.tendsto_nhdsLT_leftLim (t + u)).comp h1).sub_const (x t)
  have h3 : Function.leftLim (fun u => x (t + u) - x t) u = Function.leftLim x (t + u) - x t := leftLim_eq_of_tendsto h2
  rw [jump, h3, jump]
  ring

lemma ind_zero {J : Set ℝ≥0} {f : ℝ≥0 → ℝ≥0∞} {r : ℝ≥0} (h : f r = 0) : J.indicator f r = 0 :=
  indicator_apply_eq_zero.2 fun _ => h

/-- The points after the time `t`, read from the marked path after `t`. -/
lemma after_count {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (d : ℝ≥0 → 𝓓) (t : ℝ≥0) {B : Set (ℝ≥0 × ℝ × 𝓓)} (hB : MeasurableSet B)
    (hBt : B ⊆ Ioi t ×ˢ univ) :
    markMeasure (jumps x) (fun r => (jump x r, d r)) B = (markedAfter x d t).2 ((fun q => (t + q.1, q.2)) ⁻¹' B) := by
  have hm : Measurable fun q : ℝ≥0 × ℝ × 𝓓 => (t + q.1, q.2) := by fun_prop
  rw [markedAfter, markMeasure_apply _ _ hB, markMeasure_apply _ _ (hm hB)]
  have hinj : Function.Injective fun u : ℝ≥0 => t + u := add_right_injective t
  rw [← hinj.tsum_eq]
  · refine tsum_congr fun u => ?_
    by_cases hb : (t + u, jump x (t + u), d (t + u)) ∈ B
    · have hu : 0 < u := by
        have h1 : t < t + u := (hBt hb).1
        exact (lt_add_iff_pos_right t).1 h1
      have hiff : t + u ∈ jumps x ↔ u ∈ jumps fun u => x (t + u) - x t := by
        show 0 < jump x (t + u) ↔ 0 < jump (fun u => x (t + u) - x t) u
        rw [jump_after hx t hu]
      have h2 : (u, jump x (t + u), d (t + u)) ∈ (fun q : ℝ≥0 × ℝ × 𝓓 => (t + q.1, q.2)) ⁻¹' B := hb
      by_cases hj : t + u ∈ jumps x
      · rw [indicator_of_mem hj, indicator_of_mem (hiff.1 hj), indicator_of_mem hb, indicator_of_mem h2]
        rfl
      · rw [indicator_of_notMem hj, indicator_of_notMem fun h => hj (hiff.2 h)]
    · have h2 : (u, jump x (t + u), d (t + u)) ∉ (fun q : ℝ≥0 × ℝ × 𝓓 => (t + q.1, q.2)) ⁻¹' B := hb
      exact (ind_zero (indicator_of_notMem hb _)).trans (ind_zero (indicator_of_notMem h2 _)).symm
  · intro r hr
    by_contra hne
    refine hr ?_
    have hb : (r, jump x r, d r) ∉ B := fun h => hne ⟨r - t, add_tsub_cancel_of_le (hBt h).1.le⟩
    exact ind_zero (indicator_of_notMem hb _)

/-- Expectation on an event which is independent of the levels of `f`. -/
lemma setLIntegral_of_indep {f : Ω → ℝ≥0∞} (hf : AEMeasurable f P) (A : Set Ω)
    (h : ∀ E, MeasurableSet E → P (f ⁻¹' E ∩ A) = P A * P (f ⁻¹' E)) : ∫⁻ ω in A, f ω ∂P = P A * ∫⁻ ω, f ω ∂P := by
  have h1 : (P.restrict A).map f = P A • P.map f := by
    refine Measure.ext fun E hE => ?_
    rw [Measure.map_apply_of_aemeasurable hf.restrict hE, Measure.smul_apply, Measure.map_apply_of_aemeasurable hf hE, smul_eq_mul,
      ← h E hE, Measure.restrict_apply₀ ((hf.nullMeasurableSet_preimage hE).mono_ac Measure.restrict_le_self.absolutelyContinuous)]
  have h2 := lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id' hf
  have h3 := lintegral_map' (f := fun x : ℝ≥0∞ => x) aemeasurable_id' (hf.restrict (s := A))
  rw [← h3, h1, lintegral_smul_measure, h2, smul_eq_mul]

/-! ## The intensity -/

variable {K : Kernel ℝ 𝓓} [IsMarkovKernel K]

instance : SigmaFinite (levyUp p ⊗ₘ K) := by
  refine ⟨⟨⟨fun n => spanningSets (levyUp p) n ×ˢ univ, fun _ => trivial, fun n => ?_, ?_⟩⟩⟩
  · rw [Measure.compProd_apply_prod (measurableSet_spanningSets _ n) .univ]
    simpa using measure_spanningSets_lt_top (levyUp p) n
  · rw [← iUnion_prod_const, iUnion_spanningSets, univ_prod_univ]

omit [IsMarkovKernel K] in
lemma intensity_zero [IsMarkovKernel K] : (leb.prod (levyUp p ⊗ₘ K)) (({0} : Set ℝ≥0) ×ˢ univ) = 0 := by
  rw [Measure.prod_prod, show ({0} : Set ℝ≥0) = Iic 0 by ext x; simp, leb_Iic]
  simp

/-! ## The predictable version of the path before the time -/

/-- The path function sees only the points up to the time. -/
lemma Phi_restrict (c : ℝ) (ν : Measure (ℝ≥0 × ℝ)) (t : ℝ≥0) : Phi c p (ν.restrict (Iic t ×ˢ univ)) t = Phi c p ν t := by
  have h : ∀ n, Sn c p (ν.restrict (Iic t ×ˢ univ)) n t = Sn c p ν n t := fun n => by
    rw [Sn, Sn, Measure.restrict_restrict (measurableSet_Iic.prod measurableSet_Ioi), prod_inter_prod, inter_self, inter_univ]
  simp only [Phi, h]

/-- The last dyadic time of level `n` strictly before `t` (zero at `t = 0`). -/
def dy (n : ℕ) (t : ℝ≥0) : ℝ≥0 := ((⌈t * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) / 2 ^ n

lemma tendsto_dy {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (t : ℝ≥0) :
    Tendsto (fun n => x (dy n t)) atTop (𝓝 (Function.leftLim x t)) := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h1 : ∀ n, dy n 0 = 0 := fun n => by simp [dy]
    have h2 : Function.leftLim x 0 = x 0 := leftLim_eq_of_eq_bot _ (by
      rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot]; exact nhdsWithin_empty _)
    simp only [h1, h2]
    exact tendsto_const_nhds
  have h2n : ∀ n : ℕ, (0 : ℝ≥0) < 2 ^ n := fun n => by positivity
  have hpos : ∀ n, 1 ≤ ⌈t * 2 ^ n⌉₊ := fun n => Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (mul_pos (pos_iff_ne_zero.2 ht) (h2n n))).ne'
  have hc : ∀ n, ((⌈t * 2 ^ n⌉₊ - 1 : ℕ) : ℝ≥0) + 1 = ⌈t * 2 ^ n⌉₊ := fun n => by exact_mod_cast Nat.sub_add_cancel (hpos n)
  have hlt : ∀ n, dy n t < t := fun n => by
    rw [dy, div_lt_iff₀ (h2n n)]
    have := Nat.ceil_lt_add_one (zero_le (a := t * 2 ^ n))
    rw [← hc n] at this
    exact lt_of_add_lt_add_right this
  have hge : ∀ n, t - (1 / 2) ^ n ≤ dy n t := fun n => by
    rw [tsub_le_iff_right, dy, one_div, inv_pow, ← one_div, ← add_div, hc n, le_div_iff₀ (h2n n)]
    exact Nat.le_ceil _
  refine (hx.tendsto_nhdsLT_leftLim t).comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hlt⟩)
  have h3 : Tendsto (fun n : ℕ => t - (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (t - 0)) :=
    tendsto_const_nhds.sub (NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num))
  rw [tsub_zero] at h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h3 tendsto_const_nhds hge fun n => (hlt n).le

section Version

lemma measurable_lim {Q : Type*} [MeasurableSpace Q] {g : ℕ → Q → ℝ} (hg : ∀ n, Measurable (g n)) :
    Measurable fun x => limUnder atTop fun n => g n x :=
  (StronglyMeasurable.limUnder fun n => (hg n).stronglyMeasurable).measurable

lemma measurable_of_Ioi' {Q : Type*} [MeasurableSpace Q] {g : Q → ℝ≥0} (hg : ∀ i, MeasurableSet (g ⁻¹' Ioi i)) : Measurable g :=
  measurable_of_Ioi hg

variable {𝓕 : Filtration ℝ≥0 mΩ} {Y : ℝ≥0 → Ω → ℝ}

lemma measurable_dy (hY : ∀ t, Measurable[𝓕 t] (Y t)) (n : ℕ) :
    Measurable[𝓕.predictable] fun x : ℝ≥0 × Ω => Y (dy n x.1) x.2 := by
  intro E hE
  have h1 : (fun x : ℝ≥0 × Ω => Y (dy n x.1) x.2) ⁻¹' E =
      ⋃ k : ℕ, {t : ℝ≥0 | ⌈t * 2 ^ n⌉₊ = k} ×ˢ (Y (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) ⁻¹' E) := by
    ext ⟨t, ω⟩
    simp only [mem_preimage, mem_iUnion, mem_prod, mem_ofPred_eq, dy]
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨k, h, h'⟩ => by rw [h]; exact h'⟩
  rw [h1]
  refine @MeasurableSet.iUnion _ _ 𝓕.predictable _ _ fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h2 : {t : ℝ≥0 | ⌈t * 2 ^ n⌉₊ = 0} = {⊥} := by
      ext t
      simp [Nat.ceil_eq_zero]
    have h3 : (((0 - 1 : ℕ) : ℝ≥0) / 2 ^ n) = ⊥ := by simp
    rw [h2, h3]
    exact measurableSet_predictable_singleton_bot_prod (hY ⊥ hE)
  · have h2 : {t : ℝ≥0 | ⌈t * 2 ^ n⌉₊ = k} = Ioc (((k - 1 : ℕ) : ℝ≥0) / 2 ^ n) ((k : ℝ≥0) / 2 ^ n) := by
      ext t
      have h2n : (0 : ℝ≥0) < 2 ^ n := by positivity
      rw [mem_ofPred_eq, Nat.ceil_eq_iff hk.ne', mem_Ioc, div_lt_iff₀ h2n, le_div_iff₀ h2n]
    rw [h2]
    exact measurableSet_predictable_Ioc_prod _ _ (hY _ hE)

/-- The version of the path before the time. -/
def before (Y : ℝ≥0 → Ω → ℝ) (x : ℝ≥0 × Ω) : ℝ≥0 → ℝ := fun s =>
  if s < x.1 then Y s x.2 else limUnder atTop fun n => Y (dy n x.1) x.2

omit mΩ in
lemma before_eq {x : ℝ≥0 → ℝ} {ω : Ω} (hx : IsCadlag x) (h : x = fun t => Y t ω) (t : ℝ≥0) : before Y (t, ω) = stopBefore x t := by
  subst h
  funext s
  simp only [before, stopBefore]
  rw [(tendsto_dy hx t).limUnder_eq]

lemma measurable_before (hY : ∀ t, Measurable[𝓕 t] (Y t)) : Measurable[𝓕.predictable] (before Y) := by
  refine @measurable_pi_iff _ _ _ 𝓕.predictable _ _ |>.2 fun s => ?_
  have hL : Measurable[𝓕.predictable] fun x : ℝ≥0 × Ω => limUnder atTop fun n => Y (dy n x.1) x.2 :=
    @measurable_lim _ 𝓕.predictable _ fun n => measurable_dy hY n
  intro E hE
  have h1 : (fun x : ℝ≥0 × Ω => before Y x s) ⁻¹' E = (Ioi s ×ˢ (Y s ⁻¹' E)) ∪
      ((Ioi s ×ˢ univ)ᶜ ∩ (fun x : ℝ≥0 × Ω => limUnder atTop fun n => Y (dy n x.1) x.2) ⁻¹' E) := by
    ext ⟨t, ω⟩
    by_cases h : s < t <;> simp [before, h]
  rw [h1]
  exact @MeasurableSet.union _ 𝓕.predictable _ _ (measurableSet_predictable_Ioi_prod (hY s hE))
    (@MeasurableSet.inter _ 𝓕.predictable _ _ (@MeasurableSet.compl _ _ 𝓕.predictable
      (measurableSet_predictable_Ioi_prod (@MeasurableSet.univ _ (𝓕 s)))) (hL hE))

lemma measurable_time (𝓕 : Filtration ℝ≥0 mΩ) : Measurable[𝓕.predictable] fun x : ℝ≥0 × Ω => x.1 := by
  refine @measurable_of_Ioi' _ 𝓕.predictable _ fun i => ?_
  rw [show (fun x : ℝ≥0 × Ω => x.1) ⁻¹' Ioi i = Ioi i ×ˢ univ by ext x; simp]
  exact measurableSet_predictable_Ioi_prod (@MeasurableSet.univ _ (𝓕 i))

end Version

end MoT.S27F2
