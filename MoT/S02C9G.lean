import MoT.S02C9B
import MoT.S02C9F
import MoT.S32L5A
import MoT.S02C9A

/-!
# 2.C9, part G: the sums over the gaps as integrals of the point measure of the marks

`fullSum F δ s w = ∑ (w b - w (a + δ))` over the gaps `(a,b)` with `b ≤ s`, longer than `δ`. For `s = T_v` it is the integral of
`agef b v δ (u,q) = 1{u ≤ v} 1{δ < ζ} (J - e(δ))` against the point measure of (label, mark).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0 MoT.Pf.S02_B6b
open scoped NNReal ENNReal

namespace MoT.S02C9

lemma abs_cr_le (b : Bool) (z : ℝ × ℝ) : |cr b z| ≤ ‖z‖ := by
  cases b
  · exact norm_snd_le z
  · exact norm_fst_le z

lemma enorm_cr_le (b : Bool) (z : ℝ × ℝ) : ‖cr b z‖ₑ ≤ ‖z‖ₑ := by
  rw [enorm_le_enorm_iff]; exact abs_cr_le b z
where
  enorm_le_enorm_iff {b : Bool} {z : ℝ × ℝ} : ‖cr b z‖ₑ ≤ ‖z‖ₑ ↔ ‖cr b z‖ ≤ ‖z‖ := enorm_le_iff_norm_le

/-- The increment from age `δ` to the end, for labels up to `v` and lifetimes longer than `δ`. -/
def agef (b : Bool) (v δ : ℝ≥0) (x : ℝ≥0 × Mk) : ℝ :=
  (Iic v ×ˢ {q : Mk | δ < q.2}).indicator (fun x => cr b (endp x.2) - cr b (x.2.1 δ)) x

/-- Lifetimes longer than `δ`. -/
lemma measurableSet_long (δ : ℝ≥0) : MeasurableSet {q : Mk | δ < q.2} := measurableSet_lt measurable_const measurable_snd

lemma measurable_age (b : Bool) (δ : ℝ≥0) : Measurable fun q : Mk => cr b (endp q) - cr b (q.1 δ) :=
  ((cr b).continuous.comp continuous_endp).measurable.sub
    ((cr b).continuous.comp (show Continuous fun q : Mk => q.1 δ by fun_prop)).measurable

lemma measurable_agef (b : Bool) (v δ : ℝ≥0) : Measurable (agef b v δ) :=
  ((measurable_age b δ).comp measurable_snd).indicator (measurableSet_Iic.prod (measurableSet_long δ))

/-- The sum over the gaps before `s`, not stopped. -/
def fullSum (F : Set ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) (s : ℝ≥0) (w : ℝ≥0 → ℝ) : ℝ :=
  ∑ g ∈ gapsTo F hδ s, (w g.2 - w (g.1 + δ))

lemma gapSum_eq_fullSum {F : Set ℝ≥0} {δ : ℝ≥0} (hδ : 0 < δ) {s : ℝ≥0} (w : ℝ≥0 → ℝ) {m : ℕ} (hm : s ≤ m) :
    gapSum F hδ s w m = fullSum F hδ s w := by
  refine Finset.sum_congr rfl fun g hg => ?_
  obtain ⟨-, h2, h3⟩ := (mem_gapsTo hδ s g).1 hg
  rw [min_eq_left (h2.trans hm), min_eq_left (h3.le.trans (h2.trans hm))]

/-! ## The mark of a label -/

section marks

variable {z : ℝ≥0 → ℝ × ℝ} {l : ℝ≥0 → ℝ≥0} {F : Set ℝ≥0}

lemma mark_apply (hz : Continuous z) (u t : ℝ≥0) :
    (gapMark l z u).1 t = z (invL l u + min t (invR l u - invL l u)) - z (invL l u) := by
  have h : Continuous (piece z (invL l u) (invR l u)) := by unfold piece; fun_prop
  simp only [gapMark, toC, dite_eq_left h]
  rfl

lemma mark_zero (hz : Continuous z) (u : ℝ≥0) : (gapMark l z u).1 0 = 0 := by
  rw [mark_apply hz]; simp

lemma mark_endp (hz : Continuous z) (h : IsClock F l) (u : ℝ≥0) : endp (gapMark l z u) = sampledJump l z u := by
  rw [endp, mark_apply hz]
  simp only [gapMark, min_self, sampledJump, add_tsub_cancel_of_le (invL_le_invR h u)]

/-- Values between the two ends of the gap are values of the mark. -/
lemma mark_value (hz : Continuous z) {u t : ℝ≥0} (h1 : invL l u ≤ t) (h2 : t ≤ invR l u) :
    z t - z (invL l u) = (gapMark l z u).1 (t - invL l u) := by
  rw [mark_apply hz, min_eq_left (tsub_le_tsub_right h2 _), add_tsub_cancel_of_le h1]

lemma sum_labels (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) {δ : ℝ≥0} (hδ : 0 < δ) (v : ℝ≥0) :
    ∃ K : Finset ℝ≥0, (∀ u, u ∈ K ↔ u ∈ gapLabels l ∧ u ≤ v ∧ δ < invR l u - invL l u) ∧
      ∀ f : ℝ≥0 × ℝ≥0 → ℝ, ∑ g ∈ gapsTo F hδ (invR l v), f g = ∑ u ∈ K, f (invL l u, invR l u) := by
  classical
  have key : ∀ g ∈ gapsTo F hδ (invR l v), l g.2 ∈ gapLabels l ∧ g.1 = invL l (l g.2) ∧ g.2 = invR l (l g.2) := fun g hg =>
    (S32L5.gap_iff h h0 g.1 g.2).1 ((mem_gapsTo hδ _ g).1 hg).1
  refine ⟨(gapsTo F hδ (invR l v)).image fun g => l g.2, fun u => ⟨fun hu => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩, fun f => ?_⟩
  · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨k1, k2, k3⟩ := key g hg
    obtain ⟨-, b1, b2⟩ := (mem_gapsTo hδ _ g).1 hg
    refine ⟨k1, (h.mono b1).trans (l_invR h v).le, ?_⟩
    rw [← k2, ← k3]
    exact lt_tsub_iff_left.2 b2
  · refine Finset.mem_image.2 ⟨(invL l u, invR l u), (mem_gapsTo hδ _ _).2 ⟨S32L5.gap_of_label h h0 h1, ?_, ?_⟩, l_invR h u⟩
    · exact (strictMono_invR h).monotone h2
    · exact lt_tsub_iff_left.1 h3
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun g hg => ?_
      obtain ⟨-, k2, k3⟩ := key g hg
      rw [← k2, ← k3]
    · intro g hg g' hg' e
      obtain ⟨-, k2, k3⟩ := key g hg
      obtain ⟨-, k2', k3'⟩ := key g' hg'
      dsimp only at e
      exact Prod.ext (by rw [k2, k2', e]) (by rw [k3, k3', e])

variable (z) in
/-- The point measure of (label, mark). -/
def pts (l : ℝ≥0 → ℝ≥0) : Measure (ℝ≥0 × Mk) := markMeasure (gapLabels l) (gapMark l z)

/-- **The sum over the gaps is an integral over the points.** -/
theorem fullSum_eq (hz : Continuous z) (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) {δ : ℝ≥0} (hδ : 0 < δ) (v : ℝ≥0) (b : Bool) :
    Integrable (agef b v δ) (pts z l) ∧
      ∫ x, agef b v δ x ∂pts z l = fullSum F hδ (invR l v) (fun t => cr b (z t)) := by
  obtain ⟨K, hK, hsum⟩ := sum_labels h h0 hδ v
  obtain ⟨h1, h2⟩ := integral_mark (S32L5.countable_labels h) (m := gapMark l z) (measurable_agef b v δ) (K := K)
    (fun u hu => ((hK u).1 hu).1) (fun u hu huK => indicator_of_notMem (fun hx => huK ((hK u).2 ⟨hu, hx.1, hx.2⟩)) _)
  refine ⟨h1, h2.trans ?_⟩
  rw [fullSum, hsum fun g => cr b (z g.2) - cr b (z (g.1 + δ))]
  refine Finset.sum_congr rfl fun u hu => ?_
  obtain ⟨-, k2, k3⟩ := (hK u).1 hu
  have hx : (u, gapMark l z u) ∈ Iic v ×ˢ {q : Mk | δ < q.2} := ⟨k2, k3⟩
  rw [agef, indicator_of_mem hx]
  dsimp only
  rw [mark_endp hz h, mark_apply hz, min_eq_left k3.le, sampledJump, ← map_sub, ← map_sub]
  congr 1; abel

/-- The bound for the stopped sums, for all stopping levels at once. -/
theorem gapSum_le (hz : Continuous z) (h : IsClock F l) (h0 : (0 : ℝ≥0) ∈ F) {δ : ℝ≥0} (hδ : 0 < δ) (v : ℝ≥0) (b : Bool) (m : ℕ) :
    ‖gapSum F hδ (invR l v) (fun t => cr b (z t)) m‖ₑ ≤
      ∫⁻ x, (Iic v ×ˢ {q : Mk | δ < q.2}).indicator (fun x => 2 * supN x.2) x ∂pts z l := by
  classical
  obtain ⟨K, hK, hsum⟩ := sum_labels h h0 hδ v
  have hm : Measurable ((Iic v ×ˢ {q : Mk | δ < q.2}).indicator fun x : ℝ≥0 × Mk => 2 * supN x.2) :=
    ((measurable_supN.comp measurable_snd).const_mul 2).indicator (measurableSet_Iic.prod (measurableSet_long δ))
  rw [pts, S32L5.lintegral_markMeasure _ _ hm, gapSum, hsum fun g => cr b (z (min g.2 m)) - cr b (z (min (g.1 + δ) m))]
  refine (enorm_sum_le _ _).trans ?_
  set G : ℝ≥0 → ℝ≥0∞ := fun u => (Iic v ×ˢ {q : Mk | δ < q.2}).indicator (fun x : ℝ≥0 × Mk => 2 * supN x.2) (u, gapMark l z u) with hG
  refine (Finset.sum_le_sum (g := G) fun u hu => ?_).trans
    (((Finset.sum_subtype_of_mem G fun u hu => ((hK u).1 hu).1).symm).trans_le (ENNReal.sum_le_tsum (K.subtype (· ∈ gapLabels l))))
  · obtain ⟨k1, k2, k3⟩ := (hK u).1 hu
    have hx : (u, gapMark l z u) ∈ Iic v ×ˢ {q : Mk | δ < q.2} := ⟨k2, k3⟩
    rw [hG]; dsimp only; rw [indicator_of_mem hx]
    have hab : invL l u + δ < invR l u := lt_tsub_iff_left.1 k3
    rw [← map_sub]
    refine (enorm_cr_le b _).trans ?_
    rcases le_total (m : ℝ≥0) (invL l u) with hma | hma
    · rw [min_eq_right (hma.trans k1.le), min_eq_right (hma.trans le_self_add), sub_self, enorm_zero]
      exact zero_le
    · have e : z (min (invR l u) m) - z (min (invL l u + δ) m) =
          (gapMark l z u).1 (min (invR l u) m - invL l u) - (gapMark l z u).1 (min (invL l u + δ) m - invL l u) := by
        rw [← mark_value hz (le_min k1.le hma) (min_le_left _ _),
          ← mark_value hz (le_min le_self_add hma) ((min_le_left _ _).trans hab.le)]
        abel
      rw [e, two_mul]
      exact enorm_sub_le.trans (add_le_add (le_supN _ _) (le_supN _ _))

end marks

/-- A property which all marks have almost surely holds almost everywhere for the intensity. -/
theorem ae_of_marks {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace.CountablyGenerated S] {P : Measure Ω}
    {J : Ω → Set ℝ≥0} {m : Ω → ℝ≥0 → S} {n : Measure S} [SigmaFinite n]
    (h : IsPoisson (fun ω => markMeasure (J ω) (m ω)) (leb.prod n) P) {B : Set S} (hB : MeasurableSet B)
    (hm : ∀ᵐ ω ∂P, ∀ u ∈ J ω, m ω u ∈ B) : ∀ᵐ q ∂n, q ∈ B := by
  have hR : MeasurableSet (Ioc (0 : ℝ≥0) 1 ×ˢ Bᶜ) := measurableSet_Ioc.prod hB.compl
  have h1 := Pf.S27_F1.mean_lintegral h (MoT.POIA.aemeasurable h) (f := (Ioc (0 : ℝ≥0) 1 ×ˢ Bᶜ).indicator 1) (measurable_one.indicator hR)
  have h2 : ∫⁻ ω, ∫⁻ x, (Ioc (0 : ℝ≥0) 1 ×ˢ Bᶜ).indicator 1 x ∂markMeasure (J ω) (m ω) ∂P = 0 := by
    rw [lintegral_congr_ae (g := 0) ?_, lintegral_zero_fun]
    filter_upwards [hm] with ω hω
    rw [S32L5.lintegral_markMeasure _ _ (measurable_one.indicator hR)]
    refine ENNReal.tsum_eq_zero.2 fun u => indicator_of_notMem (fun hx => hx.2 (hω u u.2)) _
  rw [h2, lintegral_indicator_one hR, Measure.prod_prod, Pf.S27_F1.leb_Ioc] at h1
  rw [ae_iff]
  change n Bᶜ = 0
  simpa using h1.symm

end MoT.S02C9
