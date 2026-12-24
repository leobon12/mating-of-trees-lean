import MoT.S02CLH
import MoT.S02CLG

/-!
# 2.coneLim, part I: the law of the runs from the vertex

`exists_start`: a probability law on runs which start at the vertex, live, and are distributed as `nuS θ (ag n)` from age `ag n` on, for all `n`.
It is the inverse limit of the laws `nuS θ (ag n)`; the start at the vertex comes from the maximal inequality.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.S24N5A MoT.S02C10B MoT.Sec2C8b MoT.Pf.S02_C2i MoT.Pf.S02_C8bc

variable {θ : ℝ}

/-- A property of the runs from age `s` which holds for the dead mark. -/
lemma ae_nuS (s : ℝ≥0) {p : Run → Prop} (hp : MeasurableSet {q | p q}) (h : ∀ᵐ q ∂freeM θ s, p q) (h0 : p dead) :
    ∀ᵐ q ∂nuS θ s, p q := by
  refine Measure.ae_smul_measure ?_ _
  rw [ae_add_measure_iff]
  refine ⟨ae_restrict_of_ae h, Measure.ae_smul_measure ?_ _⟩
  rw [ae_dirac_iff hp]
  exact h0

lemma nuS_apply (s : ℝ≥0) {B : Set Run} (hB : MeasurableSet B) (h0 : dead ∉ B) :
    nuS θ s B = (mass θ)⁻¹ * freeM θ s (B ∩ good θ II) := by
  rw [← lintegral_indicator_one hB, lint_nuS θ s (measurable_one.indicator hB) (indicator_of_notMem h0 _), lintegral_indicator_one hB,
    Measure.restrict_apply hB]

/-- Runs from inside start inside. -/
lemma nuS_inside (hθ : θ ∈ Ioo 0 π) (s : ℝ≥0) : ∀ᵐ q ∂nuS θ s, 0 < q.2 → q.1 0 ∈ Lev.sector θ := by
  have m : MeasurableSet {q : Run | 0 < q.2 → q.1 0 ∈ Lev.sector θ} := by
    have e : {q : Run | 0 < q.2 → q.1 0 ∈ Lev.sector θ} = {q : Run | 0 < q.2}ᶜ ∪ {q : Run | q.1 0 ∈ Lev.sector θ} := by
      ext q; exact imp_iff_not_or
    rw [e]
    exact (measurableSet_long 0).compl.union (((measurable_evalC 0).comp measurable_fst) (isOpen_sec hθ).measurableSet)
  refine ae_nuS s m (ae_free hθ s m fun y hy w hw h0 => ?_) fun h => absurd h (lt_irrefl _)
  have h1 := (alive_iff 0 y w).1 ((lt_exitAge_iff hθ hw 0).1 h0) 0 le_rfl
  have h2 := congrArg (fun x : PathC => x 0) (window_run h0)
  simp only [window_apply, min_self] at h2
  rw [h2, stp_eval 0 y w le_rfl]
  exact h1

/-! ## The dead mark disappears -/

lemma tendsto_tail (hθ : θ ∈ Ioo 0 π) {r : ℝ} (hr : 0 < r) : Tendsto (fun n => tail θ (ag n) r) atTop (𝓝 1) := by
  let κ : Measure ℝ := volume.withDensity fun u => ENNReal.ofReal (Sk24.lifeDens (π / θ) r u)
  have e : ∀ s : ℝ≥0, tail θ s r = κ (Ioi (s : ℝ)) := fun s => (withDensity_apply _ measurableSet_Ioi).symm
  have hU : ⋃ n, Ioi (ag n : ℝ) = Ioi ((0 : ℝ≥0) : ℝ) := by
    ext u
    simp only [mem_iUnion, mem_Ioi, NNReal.coe_zero]
    constructor
    · rintro ⟨n, h⟩
      exact (ag n).coe_nonneg.trans_lt h
    · intro h
      obtain ⟨n, -, h1⟩ := exists_ag (u := ⟨u, h.le⟩) h 0
      exact ⟨n, h1⟩
  have h := tendsto_measure_iUnion_atTop (μ := κ) (s := fun n => Ioi (ag n : ℝ)) fun n m hnm => Ioi_subset_Ioi (ag_le hnm)
  rw [hU, ← e, tail_zero hθ hr] at h
  exact h.congr fun n => (e _).symm

lemma tendsto_mass (hθ : θ ∈ Ioo 0 π) {A : Set ℝ} (hA : MeasurableSet A) (hAI : A ⊆ II) :
    Tendsto (fun n => ∫⁻ r in A, jv θ r * tail θ (ag n) r) atTop (𝓝 (∫⁻ r in A, jv θ r)) := by
  refine tendsto_lintegral_of_dominated_convergence' (jv θ) (fun n => ?_) (fun n => ?_)
    ((lintegral_mono_set hAI).trans_lt (mass_ne_top hθ).lt_top).ne ?_
  · have m : AEMeasurable (fun r => ∫⁻ y in Lev.sector θ, fe θ (ag n) y * dens θ r y) (volume.restrict A) :=
      (((measurable_fe θ _).comp measurable_snd).mul (measurable_dens_comp measurable_fst measurable_snd)).lintegral_prod_right'.aemeasurable
    refine m.congr ?_
    filter_upwards [ae_restrict_mem hA] with r hr
    rw [lint_ent_dens hθ (ag_pos n) (II_pos (hAI hr))]
  · filter_upwards [ae_restrict_mem hA] with r hr using mul_le_of_le_one_right' (tail_le hθ _ (II_pos (hAI hr)))
  · filter_upwards [ae_restrict_mem hA] with r hr
    simpa only [mul_one] using ENNReal.Tendsto.const_mul (tendsto_tail hθ (II_pos (hAI hr))) (Or.inl one_ne_zero)

lemma tendsto_alive (hθ : θ ∈ Ioo 0 π) : Tendsto (fun n => nuS θ (ag n) {q | 0 < q.2}) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n => ∫⁻ r in II, jv θ r * tail θ (ag n) r) atTop (𝓝 (mass θ)) := tendsto_mass hθ measurableSet_Ioo Subset.rfl
  have h2 := ENNReal.Tendsto.const_mul (a := (mass θ)⁻¹) h1 (Or.inl (mass_pos hθ))
  rw [ENNReal.inv_mul_cancel (mass_pos hθ) (mass_ne_top hθ)] at h2
  refine h2.congr fun n => ?_
  rw [nuS_apply (ag n) (measurableSet_long 0) (fun h : dead ∈ {q : Run | 0 < q.2} => lt_irrefl _ (show (0 : ℝ≥0) < 0 from h)), ← free_good hθ (ag_pos n) measurableSet_Ioo II_pos]
  exact congrArg (fun B => (mass θ)⁻¹ * freeM θ (ag n) B) (inter_eq_right.2 fun q hq => hq.1).symm

/-! ## The runs which are far early -/

/-- Alive at age `c`, far before age `a`, with `h ≥ η` at age `c`. -/
def farD (θ ε : ℝ) (η : ℝ≥0∞) (a c : ℝ≥0) : Set Run := {q | c < q.2 ∧ q.1 ∈ farC ε a ∧ η ≤ hh θ (q.1 c)}

lemma measurableSet_farD (θ ε : ℝ) (η : ℝ≥0∞) (a c : ℝ≥0) : MeasurableSet (farD θ ε η a c) :=
  (measurableSet_long c).inter ((measurable_fst (measurableSet_farC ε a)).inter
    (measurableSet_le measurable_const ((measurable_hh θ).comp ((measurable_evalC c).comp measurable_fst))))

lemma farC_stop (ε : ℝ) {a c : ℝ≥0} (h : a ≤ c) (x : PathC) : stopC c x ∈ farC ε a ↔ x ∈ farC ε a := by
  refine exists_congr fun u => and_congr_right fun hu => ?_
  change ε < ‖x (min u c)‖ ↔ _
  rw [min_eq_left (hu.trans h)]

/-- The weight `h` may be taken at a later age. -/
theorem free_far_later (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} {s a b : ℝ≥0} (hs : 0 < s) (ha : 0 < a) (ha1 : a ≤ 1)
    (hb : 0 < b) : freeM θ s (farD θ ε η a (a + b)) * η * cc ε ≤ ENNReal.ofReal (small θ (a + s)) := by
  have mA := measurable_one (α := ℝ≥0∞) |>.indicator (measurableSet_farC ε a)
  have mG : ∀ c, Measurable fun x : PathC => (farC ε a).indicator (1 : PathC → ℝ≥0∞) x * hh θ (x c) := fun c =>
    mA.mul ((measurable_hh θ).comp (measurable_evalC c))
  have hwin : ∀ {c} (q : Run), a ≤ c → (window (fun u => q.1 u) 0 c ∈ farC ε a ↔ q.1 ∈ farC ε a) := fun {c} q hc =>
    exists_congr fun u => and_congr_right fun hu => by rw [window_apply, min_eq_left (hu.trans hc)]
  -- both ages as integrals of the killed motion
  have h1 : ∀ c, a ≤ c → ∫⁻ q, {q : Run | c < q.2 ∧ q.1 ∈ farC ε a}.indicator (fun q => hh θ (q.1 c)) q ∂freeM θ s =
      ∫⁻ y in Lev.sector θ, fe θ s y * killedInt θ c y fun x => (farC ε a).indicator 1 x * hh θ (x c) := fun c hc => by
    rw [← free_past hθ s c (mG c)]
    refine lintegral_congr fun q => ?_
    by_cases h2 : c < q.2
    · by_cases h3 : q.1 ∈ farC ε a
      · rw [indicator_of_mem (show q ∈ {q : Run | c < q.2 ∧ q.1 ∈ farC ε a} from ⟨h2, h3⟩), indicator_of_mem (show q ∈ {q : Run | c < q.2} from h2),
          indicator_of_mem ((hwin q hc).2 h3), Pi.one_apply, one_mul, window_apply, min_self]
      · rw [indicator_of_notMem fun h : q ∈ {q : Run | c < q.2 ∧ q.1 ∈ farC ε a} => h3 h.2,
          indicator_of_mem (show q ∈ {q : Run | c < q.2} from h2), indicator_of_notMem fun h => h3 ((hwin q hc).1 h), zero_mul]
    · rw [indicator_of_notMem fun h : q ∈ {q : Run | c < q.2 ∧ q.1 ∈ farC ε a} => h2 h.1,
        indicator_of_notMem fun h : q ∈ {q : Run | c < q.2} => h2 h]
  have h2 : ∀ y, killedInt θ (a + b) y (fun x => (farC ε a).indicator 1 x * hh θ (x (a + b))) =
      killedInt θ a y fun x => (farC ε a).indicator 1 x * hh θ (x a) := fun y =>
    step_past hθ y a hb (measurableSet_farC ε a) (farC_stop ε le_rfl) (measurable_hh θ) fun z hz => Pf.S02_C8bf.kernel_harm hθ hz hb
  refine le_trans (mul_le_mul_left ?_ _) (free_far hθ hε hs ha ha1)
  rw [h1 a le_rfl, ← lintegral_congr fun y => congrArg (fe θ s y * ·) (h2 y), ← h1 (a + b) (le_add_right le_rfl), mul_comm,
    ← lintegral_indicator_const (measurableSet_farD θ ε η a (a + b))]
  refine lintegral_mono fun q => ?_
  by_cases hq : q ∈ farD θ ε η a (a + b)
  · rw [indicator_of_mem hq, indicator_of_mem (show q ∈ {q : Run | a + b < q.2 ∧ q.1 ∈ farC ε a} from ⟨hq.1, hq.2.1⟩)]
    exact hq.2.2
  · rw [indicator_of_notMem hq]; exact zero_le

/-- The bound for the probability of being far. -/
def bd (θ ε : ℝ) (η : ℝ≥0∞) (j : ℕ) : ℝ≥0∞ := (mass θ)⁻¹ * (ENNReal.ofReal (small θ (ag j)) / (η * cc ε))

lemma nuS_farD (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : η ≠ 0) (hη' : η ≠ ⊤) {k j m : ℕ} (hkj : k < j) (hjm : j < m) :
    nuS θ (ag m) (farD θ ε η (ag j - ag m) (ag k - ag m)) ≤ bd θ ε η j := by
  have a1 := ag_anti hkj
  have a2 := ag_anti hjm
  have e1 : ag k - ag m = (ag j - ag m) + (ag k - ag j) := by rw [add_comm, tsub_add_tsub_cancel a1.le a2.le]
  have e2 : ((ag j - ag m : ℝ≥0) : ℝ) + ag m = ag j := by rw [NNReal.coe_sub a2.le, sub_add_cancel]
  have h := free_far_later hθ hε (η := η) (s := ag m) (a := ag j - ag m) (b := ag k - ag j) (ag_pos m) (tsub_pos_of_lt a2)
    (tsub_le_self.trans (ag_le_one j)) (tsub_pos_of_lt a1)
  rw [← e1, e2, mul_assoc] at h
  rw [nuS_apply _ (measurableSet_farD _ _ _ _ _) fun h => not_lt_zero h.1, bd]
  refine mul_le_mul_right ((measure_mono inter_subset_left).trans ?_) _
  have hc := (cc_pos hε).ne'
  exact (ENNReal.le_div_iff_mul_le (Or.inl (mul_ne_zero hη hc)) (Or.inl (ENNReal.mul_ne_top hη' (cc_ne_top ε)))).2 h

lemma tendsto_bd (hθ : θ ∈ Ioo 0 π) {ε : ℝ} (hε : 0 < ε) {η : ℝ≥0∞} (hη : η ≠ 0) : Tendsto (bd θ ε η) atTop (𝓝 0) := by
  have h1 : Tendsto (fun j => ENNReal.ofReal (small θ (ag j))) atTop (𝓝 0) := by
    have h := (tendsto_small θ).comp ((NNReal.continuous_coe.tendsto 0).comp tendsto_ag)
    rw [← ENNReal.ofReal_zero]
    exact (ENNReal.continuous_ofReal.tendsto 0).comp h
  have h2 := ENNReal.Tendsto.div_const h1 (b := η * cc ε) (Or.inr (mul_ne_zero hη (cc_pos hε).ne'))
  rw [ENNReal.zero_div] at h2
  have h3 := ENNReal.Tendsto.const_mul (a := (mass θ)⁻¹) h2 (Or.inr (ENNReal.inv_ne_top.2 (mass_pos hθ)))
  rwa [mul_zero] at h3

end MoT.S02CL
