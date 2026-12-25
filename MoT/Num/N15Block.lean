import MoT.Num.N15Clock
import MoT.Num.N15Def

/-!
# 15.2 and 15.3: the measure `m_h` before a contact time is Lebesgue measure on the labels (deterministic)

`a` is a chord and `T` a contact time, with contact `X = η(T)`; the excursions `g` before `T` have sizes `sz g = ρ ν_h(p,q)`, and their normalized counts converge to a clock `lam` (`Block`).
Then `m_h` on `(0,X)` is a constant (`massConst`) times the image of `ds` on `(0, lam 0)` under `s ↦ η(timeOf lam s)` (`Block.rep`). So the label `s` of a contact can be read from `m_h` (`Block.rank`),
and what holds for almost every label holds at almost every contact (`Block.ae_loc`). Also: the measure `m_h` is unique (`isContactCount_unique`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.Num.N15

open MoT.Anc MoT.Anc8 MoT.S08A MoT.S15A6

/-! ### Measures on an open interval -/

/-- A cut-off function of `(0,X)`. -/
def chi (X : ℝ) (n : ℕ) (x : ℝ) : ℝ := min 1 (max 0 (n * min x (X - x) - 1))

theorem chi_cont (X : ℝ) (n : ℕ) : Continuous (chi X n) := by unfold chi; fun_prop

/-- It has values in `[0,1]`. -/
theorem chi_mem (X : ℝ) (n : ℕ) (x : ℝ) : 0 ≤ chi X n x ∧ chi X n x ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

/-- It vanishes off a compact subset of `(0,X)`. -/
theorem chi_supp (X : ℝ) (n : ℕ) : ∃ K, IsCompact K ∧ K ⊆ Ioo 0 X ∧ ∀ x, chi X n x ≠ 0 → x ∈ K := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨∅, isCompact_empty, empty_subset _, fun x hx => hx ?_⟩
    simp [chi]
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨Icc (1 / n) (X - 1 / n), isCompact_Icc, fun x hx => ⟨(by positivity : (0 : ℝ) < 1 / n).trans_le hx.1, ?_⟩, fun x hx => ?_⟩
  · have : (0 : ℝ) < 1 / n := by positivity
    linarith [hx.2]
  · by_contra h
    refine hx ?_
    have h1 : n * min x (X - x) - 1 ≤ 0 := by
      by_contra! h2
      have h3 : 1 / (n : ℝ) < min x (X - x) := by rw [div_lt_iff₀ hn']; linarith
      exact h ⟨(h3.trans_le (min_le_left _ _)).le, by linarith [h3.trans_le (min_le_right x (X - x))]⟩
    unfold chi
    rw [max_eq_left h1]; simp

/-- It tends to `1` on `(0,X)`. -/
theorem chi_lim {X x : ℝ} (hx : x ∈ Ioo 0 X) : Tendsto (fun n => chi X n x) atTop (𝓝 1) := by
  have h1 : 0 < min x (X - x) := lt_min hx.1 (sub_pos.2 hx.2)
  refine tendsto_const_nhds.congr' ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / min x (X - x))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h2 : 2 < n * min x (X - x) := by
    have h3 := (div_lt_iff₀ h1).1 hN
    have h4 : (N : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  unfold chi
  rw [min_eq_left]
  exact le_max_of_le_right (by linarith)

/-- Two measures on `(0,X)` with the same integrals of test functions agree. -/
theorem ext_open {m n : Measure ℝ} {X : ℝ} [IsFiniteMeasure (m.restrict (Ioo 0 X))] [IsFiniteMeasure n] (hn : n (Ioo 0 X)ᶜ = 0)
    (h : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioo 0 X → ∫ x, f x ∂m = ∫ x, f x ∂n) : m.restrict (Ioo 0 X) = n := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g => ?_
  have hnr : n.restrict (Ioo 0 X) = n := Measure.restrict_eq_self_of_ae_mem (by rw [ae_iff]; exact hn)
  have key : ∀ (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Ioo 0 X))],
      Tendsto (fun k => ∫ x, g x * chi X k x ∂μ) atTop (𝓝 (∫ x in Ioo 0 X, g x ∂μ)) := fun μ _ => by
    have e : ∀ k, ∫ x, g x * chi X k x ∂μ = ∫ x in Ioo 0 X, g x * chi X k x ∂μ := fun k => by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      obtain ⟨K, -, hK, hs⟩ := chi_supp X k
      rw [not_not.1 fun h' => hx (hK (hs x h')), mul_zero]
    simp only [e]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun k => (g.continuous.mul (chi_cont X k)).aestronglyMeasurable)
      (integrable_const _) (fun k => ae_of_all _ fun x => ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg (chi_mem X k x).1]
      exact (mul_le_of_le_one_right (norm_nonneg _) (chi_mem X k x).2).trans (g.norm_coe_le_norm x)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      simpa using (chi_lim hx).const_mul (g x)
  have : IsFiniteMeasure (n.restrict (Ioo 0 X)) := by rw [hnr]; infer_instance
  have h1 := key m
  have h2 := key n
  rw [hnr] at h2
  refine tendsto_nhds_unique h1 (h2.congr fun k => (h _ (g.continuous.mul (chi_cont X k)) ?_ ?_).symm)
  · obtain ⟨K, hK, -, hs⟩ := chi_supp X k
    exact HasCompactSupport.intro hK fun x hx => by rw [Pi.mul_apply, not_not.1 fun h' => hx (hs x h'), mul_zero]
  · obtain ⟨K, hK, hK', hs⟩ := chi_supp X k
    have h3 : Function.support (⇑g * chi X k) ⊆ K := fun x hx => hs x fun h' => hx (by rw [Pi.mul_apply, h', mul_zero])
    exact (closure_minimal h3 hK.isClosed).trans hK'

/-- Two measures on `(0,∞)` which are finite down to zero on bounded sets agree if they have the same integrals of test functions with support in `(0,∞)`. -/
theorem ext_pos {m m' : Measure ℝ} (h0 : m (Iic 0) = 0) (h0' : m' (Iic 0) = 0) (hf : ∀ R : ℝ, m (Iic R) < ⊤) (hf' : ∀ R : ℝ, m' (Iic R) < ⊤)
    (h : ∀ f : ℝ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ Ioi 0 → ∫ x, f x ∂m = ∫ x, f x ∂m') : m = m' := by
  have cover : (⋃ N : ℕ, (Iic (0 : ℝ) ∪ Ioo 0 (N : ℝ))) = univ := eq_univ_of_forall fun x => mem_iUnion.2 <| by
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, (le_or_gt x 0).imp id fun h => ⟨h, hn⟩⟩
  refine (Measure.ext_iff_of_iUnion_eq_univ cover).2 fun N => Measure.restrict_union_congr.2
    ⟨by rw [Measure.restrict_eq_zero.2 h0, Measure.restrict_eq_zero.2 h0'], ?_⟩
  have fin : ∀ μ : Measure ℝ, (∀ R : ℝ, μ (Iic R) < ⊤) → IsFiniteMeasure (μ.restrict (Ioo 0 (N : ℝ))) := fun μ hμ =>
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono fun x hx => hx.2.le).trans_lt (hμ N)⟩
  have := fin m hf
  have := fin m' hf'
  refine ext_open (by rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]) fun f hc hk hs => ?_
  rw [h f hc hk (hs.trans Ioo_subset_Ioi_self)]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hs h)).symm

/-- **The measure `m_h` is unique** for a given chord and a given field. -/
theorem isContactCount_unique {γ w : ℝ} {a : Stage} {h : HField} {m m' : Measure ℝ} (hm : IsContactCount γ w a h m) (hm' : IsContactCount γ w a h m') : m = m' :=
  ext_pos hm.1 hm'.1 hm.2.1 hm'.2.1 fun f hf hc hs => tendsto_nhds_unique (hm.2.2 f hf hc hs) (hm'.2.2 f hf hc hs)

/-! ### Excursions and gaps of the contact set -/

variable {γ w : ℝ} {a : Stage} {T : ℝ≥0}

/-- The set of contact times is closed. -/
theorem zeros_closed (h : Chord a) : IsClosed (zeros a) := by
  rw [h.zeros_eq]; exact isClosed_eq (Complex.continuous_im.comp h.cont) continuous_const

/-- A time which is no contact lies in an excursion. -/
theorem gap_around (h : Chord a) (hT : T ∈ zeros a) {v : ℝ≥0} (hv : v < T) (hz : v ∉ zeros a) : ∃ g : ArcGap a T, v ∈ Ioo g.1.1 g.1.2 := by
  have h0 : (0 : ℝ≥0) ∈ zeros a := (mem_zeros h).2 (by rw [h.start]; rfl)
  have hc := zeros_closed h
  set p := sSup (zeros a ∩ Iic v)
  set q := sInf (zeros a ∩ Ici v)
  have np : (zeros a ∩ Iic v).Nonempty := ⟨0, h0, zero_le (a := v)⟩
  have nq : (zeros a ∩ Ici v).Nonempty := ⟨T, hT, hv.le⟩
  have bp : BddAbove (zeros a ∩ Iic v) := ⟨v, fun x hx => hx.2⟩
  have hp : p ∈ zeros a ∩ Iic v := (hc.inter isClosed_Iic).csSup_mem np bp
  have hq : q ∈ zeros a ∩ Ici v := (hc.inter isClosed_Ici).csInf_mem nq (OrderBot.bddBelow _)
  have hpv : p < v := lt_of_le_of_ne hp.2 fun e => hz (e ▸ hp.1)
  have hqv : v < q := lt_of_le_of_ne hq.2 fun e => hz (e ▸ hq.1)
  refine ⟨⟨(p, q), ⟨hpv.trans hqv, hp.1, hq.1, fun t ht ht' => ?_⟩, csInf_le (OrderBot.bddBelow _) ⟨hT, hv.le⟩⟩, hpv, hqv⟩
  rcases le_total t v with h1 | h1
  · exact (le_csSup bp ⟨ht', h1⟩).not_gt ht.1
  · exact (csInf_le (OrderBot.bddBelow _) (show t ∈ zeros a ∩ Ici v from ⟨ht', h1⟩)).not_gt ht.2

/-- Contacts of the chord on the positive axis and contact times. -/
theorem mem_contacts (h : Chord a) {x : ℝ} : x ∈ contactsOf a ↔ ∃ t ∈ zeros a, 0 < t ∧ (a.η t).re = x := by
  constructor
  · rintro ⟨h0, t, ht⟩
    have hz : t ∈ zeros a := (mem_zeros h).2 (by rw [ht]; simp)
    refine ⟨t, hz, pos_iff_ne_zero.2 fun e => ?_, by rw [ht]; simp⟩
    rw [e, h.start] at ht
    exact h0.ne (by exact_mod_cast ht)
  · rintro ⟨t, hz, h0, rfl⟩
    exact ⟨h.re_pos h0 ((mem_zeros h).1 hz), t, real_eq ((mem_zeros h).1 hz)⟩

/-- The real part is strictly increasing on the contact times. -/
theorem re_iff (h : Chord a) {s t : ℝ≥0} (hs : s ∈ zeros a) (ht : t ∈ zeros a) : (a.η s).re < (a.η t).re ↔ s < t := by
  refine ⟨fun h1 => not_le.1 fun h2 => ?_, fun h1 => h.re_lt h1 ((mem_zeros h).1 hs) ((mem_zeros h).1 ht)⟩
  rcases h2.eq_or_lt with e | e
  · rw [e] at h1; exact lt_irrefl _ h1
  · exact lt_asymm h1 (h.re_lt e ((mem_zeros h).1 ht) ((mem_zeros h).1 hs))

/-- An excursion which does not start at `0` gives a gap of the contact set. -/
theorem gap_mem (h : Chord a) (g : ArcGap a T) (h0 : 0 < g.p) : (g.p, g.q) ∈ gapsOf (contactsOf a) := by
  refine ⟨gap_lt g h, ⟨h0, _, real_eq (gap_im₀ g h)⟩, ⟨h0.trans (gap_lt g h), _, real_eq (gap_im₁ g h)⟩, disjoint_left.2 fun x hx hx' => ?_⟩
  obtain ⟨-, t, ht⟩ := hx'
  exact gap_free g h hx t ht

/-- Every gap which starts before `X` comes from an excursion before `T`. -/
theorem mem_gap (h : Chord a) (hT : T ∈ zeros a) {J : ℝ × ℝ} (hJ : J ∈ gapsOf (contactsOf a)) (hX : J.1 < (a.η T).re) :
    ∃ g : ArcGap a T, (g.p, g.q) = J := by
  obtain ⟨h1, h2, h3, h4⟩ := hJ
  obtain ⟨s, hs, s0, es⟩ := (mem_contacts h).1 h2
  obtain ⟨t, ht, t0, et⟩ := (mem_contacts h).1 h3
  have hst : s < t := (re_iff h hs ht).1 (by rw [es, et]; exact h1)
  have hem : ∀ r ∈ Ioo s t, r ∉ zeros a := fun r hr hz => by
    refine disjoint_left.1 h4 ⟨?_, ?_⟩ ((mem_contacts h).2 ⟨r, hz, s0.trans hr.1, rfl⟩)
    · rw [← es]; exact (re_iff h hs hz).2 hr.1
    · rw [← et]; exact (re_iff h hz ht).2 hr.2
  have hsT : s < T := (re_iff h hs hT).1 (by rw [es]; exact hX)
  refine ⟨⟨(s, t), ⟨hst, hs, ht, hem⟩, not_lt.1 fun h' => hem T ⟨hsT, h'⟩ hT⟩, Prod.ext es et⟩

/-- The two sums over gaps agree. -/
theorem gap_sums (h : Chord a) (hT : T ∈ zeros a) {k : HField} {sz : ArcGap a T → ℝ≥0∞} {ρ : ℝ} (hρ : 0 < ρ)
    (hsz : ∀ g : ArcGap a T, sz g = ENNReal.ofReal ρ * qLen γ k (Ioo g.p g.q)) {f : ℝ → ℝ} (hf : tsupport f ⊆ Ioo 0 (a.η T).re) (ε : ℝ) :
    ∑' J : {J : ℝ × ℝ | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal ε < qLen γ k (Ioo J.1 J.2)}, f J.1.1 =
      ∑' g : {g : ArcGap a T | ENNReal.ofReal (ρ * ε) < sz g}, f g.1.p := by
  have hlt : ∀ g : ArcGap a T, ENNReal.ofReal (ρ * ε) < sz g ↔ ENNReal.ofReal ε < qLen γ k (Ioo g.p g.q) := fun g => by
    rw [hsz, ENNReal.ofReal_mul hρ.le]
    exact ENNReal.mul_lt_mul_iff_right (ENNReal.ofReal_pos.2 hρ).ne' ENNReal.ofReal_ne_top
  have hs : ∀ x, f x ≠ 0 → x ∈ Ioo 0 (a.η T).re := fun x hx => hf (subset_tsupport f hx)
  let i : Function.support (fun g : {g : ArcGap a T | ENNReal.ofReal (ρ * ε) < sz g} => f g.1.p) →
      {J : ℝ × ℝ | J ∈ gapsOf (contactsOf a) ∧ ENNReal.ofReal ε < qLen γ k (Ioo J.1 J.2)} :=
    fun g => ⟨(g.1.1.p, g.1.1.q), gap_mem h g.1.1 (hs _ g.2).1, (hlt _).1 g.1.2⟩
  refine tsum_eq_tsum_of_ne_zero_bij i (fun g g' e => ?_) (fun J hJ => ?_) fun g => rfl
  · have e1 : g.1.1.p = g'.1.1.p := congrArg (fun J => J.1.1) e
    have e2 : g.1.1.q = g'.1.1.q := congrArg (fun J => J.1.2) e
    have e3 : g.1.1.1.1 = g'.1.1.1.1 := h.inj (by rw [real_eq (gap_im₀ g.1.1 h), real_eq (gap_im₀ g'.1.1 h)]; exact congrArg _ e1)
    have e4 : g.1.1.1.2 = g'.1.1.1.2 := h.inj (by rw [real_eq (gap_im₁ g.1.1 h), real_eq (gap_im₁ g'.1.1 h)]; exact congrArg _ e2)
    exact Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext e3 e4)))
  · obtain ⟨g, hg⟩ := mem_gap h hT J.2.1 (hs _ hJ).2
    have h1 : ENNReal.ofReal ε < qLen γ k (Ioo g.p g.q) := by
      have := J.2.2; rwa [← hg] at this
    have h2 : f g.p ≠ 0 := by have h3 : f J.1.1 ≠ 0 := hJ
                              rwa [← hg] at h3
    exact ⟨⟨⟨g, (hlt g).2 h1⟩, h2⟩, Subtype.ext hg⟩

/-! ### The representation -/

/-- The block of the path up to the contact time `T`, with the clock `lam` of its excursions. -/
structure Block (γ w : ℝ) (a : Stage) (T : ℝ≥0) (k : HField) (lam : ℝ≥0 → ℝ≥0) (ρ K : ℝ) (sz : ArcGap a T → ℝ≥0∞) : Prop where
  ch : Chord a
  pos : 0 < T
  end_ : T ∈ zeros a
  cont : Continuous lam
  anti : Antitone lam
  zero : lam T = 0
  flat : ∀ g : ArcGap a T, ∀ v ∈ Icc g.1.1 g.1.2, lam v = lam g.1.1
  rho : 0 < ρ
  size : ∀ g : ArcGap a T, sz g = ENNReal.ofReal ρ * qLen γ k (Ioo g.p g.q)
  kpos : 0 < K
  fin : ∀ ε : ℝ, 0 < ε → {g | ENNReal.ofReal ε < sz g}.Finite
  count : ∀ v ≤ T, Tendsto (fun ε : ℝ => ({g : ArcGap a T | v ≤ g.1.1 ∧ ENNReal.ofReal ε < sz g}.ncard : ℝ) / (K * ε ^ (-(1 - 2 * w / γ ^ 2))))
    (𝓝[>] 0) (𝓝 (lam v))

variable {k : HField} {lam : ℝ≥0 → ℝ≥0} {ρ K : ℝ} {sz : ArcGap a T → ℝ≥0∞} {m : Measure ℝ}

/-- The contact with label `s`. -/
def loc (a : Stage) (lam : ℝ≥0 → ℝ≥0) (s : ℝ) : ℝ := (a.η (timeOf lam s)).re

/-- The constant. -/
def massConst (γ w ρ K : ℝ) : ℝ := K * ρ ^ (-(1 - 2 * w / γ ^ 2))

namespace Block

variable (B : Block γ w a T k lam ρ K sz)
include B

theorem massConst_pos : 0 < massConst γ w ρ K := mul_pos B.kpos (Real.rpow_pos_of_pos B.rho _)

theorem timeOf_lt {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) : timeOf lam s < T := lt_of_le_of_ne (timeOf_le B.zero s) fun e => by
  have h := timeOf_eq B.cont B.zero hs
  rw [e, B.zero] at h; exact hs.1.ne h

theorem timeOf_pos {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) : 0 < timeOf lam s := pos_iff_ne_zero.2 fun e => by
  have h := timeOf_eq B.cont B.zero hs
  rw [e] at h; exact hs.2.ne' h

/-- The inverse clock takes its values in the contact times. -/
theorem timeOf_zero {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) : timeOf lam s ∈ zeros a := by
  by_contra hz
  obtain ⟨g, hg⟩ := gap_around B.ch B.end_ (B.timeOf_lt hs) hz
  have h1 : (lam g.1.1 : ℝ) = s := by rw [← B.flat g _ ⟨hg.1.le, hg.2.le⟩]; exact timeOf_eq B.cont B.zero hs
  have h2 : timeOf lam s ≤ g.1.1 := csInf_le (OrderBot.bddBelow _) (show g.1.1 ∈ {t | (lam t : ℝ) ≤ max s 0} from h1.le.trans (le_max_left _ _))
  exact h2.not_gt hg.1

/-- The contact lies in `(0,X)`. -/
theorem loc_mem {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) : loc a lam s ∈ Ioo 0 (a.η T).re :=
  ⟨B.ch.re_pos (B.timeOf_pos hs) ((mem_zeros B.ch).1 (B.timeOf_zero hs)), (re_iff B.ch (B.timeOf_zero hs) B.end_).2 (B.timeOf_lt hs)⟩

theorem loc_meas : Measurable (loc a lam) := (Complex.continuous_re.comp B.ch.cont).measurable.comp (timeOf_meas B.zero)

/-- A larger label is a contact nearer to `0`. -/
theorem loc_lt {s t : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) (ht : t ∈ Ioo 0 (lam 0 : ℝ)) : loc a lam s < loc a lam t ↔ t < s := by
  refine (re_iff B.ch (B.timeOf_zero hs) (B.timeOf_zero ht)).trans ⟨fun h => not_le.1 fun h1 => (timeOf_anti B.zero h1).not_gt h, fun h => ?_⟩
  refine lt_of_le_of_ne (timeOf_anti B.zero h.le) fun e => h.ne ?_
  rw [← timeOf_eq B.cont B.zero hs, ← timeOf_eq B.cont B.zero ht, e]

/-- `m_h` on test functions. -/
theorem test (hm : IsContactCount γ w a k m) {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ Ioo 0 (a.η T).re) :
    ∫ x, f x ∂m = massConst γ w ρ K * ∫ s in Ioo 0 (lam 0 : ℝ), f (loc a lam s) := by
  set e := 1 - 2 * w / γ ^ 2 with he
  have h1 := hm.2.2 f hf hc (hs.trans Ioo_subset_Ioi_self)
  have hu : Continuous fun t : ℝ => f (a.η t.toNNReal).re := hf.comp (Complex.continuous_re.comp (B.ch.cont.comp continuous_real_toNNReal))
  have h2 := sum_limit (τ := fun g : ArcGap a T => g.1.1) (S := fun ε => {g | ENNReal.ofReal ε < sz g}) (W := fun ε => K * ε ^ (-e))
    B.cont B.anti B.zero (fun g => g.2.1.lt.le.trans g.2.2) B.fin (fun ε hε => mul_pos B.kpos (Real.rpow_pos_of_pos hε _)) B.count hu
  simp only [Real.toNNReal_coe] at h2
  have h3 : Tendsto (fun ε : ℝ => ρ * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun ε hε => mul_pos B.rho hε⟩
    have h4 : Tendsto (fun ε : ℝ => ρ * ε) (𝓝 0) (𝓝 (ρ * 0)) := tendsto_id.const_mul ρ
    rw [mul_zero] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique h1 (((h2.comp h3).const_mul (massConst γ w ρ K)).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε : 0 < ε := hε
  rw [gap_sums (γ := γ) B.ch B.end_ B.rho B.size hs ε]
  show massConst γ w ρ K * ((K * (ρ * ε) ^ (-e))⁻¹ * _) = ε ^ e * _
  rw [← mul_assoc]
  congr 1
  unfold massConst
  rw [← he, Real.mul_rpow B.rho.le hε.le, Real.rpow_neg hε.le]
  have a1 := (Real.rpow_pos_of_pos B.rho (-e)).ne'
  have a2 := (Real.rpow_pos_of_pos hε e).ne'
  have a3 := B.kpos.ne'
  field_simp

/-- **`m_h` on `(0, x_v)` is a constant times the image of Lebesgue measure on the labels.** -/
theorem rep (hm : IsContactCount γ w a k m) :
    m.restrict (Ioo 0 (a.η T).re) = ENNReal.ofReal (massConst γ w ρ K) • (volume.restrict (Ioo 0 (lam 0 : ℝ))).map (loc a lam) := by
  have h1 : IsFiniteMeasure (m.restrict (Ioo 0 (a.η T).re)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono (fun x hx => hx.2.le)).trans_lt (hm.2.1 (a.η T).re)⟩
  have h2 : IsFiniteMeasure ((volume.restrict (Ioo 0 (lam 0 : ℝ))).map (loc a lam)) := Measure.isFiniteMeasure_map _ _
  have h3 : IsFiniteMeasure (ENNReal.ofReal (massConst γ w ρ K) • (volume.restrict (Ioo 0 (lam 0 : ℝ))).map (loc a lam)) := Measure.smul_finite _ ENNReal.ofReal_ne_top
  refine ext_open ?_ fun f hf hc hs => ?_
  · rw [Measure.smul_apply, Measure.map_apply B.loc_meas measurableSet_Ioo.compl, Measure.restrict_apply (B.loc_meas measurableSet_Ioo.compl)]
    have : loc a lam ⁻¹' (Ioo 0 (a.η T).re)ᶜ ∩ Ioo 0 (lam 0 : ℝ) = ∅ := eq_empty_of_forall_notMem fun s hs => hs.1 (B.loc_mem hs.2)
    rw [this, measure_empty, smul_zero]
  · rw [B.test hm hf hc hs, integral_smul_measure, ENNReal.toReal_ofReal B.massConst_pos.le, smul_eq_mul,
      integral_map B.loc_meas.aemeasurable hf.aestronglyMeasurable]

/-- The label of a contact is read from `m_h`. -/
theorem rank (hm : IsContactCount γ w a k m) {s : ℝ} (hs : s ∈ Ioo 0 (lam 0 : ℝ)) :
    (massConst γ w ρ K)⁻¹ * (m (Ioo (loc a lam s) (a.η T).re)).toReal = s := by
  have h1 : Ioo (loc a lam s) (a.η T).re = Ioo (loc a lam s) (a.η T).re ∩ Ioo 0 (a.η T).re :=
    (inter_eq_left.2 (Ioo_subset_Ioo_left (B.loc_mem hs).1.le)).symm
  have h2 : loc a lam ⁻¹' Ioo (loc a lam s) (a.η T).re ∩ Ioo 0 (lam 0 : ℝ) = Ioo 0 s := by
    ext t
    constructor
    · rintro ⟨h, ht⟩; exact ⟨ht.1, (B.loc_lt hs ht).1 h.1⟩
    · intro h
      have ht : t ∈ Ioo 0 (lam 0 : ℝ) := ⟨h.1, h.2.trans hs.2⟩
      exact ⟨⟨(B.loc_lt hs ht).2 h.2, (B.loc_mem ht).2⟩, ht⟩
  rw [h1, ← Measure.restrict_apply measurableSet_Ioo, B.rep hm, Measure.smul_apply, Measure.map_apply B.loc_meas measurableSet_Ioo,
    Measure.restrict_apply (B.loc_meas measurableSet_Ioo), h2, Real.volume_Ioo, sub_zero, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal B.massConst_pos.le, ENNReal.toReal_ofReal hs.1.le, inv_mul_cancel_left₀ B.massConst_pos.ne']

end Block

/-! ### Almost every label, almost every contact -/

/-- A property of almost every label holds at almost every contact of the block. -/
theorem Block.ae_loc {a : Stage} {T : ℝ≥0} {k : HField} {lam : ℝ≥0 → ℝ≥0} {ρ K : ℝ} {sz : ArcGap a T → ℝ≥0∞} {m : Measure ℝ}
    (B : Block γ w a T k lam ρ K sz) (hm : IsContactCount γ w a k m) {p : ℝ → Prop}
    (h : ∀ᵐ s ∂volume.restrict (Ioo 0 (lam 0 : ℝ)), p (loc a lam s)) : ∀ᵐ x ∂m.restrict (Ioo 0 (a.η T).re), p x := by
  set ν := volume.restrict (Ioo 0 (lam 0 : ℝ)) with hν
  set t := toMeasurable ν {s | ¬ p (loc a lam s)} with ht
  have h0 : ν t = 0 := (measure_toMeasurable _).trans h
  have hg : MeasurableSet (Ioo 0 (lam 0 : ℝ) \ t) := measurableSet_Ioo.diff (measurableSet_toMeasurable _ _)
  have hinj : InjOn (loc a lam) (Ioo 0 (lam 0 : ℝ) \ t) := fun s hs u hu e => by
    rcases lt_trichotomy s u with h1 | h1 | h1
    · exact absurd e ((B.loc_lt hu.1 hs.1).2 h1).ne'
    · exact h1
    · exact absurd e ((B.loc_lt hs.1 hu.1).2 h1).ne
  have hi : MeasurableSet (loc a lam '' (Ioo 0 (lam 0 : ℝ) \ t)) := hg.image_of_measurable_injOn B.loc_meas hinj
  rw [B.rep hm]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff]
  refine measure_mono_null (t := (loc a lam '' (Ioo 0 (lam 0 : ℝ) \ t))ᶜ) ?_ ?_
  · rintro x hx ⟨s, hs, rfl⟩
    exact hs.2 (subset_toMeasurable _ _ hx)
  · rw [Measure.map_apply B.loc_meas hi.compl]
    refine measure_mono_null (t := t ∪ (Ioo 0 (lam 0 : ℝ))ᶜ) (fun s hs => ?_) (measure_union_null h0 ?_)
    · by_contra h1
      rw [mem_union, not_or, notMem_compl_iff] at h1
      exact hs (mem_image_of_mem _ ⟨h1.2, h1.1⟩)
    · rw [Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self, measure_empty]

/-- Almost no number is a label. -/
theorem ae_not_label (r : RawChain HField) (μ : Measure ℝ) [NullSingletonClass μ] : ∀ᵐ s ∂μ, ∀ n, (r n).isSome → lab r n ≠ s := by
  have h : (range (lab r)).Countable := countable_range _
  have h1 : ∀ᵐ s ∂μ, s ∉ range (lab r) := measure_mono_null (fun s hs => not_not.1 hs) (h.measure_zero μ)
  filter_upwards [h1] with s hs n _ e
  exact hs ⟨n, e⟩

end MoT.Num.N15
