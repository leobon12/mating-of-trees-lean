import MoT.S27UBD
import MoT.S04B3BB
import MoT.S32L5M
import MoT.S32LMC
import MoT.S13P2A
import MoT.Pf.S02_C4
import MoT.Sk27Def

/-!
# 27.U2, part G: the retained path and the filled gaps determine the path

`Cut`: a good sample with a clock of its ancestor-free set, which is a null set. `Cut.same`: two such samples with the same retained path and
the same fillings (weighted by the area, up to each label `k`) have the same path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26 MoT.Lev MoT.Sk27
open MoT.Pf.S27_G1 (invR_mono mem_level clock_invL clock_invR le_invR_iff)

/-- The area of a timed disk. -/
def wt (γ : ℝ) (p : ℝ≥0 × TDisk) : ℝ≥0∞ := qArea γ p.2.1 (points hWin)

/-- The fillings with label at most `k`, each with its area as weight. -/
def W (γ : ℝ) (k : ℕ) (M : Measure (ℝ≥0 × TDisk)) : Measure (ℝ≥0 × TDisk) := (M.restrict {p | p.1 ≤ k}).withDensity (wt γ)

theorem measurable_wt (γ : ℝ) : Measurable (wt γ) :=
  (Measure.measurable_coe hWin.isOpen.measurableSet).comp ((S13P2.measurable_area γ).comp (measurable_fst.comp measurable_snd))

theorem meas_le (k : ℕ) : MeasurableSet {p : ℝ≥0 × TDisk | p.1 ≤ k} := measurableSet_le measurable_fst measurable_const

variable {γ : ℝ} {g : DBead γ 1 × ℝ → ℝ × ℝ} {h h₁ : PlaneField} {c c₁ : Contour} {Z Z₁ : ℝ → ℝ × ℝ} {m m₁ : ℝ≥0 → ℝ≥0}

/-- **The area of the disk is the duration of the gap.** -/
theorem area_eq {a b : ℝ≥0} {q : TDisk} (T : IsTimedDisk γ h c a b q) : qArea γ q.1 (points hWin) = ((b - a : ℝ≥0) : ℝ≥0∞) := by
  have hab : a ≤ b := by exact_mod_cast T.lt.le
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ (b : ℝ) - a ↔ u ≤ b - a := fun u => by rw [← NNReal.coe_sub hab, NNReal.coe_le_coe]
  rw [← T.occ _ subset_rfl hWin.isOpen.measurableSet, ← Pf.S02_B3.leb_Iic]
  refine le_antisymm (measure_mono fun u hu => (hle u).1 hu.1) ?_
  refine (measure_mono (t := {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' points hWin} ∪ {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∉ half}) fun u hu => ?_).trans
    ((measure_union_le _ _).trans (by rw [T.bdry, add_zero]))
  by_cases h1 : q.2 u ∈ half
  · exact Or.inl ⟨(hle u).2 hu, h1⟩
  · exact Or.inr ⟨(hle u).2 hu, h1⟩

/-- A good sample with a clock of its ancestor-free set. -/
structure Cut (γ : ℝ) (g : DBead γ 1 × ℝ → ℝ × ℝ) (h : PlaneField) (c : Contour) (Z : ℝ → ℝ × ℝ) (m : ℝ≥0 → ℝ≥0) : Prop where
  good : Good γ g h c Z
  clock : IsClock (ancFree fun t : ℝ≥0 => Z t) m
  null : leb (ancFree fun t : ℝ≥0 => Z t) = 0

namespace Cut

theorem gap (S : Cut γ g h c Z m) {v : ℝ≥0} (hv : v ∈ gapLabels m) : IsGap (ancFree fun t : ℝ≥0 => Z t) (invL m v) (invR m v) :=
  S32LM.gap_of_label S.clock Pf.S02_C4.zero_mem_ancFree hv

theorem timed (S : Cut γ g h c Z m) {v : ℝ≥0} (hv : v ∈ gapLabels m) : IsTimedDisk γ h c (invL m v) (invR m v) (gapDisk γ h c m v) :=
  Classical.epsilon_spec (S.good.disk _ _ (S.gap hv))

theorem wt_eq (S : Cut γ g h c Z m) {v : ℝ≥0} (hv : v ∈ gapLabels m) : wt γ (v, gapDisk γ h c m v) = ((invR m v - invL m v : ℝ≥0) : ℝ≥0∞) :=
  area_eq (S.timed hv)

theorem life (S : Cut γ g h c Z m) (v : ℝ≥0) :
    HasSum (fun w : {w // w ∈ gapLabels m ∧ w ≤ v} => ((invR m w - invL m w : ℝ≥0) : ℝ)) (invR m v) :=
  S32L5.sum_life S.clock Pf.S02_C4.zero_mem_ancFree S.null v

/-- The weighted fillings are finite. -/
theorem finite (S : Cut γ g h c Z m) (k : ℕ) : W γ k (markMeasure (gapLabels m) (gapDisk γ h c m)) univ < ⊤ := by
  have h1 := (NNReal.summable_coe.1 (S.life k).summable)
  have h2 := ENNReal.tsum_coe_ne_top_iff_summable.2 h1
  rw [W, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, ← lintegral_indicator (meas_le k),
    S32L5.lintegral_markMeasure _ _ ((measurable_wt γ).indicator (meas_le k))]
  refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.2 h2)
  rw [tsum_subtype (gapLabels m) (fun v => {p : ℝ≥0 × TDisk | p.1 ≤ k}.indicator (wt γ) (v, gapDisk γ h c m v)),
    show ∑' w : {w // w ∈ gapLabels m ∧ w ≤ (k : ℝ≥0)}, ((invR m w - invL m w : ℝ≥0) : ℝ≥0∞) = _ from
      tsum_subtype {w | w ∈ gapLabels m ∧ w ≤ k} (fun v => ((invR m v - invL m v : ℝ≥0) : ℝ≥0∞))]
  refine ENNReal.tsum_le_tsum fun v => ?_
  by_cases hv : v ∈ gapLabels m
  · rw [indicator_of_mem hv]
    by_cases hk : v ≤ k
    · rw [indicator_of_mem (show (v, gapDisk γ h c m v) ∈ {p : ℝ≥0 × TDisk | p.1 ≤ k} from hk),
        indicator_of_mem (show v ∈ {w | w ∈ gapLabels m ∧ w ≤ k} from ⟨hv, hk⟩), S.wt_eq hv]
    · rw [indicator_of_notMem (show (v, gapDisk γ h c m v) ∉ {p : ℝ≥0 × TDisk | p.1 ≤ k} from hk)]
      exact zero_le
  · rw [indicator_of_notMem hv]
    exact zero_le

/-- An atom of the weighted fillings. -/
theorem atom (γ : ℝ) (J : Set ℝ≥0) (d : ℝ≥0 → TDisk) (k : ℕ) (s : ℝ≥0 × TDisk) (hs : s.1 ≤ k) :
    W γ k (markMeasure J d) {s} ≠ 0 ↔ wt γ s ≠ 0 ∧ s.1 ∈ J ∧ d s.1 = s.2 := by
  rw [W, withDensity_apply _ (measurableSet_singleton s), Measure.restrict_restrict (measurableSet_singleton s),
    show ({s} : Set (ℝ≥0 × TDisk)) ∩ {p | p.1 ≤ k} = {s} from inter_eq_left.2 (singleton_subset_iff.2 hs), lintegral_singleton, mul_ne_zero_iff, Ne, Ne, S04B3B.mark_zero (measurableSet_singleton s)]
  refine and_congr_right fun _ => ?_
  push Not
  constructor
  · rintro ⟨v, hv, e⟩
    obtain rfl : (v, d v) = s := e
    exact ⟨hv, rfl⟩
  · rintro ⟨h1, h2⟩
    exact ⟨s.1, h1, Prod.ext rfl h2⟩

/-- The labels and the disks are read from the weighted fillings. -/
theorem labels (S : Cut γ g h c Z m)
    (hW : ∀ k, W γ k (markMeasure (gapLabels m) (gapDisk γ h c m)) = W γ k (markMeasure (gapLabels m₁) (gapDisk γ h₁ c₁ m₁)))
    {v : ℝ≥0} (hv : v ∈ gapLabels m) : v ∈ gapLabels m₁ ∧ gapDisk γ h₁ c₁ m₁ v = gapDisk γ h c m v := by
  obtain ⟨k, hk⟩ := exists_nat_ge v
  have h1 : wt γ (v, gapDisk γ h c m v) ≠ 0 := by
    rw [S.wt_eq hv]
    exact ENNReal.coe_ne_zero.2 (tsub_pos_of_lt hv).ne'
  have h2 := (atom γ (gapLabels m) (gapDisk γ h c m) k (v, gapDisk γ h c m v) hk).2 ⟨h1, hv, rfl⟩
  rw [hW k] at h2
  exact ((atom γ _ _ k _ hk).1 h2).2

/-- **The path is determined.** -/
theorem same (hthin : 2 < γ ^ 2) (S : Cut γ g h c Z m) (S₁ : Cut γ g h₁ c₁ Z₁ m₁) (hp : ∀ v, Z (invR m v) = Z₁ (invR m₁ v))
    (hW : ∀ k, W γ k (markMeasure (gapLabels m) (gapDisk γ h c m)) = W γ k (markMeasure (gapLabels m₁) (gapDisk γ h₁ c₁ m₁))) (t : ℝ≥0) :
    Z t = Z₁ t := by
  have hl : gapLabels m₁ = gapLabels m := Subset.antisymm (fun v hv => (S₁.labels (fun k => (hW k).symm) hv).1) fun v hv => (S.labels hW hv).1
  have hdur : ∀ v ∈ gapLabels m, invR m₁ v - invL m₁ v = invR m v - invL m v := fun v hv => by
    obtain ⟨h1, h2⟩ := S.labels hW hv
    have h3 := S₁.wt_eq h1
    rw [h2, S.wt_eq hv] at h3
    exact (ENNReal.coe_injective h3).symm
  have hR : ∀ v, invR m₁ v = invR m v := fun v => by
    have h1 := S₁.life v
    rw [hl] at h1
    have h2 : (fun w : {w // w ∈ gapLabels m ∧ w ≤ v} => ((invR m₁ w - invL m₁ w : ℝ≥0) : ℝ)) =
        fun w : {w // w ∈ gapLabels m ∧ w ≤ v} => ((invR m w - invL m w : ℝ≥0) : ℝ) := funext fun w => by rw [hdur w w.2.1]
    rw [h2] at h1
    exact NNReal.coe_injective (h1.unique (S.life v))
  have hL : ∀ v ∈ gapLabels m, invL m₁ v = invL m v := fun v hv => by
    have h1 := hdur v hv
    have h2 : invL m₁ v ≤ invR m v := hR v ▸ (show v ∈ gapLabels m₁ by rw [hl]; exact hv).le
    rw [hR v] at h1
    exact (tsub_right_inj h2 (show invL m v < invR m v from hv).le).1 h1
  obtain ⟨h1, h2⟩ := mem_level S.clock t
  set v := m t
  have hend : Z (invR m v) = Z₁ (invR m v) := by rw [hp v, hR v]
  by_cases hv : v ∈ gapLabels m
  · have T := S.timed hv
    have hg := S.gap hv
    obtain ⟨h3, h4⟩ := S.labels hW hv
    have T₁ := S₁.timed h3
    have hg₁ := S₁.gap h3
    rw [h4, hR v, hL v hv] at T₁
    rw [hR v, hL v hv] at hg₁
    have hlt : ((invL m v : ℝ≥0) : ℝ) < (invR m v : ℝ≥0) := by exact_mod_cast hg.lt
    have key : ∀ u : ℝ, u ∈ Ioc ((invL m v : ℝ≥0) : ℝ) (invR m v : ℝ≥0) → Z u - Z (invL m v : ℝ≥0) = Z₁ u - Z₁ (invL m v : ℝ≥0) := by
      have h5 : EqOn (fun u => Z u - Z (invL m v : ℝ≥0)) (fun u => Z₁ u - Z₁ (invL m v : ℝ≥0))
          (closure (Ioo ((invL m v : ℝ≥0) : ℝ) (invR m v : ℝ≥0))) :=
        EqOn.closure (fun u hu => S.good.gap_same hthin S₁.good hg hg₁ T T₁ hu.1 hu.2) (S.good.cont.sub continuous_const)
          (S₁.good.cont.sub continuous_const)
      rw [closure_Ioo hlt.ne] at h5
      exact fun u hu => h5 ⟨hu.1.le, hu.2⟩
    have hstart : Z (invL m v : ℝ≥0) = Z₁ (invL m v : ℝ≥0) := by
      have h5 := key _ ⟨hlt, le_rfl⟩
      rw [hend] at h5
      exact sub_right_injective h5
    rcases eq_or_lt_of_le h1 with e | e
    · rw [← e]; exact hstart
    · have h5 := key t ⟨by exact_mod_cast e, by exact_mod_cast h2⟩
      rw [hstart] at h5
      exact sub_left_injective h5
  · have e : t = invR m v := le_antisymm h2 ((not_lt.1 hv).trans h1)
    rw [e]; exact hend

end Cut

/-! ### Right continuity of the inverse clock -/

theorem invR_right {F : Set ℝ≥0} (hc : IsClock F m) (v : ℝ≥0) : Tendsto (invR m) (𝓝[>] v) (𝓝 (invR m v)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with w hw using ha.trans_le (invR_mono hc (le_of_lt hw))
  · obtain ⟨b, hb, hba⟩ := exists_between ha
    have h1 : v < m b := not_le.1 fun h => absurd ((le_invR_iff hc).2 h) (not_le.2 hb)
    filter_upwards [Ioo_mem_nhdsGT h1] with w hw
    refine lt_of_le_of_lt (not_lt.1 fun h => ?_) hba
    exact absurd ((le_invR_iff hc).1 h.le) (not_le.2 hw.2)

/-- The retained path is known from a dense set of labels. -/
theorem retained_of_dense {F F₁ : Set ℝ≥0} (hc : IsClock F m) (hc₁ : IsClock F₁ m₁) (hZ : Continuous Z) (hZ₁ : Continuous Z₁) {ι : Type*}
    {q : ι → ℝ≥0} (hq : DenseRange q) (H : ∀ i, Z (invR m (q i)) = Z₁ (invR m₁ (q i))) (v : ℝ≥0) : Z (invR m v) = Z₁ (invR m₁ v) := by
  have h1 : v ∈ closure (Ioi v ∩ range q) :=
    closure_minimal (hq.open_subset_closure_inter isOpen_Ioi) isClosed_closure (by rw [closure_Ioi]; exact self_mem_Ici)
  have hn : (𝓝[Ioi v ∩ range q] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 h1
  have h2 : ∀ {Z : ℝ → ℝ × ℝ} {m : ℝ≥0 → ℝ≥0} {F : Set ℝ≥0}, IsClock F m → Continuous Z →
      Tendsto (fun w => Z (invR m w)) (𝓝[Ioi v ∩ range q] v) (𝓝 (Z (invR m v))) := fun hc hZ =>
    ((hZ.tendsto _).comp ((NNReal.continuous_coe.tendsto _).comp (invR_right hc v))).mono_left (nhdsWithin_mono _ inter_subset_left)
  refine tendsto_nhds_unique_of_eventuallyEq (h2 hc hZ) (h2 hc₁ hZ₁) ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  obtain ⟨i, rfl⟩ := hw.2
  exact H i

end MoT.S27UB
