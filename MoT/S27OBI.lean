import MoT.S27OBEDef
import MoT.S27OBH
import MoT.ForTest
import MoT.S27OAB

/-!
# Piece 27.O1b, part I: a typical forested line is read right

On a typical forested line of side `s` the order `Bf s` is the order of the contour times (`bf_typical`, from the stack property), the clock gives the times
back (`tau_typical`, 27.F8), and `asm` gives the forest (`asm_typical`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S33P5A MoT.S33P3A MoT.Zip MoT.S27F6
open MoT.S27OA (Stack Clocked)

variable {γ p : ℝ} {s : Side} {A : Set (Measure (ℝ≥0 × ℝ))} {F : Forest γ s} {r t : ℝ≥0}

theorem fo_self : fo (only s F) s = F := by
  unfold fo only
  rw [Function.update_self]; rfl

theorem fo_other {e : Side} (h : e ≠ s) : fo (only s F) e = default := by
  unfold fo only
  rw [Function.update_of_ne h]; rfl

theorem Jm_only {q : Dsk} : q ∈ Jm (pa (fo (only s F))) ↔ q.1 = s ∧ q.2 ∈ jumps F.path := by
  obtain ⟨e, v⟩ := q
  show v ∈ jumps (fo (only s F) e).path ↔ e = s ∧ _
  by_cases h : e = s
  · subst h; rw [fo_self]; exact (and_iff_right rfl).symm
  · rw [fo_other h]; exact iff_of_false (no_jumps e v) fun h1 => h h1.1

theorem pa_only : pa (fo (only s F)) s = F.path := congrArg Forest.path fo_self

theorem nr_only (H : IsGoodPath F.path) (hr : r ∈ jumps F.path) : Nr (pa (fo (only s F))) (s, r) (s, t) ↔ r ≠ t ∧ 0 < height F.path r t := by
  show s = s ∧ height (pa (fo (only s F)) s) r t ∈ Ioo 0 (jump (pa (fo (only s F)) s) r) ↔ _
  rw [pa_only]
  constructor
  · rintro ⟨-, h1, h2⟩
    refine ⟨?_, h1⟩
    rintro rfl
    rw [height_self H] at h2
    exact lt_irrefl _ h2
  · rintro ⟨h1, h2⟩
    exact ⟨rfl, h2, height_lt H hr h1⟩

theorem sel_only {a : ℝ≥0} : s.select (plc (pa (fo (only s F))) (s, a) (s, r) < plc (pa (fo (only s F))) (s, a) (s, t))
    (plc (pa (fo (only s F))) (s, a) (s, t) < plc (pa (fo (only s F))) (s, a) (s, r)) ↔ height F.path a t < height F.path a r := by
  have h : ∀ v, plc (pa (fo (only s F))) (s, a) (s, v) = s.select (jump F.path a - height F.path a v) (height F.path a v) := fun v => by
    show s.select (jump (pa (fo (only s F)) s) a - height (pa (fo (only s F)) s) a v) (height (pa (fo (only s F)) s) a v) = _
    rw [pa_only]
  rw [h, h]
  cases s
  · exact sub_lt_sub_iff_left _
  · exact Iff.rfl

theorem bas_only : bas (pa (fo (only s F))) (s, r) = lineCoord F.path r := by
  show lineCoord (pa (fo (only s F)) s) r = _
  rw [pa_only]

theorem coord_mono (H : IsGoodPath F.path) (h : r ≤ t) : lineCoord F.path r ≤ lineCoord F.path t :=
  neg_le_neg (S27F6.inf_mono H le_rfl zero_le h)

/-- The order is the order of the contour times. -/
theorem bf_typical (H : IsGoodPath F.path) (hS : Stack F.path) (hr : r ∈ jumps F.path) (ht : t ∈ jumps F.path) :
    Bf s (pa (fo (only s F))) (s, r) (s, t) ↔ r < t := by
  unfold Bf
  rw [bas_only, bas_only, nr_only H hr]
  constructor
  · rintro (h | ⟨-, ⟨h1, h2⟩ | ⟨⟨e, a⟩, ha, h1, h2, h3⟩⟩)
    · by_contra h1
      exact h.not_ge (coord_mono H (not_lt.1 h1))
    · by_contra h3
      rw [height_before (lt_of_le_of_ne (not_lt.1 h3) h1.symm)] at h2
      exact lt_irrefl _ h2
    · obtain ⟨rfl, ha'⟩ := Jm_only.1 ha
      rw [nr_only H ha'] at h1 h2
      rw [sel_only] at h3
      by_contra h4
      have h5 : a ≤ t := not_lt.1 fun h => by have := h2.2; rw [height_before h] at this; exact lt_irrefl _ this
      rw [height_after h5, height_after (h5.trans (not_lt.1 h4))] at h3
      exact (max_le_max_right 0 (sub_le_sub_right (S27F6.inf_mono H le_rfl h5 (not_lt.1 h4)) _)).not_gt h3
  · intro h
    rcases hS r hr t ht h with h1 | h1 | ⟨a, ha, h1, h2, h3⟩
    · exact Or.inl h1
    · exact Or.inr ⟨not_lt.2 (coord_mono H h.le), Or.inl ⟨h.ne, h1⟩⟩
    · exact Or.inr ⟨not_lt.2 (coord_mono H h.le), Or.inr ⟨(s, a), Jm_only.2 ⟨rfl, ha⟩, (nr_only H ha).2 ⟨h1.ne, h2.trans h3⟩,
        (nr_only H ha).2 ⟨(h1.trans h).ne, h2⟩, sel_only.2 h3⟩⟩

/-- The clock gives the times. -/
theorem tau_typical (hp : 1 < p ∧ p < 2) (H : IsGoodPath F.path) (hS : Stack F.path) (hC : Clocked p F.path) (ht : t ∈ jumps F.path) :
    tau p s (pa (fo (only s F))) (s, t) = t := by
  have hc : 0 < p / cStable p := div_pos (by linarith [hp.1]) (cStable_pos hp)
  have h1 : ∀ n : ℕ, cnt p s (pa (fo (only s F))) (s, t) n =
      ENNReal.ofReal (p / cStable p * ((1 / 2 : ℝ) ^ n) ^ p * ({r | r ≤ t ∧ (1 / 2 : ℝ) ^ n < jump F.path r}.ncard : ℝ)) := fun n => by
    have hn : (0 : ℝ) < (1 / 2) ^ n := by positivity
    set S := {r | r ≤ t ∧ (1 / 2 : ℝ) ^ n < jump F.path r} with hSd
    have hfin : S.Finite := (Pf.S27_F1.finite_jumps H.cadlag hn t).subset fun r hr => ⟨hr.1, hr.2.trans_le (le_abs_self _)⟩
    let φ : jumps F.path ≃ Jm (pa (fo (only s F))) := ⟨fun v => ⟨(s, v), Jm_only.2 ⟨rfl, v.2⟩⟩, fun q => ⟨q.1.2, (Jm_only.1 q.2).2⟩, fun _ => rfl,
      fun q => Subtype.ext (Prod.ext (Jm_only.1 q.2).1.symm rfl)⟩
    have h2 : (∑' q' : Jm (pa (fo (only s F))), if (Bf s (pa (fo (only s F))) q' (s, t) ∨ (q' : Dsk) = (s, t)) ∧ (1 / 2 : ℝ) ^ n < siz (pa (fo (only s F))) q'
        then (1 : ℝ≥0∞) else 0) = ∑' v : jumps F.path, S.indicator 1 (v : ℝ≥0) := by
      rw [← φ.tsum_eq]
      refine tsum_congr fun v => ?_
      have h3 : ((Bf s (pa (fo (only s F))) (φ v) (s, t) ∨ (φ v : Dsk) = (s, t)) ∧ (1 / 2 : ℝ) ^ n < siz (pa (fo (only s F))) (φ v)) ↔ (v : ℝ≥0) ∈ S := by
        show ((Bf s (pa (fo (only s F))) (s, v) (s, t) ∨ (s, (v : ℝ≥0)) = (s, t)) ∧ (1 / 2 : ℝ) ^ n < jump (pa (fo (only s F)) s) v) ↔ _
        rw [bf_typical H hS v.2 ht, pa_only, Prod.mk_right_inj, ← le_iff_lt_or_eq]
        exact Iff.rfl
      simp only [h3, indicator_apply, Pi.one_apply]
    have h4 : S ⊆ jumps F.path := fun r hr => hn.trans hr.2
    rw [cnt, h2, tsum_subtype (jumps F.path) (S.indicator 1), indicator_indicator, inter_eq_right.2 h4, ← tsum_subtype S (1 : ℝ≥0 → ℝ≥0∞)]
    have h5 : (∑' x : S, (1 : ℝ≥0 → ℝ≥0∞) x) = ENNReal.ofReal (S.ncard : ℝ) := by
      have := hfin.fintype
      rw [tsum_fintype, ENNReal.ofReal_natCast, Set.ncard_eq_toFinset_card']
      simp
    rw [h5, ← ENNReal.ofReal_mul (by positivity)]
  have h2 : Tendsto (cnt p s (pa (fo (only s F))) (s, t)) atTop (𝓝 (ENNReal.ofReal t)) := by
    have h3 : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), Eventually.of_forall fun n => by
        show (0 : ℝ) < _; positivity⟩
    exact ((ENNReal.continuous_ofReal.tendsto _).comp ((hC.1 t).comp h3)).congr fun n => (h1 n).symm
  rw [tau, h2.limsup_eq, ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]

theorem asm_typical (hγ : Range γ) (hA : GoodSet γ A) (H : IsGoodPath F.path) (hS : Stack F.path) (hC : Clocked (pIdx γ) F.path)
    (h1 : F.path = pth γ (markMeasure (jumps F.path) (jump F.path))) (h2 : markMeasure (jumps F.path) (jump F.path) ∈ A) :
    asm s hA (fo (only s F)) = F := by
  have hp : 1 < pIdx γ ∧ pIdx γ < 2 := index_range hγ
  have hl : tsl (pIdx γ) s (pa (fo (only s F))) = markMeasure (jumps F.path) (jump F.path) := by
    let φ : jumps F.path ≃ Jm (pa (fo (only s F))) := ⟨fun v => ⟨(s, v), Jm_only.2 ⟨rfl, v.2⟩⟩, fun q => ⟨q.1.2, (Jm_only.1 q.2).2⟩, fun _ => rfl,
      fun q => Subtype.ext (Prod.ext (Jm_only.1 q.2).1.symm rfl)⟩
    refine Measure.ext fun B hB => ?_
    rw [tsl, markMeasure, Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← φ.tsum_eq]
    refine tsum_congr fun v => ?_
    show Measure.dirac (tau (pIdx γ) s (pa (fo (only s F))) (s, v), jump (pa (fo (only s F)) s) v) B = _
    rw [tau_typical hp H hS hC v.2, pa_only]
  have h3 : tsl (pIdx γ) s (pa (fo (only s F))) ∈ A := by rw [hl]; exact h2
  have hy : pth γ (tsl (pIdx γ) s (pa (fo (only s F)))) = F.path := by rw [hl, ← h1]
  have h4 : asm s hA (fo (only s F)) = ⟨pth γ (tsl (pIdx γ) s (pa (fo (only s F)))), rdD (pIdx γ) s (fo (only s F)), fun _ hv => rdD_off (hA.2 _ h3).2 hv⟩ :=
    dite_eq_left h3
  rw [h4]
  refine S33P5A.forest_ext hy (funext fun v => ?_)
  show rdD (pIdx γ) s (fo (only s F)) v = F.disk v
  by_cases hv : v ∈ jumps F.path
  · have h5 := rdD_at (F := fo (only s F)) (y := F.path) hl (q := (s, v)) (Jm_only.2 ⟨rfl, hv⟩)
    rw [tau_typical hp H hS hC hv] at h5
    rw [h5]
    show (fo (only s F) s).disk v = _
    rw [fo_self]
  · rw [rdD_off hl hv, F.off v hv]

end MoT.S27OB
