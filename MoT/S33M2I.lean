import MoT.S33M2F
import MoT.S33M2D

/-!
# 33.M2, part I: depth and height in the blocks

In the block `k` the depth of a path lies between `k h` and `(k+1) h`; so the block is the integer part which `Sk33.Flip` compares.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M2

open MoT.Lev MoT.Pf.S27_F1

theorem leb_singleton (r : ℝ≥0) : leb {r} = 0 := by
  rcases eq_zero_or_pos r with rfl | hr
  · exact leb_singleton_zero
  · refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun δ hδ _ => ?_) zero_le
    rw [zero_add]
    refine (measure_mono (t := Ioc (r - min δ r) r) ?_).trans ?_
    · rintro _ rfl
      exact ⟨tsub_lt_self hr (lt_min hδ hr), le_rfl⟩
    · rw [leb_Ioc, tsub_tsub_cancel_of_le (min_le_right _ _)]
      exact_mod_cast min_le_left _ _

theorem ae_not_mem_countable {C : Set ℝ≥0} (hC : C.Countable) : ∀ᵐ t ∂leb, t ∉ C := by
  have : leb C = 0 := by
    rw [← biUnion_of_singleton C]
    exact (measure_biUnion_null_iff hC).2 fun r _ => leb_singleton r
  exact measure_eq_zero_iff_ae_notMem.1 this

theorem exists_below {w : ℝ≥0 → ℝ} (hw : Reg w) (r : ℝ≥0) (v : ℝ) : ∃ t, r ≤ t ∧ w t < v := by
  obtain ⟨n, hn⟩ := tk_top hw one_pos r
  obtain ⟨m, hm⟩ := exists_nat_gt (-v)
  have h1 := tk_val hw one_pos (max n m)
  refine ⟨tk 1 w (max n m), hn.trans ((tk_strict hw one_pos).monotone (le_max_left _ _)), ?_⟩
  rw [h1]
  have : (m : ℝ) ≤ (max n m : ℕ) := by exact_mod_cast le_max_right n m
  linarith

theorem pass_circle {x : ℝ≥0 → ℝ} (hx : Reg x) (r : ℝ≥0) (h : ℝ) : IsPass x r (Function.leftLim x r + h) (circleTime x r h) :=
  isPass (exists_below hx r _)

theorem leftLim_eq (x : ℝ≥0 → ℝ) (r : ℝ≥0) : Function.leftLim x r = x r - jump x r := by rw [jump]; ring

theorem le_infOn {x : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t) {m : ℝ} (h : ∀ u, s ≤ u → u ≤ t → m ≤ x u) : m ≤ infOn x s t :=
  le_csInf ⟨x s, s, ⟨le_rfl, hst⟩, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact h u hu.1 hu.2)

theorem infOn_le {x : ℝ≥0 → ℝ} {s t : ℝ≥0} {m : ℝ} (h : ∀ u, s ≤ u → u ≤ t → m ≤ x u) {u : ℝ≥0} (h1 : s ≤ u) (h2 : u ≤ t) :
    infOn x s t ≤ x u :=
  csInf_le ⟨m, by rintro _ ⟨u, hu, rfl⟩; exact h u hu.1 hu.2⟩ ⟨u, ⟨h1, h2⟩, rfl⟩

theorem blk_low {w : ℝ≥0 → ℝ} (hw : Reg w) {h : ℝ} (hh : 0 < h) {k : ℕ} {u : ℝ≥0} (h2 : u ≤ tk h w k) :
    ∀ s, 0 ≤ s → s ≤ u → -((k : ℝ) * h) ≤ w s := fun s _ hs => by
  rcases (hs.trans h2).eq_or_lt with rfl | hlt
  · exact (tk_val hw hh k).ge
  · exact (tk_pass hw k).low s zero_le hlt

theorem blk_bounds {w : ℝ≥0 → ℝ} (hw : Reg w) {h : ℝ} (hh : 0 < h) {k : ℕ} {u : ℝ≥0} (h1 : tk h w k < u) (h2 : u ≤ tk h w (k + 1)) :
    infOn w 0 u < -(k * h) ∧ -((k + 1 : ℕ) * h) ≤ infOn w 0 u := by
  have hl := blk_low hw hh h2
  refine ⟨?_, le_infOn zero_le hl⟩
  obtain ⟨s, -, h4, h5⟩ := (tk_pass hw k).dips _ (tsub_pos_of_lt h1)
  rw [add_tsub_cancel_of_le h1.le] at h4
  exact (infOn_le hl zero_le h4.le).trans_lt h5

theorem blk_strict {w : ℝ≥0 → ℝ} (hw : Reg w) {h : ℝ} {k : ℕ} (hL : Lc w (k * h)) {u : ℝ≥0} (h2 : u < tk h w k) :
    -(k * h) < infOn w 0 u := by
  rw [tk, LT_eq hw.cad] at h2
  obtain ⟨δ, hδ, h3⟩ := hL.low hw.cad h2
  exact (lt_add_of_pos_right _ hδ).trans_le (le_infOn zero_le fun s _ hs => h3 s hs)

theorem floor_line {N k : ℕ} (hN : 1 ≤ N) {a d : ℝ} (ha : 0 < a) (h1 : k * (a / N) ≤ d) (h2 : d < (k + 1 : ℕ) * (a / N)) :
    ⌊N * d / a⌋ = (k : ℤ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ ha]
    have := mul_le_mul_of_nonneg_left h1 hN'.le
    calc ((k : ℤ) : ℝ) * a = N * (k * (a / N)) := by push_cast; field_simp
      _ ≤ _ := this
  · rw [div_lt_iff₀ ha]
    have := mul_lt_mul_of_pos_left h2 hN'
    calc _ < N * ((k + 1 : ℕ) * (a / N)) := this
      _ = _ := by push_cast; field_simp

theorem floor_circle {N k : ℕ} (hN : 1 ≤ N) {l d : ℝ} (hl : 0 < l) (h1 : k * (l / N) < d) (h2 : d ≤ (k + 1 : ℕ) * (l / N)) :
    ⌊N * (l - d) / l⌋ = (N : ℤ) - 1 - k := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hl]
    have := mul_le_mul_of_nonneg_left h2 hN'.le
    have e : (N : ℝ) * ((k + 1 : ℕ) * (l / N)) = (k + 1) * l := by push_cast; field_simp
    rw [e] at this
    push_cast
    nlinarith
  · rw [div_lt_iff₀ hl]
    have := mul_lt_mul_of_pos_left h1 hN'
    have e : (N : ℝ) * (k * (l / N)) = k * l := by field_simp
    rw [e] at this
    push_cast
    nlinarith

/-- After the passage of its root the height on a circle is zero. -/
theorem height_zero {x : ℝ≥0 → ℝ} (hx : Reg x) {c t : ℝ≥0} (h : circleTime x c 0 ≤ t) : height x c t = 0 := by
  have hp := pass_circle hx c 0
  rw [add_zero] at hp
  have hct : c ≤ t := hp.le.trans h
  rw [height, ite_eq_right (not_lt.2 hct)]
  refine max_eq_right (sub_nonpos.2 ?_)
  obtain ⟨n, hn⟩ := tk_top hx one_pos t
  refine (infOn_le (m := -((n : ℝ) * 1)) (fun u _ hu => blk_low hx one_pos hn u zero_le hu) hp.le h).trans ?_
  refine (hp.val hx.cad hx.up ?_).le
  rw [leftLim_eq]; linarith [hx.up c]

/-- The time map keeps the times up to `S`, if the interval lies before `S` or after it. -/
theorem tmap_le_iff {N : ℕ} {h : ℝ} {z : ℝ≥0 → ℝ} {σ : ℝ≥0} (hw : Reg (aft z σ)) (hh : 0 < h) {S : ℝ≥0}
    (hS : σ ≤ S → σ + tk h (aft z σ) N ≤ S) (t : ℝ≥0) : tmap N h z σ t ≤ S ↔ t ≤ S := by
  have hm := (tk_strict hw hh).monotone
  rcases lt_or_ge t σ with h1 | h1
  · rw [tmap_before h1]
  obtain ⟨u, rfl⟩ := exists_add_of_le h1
  rcases lt_or_ge (tk h (aft z σ) N) u with h2 | h2
  · rw [tmap_after hw hh h2]
  · have h3 : tmap N h z σ (σ + u) ≤ σ + tk h (aft z σ) N := by
      rw [tmap_add]; gcongr; exact swp_le hm (tk_zero hw) h2
    constructor
    · intro h4
      refine (add_le_add_right h2 σ).trans (hS (le_trans ?_ h4))
      rw [tmap_add]; exact le_self_add
    · intro h4
      exact h3.trans (hS (le_self_add.trans h4))

end MoT.S33M2
