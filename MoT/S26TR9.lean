import MoT.S26TR9D
import MoT.S26TR9E
import MoT.Sk26b
import MoT.S07EA
import MoT.S24N1D
import MoT.S24N6C
import MoT.S24N6D

/-!
# 26.Tr9, the coupling on increasing windows

Text `39-transfer.tex` 306-353, `eq:window`.

The process `futZ` is replaced by a good version (continuous paths, a filtration), the clock `m` of the simultaneous minima by the local time of this version,
which has the same paths because both are given by the count of gaps. Then `exists_coupling` (part D), and back: only the paths count (part B).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S26TR9

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26
open MoT.S02C9 (Mk)

/-! ## From the whitened data to the paths -/

section Paths

variable {Ω : Type} {σ ρ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {n : ℕ} {u R : ℝ≥0} {l : ℝ} {e : Mk} {q : Exper Ω}

theorem scaled_eq (t : ℝ≥0) : scaledPath σ ρ Z R q.1 t = whiten σ ρ (expPath Z R q t).swap := by
  show whiten σ ρ (Z (q.1.2 - R ^ 2 * t) q.1.1 - Z q.1.2 q.1.1) / ((R : ℝ) : ℂ) =
    whiten σ ρ ((R : ℝ)⁻¹ • (Z (q.1.2 - R ^ 2 * t) q.1.1 - Z q.1.2 q.1.1).swap).swap
  generalize Z (q.1.2 - R ^ 2 * t) q.1.1 - Z q.1.2 q.1.1 = z
  apply Complex.ext
  · rw [Complex.div_ofReal_re, Pf.S02_C0.whiten_re, Pf.S02_C0.whiten_re]
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [Complex.div_ofReal_im, Pf.S02_C0.whiten_im, Pf.S02_C0.whiten_im]
    simp only [Prod.fst_swap, Prod.snd_swap, Prod.smul_fst, smul_eq_mul]
    ring

theorem Near.eqOn (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (h : Near σ ρ ℓ Z n u R (l, Sk02x.swapMark e) q) :
    EqOn (expPath Z R q) e.1 (Icc u (e.2 - u)) := fun t ht => by
  have h1 := h.agree t ht
  rw [scaled_eq, S02CE.swapMark_apply] at h1
  exact Prod.swap_injective (whiten_inj hσ hρ h1)

theorem Near.dist_le (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (h : Near σ ρ ℓ Z n u R (l, Sk02x.swapMark e) q) (he : e.1 e.2 = (l, 0)) :
    ∀ v ∈ Icc (e.2 - u) e.2, dist (expPath Z R q v) (e.1 e.2) ≤ 2 * σ * (1 / ((n : ℝ) + 1)) := fun v hv => by
  have h1 := h.term v hv
  rw [scaled_eq, ← Pf.S02_C0.whiten_sub] at h1
  have h2 := (norm_le_whiten hσ hρ _).trans (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * σ))
  refine le_trans (le_of_eq ?_) h2
  rw [he, dist_eq_norm, Prod.norm_def, Prod.norm_def, max_comm]
  rfl

theorem Near.start_le (h : Near σ ρ ℓ Z n u R (l, e) q) (hf : Facts ℓ Z q) (hR : 0 < R) : expStart ℓ Z R q ≤ 1 / ((n : ℝ≥0) + 1) := by
  rw [expStart, div_le_iff₀ (by positivity), ← NNReal.coe_le_coe, NNReal.coe_sub hf.le]
  push_cast
  linarith [h.area, NNReal.coe_nonneg (tagOpen ℓ Z q)]

theorem Near.stop_mem (h : Near σ ρ ℓ Z n u R (l, e) q) (hf : Facts ℓ Z q) (hR : 0 < R) :
    e.2 - 1 / ((n : ℝ≥0) + 1) ≤ expStop ℓ Z R q ∧ expStop ℓ Z R q ≤ e.2 := by
  have hl : q.1.2 / R ^ 2 = e.2 := h.life
  have h2 : (0 : ℝ≥0) < R ^ 2 := by positivity
  refine ⟨tsub_le_iff_right.2 ?_, hl ▸ by unfold expStop; gcongr; exact tsub_le_self⟩
  have h3 : tagOpen ℓ Z q ≤ 1 / ((n : ℝ≥0) + 1) * R ^ 2 := by
    rw [← NNReal.coe_le_coe]
    push_cast
    have := NNReal.coe_le_coe.2 hf.le
    linarith [h.area]
  rw [← hl, expStop, div_le_iff₀ h2, add_mul, div_mul_cancel₀ _ h2.ne']
  exact tsub_le_iff_right.1 (tsub_le_tsub_left h3 _)

theorem Near.right_mem (h : Near σ ρ ℓ Z n u R (l, e) q) (hf : Facts ℓ Z q) (hR : 0 < R) :
    0 ≤ (bankY Z q.1 - tagY ℓ Z q) / R ∧ (bankY Z q.1 - tagY ℓ Z q) / R ≤ 1 / ((n : ℝ) + 1) := by
  have hR' : (0 : ℝ) < R := hR
  exact ⟨div_nonneg (sub_nonneg.2 hf.tagY_le) hR'.le, (div_le_iff₀ hR').2 (by linarith [h.length, hf.tagX_le])⟩

theorem Near.left_mem (h : Near σ ρ ℓ Z n u R (l, e) q) (hf : Facts ℓ Z q) (hR : 0 < R) :
    0 ≤ bankX Z q.1 / R ∧ bankX Z q.1 / R ≤ 1 / ((n : ℝ) + 1) := by
  have hR' : (0 : ℝ) < R := hR
  exact ⟨div_nonneg hf.nonneg hR'.le, (div_le_iff₀ hR').2 h.short⟩

end Paths

/-! ## The piece -/

open scoped Classical in
/-- **26.Tr9, the coupling**. -/
theorem n26_Tr9 : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → IGBlueprint.PlaneField} {ξ : Ω → IGBlueprint.Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0} [StandardBorelSpace Ω] (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {M : ℝ≥0}
    (hM : 0 < M) {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 M N),
    ∃ (R un : ℕ → ℝ≥0) (Q : Measure (Joint Ω)), IsCoupling P N ℓ m (futZ γ h ξ) R un Q := by
  intro γ σ Ω _ P h ξ ℓ m _ hγ hS hm M hM N hN
  have hk : 2 < γ ^ 2 ∧ γ ^ 2 < 4 := by
    have h0 : 0 < √(2 : ℝ) := Real.sqrt_pos.2 two_pos
    have h1 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt two_pos.le
    exact ⟨h1 ▸ pow_lt_pow_left₀ hγ.1 h0.le two_ne_zero, by nlinarith [hγ.1, hγ.2]⟩
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg _).trans_lt hγ.1, hγ.2⟩
  have hP := hS.coupled.prob
  have hNp := hN.prob
  have hσ := hS.pos
  have hZ0 := hS.bm
  have hp : expo (-Real.cos (π * γ ^ 2 / 4)) = 4 / γ ^ 2 := expo_eq ⟨by linarith [hk.1], hk.2.le⟩
  have hρ : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
    have h1 : π / 2 < π * γ ^ 2 / 4 := by nlinarith [Real.pi_pos, hk.1]
    have h2 : π * γ ^ 2 / 4 < π := by nlinarith [Real.pi_pos, hk.2]
    refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt h1 (by linarith)), ?_⟩
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) le_rfl h2
    rw [Real.cos_pi] at this
    linarith
  generalize -Real.cos (π * γ ^ 2 / 4) = ρ at hZ0 hp hρ
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  -- the law of the datum
  obtain ⟨hD, hDl⟩ := datum_law (Z := futZ γ h ξ) hσ hρ hZ0 hS.meas hS.clock
    (by rw [hp, show 4 / γ ^ 2 / 2 = 2 / γ ^ 2 by ring]; exact hS.count) hM hN
  -- a good version with its local time
  obtain ⟨Z1, 𝓕, hZ1, h𝓕1, hae1⟩ := Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ0
  obtain ⟨Z, hZ, h𝓕, hZc, hae2⟩ := Pf.S02_C5.exists_good_version hZ1 h𝓕1
  obtain ⟨⟨b0, b1⟩, m', hm'⟩ := Pf.S24_N1.simMin_localTime hσ hρ hZ h𝓕
  have hβ : 0 < 1 - expo ρ / 2 ∧ 1 - expo ρ / 2 ≤ 1 := ⟨b0, by linarith⟩
  have hpath : ∀ᵐ x ∂P, path Z x = path (futZ γ h ξ) x := by
    filter_upwards [hae1, hae2] with x h1 h2
    exact h2.symm.trans (funext h1)
  have hsame : ∀ᵐ x ∂P, Same m' m Z (futZ γ h ξ) x := by
    filter_upwards [hpath, hm'.gaps (by linarith), hm.count] with x h1 h2 h3
    refine ⟨S07E.clock_unique h2 ?_, h1⟩
    rw [h1, hp, show 1 - 4 / γ ^ 2 / 2 = 1 - 2 / γ ^ 2 by ring]
    exact h3
  -- the tagged bead
  have hfut : IsFuture γ P h ξ Z := hpath.mono fun x h1 t => congrFun h1 t
  obtain ⟨C, hC, H⟩ := S24N1D.labels_poisson γ hγ' hk.1
  obtain ⟨r, hr, hLB, hPo⟩ := H P h ξ hS.coupled hfut h𝓕 hβ hm'
  have hLi := hLB.mono fun _ h => h.1
  have hT := MoT.S24N6C.tagged_bead γ hγ' hk.1 hσ hρ hZ h𝓕 hβ hm' hr hLi hC hPo
  have hL := S24N6D.n24_N6b2 γ hγ' hσ hρ hZ h𝓕 hβ hm' hLi hT
  have hf := ae_facts (Pf.S02_C0.ae_eval_zero hZ) hm' (hT.inside.mono fun _ h => ⟨h.1, h.2.1⟩)
  obtain ⟨R, u, Q, hQ, hu, hR, hQ1, hQ2, hQf, hQn⟩ := exists_coupling hσ hρ hZ h𝓕 hβ hm' hZc hL hf hD hDl
  have hR0 : ∀ n, 0 < R n := fun n => lt_of_lt_of_le (by positivity) (hR n)
  have hone : Tendsto (fun n : ℕ => 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  have hone' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hQs : ∀ᵐ w ∂Q, ∀ n, Same m' m Z (futZ γ h ξ) (w.2 n).1.1 := ae_all_iff.2 fun n =>
    ae_of_ae_map (f := fun w : Joint Ω => w.2 n) ((measurable_pi_apply n).comp measurable_snd).aemeasurable (by
      rw [hQ2 n]; exact expLaw_ae hm' hsame _)
  have hend : ∀ w : Joint Ω, (datum ℓ (futZ γ h ξ) w.1).2.1 (datum ℓ (futZ γ h ξ) w.1).2.2 = (0, (datum ℓ (futZ γ h ξ) w.1).1) →
      (selMark ℓ (futZ γ h ξ) w).1 (selMark ℓ (futZ γ h ξ) w).2 = ((datum ℓ (futZ γ h ξ) w.1).1, 0) := fun w hw => by
    have h1 : ((selMark ℓ (futZ γ h ξ) w).1 (selMark ℓ (futZ γ h ξ) w).2).swap = (0, (datum ℓ (futZ γ h ξ) w.1).1) :=
      (S02CE.swapMark_apply _ _).symm.trans hw
    exact Prod.swap_injective h1
  refine ⟨R, u, Q, hQ, ⟨hR0, ?_, fun n => (hu n).1, ?_⟩, hQ1, fun n => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact tendsto_atTop_mono (fun n => le_self_add.trans (hR n)) tendsto_natCast_atTop_atTop
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hone (fun _ => zero_le) fun n => (hu n).2
  · rw [hQ2 n]; exact (expLaw_congr hm' hsame _).symm
  · filter_upwards [hQn] with w hw
    exact hw.2.mono fun n hn => hn.life
  · filter_upwards [hQn, hQs] with w hw hs
    refine hw.2.mono fun n hn => ?_
    rw [hend w hw.1.2, ← bankY_congr (hs n).2]
    exact hn.size
  · filter_upwards [hQn, hQs] with w hw hs
    refine hw.2.mono fun n hn => ?_
    rw [← expPath_congr (hs n).2]
    exact Near.eqOn hσ hρ' hn
  · filter_upwards [hQn, hQs] with w hw hs ε hε
    have h1 : Tendsto (fun n : ℕ => 2 * σ * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by simpa using hone'.const_mul (2 * σ)
    filter_upwards [hw.2, h1.eventually_lt_const hε] with n hn hlt v hv
    rw [← expPath_congr (hs n).2]
    exact (Near.dist_le hσ hρ' hn (hend w hw.1.2) v hv).trans_lt hlt
  · filter_upwards [hQf, hQs] with w hw hs n
    rw [← tagOpen_congr (hs n), ← tagClose_congr (hs n), ← (hs n).2]
    exact ⟨(hw n).gap, (hw n).le⟩
  · filter_upwards [hQn, hQs, hQf] with w hw hs hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hone (.of_forall fun _ => zero_le) (hw.2.mono fun n hn => ?_)
    rw [expStart, ← tagClose_congr (hs n)]
    exact Near.start_le hn (hf n) (hR0 n)
  · filter_upwards [hQn, hQs, hQf] with w hw hs hf
    have h1 : Tendsto (fun n : ℕ => (selMark ℓ (futZ γ h ξ) w).2 - 1 / ((n : ℝ≥0) + 1)) atTop (𝓝 (selMark ℓ (futZ γ h ξ) w).2) := by
      simpa using tendsto_const_nhds.sub hone
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds (hw.2.mono fun n hn => ?_) (hw.2.mono fun n hn => ?_) <;>
      rw [expStop, ← tagOpen_congr (hs n)]
    · exact (Near.stop_mem hn (hf n) (hR0 n)).1
    · exact (Near.stop_mem hn (hf n) (hR0 n)).2
  · filter_upwards [hQn, hQs, hQf] with w hw hs hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hone' (hw.2.mono fun n hn => ?_) (hw.2.mono fun n hn => ?_) <;>
      rw [← bankY_congr (hs n).2, ← tagY_congr (hs n)]
    · exact (Near.right_mem hn (hf n) (hR0 n)).1
    · exact (Near.right_mem hn (hf n) (hR0 n)).2
  · filter_upwards [hQn, hQs, hQf] with w hw hs hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hone' (hw.2.mono fun n hn => ?_) (hw.2.mono fun n hn => ?_) <;>
      rw [← bankX_congr (hs n).2]
    · exact (Near.left_mem hn (hf n) (hR0 n)).1
    · exact (Near.left_mem hn (hf n) (hR0 n)).2

end MoT.S26TR9
