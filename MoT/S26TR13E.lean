import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S26TR13D
import MoT.Sk26tDef

/-!
# 26.Tr13, part E: the limit along one sample of the coupling

`y k` are the experiments along a subsequence, `q' k` the timed disks of their tagged beads; `e = (e,ζ)` is the mark of the selected gap, `q` its timed disk. Links of `e` are
links of `e_n`, so of the tagged bead (`core_links`); a suffix minimum of `e` at the level `v` is a record of the prefix, and there the tagged bead has the remaining length
`v + o(1)` (`core_tail`, `core_pos`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For
open MoT.S02C9 (Mk)

/-- What is used of the coupling along the subsequence. -/
structure Along {Ω : Type} (γ : ℝ) (m : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (e : Mk) (q : TDisk) (R un : ℕ → ℝ≥0) (y : ℕ → Exper Ω) (zz : ℕ → ℝ → ℝ × ℝ)
    (q' : ℕ → TDisk) : Prop where
  pos : ∀ k, 0 < R k
  path : ∀ k, ∀ t : ℝ≥0, Z t (y k).1.1 = zz k t
  life : ∀ᶠ k in atTop, (y k).1.2 / R k ^ 2 = e.2
  agree : ∀ᶠ k in atTop, EqOn (expPath Z (R k) (y k)) e.1 (Icc (un k) (e.2 - un k))
  term : ∀ ε > 0, ∀ᶠ k in atTop, ∀ u ∈ Icc (e.2 - un k) e.2, dist (expPath Z (R k) (y k) u) (e.1 e.2) < ε
  lt : ∀ k, Sk24.tagOpen m Z (y k) < Sk24.tagClose m Z (y k)
  le : ∀ k, Sk24.tagClose m Z (y k) ≤ (y k).1.2
  window : Tendsto un atTop (𝓝 0)
  start : Tendsto (fun k => expStart m Z (R k) (y k)) atTop (𝓝 0)
  stop : Tendsto (fun k => expStop m Z (R k) (y k)) atTop (𝓝 e.2)
  links : ∀ k i, ∀ u v : ℝ≥0, (u : ℝ) ≤ (R k : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z (y k) - Sk24.tagOpen m Z (y k)) →
    (v : ℝ) ≤ (R k : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z (y k) - Sk24.tagOpen m Z (y k)) →
    ((Sk24.tagClose m Z (y k) - (R k : ℝ) ^ 2 * u : ℝ), (Sk24.tagClose m Z (y k) - (R k : ℝ) ^ 2 * v : ℝ)) ∈ treeRel (fun t => coord i (zz k t)) →
      (q' k).2 u = (q' k).2 v
  curve : ∀ u : ℝ≥0, u ≤ e.2 → Tendsto (fun k => tagCurve m Z (R k) (y k) (q' k) u) atTop (𝓝 (q.curve u))
  half : ∀ u : ℝ≥0, u ≤ e.2 → q.2 u ∈ closure half
  half' : ∀ k, ∀ u : ℝ≥0, (u : ℝ) ≤ (R k : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z (y k) - Sk24.tagOpen m Z (y k)) → (q' k).2 u ∈ closure IGBlueprint.half

variable {Ω : Type} {γ : ℝ} {m : ℝ≥0 → Ω → ℝ≥0} {Z : ℝ≥0 → Ω → ℝ × ℝ} {e : Mk} {q : TDisk} {R un : ℕ → ℝ≥0} {y : ℕ → Exper Ω} {zz : ℕ → ℝ → ℝ × ℝ}
  {q' : ℕ → TDisk}

namespace Along

variable (H : Along γ m Z e q R un y zz q')
include H

/-- An interior time is inside the bead and inside the window. -/
theorem mid {u : ℝ≥0} (h0 : 0 < u) (h1 : u < e.2) :
    ∀ᶠ k in atTop, (expStart m Z (R k) (y k) < u ∧ u < expStop m Z (R k) (y k)) ∧ u ∈ Icc (un k) (e.2 - un k) := by
  have h2 : Tendsto (fun k => e.2 - un k) atTop (𝓝 e.2) := by simpa using tendsto_const_nhds.sub H.window
  filter_upwards [H.start.eventually_lt_const h0, H.stop.eventually_const_lt h1, H.window.eventually_lt_const h0, h2.eventually_const_lt h1]
    with k a1 a2 a3 a4
  exact ⟨⟨a1, a2⟩, a3.le, a4.le⟩

omit H in
theorem tag_apply (k : ℕ) (u : ℝ≥0) : tagCurve m Z (R k) (y k) (q' k) u = cayley ((q' k).2 (u - expStart m Z (R k) (y k))) := rfl

omit H in
theorem curve_apply (u : ℝ≥0) : q.curve u = cayley (q.2 u) := by
  show cayley (q.2 (u : ℝ).toNNReal) = _
  rw [Real.toNNReal_coe]

theorem core_links (i : Side) {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t) (ht : t < e.2) (he : coord i (e.1 s) = coord i (e.1 t))
    (hmin : ∀ w ∈ Icc s t, coord i (e.1 s) ≤ coord i (e.1 w)) : q.2 s = q.2 t := by
  have h1 : ∀ᶠ k in atTop, tagCurve m Z (R k) (y k) (q' k) s = tagCurve m Z (R k) (y k) (q' k) t := by
    filter_upwards [H.mid hs (hst.trans_lt ht), H.mid (hs.trans_le hst) ht, H.life, H.agree] with k ⟨⟨a1, a2⟩, a3⟩ ⟨⟨b1, b2⟩, b3⟩ hl ha
    obtain ⟨-, c2, c3⟩ := tag_time (H.pos k) (H.lt k) (H.le k) a1 a2
    obtain ⟨-, d2, d3⟩ := tag_time (H.pos k) (H.lt k) (H.le k) b1 b2
    have h2 := exp_link (H.path k) (H.pos k) i hst (hl ▸ ht.le) (by rw [ha a3, ha b3]; exact he) fun w hw => by
      rw [ha a3, ha ⟨a3.1.trans hw.1, hw.2.trans b3.2⟩]; exact hmin w hw
    rw [← c3, ← d3] at h2
    rw [tag_apply, tag_apply, H.links k i.opp _ _ c2.le d2.le h2]
  have h3 := tendsto_nhds_unique ((H.curve s (hst.trans ht.le)).congr' h1) (H.curve t ht.le)
  rw [curve_apply, curve_apply] at h3
  exact S26F.cayley_inj (H.half s (hst.trans ht.le)) (H.half t ht.le) h3

/-- **The position in the bead**: at a suffix minimum of the level `v` the tagged bead is on the line, with the length tending to `v` beyond. -/
theorem core_tail (hrec : ∀ k, (zz k (y k).1.2).2 ≤ (zz k (Sk24.tagClose m Z (y k))).2) (hopen : ∀ k, (zz k (Sk24.tagOpen m Z (y k))).2 ≤ 0)
    (hright : Tendsto (fun k => (Sk24.bankY Z (y k).1 - Sk24.tagY m Z (y k)) / R k) atTop (𝓝 0))
    (hpos : ∀ᶠ k in atTop, ∀ u : ℝ≥0, 0 < u → (u : ℝ) < (R k : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z (y k) - Sk24.tagOpen m Z (y k)) →
      (∀ w ∈ Icc 0 (Sk24.tagClose m Z (y k) - (R k : ℝ) ^ 2 * u : ℝ), (zz k (Sk24.tagClose m Z (y k) - (R k : ℝ) ^ 2 * u)).2 ≤ (zz k w).2) →
      ∃ x, (q' k).2 u = realPt x ∧ rootLen γ (q' k).1 (Ioi x) =
        ENNReal.ofReal ((R k : ℝ)⁻¹ * ((zz k (Sk24.tagClose m Z (y k) - (R k : ℝ) ^ 2 * u)).2 - (zz k (Sk24.tagClose m Z (y k))).2)))
    {u : ℝ≥0} {v : ℝ} (hu : IsStop e .left u v) (hv : 0 < v) (hlt : v < coord .left (e.1 e.2)) :
    ∃ x : ℕ → ℝ, Tendsto (fun k => realPt (x k)) atTop (𝓝 (q.2 u)) ∧ Tendsto (fun k => (rootLen γ (q' k).1).real (Ioi (x k))) atTop (𝓝 v) := by
  obtain ⟨h0, h1, h2, h3⟩ := hu
  set δ : ℕ → ℝ := fun k => (R k : ℝ)⁻¹ * ((zz k (Sk24.tagClose m Z (y k))).2 - (zz k (y k).1.2).2) with hδ
  have hδ0 : Tendsto δ atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hright (fun k => ?_) fun k => ?_
    · exact mul_nonneg (inv_nonneg.2 (R k).2) (sub_nonneg.2 (hrec k))
    · show _ ≤ (-(Z (y k).1.2 (y k).1.1).2 - ((Z (Sk24.tagOpen m Z (y k)) (y k).1.1).2 - (Z (Sk24.tagClose m Z (y k)) (y k).1.1).2)) / (R k : ℝ)
      rw [H.path, H.path, H.path, div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith [hopen k]) (inv_nonneg.2 (R k).2)
  have key : ∀ᶠ k in atTop, ∃ x, (q' k).2 (u - expStart m Z (R k) (y k)) = realPt x ∧ (rootLen γ (q' k).1).real (Ioi x) = max (v - δ k) 0 := by
    filter_upwards [H.mid h0 h1, H.life, H.agree, H.term _ (sub_pos.2 hlt), hpos] with k ⟨⟨a1, a2⟩, a3⟩ hl ha ht hp
    obtain ⟨c1, c2, c3⟩ := tag_time (H.pos k) (H.lt k) (H.le k) a1 a2
    have hR' : (0 : ℝ) < R k := by exact_mod_cast H.pos k
    have g1 := exp_min (H.path k) (H.pos k) .left (s := u) (t := (y k).1.2 / R k ^ 2) (hl ▸ h1.le) le_rfl fun w hw => by
      rw [ha a3, h2]
      rcases le_total w (e.2 - un k) with g | g
      · rw [ha ⟨a3.1.trans hw.1, g⟩]; exact h3 w ⟨hw.1, hl ▸ hw.2⟩
      · have g2 := ht w ⟨g, hl ▸ hw.2⟩
        have g3 : |coord .left (expPath Z (R k) (y k) w) - coord .left (e.1 e.2)| ≤ dist (expPath Z (R k) (y k) w) (e.1 e.2) := by
          rw [Prod.dist_eq]; exact le_max_left _ _
        linarith [(abs_le.1 (g3.trans g2.le)).1]
    have g4 : (((y k).1.2 : ℝ) - (R k : ℝ) ^ 2 * (((y k).1.2 / R k ^ 2 : ℝ≥0) : ℝ)) = 0 := by push_cast; field_simp; ring
    rw [g4] at g1
    obtain ⟨x, hx1, hx2⟩ := hp _ c1 c2 (by rw [c3]; exact g1)
    refine ⟨x, hx1, ?_⟩
    rw [measureReal_def, hx2, ENNReal.toReal_ofReal', c3]
    congr 1
    have g5 := exp_coord (H.path k) (H.pos k) .left (w := u) (hl ▸ h1.le)
    rw [ha a3, h2] at g5
    change v = _ * ((zz k _).2 - (zz k _).2) at g5
    rw [g5, hδ]
    ring
  have hx : ∀ k, ∃ x, (∃ x, (q' k).2 (u - expStart m Z (R k) (y k)) = realPt x ∧ (rootLen γ (q' k).1).real (Ioi x) = max (v - δ k) 0) →
      (q' k).2 (u - expStart m Z (R k) (y k)) = realPt x ∧ (rootLen γ (q' k).1).real (Ioi x) = max (v - δ k) 0 := fun k => by
    by_cases h : ∃ x, (q' k).2 (u - expStart m Z (R k) (y k)) = realPt x ∧ (rootLen γ (q' k).1).real (Ioi x) = max (v - δ k) 0
    · obtain ⟨x, hx⟩ := h; exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose x hx using hx
  refine ⟨x, ?_, ?_⟩
  · have h4 : Tendsto (fun k => (q' k).2 (u - expStart m Z (R k) (y k))) atTop (𝓝 (q.2 u)) := by
      refine cayley_lim (H.half u h1.le) ?_ ?_
      · filter_upwards [H.mid h0 h1] with k ⟨⟨a1, a2⟩, _⟩
        exact H.half' k _ (tag_time (H.pos k) (H.lt k) (H.le k) a1 a2).2.1.le
      · have := H.curve u h1.le
        rw [curve_apply] at this
        exact this
    exact h4.congr' (key.mono fun k hk => (hx k hk).1)
  · have h5 : Tendsto (fun k => max (v - δ k) 0) atTop (𝓝 v) := by
      have := (tendsto_const_nhds (x := v)).sub hδ0 |>.max (tendsto_const_nhds (x := (0 : ℝ)))
      rwa [sub_zero, max_eq_left hv.le] at this
    exact h5.congr' (key.mono fun k hk => (hx k hk).2.symm)

end Along

end MoT.S26TR13
