import MoT.S02CLN

/-!
# 2.coneLim: the cone excursion as a limit of transformed killed motions

New is existence for `ρ ≤ 0`, where the sector has an angle
  `≤ π/2` and the law is not given by the gaps of cone times. `coneExc_spec`: `coneExc σ ρ w` is this law.

Parts: A, B (runs of the killed motion, their end), C (exit density), D (limit at the vertex, `limit_form`), E (runs from the entrance density),
F, G (maximal inequality), H, I, J (inverse limit), K, L (fixed end point), M (all ages), N (scaling, transfer to the quadrant).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev InteractingSLE
open scoped NNReal ENNReal Real

namespace MoT.S02CL

open MoT.Pf.S02_C0

variable {σ ρ : ℝ} {w : ℝ × ℝ}

/-- The excursion law exists for every `-1 < ρ < 1`. -/
theorem exists_coneExc (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hw : w ∈ axes) : ∃ μ, IsConeExc σ ρ w μ := by
  obtain ⟨a, b⟩ := w
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : b = 0 := h2
    obtain ⟨μ, hμ⟩ := exists_coneExc_ray hσ hρ h1
    exact ⟨_, S02CE.coneExc_swap hσ hρ (.inr ⟨rfl, h1⟩) hμ⟩
  · obtain rfl : a = 0 := h1
    exact exists_coneExc_ray hσ hρ h2

open scoped Classical in
/-- **The excursion law exists and is unique**, for every `-1 < ρ < 1`. -/
theorem existsUnique_coneExc : ∀ {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes),
    ∃! μ, IsConeExc σ ρ w μ := by
  intro σ ρ hσ hρ w hw
  obtain ⟨μ, hμ⟩ := exists_coneExc hσ hρ hw
  exact ⟨μ, hμ, fun ν hν => S02CE.coneExc_unique hσ hρ hν hμ⟩

/-- `coneExc` is the excursion law. -/
theorem coneExc_spec (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hw : w ∈ axes) : IsConeExc σ ρ w (coneExc σ ρ w) := by
  have h := exists_coneExc hσ hρ hw
  rw [coneExc, dite_eq_left h]
  exact h.choose_spec

/-- The points of both axes are good end points. -/
lemma good_whiten (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hw : w ∈ axes) : GoodEnd (angle ρ) (whiten σ ρ w) := by
  have hθ := angle_mem hρ
  have h0 : ∀ {l : ℝ}, 0 < l → GoodEnd (angle ρ) (whiten σ ρ (0, l)) := fun {l} hl => by
    obtain ⟨hr, h⟩ := S24J.whiten_ray hσ hρ hl
    rw [h]
    exact good_ry hθ hr
  obtain ⟨a, b⟩ := w
  rcases hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain rfl : b = 0 := h2
    have h := (h0 h1).refl hθ (S02CE.whiten_axes_mem hσ hρ (.inr ⟨rfl, h1⟩))
    rwa [← S02CE.whiten_swap hσ hρ] at h
  · obtain rfl : a = 0 := h1
    exact h0 h2

open scoped Classical in
/-- **The excursion as a limit**: `S02CL.coneExc_limit`. -/
theorem coneExc_limit : ∀ {σ ρ : ℝ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {w : ℝ × ℝ} (hw : w ∈ axes) (s t : ℝ≥0) (hs : 0 < s)
    (Φ : C(ℝ≥0, ℂ) → ℝ≥0) (hΦ : Continuous Φ) (hb : ∃ C, ∀ x, Φ x ≤ C),
    Tendsto (fun y => killedInt (angle ρ) (s + t) y (fun x => Φ (window x s t) *
        ENNReal.ofReal (exitDens (expo ρ) (whiten σ ρ w) (x (s + t)) / exitDens (expo ρ) (whiten σ ρ w) y)))
      (𝓝[MoT.Lev.sector (angle ρ)] 0)
      (𝓝 (∫⁻ q, {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | s + t < q.2}.indicator
        (fun q => (Φ (window (fun u => whiten σ ρ (q.1 u)) s t) : ℝ≥0∞)) q ∂coneExc σ ρ w)) := by
  intro σ ρ hσ hρ w hw s t hs Φ hΦ hb
  have h := limit_form (angle_mem hρ) (good_whiten hσ hρ hw) (t := t) hs hΦ.measurable hb
  rw [(coneExc_spec hσ hρ hw).markov s t hs (fun x => Φ x) hΦ.measurable.coe_nnreal_ennreal]
  exact h

end MoT.S02CL
