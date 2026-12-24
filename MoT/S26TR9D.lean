import MoT.S26TR9C
import MoT.Pf.S26_Tr8

/-!
# 26.Tr9, part D: the coupling for a good version of the process

`exists_coupling`: `S26_Tr8.coupling_over_one_sample` for the data seen through the windows of `Good`, and Borel--Cantelli for the other errors. The data of the
actual sample enter only through a random mark `D` with the law `gapLaw`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real

namespace MoT.S26TR9

open MoT.Lev MoT.Sk24 MoT.Sk26
open MoT.S02C9 (Mk)
open QuantumZipper.TV (tvDist)

variable {Ω : Type} [mΩ : MeasurableSpace Ω]

/-- What holds for the tagged bead in every experiment. -/
structure Facts (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (q : Exper Ω) : Prop where
  gap : IsGap (simMin (path Z q.1.1)) (tagOpen ℓ Z q) (tagClose ℓ Z q)
  le : tagClose ℓ Z q ≤ q.1.2
  tagX_le : tagX ℓ Z q ≤ bankX Z q.1
  tagY_le : tagY ℓ Z q ≤ bankY Z q.1
  nonneg : 0 ≤ bankX Z q.1

/-- The experiment `q` is near to the mark `d = (l, (ε, ζ))`, in the units of the `n`-th experiment. -/
structure Near (σ ρ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) (n : ℕ) (u R : ℝ≥0) (d : ℝ × Mk) (q : Exper Ω) : Prop where
  life : q.1.2 / R ^ 2 = d.2.2
  size : bankY Z q.1 / R = d.1
  agree : ∀ t ∈ Icc u (d.2.2 - u), scaledPath σ ρ Z R q.1 t = whiten σ ρ (d.2.1 t)
  term : ∀ v ∈ Icc (d.2.2 - u) d.2.2, ‖scaledPath σ ρ Z R q.1 v - whiten σ ρ (0, d.1)‖ ≤ 1 / ((n : ℝ) + 1)
  area : (q.1.2 : ℝ) - ((tagClose ℓ Z q : ℝ) - tagOpen ℓ Z q) ≤ 1 / ((n : ℝ) + 1) * (R : ℝ) ^ 2
  length : (bankX Z q.1 - tagX ℓ Z q) + (bankY Z q.1 - tagY ℓ Z q) ≤ 1 / ((n : ℝ) + 1) * (R : ℝ)
  short : bankX Z q.1 ≤ 1 / ((n : ℝ) + 1) * (R : ℝ)

omit mΩ in
/-- The part of `Near` which comes from equal data. -/
theorem near_of_see {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {n : ℕ} {u R : ℝ≥0} {d : ℝ × Mk} {q : Exper Ω} (hc : Continuous (path Z q.1.1)) (hu : 0 < u)
    (h2 : 2 * u < d.2.2) (hn : d.2.2 ≤ (n : ℝ≥0) + 1) (h : see σ ρ (fun _ => u) (rEnd (steps n u) u) d = expSee σ ρ Z n u R q) :
    q.1.2 / R ^ 2 = d.2.2 ∧ bankY Z q.1 / R = d.1 ∧ ∀ t ∈ Icc u (d.2.2 - u), scaledPath σ ρ Z R q.1 t = whiten σ ρ (d.2.1 t) := by
  have h1 : d.1 = bankY Z q.1 / R := congrArg Prod.fst h
  have h3 : d.2.2 = q.1.2 / R ^ 2 := congrArg (fun x => x.2.1) h
  have h4 : ∀ j, (if rEnd (steps n u) u j < d.2.2 then window (fun t => whiten σ ρ (d.2.1 t)) u (rEnd (steps n u) u j - u) else 0) =
      if rEnd (steps n u) u j < q.1.2 / R ^ 2 then window (scaledPath σ ρ Z R q.1) u (rEnd (steps n u) u j - u) else 0 :=
    fun j => congrFun (congrArg (fun x => x.2.2) h) j
  refine ⟨h3.symm, h1.symm, fun t ht => (windows_agree hu h2 (hn.trans (le_steps n hu))
    ((Pf.S02_C0.continuous_whiten σ ρ).comp d.2.1.continuous) (S24N5B.continuous_scaledPath hc R) (fun j hj => ?_) t ht).symm⟩
  have := h4 j
  rwa [ite_eq_left hj, ite_eq_left (h3 ▸ hj)] at this

section Setting

variable {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}

omit [IsProbabilityMeasure P] in
/-- The facts on the tagged bead. -/
theorem ae_facts (h0 : ∀ᵐ ω ∂P, Z 0 ω = 0) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P)
    (hin : ∀ᵐ q ∂tagExp P ℓ Z, tagLab ℓ Z q ∈ gapLabels (path ℓ q.1.1) ∧ tagClose ℓ Z q ≤ q.1.2) : ∀ᵐ q ∂tagExp P ℓ Z, Facts ℓ Z q := by
  filter_upwards [hin, time_mem hℓ, tagExp_recPot (S24N6D.recPot_fst hℓ (h0.and hℓ.clock))] with q h1 h2 h3
  obtain ⟨hg, ⟨a1, a2⟩, a3, a4⟩ := tag_facts (z := path Z q.1.1) h3.1 h3.2 h1.1 h2 h1.2
  have b1 : (Z (tagOpen ℓ Z q) q.1.1).1 ≤ 0 := a1
  have b2 : (Z (tagOpen ℓ Z q) q.1.1).2 ≤ 0 := a2
  have b3 : (Z q.1.2 q.1.1).1 ≤ (Z (tagClose ℓ Z q) q.1.1).1 := a3
  have b4 : (Z q.1.2 q.1.1).2 ≤ (Z (tagClose ℓ Z q) q.1.1).2 := a4
  have b5 : (Z q.1.2 q.1.1).1 ≤ (Z 0 q.1.1).1 := (h2 0 zero_le).1
  rw [h3.1] at b5
  exact ⟨hg, h1.2, by unfold tagX bankX; linarith, by unfold tagY bankY; linarith, by unfold bankX; simpa using b5⟩

/-- **The coupling** for a process with continuous paths, over a sample with a mark `D` of the law `gapLaw`. -/
theorem exists_coupling [StandardBorelSpace Ω] (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (hβ : 0 < β ∧ β ≤ 1) (hℓ : IsLocalTime 𝓕 (fun ω => simMin (path Z ω)) Z β ℓ P) (hc : ∀ ω, Continuous (path Z ω)) (hL : TagLong P ℓ Z)
    (hfacts : ∀ᵐ q ∂tagExp P ℓ Z, Facts ℓ Z q) {N : Measure (Ω × ℝ≥0)} [IsProbabilityMeasure N] {D : Ω × ℝ≥0 → ℝ × Mk} (hD : AEMeasurable D N)
    (hDl : N.map D = gapLaw σ ρ) :
    ∃ (R u : ℕ → ℝ≥0) (Q : Measure (Joint Ω)), IsProbabilityMeasure Q ∧ (∀ n, 0 < u n ∧ u n ≤ 1 / ((n : ℝ≥0) + 1)) ∧
      (∀ n : ℕ, (n : ℝ≥0) + 1 ≤ R n) ∧ Q.map Prod.fst = N ∧ (∀ n, Q.map (fun w => w.2 n) = expLaw P ℓ Z (R n)) ∧
      (∀ᵐ w ∂Q, ∀ n, Facts ℓ Z (w.2 n)) ∧
      ∀ᵐ w ∂Q, (0 < (D w.1).2.2 ∧ (D w.1).2.1 (D w.1).2.2 = (0, (D w.1).1)) ∧ ∀ᶠ n in atTop, Near σ ρ ℓ Z n (u n) (R n) (D w.1) (w.2 n) := by
  choose u hu0 hu1 hG using exists_good hσ hρ hZ h𝓕 hβ hℓ hL
  choose R hR using fun n => (hG n).exists
  have hT : IsProbabilityMeasure (tagLaw P ℓ Z) := (MoT.S24BRA.n24_N4b hσ hρ hZ h𝓕 hβ hℓ).2.2.1
  have hp : ∀ n, IsProbabilityMeasure (expLaw P ℓ Z (R n)) := fun n => by
    have h1 : IsProbabilityMeasure (cond (tagLaw P ℓ Z) (longSide Z (R n))) := cond_isProbabilityMeasure (hR n).mass
    have h2 : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [expLaw_prod]; infer_instance
  let S : (n : ℕ) → ℝ × Mk → ℝ × ℝ≥0 × (Fin (steps n (u n)) → C(ℝ≥0, ℂ)) := fun n => see σ ρ (fun _ => u n) (rEnd (steps n (u n)) (u n))
  have hS : ∀ n, Measurable (S n) := fun n => measurable_see _ _ _ _
  have hsum : ∑' n, tvDist (N.map (S n ∘ hD.mk D)) ((expLaw P ℓ Z (R n)).map ((hR n).meas.mk _)) ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n, (2⁻¹ : ℝ≥0∞) ^ n) (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top)
      (ENNReal.tsum_le_tsum fun n => ?_)
    rw [← Measure.map_congr (hR n).meas.ae_eq_mk, ← Measure.map_map (hS n) hD.measurable_mk, ← Measure.map_congr hD.ae_eq_mk, hDl]
    exact (hR n).tv
  obtain ⟨Q, hQ, hQ1, hQ2, hQ3⟩ := Pf.S26_Tr8.coupling_over_one_sample (T := fun _ => Exper Ω) N (fun n => expLaw P ℓ Z (R n))
    (fun n => S n ∘ hD.mk D) (fun n => (hR n).meas.mk _) (fun n => (hS n).comp hD.measurable_mk) (fun n => (hR n).meas.measurable_mk) hsum
  have hm : ∀ n, Measurable fun w : Joint Ω => w.2 n := fun n => (measurable_pi_apply n).comp measurable_snd
  -- pulling back almost sure statements and small events
  have pull : ∀ {p : ℕ → Exper Ω → Prop}, (∀ n, ∀ᵐ q ∂expLaw P ℓ Z (R n), p n q) → ∀ᵐ w ∂Q, ∀ n, p n (w.2 n) := fun {p} h =>
    ae_all_iff.2 fun n => ae_of_ae_map (hm n).aemeasurable (by rw [hQ2 n]; exact h n)
  have pull1 : ∀ {p : Ω × ℝ≥0 → Prop}, (∀ᵐ x ∂N, p x) → ∀ᵐ w ∂Q, p w.1 := fun {p} h =>
    ae_of_ae_map measurable_fst.aemeasurable (by rw [hQ1]; exact h)
  have bc : ∀ {A : ℕ → Set (Exper Ω)}, (∀ n, expLaw P ℓ Z (R n) (A n) ≤ (2⁻¹ : ℝ≥0∞) ^ n) → ∀ᵐ w ∂Q, ∀ᶠ n in atTop, w.2 n ∉ A n := fun {A} h => by
    refine ae_eventually_notMem (μ := Q) (s := fun n => {w | w.2 n ∈ A n}) (ne_top_of_le_ne_top (b := ∑' n, (2⁻¹ : ℝ≥0∞) ^ n)
      (by rw [ENNReal.tsum_geometric_two]; exact ENNReal.ofNat_ne_top) (ENNReal.tsum_le_tsum fun n => ?_))
    refine le_trans ?_ (h n)
    rw [← hQ2 n]
    exact Measure.le_map_apply (hm n).aemeasurable _
  have hprops : ∀ᵐ x ∂N, 0 < (D x).2.2 ∧ (D x).2.1 (D x).2.2 = (0, (D x).1) := ae_of_ae_map hD (by rw [hDl]; exact gapLaw_props hσ hρ)
  have hu : Tendsto u atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) hu1
    exact tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0)
  refine ⟨R, u, Q, hQ, fun n => ⟨hu0 n, hu1 n⟩, fun n => (hR n).large, hQ1, hQ2, pull fun n => (expLaw_ac _).ae_le hfacts, ?_⟩
  filter_upwards [hQ3, pull1 hD.ae_eq_mk, pull fun n => (hR n).meas.ae_eq_mk, pull1 hprops, bc fun n => (hR n).term, bc fun n => (hR n).area,
    bc fun n => (hR n).length, bc fun n => (hR n).short] with w h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨h4, ?_⟩
  have e1 : ∀ᶠ n in atTop, 2 * u n < (D w.1).2.2 := by
    have : Tendsto (fun n => 2 * u n) atTop (𝓝 (2 * 0)) := hu.const_mul 2
    rw [mul_zero] at this
    exact this.eventually_lt_const h4.1
  have e2 : ∀ᶠ n : ℕ in atTop, (D w.1).2.2 ≤ (n : ℝ≥0) + 1 := by
    obtain ⟨k, hk⟩ := exists_nat_ge (D w.1).2.2
    filter_upwards [eventually_ge_atTop k] with n hn
    exact hk.trans ((Nat.cast_le.2 hn).trans le_self_add)
  filter_upwards [h1, h5, h6, h7, h8, e1, e2] with n g1 g5 g6 g7 g8 g9 g10
  have g : see σ ρ (fun _ => u n) (rEnd (steps n (u n)) (u n)) (D w.1) = expSee σ ρ Z n (u n) (R n) (w.2 n) := by
    rw [h3 n, h2]; exact g1
  obtain ⟨k1, k2, k3⟩ := near_of_see (hc _) (hu0 n) g9 g10 g
  refine ⟨k1, k2, k3, fun v hv => ?_, not_lt.1 g6, not_lt.1 g7, not_lt.1 g8⟩
  by_contra hlt
  exact g5 ⟨v, by rw [k1]; exact hv.1, by rw [k1]; exact hv.2, by rw [k2]; exact not_le.1 hlt⟩

end Setting

end MoT.S26TR9
