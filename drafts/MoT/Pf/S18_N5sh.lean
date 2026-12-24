/-
The walk from almost every point merges, at arbitrarily early times, with walks from a fixed countable set of points; its
contacts with another walk are therefore among the contacts of that walk with countably many walks.
-/
import MoT.Pf.S18_N5sg

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical Topology

namespace MoT.Pf.S18_N5s

/-- The points of the countable set. -/
def dpt (m : ℕ) : ℂ := TopologicalSpace.denseSeq ℂ m

/-- The contacts with a walk are among the contacts with walks which it joins arbitrarily early. -/
lemma contacts_subset {A B : Curve} {L : ℕ → Curve} {same : Prop} {S : Set ℕ} (hB : Thin B) (hL : ∀ m, Thin (L m))
    (h : ∀ δ > (0 : ℝ), ∃ m ∈ S, ∃ x ∈ B.tailPairs (L m), x.1 < δ) :
    contacts A B same ⊆ ⋃ m ∈ S, contacts A (L m) same := by
  rintro a ⟨ha, b, hb, hab, hne⟩
  obtain ⟨m, hm, ⟨p, q⟩, hx, hpb⟩ := h b hb.1
  obtain ⟨y, hy, -, -, hr⟩ := tail_later hB (hL m) hx (x := b) ⟨le_of_lt hpb, hb.2⟩
  refine mem_iUnion₂.2 ⟨m, hm, ha, y, hy.2.1, hab.trans hr.symm, fun hs => ?_⟩
  rw [← hy.2.2]
  exact hne hs

/-- An almost everywhere statement in a product may be read in the other order. -/
lemma ae_ae_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ]
    [SFinite ν] {Z : Set (α × β)} (hZ : NullMeasurableSet Z (μ.prod ν)) (h : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, (a, b) ∈ Z) :
    ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (a, b) ∈ Z := by
  obtain ⟨T, hTZ, hTm, hTe⟩ := hZ.exists_measurable_subset_ae_eq
  have hae : ∀ᵐ p ∂μ.prod ν, (p ∈ T ↔ p ∈ Z) := by
    filter_upwards [hTe] with p hp
    exact Iff.of_eq hp
  have h1 : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, ((a, b) ∈ T ↔ (a, b) ∈ Z) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hae)
  have h2 : ∀ᵐ b ∂ν, ∀ᵐ a ∂μ, (a, b) ∈ T := by
    filter_upwards [h, h1] with b hb hb1
    filter_upwards [hb, hb1] with a ha ha1
    exact ha1.2 ha
  have h3 : ∀ᵐ a ∂μ, ∀ᵐ b ∂ν, (a, b) ∈ T :=
    (Measure.ae_ae_comm (p := fun b a => (a, b) ∈ T) (hTm.preimage measurable_swap)).1 h2
  exact h3.mono fun a ha => ha.mono fun b hb => hTZ hb

variable {Ω : Type} [MeasurableSpace Ω]

/-- The walk from almost every point merges before time `q` with the walk from a point of the countable set. -/
lemma absorb_time (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (w0 : ℂ) (j : Side) {q : ℚ} (hq : 0 < q) (hq1 : q ≤ 1) :
    ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ∃ m, dpt m ≠ w0 ∧
      ∃ x ∈ (pwalk γ c w j).tailPairs (pwalk γ c (dpt m) j), x.1 < (q : ℝ) := by
  haveI := MoT.Pf.S18_N8.isProb_curve hγ
  set μ := curveLaw γ with hμ
  set Z : Set (Contour × ℂ) := {p | ∃ m, dpt m ≠ w0 ∧
    ∃ x ∈ (pwalk γ p.1 p.2 j).tailPairs (pwalk γ p.1 (dpt m) j), x.1 < (q : ℝ)} with hZ
  have hZm : NullMeasurableSet Z (μ.prod volume) := by
    set M : Set (Curve × Curve) := {p | ∃ x ∈ p.1.tailPairs p.2, x.1 < (q : ℝ)} with hM
    have hMm : MeasurableSet M := MoT.Pf.S18_N6.meas_exists_tail Prod.fst continuous_fst _
    have e : Z = ⋃ m ∈ {m | dpt m ≠ w0},
        (fun p : Contour × ℂ => (pwalk γ p.1 p.2 j, pwalk γ p.1 (dpt m) j)) ⁻¹' M := by
      ext p
      simp only [mem_iUnion, exists_prop]
      rfl
    rw [e]
    refine NullMeasurableSet.biUnion (to_countable _) fun m _ => ?_
    have hY : AEMeasurable (fun p : Contour × ℂ => (pwalk γ p.1 p.2 j, pwalk γ p.1 (dpt m) j)) (μ.prod volume) :=
      (MoT.Pf.S18_N5p.aemeasurable_walk γ hγ j).prodMk
        ((MoT.Pf.S18_N6.aemeasurable_walk γ hγ (dpt m) j).comp_fst)
    exact hY.nullMeasurableSet_preimage hMm
  have hfix : ∀ w : ℂ, ∀ᵐ c ∂μ, (c, w) ∈ Z := by
    intro w
    rw [ae_iff]
    refine nonpos_iff_eq_zero.1 (ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_)
    rw [zero_add]
    have hη2 : (0 : ℝ≥0∞) < (η : ℝ≥0∞) / 2 := ENNReal.half_pos (ENNReal.coe_ne_zero.2 hη.ne')
    obtain ⟨m, hm⟩ := ((tendsto_stays γ hγ w j hq hq1).eventually_lt_const hη2).exists
    obtain ⟨n, hn⟩ := ((tendsto_far γ hγ P h ξ hC j).eventually_lt_const hη2).exists
    set r : ℝ := 1 / ((m : ℝ) + 1) with hr
    have hr0 : 0 < r := by positivity
    set ε : ℝ := r / ((n : ℝ) + 1) with hε
    have hε0 : 0 < ε := by positivity
    have hfin : ({w, w0} : Set ℂ).Finite := (finite_singleton w0).insert w
    have hne : (Metric.ball w ε ∩ ({w, w0} : Set ℂ)ᶜ).Nonempty := by
      have hinf : (Metric.ball w ε).Infinite := infinite_of_mem_nhds w (Metric.ball_mem_nhds w hε0)
      exact (hinf.diff hfin).nonempty
    obtain ⟨M, hMb, hMn⟩ := (TopologicalSpace.denseRange_denseSeq ℂ).exists_mem_open
      (Metric.isOpen_ball.inter hfin.isClosed.isOpen_compl) hne
    change dpt M ∈ Metric.ball w ε at hMb
    change dpt M ∉ ({w, w0} : Set ℂ) at hMn
    rw [mem_insert_iff, mem_singleton_iff, not_or] at hMn
    have ha : dpt M - w ≠ 0 := sub_ne_zero.2 hMn.1
    have hna : 0 < ‖dpt M - w‖ := norm_pos_iff.2 ha
    have h2 : {c : Contour | (c, w) ∉ Z} ⊆
        {c | ¬ Near γ c w (dpt M) r j} ∪ {c | Stays (disc w r) q (pwalk γ c w j)} := by
      intro c hc
      by_contra hcon
      rw [mem_union, not_or] at hcon
      obtain ⟨hnear, hst⟩ := hcon
      obtain ⟨x, hx, hxU⟩ := not_not.1 hnear
      refine hc ⟨M, hMn.2, x, hx, lt_of_not_ge fun hge => hst fun a ha => hxU a ⟨ha.1, ha.2.trans hge⟩⟩
    have h3 : μ {c | ¬ Near γ c w (dpt M) r j} ≤ μ {c | ¬ Meets n (pwalk γ c 0 j, pwalk γ c 1 j)} := by
      have t1 := near_translate γ hγ w (dpt M - w) r j
      rw [add_sub_cancel] at t1
      refine t1.trans ((near_dil γ hγ ha r j).trans (measure_mono fun c hc hmeet => hc ?_))
      refine inU_of_meets hmeet ?_
      rw [le_div_iff₀ hna]
      have hlt : ‖dpt M - w‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hMb
      calc (n : ℝ) * ‖dpt M - w‖ ≤ ((n : ℝ) + 1) * ε :=
            mul_le_mul (by linarith) hlt.le (norm_nonneg _) (by positivity)
        _ = r := by rw [hε, mul_div_cancel₀ _ (by positivity : ((n : ℝ) + 1) ≠ 0)]
    refine (measure_mono h2).trans ((measure_union_le _ _).trans ?_)
    calc μ {c | ¬ Near γ c w (dpt M) r j} + μ {c | Stays (disc w r) q (pwalk γ c w j)}
        ≤ (η : ℝ≥0∞) / 2 + (η : ℝ≥0∞) / 2 := add_le_add (h3.trans hn.le) hm.le
      _ = η := ENNReal.add_halves _
  exact ae_ae_swap hZm (ae_of_all _ hfix)

/-- The walk from almost every point merges, arbitrarily early, with walks from the points of the countable set. -/
lemma absorb (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (w0 : ℂ) : ∀ᵐ c ∂curveLaw γ, ∀ᵐ w : ℂ, ∀ j : Side, ∀ δ > (0 : ℝ),
      ∃ m ∈ {m | dpt m ≠ w0}, ∃ x ∈ (pwalk γ c w j).tailPairs (pwalk γ c (dpt m) j), x.1 < δ := by
  have hs : ∀ j : Side, ∀ᵐ c ∂curveLaw γ, ∀ k : ℕ, ∀ᵐ w : ℂ, ∃ m, dpt m ≠ w0 ∧
      ∃ x ∈ (pwalk γ c w j).tailPairs (pwalk γ c (dpt m) j), x.1 < ((1 / ((k : ℚ) + 1) : ℚ) : ℝ) := by
    intro j
    refine ae_all_iff.2 fun k => absorb_time γ hγ P h ξ hC w0 j (by positivity) ?_
    rw [div_le_one (by positivity)]
    linarith [show (0 : ℚ) ≤ k from Nat.cast_nonneg k]
  filter_upwards [hs .left, hs .right] with c hl hr
  have key : ∀ j : Side, ∀ᵐ w : ℂ, ∀ k : ℕ, ∃ m, dpt m ≠ w0 ∧
      ∃ x ∈ (pwalk γ c w j).tailPairs (pwalk γ c (dpt m) j), x.1 < ((1 / ((k : ℚ) + 1) : ℚ) : ℝ) := by
    intro j
    refine ae_all_iff.2 fun k => ?_
    cases j
    · exact hl k
    · exact hr k
  filter_upwards [key .left, key .right] with w kl kr j δ hδ
  have kj : ∀ k : ℕ, ∃ m, dpt m ≠ w0 ∧
      ∃ x ∈ (pwalk γ c w j).tailPairs (pwalk γ c (dpt m) j), x.1 < ((1 / ((k : ℚ) + 1) : ℚ) : ℝ) := by
    cases j
    · exact kl
    · exact kr
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  obtain ⟨m, hm, x, hx, hxk⟩ := kj k
  refine ⟨m, hm, x, hx, hxk.trans (lt_of_eq_of_lt ?_ hk)⟩
  push_cast
  rfl

end MoT.Pf.S18_N5s
