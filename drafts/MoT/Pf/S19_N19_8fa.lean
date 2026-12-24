import MoT.Pf.S19_N19_8fo
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N48_3FinEnd
import IGBlueprint.Lib.N15_1Gt4
import IGBlueprint.Lib.N36_2FinScl
import IGBlueprint.Lib.N36_2FinFubRul

/-!
# 19.N19.8 (F): the chords which fill the beads

`Good b`: the curve `b` visits `∞` only at its end, `0` only at its start, and almost every real point once.
The space-filling chord at any parameter above `4` is good (given `n19_8_once`), goodness is a measurable
condition, and it is kept by dilations.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set IGBlueprint IGBlueprint.Lib.N36_2Fin

namespace MoT.Pf.S19_N19_8f

/-- The curve visits `∞` at its end only, `0` at its start only, and almost every real point once. -/
def Good (b : Curve) : Prop :=
  b.times pole = {1} ∧ b.times (pt 0) = {0} ∧ ∀ᵐ x : ℝ, ∃! t, t ∈ b.times (realPt x)

/-! ### Measurability -/

theorem run_rep (b : Curve) (t : unitInterval) : b.run t = b.rep t := IGBlueprint.Lib.N1_2.run_eq_rep b t

/-- One visit, at a given time, is a measurable condition. -/
theorem meas_times (p : Sph) (t₀ : ℝ) (h₀ : t₀ ∈ unitInterval) :
    MeasurableSet {b : Curve | b.times p = {t₀}} := by
  have hm : ∀ a c : ℝ, MeasurableSet {b : Curve | ∃ t : unitInterval, a ≤ t ∧ (t : ℝ) ≤ c ∧ b.rep t = p} :=
    fun a c => (Fub.meas_at a c).preimage (measurable_id.prodMk (measurable_const (a := p)))
  have e : {b : Curve | b.times p = {t₀}}
      = {b | ∃ t : unitInterval, t₀ ≤ t ∧ (t : ℝ) ≤ t₀ ∧ b.rep t = p} ∩
        ((⋂ q : ℚ, {b | (q : ℝ) < t₀ → ¬ ∃ t : unitInterval, 0 ≤ (t : ℝ) ∧ (t : ℝ) ≤ q ∧ b.rep t = p}) ∩
          ⋂ q : ℚ, {b | t₀ < (q : ℝ) → ¬ ∃ t : unitInterval, (q : ℝ) ≤ t ∧ (t : ℝ) ≤ 1 ∧ b.rep t = p}) := by
    ext b
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · intro h
      have h1 : t₀ ∈ b.times p := by rw [h]; rfl
      have only : ∀ t : unitInterval, b.rep t = p → (t : ℝ) = t₀ := fun t ht => by
        have h2 : (t : ℝ) ∈ b.times p := ⟨t.2, (run_rep b t).trans ht⟩
        rw [h] at h2; exact h2
      refine ⟨⟨⟨t₀, h₀⟩, le_rfl, le_rfl, (run_rep b ⟨t₀, h₀⟩).symm.trans h1.2⟩, fun q hq => ?_, fun q hq => ?_⟩
      · rintro ⟨t, -, ht, hp⟩
        have := only t hp
        linarith
      · rintro ⟨t, ht, -, hp⟩
        have := only t hp
        linarith
    · rintro ⟨⟨t, ht1, ht2, htp⟩, hlo, hhi⟩
      have e1 : (t : ℝ) = t₀ := le_antisymm ht2 ht1
      refine eq_singleton_iff_unique_mem.2 ⟨e1 ▸ ⟨t.2, (run_rep b t).trans htp⟩, fun s hs => ?_⟩
      have hsp : b.rep ⟨s, hs.1⟩ = p := (run_rep b ⟨s, hs.1⟩).symm.trans hs.2
      rcases lt_trichotomy s t₀ with h | h | h
      · obtain ⟨q, q1, q2⟩ := exists_rat_btwn h
        exact absurd ⟨⟨s, hs.1⟩, hs.1.1, q1.le, hsp⟩ (hlo q q2)
      · exact h
      · obtain ⟨q, q1, q2⟩ := exists_rat_btwn h
        exact absurd ⟨⟨s, hs.1⟩, q2.le, hs.1.2, hsp⟩ (hhi q q1)
  rw [e]
  refine (hm _ _).inter (MeasurableSet.inter (MeasurableSet.iInter fun q => ?_) (MeasurableSet.iInter fun q => ?_))
  · by_cases hq : (q : ℝ) < t₀
    · simp only [hq, true_imp_iff]; exact (hm 0 q).compl
    · simp only [hq, false_imp_iff]; exact MeasurableSet.univ
  · by_cases hq : t₀ < (q : ℝ)
    · simp only [hq, true_imp_iff]; exact (hm q 1).compl
    · simp only [hq, false_imp_iff]; exact MeasurableSet.univ

theorem meas_onceReal : MeasurableSet {p : Curve × ℝ | Once p.1 p.2} :=
  Fub.meas_once.preimage (measurable_fst.prodMk (Complex.measurable_ofReal.comp measurable_snd))

theorem meas_good : MeasurableSet {b : Curve | Good b} := by
  have h3 : MeasurableSet {b : Curve | ∀ᵐ x : ℝ, Once b x} := by
    have hm := measurable_measure_prodMk_left (ν := (volume : Measure ℝ)) meas_onceReal.compl
    have e : {b : Curve | ∀ᵐ x : ℝ, Once b x}
        = (fun b : Curve => volume (Prod.mk b ⁻¹' {p : Curve × ℝ | Once p.1 p.2}ᶜ)) ⁻¹' {0} := by
      ext b
      exact ae_iff
    rw [e]
    exact hm (measurableSet_singleton 0)
  exact (meas_times pole 1 ⟨zero_le_one, le_rfl⟩).inter ((meas_times (pt 0) 0 ⟨le_rfl, zero_le_one⟩).inter h3)

/-! ### Dilations -/

theorem good_dil {s : ℝ} (hs : 0 < s) {b : Curve} (h : Good b) : Good (b.map (dilation s)) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hne : b.start ≠ b.finish := fun e => by
    have h4 : (1 : ℝ) ∈ b.times pole := by rw [h1]; rfl
    have h5 : (0 : ℝ) ∈ b.times pole := ⟨⟨le_rfl, zero_le_one⟩, (show b.run 0 = b.run 1 from e).trans h4.2⟩
    rw [h1] at h5
    exact zero_ne_one (α := ℝ) h5
  have nc : NC (dilation s ∘ b.run) := fun x hx y hy hxy => by
    obtain ⟨t, ht, h4⟩ := rep_nc hne x hx y hy hxy
    exact ⟨t, ht, fun h5 => h4 (Scl.inj_dil hs h5)⟩
  obtain ⟨e, he⟩ : ∃ e : unitInterval ≃o unitInterval,
      ∀ t : unitInterval, (b.map (dilation s)).run (e t) = dilation s (b.run t) :=
    run_iso (F := dilation s ∘ b.run) ((Scl.cont_dil hs).comp (cont b)).continuousOn nc
  have e0 : e 0 = 0 := map_bot e
  have e1 : e 1 = 1 := map_top e
  refine ⟨?_, ?_, ?_⟩
  · have := Scl.single_dil hs he (x := pole) (t := 1) h1
    rw [e1] at this
    exact this
  · have := Scl.single_dil hs he (x := pt 0) (t := 0) h2
    rw [e0] at this
    have z : dilation s (pt 0) = pt 0 := by
      change pt ((s : ℂ) * 0) = pt 0
      rw [mul_zero]
    rw [z] at this
    exact this
  · have h4 := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) (inv_ne_zero hs.ne')).ae h3
    filter_upwards [h4] with y hy
    have hy' : Once b ((s⁻¹ * y : ℝ) : ℂ) := hy
    have ht := times_of_once hy'
    have hm : b.firstTime {pt ((s⁻¹ * y : ℝ) : ℂ)} ∈ b.times (pt ((s⁻¹ * y : ℝ) : ℂ)) := by
      rw [ht]; rfl
    have h5 := Scl.single_dil hs he (t := ⟨_, hm.1⟩) ht
    have z : dilation s (pt ((s⁻¹ * y : ℝ) : ℂ)) = realPt y := by
      change pt ((s : ℂ) * ((s⁻¹ * y : ℝ) : ℂ)) = pt (y : ℂ)
      rw [← Complex.ofReal_mul, mul_inv_cancel_left₀ hs.ne']
    rw [z] at h5
    exact ⟨_, by rw [h5]; rfl, fun r hr => by rw [h5] at hr; exact hr⟩

/-! ### The space-filling chord is good -/

theorem good_plain (K : ℝ) (hK : 4 < K) : ∀ᵐ g ∂Word.bare.field K, Good (plainFill K g) := by
  have : IsProbabilityMeasure (Word.bare.field K) := IGBlueprint.Lib.N7_1F.isProb_word K _
  obtain ⟨⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, h8⟩, -⟩ := n36_2 K hK
  have hpole : ∀ᵐ g ∂Word.bare.field K, (plainFill K g).times pole = {1} := h3.mono fun _ h => h.2.2.1
  have hzero : ∀ᵐ g ∂Word.bare.field K, (plainFill K g).times (pt 0) = {0} := by
    by_cases hK8 : K < 8
    · have fill : IGBlueprint.Lib.N48_3Fin.Fill K (plainFill K) :=
        ⟨h1, h2, h3, (h4 pole IGBlueprint.Lib.N1_1.pole_mem_closure_half).mono fun f h => by
          have e : targetBranch K Word.bare pole f = graphPath K Word.bare f := by
            unfold targetBranch
            rw [ite_eq_right (show pole ≠ pt 0 from OnePoint.infty_ne_coe _), ite_eq_left rfl]
          rwa [e] at h, h5, h6, h7⟩
      exact IGBlueprint.Lib.N48_3Fin.bare_zero ⟨hK, hK8⟩ fill
    · have hl := IGBlueprint.Lib.N15_6.hasLawOn_graphPath (k := K) (by linarith) IGBlueprint.Lib.N1_3.ordered_bare
      have c := IGBlueprint.Lib.N15_1.chord_clauses_gt4 K hK .bare IGBlueprint.Lib.N1_3.bare_ready
      rw [← hl.2] at c
      filter_upwards [ae_of_ae_map hl.1 c, h8 (not_lt.1 hK8)] with g h9 h10
      rw [h10]
      refine (h9.2 fun s => ?_).2.2
      have : Word.bare.cum s 0 = 0 := by cases s <;> exact Finset.sum_eq_zero fun i _ => i.elim0
      rw [this]
      refine ⟨by norm_num, ?_⟩
      unfold avoid; linarith
  have honce : ∀ᵐ g ∂Word.bare.field K, ∀ᵐ x : ℝ, Once (plainFill K g) x := by
    have hm : MeasurableSet {p : ℝ × _ | Once (plainFill K p.2) p.1} :=
      meas_onceReal.preimage ((h1.comp measurable_snd).prodMk measurable_fst)
    refine (Measure.ae_ae_comm (μ := (volume : Measure ℝ)) (ν := Word.bare.field K)
      (p := fun x g => Once (plainFill K g) x) hm).1 ?_
    have h0 : ∀ᵐ x : ℝ, x ≠ 0 := Measure.ae_ne volume 0
    filter_upwards [h0] with x hx
    exact MoT.Pf.S19_N19_8fo.n19_8_once K hK x hx
  filter_upwards [hpole, hzero, honce] with g a b c
  exact ⟨a, b, c⟩

end MoT.Pf.S19_N19_8f
