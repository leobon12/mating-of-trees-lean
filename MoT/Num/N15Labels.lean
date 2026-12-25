import MoT.S15A62

/-!
# 15.2 and 15.3: the Poisson family of excursions after a fixed label

The thin wedge is the chain of a labelled Poisson family of excursions (`thinRaw`). `fut s r` keeps the entries of the family `r` with label above `s`.
* `fut_wedge`: for a fixed label `s ≥ 0` the chain of `fut s r`, with a constant added to the fields, has again the law of the thin wedge.
* `fut_germ`: what is seen on the labels in `(s, s + 1/(n+1))` for all `n` is trivial.
* `fut_large`: almost surely every window `(s, s + δ)` has a long left side when the constant is high.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open QuantumZipper.GermZeroOne (IsTrivialSigma)
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N15

open MoT.Anc MoT.Sk15 MoT.S15A6

variable {γ w L s : ℝ}

/-- The entries with label above `s`. -/
def fut (s : ℝ) (r : RawChain HField) : RawChain HField := restr {n | s < lab r n} r

theorem fut_in {r : RawChain HField} {n : ℕ} (h : s < lab r n) : fut s r n = r n := restr_in (J := {n | s < lab r n}) h

theorem fut_out {r : RawChain HField} {n : ℕ} (h : ¬ s < lab r n) : fut s r n = none := restr_out (J := {n | s < lab r n}) h

/-- Which entries are kept. -/
theorem fut_some {r : RawChain HField} {n : ℕ} : (fut s r n).isSome ↔ s < lab r n ∧ (r n).isSome := restr_some

theorem meas_fut : Measurable fun q : ℝ × RawChain HField => fut q.1 q.2 :=
  measurable_pi_iff.2 fun n => Measurable.ite (measurableSet_lt measurable_fst ((S15A4.meas_lab n).comp measurable_snd))
    ((measurable_pi_apply n).comp measurable_snd) measurable_const

theorem meas_fut' (s : ℝ) : Measurable (fut s) := meas_fut.comp measurable_prodMk_left

/-- The window `(s, s + δ)`. -/
theorem fut_low (δ : ℝ) (r : RawChain HField) (n : ℕ) :
    labelsBelow (s + δ) (fut s r) n = if s < lab r n ∧ lab r n < s + δ then r n else none := by
  by_cases h : s < lab r n
  · have e : lab (fut s r) n = lab r n := by unfold lab; rw [fut_in h]
    unfold labelsBelow
    rw [e, fut_in h]; simp [h]
  · unfold labelsBelow
    rw [fut_out h]; simp [h]

/-! ### The law -/

/-- The labels moved back by `s`. -/
def back (s : ℝ) (p : ℝ × HField) : ℝ × HField := (p.1 - s, p.2)

theorem meas_backP (s : ℝ) : Measurable (back s) := (measurable_fst.sub_const s).prodMk measurable_snd

def futB (s : ℝ) (r : RawChain HField) : RawChain HField := fun n => (fut s r n).map (back s)

theorem meas_futB (s : ℝ) : Measurable (futB s) :=
  measurable_pi_iff.2 fun n => (measurable_option_map (meas_backP s)).comp ((measurable_pi_apply n).comp (meas_fut' s))

/-- Moving all labels by the same amount does not change the chain. -/
theorem futB_chain (γ s b : ℝ) (r : RawChain HField) : plainBeads γ (raise b (futB s r)) = plainBeads γ (raise b (fut s r)) := by
  refine Quotient.sound (Sk04.sameChain_map _ (Sk04.sameChain_map _ ?_))
  have i : ∀ n, (futB s r n).isSome ↔ (fut s r n).isSome := fun n => by simp [futB]
  have g : ∀ n (h : (futB s r n).isSome) (h' : (fut s r n).isSome),
      (futB s r n).get h = back s ((fut s r n).get h') := fun n h h' => by simp [futB]
  refine ⟨Equiv.subtypeEquivRight i, fun n => ?_, fun n m => ?_⟩
  · rw [g n.1 n.2 ((i _).1 n.2)]; rfl
  · rw [g n.1 n.2 ((i _).1 n.2), g m.1 m.2 ((i _).1 m.2)]
    exact sub_lt_sub_iff_right s

/-- The point measure of the family after `s`, with labels moved back. -/
theorem futB_points (s : ℝ) (r : RawChain HField) :
    pointMeasure (futB s r) = ((pointMeasure r).restrict (Ioi s ×ˢ univ)).map (back s) := by
  unfold pointMeasure
  rw [Measure.restrict_sum _ (measurableSet_Ioi.prod MeasurableSet.univ), Measure.map_sum (meas_backP s).aemeasurable]
  congr 1; funext n
  rcases h : r n with _ | p
  · have : futB s r n = none := by unfold futB fut restr; rw [h]; simp
    rw [this]; simp
  · have hl : lab r n = p.1 := by simp [lab, h]
    by_cases hp : s < p.1
    · have : futB s r n = some (back s p) := by
        show (fut s r n).map _ = _
        rw [fut_in (by rwa [hl]), h]; rfl
      rw [this]
      simp only [Option.elim_some]
      rw [MeasureTheory.restrict_dirac' (measurableSet_Ioi.prod MeasurableSet.univ), ite_eq_left ⟨hp, mem_univ _⟩, Measure.map_dirac' (meas_backP s)]
    · have : futB s r n = none := by
        show (fut s r n).map _ = _
        rw [fut_out (by rwa [hl])]; rfl
      rw [this]
      simp only [Option.elim_some, Option.elim_none]
      rw [MeasureTheory.restrict_dirac' (measurableSet_Ioi.prod MeasurableSet.univ), ite_eq_right fun h' => hp h'.1, Measure.map_zero]

/-- The intensity `ds ⊗ ν` on labels above `s`, moved back by `s`, is the intensity on all positive labels. -/
theorem inten_back (hs : 0 ≤ s) (ν : Measure HField) [SigmaFinite ν] :
    (((volume.restrict (Ioi (0 : ℝ))).prod ν).restrict (Ioi s ×ˢ univ)).map (back s) = (volume.restrict (Ioi (0 : ℝ))).prod ν := by
  have h1 : (volume.restrict (Ioi (0 : ℝ))).restrict (Ioi s) = volume.restrict (Ioi s) := by
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hs)]
  have h2 : (volume.restrict (Ioi s)).map (fun x : ℝ => x - s) = volume.restrict (Ioi (0 : ℝ)) := by
    have h := (measurePreserving_sub_right (volume : Measure ℝ) s).restrict_preimage (measurableSet_Ioi (a := (0 : ℝ)))
    have e : (fun x : ℝ => x - s) ⁻¹' Ioi 0 = Ioi s := by ext x; simp
    rw [e] at h
    exact h.map_eq
  rw [← Measure.prod_restrict, h1, Measure.restrict_univ]
  have h3 := Measure.map_prod_map (volume.restrict (Ioi s)) ν (measurable_id.sub_const s) measurable_id
  rw [Measure.map_id] at h3
  exact h3.symm.trans (congrArg (Measure.prod · ν) h2)

/-- **After a fixed label the family has the original law**, as a chain, for every height. -/
theorem fut_wedge (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (hs : 0 ≤ s) (b : ℝ) :
    HasLawOn (thinRaw γ w) (fun r => plainBeads γ (raise b (fut s r))) (wedge γ w) := by
  have := Sk04.sigmaFinite_bead hγ hw'
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  set μ := (volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ w)) with hμ
  have hN := MoT.S04J0.isPoisson_poissonSeq μ
  have h1 := POIA.isPoisson_map (POIA.isPoisson_restrict hN (measurableSet_Ioi.prod MeasurableSet.univ : MeasurableSet (Ioi s ×ˢ univ))) (meas_backP s)
  rw [inten_back hs] at h1
  have h2 : Lev.IsPoisson (fun r : RawChain HField => pointMeasure (futB s r)) μ (thinRaw γ w) := by
    simp only [futB_points]; exact h1
  have hQ : Measurable fun r : RawChain HField => plainBeads γ (raise b r) :=
    (measurable_plainBeads γ).comp (meas_raise.comp measurable_prodMk_right)
  have h3 := MoT.S04J1.law_of_samePoints (meas_futB s).aemeasurable h2 hQ fun r t h => by
    obtain ⟨e, he⟩ := h
    exact Quotient.sound (Sk04.sameChain_map _ (Sk04.sameChain_map _ ⟨e, fun n => by rw [he], fun n m => by rw [he, he]⟩))
  simp only [futB_chain] at h3
  have h4 := MoT.GEN.wedge_shift hγ hw b
  rw [thin_eq hw'] at h4
  have h5 : (poissonSeq μ).map (fun r => plainBeads γ (raise b r)) = wedge γ w := h4.2
  rwa [h5] at h3

/-! ### The germ -/

/-- What is seen of the labels in `(s, s + 1/(n+1))`. -/
@[instance_reducible] def futS (s : ℝ) (n : ℕ) : MeasurableSpace (RawChain HField) :=
  MeasurableSpace.comap (fun r => labelsBelow (s + dl n) (fut s r)) inferInstance

theorem meas_win (s : ℝ) (n : ℕ) : Measurable fun r => labelsBelow (s + dl n) (fut s r) := (meas_labelsBelow _).comp (meas_fut' s)

/-- The window is a measurable function of the family. -/
theorem futS_le (s : ℝ) (n : ℕ) : futS s n ≤ (inferInstance : MeasurableSpace (RawChain HField)) := (meas_win s n).comap_le

/-- Smaller windows see less. -/
theorem futS_anti (s : ℝ) : Antitone (futS s) := fun m n hmn => by
  have h : (fun r => labelsBelow (s + dl n) (fut s r)) = labelsBelow (s + dl n) ∘ fun r => labelsBelow (s + dl m) (fut s r) :=
    funext fun r => (labelsBelow_below (add_le_add_right (dl_anti hmn) s) _).symm
  unfold futS
  rw [h, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (meas_labelsBelow _).comap_le

/-- **The germ to the right of a fixed label is trivial.** -/
theorem fut_germ (μ : Measure (ℝ × HField)) [SFinite μ] (s : ℝ) : IsTrivialSigma (⨅ n, futS s n) (poissonSeq μ) := by
  intro A hA
  have hA' := fun n : ℕ => MeasurableSpace.measurableSet_iInf.1 hA n
  choose E hE hEA using hA'
  have hAm : MeasurableSet A := by rw [← hEA 0]; exact meas_win s 0 (hE 0)
  rw [poissonSeq, Measure.map_apply measurable_samplePoints hAm]
  refine late_trivial μ fun m => ⟨{ω | ∃ᶠ n : ℕ in atTop, late m ω ∈ (fun r => labelsBelow (s + dl n) (fut s r)) ⁻¹' E n}, ?_, ?_⟩
  · have e : {ω : PoissonSample (ℝ × HField) | ∃ᶠ n : ℕ in atTop, late m ω ∈ (fun r => labelsBelow (s + dl n) (fut s r)) ⁻¹' E n} =
        ⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), late m ⁻¹' ((fun r => labelsBelow (s + dl n) (fut s r)) ⁻¹' E n) := by
      ext ω; simp [frequently_atTop]
    rw [e]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => measurable_late m (meas_win s n (hE n))
  · refine ae_of_all _ fun ω => propext ?_
    have hev : ∀ᶠ n : ℕ in atTop, labelsBelow (s + dl n) (fut s (samplePoints ω)) = labelsBelow (s + dl n) (fut s (late m ω)) := by
      have hf : ∀ i ∈ Finset.range m, ∀ j ∈ Finset.range (ω i).1, ∀ᶠ n : ℕ in atTop, ¬ (s < ((ω i).2 j).1 ∧ ((ω i).2 j).1 < s + dl n) := by
        intro i _ j _
        by_cases h1 : s < ((ω i).2 j).1
        · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (sub_pos.2 h1))] with n hn h2
          have : dl n < ((ω i).2 j).1 - s := hn
          linarith [h2.2]
        · exact Eventually.of_forall fun n h2 => h1 h2.1
      have hf' := (Finset.eventually_all _).2 fun i hi => (Finset.eventually_all _).2 (hf i hi)
      filter_upwards [hf'] with n hn
      funext a
      rw [fut_low, fut_low]
      by_cases ha : (Nat.unpair a).1 < m
      · have h1 : late m ω a = none := by simp [S15A6.late, ha]
        rw [h1, ite_self]
        by_cases hb : (Nat.unpair a).2 < (ω (Nat.unpair a).1).1
        · have h4 : samplePoints ω a = some ((ω (Nat.unpair a).1).2 (Nat.unpair a).2) := by simp [samplePoints, hb]
          refine ite_eq_right ?_
          have h5 : lab (samplePoints ω) a = ((ω (Nat.unpair a).1).2 (Nat.unpair a).2).1 := by simp [lab, h4]
          rw [h5]
          exact hn _ (Finset.mem_range.2 ha) _ (Finset.mem_range.2 hb)
        · have h4 : samplePoints ω a = none := by simp [samplePoints, hb]
          rw [h4, ite_self]
      · have h1 : late m ω a = samplePoints ω a := by simp [S15A6.late, ha]
        have h2 : lab (late m ω) a = lab (samplePoints ω) a := by unfold lab; rw [h1]
        rw [h1, h2]
    have h5 : ∀ n, samplePoints ω ∈ A ↔ labelsBelow (s + dl n) (fut s (samplePoints ω)) ∈ E n := fun n => by rw [← hEA n]; rfl
    show samplePoints ω ∈ A ↔ ∃ᶠ n : ℕ in atTop, labelsBelow (s + dl n) (fut s (late m ω)) ∈ E n
    constructor
    · intro h
      refine Eventually.frequently ?_
      filter_upwards [hev] with n hn
      rw [← hn]; exact (h5 n).1 h
    · intro h
      obtain ⟨n, h6, h7⟩ := (h.and_eventually hev).exists
      exact (h5 n).2 (h7 ▸ h6)

/-- Almost surely, whatever the label `s ≥ 0`, all windows `(s, s + δ)` are long for a high constant. -/
theorem fut_large (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) (hw' : w < γ ^ 2 / 2) :
    ∀ᵐ r ∂thinRaw γ w, ∀ s : ℝ, 0 ≤ s → ∀ δ : ℝ, 0 < δ → ∀ L : ℝ, ∀ᶠ b in atTop, ENNReal.ofReal L ≤ tot γ (s + δ) b (fut s r) := by
  have h1 := MoT.GEN.ae_wedge_area_length hγ hw
  rw [thin_eq hw'] at h1
  filter_upwards [MoT.GEN.ae_thin hγ hw hw', h1] with r hr hl s hs δ hδ L
  obtain ⟨i, hi, hli⟩ := hr.2.2.1 s (s + δ) hs (by linarith)
  set m : ℝ≥0∞ := ∑' j, entry (essLen γ .left) (labelsBelow (s + δ) (fut s r)) j with hm
  have hpos : 0 < m := by
    have h2 : 0 < entry (essLen γ .left) (labelsBelow (s + δ) (fut s r)) i := by
      obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hi
      have e1 : labelsBelow (s + δ) (fut s r) i = some (l, h) := by rw [fut_low, ite_eq_left ⟨hli.1, hli.2⟩, e]
      have e2 : fieldAt r i = h := by simp [fieldAt, e]
      have h3 := ((hr.1 i hi).2.2 .left).1
      rw [e2] at h3
      unfold entry
      rw [e1]
      show 0 < essLen γ .left h
      rwa [← beadLen_of, beadLen_eq fun a ha => S13R3.bank_dil (hl i l h e).2.1 ha .left]
    exact h2.trans_le (ENNReal.le_tsum i)
  by_cases hinf : m = ⊤
  · refine Eventually.of_forall fun b => ?_
    rw [tot_scale, ← hm, hinf, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne']
    exact le_top
  have hm0 : 0 < m.toReal := ENNReal.toReal_pos hpos.ne' hinf
  have h4 : Tendsto (fun b : ℝ => Real.exp (γ / 2 * b) * m.toReal) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith [hγ.1] : 0 < γ / 2))).atTop_mul_const hm0
  filter_upwards [h4.eventually_ge_atTop L] with b hb
  rw [tot_scale, ← hm]
  refine (ENNReal.ofReal_le_ofReal hb).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_toReal hinf]

end MoT.Num.N15
