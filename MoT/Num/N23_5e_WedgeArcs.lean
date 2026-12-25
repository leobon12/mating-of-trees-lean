import MoT.Num.N23_5e_ChaosMove
import MoT.Num.N23_5e_LengthMove
import MoT.Pf.S18_N4wb

/-! # 23.5, step e: what a cut and a constant do to the masses of the arcs, for one pair

`Dat γ m x τ M`: what is known of almost every pair `x`, with its clock `τ` and the chaos `M` over the content of its chord. The mass of the arc
between the lengths `a` and `b` is `arcMass x τ M a b`. After the cut at the length `s` it is the old mass between `s + a` and `s + b`
(`Dat.cut`). After adding a constant `c` to the field, with `l = e^{γc/2}`, the mass between `l a` and `l b` is `l` times the old mass
between `a` and `b` (`Dat.scale`). Nothing random. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

variable {γ : ℝ} {m : Curve → Measure ℝ} {x x' : HField × Curve} {τ τ' : ℝ → ℝ≥0} {M M' : Measure ℂ}

/-- The facts of one pair, with its clock and its chaos. -/
structure Dat (γ : ℝ) (m : Curve → Measure ℝ) (x : HField × Curve) (τ : ℝ → ℝ≥0) (M : Measure ℂ) : Prop where
  fine : Fine γ x
  cont : IsContentMeasure (dim γ) x.2 (m x.2)
  clock : Clock γ x τ
  rule : ChaosRule γ hWin x.1 ((m x.2).map (point x.2)) M

/-- The mass of the arc between two lengths. -/
abbrev arcMass (x : HField × Curve) (τ : ℝ → ℝ≥0) (M : Measure ℂ) (a b : ℝ) : ℝ≥0∞ := M (tip x.2 '' Ioc (τ a) (τ b))

/-- The rule without addition and without chart: `M` is the vague limit. -/
theorem vague_of_rule {h : HField} {ρ M : Measure ℂ} (H : ChaosRule γ hWin h ρ M) :
    QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosOn γ h ρ) M := by
  have hc : Conf id hWin hWin := ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩
  obtain ⟨M', h1, h2⟩ := H.2 (fun _ => 0) continuousOn_const hWin id hc ρ (by simp [Measure.map_id])
  rw [MoT.Sk06.regular_zero, add_zero, chg_id] at h1
  have hH : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have e : M' = M := by
    refine Measure.ext fun B hB => ?_
    rw [← measure_inter_conull (s := B) h1.1, ← measure_inter_conull (s := B) H.1, h2 _ inter_subset_right (hB.inter hH)]
    simp
  exact e ▸ h1

/-- A constant added to the field multiplies the chaos. -/
theorem rule_shift {h : HField} {ρ M : Measure ℂ} (H : ChaosRule γ hWin h ρ M) (c : ℝ) :
    ChaosRule γ hWin (shift h c) ρ (ENNReal.ofReal (Real.exp (γ / 2 * c)) • M) := by
  refine ⟨by rw [Measure.smul_apply, H.1, smul_zero], fun u hu V ψ hψ ρ' hρ => ?_⟩
  obtain ⟨M', h1, h2⟩ := H.2 (fun z => c + u z) (continuousOn_const.add hu) V ψ hψ ρ' hρ
  refine ⟨M', ?_, fun B hB hBm => ?_⟩
  · rw [Pf.S18_N4wb.regular_add_cont continuousOn_const hu, ← add_assoc] at h1; exact h1
  · rw [h2 B hB hBm, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z => ?_
    rw [mul_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]

namespace Dat

/-- The masses of the arcs are the values of one measure on the lengths. -/
theorem exists_measure (D : Dat γ m x τ M) : ∃ ρ : Measure ℝ, ∀ a b, 0 ≤ a → a < b → arcMass x τ M a b = ρ (Ioc a b) := by
  have hf : ContinuousOn (fun s => tip x.2 (τ s)) (Ioi 0) := (cont_tip D.fine).comp_continuousOn (D.clock.cont.mono Ioi_subset_Ici_self)
  have hi : InjOn (fun s => tip x.2 (τ s)) (Ioi 0) := fun s hs t ht e =>
    D.clock.mono.injOn (Ioi_subset_Ici_self hs) (Ioi_subset_Ici_self ht) ((tip_facts D.fine).1 e)
  have he := hf.measurableEmbedding measurableSet_Ioi hi
  refine ⟨(M.comap ((Ioi (0 : ℝ)).domRestrict fun s => tip x.2 (τ s))).map Subtype.val, fun a b ha hab => ?_⟩
  rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioc, he.comap_apply]
  show M _ = M _
  congr 1
  rw [← clock_image D.clock ha hab.le, image_image]
  ext z
  constructor
  · rintro ⟨s, hs, rfl⟩; exact ⟨⟨s, ha.trans_lt hs.1⟩, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩; exact ⟨s, hs, rfl⟩

/-- An arc away from the start has finite mass. -/
theorem finite (D : Dat γ m x τ M) {a b : ℝ} (ha : 0 < a) : arcMass x τ M a b ≠ ∞ := by
  have h0 : 0 < τ a := D.clock.zero ▸ D.clock.mono self_mem_Ici ha.le ha
  refine ne_top_of_le_ne_top ((vague_of_rule D.rule).2.1 (tip x.2 '' Icc (τ a) (τ b)) (isCompact_Icc.image (cont_tip D.fine)) ?_).ne
    (measure_mono (image_mono Ioc_subset_Icc_self))
  rintro _ ⟨u, hu, rfl⟩
  exact (tip_facts D.fine).2 u (h0.trans_le hu.1)

/-- **The cut at the length `s`** moves the arcs by `s`. -/
theorem cut (hγ : γ ∈ Ioo 0 2) (D : Dat γ m x τ M) (D' : Dat γ m x' τ' M') {ψ : ℂ → ℂ} {lam : ℝ≥0} {s : ℝ} (hs : 0 < s)
    (hv : Move γ x x' ψ (τ s) lam) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : arcMass x' τ' M' a b = arcMass x τ M (s + a) (s + b) := by
  have key : ∀ a : ℝ, 0 ≤ a → τ s + lam * τ' a = τ (s + a) := fun a ha => by
    rcases ha.eq_or_lt with rfl | ha
    · rw [D'.clock.zero, mul_zero, add_zero, add_zero]
    · exact (D.clock.at_len _ (add_pos hs ha) _).1 (length_move D.fine D'.fine hv ha
        (.inr ⟨hs, (D.clock.at_len s hs _).2 rfl⟩) ((D'.clock.at_len a ha _).2 rfl))
  unfold arcMass
  rw [chaos_move hγ D.fine D'.fine hv D.cont D'.cont D.rule (vague_of_rule D'.rule),
    key a ha, key b (ha.trans hab)]

/-- **A constant added to the field**, in any chart, multiplies lengths and masses by the same number. -/
theorem scale (hγ : γ ∈ Ioo 0 2) (D : Dat γ m x τ M) (D' : Dat γ m x' τ' M') {ψ : ℂ → ℂ} {lam : ℝ≥0}
    {c l : ℝ} (hl : l = Real.exp (γ / 2 * c)) (hv : Move γ (shift x.1 c, x.2) x' ψ 0 lam) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    arcMass x' τ' M' (l * a) (l * b) = ENNReal.ofReal l * arcMass x τ M a b := by
  have l0 : 0 < l := hl ▸ Real.exp_pos _
  have hf := D.fine.shift c
  have hb : ((shift (shift x.1 c) (-c) : HField), x.2) = x := Prod.ext (S03S2.fext fun φ => by
    show shift (shift x.1 c) (-c) φ = x.1 φ
    rw [S03F1.shift_eval, S03F1.shift_eval]; ring) rfl
  have key : ∀ a : ℝ, 0 ≤ a → lam * τ' (l * a) = τ a := fun a ha => by
    rcases ha.eq_or_lt with rfl | ha
    · rw [mul_zero, D'.clock.zero, D.clock.zero, mul_zero]
    · have hla := mul_pos l0 ha
      have h1 := length_move hf D'.fine hv hla (.inl ⟨rfl, rfl⟩) ((D'.clock.at_len _ hla _).2 rfl)
      rw [zero_add, zero_add] at h1
      have h2 := length_shift (-c) h1
      have e : Real.exp (γ / 2 * -c) * (l * a) = a := by
        rw [hl, ← mul_assoc, ← Real.exp_add, show γ / 2 * -c + γ / 2 * c = 0 by ring, Real.exp_zero, one_mul]
      rw [e] at h2
      change AtLength γ a ((shift (shift x.1 c) (-c) : HField), x.2) _ at h2
      rw [hb] at h2
      exact (D.clock.at_len a ha _).1 h2
  unfold arcMass
  rw [chaos_move hγ hf D'.fine hv D.cont D'.cont (rule_shift D.rule c) (vague_of_rule D'.rule), zero_add, zero_add, key a ha, key b (ha.trans hab),
    Measure.smul_apply, smul_eq_mul, hl]

end Dat

end MoT.N23.ChordChaos
