import MoT.LevGood
import MoT.S29N2B

/-!
# Piece 27.G4v, part A: a measurable list of the root times of a forest

The two visits of the root of the circle of the jump `r` are `r` and `circleTime r 0`. `exists_rootTimes` lists all of them by countably many
measurable functions of the forest (the jumps larger than `1/(m+1)` in their order, 27.F1, and the first passages after them), so that
`S29N2.good_indep` applies to them: the root times of one forest are single visits of an independent one (`good_roots`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27GE

open MoT.For MoT.Zip MoT.S29N2

variable {γ : ℝ} {s s' : Side}

/-- `hit` is measurable in the path, the starting time and the level together. -/
theorem measurable_hit' {Z : Type*} [MeasurableSpace Z] {X : Z → ℝ≥0 → ℝ} (hX : ∀ t, Measurable fun z => X z t) {a : Z → ℝ} (ha : Measurable a)
    {q : Z → ℝ≥0} (hq : Measurable q) : Measurable fun z => hit (X z) (q z) (a z) := by
  refine (Measurable.iInf fun n => ?_).ennreal_toNNReal
  refine Measurable.ite ?_ measurable_const measurable_const
  exact (measurableSet_le hq measurable_const).inter (measurableSet_lt (hX _) ha)

/-- The `n`-th jump larger than `ε` and the time of the return to its root, as measurable functions of the forest. -/
theorem exists_pair (hγ : Range γ) {ε : ℝ} (hε : 0 < ε) (n : ℕ) : ∃ τ σ : Forest γ s → ℝ≥0, Measurable τ ∧ Measurable σ ∧
    ∀ᵐ F ∂forestLaw γ s, τ F = Sec27.bigJump F.path ε n ∧ σ F = Lev.circleTime F.path (Sec27.bigJump F.path ε n) 0 := by
  have hp := index_range hγ
  have hX := MoT.S27FO.path_isPosStable (s := s) hγ
  have hm : ∀ t : ℝ≥0, Measurable fun F : Forest γ s => F.path t := fun t => (measurable_pi_apply t).comp measurable_fpath
  obtain ⟨𝓕, h𝓕⟩ := Pf.S27_F7.exists_filt hX hm
  obtain ⟨hj, τ, hτ, hτe⟩ := Pf.S27_F1.f1_bigJump_stopping hp hX h𝓕 ε hε n
  obtain ⟨g, hgm, hge⟩ := Pf.S27_F7.exists_leftValue h𝓕.adapted τ hτ
  have hgm' : Measurable g := hgm.mono hτ.measurableSpace_le le_rfl
  have hτm : Measurable τ := by
    have h1 := hτ.measurable'
    exact (WithTop.measurable_untopD 0).comp h1
  refine ⟨τ, fun F => hit F.path (τ F) (g F), hτm, measurable_hit' hm hgm' hτm, ?_⟩
  filter_upwards [hj, hτe, MoT.S27F4.ae_isGoodPath hp one_pos hX] with F h1 h2 hg
  have hg : Lev.IsGoodPath F.path := hg
  have h2 : τ F = Sec27.bigJump F.path ε n := h2
  have h1 : Sec27.bigJump F.path ε n ∈ Lev.jumps F.path := h1.1
  refine ⟨h2, ?_⟩
  have h3 := (hg.core.circle_passage _ h1 0 ⟨le_rfl, (show 0 < Lev.jump F.path _ from h1).le⟩).1
  rw [hge F hg.cadlag, show Lev.path (fun (t : ℝ≥0) (F : Forest γ s) => F.path t) F = F.path from rfl, h2]
  simp only [add_zero] at h3
  rw [hit_eq hg.cadlag h3, Lev.circleTime]
  simp only [add_zero]

/-- **All root times of a forest**, as one measurable sequence. -/
theorem exists_rootTimes (hγ : Range γ) : ∃ C : Forest γ s → ℕ → ℝ≥0, Measurable C ∧
    ∀ᵐ F ∂forestLaw γ s, ∀ r ∈ Lev.jumps F.path, (∃ n, C F n = r) ∧ ∃ n, C F n = Lev.circleTime F.path r 0 := by
  have hp := index_range hγ
  have hX := MoT.S27FO.path_isPosStable (s := s) hγ
  have hε : ∀ m : ℕ, (0 : ℝ) < 1 / (m + 1) := fun m => by positivity
  choose τ σ hτ hσ h using fun q : ℕ × ℕ => exists_pair (s := s) hγ (hε q.1) q.2
  obtain ⟨e, he⟩ := exists_surjective_nat (Bool × (ℕ × ℕ))
  refine ⟨fun F n => if (e n).1 then τ (e n).2 F else σ (e n).2 F, measurable_pi_iff.2 fun n => ?_, ?_⟩
  · rcases e n with ⟨b, q⟩
    cases b
    · simpa using hσ q
    · simpa using hτ q
  · filter_upwards [ae_all_iff.2 h, ae_all_iff.2 fun m => Pf.S27_F1.ae_total hp hX (hε m), MoT.S27F4.ae_isGoodPath hp one_pos hX] with F h1 h2 hg r hr
    have hg : Lev.IsGoodPath F.path := hg
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < Lev.jump F.path r from hr)
    obtain ⟨n, hn⟩ := Pf.S27_F7.exists_bigJump_eq hg.cadlag (hε m) (h2 m).2 (S33J1.jump_pos hr) hm
    obtain ⟨h3, h4⟩ := h1 (m, n)
    simp only at h3 h4
    rw [hn] at h3 h4
    obtain ⟨k, hk⟩ := he (true, m, n)
    obtain ⟨l, hl⟩ := he (false, m, n)
    exact ⟨⟨k, by simp [hk, h3]⟩, ⟨l, by simp [hl, h4]⟩⟩

/-- **The root times of one forest are good times of an independent one.** -/
theorem good_roots (hγ : Range γ) : ∀ᵐ z ∂(forestLaw γ s).prod (forestLaw γ s'), ∀ r ∈ Lev.jumps z.1.path,
    Good z.2 r ∧ (0 < Lev.circleTime z.1.path r 0 → Good z.2 (Lev.circleTime z.1.path r 0)) := by
  obtain ⟨C, hC, h⟩ := exists_rootTimes (s := s) hγ
  have hi : IndepFun (fun z : Forest γ s × Forest γ s' => z.2) (fun z => C z.1) ((forestLaw γ s).prod (forestLaw γ s')) :=
    (indepFun_prod (μ := forestLaw γ s) (ν := forestLaw γ s') (X := C) (Y := id) hC measurable_id).symm
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h, good_indep hγ _ (fun z : Forest γ s × Forest γ s' => z.2) (fun z => C z.1)
    ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩ (hC.comp measurable_fst).aemeasurable hi] with z h1 h2 r hr
  obtain ⟨⟨n, hn⟩, m, hm⟩ := h1 r hr
  exact ⟨hn ▸ h2 n (hn ▸ S33J1.jump_pos hr), fun h0 => hm ▸ h2 m (hm ▸ h0)⟩

end MoT.S27GE
