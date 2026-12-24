import MoT.S34J1D

/-!
# Piece 35.Z2b, part A: a Borel normal form of a rooted disk

`exists_nf`: one third of the boundary length of the disk is put on `(-∞, 0]` and one third on `[1, ∞)`. On an invariant Borel set of fields which
carries all disks this chart does not depend on the embedding; so it is a Borel function `N` on `RDisk γ`, and `N d` is an embedding of `d`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2B

open MoT.For MoT.Zip MoT.S34J1

variable {γ : ℝ}

/-- Quantiles follow an affine chart. -/
theorem quant_aff {ν : Measure ℝ} [IsFiniteMeasure ν] {d : ℝ≥0∞} (h0 : 0 < d) (h1 : d < ν univ) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    quant (ν.map (lineMob 1 (-b) (-0) a)) d = (quant ν d - b) / a := by
  obtain ⟨hne, hb⟩ := quant_set h0 h1
  have hG : IsGLB {s | d ≤ ν (Iic s)} (quant ν d) := isGLB_csInf hne hb
  have key : ∀ s, d ≤ (ν.map (lineMob 1 (-b) (-0) a)) (Iic s) ↔ d ≤ ν (Iic (a * s + b)) := fun s => by
    rw [Measure.map_apply (lineMob_meas _ _ _ _) measurableSet_Iic]
    have : lineMob 1 (-b) (-0) a ⁻¹' Iic s = Iic (a * s + b) := by
      ext x
      simp only [mem_preimage, mem_Iic, lineMob]
      rw [show (1 * x + -b) / (-0 * x + a) = (x - b) / a by ring_nf, div_le_iff₀ ha]
      constructor <;> intro h <;> linarith
    rw [this]
  have hG' : IsGLB {s | d ≤ (ν.map (lineMob 1 (-b) (-0) a)) (Iic s)} ((quant ν d - b) / a) := by
    refine ⟨fun s hs => ?_, fun w hw => ?_⟩
    · have := hG.1 ((key s).1 hs)
      rw [div_le_iff₀ ha]; linarith
    · have : a * w + b ≤ quant ν d := hG.2 fun t ht => by
        have h2 : (t - b) / a ∈ {s | d ≤ (ν.map (lineMob 1 (-b) (-0) a)) (Iic s)} := by
          refine (key _).2 ?_
          rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]; exact ht
        have h3 := hw h2
        rw [le_div_iff₀ ha] at h3; linarith
      rw [le_div_iff₀ ha]; linarith
  refine hG'.csInf_eq ?_
  obtain ⟨t, ht⟩ := hne
  refine ⟨(t - b) / a, (key _).2 ?_⟩
  rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]; exact ht

/-- The point with the part `i/3` of the length on its left. -/
def third (γ : ℝ) (i : ℕ) (g : HField) : ℝ := quant (rootLen γ g) (rootLen γ g univ * (i / 3))

theorem measurable_third (γ : ℝ) (i : ℕ) : Measurable (third γ i) := by
  have h1 : ∀ s : ℝ, Measurable fun g : HField => rootLen γ g (Iic s) := fun s =>
    (Measure.measurable_coe measurableSet_Iic).comp (measurable_rootLen γ)
  refine measurable_first h1 (fun g s t hst => measure_mono (Iic_subset_Iic.2 hst)) ?_
  exact ((Measure.measurable_coe MeasurableSet.univ).comp (measurable_rootLen γ)).mul_const _

/-- The scale of the normal form. -/
def scale3 (γ : ℝ) (g : HField) : ℝ := if third γ 1 g < third γ 2 g then third γ 2 g - third γ 1 g else 1

theorem scale3_pos (γ : ℝ) (g : HField) : 0 < scale3 γ g := by
  unfold scale3; split_ifs with h
  · exact sub_pos.2 h
  · exact one_pos

theorem measurable_scale3 (γ : ℝ) : Measurable (scale3 γ) :=
  Measurable.ite (measurableSet_lt (measurable_third γ 1) (measurable_third γ 2)) ((measurable_third γ 2).sub (measurable_third γ 1)) measurable_const

/-- The chart with one third of the length on each side of `[0,1]`. -/
def norm3 (γ : ℝ) (g : HField) : HField := chg γ hWin (affChart (scale3 γ g) (third γ 1 g)) g

theorem measurable_norm3 (γ : ℝ) : Measurable (norm3 γ) := by
  have h : Measurable fun q : HField × HField => chg γ hWin (affChart (scale3 γ q.2) (third γ 1 q.2)) q.1 :=
    measurable_aff (Ω := HField) γ (measurable_scale3 γ) (measurable_third γ 1) (scale3_pos γ)
  have h2 : Measurable fun g : HField => (g, g) := measurable_id.prodMk measurable_id
  have h3 := h.comp h2
  simp only [Function.comp_def] at h3
  exact h3

theorem mk_norm3 (γ : ℝ) (g : HField) : RDisk.mk γ (norm3 γ g) = RDisk.mk γ g :=
  (Quot.sound ⟨_, _, scale3_pos γ g, rfl⟩ : RDisk.mk γ g = RDisk.mk γ (norm3 γ g)).symm

theorem norm3_aff {g : HField} (hg : Nice γ g) {a : ℝ} (b : ℝ) (ha : 0 < a) : norm3 γ (chg γ hWin (affChart a b) g) = norm3 γ g := by
  have : IsFiniteMeasure (rootLen γ g) := ⟨hg.fin⟩
  have hL : rootLen γ g univ ≠ 0 :=
    ((hg.diffuse).2 univ (subset_univ _) isOpen_univ univ_nonempty).ne'
  have hT : rootLen γ g univ ≠ ⊤ := hg.fin.ne
  have h1 := hg.rule a b 0 1 (by simpa using ha)
  rw [← aff_eq] at h1
  have hu : rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ := by
    rw [h1, Measure.map_apply (lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]
  have p1 : (0 : ℝ≥0∞) < rootLen γ g univ * ((1 : ℕ) / 3) := by
    refine ENNReal.mul_pos hL ?_; simp
  have p2 : rootLen γ g univ * ((1 : ℕ) / 3) < rootLen γ g univ * ((2 : ℕ) / 3) := by
    refine ENNReal.mul_lt_mul_right hL hT ?_
    refine ENNReal.div_lt_div_right (by norm_num) (by norm_num) ?_
    norm_num
  have p3 : rootLen γ g univ * ((2 : ℕ) / 3) < rootLen γ g univ := by
    conv_rhs => rw [← mul_one (rootLen γ g univ)]
    refine ENNReal.mul_lt_mul_right hL hT ?_
    refine (ENNReal.div_lt_iff (by norm_num) (by norm_num)).2 ?_
    norm_num
  have e1 : third γ 1 (chg γ hWin (affChart a b) g) = (third γ 1 g - b) / a := by
    unfold third; rw [hu, h1]; exact quant_aff p1 (p2.trans p3) b ha
  have e2 : third γ 2 (chg γ hWin (affChart a b) g) = (third γ 2 g - b) / a := by
    unfold third; rw [hu, h1]; exact quant_aff (p1.trans p2) p3 b ha
  have hd : ∀ x, rootLen γ g {x} = 0 := (hg.diffuse).1
  have h12 : third γ 1 g < third γ 2 g := by
    by_contra! hle
    have h2 := measure_mono (μ := rootLen γ g) (Iic_subset_Iic.2 hle)
    unfold third at h2
    rw [mass_quant hd p1 (p2.trans p3), mass_quant hd (p1.trans p2) p3] at h2
    exact absurd h2 (not_le.2 p2)
  have h12' : (third γ 1 g - b) / a < (third γ 2 g - b) / a := div_lt_div_of_pos_right (by linarith) ha
  have s1 : scale3 γ g = third γ 2 g - third γ 1 g := ite_eq_left h12
  have s2 : scale3 γ (chg γ hWin (affChart a b) g) = (third γ 2 g - third γ 1 g) / a := by
    unfold scale3; rw [e1, e2, ite_eq_left h12']; ring
  unfold norm3
  rw [e1, s1, s2, chg_aff_aff _ _ ha (div_pos (sub_pos.2 h12) ha)]
  congr 2 <;> field_simp
  ring

/-- **The normal form.** `N` is Borel on the rooted disks. `A` is an invariant Borel set of fields, which carries the disk field and the disk seed; the
normal form of a disk in `A`, and of the junk value `default`, is an embedding of it. -/
theorem exists_nf (hγ : Range γ) : ∃ (A : Set HField) (N : RDisk γ → HField), MeasurableSet A ∧ Measurable N ∧
    (∀ᵐ f ∂diskField γ 2, f ∈ A) ∧ (∀ᵐ f ∂diskSeed γ, f ∈ A) ∧
    (∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) ∧ (∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A) ∧
    (∀ g ∈ A, RDisk.mk γ (N (RDisk.mk γ g)) = RDisk.mk γ g) ∧ RDisk.mk γ (N default) = default := by
  have hγ' := Zrange hγ
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  have hs' : SFinite (diskField γ 2) := by unfold diskField; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := exists_full (μ := diskField γ 2 + diskSeed γ) hγ' (ae_add_measure_iff.2 ⟨field_full2 hγ, seed_full2 hγ⟩)
  obtain ⟨b1, b2⟩ := ae_add_measure_iff.1 a3
  have hq : ∀ g g' : HField, SameRooted γ g g' → (if g ∈ A then norm3 γ g else 0) = if g' ∈ A then norm3 γ g' else 0 := by
    rintro g _ ⟨a, b, ha, rfl⟩
    by_cases h : g ∈ A
    · simp only [h, (a4 a b ha g).2 h, ite_true]
      exact (norm3_aff ((a2 g h).nice hγ') b ha).symm
    · have h' : chg γ hWin (affChart a b) g ∉ A := fun h' => h ((a4 a b ha g).1 h')
      rw [ite_eq_right h, ite_eq_right h']
  have hN : ∀ g ∈ A, RDisk.mk γ (if g ∈ A then norm3 γ g else 0) = RDisk.mk γ g := fun g hg => by
    simp only [hg, ite_true]; exact mk_norm3 γ g
  refine ⟨A, Quot.lift (fun g => if g ∈ A then norm3 γ g else 0) hq, a1, ?_, b1, b2, a4, a5, hN, ?_⟩
  · intro B hB
    exact (Measurable.ite a1 (measurable_norm3 γ) measurable_const) hB
  · show RDisk.mk γ (if (0 : HField) ∈ A then norm3 γ 0 else 0) = RDisk.mk γ 0
    by_cases h : (0 : HField) ∈ A
    · exact hN 0 h
    · simp only [h, ite_false]

end MoT.S35Z2B
