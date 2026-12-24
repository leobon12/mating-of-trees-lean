import MoT.S26TR15A
import MoT.S35Z2BA
import MoT.S26TR16B
import MoT.S34J1E

/-!
# 26.Tr15, part C: laws on the rooted disks

`grow γ b`: a constant is added to the field of a rooted disk. `rootedAt_grow`: the disk of perimeter `l`, enlarged by `c`, is the disk of perimeter `c l`.
`ae_eq_rooted`: a family of measures which agrees with `rootedAt γ l` on each event for almost every `l`, agrees with it for almost every `l` on all events. The
σ-algebra of `RDisk γ` is a quotient σ-algebra; the Borel normal form `S35Z2B.exists_nf` replaces a countable generator.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR15

open MoT.For MoT.Zip MoT.S34J1

variable {γ : ℝ}

/-! ## Adding a constant -/

/-- Add the constant `b` to the field of a rooted disk. -/
def grow (γ b : ℝ) : RDisk γ → RDisk γ := Quot.map (fun g => shift g b) (by
  rintro g _ ⟨u, v, hu, rfl⟩
  exact ⟨u, v, hu, (S08J.chg_shift (conf_aff v hu) g b).symm⟩)

theorem measurable_grow (γ b : ℝ) : Measurable (grow γ b) := by
  intro B hB
  have h1 : Measurable fun g : HField => shift g b := S04C3.meas_shift measurable_id measurable_const
  exact ((RDisk.measurable_mk γ).comp h1) hB

theorem grow_neg (b : ℝ) (d : RDisk γ) : grow γ (-b) (grow γ b d) = d := by
  induction d using Quot.ind with
  | mk g =>
    show RDisk.mk γ (shift (shift g b) (-b)) = RDisk.mk γ g
    rw [S04C3.shift_shift, add_neg_cancel, S34J1.shift_zero']

/-! ## The disks of all perimeters -/

theorem seed_perimeter (hγ : Range γ) : ∀ᵐ g ∂diskSeed γ, 0 < perimeter γ g :=
  (S26TR16.seed_good (Zrange hγ)).mono fun _ h => h.2

/-- The disk of perimeter `l`, enlarged by the factor `c`. -/
theorem rootedAt_grow (hγ : Range γ) {c : ℝ≥0} (hc : 0 < c) {l : ℝ} (hl : 0 < l) :
    (rootedAt γ l).map (grow γ (lift γ c)) = rootedAt γ (c * l) := by
  have hm : Measurable fun g : HField => shift g (lift γ c) := S04C3.meas_shift measurable_id measurable_const
  rw [rootedAt, Measure.map_map (measurable_grow γ _) (RDisk.measurable_mk γ),
    show grow γ (lift γ c) ∘ RDisk.mk γ = RDisk.mk γ ∘ fun g => shift g (lift γ c) from rfl, ← Measure.map_map (RDisk.measurable_mk γ) hm, rootedAt,
    diskAt_eq_resize, diskAt_eq_resize, Measure.map_map hm (meas_fourth γ l)]
  congr 1
  refine Measure.map_congr ?_
  filter_upwards [seed_perimeter hγ] with g hg
  have hγ0 := (Zrange hγ).1.ne'
  show shift (resize γ l g) (lift γ c) = resize γ (c * l) g
  rw [resize, resize, S04C3.shift_shift, mul_div_assoc, Real.log_mul (NNReal.coe_ne_zero.2 hc.ne') (div_pos hl hg).ne', lift]
  congr 1
  field_simp
  ring

theorem measurable_rootedAt (hγ : Range γ) : Measurable (rootedAt γ) := by
  have := MoT.GEN.isProb_diskSeed (Zrange hγ)
  have h1 : Measurable fun l : ℝ => (diskSeed γ).map (resize γ l) := Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.map_apply (meas_fourth γ _) hs]
    exact measurable_measure_prodMk_left (measurable_resize γ hs)
  exact (Measure.measurable_map _ (RDisk.measurable_mk γ)).comp h1

theorem isProb_rootedAt (hγ : Range γ) (l : ℝ) : IsProbabilityMeasure (rootedAt γ l) := by
  have := MoT.GEN.isProb_diskSeed (Zrange hγ)
  have h1 : IsProbabilityMeasure (diskAt γ 2 l) := (Measure.isProbabilityMeasure_map_iff (meas_fourth γ l).aemeasurable).2 this
  exact (Measure.isProbabilityMeasure_map_iff (RDisk.measurable_mk γ).aemeasurable).2 h1

/-! ## Measures on the rooted disks -/

/-- Two finite measures which agree on countably many sets. -/
theorem real_ext {μ ν : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ q : ℚ, μ (Iic (q : ℝ)) = ν (Iic (q : ℝ))) (hu : μ univ = ν univ) : μ = ν := by
  refine ext_of_generate_finite _ Real.borel_eq_generateFrom_Iic_rat Real.isPiSystem_Iic_rat (fun s hs => ?_) hu
  simp only [mem_iUnion, mem_singleton_iff] at hs
  obtain ⟨q, rfl⟩ := hs
  exact h q

/-- **Almost every `l`, then all events.** -/
theorem ae_eq_rooted (hγ : Range γ) {ν : Measure ℝ} {κ : ℝ → Measure (RDisk γ)}
    (H : ∀ B : Set (RDisk γ), MeasurableSet B → ∀ᵐ l ∂ν, κ l B = rootedAt γ l B) : ∀ᵐ l ∂ν, κ l = rootedAt γ l := by
  obtain ⟨A, N, hA, hN, -, hAs, hinv, hsh, hmk, -⟩ := S35Z2B.exists_nf hγ
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  let e : HField → ℝ := embeddingReal HField
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal HField
  let A' : Set (RDisk γ) := {d | diskSet γ A hinv d}
  have hA' : MeasurableSet A' := by
    have h1 : MeasurableSet (RDisk.mk γ ⁻¹' A') := hA
    exact h1
  have hid : ∀ d ∈ A', RDisk.mk γ (N d) = d := fun d => by
    induction d using Quot.ind with
    | mk g => exact fun hg => hmk g hg
  have hfull : ∀ l, rootedAt γ l A'ᶜ = 0 := fun l => by
    rw [rootedAt, Measure.map_apply (RDisk.measurable_mk γ) hA'.compl, diskAt_eq_resize, Measure.map_apply (meas_fourth γ l) (RDisk.measurable_mk γ hA'.compl)]
    refine measure_mono_null (fun g hg => ?_) (ae_iff.1 hAs)
    exact fun h => hg ((hsh _ g).2 h)
  have hφ : Measurable (e ∘ N) := he.measurable.comp hN
  have h1 : ∀ᵐ l ∂ν, ∀ q : ℚ, κ l (e ∘ N ⁻¹' Iic (q : ℝ)) = rootedAt γ l (e ∘ N ⁻¹' Iic (q : ℝ)) :=
    ae_all_iff.2 fun q => H _ (hφ measurableSet_Iic)
  filter_upwards [h1, H _ hA'.compl, H univ .univ] with l k1 k2 k3
  have := isProb_rootedAt hγ l
  have hf : IsFiniteMeasure (κ l) := ⟨by rw [k3]; exact measure_lt_top _ _⟩
  have k4 : (κ l).map (e ∘ N) = (rootedAt γ l).map (e ∘ N) := by
    refine real_ext (fun q => ?_) ?_
    · rw [Measure.map_apply hφ measurableSet_Iic, Measure.map_apply hφ measurableSet_Iic]; exact k1 q
    · rw [Measure.map_apply hφ .univ, Measure.map_apply hφ .univ]; exact k3
  rw [hfull] at k2
  refine Measure.ext fun B hB => ?_
  have key : ∀ m : Measure (RDisk γ), m A'ᶜ = 0 → m B = m.map (e ∘ N) (e '' (RDisk.mk γ ⁻¹' B)) := fun m hm => by
    rw [Measure.map_apply hφ (he.measurableSet_image.2 (RDisk.measurable_mk γ hB)), preimage_comp, he.injective.preimage_image]
    refine measure_congr ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hm] with d hd
    have h2 := hid d (not_notMem.1 hd)
    exact propext (show d ∈ B ↔ RDisk.mk γ (N d) ∈ B by rw [h2])
  rw [key _ k2, key _ (hfull l), k4]

end MoT.S26TR15
