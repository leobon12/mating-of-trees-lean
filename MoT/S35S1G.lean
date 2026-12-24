import MoT.S35S1B
import MoT.S35S1D
import MoT.S32L6CJ

/-!
# 35.S1, part G: the list of the marked falls is a Poisson process on `ℝ × (0,∞) × 𝓓`, with an intensity which is invariant in time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S1

open MoT.Lev MoT.Sk35 MoT.Pf.S27_F1
open MoT.Sec27 (levyUp)

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} {𝓓 : Type} [MeasurableSpace 𝓓] {K : Kernel ℝ 𝓓} [IsMarkovKernel K]

/-- A process with the same paths is a stable process too. -/
theorem posStable_congr {X X' : ℝ≥0 → Ω → ℝ} (hX : IsPosStable p 1 X P) (hm : ∀ t, AEMeasurable (X' t) P)
    (he : ∀ᵐ ω ∂P, path X ω = path X' ω) : IsPosStable p 1 X' P := by
  have ht : ∀ t, X t =ᵐ[P] X' t := fun t => he.mono fun ω h => congrFun h t
  refine ⟨⟨hm, ?_, fun n s hs => (hX.indep n s hs).congr fun i => (ht _).sub (ht _), fun s t hst => ?_, ?_⟩, fun t l hl => ?_⟩
  · filter_upwards [hX.zero, ht 0] with ω h1 h2
    rw [← h2, h1]
  · exact (IdentDistrib.of_ae_eq ((hm t).sub (hm s)) ((ht t).symm.sub (ht s).symm)).trans
      ((hX.stat s t hst).trans (IdentDistrib.of_ae_eq (hX.meas _) (ht _)))
  · filter_upwards [hX.cadlag, he] with ω h1 h2
    exact h2 ▸ h1
  · rw [← hX.laplace t l hl]
    exact integral_congr_ae ((ht t).mono fun ω h => by simp only [h])

/-- **The marked jumps of a stable process are a Poisson process**, for marks in any measurable space. -/
theorem marked_poisson [IsProbabilityMeasure P] {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → 𝓓} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r)))
    (hN : AEMeasurable (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω)) P) :
    IsPoisson (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω))
      (leb.prod (levyUp p ⊗ₘ K)) P := by
  obtain ⟨X', hm, he⟩ := exists_modification hX.meas hX.cadlag
  have he' : (fun ω => markMeasure (jumps (path X ω)) fun r => (jump (path X ω) r, D r ω))
      =ᵐ[P] fun ω => markMeasure (jumps (path X' ω)) fun r => (jump (path X' ω) r, D r ω) := he.mono fun ω h => by simp only [h]
  have hD' := MoT.S32L6C.marks_congr (J := jumps) (κ := fun t x => K (jump x t)) (he.mono fun ω h => h.symm) hD
  have := marked_poisson_of_measurable hp (posStable_congr hX (fun t => (hm t).aemeasurable) he) hm hD' (hN.congr he')
  exact MoT.POIA.of_identDistrib this (IdentDistrib.of_ae_eq hN he').symm

/-- The same for a process with downward jumps. -/
theorem marked_poisson_down [IsProbabilityMeasure P] {Y : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → 𝓓} (hp : 1 < p ∧ p < 2)
    (hY : IsPosStable p 1 (fun t ω => -Y t ω) P)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path Y) MeasurableSpace.pi) (fun ω => {t | jump (path Y ω) t < 0}) D
      (fun t ω => K (-jump (path Y ω) t)))
    (hN : AEMeasurable (fun ω => markMeasure {t | jump (path Y ω) t < 0} fun t => (-jump (path Y ω) t, D t ω)) P) :
    IsPoisson (fun ω => markMeasure {t | jump (path Y ω) t < 0} fun t => (-jump (path Y ω) t, D t ω))
      (leb.prod (levyUp p ⊗ₘ K)) P := by
  have hj : ∀ᵐ ω ∂P, ∀ t, jump (path (fun t ω => -Y t ω) ω) t = -jump (path Y ω) t := by
    filter_upwards [hY.cadlag] with ω h t
    have h' : IsCadlag (path Y ω) := by
      have h2 := h.continuous_comp continuous_neg
      rwa [show ((fun a : ℝ => -a) ∘ path (fun t ω => -Y t ω) ω) = path Y ω from funext fun s => neg_neg _] at h2
    exact MoT.S32L6C.jump_neg h' t
  have hJ : ∀ᵐ ω ∂P, jumps (path (fun t ω => -Y t ω) ω) = {t | jump (path Y ω) t < 0} := by
    filter_upwards [hj] with ω h
    ext t
    show 0 < jump (path (fun t ω => -Y t ω) ω) t ↔ jump (path Y ω) t < 0
    rw [h, neg_pos]
  have he : (fun ω => markMeasure {t | jump (path Y ω) t < 0} fun t => (-jump (path Y ω) t, D t ω))
      =ᵐ[P] fun ω => markMeasure (jumps (path (fun t ω => -Y t ω) ω)) fun t => (jump (path (fun t ω => -Y t ω) ω) t, D t ω) := by
    filter_upwards [hj, hJ] with ω h1 h2
    simp only [h1, h2]
  have hle : MeasurableSpace.comap (path fun t ω => -Y t ω) MeasurableSpace.pi ≤ MeasurableSpace.comap (path Y) MeasurableSpace.pi := by
    rintro _ ⟨B, hB, rfl⟩
    exact ⟨(fun x : ℝ≥0 → ℝ => fun t => -x t) ⁻¹' B, (measurable_pi_iff.2 fun t => (measurable_pi_apply t).neg) hB, rfl⟩
  refine MoT.POIA.of_identDistrib (marked_poisson hp hY (K := K) (D := D) ?_ (hN.congr he)) (IdentDistrib.of_ae_eq hN he).symm
  intro n V hV hVJ hVi G hG A hA
  rw [hD n V (fun i => (hV i).mono hle le_rfl) (by filter_upwards [hVJ, hJ] with ω h1 h2 i; exact h2.subset (h1 i)) hVi G (hle _ hG) A hA]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hj] with ω h
  simp only [h]

/-! ## The intensity -/

theorem leb_map_coe : leb.map (fun t : ℝ≥0 => (t : ℝ)) = volume.restrict (Ici 0) := by
  rw [leb, Measure.map_map measurable_coe_nnreal_real measurable_real_toNNReal]
  refine (Measure.map_congr ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
  exact Real.coe_toNNReal _ hx

theorem leb_map_neg : leb.map (fun t : ℝ≥0 => -(t : ℝ)) = volume.restrict (Iio 0) := by
  have h1 : leb.map (fun t : ℝ≥0 => -(t : ℝ)) = (leb.map fun t : ℝ≥0 => (t : ℝ)).map fun x => -x := by
    rw [Measure.map_map measurable_neg measurable_coe_nnreal_real]
    rfl
  rw [h1, leb_map_coe, Measure.restrict_congr_set (μ := volume) Iio_ae_eq_Iic]
  have h2 := Measure.restrict_map (μ := (volume : Measure ℝ)) measurable_neg (measurableSet_Iic (a := (0 : ℝ)))
  rw [show Neg.neg ⁻¹' Iic (0 : ℝ) = Ici 0 by ext; simp] at h2
  rw [show (Measure.map Neg.neg (volume : Measure ℝ)) = volume from Measure.map_neg_eq_self _] at h2
  exact h2.symm

variable {ν : Measure (ℝ × 𝓓)} [SigmaFinite ν]

theorem map_ip : (leb.prod ν).map ip = (volume.restrict (Ici (0 : ℝ))).prod ν := by
  have h := Measure.map_prod_map leb ν measurable_coe_nnreal_real (measurable_id (α := ℝ × 𝓓))
  rw [leb_map_coe, Measure.map_id] at h
  exact h.symm

theorem map_im : (leb.prod ν).map im = (volume.restrict (Iio (0 : ℝ))).prod ν := by
  have h := Measure.map_prod_map leb ν (f := fun t : ℝ≥0 => -(t : ℝ)) measurable_coe_nnreal_real.neg (measurable_id (α := ℝ × 𝓓))
  rw [leb_map_neg, Measure.map_id] at h
  exact h.symm

theorem map_both : (leb.prod ν).map ip + (leb.prod ν).map im = (volume : Measure ℝ).prod ν := by
  rw [map_ip, map_im, ← Measure.add_prod, ← compl_Ici, Measure.restrict_add_restrict_compl measurableSet_Ici]

theorem map_tr (u : ℝ) : ((volume : Measure ℝ).prod ν).map (tr u) = (volume : Measure ℝ).prod ν := by
  have h := Measure.map_prod_map (volume : Measure ℝ) ν (measurable_sub_const u) (measurable_id (α := ℝ × 𝓓))
  rw [(measurePreserving_sub_right volume u).map_eq, Measure.map_id] at h
  exact h.symm

instance : SigmaFinite (leb.prod ν |>.map ip) := by rw [map_ip]; infer_instance
instance : SigmaFinite (leb.prod ν |>.map im) := by rw [map_im]; infer_instance

/-- Two independent Poisson lists, one for each side, make one on the line. -/
theorem poisson_both {N N' : Ω → Measure (ℝ≥0 × ℝ × 𝓓)} (h : IsPoisson N (leb.prod ν) P) (h' : IsPoisson N' (leb.prod ν) P)
    (hN : AEMeasurable N P) (hN' : AEMeasurable N' P) (hi : IndepFun N N' P) :
    IsPoisson (fun ω => (N ω).map ip + (N' ω).map im) ((volume : Measure ℝ).prod ν) P := by
  rw [← map_both]
  have m1 : Measurable fun m : Measure (ℝ≥0 × ℝ × 𝓓) => m.map ip := Measure.measurable_map _ measurable_ip
  have m2 : Measurable fun m : Measure (ℝ≥0 × ℝ × 𝓓) => m.map im := Measure.measurable_map _ measurable_im
  exact MoT.POIA.isPoisson_add (MoT.POIA.isPoisson_map h measurable_ip) (MoT.POIA.isPoisson_map h' measurable_im)
    (m1.comp_aemeasurable hN) (m2.comp_aemeasurable hN') (hi.comp m1 m2)

end MoT.S35S1
