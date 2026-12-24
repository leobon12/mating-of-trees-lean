import MoT.S33P3BL
import MoT.S33P3BO
import MoT.S32L6C

/-!
# 33.P3b, part P: the list by first encounter, in law

`enc_side`: under the forest, the list of the marked jumps is `vals` of a Poisson process of points with the intensity `Psi`: the excursions of `Y = -X` above
its infimum, read backwards (32.L6a, 32.L6b, 32.L1, through `S32L6C.sample`). `aemeasurable_enc`: this list is a measurable function of the forest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip MoT.Sk33 MoT.S33P1 MoT.Anc For

/-- A set of zero intensity has no points. -/
theorem no_points {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} {N : Ω → Measure T} {M : Measure T} (h : IsPoisson N M P)
    {A : Set T} (hA : MeasurableSet A) (h0 : M A = 0) : ∀ᵐ ω ∂P, N ω A = 0 := by
  have h1 := POIA.mean_set h hA (by rw [h0]; exact ENNReal.zero_ne_top)
  rw [h0] at h1
  exact (lintegral_eq_zero_iff' (h.law A hA (by rw [h0]; exact ENNReal.zero_ne_top)).aemeasurable).1 h1

variable {γ : ℝ}

/-- The marks of the falls of `-X`. -/
theorem neg_marks {Ω 𝓓 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝓓] {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ} {D : ℝ≥0 → Ω → 𝓓} {K : Kernel ℝ 𝓓}
    (h : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D fun r ω => K (jump (path X ω) r)) :
    CondIndepMarks P (MeasurableSpace.comap (path fun t ω => -X t ω) MeasurableSpace.pi) (fun ω => {t | jump (path (fun t ω => -X t ω) ω) t < 0}) D
      fun t ω => K (-jump (path (fun t ω => -X t ω) ω) t) := by
  have hj : ∀ ω t, jump (path (fun t ω => -X t ω) ω) t = -jump (path X ω) t := fun ω t => S33J2.jump_neg (path X ω) t
  have e1 : (MeasurableSpace.comap (path fun t ω => -X t ω) MeasurableSpace.pi) = MeasurableSpace.comap (path X) MeasurableSpace.pi := by
    have hn : Measurable fun x : ℝ≥0 → ℝ => fun t => -x t := measurable_pi_iff.2 fun t => (measurable_pi_apply t).neg
    refine le_antisymm ?_ ?_
    · rintro _ ⟨B, hB, rfl⟩
      exact ⟨_, hn hB, rfl⟩
    · rintro _ ⟨B, hB, rfl⟩
      refine ⟨_, hn hB, ?_⟩
      ext ω
      simp only [mem_preimage, path, neg_neg]
      rfl
  have e2 : (fun ω => {t | jump (path (fun t ω => -X t ω) ω) t < 0}) = fun ω => jumps (path X ω) := by
    funext ω
    ext t
    simp only [mem_ofPred_eq, hj, jumps, neg_lt_zero]
  have e3 : (fun t ω => K (-jump (path (fun t ω => -X t ω) ω) t)) = fun r ω => K (jump (path X ω) r) := by
    funext t ω
    rw [hj, neg_neg]
  rw [e1, e2, e3]
  exact h

/-- **The list of the forest from a Poisson process.** -/
theorem enc_side (hγ : Range γ) (e : Side) {K : Kernel ℝ HField} [IsMarkovKernel K] {D : ℝ≥0 → RawForest → HField} (H : Forest27 γ K D)
    {Z : ℝ × RawForest → Seg (RDisk γ)}
    (hZ' : ∀ a : ℝ, 0 < a → ∀ᵐ r ∂rawForest γ, Z (a, r) = dn (RDisk.mk γ) (fwdRec (path (Xr γ) r) (path D r) 0 a) ∧ LFin (Z (a, r)).2) :
    ∃ (N : RawForest → Measure (Pnt (RDisk γ))) (M : Measure (Pnt (RDisk γ))), SigmaFinite M ∧ IsPoisson N M (rawForest γ) ∧
      AEMeasurable N (rawForest γ) ∧ (∀ f, Measurable f → ∫⁻ y, f y ∂M = ∫⁻ w, Psi (4 / γ ^ 2) (rawForest γ) K (RDisk.mk γ) Z f w ∂leb) ∧
      ∀ᵐ r ∂rawForest γ, vals (N r) = fun A => encList (toForest γ e r) A.1 := by
  have hSB : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have hp := index_range hγ
  have hφ := RDisk.measurable_mk γ
  have hXm : ∀ t, Measurable (Xr γ t) := (MoT.S27FO.l1_path hγ).1
  have hX := (MoT.S27FO.l1_path hγ).2
  have hY : IsPosStable (4 / γ ^ 2) 1 (fun t r => -(-Xr γ t r)) (rawForest γ) := by simpa only [neg_neg] using hX
  obtain ⟨J, r, M, hM1, hM2, hM3, hM4, hM5⟩ := S32L6C.sample K hp hY (fun t => (hXm t).neg) D (neg_marks H.marks.2)
  have hσ : SigmaFinite (M.map enc) := sigmaFinite_enc K hp.1 hM2
  have k1 := POIA.isPoisson_map hM3 measurable_enc
  have k2 := POIA.isPoisson_map k1 (measurable_ptE hφ)
  have hb := sigmaFinite_ptE hp.1 K hM2 hφ
  have hint : ∀ f, Measurable f → ∫⁻ y, f y ∂((M.map enc).map (ptE (RDisk.mk γ))) =
      ∫⁻ w, Psi (4 / γ ^ 2) (rawForest γ) K (RDisk.mk γ) Z f w ∂leb := fun f hf => by
    have hf1 : Measurable fun s => f (ptE (RDisk.mk γ) s) := hf.comp (measurable_ptE hφ)
    have hf2 : Measurable fun x => f (ptE (RDisk.mk γ) (enc x)) := hf1.comp measurable_enc
    refine ((lintegral_map hf (measurable_ptE hφ)).trans (lintegral_map hf1 measurable_enc)).trans ((hM2 _ hf2).trans ?_)
    exact ladder_val hp hX hXm K H.marks hφ (fun a ha => (hZ' a ha).mono fun _ h => h.1) hf
  refine ⟨_, _, ⟨⟨⟨block0 (RDisk γ), fun _ => trivial, hb, iUnion_block0⟩⟩⟩, k2,
    (Measure.measurable_map _ (measurable_ptE hφ)).comp_aemeasurable (POIA.aemeasurable k1), hint, ?_⟩
  -- no list has infinitely many entries of one size
  have hbad : MeasurableSet {s : Pnt (RDisk γ) | LFin s.2.2.2.2}ᶜ :=
    ((show Measurable fun s : Pnt (RDisk γ) => s.2.2.2.2 by fun_prop) measurableSet_LFin).compl
  have h0 : ((M.map enc).map (ptE (RDisk.mk γ))) {s : Pnt (RDisk γ) | LFin s.2.2.2.2}ᶜ = 0 := by
    rw [← lintegral_indicator_one hbad, hint _ (measurable_one.indicator hbad)]
    refine (lintegral_congr fun w => ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioi fun a ha => ?_).trans lintegral_zero
    refine (setLIntegral_congr_fun measurableSet_Ioi fun d hd => ?_).trans lintegral_zero
    have h1 : ∀ D', (∫⁻ ω, {s : Pnt (RDisk γ) | LFin s.2.2.2.2}ᶜ.indicator (1 : Pnt (RDisk γ) → ℝ≥0∞) (w, a + d, RDisk.mk γ D', Z (a, ω)) ∂rawForest γ) = 0 :=
      fun D' => by
        refine (lintegral_congr_ae ?_).trans lintegral_zero
        filter_upwards [hZ' a ha] with ω h
        have hn : ((w, a + d, RDisk.mk γ D', Z (a, ω)) : Pnt (RDisk γ)) ∉ {s : Pnt (RDisk γ) | LFin s.2.2.2.2}ᶜ := fun hn => hn h.2
        exact indicator_of_notMem hn _
    simp only [h1, lintegral_zero, mul_zero]
  have h2 := no_points k2 hbad h0
  have h3 : ∀ᵐ ω ∂rawForest γ, ∀ k, ((markMeasure (J ω) (path r ω)).map enc).map (ptE (RDisk.mk γ)) (block0 (RDisk γ) k) ≠ ⊤ :=
    ae_all_iff.2 fun k => by
      filter_upwards [POIA.ae_natCast k2 (measurableSet_block0 k) (hb k).ne] with ω ⟨n, hn⟩
      rw [hn]; exact ENNReal.natCast_ne_top n
  filter_upwards [h2, h3, hM4, hM5, H.disk] with ω a1 a2 a3 a4 a5
  have a6 : ∀ v ∈ J ω, LFin (ptE (RDisk.mk γ) (enc (v, path r ω v))).2.2.2.2 := fun v hv => by
    rw [points_sum hφ, Measure.sum_apply _ hbad, ENNReal.tsum_eq_zero] at a1
    have h := a1 ⟨v, hv⟩
    rw [Measure.dirac_apply' _ hbad] at h
    by_contra hn
    rw [indicator_of_mem (show _ ∈ {s : Pnt (RDisk γ) | LFin s.2.2.2.2}ᶜ from hn)] at h
    exact one_ne_zero h
  funext A
  refine (vals_exc (r := path r ω) hφ a3 a2 a6 A.2).trans ?_
  rw [a4]
  exact flag_enc hφ (path (Xr γ) ω) (path D ω) (d := (toForest γ e ω).disk) (fun v hv => a5 v hv e) A.2

/-- **The list of the marked jumps is a measurable function of the forest.** -/
theorem aemeasurable_enc (hγ : Range γ) (e : Side) : AEMeasurable (fun F : Forest γ e => encList F) (forestLaw γ e) := by
  obtain ⟨R, hR, hR'⟩ := S33P3A.exists_perim γ
  obtain ⟨hfit, -⟩ := S33P3A.exists_circles (γ := γ) (e := e) hR
  have h1 : ∀ᵐ F ∂forestLaw γ e, S33P3A.Fit R F := (ae_map_iff (MoT.Pf.S27_L1.aemeasurable_toForest hγ) hfit).2 (S33P3A.ae_fit hγ e hR')
  have hg : Measurable fun q : ℝ≥0 × RDisk γ => (q.1, (R q.2).toReal, q.2) :=
    measurable_fst.prodMk ((hR.comp measurable_snd).ennreal_toReal.prodMk measurable_snd)
  refine ((Measure.measurable_map _ hg).comp S33P3A.measurable_marks).aemeasurable.congr ?_
  filter_upwards [h1] with F hF
  simp only [Function.comp_apply]
  rw [encList, markMeasure, markMeasure, Measure.map_sum hg.aemeasurable]
  refine congrArg _ (funext fun v => ?_)
  rw [Measure.map_dirac' hg, hF.2 v v.2]

end MoT.S33P3B
