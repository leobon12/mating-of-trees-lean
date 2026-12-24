import IGBlueprint.Lib.N21_2FinPush
import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.Lib.N73_1FinSym
import IGBlueprint.S17CutData
import IGBlueprint.S76QuantumData
import MoT.Pf.S27_F1e

/-!
# 27.F4, part C: regrouping of independent variables; no jump at a fixed time
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.S27F4

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Regrouping of independent real variables. -/
theorem indep_group {ι κ : Type*} [Fintype ι] [Fintype κ] {D : κ × ι → Ω → ℝ} (hD : ∀ p, AEMeasurable (D p) P)
    (h : iIndepFun D P) : iIndepFun (fun (i : ι) ω (k : κ) => D (k, i) ω) P := by
  have hm : ∀ i, AEMeasurable (fun ω (k : κ) => D (k, i) ω) P := fun i => AEMeasurable.of_eval fun k => hD _
  rw [iIndepFun_iff_map_fun_eq_pi_map hm]
  have := fun i => (Measure.isProbabilityMeasure_map_iff (hm i)).2 (inferInstance : IsProbabilityMeasure P)
  refine (Measure.pi_eq_generateFrom (C := fun _ => pi univ '' pi univ fun _ : κ => {s : Set ℝ | MeasurableSet s})
    (fun _ => generateFrom_pi) (fun _ => isPiSystem_pi)
    (fun i => ⟨fun _ => univ, fun _ => ⟨fun _ => univ, fun _ _ => by rw [mem_ofPred_eq]; exact MeasurableSet.univ, pi_univ _⟩, fun _ => measure_lt_top _ _,
      iUnion_const _⟩) fun s hs => ?_).symm
  choose b hb hbs using hs
  have hb' : ∀ i k, MeasurableSet (b i k) := fun i k => by simpa only [mem_ofPred_eq] using hb i k (mem_univ k)
  have h1 : ∀ i, (P.map fun ω (k : κ) => D (k, i) ω) (s i) = ∏ k, (P.map (D (k, i))) (b i k) := by
    intro i
    rw [(h.precomp (g := fun k : κ => (k, i)) fun a b hab => (Prod.ext_iff.1 hab).1).map_fun_eq_pi_map fun k => hD _,
      ← hbs i, Measure.pi_pi]
  have h2 : (P.map fun ω i (k : κ) => D (k, i) ω) (pi univ s) = (P.map fun ω p => D p ω) (pi univ fun p => b p.2 p.1) := by
    rw [Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hm), 
      Measure.map_apply_of_aemeasurable (AEMeasurable.of_eval hD) (MeasurableSet.univ_pi fun p => hb' _ _)]
    · congr 1
      ext ω
      simp only [← hbs, mem_preimage, mem_univ_pi, Prod.forall]
      exact forall_comm
    · exact MeasurableSet.univ_pi fun i => by rw [← hbs i]; exact MeasurableSet.univ_pi (hb' i)
  rw [h2, h.map_fun_eq_pi_map hD, Measure.pi_pi, Fintype.prod_prod_type, Finset.prod_comm]
  simp_rw [h1]

lemma identDistrib_add {U V U' V' : Ω → ℝ} (hU : IdentDistrib U U' P P) (hV : IdentDistrib V V' P P)
    (h : IndepFun U V P) (h' : IndepFun U' V' P) : IdentDistrib (fun ω => U ω + V ω) (fun ω => U' ω + V' ω) P P := by
  have : IdentDistrib (fun ω => (U ω, V ω)) (fun ω => (U' ω, V' ω)) P P :=
    ⟨hU.aemeasurable_fst.prodMk hV.aemeasurable_fst, hU.aemeasurable_snd.prodMk hV.aemeasurable_snd, by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable_fst hV.aemeasurable_fst).1 h,
        (indepFun_iff_map_prod_eq_prod_map_map hU.aemeasurable_snd hV.aemeasurable_snd).1 h', hU.map_eq, hV.map_eq]⟩
  exact this.comp measurable_add

variable {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- No jump at a fixed time. -/
theorem ae_jump_zero (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (t : ℝ≥0) : ∀ᵐ ω ∂P, jump (path X ω) t = 0 := by
  obtain ⟨N, hNm, hN, h⟩ := Pf.S27_F1.stable_jumps hX hp one_pos
  have hA : MeasurableSet ({t} ×ˢ univ : Set (ℝ≥0 × ℝ)) := (measurableSet_singleton t).prod .univ
  have hl : leb {t} = 0 := by
    rw [Pf.S27_F1.leb_apply (measurableSet_singleton _)]
    refine measure_mono_null (t := {(t : ℝ)}) (fun x hx => ?_) Real.volume_singleton
    obtain ⟨h1, h2⟩ := hx
    rw [mem_preimage, mem_singleton_iff] at h1
    rw [mem_singleton_iff, ← h1, Real.coe_toNNReal x h2]
  have h0 : Pf.S27_F1.IntSt 1 p ({t} ×ˢ univ) = 0 := by
    rw [Pf.S27_F1.IntSt, Measure.prod_prod, hl, zero_mul]
  have h1 : ∀ᵐ ω ∂P, N ω ({t} ×ˢ univ) = 0 := by
    have h2 := MoT.POIA.mean_set hN hA (by rw [h0]; exact ENNReal.zero_ne_top)
    rw [h0] at h2
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp hNm)).1 h2
  filter_upwards [h1, h] with ω h2 ⟨_, h3, _, h4⟩
  by_contra hne
  have h5 : t ∈ jumps (path X ω) := lt_of_le_of_ne (h3 t) (Ne.symm hne)
  rw [h4, markMeasure, Measure.sum_apply _ hA, ENNReal.tsum_eq_zero] at h2
  have h6 := h2 ⟨t, h5⟩
  rw [Measure.dirac_apply' _ hA] at h6
  simp at h6

end MoT.S27F4
