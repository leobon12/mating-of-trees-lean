import MoT.S33M3J
import MoT.S32L6CH
import MoT.LevGood
import MoT.S33M1
import MoT.S33M2

/-!
# 33.M3, part N: the start at zero

`good_ae`: almost every path satisfies the hypotheses of the parts F to K. `zero_law`: the record read backwards has the law of the forward
record, and almost surely it is a good record whose passages are the old ones read backwards.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C MoT.Zip MoT.Sk33

/-- **Almost every path is good.** -/
theorem good_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p a : ℝ} {X : ℝ≥0 → Ω → ℝ}
    (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (ha : 0 < a) : ∀ᵐ ω ∂P, Pa (path X ω) a ∧ Pc p (path X ω) := by
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps hX hp one_pos
  filter_upwards [MoT.S27F4.ae_isGoodPath hp one_pos hX, MoT.Pf.S27_F3.f3_both_signs hp hX, hae, ae_uniform hN hNm one_pos hp, ae_fin hN hNm one_pos hp]
    with ω h1 h2 h3 h4 h5
  obtain ⟨-, -, h6, h7⟩ := h3
  refine ⟨⟨h1, h1.core, ha, ?_⟩, ⟨fun n t => ?_, fun T => ?_⟩⟩
  · refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) zero_le
    obtain ⟨⟨t, ht, ht'⟩, -⟩ := h2 ε hε
    rw [zero_add]
    have h9 : t ∈ {t : ℝ≥0 | path X ω t < -(0 : ℝ)} := by rw [neg_zero]; exact ht'
    exact (csInf_le (OrderBot.bddBelow _) h9).trans ht
  · rw [← h7]; exact h5.1 n t
  · have := h4 T
    rw [← h7]
    exact this.congr_right fun t _ => (congrFun h6 t).symm

section Zero

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 : Type} [MeasurableSpace 𝓓] [StandardBorelSpace 𝓓]

theorem zero_law (K : Kernel ℝ 𝓓) [IsMarkovKernel K] [Nonempty 𝓓] (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (D : ℝ≥0 → Ω → 𝓓)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => K (jump (path X ω) r))) {a : ℝ} (ha : 0 < a) :
    let F := fun ω => Fw (path X ω) (path D ω) a
    IdentDistrib (fun ω => dec (refl p a (F ω))) F P P ∧ (∀ᵐ ω ∂P, Gd p a (dec (refl p a (F ω)))) ∧ ∀ᵐ ω ∂P, Cn p a (refl p a (F ω)) := by
  intro F
  have hg := good_ae hp hX ha
  have hM2 := fun n => MoT.S33M2.n33_M2 K hp hX D hD ha (en_pos n) (Nn_pos n)
  have hR : ∀ n, IdentDistrib (fun ω => rearrRec (path X ω) (path D ω) a (en n) (Nn n)) F P P := fun n =>
    (hM2 n).1.trans (IdentDistrib.of_ae_eq (hM2 n).1.aemeasurable_snd (hg.mono fun ω h => h.1.fwd_eq))
  have hG : ∀ᵐ ω ∂P, Gd p a (F ω) := hg.mono fun ω h => h.1.gd h.2
  have hGn : ∀ᵐ ω ∂P, ∀ n, Gd p a (rearrRec (path X ω) (path D ω) a (en n) (Nn n)) :=
    ae_all_iff.2 fun n => (hR n).symm.ae_snd (p := fun ρ => Gd p a ρ) measurableSet_Gd hG
  refine passage_limit hR hG ?_
  filter_upwards [hg, hGn, ae_all_iff.2 fun n => (hM2 n).2, MoT.S33M1.separation hp hX] with ω h1 h2 h3 h4
  obtain ⟨hP, hc⟩ := h1
  have hcad : IsCadlag (path X ω) := hP.good.cadlag
  have hlim : ∀ r ∈ segJumps (path X ω) 0 a, Tendsto (fun n => rearrStart (path X ω) a (en n) (Nn n) r) atTop
      (𝓝 (lineTime (path X ω) a - circleTime (path X ω) r 0)) := fun r hr => by
    obtain ⟨hr1, hr2⟩ := hP.mem_seg.1 hr
    refine tendsto_rearr hP.bdd (S33M1.countable_jumps hcad) ha hr2.le (S32L5.leb_Ioo) (S32L6C.leb_Iic _).ne (h4.2.1 r hr1) ?_
    filter_upwards [h4.2.2.1] with t ht using ht r hr1
  exact ⟨segJumps (path X ω) 0 a, cc _ _ a, fun n r => rearrStart (path X ω) a (en n) (Nn n) r, fun r => (r : ℝ≥0),
    fun r => lineTime (path X ω) a - circleTime (path X ω) r 0,
    fun u => lineTime (path X ω) a - lineTime (path X ω) ((1 - (u : ℚ)) * a),
    fun r u => lineTime (path X ω) a - circleTime (path X ω) r ((1 - (u : ℚ)) * jump (path X ω) r), hP.fam,
    fun n => hP.rearr_eq _ _, rfl, fun r => hlim r r.2, fun u => hP.lim_line h2 (fun n => (h3 n).2.2) u,
    fun r u => hP.lim_circle h2 r.2 (fun n => ((h3 n).2.1 r r.2).2.2.2) (hlim r r.2) u, hP.refl_eq hc⟩

end Zero

end MoT.S33M3
