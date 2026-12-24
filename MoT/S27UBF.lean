import MoT.S26TR6

/-!
# 27.U2, part F: the ancestor-free set is a null set

The set is the closed range of a stable subordinator of index `β < 1` (2.1, 2.3, 2.4), which misses each fixed `t > 0` almost surely (2.B3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Lev

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

/-- **The ancestor-free set of a planar Brownian motion with positive correlation is a null set.** -/
theorem ae_null (hσ : 0 < σ) (hρ : 0 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) : ∀ᵐ ω ∂P, leb (ancFree (path Z ω)) = 0 := by
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  obtain ⟨Z', 𝓖, hZ', h𝓖, hae⟩ := Pf.S02_C0.exists_isIncrFilt hσ hρ' hZ
  have hR := Pf.S02_C5.lemma_2_3 hσ hρ' hZ' h𝓖
  obtain ⟨β, h0, h1, ℓ, hℓ⟩ := Pf.S02_B6.lemma_2_1 hR
  obtain ⟨n, hn0, hβ, hS⟩ := S02C9.exists_sett hσ hρ hZ' h𝓖 ⟨h0, h1⟩ hℓ
  have hβ1 : β ∈ Ioo (0 : ℝ) 1 := ⟨h0, hS.h1⟩
  -- a fixed time is not in the set
  have hfix : ∀ t : ℝ≥0, 0 < t → ∀ᵐ ω ∂P, t ∉ ancFree (path Z' ω) := by
    intro t ht
    obtain ⟨Ω', mΩ', P', N', hP', -, hN⟩ := Pf.S02_B3.exists_subordinator β
    obtain ⟨T, hT, -⟩ := Pf.S02_B3b.bridge hβ1 hN
    have hlaw := Pf.S02_B6b.localTime_law h0 h1 hℓ hT.stable
    have hA : MeasurableSet {q : (ℝ≥0 → ℝ≥0) × (ℝ≥0 → ℝ≥0) | q.1 t = t} :=
      measurableSet_eq_fun ((measurable_pi_apply t).comp measurable_fst) measurable_const
    have h2 : ∀ᵐ ω ∂P', ¬ next (closure (range fun v => T v ω)) t = t := by
      filter_upwards [Pf.S02_B3b.notMem hT hβ1 ht, hT.good] with ω k1 k2 k3
      refine k1 (k3 ▸ (Pf.S02_B6.next_spec isClosed_closure (fun hb => ?_) t).1)
      obtain ⟨M, hM⟩ := hb
      obtain ⟨v, hv⟩ := (k2.2.eventually_gt_atTop M).exists
      exact absurd (hM (subset_closure ⟨v, rfl⟩)) (not_le.2 hv)
    have h3 : ∀ᵐ ω ∂P, ¬ next (ancFree (path Z' ω)) t = t := by
      rw [ae_iff] at h2 ⊢
      simp only [not_not] at h2 ⊢
      exact (hlaw.measure_mem_eq hA).trans h2
    filter_upwards [h3] with ω k1 k2
    exact k1 (le_antisymm (csInf_le (OrderBot.bddBelow _) ⟨k2, mem_Ici.2 le_rfl⟩) (le_csInf ⟨t, k2, mem_Ici.2 le_rfl⟩ fun u hu => hu.2))
  -- Fubini, in versions which are good everywhere
  obtain ⟨F, Z₁, ℓ₁, hG, he, -⟩ := S26TR6.exists_good hσ hρ hZ' (hℓ.gaps hS.h1 |>.mono fun ω k => hβ ▸ k)
  have hF : ∀ᵐ ω ∂P, F ω = ancFree (path Z' ω) := by
    filter_upwards [he, hℓ.clock] with ω k1 k2
    have k3 := hG.clock ω
    rw [k1.2] at k3
    exact Set.ext fun t => (k3.supp t).trans (k2.supp t).symm
  have hm : MeasurableSet {q : Ω × ℝ≥0 | q.2 ∈ F q.1} := by
    have e : {q : Ω × ℝ≥0 | q.2 ∈ F q.1} = ⋂ n : ℕ, {q : Ω × ℝ≥0 | ℓ₁ (q.2 - 1 / ((n : ℝ≥0) + 1)) q.1 < ℓ₁ (q.2 + 1 / ((n : ℝ≥0) + 1)) q.1} := by
      ext q
      simp only [mem_iInter]
      show q.2 ∈ F q.1 ↔ _
      rw [(hG.clock q.1).supp]
      refine ⟨fun h n => h _ (by positivity), fun h ε hε => ?_⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      exact ((hG.clock q.1).mono (tsub_le_tsub_left hn.le _)).trans_lt ((h n).trans_le ((hG.clock q.1).mono (add_le_add_right hn.le _)))
    rw [e]
    have hu : Measurable fun q : ℝ≥0 × Ω => ℓ₁ q.1 q.2 :=
      measurable_uncurry_of_continuous_of_measurable (u := ℓ₁) (fun ω => (hG.clock ω).cont) hG.measL
    exact .iInter fun n => measurableSet_lt (hu.comp ((measurable_snd.sub_const _).prodMk measurable_fst))
      (hu.comp ((measurable_snd.add_const _).prodMk measurable_fst))
  have hall : ∀ᵐ q ∂P.prod leb, q.2 ∉ F q.1 := by
    refine (Measure.ae_prod_iff_ae_ae hm.compl).2 ?_
    refine (Measure.ae_ae_comm (p := fun ω t => t ∉ F ω) hm.compl).2 ?_
    have : ∀ᵐ t ∂leb, t ≠ 0 := by
      rw [ae_iff]
      simpa using Pf.S02_B3.leb_singleton 0
    filter_upwards [this] with t ht
    filter_upwards [hF, hfix t (pos_iff_ne_zero.2 ht)] with ω k1 k2
    rwa [k1]
  filter_upwards [Measure.ae_ae_of_ae_prod hall, hF, hae] with ω k1 k2 k3
  rw [ae_iff] at k1
  simp only [not_not] at k1
  have e : path Z' ω = path Z ω := funext k3
  rw [← e, ← k2]
  exact k1

end MoT.S27UB
