import MoT.Sk33Join

/-!
# Piece 31.B5b, part A: the process of a shifted list, and the times of the disks

`comp_shift`: if the compensated sums of a list converge at all times, the process of the list after `u` is `y (u + ·) - y u`. `ae_sides`: for the two
lists of the chord they do converge; no disk is disconnected at a fixed time; two disks of different sides are not disconnected at the same
time (the two lists are independent Poisson processes, and the times of their union are different).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B5B

open MoT.Zip MoT.Sk31
open MoT.Pf.S27_F1 (Sn Phi un un_pos mm IntSt PiSt shiftM)

/-! ## The two lists of the chord -/

variable {γ : ℝ} {x : HField × Curve} {e : Side}

theorem ae_sides {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} (hγ : Zip.Range γ)
    (H : Setting γ P h c) (u : ℝ≥0) : ∀ᵐ ω ∂P, Sides γ (h ω, c ω) u := by
  have := H.prob
  have hp : 1 < pIdx γ ∧ pIdx γ < 2 := For.index_range hγ
  obtain ⟨h1, h2, -, h4, -⟩ := MoT.Sk33.n33_2 hγ H
  choose N hNm hN hae using fun e => MoT.Pf.S27_F1.stable_jumps (h1 e) hp one_pos
  -- the counting measure of the jumps is the list without marks
  have key : ∀ᵐ ω ∂P, ∀ e, pr (cutList γ (h ω, c ω) e) = N e ω ∧
      cutList γ (h ω, c ω) e = Lev.markMeasure {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0}
        (fun u => (-Lev.jump (netPath γ (h ω, c ω) e) u, markAt γ (h ω, c ω) e u)) ∧
      N e ω = Lev.markMeasure {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0} fun u => -Lev.jump (netPath γ (h ω, c ω) e) u := by
    have hae' : ∀ᵐ ω ∂P, ∀ e, IsCadlag (fun t => -netPath γ (h ω, c ω) e t) ∧
        N e ω = Lev.markMeasure (Lev.jumps fun t => -netPath γ (h ω, c ω) e t) (Lev.jump fun t => -netPath γ (h ω, c ω) e t) := by
      filter_upwards [hae .left, hae .right] with ω l r e
      cases e
      · exact ⟨l.1, l.2.2.2⟩
      · exact ⟨r.1, r.2.2.2⟩
    filter_upwards [h2, hae'] with ω g1 g2 e
    obtain ⟨k1, k2⟩ := g2 e
    have k3 : N e ω = Lev.markMeasure {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0} fun u => -Lev.jump (netPath γ (h ω, c ω) e) u := by
      have e1 : (Lev.jump fun t => -netPath γ (h ω, c ω) e t) = fun u => -Lev.jump (netPath γ (h ω, c ω) e) u := funext (jump_neg k1)
      have e2 : (Lev.jumps fun t => -netPath γ (h ω, c ω) e t) = {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0} := by
        ext u
        show 0 < Lev.jump (fun t => -netPath γ (h ω, c ω) e t) u ↔ _
        rw [jump_neg k1]; exact neg_pos
      rw [k2, e1, e2]
    have k4 := g1 e
    exact ⟨by rw [k3, ← pr_mark _ _ fun u => markAt γ (h ω, c ω) e u]; exact congrArg pr k4, k4, k3⟩
  -- the two measures are independent, so their sum is a Poisson process
  have hi : IndepFun (N .left) (N .right) P :=
    (h4.comp (measurable_pr (𝓓 := For.RDisk γ)) (measurable_pr (𝓓 := For.RDisk γ))).congr
      (key.mono fun ω hω => (hω .left).1) (key.mono fun ω hω => (hω .right).1)
  have hS := MoT.POIA.add (hN .left) (hN .right) (hNm .left).aemeasurable (hNm .right).aemeasurable hi
  rw [int_add hp] at hS
  have hM := ae_all_iff.2 (MoT.Pf.S27_F1.ae_marks hS two_pos hp)
  -- nothing happens at the time `u`
  have hF : ∀ e, ∀ᵐ ω ∂P, N e ω ({u} ×ˢ univ) = 0 := fun e => by
    have hA : MeasurableSet (({u} : Set ℝ≥0) ×ˢ (univ : Set ℝ)) := (measurableSet_singleton _).prod .univ
    have h0 : IntSt 1 (pIdx γ) (({u} : Set ℝ≥0) ×ˢ (univ : Set ℝ)) = 0 := by
      have : Lev.leb {u} = 0 := by
        rw [MoT.Pf.S27_F1.leb_apply (measurableSet_singleton _)]
        refine measure_mono_null (t := {(u : ℝ)}) (fun x hx => ?_) Real.volume_singleton
        obtain ⟨h1, h2⟩ := hx
        rw [mem_preimage, mem_singleton_iff] at h1
        rw [mem_singleton_iff, ← h1, Real.coe_toNNReal x h2]
      rw [IntSt, Measure.prod_prod, this, zero_mul]
    have h2 := MoT.POIA.mean_set (hN e) hA (by rw [h0]; exact ENNReal.zero_ne_top)
    rw [h0] at h2
    exact (lintegral_eq_zero_iff ((Measure.measurable_coe hA).comp (hNm e))).1 h2
  have hU := fun e => MoT.Pf.S27_F1.ae_uniform (hN e) (hNm e) one_pos hp
  have hI := fun e => MoT.Pf.S27_F1.ae_fin (hN e) (hNm e) one_pos hp
  filter_upwards [key, hM, hF .left, hF .right, hU .left, hU .right, hI .left, hI .right] with ω g1 g2 f1 f2 u1 u2 i1 i2
  have f : ∀ e, N e ω ({u} ×ˢ univ) = 0 := fun e => by cases e <;> assumption
  have u' : ∀ e, ∀ T : ℝ≥0, TendstoUniformlyOn (fun n t => Sn 1 (pIdx γ) (N e ω) n t) (Phi 1 (pIdx γ) (N e ω)) atTop (Iic T) := fun e => by
    cases e <;> assumption
  have i : ∀ e, ∀ (n : ℕ) (t : ℝ≥0), ∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N e ω ≠ ⊤ := fun e => by
    cases e
    · exact i1.1
    · exact i2.1
  have hun : ∀ z : ℝ, 0 < z → ∃ n, un n < z := fun z hz => exists_pow_lt_of_lt_one hz (by norm_num)
  refine ⟨fun e => ?_, fun e U b hb hu => ?_, ?_⟩
  · rw [(g1 e).1]
    exact ⟨i e, fun t => (u' e t).tendsto_at (mem_Iic.2 le_rfl)⟩
  · have hj := time_jump (g1 e).2.1 hb
    rw [hu] at hj
    have h3 := mark_pos (J := {u | Lev.jump (netPath γ (h ω, c ω) e) u < 0}) (y := fun u => -Lev.jump (netPath γ (h ω, c ω) e) u) hj (neg_pos.2 hj)
    rw [← (g1 e).2.2] at h3
    have h4 : N e ω ({u} ×ˢ Ioi 0) = 0 := measure_mono_null (prod_mono subset_rfl (subset_univ _)) (f e)
    rw [h4] at h3
    exact absurd h3 (by simp)
  · have main : ∀ U U' b b', IsBubble (capOf (c ω)) .left U b → IsBubble (capOf (c ω)) .right U' b' →
        closeNat γ (h ω, c ω) U ≠ closeNat γ (h ω, c ω) U' := by
      intro U U' b b' hb hb' ht
      have j1 := time_jump (g1 .left).2.1 hb
      have j2 := time_jump (g1 .right).2.1 hb'
      rw [← ht] at j2
      obtain ⟨n1, hn1⟩ := hun _ (neg_pos.2 j1)
      obtain ⟨n2, hn2⟩ := hun _ (neg_pos.2 j2)
      have a1 := mark_pos (J := {u | Lev.jump (netPath γ (h ω, c ω) .left) u < 0}) (y := fun u => -Lev.jump (netPath γ (h ω, c ω) .left) u) j1
        ((MoT.Pf.S27_F1.un_anti (le_max_left n1 n2)).trans_lt hn1)
      have a2 := mark_pos (J := {u | Lev.jump (netPath γ (h ω, c ω) .right) u < 0}) (y := fun u => -Lev.jump (netPath γ (h ω, c ω) .right) u) j2
        ((MoT.Pf.S27_F1.un_anti (le_max_right n1 n2)).trans_lt hn2)
      rw [← (g1 .left).2.2] at a1
      rw [← (g1 .right).2.2] at a2
      obtain ⟨J, m, -, hJ⟩ := g2 (max n1 n2)
      have hA : MeasurableSet (({closeNat γ (h ω, c ω) U} : Set ℝ≥0) ×ˢ Ioi (un (max n1 n2))) := (measurableSet_singleton _).prod measurableSet_Ioi
      have a3 := mark_le J m (closeNat γ (h ω, c ω) U) (Ioi (un (max n1 n2))) measurableSet_Ioi
      rw [← hJ, Measure.restrict_apply hA, inter_eq_left.2 (prod_mono (subset_univ _) subset_rfl), Measure.add_apply] at a3
      have a4 := (add_le_add a1 a2).trans a3
      norm_num at a4
    intro e e' U U' b b' hb hb' ht
    cases e <;> cases e'
    · rfl
    · exact absurd ht (main _ _ _ _ hb hb')
    · exact absurd ht.symm (main _ _ _ _ hb' hb)
    · rfl

end MoT.S31B5B
