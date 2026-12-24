import IGBlueprint.Lib.N17_2
import IGBlueprint.Lib.N13_1FinPull
import IGBlueprint.Lib.CurveMeasBase
import IGBlueprint.Lib.N1_1Join

/-!
# 18.N18.7, helper on curves

Common tails of two curves stay common further on: if the parts of `A` from `r` and of `B` from `q` are the same curve, then
for every `r' ∈ [r, 1)` there is `q' ∈ [q, 1]` with the parts from `r'` and `q'` the same, and `A(r') = B(q')`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.CurveMeas
open scoped NNReal ENNReal Real

namespace MoT.Pf.S18_N7

attribute [local instance] CurveBorel.sphMetric

theorem aff_val {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (s : unitInterval) :
    (aff a 1 s : ℝ) = a + (1 - a) * (s : ℝ) := by
  have h1 : 0 ≤ (1 - a) * (s : ℝ) := mul_nonneg (by linarith [ha.2]) s.2.1
  have h2 : (1 - a) * (s : ℝ) ≤ 1 - a := mul_le_of_le_one_right (by linarith [ha.2]) s.2.2
  have hm : a + (1 - a) * (s : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1], by linarith⟩
  simp [aff, projIcc_of_mem _ hm]

/-- Reparametrizing and then cutting is cutting and then reparametrizing. -/
theorem ofRaw_partOf_perm (p : RawCurve) (e : unitInterval ≃o unitInterval) (σ : unitInterval) (hσ : (σ : ℝ) < 1) :
    Curve.ofRaw (partOf (p.comp ⟨e, e.continuous⟩) σ 1) = Curve.ofRaw (partOf p (e σ) 1) := by
  set τ : unitInterval := e σ with hτ
  have hτ1 : (τ : ℝ) < 1 := by
    have h1 : σ < (1 : unitInterval) := by exact_mod_cast hσ
    have h2 := e.strictMono h1
    have h3 : e (1 : unitInterval) = 1 := e.map_top
    rw [h3] at h2
    exact_mod_cast h2
  have hpos : (0 : ℝ) < 1 - τ := by linarith
  have mem : ∀ u : unitInterval, ((e (aff σ 1 u) : ℝ) - τ) / (1 - τ) ∈ Icc (0 : ℝ) 1 := by
    intro u
    have h1 : σ ≤ aff σ 1 u := by
      rw [← Subtype.coe_le_coe, aff_val σ.2]
      have := mul_nonneg (show (0 : ℝ) ≤ 1 - σ by linarith) u.2.1
      linarith
    have h2 : (τ : ℝ) ≤ e (aff σ 1 u) := Subtype.coe_le_coe.2 (e.monotone h1)
    refine ⟨div_nonneg (by linarith) hpos.le, (div_le_one hpos).2 (by linarith [(e (aff σ 1 u)).2.2])⟩
  let d : unitInterval → unitInterval := fun u => ⟨_, mem u⟩
  have hd : StrictMono d := by
    intro u v huv
    rw [← Subtype.coe_lt_coe]
    have h1 : aff σ 1 u < aff σ 1 v := by
      rw [← Subtype.coe_lt_coe, aff_val σ.2, aff_val σ.2]
      have := mul_lt_mul_of_pos_left (Subtype.coe_lt_coe.2 huv) (show (0 : ℝ) < 1 - σ by linarith)
      linarith
    have h2 : (e (aff σ 1 u) : ℝ) < e (aff σ 1 v) := Subtype.coe_lt_coe.2 (e.strictMono h1)
    exact div_lt_div_of_pos_right (by linarith) hpos
  have hsur : Function.Surjective d := by
    intro w
    have hw1 : 0 ≤ (1 - (τ : ℝ)) * w := mul_nonneg hpos.le w.2.1
    have hw2 : (1 - (τ : ℝ)) * w ≤ 1 - τ := mul_le_of_le_one_right hpos.le w.2.2
    have hm : (τ : ℝ) + (1 - τ) * w ∈ Icc (0 : ℝ) 1 := ⟨by linarith [τ.2.1], by linarith⟩
    set y : unitInterval := e.symm ⟨_, hm⟩ with hy
    have hey : e y = ⟨_, hm⟩ := e.apply_symm_apply _
    have hσy : σ ≤ y := by
      rw [← e.le_iff_le, hey, ← hτ, ← Subtype.coe_le_coe]
      show (τ : ℝ) ≤ τ + (1 - τ) * w
      linarith
    have hσ0 : (0 : ℝ) < 1 - σ := by linarith
    have hu : ((y : ℝ) - σ) / (1 - σ) ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.2 (Subtype.coe_le_coe.2 hσy)) hσ0.le, (div_le_one hσ0).2 (by linarith [y.2.2])⟩
    refine ⟨⟨_, hu⟩, ?_⟩
    have haff : aff σ 1 ⟨_, hu⟩ = y := by
      apply Subtype.ext
      rw [aff_val σ.2]
      show (σ : ℝ) + (1 - σ) * (((y : ℝ) - σ) / (1 - σ)) = y
      rw [mul_div_cancel₀ _ hσ0.ne']
      ring
    apply Subtype.ext
    show ((e (aff σ 1 ⟨_, hu⟩) : ℝ) - τ) / (1 - τ) = w
    rw [haff, hey]
    show ((τ : ℝ) + (1 - τ) * w - τ) / (1 - τ) = w
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hpos.ne']
  let E : unitInterval ≃o unitInterval := StrictMono.orderIsoOfSurjective d hd hsur
  have key : partOf (p.comp ⟨e, e.continuous⟩) σ 1 = (partOf p τ 1).comp ⟨E, E.continuous⟩ := by
    ext u
    show p (e (aff σ 1 u)) = p (aff τ 1 (d u))
    congr 1
    apply Subtype.ext
    rw [aff_val τ.2]
    show (e (aff σ 1 u) : ℝ) = τ + (1 - τ) * (((e (aff σ 1 u) : ℝ) - τ) / (1 - τ))
    rw [mul_div_cancel₀ _ hpos.ne']
    ring
  rw [key, N13_1Fin.ofRaw_perm]

/-- Common tails persist, for raw curves. -/
theorem ofRaw_tail_later (p p' : RawCurve) (h : Curve.ofRaw p = Curve.ofRaw p') (σ : unitInterval) (hσ : (σ : ℝ) < 1) :
    ∃ τ : unitInterval, Curve.ofRaw (partOf p σ 1) = Curve.ofRaw (partOf p' τ 1) := by
  have h0 : matchCost p p' = 0 := IGBlueprint.Lib.matchCost_eq_zero_of_ofRaw_eq h
  have ex : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, CurveBorel.mc p p' e < 1 / ((n : ℝ) + 1) := by
    intro n
    have h1 : sInf {r | ∃ e : unitInterval ≃o unitInterval, r = CurveBorel.mc p p' e} < 1 / ((n : ℝ) + 1) := by
      rw [← CurveBorel.matchCost_eq, h0]; positivity
    obtain ⟨_, ⟨e, rfl⟩, he⟩ := exists_lt_of_csInf_lt (CurveBorel.costs_nonempty p p') h1
    exact ⟨e, he⟩
  choose e he using ex
  obtain ⟨τ, -, φ, hφ, hlim⟩ := isCompact_univ.tendsto_subseq (x := fun n => e n σ) (fun _ => mem_univ _)
  refine ⟨τ, ?_⟩
  let g : ℕ → RawCurve := fun n => p'.comp ⟨e (φ n), (e (φ n)).continuous⟩
  have hg : Tendsto g atTop (𝓝 p) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [ContinuousMap.dist_lt_iff hε]
    intro u
    have h1 : N ≤ φ n := hn.trans hφ.le_apply
    have h2 : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ h1)
    rw [dist_comm]
    exact lt_of_le_of_lt ((CurveBorel.dist_le_sdist _ _).trans (CurveBorel.le_mc _ _ _ _))
      (lt_of_lt_of_le (he (φ n)) (h2.trans hN.le))
  have hmem : ∀ n, ((g n, p'), ((σ : ℝ), (e (φ n) σ : ℝ))) ∈ tailRel := by
    intro n
    exact ofRaw_partOf_perm p' (e (φ n)) σ hσ
  have hconv : Tendsto (fun n => ((g n, p'), ((σ : ℝ), (e (φ n) σ : ℝ)))) atTop (𝓝 ((p, p'), ((σ : ℝ), (τ : ℝ)))) :=
    (hg.prodMk_nhds tendsto_const_nhds).prodMk_nhds
      (tendsto_const_nhds.prodMk_nhds ((continuous_subtype_val.tendsto τ).comp hlim))
  exact isClosed_tailRel.mem_of_tendsto hconv (Eventually.of_forall hmem)

/-- **Common tails of two curves stay common further on.** -/
theorem sub_tail {A B : Curve} {r q r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (h : A.part r 1 = B.part q 1) (h1 : r ≤ r') (h2 : r' < 1) :
    ∃ q' ∈ Icc q 1, A.part r' 1 = B.part q' 1 ∧ A.run r' = B.run q' := by
  have hr1 : (0 : ℝ) < 1 - r := by linarith
  have hσ : (r' - r) / (1 - r) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith) hr1.le, (div_le_one hr1).2 (by linarith)⟩
  set σ : unitInterval := ⟨_, hσ⟩ with hσdef
  have hσ1 : (σ : ℝ) < 1 := (div_lt_one hr1).2 (by linarith)
  rw [part_eq_partOf, part_eq_partOf] at h
  obtain ⟨τ, hτ⟩ := ofRaw_tail_later _ _ h σ hσ1
  set q' : ℝ := q + (1 - q) * τ with hq'
  have hq1 : 0 ≤ (1 - q) * (τ : ℝ) := mul_nonneg (by linarith [hq.2]) τ.2.1
  have hq2 : (1 - q) * (τ : ℝ) ≤ 1 - q := mul_le_of_le_one_right (by linarith [hq.2]) τ.2.2
  have hq'm : q' ∈ Icc q 1 := ⟨by rw [hq']; linarith, by rw [hq']; linarith⟩
  have hr'm : r' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], h2.le⟩
  have hq'01 : q' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hq.1, hq'm.1], hq'm.2⟩
  have comp : ∀ (c : RawCurve) (a b : ℝ) (ρ : unitInterval), a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 →
      b = a + (1 - a) * ρ → partOf (partOf c a 1) ρ 1 = partOf c b 1 := by
    intro c a b ρ ha hb hab
    ext u
    show c (aff a 1 (aff ρ 1 u)) = c (aff b 1 u)
    congr 1
    apply Subtype.ext
    rw [aff_val ha, aff_val ρ.2, aff_val hb, hab]
    ring
  have hA : partOf (partOf A.rep r 1) σ 1 = partOf A.rep r' 1 := by
    refine comp _ r r' σ hr hr'm ?_
    show r' = r + (1 - r) * ((r' - r) / (1 - r))
    rw [mul_div_cancel₀ _ hr1.ne']; ring
  have hB : partOf (partOf B.rep q 1) τ 1 = partOf B.rep q' 1 := comp _ q q' τ hq hq'01 hq'
  rw [hA, hB, ← part_eq_partOf, ← part_eq_partOf] at hτ
  refine ⟨q', hq'm, hτ, ?_⟩
  have := congrArg Curve.start hτ
  rwa [N1_1J.part_start, N1_1J.part_start] at this

end MoT.Pf.S18_N7
