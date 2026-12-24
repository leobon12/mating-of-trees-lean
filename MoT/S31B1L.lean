import MoT.S31B1A
import MoT.S31B1J
import MoT.S31CH

/-!
# Piece 31.B1, part L: almost every critical chain comes from a sample with its restart

`restart_ae`, from the restart of the path (`exists_restart`), the decoder of the half (23.T10), the independence and the law of the half (19.1), and
the critical chords of the future half (`S31CH.crit_half`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc MoT.For MoT.Lev MoT.Sk28 MoT.S33J1

variable {γ : ℝ}

theorem dy_range (n : ℕ) (t : ℝ≥0) : ∃ i : ℕ, dy n t = (i + 1) / 2 ^ n := ⟨_, rfl⟩

theorem restart_ae (hγ : Zip.Range γ) : ∃ (β : ℝ≥0 → ℝ) (κ : ℝ≥0) (B : FSurf γ × FSurf γ → Chain (DBead γ 1)) (R : Pth → Chain (DBead γ 1)), 0 < κ ∧
    Measurable R ∧ Measurable B ∧ ∀ u : ℝ≥0, 0 < β u ∧ β u < 1 ∧ ∀ᵐ c ∂(critOut γ).map (beads γ), ∃ h η block emb mark z ℓ T, R z = c ∧
      Restart γ (β u) κ B R u h η block emb mark z ℓ T := by
  have hγ' := range_mem hγ
  obtain ⟨C, κ, hC, hκ, hlaw, H⟩ := MoT.S31CH.crit_half hγ
  obtain ⟨G, hG, hT10⟩ := MoT.JNH.T10_half_decoder γ hγ'
  obtain ⟨B, hB, hch⟩ := chain_ae hγ
  obtain ⟨σ, ρ, hσ, hρ, hpair⟩ := exists_pair hγ
  let R : Pth → Chain (DBead γ 1) := fun w => C (G .right (ext w))
  have hR : Measurable R := hC.comp ((hG _).comp measurable_ext)
  suffices HH : ∀ u : ℝ≥0, ∃ β : ℝ, 0 < β ∧ β < 1 ∧ ∀ᵐ c ∂(critOut γ).map (beads γ), ∃ h η block emb mark z ℓ T, R z = c ∧
      Restart γ β κ B R u h η block emb mark z ℓ T by
    choose β h1 h2 h3 using HH
    exact ⟨β, κ, B, R, hκ, hR, hB, fun u => ⟨h1 u, h2 u, h3 u⟩⟩
  intro u
  obtain ⟨P, h, ξ, hC', hstd⟩ := exists_sample hγ
  have hP := hC'.prob
  have hZ := planar_of_pair (hpair P h ξ hC') (abs_le.2 ⟨by linarith [hρ.1], hρ.2.le⟩)
  obtain ⟨β, h0β, hβ1, X, ℓ, T, hX, hT, hXZ, hclk, hlT, hln⟩ := exists_restart hσ hρ hZ (κ * u)
  refine ⟨β, h0β, hβ1, ?_⟩
  obtain ⟨block, emb, mark, hH⟩ := H P h ξ hC'
  have hρ' : -1 < ρ ∧ ρ < 1 := ⟨by linarith [hρ.1], hρ.2⟩
  -- the path from the time `a` on
  have hinc : ∀ᵐ x ∂P, ∀ a : ℝ≥0, incr (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) a = after (X x) a := by
    filter_upwards [hXZ] with x hx a
    funext t; unfold incr after; rw [hx, hx]; push_cast; rfl
  have hhalf : ∀ a : ℝ≥0, ∀ᵐ x ∂P, ∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a .right r ∧ C (beads γ r) = R (afterC a (X x)) := fun a => by
    obtain ⟨r, -, h2, -⟩ := MoT.SkB.prop19_1 γ hγ' P h ξ hC' a
    filter_upwards [h2, hT10 P h ξ hC' a .right, hinc] with x k1 k2 k3
    refine ⟨_, k1 .right, ?_⟩
    show _ = C (G .right (ext (afterC a (X x))))
    rw [k2 _ (k1 .right)]
    congr 2; funext t
    unfold ext
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, ite_eq_left ht]
      have := congrFun (k3 a) t.toNNReal
      unfold incr at this
      rw [Real.coe_toNNReal _ ht] at this
      rw [show Side.sign .right * t = t from one_mul t]
      exact this
    · rw [ite_eq_right ht, ite_eq_right ht]
  have hcrit : ∀ a : ℝ≥0, ∀ᵐ x ∂P, ∀ l, IsClock (ancFree (after (X x) a)) l → GapClock β (ancFree (after (X x) a)) l →
      ∀ m, beads γ m = R (afterC a (X x)) →
        CritHalf γ κ (h x) (quantumCurve γ (h x) (ξ x)).η a (after (X x) a) l (block x) (emb x) (mark x) m := fun a => by
    filter_upwards [hH a, hhalf a, hinc] with x k1 ⟨r, k2, k3⟩ k4 l h1 h2 m hm
    have k5 := k1 β l h0β hβ1
    rw [k4 a] at k5
    exact k5 h1 h2 r k2 m (hm.trans k3.symm)
  -- the path starts at zero
  have hX0 : ∀ᵐ x ∂P, X x 0 = 0 ∧ afterC 0 (X x) = X x := by
    filter_upwards [hXZ, (hpair P h ξ hC').zero] with x k1 k2
    have e : X x 0 = 0 := by rw [k1]; exact k2
    refine ⟨e, ContinuousMap.ext fun t => ?_⟩
    show X x (0 + t) - X x 0 = X x t
    rw [e, zero_add, sub_zero]
  -- the law of the chain
  have hRl : P.map (R ∘ X) = (critOut γ).map (beads γ) := by
    obtain ⟨r, h1, h2, h3⟩ := MoT.SkB.prop19_1 γ hγ' P h ξ hC' ((0 : ℝ≥0) : ℝ)
    have hb : AEMeasurable (fun x => beads γ (r .right x)) P := (measurable_beads γ 1).comp_aemeasurable (h1 _)
    have hb' : AEMeasurable (fun x => beads γ (r .left x)) P := (measurable_beads γ 1).comp_aemeasurable (h1 _)
    have h4 : P.map (fun x => beads γ (r .right x)) = halfLaw γ := by
      have := congrArg (Measure.map Prod.snd) h3
      have hp : IsProbabilityMeasure (halfLaw γ) := by
        have := measurable_beads γ 1
        unfold halfLaw; exact (Measure.isProbabilityMeasure_map_iff this.aemeasurable).2 inferInstance
      rw [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hb'.prodMk hb), Measure.map_snd_prod, measure_univ, one_smul] at this
      exact this
    rw [← hlaw, ← h4, AEMeasurable.map_map_of_aemeasurable hC.aemeasurable hb]
    refine Measure.map_congr ?_
    filter_upwards [hhalf 0, h2, hT10 P h ξ hC' ((0 : ℝ≥0) : ℝ) .right, hX0] with x ⟨r', k1, k2⟩ k3 k4 k5
    show R (X x) = C (beads γ (r .right x))
    rw [← k5.2, ← k2, k4 _ k1, k4 _ (k3 .right)]
  -- what almost every path has
  have hcanX : ∀ᵐ x ∂P, Can γ β κ B R (X x) := by
    have h1 : ∀ᵐ x ∂P, R (X x) ∈ S05M5.Neat γ 1 ∧ ∀ m, beads γ m = R (X x) → Mid γ B m := by
      rw [← hRl] at hch
      exact ae_of_ae_map (hR.comp hX).aemeasurable hch
    filter_upwards [h1, hX0, hclk, hcrit 0, hXZ, Pf.S02_C7.simMin_zero_lim hσ hρ hZ] with x k1 k2 k3 k4 k5 k6
    have e : after (X x) 0 = X x := congrArg DFunLike.coe k2.2
    rw [e, k2.2] at k4
    have e' : Lev.path (fun (t : ℝ≥0) x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) x = X x := funext fun t => (k5 t).symm
    rw [e'] at k6
    refine ⟨k2.1, k1.1, k1.2, k6, ℓ x, k3.1, k3.2.1, fun m hm => ?_⟩
    have K := k4 _ k3.1 k3.2.1 m hm
    obtain ⟨φ, W, w1, w2⟩ := K.weld
    refine ⟨K.path, φ, W, fun k hk => ?_, w2⟩
    obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨g, d, w3, -⟩ := w1 k l p hp
    exact ⟨g, d, w3⟩
  have hcan : ∀ᵐ w ∂P.map X, Can γ β κ B R w := N22_1Fin.ae_map_of_ae' hX hstd (N37_4Fin.stdAe_std _) hcanX
  have hAm : ∀ {S : _ → ℝ≥0}, Measurable S → Measurable fun x => afterC (S x) (X x) := fun hS => afterC_cont.measurable.comp (hS.prodMk hX)
  have hdm : ∀ n, Measurable (dy n) := fun n => by unfold dy; fun_prop
  have hdT : ∀ n, Measurable fun x => dy n (T x) := fun n => (hdm n).comp hT
  have hcanT : ∀ᵐ x ∂P, Can γ β κ B R (afterC (T x) (X x)) := ae_of_ae_map (hAm hT).aemeasurable (by rw [hlT]; exact hcan)
  have hcanN : ∀ᵐ x ∂P, ∀ n, Can γ β κ B R (afterC (dy n (T x)) (X x)) :=
    ae_all_iff.2 fun n => ae_of_ae_map (hAm (hdT n)).aemeasurable (by rw [hln n]; exact hcan)
  have hlim : ∀ᵐ x ∂P, ∀ n κ', (∀ᶠ N in atTop, look γ R n (afterC (dy N (T x)) (X x)) = κ') → look γ R n (afterC (T x) (X x)) = κ' :=
    ae_all_iff.2 fun n => by
      have := S05M5.std_dec (n := 1)
      have hW : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
      exact finally_const (W := P.map X) (hAm hT) (fun N => hAm (hdT N)) hln (ae_of_all _ fun x =>
        (afterC_cont.tendsto (T x, X x)).comp ((dy_lim (T x)).prodMk_nhds tendsto_const_nhds)) (measurable_look hR n)
  rw [← hRl]
  refine N22_1Fin.ae_map_of_ae' (hR.comp hX) hstd (by rw [hRl]; exact stdAe_chain hγ) ?_
  filter_upwards [hcanX, hcanT, hcanN, hlim, hclk, hcrit 0, ae_all_iff.2 fun n : ℕ => ae_all_iff.2 fun i : ℕ => hcrit ((i + 1) / 2 ^ n)]
    with x k1 k2 k3 k4 k5 k6 k7
  refine ⟨h x, (quantumCurve γ (h x) (ξ x)).η, block x, emb x, mark x, X x, ℓ x, T x, rfl, k1, k5.1, k5.2.1, k5.2.2, k2, k3, ?_, k4⟩
  rintro a (rfl | ⟨n, rfl⟩)
  · exact k6
  · obtain ⟨i, hi⟩ := dy_range n (T x)
    rw [hi]; exact k7 n i

end MoT.S31B1
