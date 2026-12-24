import MoT.S27UBD
import MoT.S27UA
import MoT.S26DA
import MoT.S19BS
import MoT.S26TRAD

/-!
# 27.U2, part E: almost every sample is good

`ae_rooted`: the past at a fixed time `r`, by re-rooting (17.N17.6), 19.N19.3 and 19.N19.5 at the root. `ae_good`: almost every sample is `Good`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26 MoT.Lev MoT.S26TRA

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- Every list of the half has a timed form which the curve reads (19.N19.3). -/
theorem ae_half (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∃ L V F b, HalfLift γ (h x) η a e L V F b ∧ HalfRead γ (h x) η a e L V b := by
  filter_upwards [MoT.S19BRA.n19_3_lift γ hγ P h ξ hC a e, MoT.S19BRA.n19_3_read γ hγ P h ξ hC a e] with x h1 h2
  obtain ⟨L, hL⟩ := h1.1
  obtain ⟨V, F, b, H⟩ := exists_halfLift h1.2 hL
  exact ⟨L, V, F, b, H, h2 L V F b H⟩

/-- **The path from the root `r`**: seen from `r`, up to a similarity, the sample is a new coupling, whose path is the path of the increments. -/
theorem ae_seen (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (r : ℝ) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ), Coupled γ P h' ξ' ∧
      ∀ᵐ x ∂P, Seen γ (h x) (quantumCurve γ (h x) (ξ x)) r (s x) (h' x) (quantumCurve γ (h' x) (ξ' x)) ∧
        ∀ u, lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) u =
          lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (r + u) - lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r := by
  have := hC.prob
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := MoT.S17BR.n17_6_check γ hγ P h ξ hC (fun _ => r) aemeasurable_const (indepFun_const_left _ _)
  refine ⟨h', ξ', s, hC', ?_⟩
  have g0 := MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC (fun _ => r) aemeasurable_const (indepFun_const_left _ _) (Eqv (γ ^ 2)) (ae_eqv hγ)
  filter_upwards [H, g0, ae_eqv_time hγ hC 1, ae_clockable hγ hC, ae_eqv_time hγ hC' 1, ae_eqv_zero hγ hC', ae_clockable hγ hC',
    ae_goodWalks hγ hC', MoT.S19BRB.n19_7_reroot γ hγ P h ξ hC (fun _ => r) aemeasurable_const (indepFun_const_left _ _) 0] with
    x h0 a0 a1 a3 b1 b2 b3 b4 hr
  set η := quantumCurve γ (h x) (ξ x)
  set η' := quantumCurve γ (h' x) (ξ' x)
  have hg : rerootField γ (h x) η r = chg γ ⊤ (fun z => (s x : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst h0
  have hc : reroot η r = dilate (s x) η' := congrArg Prod.snd h0
  refine ⟨⟨ne_of (hs x), hg, hc⟩, fun u => ?_⟩
  have hone : (retime (reroot η r) fun t => 1 * t) = reroot η r := by
    refine congrArg Contour.mk (funext fun t => ?_)
    show (reroot η r).η (1 * t) = _
    rw [one_mul]; rfl
  have a1' : ∀ᵐ t : ℝ, Eqv (γ ^ 2) (clocked volume (reroot (reroot η r) (1 * t))) := by
    filter_upwards [(measurePreserving_add_left (volume : Measure ℝ) r).quasiMeasurePreserving.ae a1] with t ht
    rw [reroot_reroot]
    rwa [one_mul] at ht ⊢
  have key : ∀ᵐ t : ℝ, ∀ i, increment γ (rerootField γ (h x) η r) (reroot η r) i 0 t = increment γ (h' x) η' i 0 t := by
    filter_upwards [a1', b1, b4, Measure.ae_ne volume (0 : ℝ)] with t c1 c2 c3 c4 i
    obtain ⟨S, h0S, htS, hG⟩ := c3
    rw [one_mul] at c2
    rw [hg]
    have h5 := increment_dilate (κ := 1) one_pos (hs x) (hone.trans hc) hG h0S htS c4 (fun u => by rw [reroot_reroot]; exact a3 _) b3
      (by rw [reroot_reroot, add_zero]; exact a0) b2 c1 c2 i
    rwa [hone] at h5
  have e : IsPair γ (rerootField γ (h x) η r) (reroot η r) = IsPair γ (h' x) η' := by
    funext z
    refine propext (and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i).symm
  have e2 : lengthPair γ (rerootField γ (h x) η r) (reroot η r) = lengthPair γ (h' x) η' := by unfold lengthPair; rw [e]
  rw [← e2]
  exact congrFun hr.2 u

/-- **The past at a fixed time.** `g` is the function of 19.N19.5 for the past. -/
theorem ae_rooted (hγ : γ ∈ Ioo 0 2) {g : DBead γ 1 × ℝ → ℝ × ℝ}
    (hrule : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ L V F b, HalfLift γ (h x) η 0 .left L V F b → ∀ n l p, L n = some (l, p) → ∀ᵐ u, u ∈ beadTimes η 0 .left (V n) →
          ∀ i, Anc.prefixLen γ (forget L) (bankOf .left i) n < ⊤ ∧ increment γ (h x) η i 0 (0 + Side.left.sign * u) =
            coord i (g (DBead.mk γ p, u - sInf (beadTimes η 0 .left (V n)))) - (Anc.prefixLen γ (forget L) (bankOf .left i) n).toReal)
    (hC : Coupled γ P h ξ) (r : ℝ) :
    ∀ᵐ x ∂P, Rooted γ g (h x) (quantumCurve γ (h x) (ξ x)) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) r := by
  obtain ⟨h', ξ', s, hC', H⟩ := ae_seen hγ hC r
  obtain ⟨σ₀, ρ₀, -, -, h19⟩ := MoT.Sfc.thm19_3 γ hγ
  filter_upwards [H, ae_half hγ hC' 0 .left, hrule P h' ξ' hC', (h19 P h' ξ' hC').2.1] with x h1 h2 h3 h4
  refine ⟨_, _, _, h1.1, h2, fun L V F b hL n l p hn => ?_⟩
  set pre : Side → ℝ := fun i => (Anc.prefixLen γ (forget L) (bankOf .left i) n).toReal with hpre
  refine ⟨(pre .left, pre .right) - lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) r, ?_⟩
  filter_upwards [h3 L V F b hL n l p hn, (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h4.2] with u h5 h6 hu
  have h7 := fun i => (h6 i).trans (((congrArg _ (show -u = 0 + Side.left.sign * u by simp [Side.sign]))).trans (h5 hu i).2)
  have h8 := h1.2 (-u)
  have h9 : lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) (-u) =
      g (DBead.mk γ p, u - sInf (beadTimes (quantumCurve γ (h' x) (ξ' x)) 0 .left (V n))) - (pre .left, pre .right) := by
    refine coord_ext fun i => (h7 i).trans ?_
    cases i <;> rfl
  rw [h9, ← sub_eq_add_neg] at h8
  rw [sub_eq_iff_eq_add.1 h8.symm]
  abel

/-- **Almost every sample is good**, with one function `g` for all couplings. -/
theorem exists_good (hγ : γ ∈ Ioo (√2) 2) : ∃ g : DBead γ 1 × ℝ → ℝ × ℝ,
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, Good γ g (h x) (quantumCurve γ (h x) (ξ x)) (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨g, -, hrule⟩ := MoT.S19BS.n19_5 γ hγ'
  refine ⟨g .left, fun P h ξ hC => ?_⟩
  have h1 := ae_all_iff.2 fun r : ℚ => ae_rooted hγ' (fun P h ξ hC => (hrule P h ξ hC 0 .left).mono fun x hx => hx.2) hC (r : ℝ)
  filter_upwards [h1, S27UA.n27_U1 hγ P h ξ hC, S26DA.n26_D γ hγ P h ξ hC, MoT.S19BRB.n19_7_moves γ hγ' P h ξ hC 0 1 one_ne_zero] with x k1 k2 k3 k4
  exact ⟨k4.1, k2, fun a b hg => (k3 a b hg).imp fun q hq => hq.1, k1⟩

end MoT.S27UB
