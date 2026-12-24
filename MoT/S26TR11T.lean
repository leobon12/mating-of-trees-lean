import MoT.S26TR11S
import MoT.S26TR7
import MoT.S26TR11E

/-!
# 26.Tr11: the bead of the tag converges to the selected component

`S26TR11.n26_Tr11a`: the curves, uniformly in probability; `S26TR11.n26_Tr11b`: the boundary lengths. The bad events are analytic in the data of the sample
(`curves_ae`, `null_bad`); on good events each sequence has a subsequence outside the bad events (`good_all`, `prob_zero`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26 MoT.Sk24t MoT.Sk26t MoT.Pf.S24_N10

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}
  {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}

instance : StandardBorelSpace C(ℝ≥0, Sph) := by
  have : PolishSpace C(ℝ≥0, Sph) := LQGMetric.polishSpace_continuousMap _ _
  infer_instance

theorem measurable_int_root (γ : ℝ) (f : C(Sph, ℝ)) : Measurable fun k : HField => ∫ y, f (realPt y) ∂For.rootLen γ k := by
  have hr : Measurable fun x : ℝ => ⌊|x|⌋₊ := Nat.measurable_floor.comp measurable_id.abs
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (S33P1.measurable_rootLen γ) hr
  have h2 : ∀ k, κ k = For.rootLen γ k := fun k => h2 k fun n => by
    have hsub : (fun x : ℝ => ⌊|x|⌋₊) ⁻¹' {n} ⊆ Metric.closedBall 0 ((n : ℝ) + 1) := fun x hx => by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      have h3 := Nat.lt_floor_add_one |x|
      rw [show ⌊|x|⌋₊ = n from hx] at h3
      exact h3.le
    refine (measure_mono hsub).trans_lt ?_
    unfold For.rootLen qLenOn
    split_ifs with H
    · exact H.choose_spec.2.1 _ (isCompact_closedBall _ _) (subset_univ _)
    · simp
  have hf : Measurable fun q : HField × ℝ => f (realPt q.2) := f.continuous.measurable.comp (Lim.measurable_realPt.comp measurable_snd)
  have := (hf.stronglyMeasurable.integral_kernel_prod_right' (κ := κ)).measurable
  simpa only [h2] using this

theorem measurable_shift (b : ℝ) : Measurable fun h : HField => IGBlueprint.shift h b := by
  refine LQGMetric.measurable_distOn_iff.2 fun φ => ?_
  simp only [S03F1.shift_eval]
  exact (LQGMetric.measurable_distOn_apply φ).add_const _

/-- The field of the tagged disk is the centred field of its block. -/
theorem tag_cen (hγ : γ ∈ Ioo 0 2) {g : HField} (H : Tame γ g) {c t s : ℝ} (hc : 0 < c)
    (hb : IsBalanced (qArea γ (chg γ hWin (chart c t) (IGBlueprint.shift g s)))) :
    chg γ hWin (chart c t) (IGBlueprint.shift g s) = S26TR7.cen γ (IGBlueprint.shift g s) := by
  have h1 := fun B => S09D2.area_shift hγ H.good s B
  have h2 : qArea γ (IGBlueprint.shift g s) = ENNReal.ofReal (Real.exp (γ * s)) • qArea γ g := Measure.ext fun B _ => by
    rw [(h1 B).2]; rfl
  have h3 : IsHalfArea (qArea γ (IGBlueprint.shift g s)) := by
    rw [h2]; exact S26B.half_smul H.half (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne' ENNReal.ofReal_ne_top
  rw [S26B.area_aff hγ (h1 univ).1 t hc] at hb
  obtain ⟨h4, -, h5⟩ := existsUnique_chart _ h3
  obtain ⟨h6, h7⟩ := h5 _ _ (inv_pos.2 hc) hb
  have h8 : c = medIm (qArea γ (IGBlueprint.shift g s)) := inv_injective h6
  have h9 : t = medRe (qArea γ (IGBlueprint.shift g s)) := by
    rw [← h8] at h7
    field_simp at h7
    linarith
  rw [S26TR7.cen, S26TR7.scl, Real.exp_log h4, ← h8, ← h9]

theorem n26_Tr11a : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} {m : ℝ≥0 → Ω → ℝ≥0} {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q),
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    let Z := futZ γ h ξ
    ∀ θ > 0, Tendsto (fun n => Q {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
      ∃ u ∈ Icc (0 : ℝ) (selMark ℓ Z w).2, θ ≤ ‖tagCurve m Z (R n) (w.2 n) q' u - q.curve u‖}) atTop (𝓝 0) := by
  intro γ σ Ω _ P h ξ ℓ m v₀ N R un Q hγ hS hm hv hN hQ η Z θ hθ
  have := hQ.prob
  obtain ⟨O, D⟩ := exists_tagData hγ hS hm hQ
  obtain ⟨Rec, -, hG, hA⟩ := good_all hγ hS hm hv hN hQ D
  have hC := curves_ae hγ hS hm hv hN hQ hG
  have hsel : ∀ w : Joint Ω, ∀ q, IsSelDisk γ h η ℓ w q →
      (((selMark ℓ Z w).2 : ℝ≥0) : ℝ) = (invR (path ℓ w.1.1) w.1.2 : ℝ) - invL (path ℓ w.1.1) w.1.2 := fun w q hq =>
    NNReal.coe_sub (by have := hq.lt; exact_mod_cast this.le)
  refine prob_zero (fun n => ?_) fun ε hε => ?_
  · -- the bad event is analytic
    set S : Set ((Dt × (Dt × ℝ)) × (Sol × Sol × ℝ)) := {x | Tm x.1.1 x.2.1 ∧ Tm x.1.2.1 x.2.2.1 ∧ x.2.2.2 ∈ Icc (0 : ℝ) x.1.1.2.2 ∧
      θ ≤ ‖cayley (x.2.2.1.2 (x.2.2.2 - x.1.2.2).toNNReal) - cayley (x.2.1.2 x.2.2.2.toNNReal)‖} with hSd
    have ev : Measurable fun z : C(ℝ≥0, Sph) × ℝ => cayley (z.1 z.2.toNNReal) :=
      S26TR7.measurable_cayley.comp (by fun_prop : Continuous fun z : C(ℝ≥0, Sph) × ℝ => z.1 z.2.toNNReal).measurable
    have hSm : MeasurableSet S := by
      have m1 : MeasurableSet {x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) | Tm x.1.1 x.2.1} :=
        meas_tm.preimage (by fun_prop : Measurable fun x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) => (x.1.1, x.2.1))
      have m2 : MeasurableSet {x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) | Tm x.1.2.1 x.2.2.1} :=
        meas_tm.preimage (by fun_prop : Measurable fun x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) => (x.1.2.1, x.2.2.1))
      have m3 : MeasurableSet {x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) | (0 : ℝ) ≤ x.2.2.2} := measurableSet_le measurable_const (by fun_prop)
      have m4 : MeasurableSet {x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) | x.2.2.2 ≤ x.1.1.2.2} := measurableSet_le (by fun_prop) (by fun_prop)
      have m5 : MeasurableSet {x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) |
          θ ≤ ‖cayley (x.2.2.1.2 (x.2.2.2 - x.1.2.2).toNNReal) - cayley (x.2.1.2 x.2.2.2.toNNReal)‖} :=
        measurableSet_le measurable_const (Measurable.norm (Measurable.sub
          (ev.comp (by fun_prop : Measurable fun x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) => (x.2.2.1.2, x.2.2.2 - x.1.2.2)))
          (ev.comp (by fun_prop : Measurable fun x : (Dt × (Dt × ℝ)) × (Sol × Sol × ℝ) => (x.2.1.2, x.2.2.2)))))
      exact m1.inter (m2.inter ((m3.inter m4).inter m5))
    refine (null_bad ((aem_sel hγ hS hm hv hN hQ).prodMk (aem_tag hγ hS hm hv hN hQ D n)) hSm).congr ?_
    filter_upwards [hC] with w hw
    obtain ⟨⟨q, hq, -⟩, w2, w3⟩ := hw
    obtain ⟨⟨q', hq'⟩, w4⟩ := w3 n
    have hζ := hsel w q hq
    refine propext ⟨?_, ?_⟩
    · rintro ⟨⟨y1, y2, u⟩, h1, h2, h3, h4⟩
      refine ⟨q, q', hq, hq', u, ?_, ?_⟩
      · rw [hζ]; exact h3
      · have e1 : y1.2 = q.2 := (w2 q hq).2 _ h1
        have e2 : y2.2 = q'.2 := (w4 q' hq').2 _ h2
        show θ ≤ ‖cayley (q'.2 _) - cayley (q.2 _)‖
        rw [← e1, ← e2]; exact h4
    · rintro ⟨p, p', hp, hp', u, hu, h4⟩
      obtain ⟨G, hG1⟩ := (w2 p hp).1
      obtain ⟨G', hG2⟩ := (w4 p' hp').1
      refine ⟨((G, p.2), (G', p'.2), u), hG1, hG2, ?_, h4⟩
      rw [hsel w p hp] at hu; exact hu
  · obtain ⟨A, a1, a2, a3⟩ := hA ε hε
    refine ⟨A, a1, a2, ?_⟩
    filter_upwards [a3, hC] with w h1 hw s hs hAs
    obtain ⟨⟨q, hq, -⟩, -, w3⟩ := hw
    choose q' hq' using fun n => (w3 n).1
    obtain ⟨t, ht, h2⟩ := h1 s hs hAs
    obtain ⟨ψ, hψ, h3⟩ := (h2 q hq q' hq').curve
    refine ⟨fun k => t (ψ k), ht.comp hψ, ?_⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 h3 θ hθ] with k hk
    rintro ⟨p, p', hp, hp', u, hu, h4⟩
    have e1 := S26DU.n26_D2 _ _ _ _ _ _ _ hp hq
    have e2 := S26DU.n26_D2 _ _ _ _ _ _ _ hp' (hq' (s (t (ψ k))))
    have h5 := hk u hu
    rw [dist_comm, dist_eq_norm] at h5
    rw [e1, e2] at h4
    exact absurd h4 (not_le.2 h5)

theorem n26_Tr11b : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} {m : ℝ≥0 → Ω → ℝ≥0} {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q),
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    let Z := futZ γ h ξ
    (∀ᵐ w ∂Q, ∀ q, IsSelDisk γ h η ℓ w q →
      For.rootLen γ q.1 univ = ENNReal.ofReal (coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2))) ∧
    ∀ φ : C(Sph, ℝ), ∀ θ > 0, Tendsto (fun n => Q {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
      θ ≤ |∫ y, φ (realPt y) ∂For.rootLen γ q'.1 - ∫ y, φ (realPt y) ∂For.rootLen γ q.1|}) atTop (𝓝 0) := by
  intro γ σ Ω _ P h ξ ℓ m v₀ N R un Q hγ hS hm hv hN hQ η Z
  have := hQ.prob
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨O, D⟩ := exists_tagData hγ hS hm hQ
  obtain ⟨Rec, hRm, hG, hA⟩ := good_all hγ hS hm hv hN hQ D
  have hC := curves_ae hγ hS hm hv hN hQ hG
  refine ⟨?_, fun f θ hθ => prob_zero (fun n => ?_) fun ε hε => ?_⟩
  · -- the mass, on a sample with infinitely many good events
    have key : ∀ ε : ℝ≥0∞, 0 < ε → Q {w | ¬ ∀ q, IsSelDisk γ h η ℓ w q →
        For.rootLen γ q.1 univ = ENNReal.ofReal (coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2))} ≤ ε := fun ε hε => by
      obtain ⟨A, a1, a2, a3⟩ := hA ε hε
      have h1 : ∀ᵐ w ∂Q, (¬ ∀ q, IsSelDisk γ h η ℓ w q →
          For.rootLen γ q.1 univ = ENNReal.ofReal (coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2))) → w ∈ ⋃ n, ⋂ k, (A (n + k))ᶜ := by
        filter_upwards [a3, hC] with w h1 hw hbad
        by_contra hw'
        have hio : ∀ n, ∃ k, n ≤ k ∧ w ∈ A k := fun n => by
          simp only [mem_iUnion, mem_iInter, mem_compl_iff, not_exists, not_forall, not_not] at hw'
          obtain ⟨k, hk⟩ := hw' n
          exact ⟨n + k, Nat.le_add_right _ _, hk⟩
        obtain ⟨s, hs, hAs⟩ := extraction_of_frequently_atTop (frequently_atTop.2 fun n => by simpa using hio n)
        obtain ⟨-, -, w3⟩ := hw
        choose q' hq' using fun n => (w3 n).1
        obtain ⟨t, ht, h2⟩ := h1 s hs hAs
        exact hbad fun q hq => (h2 q hq q' hq').mass
      refine (measure_mono_ae h1).trans ?_
      have hmono : Monotone fun n => ⋂ k, (A (n + k))ᶜ := fun i j hij w hw => by
        simp only [mem_iInter] at hw ⊢
        intro k
        have := hw (j - i + k)
        rwa [show i + (j - i + k) = j + k by omega] at this
      rw [hmono.measure_iUnion]
      exact iSup_le fun n => (measure_mono (iInter_subset _ 0)).trans (a2 _)
    exact ae_iff.2 (le_antisymm (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact key ε hε) bot_le)
  · set S : Set ((Dt × HField) × Sol) := {x | Tm x.1.1 x.2 ∧ θ ≤ |∫ y, f (realPt y) ∂For.rootLen γ x.1.2 -
      ∫ y, f (realPt y) ∂For.rootLen γ (Rec (S26TR7.occ x.1.1.2.2.toNNReal x.2.2))|} with hSd
    have hL := measurable_int_root γ f
    have hSm : MeasurableSet S := by
      have m1 : MeasurableSet {x : (Dt × HField) × Sol | Tm x.1.1 x.2} :=
        meas_tm.preimage (by fun_prop : Measurable fun x : (Dt × HField) × Sol => (x.1.1, x.2))
      have m2 : Measurable fun x : (Dt × HField) × Sol => ∫ y, f (realPt y) ∂For.rootLen γ x.1.2 :=
        hL.comp (by fun_prop : Measurable fun x : (Dt × HField) × Sol => x.1.2)
      have m3 : Measurable fun x : (Dt × HField) × Sol => ∫ y, f (realPt y) ∂For.rootLen γ (Rec (S26TR7.occ x.1.1.2.2.toNNReal x.2.2)) :=
        hL.comp (hRm.comp (S26TR7.measurable_occ.comp
          (by fun_prop : Measurable fun x : (Dt × HField) × Sol => (x.1.1.2.2.toNNReal, x.2.2))))
      exact m1.inter (measurableSet_le measurable_const (m2.sub m3).abs)
    have hO : AEMeasurable (fun w => S26TR7.cen γ (IGBlueprint.shift (O n w).1 (2 / γ * Real.log (R n : ℝ)⁻¹))) Q :=
      (S26TR7.measurable_cen γ).comp_aemeasurable ((measurable_shift _).comp_aemeasurable (measurable_fst.comp_aemeasurable (D.meas n)))
    refine (null_bad ((aem_sel hγ hS hm hv hN hQ).prodMk hO) hSm).congr ?_
    filter_upwards [hC, D.prop (ae_tame_tag hγ), D.lift] with w hw h3 h5
    obtain ⟨⟨q, hq, hq2⟩, w2, w3⟩ := hw
    obtain ⟨⟨q', hq'⟩, -⟩ := w3 n
    have hR : (0 : ℝ) < R n := by exact_mod_cast hQ.scale.1 n
    have hcen : q'.1 = S26TR7.cen γ (IGBlueprint.shift (O n w).1 (2 / γ * Real.log (R n : ℝ)⁻¹)) := by
      obtain ⟨F, β, L, -, hb⟩ := h5 n
      obtain ⟨c, t, hc, e⟩ := tag_field hγ' L hb hR hq'
      have h6 := hq'.centred
      rw [e] at h6 ⊢
      exact tag_cen hγ' (h3 n).1 hc h6
    have hrec : q.1 = Rec (S26TR7.occ (selD γ h ξ ℓ w).2.2.toNNReal q.2) := by
      rw [← hq2]; exact congrArg Rec (area_occ' hq)
    refine propext ⟨?_, ?_⟩
    · rintro ⟨y, h1, h2⟩
      refine ⟨q, q', hq, hq', ?_⟩
      have e1 := (w2 q hq).2 _ h1
      rw [hcen, hrec, ← e1]; exact h2
    · rintro ⟨p, p', hp, hp', h4⟩
      have e1 := S26DU.n26_D2 _ _ _ _ _ _ _ hp hq
      have e2 := S26DU.n26_D2 _ _ _ _ _ _ _ hp' hq'
      obtain ⟨G, hG1⟩ := (w2 q hq).1
      refine ⟨(G, q.2), hG1, ?_⟩
      rw [e1, e2, hcen, hrec] at h4; exact h4
  · obtain ⟨A, a1, a2, a3⟩ := hA ε hε
    refine ⟨A, a1, a2, ?_⟩
    filter_upwards [a3, hC] with w h1 hw s hs hAs
    obtain ⟨⟨q, hq, -⟩, -, w3⟩ := hw
    choose q' hq' using fun n => (w3 n).1
    obtain ⟨t, ht, h2⟩ := h1 s hs hAs
    have h3 := (h2 q hq q' hq').len f
    refine ⟨t, ht, ?_⟩
    filter_upwards [Metric.tendsto_nhds.1 h3 θ hθ] with k hk
    rintro ⟨p, p', hp, hp', h4⟩
    have e1 := S26DU.n26_D2 _ _ _ _ _ _ _ hp hq
    have e2 := S26DU.n26_D2 _ _ _ _ _ _ _ hp' (hq' (s (t k)))
    rw [e1, e2] at h4
    exact absurd h4 (not_le.2 hk)

end MoT.S26TR11
