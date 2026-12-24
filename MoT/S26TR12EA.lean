import MoT.S26TR11T
import MoT.S26TR13D

/-!
# 26.Tr12, part EA: the centred areas converge along the coupling

`occ_lim`: curves which converge at every time have converging occupations. `coupled_lim`: along a subsequence the tests of the centred area of the tagged
bead in units `R_n`, and its right bank divided by `R_n`, converge almost surely to the tests of the area of the selected disk and to the size of the jump
(26.Tr11, first part).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.Pf.S24_N10 MoT.S26TR11

/-- A test function of the sphere, read in the unit disk, bounded. -/
theorem exists_round (f : C(Sph, ℝ)) : ∃ g : ℂ → ℝ, Continuous g ∧ (∃ C, ∀ z, |g z| ≤ C) ∧ ∀ z : ℂ, 0 < z.im → g (cay z) = f (pt z) := by
  let e : closure half → ℂ := fun p => cayley p
  have hc : Continuous e := continuousOn_iff_continuous_restrict.1 S26TR7.continuousOn_cayley
  have hi : Function.Injective e := fun p p' h => Subtype.ext (MoT.S26F.cayley_inj p.2 p'.2 h)
  have : CompactSpace (closure half) := isCompact_iff_compactSpace.1 isClosed_closure.isCompact
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension (hc.isClosedEmbedding hi) (⟨fun p => f p, by fun_prop⟩ : C(closure half, ℝ))
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, |f x| ≤ C := by
    obtain ⟨C, hC⟩ := (isCompact_range f.continuous).isBounded.exists_norm_le
    exact ⟨C, fun x => hC _ (mem_range_self x)⟩
  have h0 : 0 ≤ C := (abs_nonneg _).trans (hC pole)
  refine ⟨fun z => max (-C) (min C (g z)), by fun_prop, ⟨C, fun z => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩⟩, fun z hz => ?_⟩
  have h1 : g (cay z) = f (pt z) := DFunLike.congr_fun hg ⟨pt z, subset_closure ⟨z, hz, rfl⟩⟩
  have h2 := abs_le.1 (hC (pt z))
  show max (-C) (min C (g (cay z))) = _
  rw [h1, min_eq_right h2.2, max_eq_right h2.1]

/-- **Occupations converge.** -/
theorem occ_lim {ζ : ℝ} (hζ : 0 < ζ) {α : ℝ → ℂ} {β : ℕ → ℝ → ℂ} {s t : ℕ → ℝ} (hs0 : ∀ n, 0 ≤ s n) (hst : ∀ n, s n ≤ t n) (ht0 : ∀ᶠ n in atTop, t n ≤ ζ)
    (hs : Tendsto s atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 ζ)) (hβ : ∀ n, Measurable (β n))
    (h : ∀ u ∈ Ioo 0 ζ, Tendsto (fun n => β n u) atTop (𝓝 (α u))) {g : ℂ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ z, |g z| ≤ C) :
    Tendsto (fun n => ∫ u in s n..t n, g (β n u)) atTop (𝓝 (∫ u in 0..ζ, g (α u))) := by
  have key : Tendsto (fun n => ∫ u in Ioc 0 ζ, (Ioc (s n) (t n)).indicator (fun u => g (β n u)) u) atTop (𝓝 (∫ u in Ioc 0 ζ, g (α u))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => C) (fun n => ?_) (integrable_const _) (fun n => ?_) ?_
    · exact ((hg.measurable.comp (hβ n)).indicator measurableSet_Ioc).aestronglyMeasurable
    · refine Eventually.of_forall fun u => (norm_indicator_le_norm_self _ u).trans (hC _)
    · have h1 : ∀ᵐ u ∂volume.restrict (Ioc (0 : ℝ) ζ), u ∈ Ioo 0 ζ := by
        rw [← restrict_Ioo_eq_restrict_Ioc]; exact ae_restrict_mem measurableSet_Ioo
      filter_upwards [h1] with u hu
      refine ((hg.tendsto _).comp (h u hu)).congr' ?_
      filter_upwards [hs.eventually_lt_const hu.1, ht.eventually_const_lt hu.2] with n a b
      have h2 : u ∈ Ioc (s n) (t n) := ⟨a, b.le⟩
      exact (indicator_of_mem h2 (fun u => g (β n u))).symm
  rw [intervalIntegral.integral_of_le hζ.le]
  refine key.congr' ?_
  filter_upwards [ht0] with n hn
  rw [setIntegral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le (hst n)]
  congr 2
  exact inter_eq_right.2 (Ioc_subset_Ioc (hs0 n) hn)

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- The tests of the area of a timed disk are occupations of its curve. -/
theorem tests_occ {h' : PlaneField} {c : Contour} {a b : ℝ} {q : TDisk} (H : IsTimedDisk γ h' c a b q) {f : C(Sph, ℝ)} {g : ℂ → ℝ}
    (hg : ∀ z : ℂ, 0 < z.im → g (cay z) = f (pt z)) : ∫ z, f (pt z) ∂qArea γ q.1 = ∫ z, g (cay z) ∂qArea γ q.1 :=
  integral_congr_ae ((ae_pos H.area).mono fun z hz => (hg z hz).symm)

/-- **The areas and the lengths along the coupling.** -/
theorem coupled_lim (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {v₀ : ℝ≥0}
    (hv : 0 < v₀) {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {O : ℕ → Joint Ω → HField × ℝ} (hO : TagData γ h ξ m R Q O) (φ : ℕ → C(Sph, ℝ)) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧ ∀ᵐ w ∂Q, ∀ q, IsSelDisk γ h (fun x => quantumCurve γ (h x) (ξ x)) ℓ w q →
      Tendsto (fun k => (tests φ (ENNReal.ofReal ((R (ψ k) : ℝ)⁻¹ ^ 2) • centred (qArea γ (O (ψ k) w).1)),
        (R (ψ k) : ℝ)⁻¹ * (bankTotal γ (O (ψ k) w).1 .right).toReal)) atTop
        (𝓝 (tests φ (qArea γ q.1), coord .left ((selMark ℓ (futZ γ h ξ) w).1 (selMark ℓ (futZ γ h ξ) w).2))) := by
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hprob := hS.coupled.prob
  set η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x) with hη
  set Z := futZ γ h ξ with hZ
  have tr : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → (∀ᵐ w ∂Q, p w.1.1) ∧ ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 :=
    fun hp => S26TRH.transfer hγ hS hm hv hN hQ hp
  let B : ℕ → ℕ → Set (Joint Ω) := fun p n => {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
        ∃ u ∈ Icc (0 : ℝ) (selMark ℓ Z w).2, 1 / ((p : ℝ) + 1) ≤ ‖tagCurve m Z (R n) (w.2 n) q' u - q.curve u‖}
  obtain ⟨ψ, hψ, hsub⟩ := S26TR13.exists_seq (Q := Q) (B := B) fun p => MoT.S26TR11.n26_Tr11a hγ hS hm hv hN hQ _ (by positivity)
  refine ⟨ψ, hψ, ?_⟩
  filter_upwards [(tr (S26B.n26_B γ hγ P h ξ hS.coupled)).2, hO.prop (ae_tag hγ), hO.lift, hO.bank, hQ.life, hQ.size, hQ.bead, hQ.start, hQ.stop,
    hQ.right, hsub] with w hBd hfine hlift hbank life size bead start stop right sub q hq
  have hR : ∀ n, (0 : ℝ) < R n := fun n => by exact_mod_cast hQ.scale.1 n
  have e1 : ∀ n (t : ℝ), -(t / (R n : ℝ) ^ 2) = -((R n : ℝ)⁻¹ ^ 2 * t) := fun n t => by rw [inv_pow]; ring
  have htag : ∀ n, ∃ q', IsTagDisk γ h η m Z (R n) (w.2 n) q' := fun n => by
    obtain ⟨d, hd, -⟩ := hBd n _ _ (bead n).1 .left (R n : ℝ)⁻¹ (inv_pos.2 (hR n))
    refine ⟨d, ?_⟩
    unfold IsTagDisk
    rw [e1, e1]; exact hd
  choose q' hq' using htag
  -- the area of the disk of the bead
  have harea : ∀ n, qArea γ (q' n).1 = ENNReal.ofReal ((R n : ℝ)⁻¹ ^ 2) • centred (qArea γ (O n w).1) := fun n => by
    obtain ⟨F, β, L, -, hb⟩ := hlift n
    refine area_turned hγ' L hb (hfine n).1 (inv_pos.2 (hR n)) ?_
    rw [← e1, ← e1]; exact hq' n
  refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun i => ?_) ?_
  · obtain ⟨g, hg, ⟨C, hC⟩, hgf⟩ := exists_round (φ i)
    have hq0 : IsTimedDisk γ (h w.1.1) (η w.1.1) (invL (path ℓ w.1.1) w.1.2) (invR (path ℓ w.1.1) w.1.2) q := hq
    have hlt := hq0.lt
    obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = NNReal.toReal (selMark ℓ Z w).2 := ⟨_, rfl⟩
    have hζe : ζ = invR (path ℓ w.1.1) w.1.2 - invL (path ℓ w.1.1) w.1.2 := by
      rw [hζ]
      show (((invR (path ℓ w.1.1) w.1.2 - invL (path ℓ w.1.1) w.1.2 : ℝ≥0)) : ℝ) = _
      exact NNReal.coe_sub (NNReal.coe_le_coe.1 hlt.le)
    have e2 : tests φ (qArea γ q.1) i = ∫ u in (0 : ℝ)..ζ, g (q.curve u) := by
      show ∫ z, φ i (pt z) ∂qArea γ q.1 = _
      rw [tests_occ hq0 hgf, hζe, integral_occ hq0 hg.measurable]
    have hle : ∀ n, Sk24.tagOpen m Z (w.2 n) ≤ Sk24.tagClose m Z (w.2 n) := fun n => (bead n).1.lt.le
    have e4 : ∀ n, (expStop m Z (R n) (w.2 n) : ℝ) - expStart m Z (R n) (w.2 n) =
        -(Sk24.tagOpen m Z (w.2 n) / (R n : ℝ) ^ 2) - -(Sk24.tagClose m Z (w.2 n) / (R n : ℝ) ^ 2) := fun n => by
      unfold expStop expStart
      push_cast [NNReal.coe_sub (bead n).2, NNReal.coe_sub ((hle n).trans (bead n).2)]
      ring
    have e3 : ∀ n, tests φ (ENNReal.ofReal ((R n : ℝ)⁻¹ ^ 2) • centred (qArea γ (O n w).1)) i =
        ∫ u in (expStart m Z (R n) (w.2 n) : ℝ)..expStop m Z (R n) (w.2 n), g (tagCurve m Z (R n) (w.2 n) (q' n) u) := fun n => by
      rw [← harea n]
      show ∫ z, φ i (pt z) ∂qArea γ (q' n).1 = _
      rw [tests_occ (hq' n) hgf]
      exact (integral_late (hq' n) (e4 n) hg.measurable).symm
    show Tendsto (fun k => tests φ (ENNReal.ofReal ((R (ψ k) : ℝ)⁻¹ ^ 2) • centred (qArea γ (O (ψ k) w).1)) i) atTop (𝓝 (tests φ (qArea γ q.1) i))
    rw [e2]
    simp only [e3]
    refine occ_lim (by rw [hζe]; linarith) (fun k => NNReal.coe_nonneg _) (fun k => ?_) ?_ ?_ ?_ (fun k => ?_) (fun u hu => ?_) hg hC
    · have h1 := e4 (ψ k)
      have h2 : (Sk24.tagOpen m Z (w.2 (ψ k)) : ℝ) / (R (ψ k) : ℝ) ^ 2 ≤ Sk24.tagClose m Z (w.2 (ψ k)) / (R (ψ k) : ℝ) ^ 2 := by
        gcongr; exact hle _
      linarith
    · filter_upwards [hψ.eventually life] with k hk
      rw [hζ, ← hk]
      refine NNReal.coe_le_coe.2 ?_
      unfold expStop
      gcongr
      exact tsub_le_self
    · exact (NNReal.tendsto_coe.2 (start.comp hψ))
    · rw [hζ]; exact (NNReal.tendsto_coe.2 (stop.comp hψ))
    · show Measurable fun u : ℝ => cayley ((q' (ψ k)).2 (u - (expStart m Z (R (ψ k)) (w.2 (ψ k)) : ℝ)).toNNReal)
      exact S26TR7.measurable_cayley.comp ((q' (ψ k)).2.continuous.measurable.comp (by fun_prop))
    · rw [Metric.tendsto_nhds]
      intro θ hθ
      obtain ⟨p, hp⟩ := exists_nat_one_div_lt hθ
      filter_upwards [sub p] with k hk
      rw [dist_eq_norm]
      by_contra hc
      exact hk ⟨q, q' (ψ k), hq, hq' _, u, hζ ▸ Ioo_subset_Icc_self hu, hp.le.trans (not_lt.1 hc)⟩
  · have h1 : Tendsto (fun n => Sk24.bankY Z (w.2 n).1 / R n) atTop (𝓝 (coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2))) :=
      tendsto_const_nhds.congr' (size.mono fun n hn => hn.symm)
    have h2 := (h1.sub right).comp hψ
    rw [sub_zero] at h2
    refine h2.congr fun k => ?_
    show _ = (R (ψ k) : ℝ)⁻¹ * (bankTotal γ (O (ψ k) w).1 .right).toReal
    rw [hbank]
    simp only [Function.comp_apply]
    ring

end MoT.S26TR12
