import MoT.Num.N24_8Change
import MoT.Num.N24_8Host
import IGBlueprint.Lib.N17_1FinScale
import IGBlueprint.Lib.N59_2MobiusSphere
import IGBlueprint.Lib.N78_MvpTrn
import IGBlueprint.Lib.N79_2EdgeArg
import IGBlueprint.Lib.N42_2FinField

/-!
# 24.8: two charts of the disk, boundary values

`pre_tendsto`, `Vw.bd`: the inverse of a chart is continuous up to the circle. `mob_of`: two charts differ by a real Möbius map, on the closed half-plane. `aff_of`: with a common point at
infinity by `z ↦ l z + τ`. `beta_eq`: then two lifts with the same limits at one point of the circle are the same in the cap. `SideV`: the same sides on the circle; `side_A`, `side_B`,
`lim_A` read `SameBank` in the two views.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.Num.N24_8

variable {Φ Φ₁ Φ₂ : SphereMap} {Ψ Ψ₁ Ψ₂ : ℂ → ℂ} {β β₁ β₂ : ℂ → ℝ} {c : ℝ} {V : Set ℂ} {E E' : DiskHost}

theorem pre_tendsto {Φ : SphereMap} {S : Set Sph} (hS : IsCompact S) (hc : ContinuousOn Φ S) (hi : InjOn Φ S) {ι : Type} {l : Filter ι} {u : ι → Sph} (hu : ∀ᶠ i in l, u i ∈ S)
    {q : Sph} (hq : q ∈ S) (h : Tendsto (fun i => Φ (u i)) l (𝓝 (Φ q))) : Tendsto u l (𝓝 q) := by
  refine tendsto_iff_ultrafilter _ _ _ |>.2 fun g hg => ?_
  obtain ⟨y, hy, h1⟩ := hS.ultrafilter_le_nhds (g.map u) (by
    rw [le_principal_iff]; exact hg hu)
  have h2 : Tendsto u g (𝓝[S] y) := tendsto_nhdsWithin_iff.2 ⟨h1, hg hu⟩
  have h3 := tendsto_nhds_unique ((hc y hy).tendsto.comp h2) (h.mono_left hg)
  rw [← hi hy hq h3]; exact h1

theorem rc (y : ℝ) : realPt y ∈ closure half := frontier_subset_closure (N56_9Fin.real_front y)

theorem half_compact : IsCompact (closure half) := isClosed_closure.isCompact

/-- **The inverse chart up to the circle.** -/
theorem Vw.bd (h : Vw Φ Ψ β c) {y : ℝ} {w : ℂ} (e : Φ (realPt y) = pt w) : Tendsto Ψ (𝓝[Metric.ball 0 1] w) (𝓝[H] (y : ℂ)) := by
  have hb : ∀ᶠ z in 𝓝[Metric.ball 0 1] w, z ∈ points dWin := by rw [dpts]; exact self_mem_nhdsWithin
  refine tendsto_nhdsWithin_iff.2 ⟨?_, hb.mono fun z hz => h.gb.mapsTo hz⟩
  have h1 : Tendsto (fun z => pt (Ψ z)) (𝓝[Metric.ball 0 1] w) (𝓝 (realPt y)) := by
    refine pre_tendsto half_compact h.ext.2 h.inj (hb.mono fun z hz => subset_closure ⟨_, h.gb.mapsTo hz, rfl⟩) (rc y) ?_
    rw [e]
    refine ((OnePoint.continuous_coe.tendsto w).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hb] with z hz using (h.up hz).symm
  exact OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 h1

/-- **Two charts differ by a real Möbius map.** -/
theorem mob_of (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) : ∃ a b p q : ℝ, 0 < a * q - b * p ∧ ∀ x ∈ closure half, Φ₂ x = Φ₁ (N59_2.mobiusSphere a b p q x) := by
  have hs : StripChart Φ₁ (pt '' points dWin) (Φ₁ (pt 0)) (Φ₁ pole) := ⟨⟨h₁.ext, rfl, rfl⟩, h₁.inj⟩
  obtain ⟨a, b, p, q, hd, hM⟩ := N17_1Fin.exists_mobius hs h₂.fd h₂.fb
  refine ⟨a, b, p, q, hd, ?_⟩
  have hm := N59_2.mobiusSphere_bijOn_closure hd
  refine EqOn.of_subset_closure (s := half) (t := closure half) ?_ h₂.ext.2 (h₁.ext.2.comp (N59_2.mobiusSphere_continuous hd).continuousOn hm.mapsTo) subset_closure subset_rfl
  rintro _ ⟨z, hz, rfl⟩
  show Φ₂ (pt z) = Φ₁ (N59_2.mobiusSphere a b p q (pt z))
  rw [h₂.val hz, hM z hz, N59_2.mobiusSphere_pt hd (QuantumZipper.CA.realMobius_denom_ne_zero hd hz)]

/-- **With a common point at infinity.** -/
theorem aff_of (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) (hp : Φ₁ pole = Φ₂ pole) : ∃ l τ : ℝ, 0 < l ∧ ∀ x ∈ closure half, Φ₁ (mvS l τ x) = Φ₂ x := by
  obtain ⟨a, b, p, q, hd, hM⟩ := mob_of h₁ h₂
  have h1 := hM pole N17_2Chart.pole_mem
  have hm := N59_2.mobiusSphere_bijOn_closure hd
  have h2 : N59_2.mobiusSphere a b p q pole = pole := (h₁.inj N17_2Chart.pole_mem (hm.mapsTo N17_2Chart.pole_mem) (hp.trans h1)).symm
  have hp0 : p = 0 := by
    by_contra hn
    unfold N59_2.mobiusSphere at h2
    rw [ite_eq_right hn] at h2
    have h3 : (IGBlueprint.translate ((a / p : ℝ) : ℂ) ∘ dilation ((a * q - b * p) / p ^ 2) ∘ exchange ∘ translate ((q / p : ℝ) : ℂ)) pole =
        IGBlueprint.translate ((a / p : ℝ) : ℂ) (dilation ((a * q - b * p) / p ^ 2) (pt 0)) := by
      show IGBlueprint.translate _ (dilation _ (exchange pole)) = _; rw [N59_2Fin.exchange_pole]
    rw [h3] at h2
    exact OnePoint.coe_ne_infty _ h2
  subst hp0
  have h3 : 0 < a * q := by simpa using hd
  have hq : q ≠ 0 := by rintro rfl; simp at h3
  refine ⟨a / q, b / q, ?_, fun x hx => ?_⟩
  · have : a / q = a * q / q ^ 2 := by field_simp
    rw [this]; positivity
  · rw [hM x hx]
    congr 1
    unfold N59_2.mobiusSphere
    rw [ite_eq_left rfl]
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => rfl

theorem aff_inv (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) {l τ : ℝ} (hl : 0 < l) (hΦ : ∀ x ∈ closure half, Φ₁ (mvS l τ x) = Φ₂ x) {w : ℂ} (hw : w ∈ points dWin) :
    Ψ₁ w = mv l τ (Ψ₂ w) := by
  have h1 := h₂.gb.mapsTo hw
  have h2 := hΦ _ (subset_closure ⟨_, h1, rfl⟩)
  rw [h₂.up hw, ← h₁.up hw] at h2
  exact (OnePoint.coe_injective (h₁.inj (subset_closure ⟨_, (mv_up hl).2 h1, rfl⟩) (subset_closure ⟨_, h₁.gb.mapsTo hw, rfl⟩) h2)).symm

/-- **The lifts are the same**, if they have the same limits at one point of the circle. -/
theorem beta_eq (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) {l τ : ℝ} (hl : 0 < l) (hΦ : ∀ x ∈ closure half, Φ₁ (mvS l τ x) = Φ₂ x) (hV : RoundCap V) {w : ℂ}
    (hw : w ∈ V ∩ Metric.sphere 0 1) (ht : Tendsto (fun z => β₁ z - β₂ z) (𝓝[Metric.ball 0 1] w) (𝓝 0)) : ∀ v ∈ points (win V), β₁ v = β₂ v := by
  have hP := cap_pts hV
  have hs : points (win V) ⊆ points dWin := cap_le hV
  have hcv : Convex ℝ (points (win V)) := by
    rw [hP]; obtain ⟨c, r, -, rfl⟩ := hV; exact ((convex_ball _ _).inter (convex_closedBall _ _)).inter (convex_ball _ _)
  have hcl : w ∈ closure (points (win V)) := by
    rw [hP]
    obtain ⟨c, r, -, rfl⟩ := hV
    have h1 : w ∈ closure (Metric.ball (0 : ℂ) 1) := by rw [closure_ball _ one_ne_zero]; exact hw.1.2
    have h2 : w ∈ closure (Metric.ball c r ∩ Metric.ball 0 1) := Metric.isOpen_ball.inter_closure (show w ∈ Metric.ball c r ∩ closure (Metric.ball 0 1) from ⟨hw.1.1, h1⟩)
    exact closure_mono (fun z (hz : z ∈ Metric.ball c r ∩ Metric.ball 0 1) => (⟨⟨hz.1, Metric.ball_subset_closedBall hz.2⟩, hz.2⟩ : z ∈ Metric.ball c r ∩ Metric.closedBall 0 1 ∩ Metric.ball 0 1)) h2
  have hne : (𝓝[points (win V)] w).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have hint : ∀ v ∈ points (win V), ∃ n : ℤ, β₁ v - β₂ v = 2 * π * n := fun v hv => by
    have hvD := hs hv
    have h3 : HasDerivAt Ψ₂ (deriv Ψ₂ v) v := ((h₂.gd v hvD).differentiableAt (dWin.isOpen.mem_nhds hvD)).hasDerivAt
    have h4 : deriv Ψ₁ v = l * deriv Ψ₂ v := by
      have h5 : Ψ₁ =ᶠ[𝓝 v] fun z => (l : ℂ) * Ψ₂ z + τ := Filter.eventuallyEq_of_mem (dWin.isOpen.mem_nhds hvD) fun z hz => aff_inv h₁ h₂ hl hΦ hz
      rw [h5.deriv_eq]; exact ((h3.const_mul _).add_const _).deriv
    have a1 := h₁.arg v hvD
    have a2 := h₂.arg v hvD
    rw [h4] at a1
    have hl0 : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
    have hn : ((‖deriv Ψ₂ v‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 a2.1)
    have h6 : cis (β₁ v + c) = cis (β₂ v + c) := by
      have h7 := a1.2
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl] at h7
      conv_lhs at h7 => rw [a2.2]
      push_cast at h7
      rw [← mul_assoc] at h7
      exact (mul_left_cancel₀ (mul_ne_zero hl0 hn) h7).symm
    obtain ⟨n, hn⟩ := N79_2.cis_eq_cis h6
    exact ⟨n, by linarith⟩
  obtain ⟨n, hn⟩ := N78_Mvp.int_const hcv.isPreconnected ((h₁.cont.mono hs).sub (h₂.cont.mono hs)) hint (closure_nonempty_iff.1 ⟨w, hcl⟩)
  have h1 : Tendsto (fun z => β₁ z - β₂ z) (𝓝[points (win V)] w) (𝓝 (2 * π * n)) :=
    tendsto_const_nhds.congr' (by filter_upwards [self_mem_nhdsWithin] with v hv using (hn v hv).symm)
  have h2 := tendsto_nhds_unique h1 (ht.mono_left (nhdsWithin_mono _ (hs.trans dpts.subset)))
  intro v hv
  have h3 : β₁ v - β₂ v = _ := hn v hv
  rw [h2] at h3; linarith

/-! ### The same sides -/

/-- The points of the circle in `V` are on the same side in both charts. -/
def SideV (Φ₁ Φ₂ : SphereMap) (V : Set ℂ) : Prop :=
  ∀ v ∈ V ∩ Metric.sphere 0 1, ∃ (σ : Side) (y₁ y₂ : ℝ), y₁ ∈ σ.ray ∧ y₂ ∈ σ.ray ∧ Φ₁ (realPt y₁) = pt v ∧ Φ₂ (realPt y₂) = pt v

theorem side_B (h : SameBank E E' V) : SideV E.f E'.f V := fun v hv => by
  obtain ⟨⟨σ, ⟨_, ⟨y, hy, rfl⟩, e⟩, ⟨_, ⟨y', hy', rfl⟩, e'⟩⟩, -⟩ := h v hv
  exact ⟨σ, y, y', hy, hy', e, e'⟩

theorem side_A (h : SideV E.f E'.f V) : SideV (E.f ∘ exchange) (E'.f ∘ exchange) V := fun v hv => by
  obtain ⟨σ, y, y', hy, hy', e, e'⟩ := h v hv
  refine ⟨σ.opp, -y⁻¹, -y'⁻¹, N43_3Fin.inv_ray hy, N43_3Fin.inv_ray hy', ?_, ?_⟩
  · show E.f (exchange (realPt (-y⁻¹))) = _
    rw [N43_3Fin.exchange_realPt (neg_ne_zero.2 (inv_ne_zero (N56_9Fin.ray_ne hy))), inv_neg, neg_neg, inv_inv, e]
  · show E'.f (exchange (realPt (-y'⁻¹))) = _
    rw [N43_3Fin.exchange_realPt (neg_ne_zero.2 (inv_ne_zero (N56_9Fin.ray_ne hy'))), inv_neg, neg_neg, inv_inv, e']

/-- The limit of the argument at a point of a side. -/
def argS (σ : Side) : ℝ := σ.select π 0

theorem arg_lim {σ : Side} {y : ℝ} (hy : y ∈ σ.ray) : Tendsto Complex.arg (𝓝[H] (y : ℂ)) (𝓝 (argS σ)) := by
  cases σ with
  | left => exact N42_2.tendsto_arg_neg (by have : 0 < Side.left.sign * y := hy; simp only [Side.sign] at this; linarith)
  | right => exact N42_2.tendsto_arg_pos (by have : 0 < Side.right.sign * y := hy; simp only [Side.sign] at this; linarith)

/-- The arguments of the inverse charts have the same limit on the circle. -/
theorem arg_diff (h : E.Valid) (h' : E'.Valid) (hs : SideV E.f E'.f V) {v : ℂ} (hv : v ∈ V ∩ Metric.sphere 0 1) :
    Tendsto (fun z => (E.back z).arg - (E'.back z).arg) (𝓝[Metric.ball 0 1] v) (𝓝 0) := by
  obtain ⟨σ, y, y', hy, hy', e, e'⟩ := hs v hv
  have := ((arg_lim hy).comp ((viewB h).bd e)).sub ((arg_lim hy').comp ((viewB h').bd e'))
  rwa [sub_self] at this

theorem lim_A (h : E.Valid) (h' : E'.Valid) (hs : SameBank E E' V) {v : ℂ} (hv : v ∈ V ∩ Metric.sphere 0 1) :
    Tendsto (fun z => liA E z - liA E' z) (𝓝[Metric.ball 0 1] v) (𝓝 0) := by
  have h1 := (hs v hv).2.sub ((arg_diff h h' (side_B hs) hv).const_mul 2)
  rw [mul_zero, sub_zero] at h1
  refine h1.congr fun z => ?_
  unfold liA; ring

end MoT.Num.N24_8
