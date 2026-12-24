/-
Helpers for 19.N19.U: a chart of the half-plane sends the boundary outside its image, and it cannot stay at one point
while the point of the boundary moves.
-/
import MoT.Pf.S19_N19_Ua
import IGBlueprint.Lib.N13_1FinUniq
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N20_0Sphere

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex IGBlueprint IGBlueprint.Lib.CurveBorel
open IGBlueprint.Lib.HydroBdry (T)
open scoped unitInterval Real

namespace MoT.Pf.S19_N19_U

variable {f : SphereMap} {V : Region}

theorem isOpen_half : IsOpen (half : Set Sph) :=
  OnePoint.isOpenMap_coe _ QuantumZipper.isOpen_H

/-- The boundary of the half-plane is sent outside the image of the chart. -/
theorem chart_outside (hf : Extended f half V) (hpole : pole ∉ V) {p : Sph} (hp : p ∈ closure half)
    (hp' : p ∉ half) : f p ∉ V := by
  intro hV
  have hchart : ChordChart f V (f (pt 0)) (f pole) := ⟨hf, rfl, rfl⟩
  have hconf := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole hchart
  set U : Set ℂ := {w | pt w ∈ V} with hU
  have hUo : IsOpen U := hf.1.2.1.1.preimage OnePoint.continuous_coe
  set θ := Function.invFunOn (localCoord f) QuantumZipper.H with hθ
  have hinv : SupercriticalConformalCovariance.IsConformalBijection θ U QuantumZipper.H :=
    InteractingSLE.isConformalBijection_invFunOn IGBlueprint.Lib.N1_1.isOpen_H hconf
  obtain ⟨v, hv⟩ : ∃ v, f p = pt v :=
    ⟨value (f p), (IGBlueprint.Lib.N17_2Chart.pt_value (fun h => hpole (h ▸ hV))).symm⟩
  have hvU : v ∈ U := by rw [hU, mem_ofPred_eq, ← hv]; exact hV
  have : (𝓝[half] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  have h1 : Tendsto f (𝓝[half] p) (𝓝 (pt v)) := by
    rw [← hv]
    exact ((hf.2 p hp).mono subset_closure)
  have h2 : Tendsto (fun x => value (f x)) (𝓝[half] p) (𝓝 v) := by
    have h3 : ContinuousAt value (pt v) := by
      refine (OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := v)).1 ?_
      exact continuousAt_id
    exact (h3.tendsto.comp h1)
  have h4 : Tendsto (fun x => pt (θ (value (f x)))) (𝓝[half] p) (𝓝 (pt (θ v))) := by
    have h5 : ContinuousAt θ v := (hinv.1.differentiableAt (hUo.mem_nhds hvU)).continuousAt
    exact (OnePoint.continuous_coe.tendsto _).comp (h5.tendsto.comp h2)
  have h6 : Tendsto (fun x : Sph => x) (𝓝[half] p) (𝓝 (pt (θ v))) := by
    refine h4.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨z, hz, rfl⟩ := hx
    have h7 : θ (localCoord f z) = z := hconf.2.2.1.leftInvOn_invFunOn hz
    show pt (θ (localCoord f z)) = OnePoint.some z
    rw [h7]; rfl
  have h8 : p = pt (θ v) := tendsto_nhds_unique (tendsto_id.mono_left nhdsWithin_le_nhds) h6
  exact hp' (h8 ▸ mem_image_of_mem pt (hinv.2.1 hvU))

/-- A curve on the unit circle which is not constant passes over an arc. -/
theorem exists_arc {q : I → ℂ} (hq : Continuous q) {a b : I} (hab : a ≤ b)
    (h1 : ∀ u ∈ Icc a b, ‖q u‖ = 1) (hne : q a ≠ q b) :
    ∃ θ1 θ2 : ℝ, θ1 < θ2 ∧ ∀ t ∈ Ioo θ1 θ2, ∃ u ∈ Icc a b, q u = cis t := by
  set w := q a with hw
  have hw1 : ‖w‖ = 1 := h1 a ⟨le_rfl, hab⟩
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  set S : Set I := {t | a ≤ t ∧ ∀ u ∈ Icc a t, q u = w} with hS
  have haS : a ∈ S := ⟨le_rfl, fun u hu => by rw [le_antisymm hu.2 hu.1]⟩
  have hSc : IsClosed S := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have hat : a ≤ t := closure_minimal (fun t' (ht' : t' ∈ S) => ht'.1) isClosed_Ici ht
    have hqt : q t = w :=
      closure_minimal (t := q ⁻¹' {w}) (fun t' (ht' : t' ∈ S) => ht'.2 t' ⟨ht'.1, le_rfl⟩)
        (isClosed_singleton.preimage hq) ht
    refine ⟨hat, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hqt
    obtain ⟨t', h2, h3⟩ := mem_closure_iff.1 ht (Ioi u) isOpen_Ioi h
    exact h3.2 u ⟨hu.1, le_of_lt h2⟩
  obtain ⟨t0, ht0S, ht0⟩ : ∃ t0 ∈ S, ∀ t ∈ S, t ≤ t0 := by
    obtain ⟨t0, h2, h3⟩ := hSc.isCompact.exists_isGreatest ⟨a, haS⟩
    exact ⟨t0, h2, fun t ht => h3 ht⟩
  have hat0 : a ≤ t0 := ht0S.1
  have hqt0 : q t0 = w := ht0S.2 t0 ⟨hat0, le_rfl⟩
  have ht0b : t0 < b := by
    by_contra h
    exact hne (ht0S.2 b ⟨hab, not_lt.1 h⟩).symm
  -- near `t0` the curve stays close to `w`
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 (hq.continuousAt (x := t0)) 1 one_pos
  set r : I := ⟨min (b : ℝ) (t0 + δ / 2), le_min b.2.1 (by linarith [t0.2.1]),
    le_trans (min_le_left _ _) b.2.2⟩ with hr
  have ht0r : t0 < r := show (t0 : ℝ) < min (b : ℝ) (t0 + δ / 2) from
    lt_min ht0b (by linarith)
  have hrS : r ∉ S := fun h => absurd (ht0 r h) (not_le.2 ht0r)
  obtain ⟨v, hv, hvw⟩ : ∃ v ∈ Icc t0 r, q v ≠ w := by
    by_contra h
    push Not at h
    refine hrS ⟨hat0.trans ht0r.le, fun u hu => ?_⟩
    rcases le_total u t0 with h' | h'
    · exact ht0S.2 u ⟨hu.1, h'⟩
    · exact h u ⟨h', hu.2⟩
  have hsub : Icc t0 v ⊆ Icc a b := fun u hu =>
    ⟨hat0.trans hu.1, hu.2.trans (hv.2.trans (show (r : ℝ) ≤ b from min_le_left _ _))⟩
  have hslit : ∀ u ∈ Icc t0 v, q u / w ∈ slitPlane := by
    intro u hu
    have hur : (u : ℝ) ≤ t0 + δ / 2 :=
      (show (u : ℝ) ≤ r from hu.2.trans hv.2).trans (min_le_right _ _)
    have hd : dist u t0 < δ := by
      rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (show (t0 : ℝ) ≤ u from hu.1))]
      linarith
    have h2 := hclose hd
    rw [hqt0, dist_eq_norm] at h2
    have h3 : ‖q u / w - 1‖ < 1 := by
      rw [div_sub_one hw0, norm_div, hw1, div_one]; exact h2
    refine Or.inl ?_
    have h4 := (abs_re_le_norm (q u / w - 1)).trans_lt h3
    rw [sub_re, one_re] at h4
    linarith [(abs_lt.1 h4).1]
  set g : I → ℝ := fun u => arg (q u / w) with hg
  have hgc : ContinuousOn g (Icc t0 v) := fun u hu =>
    ((continuousAt_arg (hslit u hu)).comp
      (f := fun u => q u / w) (hq.div_const w).continuousAt).continuousWithinAt
  have hg0 : g t0 = 0 := by simp only [hg, hqt0, div_self hw0, arg_one]
  have hrep : ∀ u ∈ Icc a b, q u = cis (arg w + g u) := by
    intro u hu
    have h2 : ∀ z : ℂ, ‖z‖ = 1 → cis (arg z) = z := fun z hz => by
      have := norm_mul_exp_arg_mul_I z
      rwa [hz, ofReal_one, one_mul] at this
    have h3 : ‖q u / w‖ = 1 := by rw [norm_div, h1 u hu, hw1, div_one]
    have h4 : cis (arg w + g u) = cis (arg w) * cis (g u) := by
      unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf
    rw [h4, h2 w hw1, hg, h2 _ h3, mul_div_cancel₀ _ hw0]
  have hgv : g v ≠ 0 := fun h => by
    refine hvw ?_
    have h2 := hrep v (hsub ⟨hv.1, le_rfl⟩)
    have h3 := hrep t0 (hsub ⟨le_rfl, hv.1⟩)
    rw [h, ← hg0, ← h3, hqt0] at h2
    exact h2
  refine ⟨arg w + min 0 (g v), arg w + max 0 (g v), ?_, fun t ht => ?_⟩
  · have : min 0 (g v) < max 0 (g v) := min_lt_max.2 hgv.symm
    linarith
  have hmem : t - arg w ∈ uIcc (g t0) (g v) := by
    rw [hg0, uIcc]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨u, hu, hgu⟩ := intermediate_value_uIcc (by rwa [uIcc_of_le hv.1]) hmem
  rw [uIcc_of_le hv.1] at hu
  refine ⟨u, hsub hu, ?_⟩
  rw [hrep u (hsub hu), hgu]
  ring_nf

/-- **A chart cannot stay at one point outside its image while the boundary point moves.** -/
theorem still_of_chart (hf : Extended f half V) {p : I → Sph} (hp : Continuous p)
    (hcl : ∀ u, p u ∈ closure half) : Still V p (f ∘ p) := by
  intro a b hab hF hV
  by_contra hne
  have hT : ∀ u, T (p u) ∈ pt '' closedBall (0 : ℂ) 1 := by
    intro u
    have h1 : T (p u) ∈ closure disc := by
      rw [← IGBlueprint.Lib.HydroBdry.T_image_half, ← T.image_closure]
      exact mem_image_of_mem _ (hcl u)
    rw [IGBlueprint.Lib.N20_0.closure_disc_eq_image] at h1
    have h2 : closure D = closedBall (0 : ℂ) 1 := closure_ball _ one_ne_zero
    rwa [h2] at h1
  choose q hq1 hq2 using hT
  have hqc : Continuous q := by
    refine OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.continuous_iff.2 ?_
    have : (OnePoint.some ∘ q : I → Sph) = fun u => T (p u) := funext fun u => hq2 u
    rw [this]
    exact T.continuous.comp hp
  have h1 : ∀ u ∈ Icc a b, ‖q u‖ = 1 := by
    intro u hu
    refine le_antisymm (mem_closedBall_zero_iff.1 (hq1 u)) (not_lt.1 fun hlt => ?_)
    have h2 : T (p u) ∈ T '' half := by
      rw [IGBlueprint.Lib.HydroBdry.T_image_half, ← hq2 u]
      exact mem_image_of_mem pt (mem_ball_zero_iff.2 hlt)
    have h3 : p u ∈ half := (T.injective.mem_set_image).1 h2
    have h4 : f (p u) ∈ V := hf.1.2.2.1.mapsTo h3
    exact hV (show f (p a) ∈ V from (show f (p u) = f (p a) from hF u hu) ▸ h4)
  have hqne : q a ≠ q b := fun h => hne (T.injective (by rw [← hq2 a, ← hq2 b, h]))
  obtain ⟨θ1, θ2, hθ, harc⟩ := exists_arc hqc hab h1 hqne
  refine IGBlueprint.Lib.ArcNonconstancy.not_const_on_arc (IGBlueprint.Lib.N60_1Fin.ext_symm hf) hθ (f (p a)) ?_
  intro t ht
  obtain ⟨u, hu, hqu⟩ := harc t ht
  have h2 : T.symm (cpt t) = p u := by
    rw [T.symm_apply_eq, ← hq2 u, hqu]; rfl
  show f (T.symm (cpt t)) = f (p a)
  rw [h2]; exact hF u hu

end MoT.Pf.S19_N19_U
