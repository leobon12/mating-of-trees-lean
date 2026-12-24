import MoT.Num.N24_8Common
import IGBlueprint.Lib.N79_1Edge
import IGBlueprint.Lib.N49_2FinLwS
import IGBlueprint.Lib.N9_5FinField

/-!
# 24.8: the restrictions of the fields of two hosts with a common end

`ac_window`: two fields of the half-plane whose means have the same boundary values near the closure of a window have equivalent restrictions to it. `ac_A`: for two hosts with a common end `a` and
the same bank on `V'`, the laws of the field in `V`, `closure V ⊆ V'`, are absolutely continuous.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_8

theorem ac_window {O Ob : Window} {M₁ M₂ : ℂ → ℝ} (h₁ : Harmonic H M₁) (h₂ : Harmonic H M₂) (hOH : points O ⊆ H) (hObO : points Ob ⊆ points O)
    (hObc : IsCompact (closure (points Ob))) (hclO : closure (points Ob) ∩ H ⊆ points O) (hne : (points Ob).Nonempty)
    (hloc : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ H ⊆ points O ∧
      ∀ t ∈ Ioo (x - r) (x + r), Tendsto (fun z => M₁ z - M₂ z) (𝓝[H] (t : ℂ)) (𝓝 0)) :
    Equivalent ((gffLaw hWin M₁).map (restrictField Ob)) ((gffLaw hWin M₂).map (restrictField Ob)) := by
  have c₁ : ContinuousOn M₁ H := fun z hz => (h₁ z hz).1.continuousAt.continuousWithinAt
  have c₂ : ContinuousOn M₂ H := fun z hz => (h₂ z hz).1.continuousAt.continuousWithinAt
  have hcon : ∀ x : ℝ, (x : ℂ) ∈ closure (points Ob) → ∃ r : ℝ, 0 < r ∧ Metric.ball (x : ℂ) r ∩ H ⊆ points O := fun x hx => by
    obtain ⟨r, a, b, -⟩ := hloc x hx; exact ⟨r, a, b⟩
  have e₁ := N4_1.equivalent_restrict_half (c₁.locallyIntegrableOn hWin.isOpen.measurableSet) hOH hObO hObc hclO hne hcon
  have e₂ := N4_1.equivalent_restrict_half (c₂.locallyIntegrableOn hWin.isOpen.measurableSet) hOH hObO hObc hclO hne hcon
  have e₃ := N4_1.equivalent_ref_shift hOH hObO hObc hclO (hne.mono hObO) (c₁.mono (hObO.trans hOH)) (c₂.mono (hObO.trans hOH))
    (fun z hz => (h₁ z (hOH hz)).sub (h₂ z (hOH hz))) hloc
  exact N25_2.equivalent_trans e₁ (N25_2.equivalent_trans e₃ (N25_2.equivalent_symm e₂))

variable {K : ℝ} {V V' : Set ℂ} {E E' : DiskHost}

/-- **The restrictions of two hosts with a common end `a`.** -/
theorem ac_A (hE : E.Valid) (hE' : E'.Valid) (hK : 0 < K) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V') (hne : (V ∩ Metric.ball 0 1).Nonempty)
    (a₁ : E.a ∉ V') (ha : E.a = E'.a) (hs : SameBank E E' V') (hc : (V' ∩ Metric.sphere 0 1).Nonempty) :
    (Word.bare.field K).map (nrm E K (win V)) ≪ (Word.bare.field K).map (nrm E' K (win V)) := by
  have v₁ := viewA hE; have v₂ := viewA hE'
  obtain ⟨l, τ, hl, hΦ⟩ := aff_of v₁ v₂ (by rw [endA hE, endA hE', ha])
  obtain ⟨v₀, hv₀⟩ := hc
  have hβ := beta_eq v₁ v₂ hl hΦ hV' hv₀ (lim_A hE hE' hs hv₀)
  have hsd := side_A (side_B hs)
  have hW := cap_le hV
  have hl' : 0 < l⁻¹ := inv_pos.2 hl
  set b := Word.bare.outerSteps K with hbdef
  have hbv : b.valid := N47_2Fin.outerSteps_valid K _
  obtain ⟨hA, -, hAl⟩ := N25_6Fin.mean_spec hbv
  set μ : ℂ → ℂ := mv l⁻¹ (-(l⁻¹ * τ)) with hμ
  have hμH : MapsTo μ H H := fun z hz => (mv_up hl').2 hz
  have hMc : ContinuousOn b.mean H := fun z hz => (hA z hz).1.continuousAt.continuousWithinAt
  have hA2 : Harmonic H fun z => b.mean (μ z) + 0 := fun z hz => by
    simp only [add_zero]
    exact N4_1.harmonicAt_comp (hA _ (hμH hz)) (mv_diff.differentiableOn.analyticAt (s := univ) univ_mem)
  set Ob := low (E.f ∘ exchange) (win V) with hOb
  set O := low (E.f ∘ exchange) (win V') with hO
  have pOb : points Ob = H ∩ localCoord (E.f ∘ exchange) ⁻¹' points (win V) := low_pts v₁ _
  have pO : points O = H ∩ localCoord (E.f ∘ exchange) ⁻¹' points (win V') := low_pts v₁ _
  have hVV' : V ⊆ V' := subset_closure.trans hVV
  have hp : (E.f ∘ exchange) pole ∉ pt '' V' := by rw [endA hE]; exact nmem_pt a₁
  obtain ⟨U, hUo, hU⟩ := exists_U v₁ hV' hp
  -- the compact set of the closed half-plane which is seen as the closure of `V`
  set S : Set Sph := closure half ∩ (E.f ∘ exchange) ⁻¹' (pt '' closure V) with hS
  have hcV : IsCompact (closure V) := by
    obtain ⟨c, r, -, rfl⟩ := hV
    exact ((isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset isClosed_closure (closure_minimal inter_subset_right Metric.isClosed_closedBall))
  have hSc : IsClosed S := v₁.ext.2.preimage_isClosed_of_isClosed isClosed_closure (hcV.image OnePoint.continuous_coe).isClosed
  have hSp : S ⊆ range (pt : ℂ → Sph) := fun q hq => by
    induction q using OnePoint.rec with
    | infty => exact absurd (image_mono hVV hq.2) hp
    | coe z => exact mem_range_self z
  have hK0 : IsCompact ((pt : ℂ → Sph) ⁻¹' S) := OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.isCompact_preimage' hSc.isCompact hSp
  have hsub : points Ob ⊆ (pt : ℂ → Sph) ⁻¹' S := fun z hz => by
    rw [pOb] at hz
    have h1 := hz.2
    rw [mem_preimage, cap_pts hV] at h1
    exact ⟨subset_closure ⟨z, hz.1, rfl⟩, ⟨_, subset_closure h1.1, (v₁.val hz.1).symm⟩⟩
  have hcl : closure (points Ob) ⊆ (pt : ℂ → Sph) ⁻¹' S := closure_minimal hsub hK0.isClosed
  have hOObU : points O = H ∩ U := low_U v₁ hV' hU
  have hObne : (points Ob).Nonempty := by
    obtain ⟨w, hw⟩ := hne
    exact ⟨_, low_mem v₁ hW (by rw [cap_pts hV]; exact hw)⟩
  have heq := ac_window (O := O) (Ob := Ob) hA hA2 (by rw [pO]; exact inter_subset_left)
    (by rw [pOb, pO, cap_pts hV, cap_pts hV']; exact fun z hz => ⟨hz.1, hVV' hz.2.1, hz.2.2⟩) (hK0.of_isClosed_subset isClosed_closure hcl)
    (fun z hz => by
      rw [hOObU]
      have h1 := hcl hz.1
      obtain ⟨p, hp', e⟩ := (hU _ h1.1).2 (image_mono hVV h1.2)
      exact ⟨hz.2, (show p = z from OnePoint.coe_injective e) ▸ hp'⟩) hObne fun x hx => by
      have h1 := hcl hx
      have hxU : (x : ℂ) ∈ U := mem_sph.1 ((hU _ h1.1).2 (image_mono hVV h1.2))
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hUo _ hxU
      refine ⟨r, hr, by rw [hOObU]; exact fun z hz => ⟨hz.2, hrU hz.1⟩, fun t ht => ?_⟩
      have htU : (t : ℂ) ∈ U := hrU (by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_lt]; constructor <;> linarith [ht.1, ht.2])
      obtain ⟨v, hv, ev⟩ := (hU _ (rc t)).1 (mem_sph.2 htU)
      obtain ⟨σ, y₁, y₂, s₁, s₂, e₁, e₂⟩ := hsd v ⟨hv, v₁.rim ev.symm⟩
      have b1 : y₁ = t := N7_3Fin.realPt_inj (v₁.inj (rc _) (rc _) (e₁.trans ev))
      have b2 : l * y₂ + τ = t := by
        have h2 : (E.f ∘ exchange) (realPt (l * y₂ + τ)) = (E.f ∘ exchange) (realPt t) := by rw [← mvS_real, hΦ _ (rc y₂), e₂, ev]
        exact N7_3Fin.realPt_inj (v₁.inj (rc _) (rc _) h2)
      subst b1
      have off : ∀ {y : ℝ}, y ∈ σ.ray → y ∉ (b.changes : Set ℝ) := fun {y} hy h => N56_9Fin.ray_ne hy (hcA K y h)
      have hμt : μ (y₁ : ℂ) = (y₂ : ℂ) := by
        rw [← b2, ← mv_real, hμ]; exact mv_left hl _
      have l1 := hAl _ (off s₁)
      have l2 : Tendsto (fun z => b.mean (μ z) + 0) (𝓝[H] ((y₁ : ℝ) : ℂ)) (𝓝 (b.value y₂)) := by
        simp only [add_zero]
        refine (hAl _ (off s₂)).comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
        · rw [← hμt]; exact (mv_cont.tendsto _).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with z hz using hμH hz
      have := l1.sub l2
      rwa [flat_side hbv (hcA K) s₁ s₂, sub_self] at this
  -- the two laws
  set a : ℂ → ℝ := fun v => -chi (dual K) * liA E v with hadef
  have ca : ContinuousOn a (points (win V)) := continuousOn_const.mul (v₁.cont.mono hW)
  have mOb : MapsTo (ivA E) (points (win V)) (points Ob) := fun w hw => low_mem v₁ hW hw
  have hObH : Ob ≤ hWin := low_le v₁ _
  have mR : Measurable (pullAdd (U := Ob) (win V) (ivA E) a) := N27_1Q9.meas_pull (v₁.gd.mono hW) (v₁.gb.injOn.mono hW) mOb ca
  have mo := N56_9Fin.meas_out (dual K)
  have mr : Measurable (restrictField (U := hWin) Ob) := N27_5.measurable_restrict_window hObH
  have mμ : Measurable (pullAdd (U := hWin) hWin μ fun _ => (0 : ℝ)) := N27_1Q9.meas_pull mv_diff.differentiableOn (mv_inj hl').injOn hμH continuousOn_const
  have rr : ∀ h : HField, pullAdd (win V) (ivA E) a (restrictField Ob h) = pullAdd (win V) (ivA E) a h := fun h =>
    N25_6Fin.pullAdd_restr (v₁.gd.mono hW) (v₁.gb.injOn.mono hW) mOb hObH ca h
  have E1 : (Word.bare.field K).map (nrm E K (win V)) = ((gffLaw hWin b.mean).map (restrictField Ob)).map (pullAdd (win V) (ivA E) a) := by
    show _ = (b.law.map _).map _
    rw [hbdef, ← N56_9Fin.out_law, Measure.map_map mr mo, Measure.map_map mR (mr.comp mo)]
    congr 1
    funext g
    show nrm E K (win V) g = pullAdd (win V) (ivA E) a (restrictField Ob (centeredOut (dual K) g))
    rw [rr]; exact rdA hE hK hW g
  have E2 : (Word.bare.field K).map (nrm E' K (win V)) = ((gffLaw hWin fun z => b.mean (μ z) + 0).map (restrictField Ob)).map (pullAdd (win V) (ivA E) a) := by
    have h1 : gffLaw hWin (fun z => b.mean (μ z) + 0) = b.law.map (pullAdd (U := hWin) hWin μ fun _ => (0 : ℝ)) := by
      refine (N9_5Fin.pull_law N7_1F.hWin_adm N7_1F.hWin_adm ?_ hMc continuousOn_const).symm
      exact ⟨mv_diff.differentiableOn, hμH, (mv_inj hl').injOn, fun z hz => ⟨mv l τ z, (mv_up hl).2 hz, mv_left hl z⟩⟩
    rw [h1, hbdef, ← N56_9Fin.out_law, Measure.map_map mμ mo, Measure.map_map mr (mμ.comp mo), Measure.map_map mR (mr.comp (mμ.comp mo))]
    congr 1
    funext g
    show nrm E' K (win V) g = pullAdd (win V) (ivA E) a (restrictField Ob (pullAdd hWin μ (fun _ => 0) (centeredOut (dual K) g)))
    rw [rr, N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (a := fun _ => 0) (b := a) mv_diff.differentiableOn (mv_inj hl').injOn hμH continuousOn_const
      (v₁.gd.mono hW) (v₁.gb.injOn.mono hW) (v₁.gb.mapsTo.mono_left hW) ca, rdA hE' hK hW g]
    refine N14_1.pullAdd_congrOn (fun v hv => ?_) (fun v hv => ?_) _
    · show ivA E' v = μ (ivA E v)
      rw [aff_inv v₁ v₂ hl hΦ (hW hv)]; exact (mv_left hl _).symm
    · show -chi (dual K) * liA E' v = 0 + a v
      rw [zero_add, hadef]
      show _ = -chi (dual K) * liA E v
      rw [hβ v (by rw [cap_pts hV'] ; rw [cap_pts hV] at hv; exact ⟨hVV' hv.1, hv.2⟩)]
  rw [E1, E2]
  exact heq.1.map mR

end MoT.Num.N24_8
