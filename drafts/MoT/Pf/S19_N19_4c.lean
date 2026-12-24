import MoT.Pf.S19_N19_Ub
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N4_3Rep

/-!
Helpers for 19.N19.4: two curves of the same class, seen through a chart which need not be injective on the boundary.

* `transfer`: if one of the two visits a point once, the visits of the other one before and after are the same;
* `lift_mem`: a path in the closed half-plane whose image is a curve `G`, which visits `V` densely with preimages in a
  closed set `K`, lies in `K`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Pf.S19_N19_U
open scoped unitInterval Real

namespace MoT.Pf.S19_N19_4

attribute [local instance] sphMetric sph_secondCountable

theorem realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half := by
  have h1 : (x : ℂ) ∈ closure QuantumZipper.H := by
    refine Metric.mem_closure_iff.2 fun ε hε => ⟨x + (ε / 2 : ℝ) * Complex.I, ?_, ?_⟩
    · show 0 < ((x : ℂ) + (ε / 2 : ℝ) * Complex.I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.I_re]
      linarith
    · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by linarith)]
      linarith
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩

theorem realPt_not_half (x : ℝ) : realPt x ∉ half := fun h => by
  have h1 := IGBlueprint.Lib.N17_2Chart.mem_half.1 (show pt (x : ℂ) ∈ half from h)
  simp at h1

/-- Preimages of a convergent family go to the only preimage of the limit. -/
theorem tendsto_of_unique {ι : Type*} {l : Filter ι} {f : SphereMap} (hf : ContinuousOn f (closure half))
    {w : ι → Sph} {y z : Sph} (hw : ∀ᶠ i in l, w i ∈ closure half) (hfw : Tendsto (fun i => f (w i)) l (𝓝 y))
    (huniq : ∀ x ∈ closure half, f x = y → x = z) : Tendsto w l (𝓝 z) := by
  refine isClosed_closure.isCompact.tendsto_nhds_of_unique_mapClusterPt hw fun x hx hc => ?_
  refine huniq x hx ?_
  have : (𝓝 x ⊓ map w l).NeBot := hc
  set m := comap w (𝓝 x) ⊓ l with hm
  have : m.NeBot := by
    rw [← map_neBot_iff w, hm, inf_comm, Filter.push_pull, inf_comm]
    infer_instance
  have h1 : Tendsto w m (𝓝[closure half] x) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_comap.mono_left inf_le_left, hw.filter_mono inf_le_right⟩
  exact tendsto_nhds_unique ((hf x hx).tendsto.comp h1) (hfw.mono_left inf_le_right)

/-- **The visits before and after a point visited once are the same for two curves of one class.** -/
theorem transfer {p₁ p₂ : RawCurve} (heq : Curve.ofRaw p₁ = Curve.ofRaw p₂) {u s₀ : I} {y : Sph}
    (hu : p₁ u = y) (huniq : ∀ s, p₂ s = y → s = s₀) :
    (∀ s ≤ s₀, ∃ v ≤ u, p₁ v = p₂ s) ∧ (∀ s, s₀ ≤ s → ∃ v, u ≤ v ∧ p₁ v = p₂ s) ∧
      (∀ v ≤ u, ∃ s ≤ s₀, p₂ s = p₁ v) ∧ (∀ v, u ≤ v → ∃ s, s₀ ≤ s ∧ p₂ s = p₁ v) := by
  have h0 : matchCost p₁ p₂ = 0 := by rw [← dist_ofRaw, heq, dist_self]
  obtain ⟨e, hm⟩ := exists_matched_of_matchCost h0
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have lim := fun (τ : ℕ → I) => lim_exists l τ
  have match_eq : ∀ {τ : ℕ → I} {a b : I}, Tendsto τ l (𝓝 a) → Tendsto (fun n => e n (τ n)) l (𝓝 b) →
      p₁ a = p₂ b := fun ha hb => matched_lim hl hm p₁.continuous p₂.continuous ha hb
  have hu0 : Tendsto (fun n => e n u) l (𝓝 s₀) := by
    obtain ⟨b, hb⟩ := lim fun n => e n u
    have h1 : p₁ u = p₂ b := match_eq (τ := fun _ => u) tendsto_const_nhds hb
    rwa [huniq b (by rw [← h1, hu])] at hb
  have back : ∀ s : I, ∀ n, e n ((e n).symm s) = s := fun s n => (e n).apply_symm_apply s
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun v hv => ?_, fun v hv => ?_⟩
  · rcases eq_or_lt_of_le hs with h | h
    · exact ⟨u, le_rfl, by rw [h]; exact match_eq (τ := fun _ => u) tendsto_const_nhds hu0⟩
    obtain ⟨v, hv⟩ := lim fun n => (e n).symm s
    refine ⟨v, le_of_tendsto hv ?_, match_eq hv (by simp only [back]; exact tendsto_const_nhds)⟩
    filter_upwards [hu0.eventually (lt_mem_nhds h)] with n hn
    exact (lt_of_lt_of_le ((e n).symm.strictMono hn) (by rw [(e n).symm_apply_apply])).le
  · rcases eq_or_lt_of_le hs with h | h
    · exact ⟨u, le_rfl, by rw [← h]; exact match_eq (τ := fun _ => u) tendsto_const_nhds hu0⟩
    obtain ⟨v, hv⟩ := lim fun n => (e n).symm s
    refine ⟨v, ge_of_tendsto hv ?_, match_eq hv (by simp only [back]; exact tendsto_const_nhds)⟩
    filter_upwards [hu0.eventually (gt_mem_nhds h)] with n hn
    exact (lt_of_le_of_lt (by rw [(e n).symm_apply_apply]) ((e n).symm.strictMono hn)).le
  · obtain ⟨b, hb⟩ := lim fun n => e n v
    refine ⟨b, le_of_tendsto_of_tendsto' hb hu0 fun n => (e n).monotone hv, ?_⟩
    exact (match_eq (τ := fun _ => v) tendsto_const_nhds hb).symm
  · obtain ⟨b, hb⟩ := lim fun n => e n v
    refine ⟨b, le_of_tendsto_of_tendsto' hu0 hb fun n => (e n).monotone hv, ?_⟩
    exact (match_eq (τ := fun _ => v) tendsto_const_nhds hb).symm

/-- **A lift lies where its dense visits of `V` lie.** -/
theorem lift_mem {f : SphereMap} {V : Region} (hf : Extended f half V) (hpole : pole ∉ V) {α G fα : RawCurve}
    (hα : ∀ s, α s ∈ closure half) (hfα : ∀ s, fα s = f (α s)) (heq : Curve.ofRaw fα = Curve.ofRaw G)
    {K : Set Sph} (hK : IsClosed K) (h0 : G 0 ∈ V)
    (hgood : ∀ a b : I, a < b → ∃ x ∈ Ioo a b, G x ∈ V ∧ ∃ w ∈ half, w ∈ K ∧ f w = G x) :
    ∀ s, α s ∈ K := by
  have hVo : IsOpen V := hf.1.2.1.1
  have hmaps : MapsTo f half V := hf.1.2.2.1.mapsTo
  have hinj : InjOn f half := hf.1.2.2.1.injOn
  have pre : ∀ x ∈ closure half, f x ∈ V → x ∈ half := fun x hx hV => by
    by_contra h
    exact chart_outside hf hpole hx h hV
  have h0' : matchCost fα G = 0 := by rw [← dist_ofRaw, heq, dist_self]
  obtain ⟨e, hm⟩ := exists_matched_of_matchCost h0'
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  -- the times at which the lift is inside `V`
  have inside : ∀ s, fα s ∈ V → α s ∈ K := by
    intro s hs
    obtain ⟨a, ha⟩ := lim_exists l fun n => e n s
    have h1 : fα s = G a := matched_lim hl hm fα.continuous G.continuous (τ := fun _ => s) tendsto_const_nhds ha
    have h2 : α s ∈ half := pre _ (hα s) (hfα s ▸ hs)
    set D : Set I := {x | ∃ w ∈ half, w ∈ K ∧ f w = G x} with hD
    have hcl : a ∈ closure D := by
      refine mem_closure_iff.2 fun o ho hao => ?_
      have : ∃ c d : I, c < d ∧ Ioo c d ⊆ o := by
        obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho a hao
        rcases eq_or_lt_of_le a.2.2 with h | h
        · refine ⟨⟨max 0 (1 - ε), le_max_left _ _, max_le zero_le_one (by linarith)⟩, a, ?_, fun x hx => hb ?_⟩
          · show max 0 (1 - ε) < (a : ℝ)
            rw [h]; exact max_lt zero_lt_one (by linarith)
          · have hx1 : max 0 (1 - ε) < (x : ℝ) := hx.1
            have hx2 : (x : ℝ) < a := hx.2
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
            linarith [le_max_right 0 (1 - ε)]
        · refine ⟨a, ⟨min 1 (a + ε), le_min zero_le_one (by linarith [a.2.1]), min_le_left _ _⟩, ?_,
            fun x hx => hb ?_⟩
          · show (a : ℝ) < min 1 (a + ε)
            exact lt_min h (by linarith)
          · have hx1 : (a : ℝ) < x := hx.1
            have hx2 : (x : ℝ) < min 1 (a + ε) := hx.2
            rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
            linarith [min_le_right (1 : ℝ) (a + ε)]
      obtain ⟨c, d, hcd, hsub⟩ := this
      obtain ⟨x, hx, -, hw⟩ := hgood c d hcd
      exact ⟨x, hsub hx, hw⟩
    have : (𝓝[D] a).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
    have : ∀ x : I, ∃ w : Sph, x ∈ D → w ∈ half ∧ w ∈ K ∧ f w = G x := fun x => by
      by_cases hx : x ∈ D
      · obtain ⟨w, hw⟩ := hx
        exact ⟨w, fun _ => hw⟩
      · exact ⟨pt 0, fun h => absurd h hx⟩
    choose w hw using this
    have h3 : Tendsto w (𝓝[D] a) (𝓝 (α s)) := by
      refine tendsto_of_unique (l := 𝓝[D] a) hf.2 (y := G a) ?_ ?_ fun x hx hxa => ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        exact subset_closure (hw x hx).1
      · refine ((G.continuous.tendsto a).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (hw x hx).2.2.symm
      · have hxh : x ∈ half := pre _ hx (by rw [hxa, ← h1]; exact hs)
        exact hinj hxh h2 (by rw [hxa, ← h1, hfα])
    refine hK.mem_of_tendsto h3 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (hw x hx).2.1
  have h00 : fα 0 ∈ V := by
    rw [← IGBlueprint.Lib.N4_3Rep.start_ofRaw, heq, IGBlueprint.Lib.N4_3Rep.start_ofRaw]; exact h0
  have hent : Enters V G := fun a b hne => by
    have hab : a < b := by
      by_contra h
      exact hne.not_subsingleton (((subsingleton_Icc_of_ge (not_lt.1 h))).image G)
    obtain ⟨x, hx, hxV, -⟩ := hgood a b hab
    exact ⟨x, Ioo_subset_Icc_self hx, hxV⟩
  have hent' : Enters V fα := Enters.of_matched hm fα.continuous G.continuous hent
  have still : Still V α fα := by
    have h1 : (fα : I → Sph) = f ∘ α := funext hfα
    rw [h1]
    exact still_of_chart hf α.continuous hα
  intro s
  by_contra hs
  set w := α s with hw
  have hopen : IsOpen {t : I | α t = w} := by
    refine isOpen_iff_mem_nhds.2 fun t (ht : α t = w) => ?_
    have htK : α ⁻¹' Kᶜ ∈ 𝓝 t :=
      (hK.isOpen_compl.preimage α.continuous).mem_nhds (show α t ∈ Kᶜ by rw [ht]; exact hs)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 htK
    refine Metric.mem_nhds_iff.2 ⟨ε, hε, fun t' ht' => ?_⟩
    have hsub : uIcc t t' ⊆ α ⁻¹' Kᶜ := by
      intro x hx
      refine hb (Metric.mem_ball.2 (lt_of_le_of_lt ?_ (Metric.mem_ball.1 ht')))
      rw [Subtype.dist_eq, Subtype.dist_eq]
      refine Real.dist_right_le_of_mem_uIcc ?_
      rw [uIcc_comm]
      rcases le_total t t' with h | h
      · rw [uIcc_of_le h] at hx
        rw [uIcc_of_le (show (t : ℝ) ≤ t' from h)]
        exact ⟨hx.1, hx.2⟩
      · rw [uIcc_of_ge h] at hx
        rw [uIcc_of_ge (show (t' : ℝ) ≤ t from h)]
        exact ⟨hx.1, hx.2⟩
    have key : ∀ c d : I, c ≤ d → Icc c d ⊆ α ⁻¹' Kᶜ → α c = α d := by
      intro c d hcd hcd'
      have out : ∀ x ∈ Icc c d, fα x ∉ V := fun x hx hV => hcd' hx (inside x hV)
      have const : ∀ x ∈ Icc c d, fα x = fα c := by
        intro x hx
        by_contra hne
        obtain ⟨z, hz, hzV⟩ := hent' c d
          ⟨_, mem_image_of_mem _ hx, _, mem_image_of_mem _ ⟨le_rfl, hcd⟩, hne⟩
        exact out z hz hzV
      exact still c d hcd const (out c ⟨le_rfl, hcd⟩)
    show α t' = w
    rw [← ht]
    rcases le_total t t' with h | h
    · rw [uIcc_of_le h] at hsub
      exact (key t t' h hsub).symm
    · rw [uIcc_of_ge h] at hsub
      exact key t' t h hsub
  have hclosed : IsClosed {t : I | α t = w} := isClosed_eq α.continuous continuous_const
  have huniv : {t : I | α t = w} = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨s, rfl⟩
  have h1 : α 0 = w := show (0 : I) ∈ {t : I | α t = w} from huniv ▸ mem_univ _
  exact hs (h1 ▸ inside 0 h00)

end MoT.Pf.S19_N19_4
