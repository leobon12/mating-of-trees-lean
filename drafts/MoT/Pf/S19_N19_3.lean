import MoT.Pf.S19_N19_3d
import MoT.Pf.S19_N19_3e
import MoT.Pf.S19_N19_2
import MoT.Pf.S17_N1a
import MoT.SfcCone

/-!
# N19.3: the blocks of the two halves at a fixed quantum time

Three results which are not yet proved are named hypotheses: the fillings at the time `0` (19.N19.2), the two facts of
17.N17.3 about the curve in quantum time, and Theorem 17.1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open scoped unitInterval ENNReal
open IGBlueprint MoT MoT.Sfc IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S19_N19_3

attribute [local instance] sphMetric sph_secondCountable

/-! ### The event on the decorated surface -/

theorem fine_map (q : Curve) (a : ℂ) (ha : a ≠ 0) :
    Fine (q.map (atInfinity (mulChart a⁻¹))).rep ↔ Fine q.rep := by
  set h : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ a⁻¹ (inv_ne_zero ha) with hh
  set G : Sph ≃ₜ Sph := Homeomorph.onePointCongr h with hG
  have hmap : q.map (atInfinity (mulChart a⁻¹)) = Curve.ofRaw ((G : C(Sph, Sph)).comp q.rep) := by
    refine IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => ?_
    rw [ContinuousMap.comp_apply, ← IGBlueprint.Lib.N1_2.run_eq_rep]
    rfl
  rw [hmap, fine_rep]
  refine fine_image q.rep G h ?_ (fun z => rfl) rfl
  simp [hh]

def event (γ : ℝ) : DSphere γ 1 → Prop :=
  Quot.lift (fun d => Fine (d.2 0).rep) fun p q hpq => by
    obtain ⟨a, ha, rfl⟩ := hpq
    exact propext (fine_map (p.2 0) a ha).symm

theorem measurableSet_event (γ : ℝ) : MeasurableSet {q : DSphere γ 1 | event γ q} := by
  show MeasurableSet ((fun d : Dec ⊤ 1 => d.2 0) ⁻¹' {l : Curve | Fine l.rep})
  exact measurableSet_fine_rep.preimage ((measurable_pi_apply 0).comp measurable_snd)

theorem event_onSphere (γ : ℝ) (h : PlaneField) {c : Contour} (hc : c.proper) :
    event γ (onSphere₁ γ h c) ↔ Fine (loopRaw c hc) := by
  show Fine (loop c).rep ↔ _
  rw [loop_eq hc, fine_rep]

/-! ### The curve at the other time -/

theorem proper_reroot {c : Contour} (hc : c.proper) (t : ℝ) : (reroot c t).proper := by
  set G : Sph ≃ₜ Sph := Homeomorph.onePointCongr (Homeomorph.addRight (-c.η t)) with hG
  have hpole : G pole = pole := rfl
  have hpt : ∀ z, G (pt z) = pt (z - c.η t) := fun z => by
    rw [sub_eq_add_neg]
    rfl
  have key : ∀ (l : Filter ℝ), Tendsto (fun s => t + s) l l → Tendsto (fun s => pt (c.η s)) l (𝓝 pole) →
      Tendsto (fun s => pt ((reroot c t).η s)) l (𝓝 pole) := by
    intro l h1 h2
    have := (G.continuous.tendsto pole).comp (h2.comp h1)
    rw [hpole] at this
    refine this.congr fun s => ?_
    exact hpt _
  refine ⟨?_, key _ (tendsto_atBot_add_const_left _ t tendsto_id) hc.2.1,
    key _ (tendsto_atTop_add_const_left _ t tendsto_id) hc.2.2⟩
  exact (hc.1.comp (continuous_const.add continuous_id)).sub continuous_const

theorem proper_retime {c : Contour} (hc : c.proper) (τ : ℝ ≃o ℝ) : (retime c τ).proper :=
  ⟨hc.1.comp τ.continuous, hc.2.1.comp τ.tendsto_atBot, hc.2.2.comp τ.tendsto_atTop⟩

/-- After re-rooting at `t`, `0` is visited once. -/
theorem zeros_reroot {c : Contour} (hsurj : Function.Surjective c.η) (hF : MoT.ContourFacts c) (t : ℝ)
    (hc : (reroot c t).proper) (h1 : OneVisit (loopRaw (reroot c t) hc)) :
    {u : I | loopRaw (reroot c t) hc u = pt 0} = {lpar 0} := by
  have h0 : loopRaw (reroot c t) hc (lpar 0) = pt 0 := by
    rw [loopRaw_lpar]
    show pt (c.η (t + 0) - c.η t) = pt 0
    rw [add_zero, sub_self]
  refine Subset.antisymm (fun u hu => ?_) (singleton_subset_iff.2 h0)
  by_contra hne
  obtain ⟨-, hul, hu0⟩ := loopRaw_eq_pt hc hu
  have hr : lg u ≠ 0 := fun h => hne (by rw [mem_singleton_iff, hul, h])
  have hconst : ∀ s ∈ uIcc 0 (lg u), c.η (t + s) = c.η t := by
    intro s hs
    have hm : lpar s ∈ uIcc (lpar 0) u := by
      rw [hul]
      have hm := logistic_strictMono.monotone
      rcases mem_uIcc.1 hs with h | h
      · refine mem_uIcc.2 (Or.inl ⟨hm h.1, ?_⟩)
        have : lg (lpar (lg u) : ℝ) = lg u := lg_logistic _
        exact hm (this.symm ▸ h.2)
      · refine mem_uIcc.2 (Or.inr ⟨?_, hm h.2⟩)
        have : lg (lpar (lg u) : ℝ) = lg u := lg_logistic _
        exact hm (this.symm ▸ h.1)
    have := h1.uIcc_subset h0 hu hm
    rw [mem_setOf_eq, loopRaw_lpar] at this
    exact sub_eq_zero.1 (OnePoint.coe_injective this)
  have hlt : min 0 (lg u) < max 0 (lg u) := min_lt_max.2 hr.symm
  obtain ⟨z, r, hrpos, hball⟩ := hF.balls (t + min 0 (lg u)) (t + max 0 (lg u)) (by linarith)
  have hval : ∀ v ∈ Icc (t + min 0 (lg u)) (t + max 0 (lg u)), c.η v = c.η t := by
    intro v hv
    have : v - t ∈ uIcc 0 (lg u) := ⟨by linarith [hv.1], by linarith [hv.2]⟩
    have := hconst _ this
    rwa [add_sub_cancel] at this
  obtain ⟨v, hv⟩ := hsurj z
  have hvmem : v ∈ c.η ⁻¹' ball z r := by
    rw [mem_preimage, hv]
    exact mem_ball_self hrpos
  have hz : z = c.η t := hv ▸ hval v (Ioo_subset_Icc_self (hball hvmem))
  have hlmem : t + min 0 (lg u) ∈ c.η ⁻¹' ball z r := by
    rw [mem_preimage, hval _ (left_mem_Icc.2 (by linarith)), hz]
    exact mem_ball_self hrpos
  exact (hball hlmem).1.false

theorem fill_of_reroot {c : Contour} {t : ℝ} {e : Side} (h : Fill (reroot c t) 0 e) : Fill c t e := by
  set g : ℂ ≃ₜ ℂ := Homeomorph.addRight (-c.η t) with hg
  have hgv : ∀ z, g z = z - c.η t := fun z => by
    rw [sub_eq_add_neg]
    rfl
  have hval : ∀ r, (reroot c t).η (0 + e.sign * r) = g (c.η (t + e.sign * r)) := fun r => by
    rw [hgv, zero_add]
    rfl
  have himg : ∀ S : Set ℝ, (reroot c t).η '' S = g '' (c.η '' ((fun s => t + s) '' S)) := fun S => by
    rw [image_image, image_image]
    exact image_congr fun s _ => (hgv _).symm
  have hhalf : halfImage (reroot c t) 0 e = g '' halfImage c t e := by
    cases e
    · show (reroot c t).η '' Iic 0 = g '' (c.η '' Iic t)
      rw [himg, image_const_add_Iic, add_zero]
    · show (reroot c t).η '' Ici 0 = g '' (c.η '' Ici t)
      rw [himg, image_const_add_Ici, add_zero]
  intro s₁ s s₂ h1 h12 h23 x hx1 hx2
  have hxi : x ∈ interior (halfImage c t e) := connectedComponentIn_nonempty_iff.1 ⟨_, hx1⟩
  have hcomp : connectedComponentIn (interior (halfImage (reroot c t) 0 e)) (g x)
      = g '' connectedComponentIn (interior (halfImage c t e)) x := by
    rw [hhalf, ← g.image_interior, g.image_connectedComponentIn hxi]
  have := h s₁ s s₂ h1 h12 h23 (g x) (by rw [hcomp, hval]; exact mem_image_of_mem _ hx1)
    (by rw [hcomp, hval]; exact mem_image_of_mem _ hx2)
  rw [hcomp, hval, ← g.image_closure] at this
  exact g.injective.mem_set_image.1 this

/-! ### The theorem -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- N19.3 for the blocks. `hfill` is 19.N19.2, `hclock` and `harea` are 17.N17.3, `h171` is Theorem 17.1 at the time
`t`. -/
theorem n19_3_blocks (γ : ℝ) (_hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (hfill : MoT.Pf.S19_N19_2.Fillings γ)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (harea : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      planeArea γ (h x) = volume.map η.η ∧ MoT.ContourFacts η ∧
        planeArea γ (h x) {z | (η.η ⁻¹' {z}).Nontrivial} = 0 ∧ ∀ t, planeArea γ (h x) (MoT.Sfc.cut η t) = 0)
    (h171 : let η := fun x => quantumCurve γ (h x) (ξ x)
      let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) t) (reroot (η x) t)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ e : Side, let A := outward η t e; let W := onSphere (win (halfImage η t e))
        let J := fun U : Set Sph => {s : ℝ | 0 < s ∧ pt (η.η (t + e.sign * s)) ∈ U}
        (∀ U, IsComp W U → A.singleBlock U ∧
            (∀ s₁ ∈ J U, ∀ s₂ ∈ J U, ∀ s ∈ Icc s₁ s₂, pt (η.η (t + e.sign * s)) ∈ closure U) ∧
            volume (J U) = planeArea γ (h x) (pt ⁻¹' U)) ∧
          (∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
            Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U'))) ∧
          (∀ U U', IsComp W U → IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ J U, ∀ s' ∈ J U', s < s') ∧
          volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (η.η (t + e.sign * s)) ∉ U} = 0 := by
  obtain ⟨r, -, hr, -⟩ := hfill P h ξ hC
  have hbase : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (η.proper ∧ Function.Surjective η.η ∧ planeArea γ (h x) = volume.map η.η ∧ MoT.ContourFacts η ∧
        planeArea γ (h x) (MoT.Sfc.cut η t) = 0) ∧ ∃ hc : η.proper, Fine (loopRaw η hc) := by
    filter_upwards [hclock, harea, hr] with x h1 h2 h3
    intro η
    obtain ⟨-, hc, hsurj, hm, h0, τ, -, hτ0, hξ⟩ := h1
    obtain ⟨har, hshape, -, hcut⟩ := h2
    refine ⟨⟨hc, hsurj, har, hshape, hcut t⟩, hc, ?_⟩
    have hξc : (ξ x).proper := by
      rw [hξ]
      exact proper_retime hc τ
    refine fine_of_fill hc hshape h0 hm fun e => ?_
    have := fill_of_isHalf hξc (h3 e)
    rw [hξ] at this
    exact fill_retime hτ0 this
  obtain ⟨hX, hY, hXY⟩ := h171
  have hXae : ∀ᵐ x ∂P, event γ (onSphere₁ γ (h x) (quantumCurve γ (h x) (ξ x))) := by
    filter_upwards [hbase] with x hx
    obtain ⟨-, hc, hf⟩ := hx
    exact (event_onSphere γ _ hc).2 hf
  have hYae := (ae_map_iff hX (measurableSet_event γ)).2 hXae
  rw [hXY, ae_map_iff hY (measurableSet_event γ)] at hYae
  filter_upwards [hbase, hYae] with x hx hy
  intro η e
  obtain ⟨⟨hc, hsurj, har, hshape, hcut⟩, -⟩ := hx
  have hc' := proper_reroot hc t
  have hfine := (event_onSphere γ _ hc').1 hy
  have hz := zeros_reroot hsurj hshape t hc' hfine.2
  have hF : Fill η t e := fill_of_reroot (fill_of_fine hc' hz hfine e)
  exact blocks_of_fill (μ := planeArea γ (h x)) ⟨hc, hsurj, har, hshape, hcut⟩ hF

end MoT.Pf.S19_N19_3
