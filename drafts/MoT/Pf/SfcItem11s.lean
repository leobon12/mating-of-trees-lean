import MoT.SfcInverse
import MoT.Pf.S19_AtTime
import MoT.Pf.S19_N7
import MoT.Pf.S18_N7

/-!
# Item 1.11: the rule of scale is needed

After an independent dilation by `1` or `2` the pair of lengths is unchanged (`pair_dilate`: walks, their lengths and
the mergers move with the plane), and it does not determine the curve up to a rotation: the modulus of `G` of the pair at
rational times would be that of the curve both when the factor is `1` and, by independence, when it is `2`.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint OnePoint
open MoT.Sfc
open scoped unitInterval Topology ENNReal

namespace MoT.Pf.SfcItem11s
open MoT MoT.Pf.S18_N4 MoT.Pf.S19_AtTime

/-! ### A dilated curve in area time -/

theorem areaTime_Hb {e : Contour} (hA : e.areaTime) (h0 : e.η 0 = 0) {m : ℝ} (hm : 0 < m) : (Hb m e).areaTime := by
  have hac : ((m⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (inv_ne_zero hm.ne')
  have hl : ((m ^ 2)⁻¹ : ℝ) = ‖((m⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hm.le), inv_pow]
  have := MoT.Pf.S23_P1.areaTime_moved hA (a := ((m⁻¹ : ℝ) : ℂ)) hac (l := (m ^ 2)⁻¹) (z₀ := 0) (t₀ := 0) hl h0
  rw [reroot_zero h0] at this
  have e1 : Hb m e = retime (dilate ((m⁻¹ : ℝ) : ℂ)⁻¹ e) fun s => (m ^ 2)⁻¹ * s := by
    refine congrArg Contour.mk (funext fun v => ?_)
    show (m : ℂ) * e.η ((m ^ 2)⁻¹ * v) = (((m⁻¹ : ℝ) : ℂ))⁻¹ * e.η ((m ^ 2)⁻¹ * v)
    rw [Complex.ofReal_inv, inv_inv]
  rw [e1]
  exact this

theorem nice_dilate {c : Contour} (hc : Nice c) {m : ℝ} (hm : 0 < m) : Nice (dilate (m : ℂ) c) := by
  obtain ⟨e, τ, h0, hη, hA, hcont, h00⟩ := hc
  have hb : (0 : ℝ) < m ^ 2 := pow_pos hm 2
  refine ⟨Hb m e, τ.trans (OrderIso.mulLeft₀ _ hb), ?_, ?_, areaTime_Hb hA h00 hm, continuous_Hb hcont m, ?_⟩
  · show m ^ 2 * τ 0 = 0
    rw [h0, mul_zero]
  · rw [hη]
    refine congrArg Contour.mk (funext fun u => ?_)
    simp only [retime, Hb, Function.comp_apply, OrderIso.trans_apply, OrderIso.mulLeft₀_apply,
      inv_mul_cancel_left₀ hb.ne']
  · show (m : ℂ) * e.η ((m ^ 2)⁻¹ * 0) = 0
    rw [mul_zero, h00, mul_zero]

theorem clocked_dilate_reroot {c : Contour} (hc : Nice c) {m : ℝ} (hm : 0 < m) (t : ℝ) :
    clocked volume (reroot (dilate (m : ℂ) c) t) = Hb m (clocked volume (reroot c t)) := by
  obtain ⟨e, τ, h0, hη, hA, hcont, h00⟩ := hc
  set e₀ := reroot e (τ t) with he₀
  have he₀A : e₀.areaTime := areaTime_reroot hA _
  have he₀0 : e₀.η 0 = 0 := by simp [he₀, reroot]
  obtain ⟨τ', h0', hre⟩ := reroot_retime e τ t
  rw [← hη] at hre
  have hcl : clocked volume (reroot c t) = e₀ := by
    rw [hre]
    exact clocked_unique he₀A τ' h0' rfl
  have hb : (0 : ℝ) < m ^ 2 := pow_pos hm 2
  have hrs : reroot (dilate (m : ℂ) c) t = dilate (m : ℂ) (reroot c t) := by
    refine congrArg Contour.mk (funext fun u => ?_)
    show (m : ℂ) * c.η (t + u) - (m : ℂ) * c.η t = (m : ℂ) * (c.η (t + u) - c.η t)
    ring
  have hdil : reroot (dilate (m : ℂ) c) t = retime (Hb m e₀) (τ'.trans (OrderIso.mulLeft₀ _ hb)) := by
    rw [hrs, hre]
    refine congrArg Contour.mk (funext fun u => ?_)
    simp only [retime, Hb, Function.comp_apply, OrderIso.trans_apply, OrderIso.mulLeft₀_apply,
      inv_mul_cancel_left₀ hb.ne']
    rfl
  rw [hcl, hdil]
  refine clocked_unique (areaTime_Hb he₀A he₀0 hm) _ ?_ rfl
  show m ^ 2 * τ' 0 = 0
  rw [h0', mul_zero]

/-! ### Facts at almost every time -/

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem prob_curveLaw (hC : Coupled γ P h ξ) : IsProbabilityMeasure (curveLaw γ) := by
  have := hC.prob
  rw [← hC.curve.2]
  exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance

/-- An almost sure property of the curve holds after re-rooting at almost every quantum time. -/
theorem clocked_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {p : Contour → Prop} (hp : ∀ᵐ d ∂curveLaw γ, p d) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, p (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
  have := hC.prob
  have := prob_curveLaw hC
  set η := fun x => quantumCurve γ (h x) (ξ x) with hηdef
  have hηm : AEMeasurable η P := measurable_snd.comp_aemeasurable (MoT.Pf.S17_N17_6.n17_6_pair γ hγ P h ξ hC 0).1
  set ηm := hηm.mk η with hηmk
  have hmm : Measurable ηm := hηm.measurable_mk
  obtain ⟨E, hE, hEw, hEae⟩ := full_inside hp
  obtain ⟨Et, hEt, hEiff⟩ := read_set (X := Unit) (S := {q | q.2 ∈ E}) (measurable_snd hE)
  have nice : ∀ᵐ x ∂P, η x = ηm x ∧ Nice (η x) := hηm.ae_eq_mk.and (ae_nice hγ hC)
  have hread : ∀ x t, Nice (η x) → ∃ d : Contour, clocked volume (reroot (η x) t) = d ∧ Continuous d.η ∧
      areaRead (rr t (η x)) = d.η := by
    rintro x t ⟨e₁, τ, h0, hη, hA, hcont, h00⟩
    have he₀c : Continuous (reroot e₁ (τ t)).η :=
      (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
    have he₀A : (reroot e₁ (τ t)).areaTime := areaTime_reroot hA _
    have hηc : Continuous (η x).η := by
      rw [hη]
      exact hcont.comp τ.continuous
    obtain ⟨τ', h0', hre⟩ := reroot_retime e₁ τ t
    rw [← hη] at hre
    refine ⟨reroot e₁ (τ t), ?_, he₀c, ?_⟩
    · rw [hre]
      exact clocked_unique he₀A τ' h0' rfl
    · rw [rr_eq hηc, hre]
      exact areaRead_retime he₀c he₀A τ' h0'
  have hEtP : ∀ t : ℝ, ∀ᵐ x ∂P, ((), areaRead (rr t (ηm x))) ∈ Et := fun t => by
    filter_upwards [reroot_ac γ hγ P h ξ hC t (fun d => d ∈ E) hEae, nice] with x hx hn
    obtain ⟨d, h1, h2, h3⟩ := hread x t hn.2
    rw [← hn.1, h3]
    change clocked volume (reroot (η x) t) ∈ E at hx
    rw [h1] at hx
    exact (hEiff () d h2).1 hx
  have hmeas : MeasurableSet {w : ℝ × Ω | ((), areaRead (rr w.1 (ηm w.2))) ∈ Et} := by
    have h1 : Measurable fun w : ℝ × Ω => rr w.1 (ηm w.2) :=
      measurable_rr.comp (g := fun q : ℝ × Contour => rr q.1 q.2) (f := fun w : ℝ × Ω => (w.1, ηm w.2))
        (measurable_fst.prodMk (hmm.comp measurable_snd))
    exact (measurable_const.prodMk (measurable_areaRead.comp h1)) hEt
  have h4 := (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := P) hmeas).2 (Eventually.of_forall hEtP)
  have h5 := (Measure.measurePreserving_swap (μ := P) (ν := volume)).quasiMeasurePreserving.ae h4
  filter_upwards [Measure.ae_ae_of_ae_prod h5, nice] with x hx hn
  refine hx.mono fun t ht => ?_
  obtain ⟨d, h1, h2, h3⟩ := hread x t hn.2
  change ((), areaRead (rr t (ηm x))) ∈ Et at ht
  rw [← hn.1, h3] at ht
  rw [h1]
  exact hEw d ((hEiff () d h2).2 ht)

/-- The walks of almost every curve are dilation covariant in the sense which `walk_move` needs. -/
theorem walked_Hb (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ d ∂curveLaw γ, Walked γ (Hb m d) := by
  have := prob_curveLaw hC
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hlaw := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ (m : ℂ) hmc
  have h1 : ∀ᵐ c ∂curveLaw γ, Walked γ (clocked volume (dilate (m : ℂ) c)) := by
    have hw : ∀ᵐ c ∂curveLaw γ, Walked γ c := ae_wit hγ
    rw [← hlaw.2] at hw
    exact ae_of_ae_map hlaw.1 hw
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
  filter_upwards [h1, hmd] with c hc hcm
  have e : clocked volume (dilate (m : ℂ) c) = Hb m c := by
    rw [MoT.Pf.S17_N17_2.clocked_dilate hcm hmc]
    refine congrArg Contour.mk (funext fun v => ?_)
    simp only [dilate, Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg hm.le]
  rwa [e] at hc

/-! ### The pair under a dilation -/

theorem chg_undo (γ : ℝ) {m : ℝ} (hm : 0 < m) (g : PlaneField) :
    MoT.chg γ ⊤ (fun z => (m : ℂ) * z + 0) (MoT.chg γ ⊤ (fun z => (m : ℂ)⁻¹ * z) g) = g := by
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have h1 : Conf (fun z => (m : ℂ)⁻¹ * z) ⊤ ⊤ := by
    have e : (fun z : ℂ => (m : ℂ)⁻¹ * z) = fun z => (m : ℂ)⁻¹ * z + 0 := by
      funext z
      rw [add_zero]
    rw [e]
    exact conf_affine (inv_ne_zero hmc) _
  have h2 : ((fun z => (m : ℂ)⁻¹ * z) ∘ fun z => (m : ℂ) * z + 0) = id := by
    funext z
    show (m : ℂ)⁻¹ * ((m : ℂ) * z + 0) = z
    rw [add_zero, inv_mul_cancel_left₀ hmc]
  rw [MoT.chg_comp γ h1 (conf_affine hmc 0), h2, MoT.chg_id]

/-- A dilation of field and curve together does not change the pair of lengths. -/
theorem pair_dilate (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {m : ℝ} (hm : 0 < m) :
    ∀ᵐ x ∂P, lengthPair γ (MoT.chg γ ⊤ (fun z => (m : ℂ)⁻¹ * z) (h x))
        (dilate (m : ℂ) (quantumCurve γ (h x) (ξ x))) =
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) := by
  have := hC.prob
  obtain ⟨_, _, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  obtain ⟨-, hpair, -, -⟩ := H P h ξ hC
  have hg := MoT.Pf.S18_N7.goodWalks γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1
  have fu : ∀ p : (Fin 1 → ℝ) → Prop, (∀ᵐ u : Fin 1 → ℝ, p u) → ∀ᵐ u : ℝ, p fun _ => u := by
    intro p hp
    have := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae hp
    filter_upwards [this] with u hu
    have e1 : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u) = fun _ => u := by
      funext i
      rw [Subsingleton.elim i default]
      rfl
    rwa [e1] at hu
  have hA2 := (Measure.measurePreserving_swap (μ := P) (ν := volume)).quasiMeasurePreserving.ae
    (atTime_all γ hγ P h ξ hC).2
  have hD := walked_Hb hγ hC hm
  filter_upwards [hpair, hg, ae_nice hγ hC, walked_ae hγ hC, walked_fixed hγ hC 0, clocked_ae hγ hC hD,
    reroot_ac γ hγ P h ξ hC 0 _ hD, Measure.ae_ae_of_ae_prod hA2, (atTime_all γ hγ P h ξ hC).1 0]
    with x hp g hn w w0 wd wd0 la la0
  set η := quantumCurve γ (h x) (ξ x) with hη
  set Z := lengthPair γ (h x) η with hZ
  have hZp : IsPair γ (h x) η Z := hp
  have hmc : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hη0 : η.η 0 = 0 := by
    obtain ⟨e, τ, h0, he, -, -, h00⟩ := hn
    rw [he]
    show e.η (τ 0) = 0
    rw [h0, h00]
  have hundo : η = dilate ((m : ℂ)⁻¹) (reroot (dilate (m : ℂ) η) 0) := by
    refine congrArg Contour.mk (funext fun u => ?_)
    show η.η u = (m : ℂ)⁻¹ * ((m : ℂ) * η.η (0 + u) - (m : ℂ) * η.η 0)
    rw [hη0, mul_zero, sub_zero, zero_add, inv_mul_cancel_left₀ hmc]
  have W : ∀ t, Walked γ (clocked volume (reroot η t)) → Walked γ (Hb m (clocked volume (reroot η t))) →
      ∀ i, walk (γ ^ 2) (dilate (m : ℂ) η) t i = (walk (γ ^ 2) η t i).map (moveMap m 0) := by
    intro t v1 v2 i
    have v3 : Walked γ (clocked volume (reroot (dilate (m : ℂ) η) (0 + t))) := by
      rw [zero_add, clocked_dilate_reroot hn hm]
      exact v2
    have key := walk_move hm hundo (nice_dilate hn hm) v3 v1 i
    have e0 : (dilate (m : ℂ) η).η 0 = 0 := by
      show (m : ℂ) * η.η 0 = 0
      rw [hη0, mul_zero]
    rwa [zero_add, e0] at key
  have hcont : ∀ᵐ t : ℝ, ∀ i, coord i (Z t) =
      increment γ (MoT.chg γ ⊤ (fun z => (m : ℂ)⁻¹ * z) (h x)) (dilate (m : ℂ) η) i 0 t := by
    filter_upwards [hZp.2, fu _ g, w, wd, la] with t e1 G v1 v2 l i
    have h0S : (0 : ℝ) ∈ markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => t) :=
      Or.inl (Or.inr ⟨0, rfl⟩)
    have htS : t ∈ markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => t) :=
      Or.inr ⟨0, rfl⟩
    have Wt := W t v1 v2 i
    have W0 := W 0 w0 wd0 i
    have len : ∀ u, (walk (γ ^ 2) η u i).start = pt (η.η u) → (walk (γ ^ 2) η u i).finish = pole →
        IsCommonLength γ (h x) (walk (γ ^ 2) η u i) (wallLen γ (h x) (walk (γ ^ 2) η u i)) →
        ∃ e : ℝ ≃o ℝ, Timed (walk (γ ^ 2) η u i) (moveMap m 0) e ∧
          wallLen γ (MoT.chg γ ⊤ (fun z => (m : ℂ)⁻¹ * z) (h x)) ((walk (γ ^ 2) η u i).map (moveMap m 0)) =
            (wallLen γ (h x) (walk (γ ^ 2) η u i)).map e := by
      intro u hs hf hL
      obtain ⟨e, H1, -, H3⟩ := wallLen_move (γ := γ) (g := MoT.chg γ ⊤ (fun z => (m : ℂ)⁻¹ * z) (h x))
        (g' := h x) (A' := walk (γ ^ 2) η u i) (b := (m : ℂ)) (v := 0) hmc (chg_undo γ hm (h x)).symm
        (Φ := moveMap m 0) (moveMap_pt hm 0) (moveMap_pole hm 0) (by rw [hs]; exact OnePoint.coe_ne_infty _) hf hL
      exact ⟨e, H1, H3⟩
    obtain ⟨et, Ht, lt⟩ := len t (l i).1.1.1 (l i).1.1.2.1 (l i).1.2.1.1
    obtain ⟨e0, H0, l0⟩ := len 0 (la0 i).1.1.1 (la0 i).1.1.2.1 (la0 i).1.2.1.1
    have c1 : coord i (Z t) = increment γ (h x) η i 0 t := e1 i
    rw [c1]
    unfold increment
    rw [Wt, W0]
    refine (netLen_move Ht H0 lt l0 fun hne => ?_).symm
    have ht0 : t ≠ 0 := fun h => hne (by rw [h])
    exact G.merge t htS 0 h0S ht0 i
  have hnew : IsPair γ (MoT.chg γ ⊤ (fun z => (m : ℂ)⁻¹ * z) (h x)) (dilate (m : ℂ) η) Z := ⟨hZp.1, hcont⟩
  exact isPair_unique (Classical.epsilon_spec (p := IsPair γ _ _) ⟨Z, hnew⟩) hnew

/-! ### A measurable version of a continuous process -/

theorem exists_measurable_version {Y : Type} [MeasurableSpace Y] {Q : Measure Y} {f : ℝ → Y → ℝ × ℝ}
    (hf : ∀ t, AEMeasurable (f t) Q) (hc : ∀ᵐ y ∂Q, Continuous fun t => f t y) :
    ∃ g : Y → ℝ → ℝ × ℝ, Measurable g ∧ ∀ᵐ y ∂Q, g y = fun t => f t y := by
  set q : ℕ → ℤ → ℝ := fun n k => (k : ℝ) / 2 ^ n with hq
  set M : ℕ → ℤ → Y → ℝ × ℝ := fun n k => (hf (q n k)).mk _ with hM
  refine ⟨fun y t => limUnder atTop fun n => M n ⌊t * 2 ^ n⌋ y, ?_, ?_⟩
  · refine measurable_pi_iff.2 fun t => ?_
    exact (StronglyMeasurable.limUnder fun n => (hf (q n ⌊t * 2 ^ n⌋)).measurable_mk.stronglyMeasurable).measurable
  · have hae : ∀ᵐ y ∂Q, ∀ p : ℕ × ℤ, f (q p.1 p.2) y = M p.1 p.2 y :=
      ae_all_iff.2 fun p => (hf (q p.1 p.2)).ae_eq_mk
    filter_upwards [hae, hc] with y hy hcy
    funext t
    refine Tendsto.limUnder_eq ?_
    have hlim : Tendsto (fun n => q n ⌊t * 2 ^ n⌋) atTop (𝓝 t) := by
      have h2 : ∀ n : ℕ, (0 : ℝ) < 2 ^ n := fun n => by positivity
      have h0 : Tendsto (fun n : ℕ => t - (1 / 2 : ℝ) ^ n) atTop (𝓝 t) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun n => ?_) (fun n => ?_)
      · show t - (1 / 2 : ℝ) ^ n ≤ (⌊t * 2 ^ n⌋ : ℝ) / 2 ^ n
        have h1 := Int.sub_one_lt_floor (t * 2 ^ n)
        rw [le_div_iff₀ (h2 n), sub_mul, div_pow, one_pow, one_div_mul_cancel (h2 n).ne']
        exact h1.le
      · show (⌊t * 2 ^ n⌋ : ℝ) / 2 ^ n ≤ t
        rw [div_le_iff₀ (h2 n)]
        exact Int.floor_le _
    exact ((hcy.tendsto t).comp hlim).congr fun n => hy (n, ⌊t * 2 ^ n⌋)

/-! ### The statement -/

theorem item1_11_scale (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (a : Ω → ℝ) (ha : Measurable a) (hi : IndepFun a (fun x => (h x, ξ x)) P)
    (h1 : P (a ⁻¹' {1}) = 1 / 2) (h2 : P (a ⁻¹' {2}) = 1 / 2) :
    let p := fun x => similar γ (a x) (h x, quantumCurve γ (h x) (ξ x))
    (∀ᵐ x ∂P, lengthPair γ (p x).1 (p x).2 = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) ∧
      ¬∃ G : (ℝ → ℝ × ℝ) → Contour, Measurable G ∧
        ∀ᵐ x ∂P, ∃ θ : ℝ, (p x).2 = rotate θ (G (lengthPair γ (p x).1 (p x).2)) := by
  intro p
  have := hC.prob
  -- the factor is `1` or `2`
  have h12 : ∀ᵐ x ∂P, a x = 1 ∨ a x = 2 := by
    have hm1 : MeasurableSet (a ⁻¹' {1}) := ha (measurableSet_singleton _)
    have hm2 : MeasurableSet (a ⁻¹' {2}) := ha (measurableSet_singleton _)
    have hd : Disjoint (a ⁻¹' {1}) (a ⁻¹' {2}) :=
      Disjoint.preimage _ (disjoint_singleton.2 (by norm_num))
    have hu : P (a ⁻¹' {1} ∪ a ⁻¹' {2}) = 1 := by
      rw [measure_union hd hm2, h1, h2, ENNReal.add_halves]
    have := (prob_compl_eq_zero_iff (hm1.union hm2)).2 hu
    exact mem_ae_iff.2 this
  have pair : ∀ᵐ x ∂P, lengthPair γ (p x).1 (p x).2 = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) := by
    filter_upwards [h12, pair_dilate hγ hC one_pos, pair_dilate hγ hC two_pos] with x hx e1 e2
    rcases hx with hx | hx
    · show lengthPair γ (MoT.chg γ ⊤ (fun z => ((a x : ℝ) : ℂ)⁻¹ * z) (h x))
        (dilate ((a x : ℝ) : ℂ) (quantumCurve γ (h x) (ξ x))) = _
      rw [hx]
      exact e1
    · show lengthPair γ (MoT.chg γ ⊤ (fun z => ((a x : ℝ) : ℂ)⁻¹ * z) (h x))
        (dilate ((a x : ℝ) : ℂ) (quantumCurve γ (h x) (ξ x))) = _
      rw [hx]
      exact e2
  refine ⟨pair, ?_⟩
  rintro ⟨G, hG, hrep⟩
  -- the coupling on the product of the two laws
  have : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) := by
    rw [← hC.field.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.field.1).2 inferInstance
  have := prob_curveLaw hC
  set Q := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hQ
  have hC0 : Coupled γ Q Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · rw [hQ, Measure.map_fst_prod, measure_univ, one_smul]
    · rw [hQ, Measure.map_snd_prod, measure_univ, one_smul]
  set Y : Ω → PlaneField × Contour := fun x => (h x, ξ x) with hY
  have hYm : AEMeasurable Y P := hC.field.1.prodMk hC.curve.1
  have hYQ : P.map Y = Q := by
    rw [hY, (indepFun_iff_map_prod_eq_prod_map_map hC.field.1 hC.curve.1).1 hC.indep, hC.field.2, hC.curve.2]
  have back : ∀ R : PlaneField × Contour → Prop, (∀ᵐ y ∂Q, R y) → ∀ᵐ x ∂P, R (Y x) := fun R hR => by
    rw [← hYQ] at hR
    exact ae_of_ae_map hYm hR
  -- measurable versions of the pair and of the curve
  obtain ⟨_, _, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  obtain ⟨hB, -, -, -⟩ := H Q Prod.fst Prod.snd hC0
  obtain ⟨Z', hZ'm, hZ'⟩ := exists_measurable_version hB.meas hB.cont
  have hηm : AEMeasurable (fun y : PlaneField × Contour => quantumCurve γ y.1 y.2) Q :=
    measurable_snd.comp_aemeasurable (MoT.Pf.S17_N17_6.n17_6_pair γ hγ Q Prod.fst Prod.snd hC0 0).1
  set c := hηm.mk _ with hc
  have hcm : Measurable c := hηm.measurable_mk
  set E : Set (PlaneField × Contour) := {y | ∀ q : ℚ, ‖(G (Z' y)).η q‖ = ‖(c y).η q‖} with hE
  have hEm : MeasurableSet E := by
    rw [hE, ofPred_forall]
    exact MeasurableSet.iInter fun q => measurableSet_eq_fun
      ((MoT.Pf.S19_N19_3.meas_eval q).comp (hG.comp hZ'm)).norm ((MoT.Pf.S19_N19_3.meas_eval q).comp hcm).norm
  have rep : ∀ᵐ x ∂P, ∀ q : ℚ,
      ‖(G (Z' (Y x))).η q‖ = a x * ‖(c (Y x)).η q‖ := by
    filter_upwards [h12, pair, hrep, back _ hZ', back _ hηm.ae_eq_mk] with x hx e hr eZ ec q
    obtain ⟨θ, hθ⟩ := hr
    have hZx : Z' (Y x) = lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) := eZ
    have hcx : c (Y x) = quantumCurve γ (h x) (ξ x) := ec.symm
    rw [hZx, hcx, ← e]
    have hq := congrArg (fun d : Contour => ‖d.η q‖) hθ
    change ‖((a x : ℝ) : ℂ) * (quantumCurve γ (h x) (ξ x)).η q‖ =
      ‖cis θ * (G (lengthPair γ (p x).1 (p x).2)).η q‖ at hq
    have ha0 : 0 ≤ a x := by rcases hx with hx | hx <;> rw [hx] <;> norm_num
    have hcis : ‖cis θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha0, hcis, one_mul] at hq
    exact hq.symm
  -- by independence the event of factor `1` is seen by every value of field and curve
  have hbad : P (a ⁻¹' {1} ∩ Y ⁻¹' Eᶜ) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (ae_iff.1 rep)
    intro hall
    refine hx.2 fun q => ?_
    have := hall q
    rwa [show a x = 1 from hx.1, one_mul] at this
  have hE0 : P (Y ⁻¹' Eᶜ) = 0 := by
    have := IndepFun.measure_inter_preimage_eq_mul hi {1} Eᶜ (measurableSet_singleton 1) hEm.compl
    rw [hbad, h1] at this
    rcases mul_eq_zero.1 this.symm with h0 | h0
    · exact absurd h0 (by norm_num)
    · exact h0
  have inE : ∀ᵐ x ∂P, Y x ∈ E := by
    refine ae_iff.2 (measure_mono_null (fun x hx => ?_) hE0)
    exact hx
  -- the factor `2`
  have h2ne : P (a ⁻¹' {2}) ≠ 0 := by
    rw [h2]
    norm_num
  have all := rep.and (inE.and ((back _ hηm.ae_eq_mk).and
    (MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC)))
  obtain ⟨x, hx2, hr, hxE, ec, hq⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae h2ne (ae_restrict_of_ae all)
  have hcx : c (Y x) = quantumCurve γ (h x) (ξ x) := ec.symm
  have hzero : ∀ q : ℚ, (quantumCurve γ (h x) (ξ x)).η q = 0 := fun q => by
    have e2 := hr q
    have e1 := hxE q
    rw [show a x = 2 from hx2] at e2
    rw [e1, hcx] at e2
    have : ‖(quantumCurve γ (h x) (ξ x)).η q‖ = 0 := by linarith
    exact norm_eq_zero.1 this
  have hcont : Continuous (quantumCurve γ (h x) (ξ x)).η := hq.2.1.1
  have hall : (quantumCurve γ (h x) (ξ x)).η = fun _ => 0 :=
    Continuous.ext_on Rat.denseRange_cast hcont continuous_const (by
      rintro _ ⟨q, rfl⟩
      exact hzero q)
  obtain ⟨t, ht⟩ := hq.2.2.1 1
  rw [hall] at ht
  exact zero_ne_one ht

end MoT.Pf.SfcItem11s
