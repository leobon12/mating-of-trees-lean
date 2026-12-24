import MoT.Pf.S18_N5Rc
import IGBlueprint.Lib.N27_4GateReady

/-!
# 18.N18.5: the reference statement from claim R

`GateNullChart γ` from `LineLengthNull γ`. Three clauses of Section 3 are named premises: the cone field is a marked GFF, the
class `LocGFF` is stable under conformal charts, and the length on a flat edge is measurable.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.Pf.S18_N5

/-- A set which is null for a vague limit on a larger set has no length on an open part of it. -/
lemma qLenOn_null_of_limit {γ : ℝ} {h : HField} {J J' S : Set ℝ} (hJ : IsOpen J) (hsub : J ⊆ J') {ν : Measure ℝ}
    (hν : QuantumZipper.IsVagueLimitOnR J' (lenSeq γ h) ν) (h0 : ν S = 0) : qLenOn γ J h S = 0 := by
  have hr : QuantumZipper.IsVagueLimitOnR J (lenSeq γ h) (ν.restrict J) := by
    refine ⟨?_, fun K hK hKJ => ?_, fun f hf hc hs => ?_⟩
    · rw [Measure.restrict_apply' hJ.measurableSet, compl_inter_self, measure_empty]
    · exact (Measure.restrict_apply_le _ _).trans_lt (hν.2.1 K hK (hKJ.trans hsub))
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
        image_eq_zero_of_notMem_tsupport fun hx' => hx (hs hx')]
      exact hν.2.2 f hf hc (hs.trans hsub)
  have H' : ∃ ν, QuantumZipper.IsVagueLimitOnR J (lenSeq γ h) ν := ⟨_, hr⟩
  have e : qLenOn γ J h = ν.restrict J := by
    rw [show qLenOn γ J h = H'.choose from dite_eq_left H']
    exact QuantumZipper.CoordChange.isVagueLimitOnR_unique hJ H'.choose_spec hr
  rw [e]
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans h0.le) bot_le

/-- The position of a simple line which stays finite is continuous and injective before time one. -/
lemma line_pos {c : Curve} (hs : c.Simple) (hf : ∀ t ∈ Ico (0 : ℝ) 1, c.run t ≠ pole) :
    ContinuousOn (value ∘ c.run) (Ico 0 1) ∧ InjOn (value ∘ c.run) (Ico 0 1) := by
  refine ⟨fun t ht => ((MoT.Pf.S18_N7.continuousAt_value (hf t ht)).comp
    (IGBlueprint.Lib.N17_2Window.continuous_run c).continuousAt).continuousWithinAt, fun s hs' t ht e => ?_⟩
  refine hs (Ico_subset_Icc_self hs') (Ico_subset_Icc_self ht) ?_
  obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 (hf s hs')
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hf t ht)
  simp only [Function.comp_apply, ← hz, ← hw] at e ⊢
  exact congrArg _ (show z = w from e)

/-- **18.N18.5, the change of `ψ` and `F`**: claim R gives the reference statement. -/
theorem gateNullChart_of_lineLengthNull {γ : ℝ} (hγ : γ ∈ Ioo (0 : ℝ) 2)
    (h3f : ∀ W : ℝ, 0 < W → MarkedGFF ![0] (coneField γ W))
    (h3c : ∀ (U V : Window) (μ : Measure (Fld U)) (ψ : ℂ → ℂ), Conf ψ V U → LocGFF U μ →
      LocGFF V (μ.map (chg γ V ψ)))
    (h3m : ∀ (U : Window) (J : Set ℝ), FlatEdge U J → Measurable (edgeLen γ J : Fld U → Measure ℝ))
    (hR : LineLengthNull γ) : GateNullChart γ := by
  intro e g hg
  have hγ0 : 0 < γ := hγ.1
  have hγ4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hk : flowing (γ ^ 2) := ⟨pow_pos hγ0 2, hγ4⟩
  have hv := hg.1
  obtain ⟨T, f, hae, hnull⟩ := hR e g hg
  have h1 := IGBlueprint.Lib.N27_4.ae_steps_line_simple (g := g) (x := g.x) (θ := g.α) hk hv.1 hv.2.2.1
  have h2 := IGBlueprint.Lib.N27_4.ae_steps_line_simple (g := g) (x := g.y) (θ := g.β) hk hv.1 hv.2.2.2
  have h3 : ∀ᵐ H ∂g.steps.law, ∀ (n : ℕ) (a b : ℚ) (k : ℕ) (ρ : ℚ), 0 < (b : ℝ) → 0 < (ρ : ℝ) →
      T H n ∈ Ioo (0 : ℝ) 1 → MapsTo (g.first (γ ^ 2) H).pos (Ioc 0 (T H n)) IGBlueprint.H →
      MapsTo (f H n ∘ diskChart a b) IGBlueprint.H (Metric.ball (denseSeq ℂ k) ρ) →
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → Fld (ballW (denseSeq ℂ k) ρ)),
        GFF P Z (fun _ => 0) → ∀ᵐ ω ∂P, qLenOn γ (Ioo (-1) 1) (chg γ hWin (f H n ∘ diskChart a b) (Z ω))
          {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H),
            s < T H n ∧ f H n (diskChart a b y) = (g.first (γ ^ 2) H).pos s} = 0 := by
    simp only [ae_all_iff]
    intro n a b k ρ hb hρ
    have hcont : ContinuousOn (diskChart a b) (IGBlueprint.H ∪ (fun x : ℝ => (x : ℂ)) '' Ioo (-1) 1) :=
      fun w hw => (continuousAt_diskChart (a : ℝ) (b := b) hw).continuousWithinAt
    filter_upwards [hnull n (diskChart a b) (differentiableOn_diskChart (a : ℝ)) (injOn_diskChart (a : ℝ) hb)
      (mapsTo_diskChart (a : ℝ) hb) hcont (fun y hy => diskChart_real (a : ℝ) hy) (denseSeq ℂ k) ρ hρ]
      with H hH
    exact hH
  filter_upwards [hae, h1, h2, h3] with H hH hA hB hN
  intro V ψ hψ F J u hFd hFi hFc hJ hJo huc hui huI hF hnc J₀ hJ₀ hJJ₀
  set Γ : ℝ → ℂ := (g.first (γ ^ 2) H).pos with hΓ
  set Γ₂ : ℝ → ℂ := (g.second (γ ^ 2) H).pos with hΓ₂
  have hΓci : ContinuousOn Γ (Ico 0 1) ∧ InjOn Γ (Ico 0 1) := line_pos hA.1 hA.2.2.2
  have hΓci₂ : ContinuousOn Γ₂ (Ico 0 1) ∧ InjOn Γ₂ (Ico 0 1) := line_pos hB.1 hB.2.2.2
  -- the chart off the mark of the cone
  set V' : Window := ⟨points V ∩ ψ ⁻¹' {0}ᶜ,
    hψ.diff.continuousOn.isOpen_inter_preimage V.isOpen isOpen_compl_singleton⟩ with hV'
  have hV'V : points V' ⊆ points V := inter_subset_left
  have hψ' : Conf ψ V' ⊤ := ⟨hψ.diff.mono hV'V, hψ.inj.mono hV'V, fun _ _ => trivial⟩
  have hoff : points (offMarks ![(0 : ℂ)]) = {0}ᶜ := by
    have e0 : range (![0] : Fin 1 → ℂ) = {0} := by
      simp [Matrix.range_cons, Matrix.range_empty]
    show interior (range (![0] : Fin 1 → ℂ))ᶜ = {0}ᶜ
    rw [e0, isOpen_compl_singleton.interior_eq]
  have hmap : MapsTo ψ (points V') (points (offMarks ![(0 : ℂ)])) := fun z hz => by
    rw [hoff]
    exact hz.2
  have hψo : Conf ψ V' (offMarks ![(0 : ℂ)]) := ⟨hψ'.diff, hψ'.inj, hmap⟩
  have hloc : LocGFF V' ((coneField γ (4 - γ ^ 2)).map (chg γ V' ψ)) := by
    have h5 := h3c _ _ _ _ hψo (h3f (4 - γ ^ 2) (by linarith)).1
    rw [Measure.map_map (measurable_chg γ hψo) (IGBlueprint.Lib.N25_2.measurable_restrictField le_top)] at h5
    have e1 : chg γ V' ψ ∘ (restrictField (offMarks ![(0 : ℂ)]) : PlaneField → _) = chg γ V' ψ := by
      funext h
      exact IGBlueprint.Lib.N27_3.pullAdd_restrict_any hmap le_top hψo.diff hψo.inj (hψo.corr_cont γ) h
    rwa [e1] at h5
  obtain ⟨zc, rr, hcl, hcov, hdom⟩ := hloc
  -- the countably many events
  have hnullAll : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), ∀ (n : ℕ) (a b : ℚ) (k : ℕ) (ρ ρ₀ : ℚ) (i : ℕ),
      0 < (b : ℝ) → 0 < (ρ : ℝ) → (ρ₀ : ℝ) < ρ → T H n ∈ Ioo (0 : ℝ) 1 → MapsTo Γ (Ioc 0 (T H n)) (points hWin) →
      SlitChart (g.first (γ ^ 2) H) (T H n) (f H n) →
      MapsTo (f H n ∘ diskChart a b) (points hWin) (Metric.closedBall (denseSeq ℂ k) ρ₀) →
      Metric.closedBall (denseSeq ℂ k) ρ ⊆ Metric.ball (zc i) (rr i) →
      qLenOn γ seg (chg γ hWin (fun w => ψ (f H n (diskChart a b w))) h)
        {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H),
          s < T H n ∧ f H n (diskChart a b y) = Γ s} = 0 := by
    simp only [ae_all_iff]
    intro n a b k ρ ρ₀ i hb hρ hρ₀ hT hpast hS hm hcB
    set φ : ℂ → ℂ := f H n ∘ diskChart a b with hφ
    have hcm := mapsTo_diskChart (a : ℝ) hb
    have hφd : DifferentiableOn ℂ φ (points hWin) := hS.diff.comp (differentiableOn_diskChart (a : ℝ)) hcm
    have hφi : InjOn φ (points hWin) := hS.inj.comp (injOn_diskChart (a : ℝ) hb) hcm
    have hφc : ContinuousOn φ (points hWin ∪ onLine seg) := by
      refine hS.cont.comp (fun w hw => (continuousAt_diskChart (a : ℝ) (b := b) hw).continuousWithinAt) ?_
      rintro w (hw | ⟨t, ht, rfl⟩)
      · have h9 : 0 < (diskChart a b w).im := hcm hw
        exact h9.le
      · exact (diskChart_real (a : ℝ) (b := b) ht).ge
    -- the test set is Borel
    set P : Set ℝ := {s | s ∈ Ioo (0 : ℝ) 1 ∧ s < T H n ∧ MapsTo Γ (Ioc 0 s) IGBlueprint.H} with hP
    set Q₂ : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ MapsTo Γ₂ (Ioc 0 t) IGBlueprint.H} with hQ₂
    have hPo : P.OrdConnected := ⟨fun s hs t ht r hr =>
      ⟨⟨hs.1.1.trans_le hr.1, hr.2.trans_lt ht.1.2⟩, hr.2.trans_lt ht.2.1,
        ht.2.2.mono_left (Ioc_subset_Ioc_right hr.2)⟩⟩
    have hQo : Q₂.OrdConnected := ⟨fun s hs t ht r hr =>
      ⟨⟨hs.1.1.trans_le hr.1, hr.2.trans_lt ht.1.2⟩, ht.2.mono_left (Ioc_subset_Ioc_right hr.2)⟩⟩
    have hPI : P ⊆ Ico (0 : ℝ) 1 := fun s hs => Ioo_subset_Ico_self hs.1
    have hQI : Q₂ ⊆ Ico (0 : ℝ) 1 := fun s hs => Ioo_subset_Ico_self hs.1
    have hSm : MeasurableSet (Γ '' P ∩ Γ₂ '' Q₂) :=
      (hPo.measurableSet.image_of_continuousOn_injOn (hΓci.1.mono hPI) (hΓci.2.mono hPI)).inter
        (hQo.measurableSet.image_of_continuousOn_injOn (hΓci₂.1.mono hQI) (hΓci₂.2.mono hQI))
    have hC : MeasurableSet {y | y ∈ Ioo (-1 : ℝ) 1 ∧
        ∃ s ∈ gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H), s < T H n ∧ f H n (diskChart a b y) = Γ s} := by
      have hfy : ContinuousOn (fun y : ℝ => φ y) seg :=
        hφc.comp Complex.continuous_ofReal.continuousOn fun y hy => Or.inr ⟨y, hy, rfl⟩
      have hw : Measurable (seg.piecewise (fun y : ℝ => φ y) fun _ => 0) :=
        hfy.measurable_piecewise continuousOn_const measurableSet_Ioo
      convert (measurableSet_Ioo : MeasurableSet seg).inter (hw hSm) using 1
      ext y
      refine and_congr_right fun hy => ?_
      rw [mem_preimage, piecewise_eq_of_mem _ _ _ (show y ∈ seg from hy)]
      constructor
      · rintro ⟨s, ⟨hs, hsp, t, ht, htp, est⟩, hsT, e1⟩
        exact ⟨⟨s, ⟨hs, hsT, hsp⟩, e1.symm⟩, ⟨t, ⟨ht, htp⟩, est.symm.trans e1.symm⟩⟩
      · rintro ⟨⟨s, ⟨hs, hsT, hsp⟩, e1⟩, ⟨t, ⟨ht, htp⟩, e2⟩⟩
        exact ⟨s, ⟨hs, hsp, t, ht, htp, e1.trans e2.symm⟩, hsT, e1.symm⟩
    have hBV : Metric.ball (zc i) (rr i) ⊆ points V' := Metric.ball_subset_closedBall.trans (hcl i)
    refine null_transfer hγ0 h3m hψ' hBV (hdom i) hφd hφi hφc hρ₀ (fun w hw => hm hw) hcB hC ?_
    intro Ω _ P' Z hZ
    exact hN n a b k ρ hb hρ hT hpast (fun w hw => Metric.closedBall_subset_ball hρ₀ (hm hw)) Ω P' Z hZ
  filter_upwards [hnullAll] with h hh
  intro hER
  set X : HField := chg γ hWin F h with hX
  have hreg : ∀ Y : HField, Y + regular hWin (fun _ => (0 : ℝ)) = Y := fun Y => by
    have e0 : regular hWin (fun _ => (0 : ℝ)) = 0 := by
      refine IGBlueprint.Lib.N25_2.fld_ext fun φ => ?_
      rw [IGBlueprint.Lib.N25_2.regular_apply ((continuous_const).locallyIntegrable.locallyIntegrableOn _)]
      simp
    rw [e0, add_zero]
  have hER₀ := hER (fun _ => 0) continuousOn_const hWin id J₀ id
    ⟨⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩, flatEdge_hWin hJ₀, fun x hx =>
      ⟨hx, tendsto_id.mono_left nhdsWithin_le_nhds⟩⟩
  rw [hreg, chg_id] at hER₀
  obtain ⟨hlim, hdiff, -⟩ := hER₀
  have hlim' : QuantumZipper.IsVagueLimitOnR J₀ (lenSeq γ X) (edgeLen γ J₀ X) := by
    rwa [edgeSeq_half] at hlim
  refine qLenOn_null_of_limit hJ hJJ₀ hlim' ?_
  set S : Set ℝ := J ∩ u ⁻¹' gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H) with hS
  have h0 : edgeLen γ J₀ X (S ∩ {x | F x = 0}) = 0 := by
    have hsub : (S ∩ {x | F x = 0}).Subsingleton := by
      rintro x ⟨⟨hx, hxv⟩, hx0⟩ x' ⟨⟨hx', hxv'⟩, hx0'⟩
      have e1 : ψ (Γ (u x)) = ψ (Γ (u x')) := by
        rw [← (hF x hx).2, ← (hF x' hx').2]
        exact hx0.trans hx0'.symm
      have e2 := hψ.inj (hF x hx).1 (hF x' hx').1 e1
      exact hui hx hx' (hΓci.2 (Ioo_subset_Ico_self (huI hx)) (Ioo_subset_Ico_self (huI hx')) e2)
    rcases hsub.eq_empty_or_singleton with h | ⟨x, h⟩
    · rw [h, measure_empty]
    · rw [h]
      exact hdiff.1 x
  have h1' : edgeLen γ J₀ X (S \ {x | F x = 0}) = 0 := by
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨⟨hxJ, hxv⟩, hx0⟩ := hx
    obtain ⟨hs, hsp, -⟩ := hxv
    have hsV : Γ (u x) ∈ points V' := by
      refine ⟨(hF x hxJ).1, ?_⟩
      show ψ (Γ (u x)) ∈ ({0} : Set ℂ)ᶜ
      rw [← (hF x hxJ).2]
      exact hx0
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hsV)
    obtain ⟨n, hsn, hn1, hpast⟩ := hH.2 (u x) hs hsp
    have hT : T H n ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hsn, hn1⟩
    have hSl := hH.1 n hT hpast
    -- a rational disk about the point
    rw [Metric.mem_ball] at hi
    set d := rr i - dist (Γ (u x)) (zc i) with hd
    have hd0 : 0 < d := sub_pos.2 hi
    obtain ⟨k, hk'⟩ := (denseRange_denseSeq ℂ).exists_dist_lt (Γ (u x)) (show 0 < d / 8 by positivity)
    obtain ⟨ρ₀, hρ1, hρ2⟩ := exists_rat_btwn (show d / 8 < d / 4 by linarith)
    obtain ⟨ρ, hρ3, hρ4⟩ := exists_rat_btwn (show d / 4 < d / 2 by linarith)
    have hρ0 : (0 : ℝ) < ρ := by linarith
    have hρρ : (ρ₀ : ℝ) < ρ := hρ2.trans hρ3
    have hcB : Metric.closedBall (denseSeq ℂ k) ρ ⊆ Metric.ball (zc i) (rr i) := by
      intro w hw
      rw [Metric.mem_closedBall] at hw
      rw [Metric.mem_ball]
      have t1 := dist_triangle w (denseSeq ℂ k) (zc i)
      have t2 := dist_triangle (denseSeq ℂ k) (Γ (u x)) (zc i)
      rw [dist_comm (denseSeq ℂ k) (Γ (u x))] at t2
      linarith
    have hOV : Metric.ball (denseSeq ℂ k) ρ₀ ⊆ points V := by
      refine fun w hw => hV'V (hcl i (Metric.ball_subset_closedBall (hcB ?_)))
      exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hρρ.le hw)
    have hxO : Γ (u x) ∈ Metric.ball (denseSeq ℂ k) ρ₀ := hk'.trans hρ1
    obtain ⟨N, gb, a, b, hb, hNd, hNi, hNm, hNg, hNe, hNx⟩ := local_chart (Γ := Γ) hΓci.1 hΓci.2 hT hpast
      hSl.diff hSl.inj hSl.image hSl.cont hSl.top hSl.fib hψ.diff hψ.inj hFd hFi hFc hJ huc hui huI hF hxJ hsn
      (hnc x hxJ) Metric.isOpen_ball hxO hOV
    set C : Set ℝ := {y | y ∈ Ioo (-1 : ℝ) 1 ∧ ∃ s ∈ gateVisits (g.first (γ ^ 2) H) (g.second (γ ^ 2) H),
      s < T H n ∧ f H n (diskChart a b y) = Γ s} with hC
    have hC0 : qLenOn γ seg (chg γ hWin (fun w => ψ (f H n (diskChart a b w))) h) C = 0 :=
      hh n a b k ρ ρ₀ i hb hρ0 hρρ hT hpast hSl
        (fun w hw => Metric.ball_subset_closedBall (hNe w hw).1) hcB
    have hFconf : Conf F hWin ⊤ := ⟨hFd, hFi, fun _ _ => trivial⟩
    have hNconf : Conf N hWin hWin := ⟨hNd, hNi, hNm⟩
    have hcomp : chg γ hWin N X = chg γ hWin (fun w => ψ (f H n (diskChart a b w))) h := by
      rw [hX, chg_comp γ hFconf hNconf]
      have heq : EqOn (F ∘ N) (fun w => ψ (f H n (diskChart a b w))) (points hWin) := fun w hw => (hNe w hw).2
      refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
      unfold corr
      rw [(heq.eventuallyEq_of_mem (hWin.isOpen.mem_nhds hz)).deriv_eq]
    have hER₁ := hER (fun _ => 0) continuousOn_const hWin N seg gb
      ⟨hNconf, flatEdge_hWin isOpen_Ioo, fun y hy => ⟨hJJ₀ (hNg y hy).1, (hNg y hy).2⟩⟩
    rw [hreg] at hER₁
    have hCm : C ⊆ seg := fun y hy => hy.1
    have hCmeas : MeasurableSet C := by
      have hfy : ContinuousOn (fun y : ℝ => f H n (diskChart a b y)) seg := by
        refine hSl.cont.comp (fun y hy => ?_) fun y hy => (diskChart_real (a : ℝ) (b := b) hy).ge
        exact ((continuousAt_diskChart (a : ℝ) (b := b) (w := y) (Or.inr ⟨y, hy, rfl⟩)).comp
          Complex.continuous_ofReal.continuousAt).continuousWithinAt
      set P : Set ℝ := {s | s ∈ Ioo (0 : ℝ) 1 ∧ s < T H n ∧ MapsTo Γ (Ioc 0 s) IGBlueprint.H} with hP
      set Q₂ : Set ℝ := {t | t ∈ Ioo (0 : ℝ) 1 ∧ MapsTo Γ₂ (Ioc 0 t) IGBlueprint.H} with hQ₂
      have hPo : P.OrdConnected := ⟨fun s hs t ht r hr =>
        ⟨⟨hs.1.1.trans_le hr.1, hr.2.trans_lt ht.1.2⟩, hr.2.trans_lt ht.2.1,
          ht.2.2.mono_left (Ioc_subset_Ioc_right hr.2)⟩⟩
      have hQo : Q₂.OrdConnected := ⟨fun s hs t ht r hr =>
        ⟨⟨hs.1.1.trans_le hr.1, hr.2.trans_lt ht.1.2⟩, ht.2.mono_left (Ioc_subset_Ioc_right hr.2)⟩⟩
      have hPI : P ⊆ Ico (0 : ℝ) 1 := fun s hs => Ioo_subset_Ico_self hs.1
      have hQI : Q₂ ⊆ Ico (0 : ℝ) 1 := fun s hs => Ioo_subset_Ico_self hs.1
      have hSm : MeasurableSet (Γ '' P ∩ Γ₂ '' Q₂) :=
        (hPo.measurableSet.image_of_continuousOn_injOn (hΓci.1.mono hPI) (hΓci.2.mono hPI)).inter
          (hQo.measurableSet.image_of_continuousOn_injOn (hΓci₂.1.mono hQI) (hΓci₂.2.mono hQI))
      have hw : Measurable (seg.piecewise (fun y : ℝ => f H n (diskChart a b y)) fun _ => 0) :=
        hfy.measurable_piecewise continuousOn_const measurableSet_Ioo
      convert (measurableSet_Ioo : MeasurableSet seg).inter (hw hSm) using 1
      ext y
      refine and_congr_right fun hy => ?_
      rw [mem_preimage, piecewise_eq_of_mem _ _ _ (show y ∈ seg from hy)]
      constructor
      · rintro ⟨s, ⟨hs, hsp, t, ht, htp, est⟩, hsT, e1⟩
        exact ⟨⟨s, ⟨hs, hsT, hsp⟩, e1.symm⟩, ⟨t, ⟨ht, htp⟩, est.symm.trans e1.symm⟩⟩
      · rintro ⟨⟨s, ⟨hs, hsT, hsp⟩, e1⟩, ⟨t, ⟨ht, htp⟩, e2⟩⟩
        exact ⟨s, ⟨hs, hsp, t, ht, htp, e1.trans e2.symm⟩, hsT, e1.symm⟩
    have himg : edgeLen γ J₀ X (gb '' C) = 0 := by
      have h5 := hER₁.2.2 C hCm hCmeas
      rw [edgeLen_half, hcomp, hC0] at h5
      simpa using h5.symm
    have h6 : ∀ᶠ x' in 𝓝 x, u x' < T H n :=
      (huc.continuousAt (hJ.mem_nhds hxJ)).eventually_lt_const hsn
    refine ⟨(S \ {x | F x = 0}) ∩ {x' | (∃ y ∈ seg, gb y = x' ∧ f H n (diskChart a b y) = Γ (u x')) ∧
      u x' < T H n}, inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hNx.and h6)), ?_⟩
    refine measure_mono_null ?_ himg
    rintro x' ⟨⟨⟨-, hx'v⟩, -⟩, ⟨y, hy, hyx, hfy⟩, hx'T⟩
    exact ⟨y, ⟨hy, u x', hx'v, hx'T, hfy⟩, hyx⟩
  refine le_antisymm ?_ bot_le
  refine (measure_le_inter_add_sdiff (edgeLen γ J₀ X) S {x | F x = 0}).trans ?_
  rw [h0, h1', add_zero]

end MoT.Pf.S18_N5
