import MoT.Num.N23_cover_plain
import MoT.Num.N23_cover_chart
import MoT.Num.N23_cover_restart
import MoT.Num.N23_cover_fresh
import MoT.Pf.S19_N1e
import IGBlueprint.Lib.N21_2FinChart
import IGBlueprint.Lib.N68_4FinCnf

/-! # 23.6 (the rays), the core of the covering

`MoT.N23.Piece.cover_core`: for the ray of the whole plane from any point, almost surely the piece over every fresh interval
is covered at each of its interior times by a conformal image of a piece of a curve of `S`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Cover

open MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N34_3 MoT.Pf.S19_N1

/-- The chord itself is covered at every time of the stretch on which it follows a trace. -/
lemma pieceAt_chordStart {S : Set Curve} {C : Curve} (hC : C ∈ S) {η : ℝ≥0 → ℂ} {v : ℝ≥0} {τ : ℝ≥0 → ℝ}
    (hm : StrictMonoOn τ (Icc 0 v)) (hc : ContinuousOn τ (Icc 0 v)) (h0 : 0 ≤ τ 0) (h1 : τ v < 1)
    (hi : InjOn (point C) (Icc (τ 0) (τ v))) (hrun : ∀ t ∈ Icc 0 v, C.run (τ t) = pt (η t))
    {t : ℝ≥0} (ht0 : 0 < t) (htv : t < v) : PieceAt S C (τ t) := by
  have h00 : (0 : ℝ≥0) ∈ Icc 0 v := ⟨le_rfl, zero_le⟩
  have hvv : v ∈ Icc (0 : ℝ≥0) v := ⟨zero_le, le_rfl⟩
  have htt : t ∈ Icc (0 : ℝ≥0) v := ⟨zero_le, htv.le⟩
  have hl : τ 0 < τ t := hm h00 htt ht0
  have hr : τ t < τ v := hm htt hvv htv
  set a := (τ 0 + τ t) / 2 with ha
  set b := (τ t + τ v) / 2 with hb
  have hab : Icc a b ⊆ Icc (τ 0) (τ v) := Icc_subset_Icc (by linarith) (by linarith)
  refine ⟨C, a, b, OrderIso.refl ℝ, univ, id, hC, by linarith, by linarith, by linarith, by linarith,
    by simp only [OrderIso.refl_apply]; linarith, by simp only [OrderIso.refl_apply]; linarith, isOpen_univ,
    differentiableOn_id, injOn_id _, fun z _ => by simp, hi.mono hab, fun u hu => ⟨?_, mem_univ _⟩,
    fun r hr => ?_⟩
  · simp only [OrderIso.refl_apply] at hu
    obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ v) hc (hab hu)
    rw [← hsu]
    exact (hrun s hs).trans (congrArg pt (congrArg value (hrun s hs)).symm)
  · simp only [OrderIso.refl_apply, id_eq]
    obtain ⟨s, hs, hsu⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ v) hc (hab hr)
    rw [← hsu]
    exact (hrun s hs).trans (congrArg pt (congrArg value (hrun s hs)).symm)

/-- What is used of one sample of the ray. -/
structure GoodRay (G : Set Radial) (e : PlaneRay) : Prop where
  gen : e.generated
  restart : ∀ q : ℚ, e.X q ∈ Ioo 0 (2 * Real.pi) → e.inward q ∈ G
  collision : ∀ t : ℝ, (∀ N ∈ 𝓝 t, e.η t ∉ closure (e.η '' (Iic t \ N))) → e.X t ∈ Ioo 0 (2 * Real.pi)

/-- Near an interior time of a stretch of fresh times, the ray is a conformal image of a curve of `S`, which is covered
there. -/
lemma local_at {S : Set Curve} {B : ℝ≥0 → Set (ℝ≥0 → ℝ)} {G : Set Radial} {e : PlaneRay}
    (hplain : ∀ (v : ℝ≥0) (w : ℝ≥0 → ℝ) (η : ℝ≥0 → ℂ), Continuous w → w 0 = 0 → w ∈ B v → InteractingSLE.IsGeneratingTrace w v η →
      ∃ C ∈ S, ChordStart C η v)
    (hchart : ∀ r ∈ G, r.life = ⊤ → ∀ t₀ d : ℝ, 0 < t₀ → 0 < d →
      (∀ t : ℝ≥0, (t : ℝ) ≤ t₀ + d → -(r.oneGap t) ∈ Ioo 0 (2 * Real.pi)) → ChartAt B r t₀)
    (he : GoodRay G e) {u v σ : ℝ}
    (hfr : ∀ t ∈ Icc u v, ∀ N ∈ 𝓝 t, e.η t ∉ closure (e.η '' (Iic t \ N))) (hσ : σ ∈ Ioo u v) :
    ∃ (d : ℝ) (C : Curve) (W : Set ℂ) (F : ℂ → ℂ) (g : ℝ → ℝ), 0 < d ∧ IsOpen W ∧ DifferentiableOn ℂ F W ∧
      InjOn F W ∧ (∀ z ∈ W, deriv F z ≠ 0) ∧ StrictMonoOn g (Icc (σ - d) (σ + d)) ∧
      ContinuousOn g (Icc (σ - d) (σ + d)) ∧
      (∀ x ∈ Icc (σ - d) (σ + d), ∃ z ∈ W, C.run (g x) = pt z ∧ e.η x = F z) ∧
      InjOn e.η (Icc (σ - d) (σ + d)) ∧ PieceAt S C (g σ) := by
  obtain ⟨q, huq, hqσ⟩ := exists_rat_btwn hσ.1
  set t₀ : ℝ := σ - q with ht₀
  have ht₀0 : 0 < t₀ := by rw [ht₀]; linarith
  set d₀ : ℝ := (v - σ) / 2 with hd₀
  have hd₀0 : 0 < d₀ := by rw [hd₀]; linarith [hσ.2]
  have hX : ∀ t ∈ Icc u v, e.X t ∈ Ioo 0 (2 * Real.pi) := fun t ht => he.collision t (hfr t ht)
  have hrG : e.inward q ∈ G := he.restart q (hX q ⟨huq.le, by linarith [hσ.2]⟩)
  have hgap : ∀ t : ℝ≥0, (t : ℝ) ≤ t₀ + d₀ → -((e.inward q).oneGap t) ∈ Ioo 0 (2 * Real.pi) := by
    intro t ht
    have hg : -((e.inward q).oneGap t) = e.X (q + t) := by
      simp [Radial.oneGap, PlaneRay.inward]
    rw [hg]
    have h0 : (0 : ℝ) ≤ t := t.2
    refine hX _ ⟨by linarith, ?_⟩
    rw [ht₀, hd₀] at ht
    linarith [hσ.2]
  obtain ⟨δ, w, V, η, c, U, F, hδ, hδt, hwc, hw0, hwB, hgen, hU, hFd, hFi, hFm, hcm, hcc, hwin⟩ :=
    hchart _ hrG rfl t₀ d₀ ht₀0 hd₀0 hgap
  obtain ⟨C, hCS, τ, hτm, hτc, hτ0, hτ1, hτi, hτr⟩ := hplain V w η hwc hw0 hwB hgen
  obtain ⟨hcd, hci, hcm'⟩ := IGBlueprint.Lib.N21_2Fin.chart_conf he.gen (q : ℝ)
  have hpts : points punctured = IGBlueprint.D \ {0} := by
    show interior (IGBlueprint.D \ {0}) = IGBlueprint.D \ {0}
    exact ((show IsOpen IGBlueprint.D from Metric.isOpen_ball).sdiff isClosed_singleton).interior_eq
  rw [hpts] at hcd hci
  set F' : ℂ → ℂ := localCoord (e.inv q) ∘ F with hF'
  have hF'd : DifferentiableOn ℂ F' U := hcd.comp hFd hFm
  have hF'i : InjOn F' U := hci.comp hFi hFm
  have hshift : ∀ x ∈ Icc (σ - δ) (σ + δ), x - q ∈ Icc (t₀ - δ) (t₀ + δ) := by
    intro x hx
    rw [ht₀]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcmem : ∀ x ∈ Icc (σ - δ) (σ + δ), c (x - q) ∈ Icc (0 : ℝ≥0) V := fun x hx =>
    ⟨zero_le, (hwin _ (hshift x hx)).2.1.le⟩
  have hsm : StrictMonoOn (fun x : ℝ => x - q) (Icc (σ - δ) (σ + δ)) := fun x _ y _ hxy => by
    show x - (q : ℝ) < y - q
    linarith
  have hsc : ContinuousOn (fun x : ℝ => x - q) (Icc (σ - δ) (σ + δ)) := (continuous_id.sub continuous_const).continuousOn
  set g : ℝ → ℝ := fun x => τ (c (x - q)) with hg
  have hgm : StrictMonoOn g (Icc (σ - δ) (σ + δ)) :=
    hτm.comp (hcm.comp hsm hshift) hcmem
  have hgc : ContinuousOn g (Icc (σ - δ) (σ + δ)) :=
    hτc.comp (hcc.comp hsc hshift) hcmem
  have heq : ∀ x ∈ Icc (σ - δ) (σ + δ), C.run (g x) = pt (η (c (x - q))) ∧ η (c (x - q)) ∈ U ∧
      e.η x = F' (η (c (x - q))) := by
    intro x hx
    obtain ⟨-, -, hmem, htip⟩ := hwin _ (hshift x hx)
    refine ⟨hτr _ (hcmem x hx), hmem, ?_⟩
    have hxq : 0 ≤ x - q := by
      have := (hshift x hx).1
      linarith
    have hsum : (q : ℝ) + ((x - q).toNNReal : ℝ) = x := by
      rw [Real.coe_toNNReal _ hxq]
      ring
    have hstep := ((he.gen x).2.2.2 q (by linarith)).2.2.2 (x - q).toNNReal hsum.le
    have h2 := hstep.2.1
    rw [hsum] at h2
    show e.η x = value (e.inv q (pt (F (η (c (x - q))))))
    rw [← htip]
    exact (congrArg value h2).symm
  have hsub : ∀ x ∈ Icc (σ - δ) (σ + δ), c (x - q) ∈ Ioo (0 : ℝ≥0) V := fun x hx =>
    ⟨(hwin _ (hshift x hx)).1, (hwin _ (hshift x hx)).2.1⟩
  have hσm : σ ∈ Icc (σ - δ) (σ + δ) := ⟨by linarith, by linarith⟩
  have hηi : InjOn e.η (Icc (σ - δ) (σ + δ)) := by
    intro x hx y hy hxy
    obtain ⟨hrx, hmx, hex⟩ := heq x hx
    obtain ⟨hry, hmy, hey⟩ := heq y hy
    have hz : η (c (x - q)) = η (c (y - q)) := hF'i hmx hmy (by rw [← hex, ← hey, hxy])
    have hmemτ : ∀ z ∈ Icc (σ - δ) (σ + δ), g z ∈ Icc (τ 0) (τ V) := fun z hz' =>
      ⟨hτm.monotoneOn ⟨le_rfl, zero_le⟩ (hcmem z hz') zero_le,
        hτm.monotoneOn (hcmem z hz') ⟨zero_le, le_rfl⟩ (hcmem z hz').2⟩
    have hpt : point C (g x) = point C (g y) := by
      show value (C.run (g x)) = value (C.run (g y))
      rw [hrx, hry, hz]
    exact hgm.injOn hx hy (hτi (hmemτ x hx) (hmemτ y hy) hpt)
  refine ⟨δ, C, U, F', g, hδ, hU, hF'd, hF'i,
    fun z hz => IGBlueprint.Lib.N68_4Fin.deriv_ne hU hF'd hF'i hz, hgm, hgc,
    fun x hx => ⟨_, (heq x hx).2.1, (heq x hx).1, (heq x hx).2.2⟩, hηi, ?_⟩
  exact pieceAt_chordStart hCS hτm hτc hτ0 hτ1 hτi hτr (hsub σ hσm).1 (hsub σ hσm).2

/-- The passage of one sampled ray from `z` is the ray of the plane, moved to `z`. -/
lemma passage_pos {L : Ray} {e : PlaneRay} (hw : WallRay L e) (z : ℂ) (k θ : ℝ) :
    (Passage.ray ⊤ z L k θ).I = univ ∧ ∀ σ, (Passage.ray ⊤ z L k θ).pos σ = e.η σ + z := by
  obtain ⟨i, hi⟩ := hw.turn
  have hU : around (⊤ : Window) z = ⊤ := if_pos rfl
  set b : Passage := Passage.logLine (around ⊤ z) L (Seed.flow k 0 0) θ 0 with hb
  have hI : b.I = univ := by
    show {t | Ray.live (around ⊤ z) L t} = univ
    rw [hU, hi]
    exact IGBlueprint.Lib.N29_1.live_set_sequence hw.log.toTipProps i
  have hpos : ∀ t, b.pos t = IGBlueprint.deck i (e.tipLog t) := by
    intro t
    show IGBlueprint.deck 0 (Ray.logPath (around ⊤ z) L t) = _
    rw [hU, hi, IGBlueprint.Lib.N29_1.logPath_sequence hw.log.toTipProps]
    simp [IGBlueprint.deck]
  obtain ⟨-, hexp⟩ := line_of (a := b) hw i hpos
  refine ⟨hI, fun σ => ?_⟩
  show Complex.exp (b.pos σ) + z = e.η σ + z
  rw [hexp]

end MoT.N23.Cover

namespace MoT.N23.Piece

open MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N34_3 MoT.Pf.S19_N1 MoT.N23.Cover

/-- **The core of the covering**: every piece over a fresh interval of the ray of the plane is covered. -/
theorem cover_core (k : ℝ) (hk : flowing k) (S : Set Curve) (hS : ∀ᵐ C ∂adjLaw k 0 0, C ∈ S)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (L : Ω → Ray) (z : ℂ) (θ : ℝ)
    (hl : ordinarySample P (.plane (period k)) k z θ h L) :
    ∀ᵐ x ∂P, ∀ u v : ℝ, (Passage.ray ⊤ z (L x) k θ).freshInterval u v →
      ∀ s ∈ Ioo (0 : ℝ) 1, PieceAt S ((Passage.ray ⊤ z (L x) k θ).piece u v) s := by
  obtain ⟨B, hB, hplain⟩ := cover_plain k hk S hS
  obtain ⟨G, hGm, hGae, hchart⟩ := cover_chart k hk B hB
  obtain ⟨hflow, -, hper⟩ := IGBlueprint.Lib.N34_4.band_parameters k hk.1 hk.2
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := IGBlueprint.Lib.PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; exact hk.2
  have hsl : RaySample (.plane p.r) p P z θ h L := by rw [hper]; exact hl.2.2
  have hQ : ∀ᵐ e ∂p.rayLaw, GoodRay G e ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      IGBlueprint.Lib.N29_1.LogProps e := by
    obtain ⟨F, hF⟩ := IGBlueprint.Lib.N24_5.exists_F hgood
    filter_upwards [hF, IGBlueprint.Lib.N29_1.ae_logProps hgood hq, cover_restart k hk G hGm hGae,
      cover_collision k hk] with e he hlog hr hc
    exact ⟨⟨he.1, hr, hc⟩, he.2.2.2.1, hlog⟩
  filter_upwards [IGBlueprint.Lib.N34_3.ae_sample hgood hsl hQ] with x ⟨e, ⟨he, hlim, hlog⟩, i, hL⟩
  intro u v hfi s hs
  have hw : WallRay (L x) e := ⟨he.gen, hlim, hlog, i, hL⟩
  obtain ⟨hI, hpos⟩ := passage_pos hw z k θ
  set a := Passage.ray ⊤ z (L x) k θ with ha
  obtain ⟨huv, -, hfresh⟩ := hfi
  have hfr : ∀ t ∈ Icc u v, ∀ N ∈ 𝓝 t, e.η t ∉ closure (e.η '' (Iic t \ N)) := by
    intro t ht N hN hmem
    obtain ⟨-, -, hfar⟩ := hfresh t ht
    refine hfar N hN ?_
    have hJ : a.I ∩ Iic t = Iic t := by rw [hI, univ_inter]
    have hfun : a.pos = (fun y => y + z) ∘ e.η := funext hpos
    rw [hJ, hfun, image_comp]
    exact image_closure_subset_closure_image (continuous_id.add continuous_const) ⟨_, hmem, rfl⟩
  have huv0 : 0 < v - u := sub_pos.2 huv
  have hmap : ∀ y : unitInterval, u + (v - u) * (y : ℝ) ∈ Iic v := by
    intro y
    have h1 := y.2.2
    show u + (v - u) * (y : ℝ) ≤ v
    nlinarith
  have hηc : ContinuousOn e.η (Iic v) := (he.gen v).2.2.1
  have hpc : Continuous fun y : unitInterval => pt (e.η (u + (v - u) * (y : ℝ)) + z) := by
    refine OnePoint.continuous_coe.comp (Continuous.add ?_ continuous_const)
    exact hηc.comp_continuous (continuous_const.add (continuous_const.mul continuous_subtype_val)) hmap
  set p₀ : RawCurve := ⟨_, hpc⟩ with hp₀
  have hpiece : a.piece u v = Curve.ofRaw p₀ := by
    have hex : ∃ q : RawCurve, ∀ y : unitInterval, q y = pt (a.pos (u + (v - u) * (y : ℝ))) :=
      ⟨p₀, fun y => (congrArg (fun w => pt w) (hpos _)).symm⟩
    show Curve.ofRaw (Classical.epsilon fun q : RawCurve => ∀ y : unitInterval,
      q y = pt (a.pos (u + (v - u) * (y : ℝ)))) = _
    congr 1
    refine ContinuousMap.ext fun y => ?_
    exact (Classical.epsilon_spec hex y).trans (congrArg (fun w => pt w) (hpos _))
  have hloc := fun σ (hσ : σ ∈ Ioo u v) => local_at hplain hchart he hfr hσ
  -- the raw piece stands still on no interval
  have hmid : ∀ a' b' : unitInterval, a' < b' → ¬ ∀ t ∈ Icc a' b', p₀ t = p₀ a' := by
    intro a' b' hab hcon
    have hab' : (a' : ℝ) < b' := hab
    have ha0 := a'.2.1
    have hb1 := b'.2.2
    set m : ℝ := ((a' : ℝ) + b') / 2 with hm
    set σ := u + (v - u) * m with hσd
    have hσ : σ ∈ Ioo u v := by
      have h1 : 0 < m := by rw [hm]; linarith
      have h2 : m < 1 := by rw [hm]; linarith
      constructor <;> rw [hσd] <;> nlinarith
    obtain ⟨d, C, W, F, g, hd, -, -, -, -, -, -, -, hηi, -⟩ := hloc σ hσ
    set ε : ℝ := min (d / (v - u)) (((b' : ℝ) - a') / 2) with hε
    have hε0 : 0 < ε := lt_min (div_pos hd huv0) (by linarith)
    have hε1 : ε ≤ ((b' : ℝ) - a') / 2 := min_le_right _ _
    have hε2 : (v - u) * ε ≤ d := by
      have := mul_le_mul_of_nonneg_left (min_le_left (d / (v - u)) (((b' : ℝ) - a') / 2)) huv0.le
      rwa [mul_div_cancel₀ _ huv0.ne', ← hε] at this
    have hm1 : m ∈ Icc (0 : ℝ) 1 := ⟨by rw [hm]; linarith, by rw [hm]; linarith⟩
    have hm2 : m + ε ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm1.1], by rw [hm] ; linarith⟩
    set y₁ : unitInterval := ⟨m, hm1⟩ with hy₁
    set y₂ : unitInterval := ⟨m + ε, hm2⟩ with hy₂
    have h1 : p₀ y₁ = p₀ a' := hcon y₁ ⟨show (a' : ℝ) ≤ m by rw [hm]; linarith, show m ≤ (b' : ℝ) by rw [hm]; linarith⟩
    have h2 : p₀ y₂ = p₀ a' := hcon y₂ ⟨show (a' : ℝ) ≤ m + ε by rw [hm]; linarith,
      show m + ε ≤ (b' : ℝ) by rw [hm]; linarith⟩
    have h3 : e.η (u + (v - u) * m) + z = e.η (u + (v - u) * (m + ε)) + z := OnePoint.coe_injective (h1.trans h2.symm)
    have h4 : u + (v - u) * (m + ε) = σ + (v - u) * ε := by rw [hσd]; ring
    have h5 : 0 < (v - u) * ε := mul_pos huv0 hε0
    have h6 := hηi (show σ ∈ Icc (σ - d) (σ + d) from ⟨by linarith, by linarith⟩)
      (show σ + (v - u) * ε ∈ Icc (σ - d) (σ + d) from ⟨by linarith, by linarith⟩)
      (by rw [← h4]; exact add_right_cancel h3)
    linarith
  have hnt : (Curve.ofRaw p₀).Nontrivial := by
    have h01 : (0 : unitInterval) < 1 := zero_lt_one
    obtain ⟨t, -, ht⟩ : ∃ t ∈ Icc (0 : unitInterval) 1, p₀ t ≠ p₀ 0 := by
      by_contra hcon
      exact hmid 0 1 h01 fun t ht => by_contra fun hne => hcon ⟨t, ht, hne⟩
    refine ⟨p₀ t, ?_, p₀ 0, ?_, ht⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]; exact ⟨t, rfl⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]; exact ⟨0, rfl⟩
  obtain ⟨ψ, hψ⟩ := run_ofRaw_of_nowhereConstant hmid hnt
  -- the time of the raw piece behind the time `s`
  have h0 : ψ 0 = 0 := ψ.map_bot
  have h1 : ψ 1 = 1 := ψ.map_top
  set y : unitInterval := ψ.symm ⟨s, hs.1.le, hs.2.le⟩ with hy
  have hψy : ψ y = ⟨s, hs.1.le, hs.2.le⟩ := ψ.apply_symm_apply _
  have hy0 : (0 : ℝ) < y := by
    have : ψ 0 < ψ y := by rw [h0, hψy]; exact hs.1
    exact ψ.lt_iff_lt.1 this
  have hy1 : (y : ℝ) < 1 := by
    have : ψ y < ψ 1 := by rw [h1, hψy]; exact hs.2
    exact ψ.lt_iff_lt.1 this
  set σ := u + (v - u) * (y : ℝ) with hσd
  have hσ : σ ∈ Ioo u v := by constructor <;> rw [hσd] <;> nlinarith
  obtain ⟨d, C, W, F, g, hd, hW, hFd, hFi, hFd0, hgm, hgc, hrun, -, hpa⟩ := hloc σ hσ
  set d' : ℝ := min d (min (σ - u) (v - σ)) with hd'
  have hd'0 : 0 < d' := lt_min hd (lt_min (by linarith [hσ.1]) (by linarith [hσ.2]))
  have hd'd : d' ≤ d := min_le_left _ _
  have hd'u : d' ≤ σ - u := (min_le_right _ _).trans (min_le_left _ _)
  have hd'v : d' ≤ v - σ := (min_le_right _ _).trans (min_le_right _ _)
  have hsub : Icc (σ - d') (σ + d') ⊆ Icc (σ - d) (σ + d) := Icc_subset_Icc (by linarith) (by linarith)
  set r : ℝ → ℝ := fun x => (x - u) / (v - u) with hr
  have hrm : ∀ x ∈ Icc (σ - d') (σ + d'), r x ∈ Icc (0 : ℝ) 1 := by
    intro x hx
    exact ⟨div_nonneg (by linarith [hx.1]) huv0.le, (div_le_one huv0).2 (by linarith [hx.2])⟩
  set H : ℝ → ℝ := fun x => (ψ (projIcc (0 : ℝ) 1 zero_le_one (r x)) : ℝ) with hH
  have hHm : StrictMonoOn H (Icc (σ - d') (σ + d')) := by
    intro x hx x' hx' hxx'
    show (ψ (projIcc (0 : ℝ) 1 zero_le_one (r x)) : ℝ) < ψ (projIcc (0 : ℝ) 1 zero_le_one (r x'))
    rw [projIcc_of_mem _ (hrm x hx), projIcc_of_mem _ (hrm x' hx')]
    refine ψ.strictMono ?_
    show r x < r x'
    exact div_lt_div_of_pos_right (by linarith) huv0
  have hHc : ContinuousOn H (Icc (σ - d') (σ + d')) :=
    (continuous_subtype_val.comp (ψ.continuous.comp (continuous_projIcc.comp
      ((continuous_id.sub continuous_const).div_const _)))).continuousOn
  have hry : r σ = y := by
    show (σ - u) / (v - u) = y
    rw [hσd, add_sub_cancel_left, mul_div_cancel_left₀ _ huv0.ne']
  have hHσ : H σ = s := by
    show (ψ (projIcc (0 : ℝ) 1 zero_le_one (r σ)) : ℝ) = s
    have hp : projIcc (0 : ℝ) 1 zero_le_one (y : ℝ) = y := projIcc_val zero_le_one y
    rw [hry, hp]
    exact congrArg Subtype.val hψy
  have key : PieceAt S (a.piece u v) (H σ) := by
    refine pieceAt_transfer (S := S) (B := C) (F := fun w => F w + z) (W := W) (g := g) (h := H) (x₀ := σ) (d := d')
      hW (hFd.add_const z) (fun w hw w' hw' hww => hFi hw hw' (add_right_cancel hww))
      (fun w hw => by rw [deriv_add_const]; exact hFd0 w hw) hd'0 (hgm.mono hsub) (hgc.mono hsub) hHm hHc
      (by rw [hHσ]; exact hs) (fun x hx => ?_) hpa
    obtain ⟨w, hwW, hwr, hwe⟩ := hrun x (hsub hx)
    refine ⟨w, hwW, hwr, ?_⟩
    rw [hpiece]
    show (Curve.ofRaw p₀).run (ψ (projIcc (0 : ℝ) 1 zero_le_one (r x))) = pt (F w + z)
    rw [hψ, projIcc_of_mem _ (hrm x hx)]
    show pt (e.η (u + (v - u) * r x) + z) = pt (F w + z)
    have : u + (v - u) * r x = x := by
      show u + (v - u) * ((x - u) / (v - u)) = x
      rw [mul_div_cancel₀ _ huv0.ne']
      ring
    rw [this, hwe]
  rwa [hHσ] at key

end MoT.N23.Piece
