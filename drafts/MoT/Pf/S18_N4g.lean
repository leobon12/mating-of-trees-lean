import MoT.Pf.S18_N4e
import MoT.Pf.S18_N4f
import MoT.Pf.S18_N4c
import MoT.Anc_3_1
import MoT.Anc_3_text
import MoT.Anc_16_1
import MoT.Anc_16_text
import MoT.SrfFan
import IGBlueprint.Lib.N4_6FieldRandom

/-!
# 18.N18.4: the rule of the length in the shore charts of the cutting curve

`slit_chart_edge`, with the words of the statement of the same name in `S18_N4o`.  The cut law 16.1 gives that the
fields of the pieces are a.s. fields of the wedge; the rule of the length (3.1) holds for these; a shore chart of the
curve is a chart of a piece after a real Möbius map (`S18_N4e`); the rule passes through such a map (`S18_N4f`).

The passage through the quotient by the dilations uses a measurable set of good fields which is invariant under the
dilations (`exists_invariant`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib MoT MoT.Anc MoT.Sfc
open scoped NNReal ENNReal
open QuantumZipper.CA (realMobius)

namespace MoT.Pf.S18_N4g

local notation "QH" => QuantumZipper.H

/-! ### Fields which are good on every open edge off the origin -/

/-- The rule of the length on every open edge which does not contain the origin. -/
def Good (γ : ℝ) (h : HField) : Prop := ∀ J : Set ℝ, IsOpen J → J ⊆ {0}ᶜ → EdgeRule γ hWin J h

/-- The field after the dilation of the chart by `exp t`. -/
def dil (γ t : ℝ) (h : HField) : HField := chg γ hWin (mulChart (Real.exp t : ℝ)) h

theorem chg_congr (γ : ℝ) {U V : Window} {f g : ℂ → ℂ} (h : EqOn f g (points V)) (k : Fld U) :
    chg γ V f k = chg γ V g k := by
  refine N21_2Fin.pullAdd_congr_window k h fun z hz => ?_
  unfold corr
  rw [(h.eventuallyEq_of_mem (V.isOpen.mem_nhds hz)).deriv_eq]

theorem dil_dil (γ s t : ℝ) (h : HField) : dil γ s (dil γ t h) = dil γ (t + s) h := by
  unfold dil
  rw [chg_comp γ (conf_mul_half (Real.exp_pos t)) (conf_mul_half (Real.exp_pos s))]
  refine chg_congr γ (fun z _ => ?_) h
  simp only [Function.comp_apply, mulChart, Real.exp_add]
  push_cast
  ring

theorem dil_zero (γ : ℝ) (h : HField) : dil γ 0 h = h := by
  unfold dil
  refine (chg_congr γ (g := id) (fun z _ => ?_) h).trans (chg_id γ h)
  simp [mulChart]

theorem mulChart_eq (a : ℝ) : mulChart (a : ℂ) = realMobius a 0 0 1 := by
  funext z
  simp [mulChart, realMobius]

theorem good_dil {γ t : ℝ} {h : HField} (H : Good γ h) : Good γ (dil γ t h) := by
  intro J hJ hJ0
  have ha := Real.exp_pos t
  unfold dil
  rw [mulChart_eq]
  refine S18_N4f.edgeRule_mobius (by simpa using ha) hJ (fun x _ => by norm_num) ?_
  have e : (fun x : ℝ => (Real.exp t * x + 0) / (0 * x + 1)) = fun x => Real.exp t * x := by
    funext x; simp
  rw [e]
  refine H _ ((Homeomorph.mulLeft₀ _ ha.ne').isOpenMap J hJ) ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mul_ne_zero ha.ne' (hJ0 hx)

theorem good_dil_iff (γ t : ℝ) (h : HField) : Good γ (dil γ t h) ↔ Good γ h := by
  refine ⟨fun H => ?_, good_dil⟩
  have := good_dil (t := -t) H
  rwa [dil_dil, add_neg_cancel, dil_zero] at this

theorem measurable_dil (γ : ℝ) : Measurable fun p : ℝ × HField => dil γ p.1 p.2 := by
  have hne : ∀ t : ℝ, ((Real.exp t : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (Real.exp_pos t).ne'
  have hmem : ∀ t : ℝ, ∀ z ∈ points hWin, ((Real.exp t : ℝ) : ℂ) * z ∈ points hWin := fun t z hz =>
    (conf_mul_half (Real.exp_pos t)).maps hz
  have hcorr : ∀ (t : ℝ) (z : ℂ), corr γ (mulChart (Real.exp t : ℝ)) z =
      corr γ (mulChart (Real.exp 1 : ℝ)) 0 * t := by
    intro t z
    have hd : ∀ (s : ℝ) (w : ℂ), deriv (mulChart (Real.exp s : ℝ)) w = (Real.exp s : ℝ) := by
      intro s w
      show deriv (fun z => ((Real.exp s : ℝ) : ℂ) * z) w = _
      rw [deriv_const_mul_field]
      simp
    unfold corr
    rw [hd, hd, Complex.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_of_nonneg (Real.exp_pos _).le, Real.log_exp, Real.log_exp]
    ring
  refine N4_6FieldRandom.measurable_pullAdd_family (Ω := ℝ) (U := hWin) (V := hWin)
    (F := fun t => mulChart (Real.exp t : ℝ)) (G := fun t z => z / ((Real.exp t : ℝ) : ℂ))
    (b := fun t => corr γ (mulChart (Real.exp t : ℝ)))
    (fun t => (conf_mul_half (Real.exp_pos t)).diff) (fun t => (conf_mul_half (Real.exp_pos t)).inj)
    (fun t => (conf_mul_half (Real.exp_pos t)).maps)
    (fun t => (conf_mul_half (Real.exp_pos t)).corr_cont γ)
    (fun t z _ => mul_div_cancel_left₀ z (hne t)) (fun z => ?_) (fun z => by fun_prop) ?_
  · by_cases hz : z ∈ points hWin
    · convert MeasurableSet.univ using 1
      refine eq_univ_of_forall fun t => ⟨z / ((Real.exp t : ℝ) : ℂ), ?_, mul_div_cancel₀ z (hne t)⟩
      show 0 < (z / ((Real.exp t : ℝ) : ℂ)).im
      rw [Complex.div_ofReal_im]
      exact div_pos hz (Real.exp_pos t)
    · convert MeasurableSet.empty using 1
      refine eq_empty_of_forall_notMem fun t ht => ?_
      obtain ⟨y, hy, rfl⟩ := ht
      exact hz (hmem t y hy)
  · rw [show (fun p : ℝ × ℂ => corr γ (mulChart (Real.exp p.1 : ℝ)) p.2) =
        fun p => corr γ (mulChart (Real.exp 1 : ℝ)) 0 * p.1 from funext fun p => hcorr _ _]
    exact measurable_fst.const_mul _

attribute [local irreducible] dil

theorem measurable_dil_swap (γ : ℝ) : Measurable fun p : HField × ℝ => dil γ p.2 p.1 :=
  Measurable.comp (g := fun p : ℝ × HField => dil γ p.1 p.2) (measurable_dil γ) measurable_swap

/-- A.e. good fields lie in a measurable set of good fields which is invariant under the dilations. -/
theorem exists_invariant (γ : ℝ) (μ : Measure HField) [SFinite μ] (H : ∀ᵐ x ∂μ, Good γ x) :
    ∃ S : Set HField, MeasurableSet S ∧ (∀ t x, dil γ t x ∈ S ↔ x ∈ S) ∧ (∀ x ∈ S, Good γ x) ∧
      ∀ᵐ x ∂μ, x ∈ S := by
  have := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨T, hTe, hT⟩ : ∃ T : HField × ℝ → HField, (∀ x t, T (x, t) = dil γ t x) ∧ Measurable T :=
    ⟨_, fun _ _ => rfl, measurable_dil_swap γ⟩
  set B := toMeasurable μ {x | ¬ Good γ x}
  have hB : μ B = 0 := by rw [measure_toMeasurable]; exact H
  set E : Set HField := {x | ∃ t, T (x, t) ∈ Bᶜ}
  have hEg : ∀ x ∈ E, Good γ x := by
    rintro x ⟨t, ht⟩
    rw [hTe] at ht
    refine (good_dil_iff γ t x).1 ?_
    by_contra h
    exact ht (subset_toMeasurable _ _ h)
  have hEinv : ∀ t x, dil γ t x ∈ E ↔ x ∈ E := by
    intro t x
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨t + s, by simpa only [hTe, dil_dil] using hs⟩
    · rintro ⟨s, hs⟩
      refine ⟨s - t, ?_⟩
      simpa only [hTe, dil_dil, add_sub_cancel] using hs
  have hE0 : μ Eᶜ = 0 := by
    refine measure_mono_null (fun x hx => ?_) hB
    by_contra h
    exact hx ⟨0, by simpa only [hTe, dil_zero] using mem_compl h⟩
  have hEu : LQGMetric.UMeasurableSet E :=
    LQGMetric.UMeasurableSet.setOf_exists (S := T ⁻¹' Bᶜ)
      ((measurableSet_toMeasurable _ _).compl.preimage hT)
  set ν : Measure HField := (μ.prod (volume : Measure ℝ)).map T
  have hν0 : ν Eᶜ = 0 := by
    obtain ⟨N0, hN0, hN0m, hN0e⟩ :=
      (hEu.nullMeasurableSet ν).compl.exists_measurable_subset_ae_eq
    rw [← measure_congr hN0e, Measure.map_apply hT hN0m]
    have hsub : T ⁻¹' N0 ⊆ Eᶜ ×ˢ univ := fun p hp =>
      ⟨fun h => hN0 hp (by
        show T (p.1, p.2) ∈ E
        rw [hTe]
        exact (hEinv p.2 p.1).2 h), mem_univ _⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hE0, zero_mul]
  set N := toMeasurable ν Eᶜ
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : (μ.prod (volume : Measure ℝ)) (T ⁻¹' N) = 0 := by
    rw [← Measure.map_apply hT hNm]
    show ν N = 0
    rw [measure_toMeasurable, hν0]
  set S : Set HField := {x | volume (Prod.mk x ⁻¹' (T ⁻¹' N)) = 0}
  refine ⟨S, ?_, fun t x => ?_, fun x hx => ?_, ?_⟩
  · exact measurable_measure_prodMk_left (hNm.preimage hT) (measurableSet_singleton 0)
  · have e : Prod.mk (dil γ t x) ⁻¹' (T ⁻¹' N) = (fun s => t + s) ⁻¹' (Prod.mk x ⁻¹' (T ⁻¹' N)) := by
      ext s
      simp only [mem_preimage, hTe, dil_dil]
    show volume _ = 0 ↔ volume _ = 0
    rw [e, measure_preimage_add]
  · have : ∃ t, T (x, t) ∉ N := by
      by_contra h
      push Not at h
      have hu : Prod.mk x ⁻¹' (T ⁻¹' N) = univ := eq_univ_of_forall h
      have hx' : volume (Prod.mk x ⁻¹' (T ⁻¹' N)) = 0 := hx
      rw [hu, Real.volume_univ] at hx'
      exact ENNReal.top_ne_zero hx'
    obtain ⟨t, ht⟩ := this
    have hE : T (x, t) ∈ E := by
      by_contra h
      exact ht (subset_toMeasurable _ _ h)
    rw [hTe] at hE
    exact hEg x ((hEinv t x).1 hE)
  · exact Measure.measure_ae_null_of_prod_null hN

/-! ### The fields of the wedge -/

/-- The rule on the rational intervals of the two open rays. -/
theorem ae_good (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (μ : Measure HField) (hμ : LocGFFEdge hWin {0}ᶜ μ) :
    ∀ᵐ h ∂μ, Good γ h := by
  have hr : ∀ᵐ h ∂μ, ∀ p q : ℚ, Icc (p : ℝ) q ⊆ {0}ᶜ → EdgeRule γ hWin (Ioo (p : ℝ) q) h := by
    refine ae_all_iff.2 fun p => ae_all_iff.2 fun q => ?_
    by_cases h : Icc (p : ℝ) q ⊆ {0}ᶜ
    · have hL : LocGFFEdge hWin (Ioo (p : ℝ) q) μ := by
        obtain ⟨x, r, h1, h2, h3⟩ := hμ
        exact ⟨x, r, h1, (Ioo_subset_Icc_self.trans h).trans h2, h3⟩
      exact ((anc_3_1 hγ).2.1 hWin _ μ (flatEdge_half isOpen_Ioo) hL).mono fun _ hx _ => hx
    · exact Eventually.of_forall fun _ h' => absurd h' h
  filter_upwards [hr] with h hh J hJ hJ0
  exact S18_N4f.edgeRule_of_rationals (flatEdge_half hJ) fun p q _ hsub => hh p q (hsub.trans hJ0)

/-- The points of a Poisson process avoid a null set of the intensity. -/
theorem poissonSeq_avoid {X : Type} [MeasurableSpace X] [Inhabited X] (μ : Measure X) [SFinite μ]
    {N : Set X} (hN : MeasurableSet N) (h0 : μ N = 0) :
    ∀ᵐ r ∂poissonSeq μ, ∀ n x, r n = some x → x ∉ N := by
  have hs : MeasurableSet (some '' N : Set (Option X)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨N, hN, rfl⟩)
  have hm : MeasurableSet {r : ℕ → Option X | ∀ n x, r n = some x → x ∉ N} := by
    have e : {r : ℕ → Option X | ∀ n x, r n = some x → x ∉ N} =
        ⋂ n, (fun r : ℕ → Option X => r n) ⁻¹' (some '' N)ᶜ := by
      ext r
      simp only [mem_setOf_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_image, not_exists,
        not_and]
      exact ⟨fun h n x hx e => h n x e.symm hx, fun h n x e hx => h n x hx e.symm⟩
    rw [e]
    exact MeasurableSet.iInter fun n => hs.compl.preimage (measurable_pi_apply n)
  unfold poissonSeq
  refine (ae_map_iff measurable_samplePoints.aemeasurable hm).2 ?_
  have key : ∀ i j, ∀ᵐ ω ∂poissonSample μ, j < (ω i).1 → (ω i).2 j ∉ N := by
    intro i j
    have hmarg : (poissonSample μ).map (fun ω => ω i) =
        (poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod
          (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i)) := by
      unfold poissonSample
      exact Measure.infinitePi_map_eval _ i
    suffices h2 : ∀ᵐ p ∂(poissonSample μ).map (fun ω => ω i), j < p.1 → p.2 j ∉ N from
      ae_of_ae_map (measurable_pi_apply i).aemeasurable h2
    rw [hmarg]
    by_cases hz : sfiniteSeq μ i univ = 0
    · have h1 : ∀ᵐ n ∂poissonMeasure (sfiniteSeq μ i univ).toNNReal, n = 0 := by
        rw [hz]
        refine (measure_null_iff_singleton (Set.to_countable _)).2 fun n hn => ?_
        rw [poissonMeasure_singleton]
        simp [zero_pow (show n ≠ 0 from hn)]
      filter_upwards [(Measure.quasiMeasurePreserving_fst
        (ν := Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i))).ae h1] with p hp hj
      omega
    · have hN0 : prb (sfiniteSeq μ i) N = 0 := by
        have : sfiniteSeq μ i N = 0 := le_antisymm ((sfiniteSeq_le μ i N).trans h0.le) bot_le
        unfold prb
        rw [if_neg (not_or.2 ⟨hz, measure_ne_top _ _⟩), Measure.smul_apply, this, smul_zero]
      have h1 : ∀ᵐ s ∂Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i), s j ∉ N := by
        have h2 : ∀ᵐ x ∂(Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i)).map (fun s => s j),
            x ∉ N := by
          rw [Measure.infinitePi_map_eval]
          exact measure_eq_zero_iff_ae_notMem.1 hN0
        exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h2
      filter_upwards [(Measure.quasiMeasurePreserving_snd
        (μ := poissonMeasure (sfiniteSeq μ i univ).toNNReal)).ae h1] with p hp _
      exact hp
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 (key i)] with ω hω n x hx
  unfold samplePoints at hx
  split_ifs at hx with h
  · obtain rfl := Option.some.inj hx
    exact hω _ _ h

/-- The fields of the labelled wedge lie in an invariant set of good fields. -/
theorem raw_good (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ S : Set HField, MeasurableSet S ∧ (∀ t x, dil γ t x ∈ S ↔ x ∈ S) ∧ (∀ x ∈ S, Good γ x) ∧
      ∀ᵐ r ∂rawWedge γ W, ∀ n l h, r n = some (l, h) → h ∈ S := by
  have hmeas : ∀ S : Set HField, MeasurableSet S →
      MeasurableSet {r : RawChain HField | ∀ n l h, r n = some (l, h) → h ∈ S} := by
    intro S hS
    have hs : MeasurableSet (some '' (univ ×ˢ Sᶜ) : Set (Option (ℝ × HField))) :=
      MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨_, MeasurableSet.univ.prod hS.compl, rfl⟩)
    have e : {r : RawChain HField | ∀ n l h, r n = some (l, h) → h ∈ S} =
        ⋂ n, (fun r : RawChain HField => r n) ⁻¹' (some '' (univ ×ˢ Sᶜ))ᶜ := by
      ext r
      simp only [mem_setOf_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_image, mem_prod,
        mem_univ, true_and, not_exists, not_and]
      constructor
      · intro h n x hx e
        exact hx (h n x.1 x.2 e.symm)
      · intro h n l x e
        by_contra hx
        exact h n (l, x) hx e.symm
    rw [e]
    exact MeasurableSet.iInter fun n => hs.compl.preimage (measurable_pi_apply n)
  have h3 := anc_3_text_fields hγ
  unfold rawWedge
  split_ifs with hW
  · obtain ⟨S, hS, hinv, hgood, hae⟩ := exists_invariant γ (thickField γ W)
      (ae_good γ hγ _ (h3.2.2.2.2.2.1 W hW).2)
    refine ⟨S, hS, hinv, hgood, (ae_map_iff RawChain.measurable_single.aemeasurable
      (hmeas S hS)).2 ?_⟩
    filter_upwards [hae] with h hh n l k hk
    unfold RawChain.single at hk
    split_ifs at hk
    · obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hk)
      exact hh
  · have hc : 0 < -wedgeDrift γ W := by
      have e : -wedgeDrift γ W = γ / 2 - W / γ := by
        unfold wedgeDrift
        have := hγ.1.ne'
        field_simp
        ring
      rw [e]
      have h0 := hγ.1
      rw [sub_pos, div_lt_iff₀ h0]
      nlinarith [not_le.1 hW]
    obtain ⟨S, hS, hinv, hgood, hae⟩ := exists_invariant γ (beadMeasure γ (-wedgeDrift γ W))
      (ae_good γ hγ _ (h3.2.2.2.2.2.2.1 _ hc).2)
    refine ⟨S, hS, hinv, hgood, ?_⟩
    have h0 : ((volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ W)))
        (univ ×ˢ Sᶜ) = 0 := by
      rw [Measure.prod_prod, show beadMeasure γ (-wedgeDrift γ W) Sᶜ = 0 from hae, mul_zero]
    unfold thinRaw
    filter_upwards [poissonSeq_avoid _ (MeasurableSet.univ.prod hS.compl) h0] with r hr n l h hn
    by_contra hh
    exact hr n (l, h) hn ⟨mem_univ _, hh⟩

/-- **The fields of the wedge are good**, whatever the labelling and the charts. -/
theorem wedge_good (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ c ∂wedge γ W, ∀ r : RawChain HField, plainBeads γ r = c →
      ∀ n l h, r n = some (l, h) → Good γ h := by
  obtain ⟨S, hS, hinv, hgood, hae⟩ := raw_good γ W hγ
  have hQ : ∀ p q : Dec hWin 0, SameDisk γ p q → (p.1 ∈ S) = (q.1 ∈ S) := by
    rintro p _ ⟨a, ha, rfl⟩
    have e : (mulDec γ (a : ℂ) p).1 = dil γ (Real.log a) p.1 := by
      show chg γ hWin (mulChart a) p.1 = _
      unfold dil
      rw [Real.exp_log ha]
    rw [e]
    exact propext (hinv _ _).symm
  set Q : Bead γ → Prop := Quot.lift (fun p : Dec hWin 0 => p.1 ∈ S) hQ
  have hQm : MeasurableSet {b : Bead γ | Q b} :=
    (show MeasurableSet {p : Dec hWin 0 | p.1 ∈ S} from hS.preimage measurable_fst)
  set R : RawChain (Bead γ) → Prop := fun r => ∀ n l b, r n = some (l, b) → Q b with hRdef
  have hR : ∀ r s : RawChain (Bead γ), SameChain r s → R r → R s := by
    rintro r s ⟨e, he, -⟩ hr n l b hn
    have hs : (s n).isSome := by simp [hn]
    set m := e.symm ⟨n, hs⟩ with hm
    have h2 : e m = ⟨n, hs⟩ := e.apply_symm_apply _
    have h3 : ∀ x : {k // (s k).isSome}, x.1 = n → ((s x.1).get x.2).2 = b := by
      rintro ⟨k, hk⟩ rfl
      simp [hn]
    have h1 := (he m).trans (h3 (e m) (by rw [h2]))
    have h4 := hr m.1 ((r m.1).get m.2).1 ((r m.1).get m.2).2 (Option.some_get m.2).symm
    rwa [h1] at h4
  have hRs : ∀ r s : RawChain (Bead γ), SameChain r s → R r = R s := fun r s h =>
    propext ⟨hR r s h, hR s r (SameChain.symm h)⟩
  set P : Chain (Bead γ) → Prop := Quotient.lift R hRs
  have hRm : MeasurableSet {r : RawChain (Bead γ) | R r} := by
    have hs : MeasurableSet (some '' (univ ×ˢ {b : Bead γ | Q b}ᶜ) : Set (Option (ℝ × Bead γ))) :=
      MeasurableSpace.measurableSet_generateFrom
        (Or.inr ⟨_, MeasurableSet.univ.prod hQm.compl, rfl⟩)
    have e : {r : RawChain (Bead γ) | R r} =
        ⋂ n, (fun r : RawChain (Bead γ) => r n) ⁻¹' (some '' (univ ×ˢ {b : Bead γ | Q b}ᶜ))ᶜ := by
      ext r
      simp only [hRdef, mem_setOf_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_image, mem_prod,
        mem_univ, true_and, not_exists, not_and]
      constructor
      · intro h n x hx e
        exact hx (h n x.1 x.2 e.symm)
      · intro h n l x e
        by_contra hx
        exact h n (l, x) hx e.symm
    rw [e]
    exact MeasurableSet.iInter fun n => hs.compl.preimage (measurable_pi_apply n)
  have hPm : MeasurableSet {c : Chain (Bead γ) | P c} := hRm
  have hP : ∀ᵐ c ∂wedge γ W, P c := by
    refine (ae_map_iff (measurable_plainBeads γ).aemeasurable hPm).2 ?_
    filter_upwards [hae] with r hr
    show R (r.map (Bead.of γ))
    intro n l b hn
    unfold RawChain.map at hn
    obtain ⟨⟨l', h⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hn
    obtain ⟨-, rfl⟩ := Prod.mk.inj h2
    exact hr n l' h h1
  filter_upwards [hP] with c hc r hrc n l h hn
  subst hrc
  have hc' : R (r.map (Bead.of γ)) := hc
  exact hgood h (hc' n l (Bead.of γ h) (by simp [RawChain.map, hn]))

/-! ### The cutting curve -/

theorem ae_finish (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), (q.2 0).finish = pole := by
  have hF : Measurable (S18_N4.rootWalk (γ ^ 2) Side.left) :=
    S18_N4.measurable_rootWalk (MoT.Sfc.flowing_sq hγ) Side.left
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have e1 : wpTrace (γ ^ 2) (4 - γ ^ 2 - 2) 0 = (curveLaw γ).map (S18_N4.rootWalk (γ ^ 2) .left) := by
    rw [S18_N4.law_rootWalk γ hγ .left]
    congr 1
    ring
  unfold coneSlit oneCurve
  rw [e1, Measure.map_map hc hF]
  have hk := MoT.Sfc.flowing_sq hγ
  have : IsProbabilityMeasure (wpField (period (γ ^ 2))) := by
    have h1 := (Lib.N22_1Fin.isWPField_wpField (Lib.N21_2.seed_r_pos (IGBlueprint.Lib.N28_4Fin.good hk))).1
    rwa [IGBlueprint.Lib.N29_11Fin.sd_r hk] at h1
  have : IsProbabilityMeasure (curveLaw γ) := by unfold curveLaw contourLaw; infer_instance
  have : IsFiniteMeasure ((curveLaw γ).map ((fun (c : Curve) (_ : Fin 1) => c) ∘
      S18_N4.rootWalk (γ ^ 2) .left)) := Measure.isFiniteMeasure_map _ _
  refine (Measure.quasiMeasurePreserving_snd (μ := coneField γ (4 - γ ^ 2))).ae
    (p := fun c : Fin 1 → Curve => (c 0).finish = pole) ?_
  have hm : MeasurableSet {c : Fin 1 → Curve | S18_N4.Ends (c 0)} :=
    S18_N4.measurableSet_ends.preimage (measurable_pi_apply 0)
  have h : ∀ᵐ c ∂(curveLaw γ).map ((fun (c : Curve) (_ : Fin 1) => c) ∘
      S18_N4.rootWalk (γ ^ 2) .left), S18_N4.Ends (c 0) := by
    refine (ae_map_iff (hc.comp hF).aemeasurable hm).2 ?_
    exact (S18_N4.ae_ends γ hγ).mono fun c h => h .left
  exact h.mono fun c h => h.2.1

theorem isOpen_image {a b c e : ℝ} (hdet : 0 < a * e - b * c) {J : Set ℝ} (hJ : IsOpen J)
    (hden : ∀ x ∈ J, c * x + e ≠ 0) : IsOpen ((fun x => (a * x + b) / (c * x + e)) '' J) := by
  set gN : ℝ → ℝ := fun y => (e * y + -b) / (-c * y + a)
  have e1 : (fun x => (a * x + b) / (c * x + e)) '' J = {y | -c * y + a ≠ 0} ∩ gN ⁻¹' J := by
    have hD := hdet.ne'
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hd := hden x hx
      have h1 : -c * ((a * x + b) / (c * x + e)) + a = (a * e - b * c) / (c * x + e) := by
        rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
        ring
      have h2 : e * ((a * x + b) / (c * x + e)) + -b = (a * e - b * c) * x / (c * x + e) := by
        rw [eq_div_iff hd, add_mul, mul_assoc, div_mul_cancel₀ _ hd]
        ring
      refine ⟨by rw [mem_setOf_eq, h1]; exact div_ne_zero hD hd, ?_⟩
      have h3 : gN ((a * x + b) / (c * x + e)) = x := by
        simp only [gN]
        rw [h1, h2]
        field_simp
      rw [mem_preimage, h3]
      exact hx
    · rintro ⟨hy, hyJ⟩
      refine ⟨gN y, hyJ, ?_⟩
      have h1 : c * gN y + e = (a * e - b * c) / (-c * y + a) := by
        rw [eq_div_iff hy]
        simp only [gN]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hy]
        ring
      have h2 : a * gN y + b = (a * e - b * c) * y / (-c * y + a) := by
        rw [eq_div_iff hy]
        simp only [gN]
        rw [add_mul, mul_assoc, div_mul_cancel₀ _ hy]
        ring
      show (a * gN y + b) / (c * gN y + e) = y
      rw [h1, h2, div_div_div_cancel_right₀ hy]
      exact mul_div_cancel_left₀ y hD
  rw [e1]
  exact (ContinuousOn.div (by fun_prop) (by fun_prop) fun y hy => hy).isOpen_inter_preimage
    (isOpen_ne_fun (by fun_prop) continuous_const) hJ

/-- **The rule of the length in every shore chart of the cutting curve.** -/
theorem slit_chart_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), ∀ (j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (q.2 0) j F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) q.1) := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨⟨hae, hmap⟩, hmatch⟩ := anc_16_1_outward γ _ hγ hW
  have hgood := wedge_good γ (4 - γ ^ 2) hγ
  rw [← hmap] at hgood
  filter_upwards [ae_of_ae_map hae hgood, hmatch, anc_16_text_quotient γ _ hγ hW, ae_finish γ hγ]
    with q c1 c2 c3 c4
  intro j F J u hF
  obtain ⟨H, hm⟩ := c2
  set d := H.choose with hddef
  have hd : IsSlitCut γ q d := H.choose_spec
  have hcc : plainBeads γ d.out = coneCut γ q := by
    have H' : ∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) := H
    unfold coneCut cut
    rw [dif_pos H']
    rfl
  have hfields := c1 d.out hcc
  have hq : (q.1, fun _ : Fin 1 => q.2 0) = q :=
    Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])
  have hd' : IsSlitCut γ (q.1, fun _ => q.2 0) d := by rw [hq]; exact hd
  obtain ⟨m, hms, -, a, b, c, e, hdet, hFz, hJx⟩ := S18_N4e.shore_piece c4 hd'
    (fun U hU => ((c3 d hd).1 U hU).exists) (hm d hd) hF
  obtain ⟨⟨l, g⟩, hg⟩ := Option.isSome_iff_exists.1 hms
  have hgd : g = chg γ hWin (localCoord (d.piece m).F) q.1 := by
    obtain ⟨l0, h0, c0, hr, -, hgg⟩ := hd.1 m l g hg
    unfold RawChain.single at hr
    split_ifs at hr
    · have := (Prod.mk.inj (Option.some.inj hr)).2
      rw [hgg, show h0 = q.1 from (congrArg Prod.fst this).symm]
  set M := realMobius a b c e
  set N := realMobius e (-b) (-c) a
  have hdetN : 0 < e * a - -b * -c := by linarith [mul_comm e a, mul_comm b c]
  have hM : Conf M hWin hWin := S18_N4f.conf_mobius hdet
  have hN : Conf N hWin hWin := S18_N4f.conf_mobius hdetN
  have hNM : ∀ z ∈ points hWin, N (M z) = z := fun z hz =>
    S18_N4f.inv_apply hdet (S18_N4f.den_ne hdet (show z ∈ QH from hz))
  have hMN : ∀ w ∈ points hWin, M (N w) = w := by
    intro w hw
    have := S18_N4f.inv_apply hdetN (S18_N4f.den_ne hdetN (show w ∈ QH from hw))
    simpa only [neg_neg] using this
  have hcF := (S18_N4.conf_chart c4 hF).1
  have hpiece : g = chg γ hWin (localCoord F ∘ N) q.1 := by
    rw [hgd]
    refine chg_congr γ (fun w hw => ?_) q.1
    have h1 := hFz (N w) (hN.maps hw)
    have h2 : F (pt (N w)) = (d.piece m).F (pt w) := by
      rw [h1]
      exact congrArg (fun z => (d.piece m).F (pt z)) (hMN w hw)
    exact congrArg value h2.symm
  have hfield : chg γ hWin (localCoord F) q.1 = chg γ hWin M g := by
    rw [hpiece, chg_comp γ (hcF.comp hN) hM]
    exact chg_congr γ (fun z hz => (congrArg (localCoord F) (hNM z hz)).symm) q.1
  rw [hfield]
  have hden : ∀ x ∈ J, c * x + e ≠ 0 := fun x hx => (hJx x hx).1
  refine S18_N4f.edgeRule_mobius hdet hF.isOpen hden ?_
  refine hfields m l g hg _ (isOpen_image hdet hF.isOpen hden) ?_
  rintro _ ⟨x, hx, rfl⟩ h0
  have := (hJx x hx).2.1
  rw [mem_singleton_iff] at h0
  simp only at h0
  rw [h0, mul_zero] at this
  exact lt_irrefl _ this

end MoT.Pf.S18_N4g
