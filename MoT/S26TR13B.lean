import IGBlueprint.Lib.N36_3Pair
import MoT.S26DU
import MoT.S13P1A
import MoT.S26BB
import MoT.S26BD
import MoT.S33P1A

/-!
# 26.Tr13, part B: a bead read in the chart of its block and in the centred chart of its timed disk

* `lift_transition`: the two charts differ by `z ↦ k z + t`, `k > 0`, if the root of the timed disk is at `∞` in both. (`S26DU.transition` with a `Lift`
  instead of the second timed disk; the same proof.)
* `tail_len`: the boundary length from a point of the positive ray to `∞` in the two charts.
* `ae_half_good`: a list of the half whose fields are fine (26.B) and have a good length (`S16C3B.Good`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S24_N10 MoT.Anc MoT.S03A1B MoT.S03A2 MoT.For

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {q : TDisk} {F : SphereMap} {g : HField} {β : ℝ → Sph}

/-- **The transition** from the centred chart to any closed chart with the same root. -/
theorem lift_transition (H : IsTimedDisk γ h η a b q) (H' : S26B.Lift γ h η a b F g β) (h0 : β a = pole) :
    ∃ (k t : ℝ) (hk : 0 < k), (∀ u : ℝ≥0, (u : ℝ) ≤ b - a → β (a + u) = S26B.affH k t hk (q.2 u)) ∧ q.1 = chg γ hWin (chart k t) g := by
  obtain ⟨G, hG, hf, hc⟩ := H.chart
  set U : Set ℂ := points (win (η.interval a b)) with hU
  have hG1 : Extended G half (pt '' U) := hG
  have hG1' : Extended F half (pt '' U) := H'.chart
  have hpole : pole ∉ pt '' U := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  obtain ⟨k', l'⟩ := S34J1.chart_local hG1'
  obtain ⟨p, m, r, s, hdet, hE⟩ := S34J1.mob_between k' k
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z ∈ IGBlueprint.H := fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz
  have hab : 0 ≤ b - a := (sub_pos.2 H.lt).le
  have hI : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → a + (u : ℝ) ∈ Icc a b := fun u hu => ⟨le_add_of_nonneg_right u.2, by linarith⟩
  let q₂ : C(ℝ≥0, Sph) := ⟨fun u => β (a + min (u : ℝ) (b - a)), H'.cont.comp_continuous (by fun_prop) fun u =>
    ⟨le_add_of_nonneg_right (le_min u.2 hab), by linarith [min_le_right (u : ℝ) (b - a)]⟩⟩
  have hq : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q₂ u = β (a + u) := fun u hu => by
    show β (a + min (u : ℝ) (b - a)) = _
    rw [min_eq_left hu]
  have hvis : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u ∈ half → q₂ u = S (q.2 u) := by
    rintro u hu ⟨z, hz, e⟩
    have h1 : F (q₂ u) = F (pt (realMobius p m r s z)) := by
      rw [hq u hu, H'.lift _ (hI u hu), ← hc u hu, ← e]
      show G (pt z) = _
      rw [l z hz, l' _ (hM z hz), hE hz]; rfl
    have h2 : pt (realMobius p m r s z) ∈ half := ⟨_, hM z hz, rfl⟩
    have h3 : q₂ u ∈ closure half := by rw [hq u hu, ← H'.onto]; exact mem_image_of_mem _ (hI u hu)
    have h4 : q₂ u ∈ half := by
      by_contra hn
      exact Pf.S19_N19_U.chart_outside hG1' hpole h3 hn (h1 ▸ hG1'.1.2.2.1.mapsTo h2)
    rw [← e]
    exact (hG1'.1.2.2.1.injOn h4 h2 h1).trans (hS z hz).symm
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a ↔ u ≤ (b - a).toNNReal := fun u => (Real.le_toNNReal_iff_coe_le hab).symm
  have hall : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q₂ u = S (q.2 u) := fun u hu => by
    have h1 : leb {u : ℝ≥0 | u ≤ (b - a).toNNReal ∧ u ∉ {u | q.2 u ∈ half}} = 0 := by
      have h2 := H.bdry
      simp only [hle] at h2
      exact h2
    exact closure_minimal (fun w hw => hvis w ((hle w).2 hw.2) hw.1)
      (isClosed_eq q₂.continuous (S.continuous.comp q.2.continuous)) (S26DU.dense_times (Real.toNNReal_pos.2 (sub_pos.2 H.lt)) h1 ((hle u).1 hu))
  have h0' : S pole = pole := by
    have h1 : (((0 : ℝ≥0) : ℝ)) ≤ b - a := by simpa using hab
    have := hall 0 h1
    rwa [hq 0 h1, H.start, NNReal.coe_zero, add_zero, h0, eq_comm] at this
  obtain ⟨c, t, hc0, hA⟩ := S26DU.affine_of_pole hdet hS h0'
  have hSA : ∀ x ∈ closure half, S x = S26B.affH c t hc0 x := fun x hx => by
    refine closure_minimal ?_ (isClosed_eq S.continuous (S26B.affH c t hc0).continuous) hx
    rintro _ ⟨z, hz, rfl⟩
    exact hA z hz
  refine ⟨c, t, hc0, fun u hu => ?_, ?_⟩
  · rw [← hq u hu, hall u hu, hSA _ (H.onto ▸ mem_image_of_mem _ hu)]
  have hAM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z = chart c t z := fun z hz =>
    OnePoint.coe_injective ((hS z hz).symm.trans (hA z hz))
  have hconf : Conf (localCoord F) hWin ⊤ := ⟨k'.1, k'.2.injOn, fun _ _ => trivial⟩
  have hE' : EqOn (localCoord G) (localCoord F ∘ realMobius p m r s) (points hWin) := hE
  have hd := hE'.deriv hWin.isOpen
  rw [← S34J1.chg_eqOn (γ := γ) (fun z hz => hAM z hz) g, hf, H'.field, chg_comp γ hconf (S34J1.conf_mob hdet)]
  exact N21_2Fin.pullAdd_congr_window h hE' fun z hz => by simp only [corr, hd hz]

theorem affH_real {k t : ℝ} (hk : 0 < k) (x : ℝ) : S26B.affH k t hk (realPt x) = realPt (k * x + t) := by
  show S26B.affH k t hk (pt (x : ℂ)) = _
  rw [S26B.affH_pt]
  exact congrArg pt (by simp [chart])

/-- **The length from a point of the positive ray to the root**, in the chart `z ↦ k z + t` and in units `1/ρ`. The length need not be known to exist at the
image of `0`; it is enough that the word `rootLen` is not the default value there. -/
theorem tail_len (hγ : γ ∈ Ioo 0 2) (H : EdgeEvent γ {0}ᶜ g) {k t ρ : ℝ} (hk : 0 < k) (hρ : 0 < ρ)
    (hne : rootLen γ (chg γ hWin (chart k t) (shift g (2 / γ * Real.log ρ))) ≠ 0) {x : ℝ} (hx : 0 < k * x + t) :
    rootLen γ (chg γ hWin (chart k t) (shift g (2 / γ * Real.log ρ))) (Ioi x) = ENNReal.ofReal ρ * bankLen γ g .right (Ioi (k * x + t)) := by
  set g' := shift g (2 / γ * Real.log ρ) with hg'
  have h1 := S33P1.aff_event hγ isOpen_compl_singleton (shift_edge H (2 / γ * Real.log ρ)) t hk
  set f := chg γ hWin (chart k t) g' with hf
  have e0 : chg γ hWin (affChart k t) g' = f := rfl
  rw [e0] at h1
  obtain ⟨h1, h2⟩ := h1
  set I : Set ℝ := (fun x => k * x + t) ⁻¹' {0}ᶜ with hI
  have h3 : QuantumZipper.IsVagueLimitOnR univ (edgeSeq γ f) (rootLen γ f) := by
    rw [edgeSeq_half]; exact S13P1.limit_of_ne fun _ => hne
  have h4 : edgeLen γ I f = (rootLen γ f).restrict I :=
    Vg.unique (isOpen_compl_singleton.preimage (by fun_prop)) h1.lim (Vg.restrict h3 (isOpen_compl_singleton.preimage (by fun_prop)) (subset_univ _))
  have h5 : Ioi x ⊆ I := fun y (hy : x < y) => by
    have : k * x < k * y := mul_lt_mul_of_pos_left hy hk
    show k * y + t ≠ 0
    linarith
  have h6 : edgeLen γ {0}ᶜ g' = ENNReal.ofReal ρ • edgeLen γ {0}ᶜ g := by
    have h7 := vague_smul (edgeSeq_shift (c := 2 / γ * Real.log ρ)) H.lim.1 H.lim.2.1 H.lim.2.2
    have h8 : Real.exp (γ / 2 * (2 / γ * Real.log ρ)) = ρ := by
      have := hγ.1.ne'
      rw [← mul_assoc, show γ / 2 * (2 / γ) = 1 by field_simp, one_mul, Real.exp_log hρ]
    rw [h8] at h7
    exact Vg.unique isOpen_compl_singleton (edgeLen_spec h7) h7
  have h9 : rootLen γ f (Ioi x) = edgeLen γ I f (Ioi x) := by
    rw [h4, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.2 h5]
  rw [h9, h2, Measure.map_apply (by fun_prop) measurableSet_Ioi, h6, Measure.smul_apply, smul_eq_mul]
  congr 1
  have h10 : (fun y : ℝ => (y - t) / k) ⁻¹' Ioi x = Ioi (k * x + t) := by
    ext y
    simp only [mem_preimage, mem_Ioi, lt_div_iff₀ hk]
    constructor <;> intro h <;> linarith
  rw [h10, edgeLen_half, bankLen, Measure.restrict_apply measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hx.le),
    Measure.map_apply (by fun_prop) measurableSet_Ioi]
  show qLenOn γ {0}ᶜ g _ = qLenOn γ {0}ᶜ g _
  congr 1
  ext y
  simp [Side.sign]

/-- **A list of the half with fine fields of good length.** The proof of `S26B.ae_half_fine`, with one property more. -/
theorem ae_half_good (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) : ∀ᵐ x ∂P, ∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r ∧
      ∀ i l p, r i = some (l, p) → S26B.Fine γ p.1 ∧ EdgeEvent γ {0}ᶜ p.1 := by
  have := hC.prob
  obtain ⟨r, hrm, hr, hlaw⟩ := MoT.Sfc.prop19_1 γ hγ P h ξ hC a
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hrm e)
  have : IsProbabilityMeasure (halfLaw γ) := by
    unfold halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  have hmap : P.map (fun x => beads γ (r e x)) = halfLaw γ := by
    cases e
    · have h1 := congrArg (Measure.map Prod.fst) hlaw
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hm _).prodMk (hm _)), Measure.map_fst_prod, measure_univ, one_smul] at h1
    · have h1 := congrArg (Measure.map Prod.snd) hlaw
      rwa [AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hm _).prodMk (hm _)), Measure.map_snd_prod, measure_univ, one_smul] at h1
  have hW : 0 < 2 - γ ^ 2 / 2 := by nlinarith [hγ.1, hγ.2]
  have h1 := S26B.ae_rep hγ hW (fillLaw γ) ((S22C1.ae_forget γ _ (fillLaw γ) (S26B.ae_wedge (W := 2 - γ ^ 2 / 2) hγ)).and
    (S22C1.ae_forget γ _ (fillLaw γ) (S16C3B.ae_good (W := 2 - γ ^ 2 / 2) hγ)))
  change ∀ᵐ x ∂halfLaw γ, _ at h1
  rw [← hmap] at h1
  filter_upwards [hr, ae_of_ae_map (hm e) h1] with x h2 ⟨s, ⟨hs, hs'⟩, he⟩
  refine ⟨r e x, h2 e, fun i l p hi => ?_⟩
  obtain ⟨j, l', q, b, hj, hb, hp⟩ := S26B.entry_of_beads he hi
  have hj' : forget s j = some (l', q.1) := by simp [forget, RawChain.map, hj]
  rw [hp]
  have h3 := ((hs' j l' q.1 hj').dil hγ hb).1
  exact ⟨((hs j l' q.1 hj').dil hγ hb).1, ⟨h3.lim, h3.bands⟩⟩

end MoT.S26TR13
