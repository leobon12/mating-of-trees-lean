import IGBlueprint.Lib.N36_3Pair
import MoT.S26BB
import MoT.S26BD
import MoT.S22C1
import MoT.S23BR

/-!
# 26.B: every bead of the future half has its timed disk, in both orders and at all scales

A gap of the simultaneous minima is the traversal interval `[a,b]` of a bead (22.C1, `gap_bead`); the bead is
the interior of `η [a,b]` (`region_eq`, from 23.T2 and the disjoint intervals of the beads); its block and the timed lift (19.N19.3) read
the curve in the chart with the first point at `0` and the last at `∞` (`bead_lift`). For the reversed order `∞` is already the root; for the order
of the curve the chart is turned by `z ↦ -1/z`. Then the median chart (`Lift.timed`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S26B

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.SkB MoT.Pf.S24_N10
open MoT.S22C1 (occ op cl Res read_times read_ivl)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {β : ℕ → ℝ → Sph}

/-- **A gap of the simultaneous minima is the traversal interval of a bead.** -/
theorem gap_bead (H : S22C1.Half γ h η Z 0 .right r V F β) (hk : 2 < γ ^ 2) {a b : ℝ≥0} (hg : IsGap (simMin fun u : ℝ≥0 => Z u) a b) :
    ∃ n ∈ occ r, op η 0 .right V n = a ∧ cl η 0 .right V n = b := by
  have e : simMin (fun u : ℝ≥0 => Z u) = simMin (S22C1.half Z 0 .right) := by
    have h1 : ∀ u : ℝ≥0, S22C1.half Z 0 .right u = Z u - Z 0 := fun u => by
      show Z (0 + 1 * u) - Z 0 = _
      rw [zero_add, one_mul]
    ext t
    refine forall₂_congr fun s _ => ?_
    rw [h1, h1]
    simp only [Prod.fst_sub, Prod.snd_sub, sub_le_sub_iff_right]
  have hR : ∀ t : ℝ≥0, t ∈ simMin (fun u : ℝ≥0 => Z u) ↔ (t : ℝ) ∈ Res (occ r) (op η 0 .right V) (cl η 0 .right V) := fun t => by
    rw [e]; exact H.simMin_iff hk t
  have HI := read_ivl H.read hk
  obtain ⟨t, h1, h2⟩ := exists_between hg.lt
  have h3 := hg.empty t ⟨h1, h2⟩
  rw [hR] at h3
  simp only [Res, mem_ofPred_eq, not_and, not_forall, not_not] at h3
  obtain ⟨n, hn, h4, h5⟩ := h3 t.2
  have h1' : (a : ℝ) < t := h1
  have h2' : (t : ℝ) < b := h2
  have ha : (a : ℝ) ≤ op η 0 .right V n := not_lt.1 fun h' => ((hR a).1 hg.left).2 n hn ⟨h', h1'.trans h5⟩
  have hb : cl η 0 .right V n ≤ b := not_lt.1 fun h' => ((hR b).1 hg.right).2 n hn ⟨h4.trans h2', h'⟩
  refine ⟨n, hn, ?_, ?_⟩
  · by_contra hne
    have h6 := HI.opening hn
    exact hg.empty ⟨_, h6.1⟩ ⟨NNReal.coe_lt_coe.1 (lt_of_le_of_ne ha (Ne.symm hne)), NNReal.coe_lt_coe.1 (h4.trans h2')⟩ ((hR _).2 h6)
  · by_contra hne
    have h6 := HI.closing hn
    exact hg.empty ⟨_, h6.1⟩ ⟨NNReal.coe_lt_coe.1 (h1'.trans h5), NNReal.coe_lt_coe.1 (lt_of_le_of_ne hb hne)⟩ ((hR _).2 h6)

theorem out_eq (u : ℝ) : outPath η 0 .right u = pt (η.η u) := by
  show pt (η.η (0 + 1 * u)) = _
  rw [zero_add, one_mul]

/-- **The bead is the interior of the image of its interval.** -/
theorem region_eq (H : S22C1.Half γ h η Z 0 .right r V F β) (hk : 2 < γ ^ 2) {n : ℕ} (hn : n ∈ occ r) {a b : ℝ} (ha0 : 0 ≤ a)
    (ha : op η 0 .right V n = a) (hb : cl η 0 .right V n = b) (hT : interior (η.interval a b) = (past η a ∪ future η b)ᶜ)
    (hT0 : interior (future η 0) = (past η 0)ᶜ) : onSphere (win (η.interval a b)) = V n := by
  have hvis : ∀ m ∈ occ r, ∀ u, pt (η.η u) ∈ V m → u ∈ Ioo (op η 0 .right V m) (cl η 0 .right V m) := fun m hm u hu => by
    rw [← S22C1.read_int H.read hk hm]
    exact H.read.visits m hm (show outPath η 0 .right u ∈ V m by rwa [out_eq])
  have hopen : IsOpen (openHalf η 0 .right) := OnePoint.isOpenMap_coe _ (win (halfImage η 0 .right)).isOpen
  have hcomp := H.occ_comp hk hn
  refine Subset.antisymm ?_ fun p hp => ?_
  · rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ interior (η.interval a b) := hw
    obtain ⟨u, hu, rfl⟩ := interior_subset hw'
    rw [hT] at hw'
    have h1 : η.η u ∉ past η 0 := fun ⟨v, hv, e⟩ => hw' (Or.inl ⟨v, le_trans hv ha0, e⟩)
    have h2 : pt (η.η u) ∈ openHalf η 0 .right := ⟨_, show η.η u ∈ interior (future η 0) from hT0 ▸ h1, rfl⟩
    obtain ⟨m, hm, hVm⟩ := H.comp_occ hk ⟨_, h2, rfl⟩
    have h3 : pt (η.η u) ∈ V m := hVm ▸ mem_connectedComponentIn h2
    by_cases hmn : m = n
    · exact hmn ▸ h3
    · exfalso
      have h4 := hvis m hm u h3
      have h5 := (H.read.disjoint m n hm hn hmn)
      rw [(read_times H.read hk hm).2.2, (read_times H.read hk hn).2.2, ha, hb] at h5
      exact disjoint_left.1 h5 (Ioo_subset_Icc_self h4) hu
  · have hVo : IsOpen (V n) := N79_1RulHld.isOpen_comp hopen hcomp
    have hsub : pt ⁻¹' V n ⊆ η.interval a b := fun w hw => by
      obtain ⟨z, -, hz⟩ := hcomp
      have h1 : pt w ∈ openHalf η 0 .right := connectedComponentIn_subset _ z (hz ▸ hw)
      obtain ⟨w', hw', e⟩ := h1
      obtain rfl : w' = w := OnePoint.coe_injective e
      obtain ⟨u, -, rfl⟩ : w' ∈ future η 0 := interior_subset (show w' ∈ interior (future η 0) from hw')
      have := hvis n hn u hw
      rw [ha, hb] at this
      exact ⟨u, Ioo_subset_Icc_self this, rfl⟩
    have hpole := S22C1.comp_pole hcomp
    induction p using OnePoint.rec with
    | infty => exact absurd hp hpole
    | coe w => exact ⟨w, interior_maximal hsub (hVo.preimage OnePoint.continuous_coe) hp, rfl⟩

/-- **The bead in the chart of its block**: first point `0`, last point `∞`. -/
theorem bead_lift (H : S22C1.Half γ h η Z 0 .right r V F β) (hk : 2 < γ ^ 2) {n : ℕ} {l : ℝ} {p : Dec hWin 1} (hp : r n = some (l, p)) {a b : ℝ}
    (hab : a < b) (ha : op η 0 .right V n = a) (hb : cl η 0 .right V n = b) (hV : onSphere (win (η.interval a b)) = V n)
    (hG : Sk03.AreaGood γ p.1) : Lift γ h η a b (F n) p.1 (β n) ∧ β n a = pt 0 ∧ β n b = pole := by
  have hn : n ∈ occ r := by show (r n).isSome; rw [hp]; rfl
  have L := (H.lift.entry n l p hp).2
  have hI : beadTimes η 0 .right (V n) = Icc a b := by rw [(read_times H.read hk hn).2.2, ha, hb]
  obtain ⟨x, y, hF⟩ := L.chart
  have hc := L.cont
  have hm := L.maps
  have ho := H.read.opening n hn
  have he := H.read.closing n hn
  have hf := H.read.full n hn
  have hin := H.read.inside n hn
  have hcl := H.read.clock n l p hp
  rw [hI] at hc hm ho he hf hin hcl
  have hA : β n a = pt 0 := (ho a ⟨le_rfl, hab.le⟩).2 (isLeast_Icc hab.le)
  have hB : β n b = pole := (he b ⟨hab.le, le_rfl⟩).2 (isGreatest_Icc hab.le)
  refine ⟨⟨hab, hV ▸ hF.1, L.field, hG, hc, fun u hu => ?_, ?_, fun S hS hSm => ?_, ?_⟩, hA, hB⟩
  · rw [(hm u hu).2, out_eq]
  · have h1 : pole ∈ β n '' Icc a b := ⟨b, ⟨hab.le, le_rfl⟩, hB⟩
    rw [← hf, insert_eq_of_mem h1]
  · have hv : AEMeasurable (fun u => value (β n u)) (volume.restrict (Icc a b)) :=
      N34_4.OfChordMeas.measurable_value.comp_aemeasurable (hc.aemeasurable measurableSet_Icc)
    rw [hcl, Measure.map_apply_of_aemeasurable hv hSm, Measure.restrict_apply₀' measurableSet_Icc.nullMeasurableSet]
    congr 1
    ext u
    rw [mem_inter_iff, and_comm]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨z, hz, e⟩
      show value (β n u) ∈ S
      rw [← e]; exact hz
    · intro (hz : value (β n u) ∈ S)
      refine ⟨_, hz, ?_⟩
      generalize β n u = q at hz
      induction q using OnePoint.rec with
      | infty => exact absurd (show (0 : ℝ) < (0 : ℂ).im from hS hz) (by simp)
      | coe z => rfl
  · refine measure_mono_null (t := Icc a b \ outPath η 0 .right ⁻¹' V n) (fun u hu => ?_) hin
    refine ⟨hu.1, fun h' => ?_⟩
    have h1 := hm u hu.1
    exact Pf.S19_N19_U.chart_outside hF.1 (S22C1.comp_pole (H.occ_comp hk hn)) h1.1 hu.2 (h1.2 ▸ h')

/-- A multiple of an area measure. -/
theorem half_smul {m : Measure ℂ} (hm : IsHalfArea m) {k : ℝ≥0∞} (h0 : k ≠ 0) (h1 : k ≠ ⊤) : IsHalfArea (k • m) := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := hm
  refine ⟨⟨?_⟩, ?_, fun B hB ho hn => ?_, fun c => ?_, fun c => ?_⟩
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top h1.lt_top (measure_lt_top m _)
  · rw [Measure.smul_apply, a2, smul_zero]
  · rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_pos h0 (a3 B hB ho hn).ne'
  · rw [Measure.smul_apply, a4, smul_zero]
  · rw [Measure.smul_apply, a5, smul_zero]

theorem Lift.finite {c : Contour} {A B : ℝ} {G : SphereMap} {g : HField} {b : ℝ → Sph} (H : Lift γ h c A B G g b) : IsFiniteMeasure (qArea γ g) := by
  refine ⟨?_⟩
  rw [← measure_inter_conull (s := univ) (t := points hWin) H.good.lim.1, univ_inter, ← H.occ _ subset_rfl hWin.isOpen.measurableSet]
  exact (measure_mono fun u hu => hu.1).trans_lt (measure_Icc_lt_top (a := A) (b := B))

/-- **One interval**, once it is read with the right end at `∞`. -/
theorem Lift.finish (hγ : γ ∈ Ioo 0 2) {a b : ℝ} {G : SphereMap} {g : HField} {d : ℝ → Sph} (H : Lift γ h η a b G g d) (hf : Fine γ g) (e : Side) {q : ℝ}
    (hq : 0 < q) (h0 : d (e.select b a) = pole) (h1 : d (e.select a b) ∈ frontier IGBlueprint.half) (ho : ∀ᵐ t : ℝ, η.η ⁻¹' {η.η t} = {t}) :
    ∃ q', IsTimedDisk γ (scaleF γ q h) (turnC e q η) (e.select (-(q ^ 2 * b)) (q ^ 2 * a)) (e.select (-(q ^ 2 * a)) (q ^ 2 * b)) q' ∧
      DiskCurve (q ^ 2 * (b - a)) 0 (q ^ 2 * (b - a)) q'.curve := by
  have h2 : 0 < q ^ 2 := by positivity
  have e1 : e.sign * e.select (-(q ^ 2 * b)) (q ^ 2 * a) / q ^ 2 = e.select b a := by
    cases e
    · show -1 * -(q ^ 2 * b) / q ^ 2 = b
      field_simp
    · show 1 * (q ^ 2 * a) / q ^ 2 = a
      field_simp
  have e2 : e.sign * e.select (-(q ^ 2 * a)) (q ^ 2 * b) / q ^ 2 = e.select a b := by
    cases e
    · show -1 * -(q ^ 2 * a) / q ^ 2 = a
      field_simp
    · show 1 * (q ^ 2 * b) / q ^ 2 = b
      field_simp
  have e3 : e.select (-(q ^ 2 * a)) (q ^ 2 * b) - e.select (-(q ^ 2 * b)) (q ^ 2 * a) = q ^ 2 * (b - a) := by
    cases e
    · show -(q ^ 2 * a) - -(q ^ 2 * b) = _
      ring
    · show q ^ 2 * b - q ^ 2 * a = _
      ring
  have hA : qArea γ (shift g (2 / γ * Real.log q)) = ENNReal.ofReal (q ^ 2) • qArea γ g := by
    ext B -
    rw [(S09D2.area_shift hγ H.good _ B).2, exp_scale hγ.1 hq]; rfl
  have hh : IsHalfArea (qArea γ (shift g (2 / γ * Real.log q))) := by
    rw [hA]; exact half_smul (hf.half H.finite) (ENNReal.ofReal_pos.2 h2).ne' ENNReal.ofReal_ne_top
  obtain ⟨q', hq'⟩ := (H.turn hγ e hq).timed hγ (by show d _ = _; rw [e1, h0]) (by show d _ ∈ _; rw [e2]; exact h1) hh
  refine ⟨q', hq', ?_⟩
  have ho' : ∀ᵐ t : ℝ, (turnC e q η).η ⁻¹' {(turnC e q η).η t} = {t} := by
    have h3 : volume {t : ℝ | e.sign * t / q ^ 2 ∈ {u | ¬ η.η ⁻¹' {η.η u} = {u}}} = 0 := by
      rw [volume_time e hq, ae_iff.1 ho, mul_zero]
    filter_upwards [compl_mem_ae_iff.2 h3] with t ht
    have ht' : η.η ⁻¹' {η.η (e.sign * t / q ^ 2)} = {e.sign * t / q ^ 2} := not_not.1 ht
    ext s
    constructor
    · intro (hs : η.η (e.sign * s / q ^ 2) = η.η (e.sign * t / q ^ 2))
      have h4 : e.sign * s / q ^ 2 ∈ η.η ⁻¹' {η.η (e.sign * t / q ^ 2)} := hs
      rw [ht'] at h4
      have h5 : e.sign * s = e.sign * t := (div_left_inj' h2.ne').1 h4
      have h6 := congrArg (fun v => e.sign * v) h5
      show s = t
      simpa only [sign_mul] using h6
    · rintro rfl; rfl
  have := diskCurve hq' ho'
  rwa [e3] at this

/-- `0` and `∞` are boundary points. -/
theorem ends_frontier : pt 0 ∈ frontier IGBlueprint.half ∧ pole ∈ frontier IGBlueprint.half := by
  have ho : IsOpen IGBlueprint.half := OnePoint.isOpenMap_coe _ hWin.isOpen
  rw [ho.frontier_eq]
  refine ⟨⟨by have := N9_8.realPt_mem_closure_half 0; rwa [show realPt 0 = pt 0 from congrArg pt Complex.ofReal_zero] at this, ?_⟩, N17_2Chart.pole_mem, ?_⟩
  · rintro ⟨z, hz, e⟩
    obtain rfl : z = 0 := OnePoint.coe_injective e
    exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)
  · rintro ⟨z, -, e⟩; exact OnePoint.coe_ne_infty z e

/-- **26.B.** -/
theorem n26_B : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ a b : ℝ≥0, IsGap (simMin (futPath γ (h x) η)) a b → ∀ (e : Side) (c : ℝ), 0 < c →
        ∃ q, IsTimedDisk γ (scaleF γ c (h x)) (turnC e c η) (e.select (-(c ^ 2 * b)) (c ^ 2 * a)) (e.select (-(c ^ 2 * a)) (c ^ 2 * b)) q ∧
          DiskCurve (c ^ 2 * (b - a)) 0 (c ^ 2 * (b - a)) q.curve := by
  intro γ hγ Ω _ P h ξ hC
  have hγ0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have hγ' : γ ∈ Ioo 0 2 := ⟨hγ0, hγ.2⟩
  have hk : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  filter_upwards [S22C1.ae_half hγ' hC 0 .right, ae_half_fine hγ' hC 0 .right, MoT.S23BR.n23_T2 γ hγ' P h ξ hC,
    Pf.S17_N17_3.n17_3_area γ hγ' P h ξ hC, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC] with x ⟨_, hL, hH⟩ ⟨r, hr, hfine⟩ hT hA hQ
  obtain ⟨V, F, β, hl⟩ := exists_halfLift hL hr
  have H := hH _ _ _ _ hl
  intro η a b hg e q hq
  -- almost every time is the only visit
  have ho : ∀ᵐ t : ℝ, η.η ⁻¹' {η.η t} = {t} := by
    have h1 : ∀ᵐ z ∂volume.map η.η, ¬ (η.η ⁻¹' {z}).Nontrivial := by
      rw [← hA.1, ae_iff]; simpa only [not_not] using hA.2.2.1
    filter_upwards [ae_of_ae_map hQ.2.1.1.measurable.aemeasurable h1] with t ht
    exact (not_nontrivial_iff.1 ht).eq_singleton_of_mem rfl
  obtain ⟨n, hn, ha, hb⟩ := gap_bead H hk hg
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  have hab : (a : ℝ) < b := hg.lt
  have hV := region_eq H hk hn a.2 ha hb (hT.1 a b hab).2.2.2.2.1 (hT.2 0).2.2.2.1
  have hf := hfine n l p hp
  obtain ⟨L, hA0, hB0⟩ := bead_lift H hk hp hab ha hb hV hf.1.good
  cases e
  · exact L.finish hγ' hf.1 .left hq hB0 (by show β n a ∈ _; rw [hA0]; exact ends_frontier.1) ho
  · have L' := L.change hγ' N36_3.exchangeHomeo conf_turn.diff ?_ fun z hz => ?_
    · refine L'.finish hγ' hf.2 .right hq ?_ ?_ ho
      · show exchange (β n a) = pole
        rw [hA0, N33_1Fin.exchange_zero]
      · show exchange (β n b) ∈ _
        rw [hB0, N33_1Fin.exchange_pole]; exact ends_frontier.1
    · exact QuantumZipper.CA.bijOn_realMobius_H (by norm_num)
    · have hz0 : z ≠ 0 := by rintro rfl; exact absurd (show (0 : ℝ) < (0 : ℂ).im from hz) (by simp)
      show exchange (pt z) = _
      rw [N33_1Fin.exchange_pt hz0, turn_eq]

end MoT.S26B
