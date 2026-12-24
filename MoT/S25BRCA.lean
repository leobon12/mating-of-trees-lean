import MoT.Sk25Test
import MoT.S25FL11B

/-!
# Bridge for `S25BRC.n25_Fl2_beads`, part A: chord and filling in every scale

Here the clauses of our form which do not
speak of time are carried to all charts `z ↦ s z`.

* `singleBirths_dl`, `collapse_dl`: births and the clock of the collapse with its flats, under a dilation.
* `Good`, `ae_good`: almost surely the paired filling has all untimed clauses of `S25BRC.n25_Fl2_beads`, in every scale.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S25BRC

open MoT.Sec25Comp MoT.Sk25 MoT.S35J3 MoT.S25FL11

variable {s : ℝ≥0} {Γ A : Curve} {V : Region} {T : ℝ → ℝ}

/-- The components of a dilated chord are born once, one at a time. -/
theorem singleBirths_dl (hs : 0 < s) (hΓ : Γ.start ≠ Γ.finish) (h : Γ.singleBirths) : (Γ.map (dilation s)).singleBirths := by
  have hΓ' : (Γ.map (dilation s)).start ≠ (Γ.map (dilation s)).finish := by
    rw [start_dl hs, finish_dl hs]; exact fun e => hΓ (dinj hs e)
  obtain ⟨φ, hφ⟩ := exists_ck hs hΓ
  obtain ⟨ψ, hψ⟩ := exists_ck (inv_pos.2 hs) hΓ'
  have back : ∀ {U : Region} {t : ℝ}, (Γ.map (dilation s)).born U t → Γ.born (dilation (s⁻¹ : ℝ≥0) '' U) (ψ t) := fun hb => by
    have := born_dl (inv_pos.2 hs) hψ hb
    rwa [map_back hs] at this
  refine ⟨fun V hV => ?_, fun U V t hU hV => ?_⟩
  · obtain ⟨V₀, hV₀, rfl⟩ := faces_dl_inv hs hV
    obtain ⟨t, ht, -⟩ := h.1 V₀ hV₀
    refine ⟨φ t, born_dl hs hφ ht, fun r hr => ?_⟩
    have h1 := (h.1 _ (back hr).2.1).unique (back hr) (back (born_dl hs hφ ht))
    exact hψ.mono.injOn (Ioo_subset_Icc_self hr.1) (Ioo_subset_Icc_self (born_dl hs hφ ht).1) h1
  · exact (dinj (inv_pos.2 hs)).image_injective (h.2 _ _ _ (back hU) (back hV))

theorem survivor_dl (hs : 0 < s) (hA : A.trace ⊆ closure half) {φ : ℝ → ℝ} (h : Ck s A φ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (A.map (dilation s)).survivor half pole (φ t) = dilation s '' A.survivor half pole t := by
  have h1 := h.part 0 t le_rfl ht.1 ht.2
  rw [h.clk.zero] at h1
  have h2 := Lib.N36_2Fin.Phy.active_map (dcont hs).continuousOn (dinj hs).injOn (Lib.N36_2Fin.Phy.past_half hA ht)
    Lib.N4_5.pole_mem_closure_half
  rw [dil_halfS hs] at h2
  unfold Curve.survivor
  rw [h1, trace_dl hs]
  exact h2

theorem firstLast_dl (hs : 0 < s) {φ : ℝ → ℝ} (h : Ck s A φ) (hne : (A.inRegion V).Nonempty) :
    (A.map (dilation s)).firstIn (dilation s '' V) = φ (A.firstIn V) ∧ (A.map (dilation s)).lastIn (dilation s '' V) = φ (A.lastIn V) ∧
      A.firstIn V ∈ Icc (0 : ℝ) 1 ∧ A.lastIn V ∈ Icc (0 : ℝ) 1 := by
  have hsub : A.inRegion V ⊆ Icc 0 1 := fun _ ht => ht.1
  have hb : BddBelow (A.inRegion V) := ⟨0, fun _ ht => (hsub ht).1⟩
  have ha : BddAbove (A.inRegion V) := ⟨1, fun _ ht => (hsub ht).2⟩
  have hcl : closure (A.inRegion V) ⊆ Icc 0 1 := closure_minimal hsub isClosed_Icc
  have mi := hcl (csInf_mem_closure hne hb)
  have ms := hcl (csSup_mem_closure hne ha)
  unfold Curve.firstIn Curve.lastIn
  rw [inRegion_dl hs h]
  exact ⟨(MonotoneOn.map_csInf_of_continuousWithinAt ((h.clk.cont _ mi).mono hsub) (h.clk.mono.mono hsub) hne hb).symm,
    (MonotoneOn.map_csSup_of_continuousWithinAt ((h.clk.cont _ ms).mono hsub) (h.clk.mono.mono hsub) hne ha).symm, mi, ms⟩

/-- **The collapse with its flats, dilated**: the clock is `ψ ∘ T ∘ φ⁻¹`. -/
theorem collapse_dl (hs : 0 < s) (hΓ : Γ.start ≠ Γ.finish) (hA : A.start ≠ A.finish) (htr : A.trace ⊆ closure half)
    (hT : A.collapse half pole Γ T) (hne : ∀ V ∈ Γ.faces, (A.inRegion V).Nonempty)
    (hb : ∀ V ∈ Γ.faces, ∃ t, Γ.born V t ∧ ∀ r ∈ unitInterval, T r = t ↔ r ∈ Icc (A.firstIn V) (A.lastIn V)) :
    ∃ T', (A.map (dilation s)).collapse half pole (Γ.map (dilation s)) T' ∧ ∀ V ∈ (Γ.map (dilation s)).faces, ∃ t,
      (Γ.map (dilation s)).born V t ∧ ∀ r ∈ unitInterval, T' r = t ↔
        r ∈ Icc ((A.map (dilation s)).firstIn V) ((A.map (dilation s)).lastIn V) := by
  have htr' : Γ.trace ⊆ closure half := (Lib.N36_2Fin.Phy.collapse_trace hT).trans htr
  obtain ⟨φ, hφ⟩ := exists_ck hs hA
  obtain ⟨ψ, hψ⟩ := exists_ck hs hΓ
  obtain ⟨⟨hTc, hTm, hTi⟩, e1, e2, H⟩ := hT
  have hTI : MapsTo T (Icc 0 1) (Icc 0 1) := fun r hr => hTi.subset (mem_image_of_mem T hr)
  obtain ⟨hσ, hσe⟩ := hφ.clk.inv hφ.mono
  set σ := Function.invFunOn φ (Icc 0 1) with hσd
  have hσφ : ∀ r ∈ Icc (0 : ℝ) 1, σ (φ r) = r := fun r hr => hφ.mono.injOn.leftInvOn_invFunOn hr
  have hval : ∀ r ∈ Icc (0 : ℝ) 1, (ψ ∘ T ∘ σ) (φ r) = ψ (T r) := fun r hr => by simp only [Function.comp_apply, hσφ r hr]
  have hinj : ∀ r ∈ Icc (0 : ℝ) 1, ∀ q ∈ Icc (0 : ℝ) 1, ψ (T r) = ψ (T q) ↔ T r = T q := fun r hr q hq =>
    hψ.mono.injOn.eq_iff (hTI hr) (hTI hq)
  refine ⟨ψ ∘ T ∘ σ, ⟨⟨hψ.clk.cont.comp (hTc.comp hσ.cont hσ.maps) (hTI.comp hσ.maps),
      fun a ha b hb' hab => hψ.clk.mono (hTI (hσ.maps ha)) (hTI (hσ.maps hb')) (hTm (hσ.maps ha) (hσ.maps hb') (hσ.mono ha hb' hab)), ?_⟩,
      by rw [finish_dl hs, e1]; rfl, by rw [finish_dl hs, e2]; rfl, fun r' hr' => ?_⟩, fun V hV => ?_⟩
  · refine Subset.antisymm (by rintro _ ⟨r, hr, rfl⟩; exact hψ.clk.maps (hTI (hσ.maps hr))) fun q hq => ?_
    obtain ⟨q', hq', rfl⟩ := hψ.clk.surj hq
    have h1 : q' ∈ T '' unitInterval := hTi.symm ▸ hq'
    obtain ⟨r, hr, rfl⟩ := h1
    exact ⟨φ r, hφ.clk.maps hr, hval r hr⟩
  · obtain ⟨r, hr, rfl⟩ := hφ.clk.surj hr'
    rw [hval r hr]
    refine ⟨?_, fun hn => ?_, fun q' hq' => ?_⟩
    · rw [survivor_dl hs htr hφ hr, survivor_dl hs htr' hψ (hTI hr), (H r hr).1]
    · rw [hφ.run r hr, hψ.run _ (hTI hr)]
      refine congrArg _ ((H r hr).2.1 ?_)
      rintro ⟨a, ha, b, hb', h1, h2, h3⟩
      exact hn ⟨φ a, hφ.clk.maps ha, φ b, hφ.clk.maps hb', hφ.mono ha hr h1, hφ.mono hr hb' h2, by rw [hval a ha, hval b hb', h3]⟩
    · obtain ⟨q, hq, rfl⟩ := hφ.clk.surj hq'
      rw [hval q hq, hinj r hr q hq, (H r hr).2.2 q hq, survivor_dl hs htr hφ hr, survivor_dl hs htr hφ hq,
        (dinj hs).image_injective.eq_iff]
  · obtain ⟨V₀, hV₀, rfl⟩ := faces_dl_inv hs hV
    obtain ⟨t, ht, hfl⟩ := hb V₀ hV₀
    obtain ⟨f1, f2, f3, f4⟩ := firstLast_dl hs hφ (hne V₀ hV₀)
    refine ⟨ψ t, born_dl hs hψ ht, fun r' hr' => ?_⟩
    obtain ⟨r, hr, rfl⟩ := hφ.clk.surj hr'
    rw [hval r hr, f1, f2, hψ.mono.injOn.eq_iff (hTI hr) (Ioo_subset_Icc_self ht.1), hfl r hr, mem_Icc, mem_Icc,
      hφ.mono.le_iff_le f3 hr, hφ.mono.le_iff_le hr f4]

/-- The clauses of `S25BRC.n25_Fl2_beads` without the timed curve: `A` is the filling, read inwards. -/
def Good (K : ℝ) (A : Curve) : Prop :=
  A.start ≠ A.finish ∧ (chordOf A).start = pt 0 ∧ (chordOf A).finish = pole ∧ (chordOf A).singleBirths ∧
    frontier half ⊆ (chordOf A).trace ∧ A.projectsTo half pole (chordOf A) ∧
    (∃ T, A.collapse half pole (chordOf A) T ∧ ∀ V ∈ (chordOf A).faces, ∃ t, (chordOf A).born V t ∧
      ∀ s ∈ unitInterval, T s = t ↔ s ∈ Icc (A.firstIn V) (A.lastIn V)) ∧
    ∀ V ∈ (chordOf A).faces, ∃ s φ u, IsSwallowed K (chordOf A) A V s φ u

/-- One sample: from the chart at scale one to all scales. -/
theorem good_dl {K : ℝ} (hs : 0 < s) (h0 : Γ.start = pt 0) (h1 : Γ.finish = pole) (hA0 : A.start = pt 0) (hA1 : A.finish = pole)
    (htr : A.trace ⊆ closure half) (hb : Γ.singleBirths) (hf : frontier half ⊆ Γ.trace) (hT : A.collapse half pole Γ T)
    (hall : ∀ V ∈ Γ.faces, (A.inRegion V).Nonempty ∧ ∃ t, Γ.born V t ∧ ∀ r ∈ unitInterval, T r = t ↔ r ∈ Icc (A.firstIn V) (A.lastIn V))
    (hp : (A.map (dilation s)).projectsTo half pole (Γ.map (dilation s)))
    (hsw : ∀ V ∈ (Γ.map (dilation s)).faces, ∃ e φ u, IsSwallowed K (Γ.map (dilation s)) (A.map (dilation s)) V e φ u) :
    Good K (A.map (dilation s)) := by
  have hne : ∀ {B : Curve}, B.start = pt 0 → B.finish = pole → B.start ≠ B.finish := fun h h' => by
    rw [h, h']; exact OnePoint.coe_ne_infty _
  have st : ∀ {B : Curve}, B.start = pt 0 → (B.map (dilation s)).start = pt 0 := fun h => by rw [start_dl hs, h, dil_zero]
  have fi : ∀ {B : Curve}, B.finish = pole → (B.map (dilation s)).finish = pole := fun h => by rw [finish_dl hs, h]; rfl
  unfold Good
  rw [chordOf_eq hp]
  refine ⟨hne (st hA0) (fi hA1), st h0, fi h1, singleBirths_dl hs (hne h0 h1) hb, ?_, hp,
    collapse_dl hs (hne h0 h1) (hne hA0 hA1) htr hT (fun V hV => (hall V hV).1) fun V hV => (hall V hV).2, hsw⟩
  have h2 := (Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)).image_frontier half
  change dilation s '' frontier half = frontier (dilation s '' half) at h2
  rw [dil_halfS hs] at h2
  rw [trace_dl hs, ← h2]
  exact image_mono hf

open scoped Classical in
/-- **Almost surely the paired filling is good in every scale.** From `Pf.S25_Fl1.chordInsertions_pairedFill` and `ae_isBeadComp`,
`S25FL11.ae_comp`, and `S25BRA.n25_Fl2_chord` as the hypothesis `hc`. -/
theorem ae_good (hc : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) (K : ℝ) (hK : narrow K) :
    ∀ᵐ g ∂(criticalPair K).field K, ∀ s : ℝ≥0, 0 < s → Good K ((pairedFill K g).map (dilation s)) := by
  obtain ⟨z, hz⟩ := Lib.N49_2Fin.exists_inHalf
  have hG : FillingGraph K (criticalPair K) (pairedFill K) := (n48_5 K hK).2.1.1.1
  filter_upwards [hc K hK, ae_comp K hK, MoT.Pf.S25_Fl1.chordInsertions_pairedFill K hK z hz, hG.2.2.1,
    Lib.N5_4.ae_graph_geom (by linarith [hK.1]) (Lib.N3_2.ordered_adj (crit K) (crit K)), ae_isBeadComp K hK z hz]
    with g g1 g2 g3 g4 g5 g6 s hs
  obtain ⟨b1, b2, -, b4, T, hT, hall⟩ := g3
  refine good_dl hs g5.1 hT.2.2.1 g4.1 g4.2.1 g4.2.2.2.1.subset b1 b2 hT (fun V hV => ?_) (g1 s hs).1 fun V hV => ?_
  · rw [b4] at hV
    obtain ⟨i, rfl⟩ := hV
    obtain ⟨-, t, h1, -, h2⟩ := hall i
    exact ⟨(g6.2 i).block.1, t, h1, h2⟩
  · obtain ⟨e, φ, u, h, -⟩ := g2 s hs V hV
    exact ⟨e, φ, u, h⟩

end MoT.S25BRC
