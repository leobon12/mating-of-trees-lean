import MoT.S24N1DC
import MoT.S24N1DE
import MoT.S24N1C
import MoT.S24N1DA

/-!
# 24.N1b2: the labels of the beads of the future half are those of a Poisson process

Text 34-potential 48-52.

*Proof.* `R` is the chart of the radial maximum, a Borel function of the bead (part A). `redo` reads from an ordered chain of beads the chain with the labels
`a · lim (number of earlier beads with area > ε) ε^β / K` and the beads in the chart `R`; its point measure does not depend on the list (part B). For the explicit
chain `a · lim` is `a` times the label (4.C2c), and the points are Poisson (parts D, E). By 19.1 the ordered chain of the future half has the same law, so its
point measure is Poisson too. By 24.N1b1 the beads are the gaps of the records, so the counts are those of `GapClock` (part C): the two exponents are equal,
and with `a = Γ(1-β) K` the label is the local time. The value of the index is not used.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N1D

open MoT.Lev MoT.Sk24
open S05M5 (len)

/-- One sample: if the list `r₀` in the charts `R` has the properties `Lists` with the labels `f`, then `f` is the label read from the counts. -/
theorem relabel {γ : ℝ} {R : DBead γ 1 → Dec hWin 1} {G : Set (DBead γ 1)} {K β β' : ℝ} (hK : 0 < K) (hβ' : 0 < β' ∧ β' < 1) {F : Set ℝ≥0}
    {ℓ : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} (hC : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F) (hG : GapClock β' F ℓ) {r₀ : RawChain (Dec hWin 1)}
    (hF : Fine (ar γ R) K β G (r₀.map (DBead.mk γ))) {f : ℕ → ℝ}
    (hL : Lists γ ℓ z fun n => (r₀ n).map fun p => (f n, R (DBead.mk γ p.2)))
    (hf : ∀ n m, (r₀ n).isSome → (r₀ m).isSome → (lab r₀ n < lab r₀ m ↔ f n < f m)) :
    redo (ar γ R) K β (Real.Gamma (1 - β) * K) R (r₀.map (DBead.mk γ)) = fun n => (r₀ n).map fun p => (f n, R (DBead.mk γ p.2)) := by
  set ρ : RawChain (Dec hWin 1) := fun n => (r₀ n).map fun p => (f n, R (DBead.mk γ p.2)) with hρ
  set r := r₀.map (DBead.mk γ) with hr
  have o1 : ∀ n, (r n).isSome ↔ (r₀ n).isSome := fun n => by simp [hr, RawChain.map]
  have o2 : ∀ n, (ρ n).isSome ↔ (r₀ n).isSome := fun n => by simp [hρ]
  have l1 : ∀ n, lab r n = lab r₀ n := fun n => S05M5.lab_map _ _ _
  have l2 : ∀ n, (r₀ n).isSome → lab ρ n = f n := fun n hn => by
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    simp [lab, hρ, hx]
  have hM : Mirror γ (ar γ R) r ρ := by
    refine ⟨fun n => (o1 n).trans (o2 n).symm, fun n m hn hm => ?_, fun n s p hn => ?_⟩
    · rw [l1, l1, l2 n ((o1 n).1 hn), l2 m ((o1 m).1 hm)]
      exact hf n m ((o1 n).1 hn) ((o1 m).1 hm)
    · obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hn
      obtain ⟨-, rfl⟩ := Prod.mk.inj e
      simp only [len, hr, RawChain.map, hx, Option.map_some, Option.elim_some]
      rfl
  funext n
  cases h : r₀ n with
  | none =>
    have hrn : r n = none := by simp [hr, RawChain.map, h]
    show Option.map _ (r n) = Option.map _ (r₀ n)
    rw [hrn, h]; rfl
  | some x =>
    have hn : (ρ n).isSome := (o2 n).2 (by rw [h]; rfl)
    have hl : lab ρ n = f n := l2 n (by rw [h]; rfl)
    have hrn : r n = some (x.1, DBead.mk γ x.2) := by simp [hr, RawChain.map, h]
    obtain ⟨c1, c2⟩ := counts hβ' hC h0 hG hL hM hn
    have hΓ : 0 < Real.Gamma (1 - β') := Real.Gamma_pos_of_pos (by linarith [hβ'.2])
    have hp := (hL.label n hn).1
    obtain ⟨-, d1, d2⟩ := hF n _ hrn
    obtain ⟨rfl, e⟩ := rat_eq hK (div_pos hp hΓ) c1 c2 d1 d2
    have hp' : 0 < f n := hl ▸ hp
    show redo _ _ _ _ _ r n = Option.map _ (r₀ n)
    simp only [redo, hrn, e, h, Option.map_some]
    rw [ENNReal.toReal_ofReal (by rw [hl]; positivity), hl]
    congr 2
    field_simp

/-- **24.N1b, second part** (`S24N1D.labels_poisson`), text 34-potential 48-52: the labels of the beads of the future half in local time are those of a Poisson process. -/
theorem labels_poisson : ∀ (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hthin : 2 < γ ^ 2),
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Sfc.Coupled γ P h ξ →
      ∀ {Z : ℝ≥0 → Ω → ℝ × ℝ}, IsFuture γ P h ξ Z → ∀ {𝓕 : Filtration ℝ≥0 mΩ}, IsIncrFilt 𝓕 Z P → ∀ {β : ℝ}, 0 < β ∧ β ≤ 1 →
      ∀ {ℓ : ℝ≥0 → Ω → ℝ≥0}, IsLocalTime 𝓕 (fun x => simMin (path Z x)) Z β ℓ P →
      ∃ r : Ω → RawChain (Dec hWin 1), AEMeasurable r P ∧
        (∀ᵐ x ∂P, Lists γ (path ℓ x) (path Z x) (r x) ∧ Blocks γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) (path ℓ x) (r x)) ∧
        IsPoisson (fun x => pointMeasure (r x)) ((volume.restrict (Ioi (0 : ℝ))).prod (ENNReal.ofReal C • beadFill γ)) P := by
  intro γ hγ hthin
  obtain ⟨hw, hw'⟩ := thin hγ hthin
  have hsf := S04C2B.sigmaFinite_bead hγ hw'
  have hc := S04C2B.drift_pos hγ hw'
  obtain ⟨G, R, hG, hR, hGR, hae⟩ := exists_chart γ hc
  obtain ⟨K', k0, k1, hβ, hβ1, hT'⟩ := S04C2B.tail_gauge hγ hw hw' .area
  set β := -wedgeDrift γ (2 - γ ^ 2 / 2) / Anc.Gauge.rate γ .area
  set K := K'.toReal
  have hK : 0 < K := ENNReal.toReal_pos k0.ne' k1.ne
  have hT : ∀ ε : ℝ, 0 < ε → beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2)) {h | ENNReal.ofReal ε < Anc.Gauge.area.total γ h} =
      ENNReal.ofReal (K * ε ^ (-β)) := fun ε hε => by
    rw [hT' ε hε, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal k1.ne]
  set a := Real.Gamma (1 - β) * K
  have ha : 0 < a := mul_pos (Real.Gamma_pos_of_pos (by linarith)) hK
  refine ⟨a⁻¹, inv_pos.2 ha, ?_⟩
  intro Ω mΩ P h ξ hC Z hZ 𝓕 h𝓕 β' hβ' ℓ hℓ
  have hP := hC.prob
  obtain ⟨r', hm', hH', hl⟩ := MoT.SkB.prop19_1 γ hγ P h ξ hC 0
  set r₀ := r' .right
  have hm : AEMeasurable r₀ P := hm' .right
  have hD := measurable_ar (γ := γ) hR
  have hmk : Measurable (RawChain.map (DBead.mk γ) : RawChain (Dec hWin 1) → RawChain (DBead γ 1)) := RawChain.measurable_map (DBead.measurable_mk γ 1)
  let Φ : RawChain (DBead γ 1) → RawChain (Dec hWin 1) := redo (ar γ R) K β a R
  have hΦ : Measurable Φ := measurable_redo hD K β a hR
  -- the law of the ordered chain
  have hat : Measurable (attach (U := hWin) (n := 1)) := S15O1.measurable_attach
  have m1 : AEMeasurable (fun x => Chain.mk ((r₀ x).map (DBead.mk γ))) P := (measurable_beads γ 1).comp_aemeasurable hm
  have m2 : AEMeasurable (fun q => Chain.mk ((attach q).map (DBead.mk γ))) (model γ) := ((measurable_beads γ 1).comp hat).aemeasurable
  have hlaw : P.map (fun x => Chain.mk ((r₀ x).map (DBead.mk γ))) = (model γ).map fun q => Chain.mk ((attach q).map (DBead.mk γ)) := by
    have hp : IsProbabilityMeasure (Sfc.halfLaw γ) := by
      unfold Sfc.halfLaw; exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
    have m3 : AEMeasurable (fun x => (beads γ (r' .left x), beads γ (r' .right x))) P :=
      ((measurable_beads γ 1).comp_aemeasurable (hm' .left)).prodMk ((measurable_beads γ 1).comp_aemeasurable (hm' .right))
    have h1 := AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable m3
    rw [hl, Measure.map_snd_prod, measure_univ, one_smul] at h1
    refine Eq.trans h1.symm ?_
    unfold Sfc.halfLaw rawDecorated
    exact Measure.map_map (measurable_beads γ 1) hat
  have hmod := model_read hγ hthin hK hβ hae hT a
  have hfine : ∀ᵐ x ∂P, Fine (ar γ R) K β G ((r₀ x).map (DBead.mk γ)) :=
    transfer_ae (measurableSet_fine hD K β hG) (fun _ _ => fine_congr) m1 m2 hlaw (hmod.mono fun q hq => hq.1)
  refine ⟨fun x => Φ ((r₀ x).map (DBead.mk γ)), hΦ.comp_aemeasurable (hmk.comp_aemeasurable hm), ?_, ?_⟩
  · -- the labels are the local time
    have hgap : ∀ᵐ x ∂P, β' < 1 ∨ gapLabels (path ℓ x) = ∅ := by
      rcases hβ'.2.lt_or_eq with h1 | rfl
      · exact ae_of_all _ fun _ => Or.inl h1
      · exact (no_gaps hℓ).mono fun _ => Or.inr
    have hclk : ∀ᵐ x ∂P, β' < 1 → GapClock β' (simMin (path Z x)) (path ℓ x) := by
      by_cases h1 : β' < 1
      · exact (hℓ.gaps h1).mono fun _ hx _ => hx
      · exact ae_of_all _ fun _ h2 => absurd h2 h1
    filter_upwards [hfine, hH', MoT.S24N1C.beads_gaps γ hγ hthin P h ξ hC hZ h𝓕 hβ' hℓ, hgap, hclk, hℓ.clock] with x hF hhalf hN hg hk hcl
    have hhalf' := half_charts (N := fun p => R (DBead.mk γ p)) (hhalf .right) fun n y hy => by
      have hb := (hF n (y.1, DBead.mk γ y.2) (by simp only [RawChain.map]; rw [show r₀ x n = some y from hy]; rfl)).1
      exact (DBead.mk_eq_iff γ _ _).1 (hGR _ hb).symm
    obtain ⟨f, h1, h2, h3⟩ := hN _ hhalf'
    simp only [Option.map_map] at h1 h2
    have h1 : Lists γ (path ℓ x) (path Z x) fun n => (r₀ x n).map fun p => (f n, R (DBead.mk γ p.2)) := h1
    have h2 : Blocks γ (h x) (Sfc.quantumCurve γ (h x) (ξ x)) (path ℓ x) fun n => (r₀ x n).map fun p => (f n, R (DBead.mk γ p.2)) := h2
    have h4 : ∀ n m, (r₀ x n).isSome → (r₀ x m).isSome → (lab (r₀ x) n < lab (r₀ x) m ↔ f n < f m) := fun n m hn hm => by
      have h5 := h3 n m (by simpa using hn) (by simpa using hm)
      have e : ∀ i, lab (fun n => (r' .right x n).map fun p => (p.1, R (DBead.mk γ p.2))) i = lab (r₀ x) i := fun i => by
        show ((Option.map _ (r₀ x i)).map _).getD 0 = ((r₀ x i).map _).getD 0
        cases r₀ x i <;> rfl
      rwa [e, e] at h5
    have key : Φ ((r₀ x).map (DBead.mk γ)) = fun n => (r₀ x n).map fun p => (f n, R (DBead.mk γ p.2)) := by
      rcases hg with hb | hemp
      · refine relabel hK ⟨hβ'.1, hb⟩ hcl (fun s hs => ?_) (hk hb) hF h1 h4
        rw [show s = 0 from le_antisymm hs bot_le]; exact ⟨le_rfl, le_rfl⟩
      · have hno : ∀ n, r₀ x n = none := fun n => by
          by_contra hne
          have hs : (r₀ x n).isSome := Option.isSome_iff_ne_none.2 hne
          have := (h1.label n (by simpa using hs)).2
          rw [hemp] at this; exact this
        funext n
        simp [Φ, redo, RawChain.map, hno n]
    show Lists γ (path ℓ x) (path Z x) (Φ _) ∧ Blocks γ (h x) _ (path ℓ x) (Φ _)
    rw [key]
    exact ⟨h1, h2⟩
  · -- the points are Poisson
    have hfill : asProb (Sfc.fillLaw γ) = Sfc.fillLaw γ := asProb_eq _
    have h1 := marked_poisson (beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2))) (asProb (Sfc.fillLaw γ)) ha
    have e0 : model γ = (poissonSeq ((volume.restrict (Ioi (0 : ℝ))).prod (beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2))))).prod
        (Measure.infinitePi fun _ : ℕ => asProb (Sfc.fillLaw γ)) := by
      unfold model rawWedge
      rw [ite_eq_right (not_le.2 hw')]; rfl
    rw [← e0, hfill] at h1
    have hpm : Measurable (fun r : RawChain (DBead γ 1) => pointMeasure (Φ r)) := S04C2B.measurable_pointMeasure.comp hΦ
    have h2 : (fun q : RawChain HField × (ℕ → Fin 1 → Curve) => pointMeasure fun n => (q.1 n).map fun p => stretch a (p, q.2 n)) =ᵐ[model γ]
        fun q => pointMeasure (Φ ((attach q).map (DBead.mk γ))) := hmod.mono fun q hq => congrArg pointMeasure hq.2.symm
    have m4 : Measurable fun q : RawChain HField × (ℕ → Fin 1 → Curve) => pointMeasure (Φ ((attach q).map (DBead.mk γ))) := hpm.comp (hmk.comp hat)
    refine POIA.isPoisson_of_identDistrib h1 ⟨m4.aemeasurable.congr h2.symm, hpm.comp_aemeasurable (hmk.comp_aemeasurable hm), ?_⟩
    rw [Measure.map_congr h2]
    exact (transfer_law hpm (fun _ _ => redo_congr) m1 m2 hlaw).symm

end MoT.S24N1D
