import MoT.Pf.S18_N4l
import MoT.Pf.S18_N4e
import MoT.Pf.S18_N4a
import MoT.Anc_16_1
import MoT.Anc_16_text

/-!
# 18.N18.4, `slit_chart_length`

The statement `slit_chart_length`, with the edge rule in the shore charts as a hypothesis (it is the statement `slit_chart_edge`). It uses the
unproved statements `anc_16_1` (through `anc_16_1_outward`: the cut exists, its shores match, and it is a wedge) and
`anc_16_text_quotient` (every component of the complement of the curve is a piece).

Added here: almost surely the wedge has no two beads with the same label, so some cut has none; and every shore chart lies on one piece of
a matched cut.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint IGBlueprint.Lib MoT.Sfc MoT.Anc
open QuantumZipper.CA (realMobius)

/-! ### Distinct labels -/

/-- No two listed entries have the same label. -/
def TieFree {X : Type} (r : RawChain X) : Prop := ∀ n m, (r n).isSome → (r m).isSome → lab r n = lab r m → n = m

theorem lab_get {X : Type} (r : RawChain X) (n : ℕ) (h : (r n).isSome) : lab r n = ((r n).get h).1 := by
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 h
  simp [lab, ha]

theorem tieFree_same {X : Type} {r s : RawChain X} (h : SameChain r s) (ht : TieFree r) : TieFree s := by
  obtain ⟨e, -, h2⟩ := h
  intro n m hn hm heq
  set n' := e.symm ⟨n, hn⟩ with hn'
  set m' := e.symm ⟨m, hm⟩ with hm'
  have en : e n' = ⟨n, hn⟩ := e.apply_symm_apply _
  have em : e m' = ⟨m, hm⟩ := e.apply_symm_apply _
  have h2' : ∀ a b : {n // (r n).isSome}, lab r a.1 < lab r b.1 ↔ lab s (e a).1 < lab s (e b).1 := fun a b => by
    rw [lab_get r _ a.2, lab_get r _ b.2, lab_get s _ (e a).2, lab_get s _ (e b).2]
    exact h2 a b
  have h1 : ¬ lab r n'.1 < lab r m'.1 := by
    rw [h2' n' m', en, em]; exact heq.not_lt
  have h3 : ¬ lab r m'.1 < lab r n'.1 := by
    rw [h2' m' n', en, em]; exact heq.not_gt
  have h4 : lab r n'.1 = lab r m'.1 := le_antisymm (not_lt.1 h3) (not_lt.1 h1)
  have h5 : n' = m' := Subtype.ext (ht _ _ n'.2 m'.2 h4)
  have := congrArg e h5
  rw [en, em] at this
  exact congrArg Subtype.val this

theorem tieFree_map {X Y : Type} (f : X → Y) (r : RawChain X) : TieFree (r.map f) ↔ TieFree r := by
  have h1 : ∀ n, (r.map f n).isSome = (r n).isSome := fun n => by simp [RawChain.map]
  have h2 : ∀ n, lab (r.map f) n = lab r n := fun n => by cases h : r n <;> simp [lab, RawChain.map, h]
  unfold TieFree
  simp only [h1, h2]

theorem measurableSet_tieFree {X : Type} [MeasurableSpace X] : MeasurableSet {r : RawChain X | TieFree r} := by
  have hs : ∀ n, MeasurableSet {r : RawChain X | (r n).isSome} := by
    intro n
    have h0 : MeasurableSet ({none} : Set (Option (ℝ × X))) :=
      MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    have e : {r : RawChain X | (r n).isSome} = ((fun r : RawChain X => r n) ⁻¹' {none})ᶜ := by
      ext r; simp [Option.isSome_iff_ne_none]
    rw [e]
    exact (measurable_pi_apply n h0).compl
  have hg : Measurable fun o : Option ℝ => o.getD 0 := by
    intro B hB
    have e : (fun o : Option ℝ => o.getD 0) ⁻¹' B = some '' B ∪ {o | o = none ∧ (0 : ℝ) ∈ B} := by
      ext o; cases o <;> simp
    rw [e]
    refine .union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)) ?_
    by_cases h0 : (0 : ℝ) ∈ B
    · have : {o : Option ℝ | o = none ∧ (0 : ℝ) ∈ B} = {none} := by ext o; simp [h0]
      rw [this]
      exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
    · have : {o : Option ℝ | o = none ∧ (0 : ℝ) ∈ B} = ∅ := by ext o; simp [h0]
      rw [this]
      exact .empty
  have hl : ∀ n, Measurable fun r : RawChain X => lab r n := fun n =>
    hg.comp ((measurable_option_map measurable_fst).comp (measurable_pi_apply n))
  have e : {r : RawChain X | TieFree r} = ⋂ n, ⋂ m, ⋂ _ : n ≠ m,
      ({r : RawChain X | (r n).isSome} ∩ {r | (r m).isSome} ∩ {r | lab r n = lab r m})ᶜ := by
    ext r
    simp only [TieFree, mem_ofPred_eq, mem_iInter, mem_compl_iff, mem_inter_iff]
    constructor
    · exact fun h n m hnm ⟨⟨a, b⟩, c⟩ => hnm (h n m a b c)
    · intro h n m a b c
      by_contra hnm
      exact h n m hnm ⟨⟨a, b⟩, c⟩
  rw [e]
  exact .iInter fun n => .iInter fun m => .iInter fun _ =>
    (((hs n).inter (hs m)).inter (measurableSet_eq_fun (hl n) (hl m))).compl

/-- A Poisson process whose intensity gives no mass to a single label has distinct labels. -/
theorem ae_tieFree_poisson {X : Type} [MeasurableSpace X] [Inhabited (ℝ × X)] (μ : Measure (ℝ × X)) [SFinite μ]
    (hμ : ∀ s : ℝ, μ {p | p.1 = s} = 0) : ∀ᵐ r ∂poissonSeq μ, TieFree r := by
  unfold poissonSeq
  refine (ae_map_iff measurable_samplePoints.aemeasurable measurableSet_tieFree).2 ?_
  set κ : ℕ → Measure (ℕ × (ℕ → ℝ × X)) := fun i =>
    (poissonMeasure (sfiniteSeq μ i univ).toNNReal).prod (Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i)) with hκ
  have hP : poissonSample μ = Measure.infinitePi κ := rfl
  have hκp : ∀ i, IsProbabilityMeasure (κ i) := fun i => by rw [hκ]; infer_instance
  have key : ∀ i j i' j', (i, j) ≠ (i', j') → ∀ᵐ ω ∂poissonSample μ, j < (ω i).1 → j' < (ω i').1 →
      ((ω i).2 j).1 ≠ ((ω i').2 j').1 := by
    intro i j i' j' hne
    rw [hP]
    -- a piece without mass has no points
    have hnone : ∀ i, sfiniteSeq μ i univ = 0 → ∀ᵐ ω ∂Measure.infinitePi κ, (ω i).1 = 0 := by
      intro i h0
      have h1 : ∀ᵐ n ∂poissonMeasure (sfiniteSeq μ i univ).toNNReal, n = 0 := by
        rw [h0, ENNReal.toNNReal_zero, ae_iff_of_countable]
        intro n hn
        by_contra hn0
        apply hn
        rw [poissonMeasure_singleton]
        simp [zero_pow hn0]
      have h2 : ∀ᵐ x ∂κ i, x.1 = 0 := Measure.quasiMeasurePreserving_fst.ae h1
      exact (measurePreserving_eval_infinitePi κ i).quasiMeasurePreserving.ae h2
    by_cases h0 : sfiniteSeq μ i univ = 0
    · filter_upwards [hnone i h0] with ω hω h1
      omega
    by_cases h0' : sfiniteSeq μ i' univ = 0
    · filter_upwards [hnone i' h0'] with ω hω _ h1
      omega
    have hm : ∀ j : ℕ, Measurable fun x : ℕ × (ℕ → ℝ × X) => x.2 j := fun j =>
      (measurable_pi_apply j).comp measurable_snd
    have hcoord : ∀ i j, (Measure.infinitePi κ).map (fun ω => (ω i).2 j) = prb (sfiniteSeq μ i) := by
      intro i j
      have h1 := (measurePreserving_eval_infinitePi κ i).map_eq
      have h2 : (κ i).map (fun x => x.2 j) = prb (sfiniteSeq μ i) := by
        have h3 : (κ i).map Prod.snd = Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i) := by
          rw [hκ]; exact Measure.map_snd_prod.trans (by rw [measure_univ, one_smul])
        have h4 := (measurePreserving_eval_infinitePi (fun _ : ℕ => prb (sfiniteSeq μ i)) j).map_eq
        rw [← h3, Measure.map_map (measurable_pi_apply j) measurable_snd] at h4
        exact h4
      rw [← h2, ← h1, Measure.map_map (hm j) (measurable_pi_apply i)]
      rfl
    have hpair : (Measure.infinitePi κ).map (fun ω => ((ω i).2 j, (ω i').2 j')) =
        (prb (sfiniteSeq μ i)).prod (prb (sfiniteSeq μ i')) := by
      by_cases hii : i = i'
      · subst hii
        have hjj : j ≠ j' := fun h => hne (by rw [h])
        have h3 : (κ i).map Prod.snd = Measure.infinitePi fun _ : ℕ => prb (sfiniteSeq μ i) := by
          rw [hκ]; exact Measure.map_snd_prod.trans (by rw [measure_univ, one_smul])
        have hind := (iIndepFun_infinitePi (P := fun _ : ℕ => prb (sfiniteSeq μ i)) (X := fun _ y => y)
          (fun _ => measurable_id)).indepFun hjj
        rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply j).aemeasurable
          (measurable_pi_apply j').aemeasurable, (measurePreserving_eval_infinitePi _ j).map_eq,
          (measurePreserving_eval_infinitePi _ j').map_eq, ← h3,
          Measure.map_map ((measurable_pi_apply j).prodMk (measurable_pi_apply j')) measurable_snd,
          ← (measurePreserving_eval_infinitePi κ i).map_eq, Measure.map_map
            (((measurable_pi_apply j).prodMk (measurable_pi_apply j')).comp measurable_snd) (measurable_pi_apply i)] at hind
        exact hind
      · have hind := (iIndepFun_infinitePi (P := κ) (X := fun k x => x.2 (if k = i then j else j'))
          (fun k => hm _)).indepFun hii
        rw [ite_eq_left rfl, ite_eq_right (Ne.symm hii)] at hind
        rw [← hcoord i j, ← hcoord i' j']
        exact (indepFun_iff_map_prod_eq_prod_map_map ((hm j).comp (measurable_pi_apply i)).aemeasurable
          ((hm j').comp (measurable_pi_apply i')).aemeasurable).1 hind
    have hdiag : ∀ᵐ p ∂(prb (sfiniteSeq μ i)).prod (prb (sfiniteSeq μ i')), p.1.1 ≠ p.2.1 := by
      have hs : MeasurableSet {p : (ℝ × X) × (ℝ × X) | p.1.1 ≠ p.2.1} :=
        (measurableSet_eq_fun (measurable_fst.comp measurable_fst) (measurable_fst.comp measurable_snd)).compl
      refine (Measure.ae_prod_iff_ae_ae hs).2 (Eventually.of_forall fun x => ?_)
      rw [ae_iff]
      have e : {y : ℝ × X | ¬ x.1 ≠ y.1} = {y | y.1 = x.1} := by
        ext y; simp [eq_comm]
      rw [e]
      have hz : sfiniteSeq μ i' {y : ℝ × X | y.1 = x.1} = 0 :=
        le_antisymm ((sfiniteSeq_le μ i' _).trans (hμ x.1).le) bot_le
      unfold prb
      rw [ite_eq_right (not_or.2 ⟨h0', measure_ne_top _ _⟩), Measure.smul_apply, hz, smul_zero]
    rw [← hpair] at hdiag
    have := ae_of_ae_map (((hm j).comp (measurable_pi_apply i)).prodMk ((hm j').comp (measurable_pi_apply i'))).aemeasurable
      hdiag
    exact this.mono fun ω h _ _ => h
  have all : ∀ᵐ ω ∂poissonSample μ, ∀ i j i' j', (i, j) ≠ (i', j') → j < (ω i).1 → j' < (ω i').1 →
      ((ω i).2 j).1 ≠ ((ω i').2 j').1 := by
    simp only [ae_all_iff, eventually_imp_distrib_left]
    exact key
  filter_upwards [all] with ω hω n m hn hm heq
  have get : ∀ n, (samplePoints ω n).isSome → (Nat.unpair n).2 < (ω (Nat.unpair n).1).1 ∧
      lab (samplePoints ω) n = ((ω (Nat.unpair n).1).2 (Nat.unpair n).2).1 := by
    intro n h
    unfold lab
    unfold samplePoints at h ⊢
    split_ifs at h ⊢ with hc
    · exact ⟨hc, rfl⟩
    · simp at h
  obtain ⟨a1, a2⟩ := get n hn
  obtain ⟨b1, b2⟩ := get m hm
  by_contra hnm
  refine hω _ _ _ _ (fun h => hnm ?_) a1 b1 (by rw [← a2, ← b2, heq])
  have h1 := congrArg (fun p : ℕ × ℕ => Nat.pair p.1 p.2) h
  simpa only [Nat.pair_unpair] using h1

/-- The raw wedge has distinct labels. -/
theorem ae_tieFree_wedge (γ W : ℝ) : ∀ᵐ r ∂rawWedge γ W, TieFree r := by
  unfold rawWedge
  split_ifs
  · refine (ae_map_iff RawChain.measurable_single.aemeasurable measurableSet_tieFree).2 (Eventually.of_forall fun x => ?_)
    intro n m hn hm _
    have h0 : ∀ n, (RawChain.single x n).isSome → n = 0 := by
      intro n h
      unfold RawChain.single at h
      split_ifs at h with hc
      · exact hc
      · simp at h
    rw [h0 n hn, h0 m hm]
  · unfold thinRaw
    refine ae_tieFree_poisson _ fun s => ?_
    have e : {p : ℝ × HField | p.1 = s} = {s} ×ˢ univ := by
      ext p; simp
    rw [e, Measure.prod_prod, Measure.restrict_apply (measurableSet_singleton s),
      measure_mono_null inter_subset_left (measure_singleton s), zero_mul]

/-! ### Some cut of the cone has distinct labels -/

theorem ae_cut_tieFree (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), ∃ d, IsSlitCut γ q d ∧ TieFree d.out := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  obtain ⟨⟨haem, hlaw⟩, hex⟩ := anc_16_1_outward γ _ hγ hW
  set T : Set (Chain (Bead γ)) := {c | ∃ r, Chain.mk r = c ∧ TieFree r} with hT
  have hpre : Chain.mk ⁻¹' T = {r : RawChain (Bead γ) | TieFree r} := by
    ext r
    constructor
    · rintro ⟨s, hs, ht⟩
      exact tieFree_same (Quotient.exact hs) ht
    · exact fun h => ⟨r, rfl, h⟩
  have hTm : MeasurableSet T := by
    refine measurableSet_quotient.2 ?_
    show MeasurableSet (Chain.mk ⁻¹' T)
    rw [hpre]
    exact measurableSet_tieFree
  have h1 : ∀ᵐ c ∂wedge γ (4 - γ ^ 2), c ∈ T := by
    unfold wedge
    refine (ae_map_iff (measurable_plainBeads γ).aemeasurable hTm).2 ?_
    filter_upwards [ae_tieFree_wedge γ (4 - γ ^ 2)] with r hr
    exact ⟨r.map (Bead.of γ), rfl, (tieFree_map _ _).2 hr⟩
  rw [← hlaw] at h1
  filter_upwards [ae_of_ae_map haem h1, hex] with q hq hx
  have H : ∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single q) := hx.1
  refine ⟨H.choose, H.choose_spec, ?_⟩
  have e : coneCut γ q = plainBeads γ H.choose.out := by
    unfold coneCut cut
    rw [dite_eq_left H]
  rw [e] at hq
  have h2 : H.choose.out.map (Bead.of γ) ∈ Chain.mk ⁻¹' T := hq
  rw [hpre] at h2
  exact (tieFree_map _ _).1 h2

/-! ### The curve ends at infinity -/

theorem ae_finish (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), (q.2 0).finish = pole := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hF : Measurable (rootWalk (γ ^ 2) .left) := measurable_rootWalk hk .left
  have hfin : MeasurableSet {A : Curve | A.finish = pole} := IGBlueprint.Lib.N15_3.measurableSet_finish_pole
  have e1 : wpTrace (γ ^ 2) (4 - γ ^ 2 - 2) 0 = (curveLaw γ).map (rootWalk (γ ^ 2) .left) := by
    rw [law_rootWalk γ hγ .left]
    congr 1
    ring
  have h1 : ∀ᵐ A ∂wpTrace (γ ^ 2) (4 - γ ^ 2 - 2) 0, A.finish = pole := by
    rw [e1]
    exact (ae_map_iff hF.aemeasurable hfin).2 ((ae_ends γ hγ).mono fun c hc => (hc .left).2.1)
  have hc : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  have h2 : ∀ᵐ A ∂oneCurve (wpTrace (γ ^ 2) (4 - γ ^ 2 - 2) 0), (A 0).finish = pole :=
    (ae_map_iff hc.aemeasurable (hfin.preimage (measurable_pi_apply 0))).2 h1
  have : IsProbabilityMeasure (wpField (period (γ ^ 2))) := by
    have := (IGBlueprint.Lib.N22_1Fin.isWPField_wpField
      (IGBlueprint.Lib.N21_2.seed_r_pos (IGBlueprint.Lib.N28_4Fin.good hk))).1
    rwa [IGBlueprint.Lib.N29_11Fin.sd_r hk] at this
  have : SFinite (curveLaw γ) := by unfold curveLaw contourLaw; infer_instance
  have : SFinite (oneCurve (wpTrace (γ ^ 2) (4 - γ ^ 2 - 2) 0)) := by
    rw [e1]; unfold oneCurve; infer_instance
  exact Measure.quasiMeasurePreserving_snd.ae h2

/-! ### Every shore chart lies on one piece -/

theorem chartOnPiece_of {γ : ℝ} {h : PlaneField} {A : Curve} (hA : A.finish = pole) {d : CutData}
    (hd : IsSlitCut γ (h, fun _ => A) d)
    (hall : ∀ U, IsComp A.traceᶜ U → ∃ m, (d.out m).isSome ∧ (d.piece m).U = U)
    (hm : SlitMatches γ A d) : ChartOnPiece A d := by
  intro i F J u hF
  obtain ⟨m, hm', -, a, b, c, e, hdet, hFM, hJ⟩ := MoT.Pf.S18_N4e.shore_piece hA hd hall hm hF
  have hbij := QuantumZipper.CA.bijOn_realMobius_H hdet
  refine ⟨m, realMobius a b c e, fun x => (a * x + b) / (c * x + e), hm', ⟨?_, hbij.injOn, hbij.mapsTo⟩, ?_, ?_, ?_⟩
  · intro z hz
    have h0 := QuantumZipper.CA.realMobius_denom_ne_zero hdet (z := z) hz
    refine DifferentiableAt.differentiableWithinAt ?_
    unfold realMobius
    exact DifferentiableAt.div (by fun_prop) (by fun_prop) h0
  · intro z hz
    show value (F (pt z)) = value ((d.piece m).F (pt (realMobius a b c e z)))
    rw [hFM z hz]
  · intro x hx
    obtain ⟨hden, hsign, -⟩ := hJ x hx
    refine ⟨hsign, ?_⟩
    have hc := (N6_6.continuousAt_realMobius (a := a) (b := b) (c := c) (d := e) hden).tendsto
    rw [N6_6.realMobius_ofReal] at hc
    exact hc.mono_left nhdsWithin_le_nhds
  · intro x hx
    obtain ⟨-, hsign, -, hu⟩ := hJ x hx
    have e1 : ∀ (s : Side) (y : ℝ), 0 < s.sign * y → |y| = s.sign * y := by
      intro s y hy
      cases s
      · simp only [Side.sign] at hy ⊢
        rw [abs_of_neg (by linarith)]; ring
      · simp only [Side.sign] at hy ⊢
        rw [abs_of_pos (by linarith)]; ring
    rw [hu, e1 _ _ hsign]

/-! ### The length -/

/-- `slit_chart_length` from the edge rule in the shore charts. -/
theorem slit_chart_length_of_edge (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (he : ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), ∀ (j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart (q.2 0) j F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) q.1)) :
    ∀ᵐ q ∂coneSlit γ (4 - γ ^ 2), ∀ d, IsSlitCut γ q d → ChartLength γ q.1 (q.2 0) (shoreLen γ d .left) := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  filter_upwards [ae_finish γ hγ, (anc_16_1_outward γ _ hγ hW).2, anc_16_text_quotient γ _ hγ hW,
    ae_cut_tieFree γ hγ, he] with q hA hm hq ht heq d hd
  obtain ⟨d', hd', htie⟩ := ht
  have e : q = (q.1, fun _ => q.2 0) := Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])
  have conv : ∀ d, IsSlitCut γ q d → IsSlitCut γ (q.1, fun _ => q.2 0) d := fun d h => e ▸ h
  have hall : ∀ d, IsSlitCut γ q d → ∀ U, IsComp (q.2 0).traceᶜ U → ∃ m, (d.out m).isSome ∧ (d.piece m).U = U :=
    fun d h U hU => ((hq d h).1 U hU).exists
  have hG : ∀ d, IsSlitCut γ q d → ChartOnPiece (q.2 0) d := fun d h =>
    chartOnPiece_of hA (conv d h) (hall d h) (hm.2 d h)
  exact chartLength_of_pieces hA (conv d hd) (hm.2 d hd) heq (hG d hd)
    (fun n m hn hm' hnm s => walls_disjoint_of hA (conv d hd) (conv d' hd') (hm.2 d' hd') htie (hG d' hd') hn hm' hnm s)

end MoT.Pf.S18_N4
