import MoT.Num.N23_RayDef
import MoT.Num.N23_6_rays
import MoT.Num.N23_ray_dens
import MoT.Num.N23_ray_patchP
import MoT.Num.N23_ray_energy
import MoT.Num.N23_5_energy

/-! # 23.6, the local comparison, part 2: on a ray, the chaos over the content is at most a constant times the length

Text ("The rays", and "the identity of Lemma l:content holds locally on single visits"): a ray is covered by conformal images of
pieces of chords (`hcov`), and the contacts of one piece with all other times have no content (`hcon`, so the length lost at
repeated visits does not matter); the field near such a piece, pulled back, is absolutely continuous with respect to the free
field plus a continuous function, so 23.5 (`h5`) applies there, and both the chaos and the length move with the conformal
map. The interval `[a, b]` is cut into finitely many chart pieces (`patch_prob`); the chaos of a finite sum of bases is the
sum of the chaoses (`vague_sum`), and finite energy is kept by the sum (`energy_sum`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT MoT.Sfc MoT.Anc

namespace MoT.N23.Piece

open MoT.N23 MoT.N23.Rays

/-- A diffuse measure on `[a, T N]` is the sum of its parts on the pieces of a subdivision. -/
theorem restrict_subdivision (μ : Measure ℝ) [NullSingletonClass μ] {T : ℕ → ℝ} (hT : Monotone T) (N : ℕ) :
    μ.restrict (Icc (T 0) (T N)) = ∑ n ∈ Finset.range N, μ.restrict (Ioo (T n) (T (n + 1))) := by
  induction N with
  | zero =>
    rw [Finset.sum_range_zero, Icc_self]
    exact Measure.restrict_eq_zero.2 (measure_singleton _)
  | succ n ih =>
    have h1 : T 0 ≤ T n := hT (Nat.zero_le n)
    have h2 : T n ≤ T (n + 1) := hT n.le_succ
    rw [Finset.sum_range_succ, ← ih, ← Icc_union_Ioc_eq_Icc h1 h2,
      Measure.restrict_union (disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx.2)) measurableSet_Ioc,
      Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := μ) (a := T n) (b := T (n + 1))).symm]

theorem withDensity_finsetSum {ι : Type*} (I : Finset ι) (μ : ι → Measure ℂ) (f : ℂ → ℝ≥0∞) :
    (∑ i ∈ I, μ i).withDensity f = ∑ i ∈ I, (μ i).withDensity f := by
  induction I using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih => rw [Finset.sum_cons, Finset.sum_cons, withDensity_add_measure, ih]

/-- A ray from a marked time ends at the pole. -/
theorem ray_finish (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y, (Sfc.walk (γ ^ 2) c s i).finish = pole := by
  have : IsProbabilityMeasure (Sfc.curveLaw γ) := MoT.Pf.S17_N17_3b.curve_prob hγ
  have hz : ∀ z : ℂ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, (Sfc.walk (γ ^ 2) c (c.through z) i).finish = pole := by
    intro z
    have h := Measure.ae_ae_of_ae_prod
      ((Measure.measurePreserving_swap (μ := Sfc.curveLaw γ) (ν := coneField γ (4 - γ ^ 2))).quasiMeasurePreserving.ae
        (MoT.Pf.S18_N4w.ae_mark_reroot γ hγ z))
    have hmd : ∀ᵐ c ∂Sfc.curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
    filter_upwards [h, hmd] with c hc hm i
    obtain ⟨g, hg⟩ := hc.exists
    have hn := MoT.Pf.S18_N5at.nice_of_md hm
    have hw : Sfc.walk (γ ^ 2) c (c.through z) i =
        (MoT.Pf.S18_N4.rootWalk (γ ^ 2) i (reroot c (c.through z))).map (IGBlueprint.translate z) := by
      have hcl : clocked volume (reroot c (c.through z)) = reroot c (c.through z) :=
        MoT.S26TRA.clocked_of (σ := OrderIso.refl ℝ) (areaTime_reroot hn.area _) rfl rfl
      show (i.select (rootWalks (γ ^ 2) (clocked volume (reroot c (c.through z)))).1
        (rootWalks (γ ^ 2) (clocked volume (reroot c (c.through z)))).2).map (IGBlueprint.translate (c.η (c.through z))) = _
      rw [hcl, hn.at_through]
      rfl
    rw [hw]
    exact (hg i).1.1.2.1
  filter_upwards [ae_all_iff.2 fun n => hz (y n)] with c hc i s hs
  obtain ⟨n, rfl⟩ := hs
  exact hc n i

theorem ray_ident (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (m : Curve → Measure ℝ) (hm : IsChordContent γ m)
    (hchart : type_of% @content_change_of_chart) (h5 : type_of% (n23_5 γ hγ))
    (hcov : ∀ S : Set Curve, (∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S) → ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      MoT.N23.Rays.Covered S (Sfc.walk (γ ^ 2) c t i))
    (hcon : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, MoT.N23.Rays.ContactsNull (dim γ) (Sfc.walk (γ ^ 2) c t i))
    (y : ℕ → ℂ) (w : ℂ) :
    ∃ K : ℝ≥0, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ s ∈ Sfc.markTimes c y, ∀ μ : Measure ℝ,
      IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c s i) μ → ∀ a b : ℝ, 0 < a → a ≤ b → b < 1 →
      (∀ u ∈ Icc a b, (Sfc.walk (γ ^ 2) c s i).run u = pt (point (Sfc.walk (γ ^ 2) c s i) u) ∧
        point (Sfc.walk (γ ^ 2) c s i) u ∈ Metric.ball w (1 / 10)) →
      (let σ := (μ.restrict (Icc a b)).map (point (Sfc.walk (γ ^ 2) c s i));
        (∃ p : ℝ, γ ^ 2 / 4 < p ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σ ∂σ < ⊤) ∧
        ∀ᵐ h ∂coneField γ (4 - γ ^ 2), ∀ M : Measure ℂ,
          QuantumZipper.IsVagueLimitOn (Metric.ball w (1 / 10)) (chaosSeqAll γ (shiftField γ (patchCentre w) h) σ) M →
          M univ ≤ K * Sfc.wallLen γ (shiftField γ (patchCentre w) h) (Sfc.walk (γ ^ 2) c s i) (Icc a b)) := by
  set p := (γ ^ 2 / 4 + dim γ) / 2 with hpdef
  have hγ8 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
  have hdim : dim γ = 1 + γ ^ 2 / 8 := rfl
  have hp1 : γ ^ 2 / 4 < p := by rw [hpdef, hdim]; linarith
  have hpd : p < dim γ := by rw [hpdef, hdim]; linarith
  have hp2 : p < 2 := by rw [hdim] at hpd; linarith
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hp1
  obtain ⟨c0, hc0, hid⟩ := piece_ident γ hγ m hm h5
  refine ⟨c0, ?_⟩
  set S : Set Curve := {C | C.Simple ∧ InHalf C ∧ IsContentMeasure (dim γ) C (m C) ∧
    HasFiniteEnergy ((m C).map (point C)) p ∧
    ∀ (B : Window) (x y : ℝ), 0 < x → x < y → y < 1 →
      (∀ u ∈ Icc x y, C.run u = pt (point C u) ∧ point C u ∈ points B) → InjOn (point C) (Icc x y) →
      ∀ ν : Measure (Fld B), LocGFF B ν → ∀ᵐ k ∂ν, ∃ (M : Measure ℂ) (l : Measure ℝ),
        ChaosGood γ k (((m C).restrict (Ioo x y)).map (point C)) M ∧ IsPieceLen γ k C (Ioo x y) l ∧
          M = c0 • l.map (point C)} with hSdef
  have hq0 : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hk : ordinary (γ ^ 2) := ⟨hq0, hγ8.le⟩
  have hw : (Word.adjacent 0 0).legal :=
    IGBlueprint.Lib.ExtWangWuLevel.legal_adjacent (by norm_num) (by norm_num)
  have hsimple : ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C.Simple := by
    have h1 := IGBlueprint.Lib.N10_3Fin.ae_chord hk hw
    change ∀ᵐ A ∂chordal (γ ^ 2) (.adjacent 0 0), A.Simple
    filter_upwards [h1] with C ⟨_, hs⟩
    exact hs
  have hS : ∀ᵐ C ∂adjLaw (γ ^ 2) 0 0, C ∈ S := by
    filter_upwards [hsimple, ae_inHalf γ hγ, hm.2.1, n23_5_energy γ hγ m hm, hid] with C h1 h2 h3 h4 h6
    exact ⟨h1, h2, h3, h4 p hp0 hpd, h6⟩
  filter_upwards [ray_marks γ hγ S (dim γ) (hcov S hS 0) (hcon 0) y, ray_len γ hγ y w, ray_finish γ hγ y]
    with c h1 h2 h3 i s hs μ hμ a b ha hab hb hin
  set A := Sfc.walk (γ ^ 2) c s i with hAdef
  obtain ⟨hcv, hct⟩ := h1 i s hs
  have hAp : A.finish = pole := h3 i s hs
  have : NullSingletonClass μ := ⟨hμ.diffuse⟩
  obtain ⟨Cs, aa, bb, σs, Us, fs, hcover, hch⟩ := hcv
  -- the subdivision
  obtain ⟨tt, htt0, httm, ⟨N, httN⟩, httsub⟩ := exists_monotone_Icc_subset_open_cover_Icc
    (c := fun k => ((↑) : Icc a b → ℝ) ⁻¹' Ioo (aa k) (bb k)) hab
    (fun k => isOpen_Ioo.preimage continuous_subtype_val) (fun u _ => by
      obtain ⟨k, hk⟩ := hcover u.1 ⟨ha.trans_le u.2.1, u.2.2.trans_lt hb⟩
      exact mem_iUnion.2 ⟨k, hk⟩)
  set T : ℕ → ℝ := fun n => (tt n : ℝ) with hT
  have hTm : Monotone T := fun n n' h => httm h
  have hT0 : T 0 = a := htt0
  have hTN : T N = b := httN N le_rfl
  have hTI : ∀ n, Icc (T n) (T (n + 1)) ⊆ Icc a b := fun n =>
    Icc_subset_Icc (tt n).2.1 (tt (n + 1)).2.2
  have hkex : ∀ n, ∃ k, Icc (T n) (T (n + 1)) ⊆ Ioo (aa k) (bb k) := by
    intro n
    obtain ⟨k, hk⟩ := httsub n
    refine ⟨k, fun u hu => ?_⟩
    exact hk (a := ⟨u, hTI n hu⟩) ⟨hu.1, hu.2⟩
  choose kk hkk using hkex
  set I := (Finset.range N).filter fun n => T n < T (n + 1) with hI
  set σj : ℕ → Measure ℂ := fun n => (μ.restrict (Ioo (T n) (T (n + 1)))).map (point A) with hσj
  have hpAm : Measurable (point A) := measurable_point_fixed A
  have hres : μ.restrict (Icc a b) = ∑ n ∈ I, μ.restrict (Ioo (T n) (T (n + 1))) := by
    rw [← hT0, ← hTN, restrict_subdivision μ hTm N, hI]
    refine (Finset.sum_filter_of_ne fun n _ hne => ?_).symm
    by_contra h
    exact hne (by rw [Ioo_eq_empty h, Measure.restrict_empty])
  have hσ : (μ.restrict (Icc a b)).map (point A) = ∑ n ∈ I, σj n := by
    rw [← Measure.mapₗ_apply_of_measurable hpAm, hres, map_sum]
    exact Finset.sum_congr rfl fun n _ => Measure.mapₗ_apply_of_measurable hpAm _
  have hfinI : ∀ n, IsFiniteMeasure (σj n) := by
    intro n
    have : IsFiniteMeasure (μ.restrict (Ioo (T n) (T (n + 1)))) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Ioo_subset_Icc_self).trans_lt
        (hμ.finite _ _ (ha.trans_le (tt n).2.1) ((tt (n + 1)).2.2.trans_lt hb)).lt_top⟩
    exact Measure.isFiniteMeasure_map _ _
  -- one piece
  have hpiece : ∀ n ∈ I, IsFiniteMeasure (σj n) ∧ ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σj n ∂σj n < ⊤ ∧
      ∀ᵐ h ∂coneField γ (4 - γ ^ 2),
        IsCommonLength γ (shiftField γ (patchCentre w) h) A (Sfc.wallLen γ (shiftField γ (patchCentre w) h) A) →
        MoT.Pf.S18_N4.Edge γ (shiftField γ (patchCentre w) h) A →
        ∃ M : Measure ℂ, ChaosGood γ (restrictField (ballW w (1 / 10)) (shiftField γ (patchCentre w) h)) (σj n) M ∧
          M univ ≤ c0 * Sfc.wallLen γ (shiftField γ (patchCentre w) h) A (Ioo (T n) (T (n + 1))) := by
    intro n hn
    have hst : T n < T (n + 1) := (Finset.mem_filter.1 hn).2
    obtain ⟨hCS, ha0, -, hb1, ha', hb', hU, hf, hfi, hf', hi, hC, hA⟩ := hch (kk n)
    obtain ⟨hCs, hH, hCm, hE, hidC⟩ := hCS
    have hsa : aa (kk n) ≤ T n := (hkk n ⟨le_rfl, hst.le⟩).1.le
    have htb : T (n + 1) ≤ bb (kk n) := (hkk n ⟨hst.le, le_rfl⟩).2.le
    set C := Cs (kk n) with hCdef
    set σ := σs (kk n) with hσdef
    set U := Us (kk n) with hUdef
    set f := fs (kk n) with hfdef
    have hs0 : 0 < T n := ha0.trans_le hsa
    have ht1 : T (n + 1) < 1 := htb.trans_lt hb1
    have hceq := content_eq (d := dim γ) (by constructor <;> rw [hdim] <;> nlinarith [hγ.1, hγ.2]) hchart hμ hCm ha0 hb1
      ha' hb' hU hf hfi hi hC hA
    have hbase := patch_base (s := T n) (t := T (n + 1)) hceq hsa htb hU hf hC hA
    -- the base of the chord on the piece
    have hxy : σ (T n) < σ (T (n + 1)) := σ.strictMono hst
    have hsubx : Icc (σ (T n)) (σ (T (n + 1))) ⊆ Icc (σ (aa (kk n))) (σ (bb (kk n))) :=
      Icc_subset_Icc (σ.monotone hsa) (σ.monotone htb)
    have h01 : Icc (σ (T n)) (σ (T (n + 1))) ⊆ Ioo 0 1 := fun u hu =>
      ⟨ha'.trans_le (hsubx hu).1, (hsubx hu).2.trans_lt hb'⟩
    set P := point C '' Icc (σ (T n)) (σ (T (n + 1))) with hP
    have hPc : IsCompact P :=
      isCompact_Icc.image_of_continuousOn (continuousOn_point fun u hu => (hC u (hsubx hu)).1)
    have hPU : P ⊆ U := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hC u (hsubx hu)).2
    have hPH : P ⊆ IGBlueprint.H := by
      rintro _ ⟨u, hu, rfl⟩
      exact hH u (h01 hu)
    set τ := ((m C).restrict (Ioo (σ (T n)) (σ (T (n + 1))))).map (point C) with hτ
    have hpCm : Measurable (point C) := measurable_point_fixed C
    have hτfin : IsFiniteMeasure τ := by
      have : IsFiniteMeasure ((m C).restrict (Ioo (σ (T n)) (σ (T (n + 1))))) := ⟨by
        rw [Measure.restrict_apply_univ]
        exact (measure_mono Ioo_subset_Icc_self).trans_lt
          (hCm.finite _ _ (h01 ⟨le_rfl, hxy.le⟩).1 (h01 ⟨hxy.le, le_rfl⟩).2).lt_top⟩
      exact Measure.isFiniteMeasure_map _ _
    have hτP : τ Pᶜ = 0 := by
      rw [hτ, Measure.map_apply hpCm hPc.measurableSet.compl, Measure.restrict_apply (hpCm hPc.measurableSet.compl)]
      refine measure_mono_null (t := ∅) (fun u hu => ?_) measure_empty
      exact (hu.1 ⟨u, Ioo_subset_Icc_self hu.2, rfl⟩).elim
    have hτle : τ ≤ ((m C).map (point C)).restrict P := by
      rw [Measure.restrict_map hpCm hPc.measurableSet]
      refine Measure.map_mono (Measure.restrict_mono (fun u hu => ?_) le_rfl) hpCm
      exact ⟨u, Ioo_subset_Icc_self hu, rfl⟩
    have hτe : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂τ ∂τ < ⊤ :=
      (lintegral_mono' hτle fun z => lintegral_mono' hτle le_rfl).trans_lt (hE P hPH hPc)
    have he : ∫⁻ z, ∫⁻ v, edist z v ^ (-p) ∂σj n ∂σj n < ⊤ := by
      have := energy_chart (d := dim γ) (p := p) (by rw [hdim]; positivity) hp0 hU hf hfi hf' hPc hPU τ hτP hτe
      rwa [← hbase] at this
    refine ⟨hfinI n, he, ?_⟩
    exact patch_prob γ hγ w hp1 hAp hμ hCm hct ha0 hb1 ha' hb' hU hf hfi hi hC hA hCs hsa hst htb
      (fun u hu => (hin u (hTI n hu)).2) c0 hc0 hidC he hbase
  refine ⟨⟨p, hp1, ?_⟩, ?_⟩
  · rw [hσ]
    exact MoT.N23.Energy.energy_sum I σj hp0 hp2 fun n hn => (hpiece n hn).2.1
  have hall : ∀ᵐ h ∂coneField γ (4 - γ ^ 2), ∀ n ∈ I,
      IsCommonLength γ (shiftField γ (patchCentre w) h) A (Sfc.wallLen γ (shiftField γ (patchCentre w) h) A) →
      MoT.Pf.S18_N4.Edge γ (shiftField γ (patchCentre w) h) A →
      ∃ M : Measure ℂ, ChaosGood γ (restrictField (ballW w (1 / 10)) (shiftField γ (patchCentre w) h)) (σj n) M ∧
        M univ ≤ c0 * Sfc.wallLen γ (shiftField γ (patchCentre w) h) A (Ioo (T n) (T (n + 1))) :=
    (Finset.eventually_all I).2 fun n hn => (hpiece n hn).2.2
  filter_upwards [hall, h2 i s hs] with h h4 h5' M hM
  set g := shiftField γ (patchCentre w) h with hg
  set k := restrictField (ballW w (1 / 10)) g with hk'
  have h6 : ∀ n ∈ I, ∃ M : Measure ℂ, ChaosGood γ k (σj n) M ∧
      M univ ≤ c0 * Sfc.wallLen γ g A (Ioo (T n) (T (n + 1))) := fun n hn => h4 n hn h5'.1 h5'.2
  choose! Mn hMn hle using h6
  have hV : S03A2.Vg (Metric.ball w (1 / 10)) (chaosSeqAll γ g (∑ n ∈ I, σj n)) (∑ n ∈ I, Mn n) := by
    have hsum := vague_sum I (U := Metric.ball w (1 / 10)) (fun n => chaosOn γ k (σj n)) Mn
      (fun n hn => (hMn n hn).lim) (fun n hn => ChartAux.locFin (hMn n hn).fin)
    refine hsum.congr fun K hK hKB => ?_
    have hag : ∀ᶠ j in atTop, ∀ n ∈ I, (chaosSeqAll γ g (σj n) j).restrict K = (chaosOn γ k (σj n) j).restrict K :=
      (Finset.eventually_all I).2 fun n _ => chaos_agree γ g w (1 / 10) (σj n) hK hKB
    filter_upwards [hag] with j hj
    have hlin : chaosSeqAll γ g (∑ n ∈ I, σj n) j = ∑ n ∈ I, chaosSeqAll γ g (σj n) j := by
      exact withDensity_finsetSum _ _ _
    rw [hlin]
    simp only [← Measure.restrictₗ_apply, map_sum]
    exact Finset.sum_congr rfl fun n hn => (hj n hn).symm
  rw [hσ] at hM
  have hMeq : M = ∑ n ∈ I, Mn n := S03A2.Vg.unique Metric.isOpen_ball hM hV
  rw [hMeq, Measure.finsetSum_apply]
  have hdis : (I : Set ℕ).PairwiseDisjoint fun n => Ioo (T n) (T (n + 1)) := by
    intro n _ n' _ hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact disjoint_left.2 fun x hx hx' => absurd (hx.2.trans_le ((hTm (Nat.succ_le_of_lt h)).trans hx'.1.le)) (lt_irrefl _)
    · exact disjoint_left.2 fun x hx hx' => absurd (hx'.2.trans_le ((hTm (Nat.succ_le_of_lt h)).trans hx.1.le)) (lt_irrefl _)
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.mul_sum, ← measure_biUnion_finset hdis fun _ _ => measurableSet_Ioo]
  refine mul_le_mul_right (measure_mono (iUnion₂_subset fun n _ => ?_)) _
  exact Ioo_subset_Icc_self.trans (hTI n)

end MoT.N23.Piece
