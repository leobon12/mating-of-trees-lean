import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N77_3FinFac
import MoT.S19BRAA
import MoT.S22C1D
import MoT.S06P8AD

/-!
# S19BRA, part C: what the law of a half says of every list of it

`Shp γ r`: for `2 < k` the labels have no first, no last and no neighbouring entries, for `k ≤ 2` there is one entry; and each filling is at the two
marks at its two ends only. This is a Borel property of the chain, so it holds for every list of the half (`ae_shp`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRA

open MoT.Sfc MoT.S05M5

/-! ## The curves -/

/-- The curve is at `0` at its start only and at `∞` at its end only. -/
def Ends (q : Curve) : Prop := q.times (pt 0) = {0} ∧ q.times pole = {1}

theorem ends_iff (q : Curve) : Ends q ↔
    (q.run 0 = pt 0 ∧ ∀ n : ℕ, ¬ ∃ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, q.run t = pt 0) ∧
      (q.run 1 = pole ∧ ∀ t ∈ Ico (0 : ℝ) 1, q.run t ∉ ({pole} : Set Sph)) := by
  unfold Ends Curve.times
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩
  · have h0 : (0 : ℝ) ∈ {t ∈ unitInterval | q.run t = pt 0} := by rw [h]; rfl
    refine ⟨h0.2, fun n ⟨t, ht, he⟩ => ?_⟩
    have hn : 0 < 1 / ((n : ℝ) + 1) := by positivity
    have : t ∈ {t ∈ unitInterval | q.run t = pt 0} := ⟨⟨hn.le.trans ht.1, ht.2⟩, he⟩
    rw [h, mem_singleton_iff] at this
    linarith [ht.1]
  · refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨⟨le_rfl, zero_le_one⟩, h.1⟩)
    by_contra hne
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne ht.1.1 (Ne.symm hne))
    exact h.2 n ⟨t, ⟨hn.le, ht.1.2⟩, ht.2⟩
  · have h0 : (1 : ℝ) ∈ {t ∈ unitInterval | q.run t = pole} := by rw [h]; rfl
    refine ⟨h0.2, fun t ht he => ?_⟩
    have : t ∈ {t ∈ unitInterval | q.run t = pole} := ⟨⟨ht.1, ht.2.le⟩, he⟩
    rw [h, mem_singleton_iff] at this
    exact ht.2.ne this
  · refine Subset.antisymm (fun t ht => ?_) (singleton_subset_iff.2 ⟨⟨zero_le_one, le_rfl⟩, h.1⟩)
    by_contra hne
    exact h.2 t ⟨ht.1.1, lt_of_le_of_ne ht.1.2 hne⟩ ht.2

theorem measurableSet_ends : MeasurableSet {q : Curve | Ends q} := by
  have e : {q : Curve | Ends q} = ({q | q.run 0 = pt 0} ∩ ⋂ n : ℕ, {q | ∃ t ∈ Icc (1 / ((n : ℝ) + 1)) 1, q.run t = pt 0}ᶜ) ∩
      ({q | q.run 1 = pole} ∩ {q | ∀ t ∈ Ico (0 : ℝ) 1, q.run t ∉ ({pole} : Set Sph)}) := by
    ext q
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff]
    exact ends_iff q
  rw [e]
  refine ((N1_1.measurable_run 0 (measurableSet_singleton _)).inter (MeasurableSet.iInter fun n => ?_)).inter
    ((N1_1.measurable_run 1 (measurableSet_singleton _)).inter (N42_2.measurableSet_avoid_beforeEnd isClosed_singleton))
  have hn : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  exact (N15_3R.measurableSet_hit (by positivity) hn le_rfl _).compl

/-- A dilation keeps the property. -/
theorem ends_dil {q : Curve} (h : Ends q) {a : ℝ} (ha : 0 < a) : Ends (q.map (atInfinity (mulChart (a : ℂ)))) := by
  set D := atInfinity (mulChart (a : ℂ)) with hD
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hDc : Continuous D := continuous_mulSph ha'
  have hDi : Function.Injective D := by
    have e : D = ((Homeomorph.mulLeft₀ (a : ℂ) ha').onePointCongr : Sph → Sph) := rfl
    rw [e]; exact Homeomorph.injective _
  have h0 : q.run 0 = pt 0 := by have : (0 : ℝ) ∈ q.times (pt 0) := by rw [h.1]; rfl
                                 exact this.2
  have h1 : q.run 1 = pole := by have : (1 : ℝ) ∈ q.times pole := by rw [h.2]; rfl
                                 exact this.2
  have hq : q.Nontrivial := ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, h0⟩, _, ⟨1, ⟨zero_le_one, le_rfl⟩, h1⟩, OnePoint.coe_ne_infty _⟩
  set G : RawCurve := ⟨fun u => D (q.rep u), hDc.comp q.rep.continuous⟩ with hG
  have hGq : q.map D = Curve.ofRaw G := N17_2Chart.ofFun_eq fun u => by
    show D (q.rep u) = D (q.run u)
    rw [run_rep]
  have hGm : Moving G := fun x y hxy hc => moving_rep hq x y hxy fun t ht => hDi (hc t ht)
  have hn : (q.map D).Nontrivial := by
    by_contra hn
    have hcst : ∀ u : unitInterval, (q.map D).rep u = (q.map D).rep 0 := fun u => by
      by_contra hne
      exact hn ⟨_, ⟨u, u.2, run_rep _ u⟩, _, ⟨0, ⟨le_rfl, zero_le_one⟩, run_rep _ 0⟩, hne⟩
    obtain ⟨e2, he2⟩ := MoT.Pf.S19_N19_U.exists_matched_of_matchCost
      (matchCost_eq_zero_of_ofRaw_eq (hGq.symm.trans (N17_2Chart.ofRaw_rep _).symm))
    refine hGm 0 1 zero_lt_one fun u _ => ?_
    obtain ⟨x, hx⟩ := MoT.Pf.S19_N19_U.range_subset_of_matched he2 (q.map D).rep.continuous u
    obtain ⟨y, hy⟩ := MoT.Pf.S19_N19_U.range_subset_of_matched he2 (q.map D).rep.continuous 0
    rw [← hx, ← hy, hcst x, hcst y]
  obtain ⟨φ, hφ⟩ := iso_of_eq ((N17_2Chart.ofRaw_rep (q.map D)).trans hGq) (moving_rep hn) hGm
  have hrun : ∀ u : unitInterval, (q.map D).run u = D (q.run (φ u)) := fun u => by rw [run_rep, run_rep, ← hφ]; rfl
  have key : ∀ (z : Sph) (x : unitInterval), D z = z → q.times z = {(x : ℝ)} → φ x = x → (q.map D).times z = {(x : ℝ)} := by
    intro z x hz ht hx
    ext t
    constructor
    · rintro ⟨hI, he⟩
      have h2 : D (q.run (φ ⟨t, hI⟩)) = D z := by rw [← hrun, hz]; exact he
      have h3 : ((φ ⟨t, hI⟩ : unitInterval) : ℝ) ∈ q.times z := ⟨(φ ⟨t, hI⟩).2, hDi h2⟩
      rw [ht, mem_singleton_iff] at h3
      have h4 : φ ⟨t, hI⟩ = φ x := (Subtype.ext h3).trans hx.symm
      exact congrArg Subtype.val (φ.injective h4)
    · rintro rfl
      refine ⟨x.2, ?_⟩
      have h3 : (x : ℝ) ∈ q.times z := by rw [ht]; rfl
      rw [hrun, hx, h3.2, hz]
  exact ⟨key (pt 0) 0 (by show pt ((a : ℂ) * 0) = pt 0; rw [mul_zero]) h.1 φ.map_bot, key pole 1 rfl h.2 φ.map_top⟩

/-- The filling of a bead, `4 < K < 8`. -/
theorem ae_ends {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h2 : 2 < γ ^ 2) : ∀ᵐ c ∂fillLaw γ, Ends (c 0) := by
  have hk := flowing_sq hγ
  have hK : narrow (dual (γ ^ 2)) := by
    unfold narrow dual
    have h0 : 0 < γ ^ 2 := by linarith
    have h4 : γ ^ 2 < 4 := hk.2
    exact ⟨by rw [lt_div_iff₀ h0]; linarith, by rw [div_lt_iff₀ h0]; linarith⟩
  obtain ⟨⟨h1, h2, h3, h4, h5⟩, h6, h7, -⟩ := (IGBlueprint.n36_2 (dual (γ ^ 2)) hK.1).1
  have hF : N48_3Fin.Fill (dual (γ ^ 2)) (plainFill (dual (γ ^ 2))) :=
    ⟨h1, h2, h3, (h4 pole N1_1.pole_mem_closure_half).mono fun f h => by rwa [N48_3Fin.tgt_pole'] at h, h5, h6, h7⟩
  have hm : Measurable fun (b : Curve) (_ : Fin 1) => b := measurable_pi_iff.2 fun _ => measurable_id
  unfold fillLaw chordFill
  rw [Measure.map_map hm h1]
  refine (ae_map_iff (hm.comp h1).aemeasurable ((measurable_pi_apply 0) measurableSet_ends)).2 ?_
  filter_upwards [N48_3Fin.bare_zero hK hF, h3] with f a b
  exact ⟨a, b.2.2.1⟩

/-! ## The order -/

section
variable {X : Type}

/-- For `2 < k`: no first, no last, no neighbouring entries. -/
structure Dens (r : RawChain X) : Prop where
  some : ∃ n, (r n).isSome
  before : ∀ n, (r n).isSome → ∃ m, (r m).isSome ∧ lab r m < lab r n
  after : ∀ n, (r n).isSome → ∃ m, (r m).isSome ∧ lab r n < lab r m
  between : ∀ n m, (r n).isSome → (r m).isSome → lab r n < lab r m → ∃ j, (r j).isSome ∧ lab r n < lab r j ∧ lab r j < lab r m

/-- For `k ≤ 2`: one entry. -/
def One (r : RawChain X) : Prop := ∃ n, (r n).isSome ∧ ∀ m, (r m).isSome → m = n

/-- The property of a list; `E` is the property of the objects. -/
def Shp (thin : Prop) (E : X → Prop) (r : RawChain X) : Prop :=
  (thin → Dens r ∧ ∀ i : Occ r, E (ob r i)) ∧ (¬thin → One r)

theorem Shp.congr {thin : Prop} {E : X → Prop} {r s : RawChain X} (h : SameChain r s) (H : Shp thin E r) : Shp thin E s := by
  obtain ⟨e, h1, h2⟩ := exists_iso h
  have hs : ∀ n, (s n).isSome → ∃ i : Occ r, (e i : ℕ) = n := fun n hn => ⟨e.symm ⟨n, hn⟩, by rw [e.apply_symm_apply]⟩
  refine ⟨fun ht => ?_, fun ht => ?_⟩
  · obtain ⟨⟨a, b, c, d⟩, hE⟩ := H.1 ht
    refine ⟨⟨?_, fun n hn => ?_, fun n hn => ?_, fun n m hn hm hnm => ?_⟩, fun i => ?_⟩
    · obtain ⟨n, hn⟩ := a
      exact ⟨_, (e ⟨n, hn⟩).2⟩
    · obtain ⟨i, rfl⟩ := hs n hn
      obtain ⟨m, hm, hl⟩ := b i i.2
      exact ⟨_, (e ⟨m, hm⟩).2, (h2 ⟨m, hm⟩ i).1 hl⟩
    · obtain ⟨i, rfl⟩ := hs n hn
      obtain ⟨m, hm, hl⟩ := c i i.2
      exact ⟨_, (e ⟨m, hm⟩).2, (h2 i ⟨m, hm⟩).1 hl⟩
    · obtain ⟨i, rfl⟩ := hs n hn
      obtain ⟨j, rfl⟩ := hs m hm
      obtain ⟨l, hl, h3, h4⟩ := d i j i.2 j.2 ((h2 i j).2 hnm)
      exact ⟨_, (e ⟨l, hl⟩).2, (h2 i ⟨l, hl⟩).1 h3, (h2 ⟨l, hl⟩ j).1 h4⟩
    · have := hE (e.symm i)
      rwa [h1, e.apply_symm_apply] at this
  · obtain ⟨n, hn, hu⟩ := H.2 ht
    refine ⟨_, (e ⟨n, hn⟩).2, fun m hm => ?_⟩
    obtain ⟨i, rfl⟩ := hs m hm
    have : i = ⟨n, hn⟩ := Subtype.ext (hu i i.2)
    rw [this]

variable [MeasurableSpace X]

theorem measurableSet_shp (thin : Prop) {E : X → Prop} (hE : MeasurableSet {x | E x}) : MeasurableSet {r : RawChain X | Shp thin E r} := by
  have hl : ∀ i j : ℕ, MeasurableSet {r : RawChain X | lab r i < lab r j} := fun i j =>
    measurableSet_lt (measurable_lab i) (measurable_lab j)
  have hEi : ∀ i : ℕ, MeasurableSet {r : RawChain X | ∀ h : (r i).isSome, E (ob r ⟨i, h⟩)} := fun i => by
    have hm : Measurable fun o : Option (ℝ × X) => o.elim True fun q => E q.2 :=
      S04J0.measurable_elim True (measurableSet_setOfPred.1 (hE.preimage measurable_snd))
    have : Measurable fun r : RawChain X => (r i).elim True fun q => E q.2 := hm.comp (measurable_pi_apply i)
    convert measurableSet_setOfPred.2 this using 1
    ext r
    have aux : ∀ o : Option (ℝ × X), (∀ h : o.isSome, E (o.get h).2) ↔ o.elim True fun q => E q.2 := fun o => by cases o <;> simp
    exact aux (r i)
  have e : {r : RawChain X | Shp thin E r} =
      {r | thin → ((∃ n, (r n).isSome) ∧ (∀ n, (r n).isSome → ∃ m, (r m).isSome ∧ lab r m < lab r n) ∧
        (∀ n, (r n).isSome → ∃ m, (r m).isSome ∧ lab r n < lab r m) ∧
        ∀ n m, (r n).isSome → (r m).isSome → lab r n < lab r m → ∃ j, (r j).isSome ∧ lab r n < lab r j ∧ lab r j < lab r m) ∧
        ∀ i, ∀ h : (r i).isSome, E (ob r ⟨i, h⟩)} ∩ {r | ¬thin → One r} := by
    ext r
    refine and_congr (imp_congr_right fun _ => and_congr ⟨fun h => ⟨h.1, h.2, h.3, h.4⟩, fun h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2⟩⟩
      ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i i.2⟩) Iff.rfl
  have ho := fun i => measurableSet_setOfPred.1 (measurableSet_occ (X := X) i)
  have hl' := fun i j => measurableSet_setOfPred.1 (hl i j)
  have hE' := fun i => measurableSet_setOfPred.1 (hEi i)
  rw [e]
  refine MeasurableSet.inter (measurableSet_setOfPred.2 ?_) (measurableSet_setOfPred.2 ?_)
  · refine measurable_const.imp (Measurable.and (Measurable.and (Measurable.exists ho) (Measurable.and ?_ (Measurable.and ?_ ?_)))
      (Measurable.forall hE'))
    · exact Measurable.forall fun n => (ho n).imp (Measurable.exists fun m => (ho m).and (hl' m n))
    · exact Measurable.forall fun n => (ho n).imp (Measurable.exists fun m => (ho m).and (hl' n m))
    · exact Measurable.forall fun n => Measurable.forall fun m => (ho n).imp ((ho m).imp ((hl' n m).imp
        (Measurable.exists fun j => (ho j).and ((hl' n j).and (hl' j m)))))
  · exact measurable_const.imp (Measurable.exists fun n => (ho n).and (Measurable.forall fun m => (ho m).imp measurable_const))

end

/-! ## The law -/

/-- The property of a surface. -/
def EndsB (γ : ℝ) : DBead γ 1 → Prop := Quot.lift (fun p : Dec hWin 1 => Ends (p.2 0)) fun p q hpq => propext <| by
  have key : ∀ p q : Dec hWin 1, SameDisk γ p q → Ends (p.2 0) → Ends (q.2 0) := by
    rintro p _ ⟨a, ha, rfl⟩ h
    have := ends_dil h (inv_pos.2 ha)
    rwa [Complex.ofReal_inv] at this
  exact ⟨key p q hpq, key q p ((sameDisk_equivalence γ 1).symm hpq)⟩

theorem measurableSet_endsB (γ : ℝ) : MeasurableSet {b : DBead γ 1 | EndsB γ b} := by
  show MeasurableSet (DBead.mk γ ⁻¹' {b : DBead γ 1 | EndsB γ b})
  exact measurableSet_ends.preimage ((measurable_pi_apply 0).comp measurable_snd)

theorem thin_dens {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (h2 : 2 < γ ^ 2) : ∀ᵐ r ∂rawWedge γ (2 - γ ^ 2 / 2), Dens r := by
  have hw : 2 - γ ^ 2 / 2 < γ ^ 2 / 2 := by linarith
  have hc : 0 < -wedgeDrift γ (2 - γ ^ 2 / 2) := by
    unfold wedgeDrift
    rw [neg_pos]
    exact div_neg_of_neg_of_pos (by linarith) hγ.1
  have : SigmaFinite (beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2))) := SRO3.sigmaFinite_bead γ hc
  have htop : beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2)) univ = ⊤ := by
    set c := -wedgeDrift γ (2 - γ ^ 2 / 2)
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    refine le_trans ?_ (measure_mono (subset_univ (MoT.S06P8A.level γ (-(r / c)))))
    rw [S06P8A.bead_level γ hc, show -(c * -(r / c)) = (r : ℝ) by field_simp]
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (r : ℝ)])
  unfold rawWedge
  rw [ite_eq_right (not_le.2 hw)]
  unfold thinRaw
  have entry : ∀ {r : RawChain HField} {i : ℕ}, (r i).isSome → r i = some (lab r i, fieldAt r i) := fun {r i} hi => by
    obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 hi
    simp [lab, fieldAt, hq]
  have hl : ∀ {r : RawChain HField} {n : ℕ} {s : ℝ} {y : HField}, r n = some (s, y) → (r n).isSome ∧ lab r n = s := fun {r n s y} h => by
    simp [lab, h]
  filter_upwards [S04J0.ae_mark (beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2))) (p := fun _ => True) (ae_of_all _ fun _ => trivial),
    S04J0.ae_dense _ htop] with r a d
  refine ⟨?_, fun n hn => ?_, fun n hn => ?_, fun n m hn hm hnm => ?_⟩
  · obtain ⟨n, s, y, h, -⟩ := d 0 1 le_rfl one_pos
    exact ⟨n, (hl h).1⟩
  · obtain ⟨m, s, y, h, hs⟩ := d 0 (lab r n) le_rfl (a n _ _ (entry hn)).1
    exact ⟨m, (hl h).1, by rw [(hl h).2]; exact hs.2⟩
  · obtain ⟨m, s, y, h, hs⟩ := d (lab r n) (lab r n + 1) (a n _ _ (entry hn)).1.le (by linarith)
    exact ⟨m, (hl h).1, by rw [(hl h).2]; exact hs.1⟩
  · obtain ⟨j, s, y, h, hs⟩ := d (lab r n) (lab r m) (a n _ _ (entry hn)).1.le hnm
    exact ⟨j, (hl h).1, by rw [(hl h).2]; exact hs⟩

theorem thick_single {γ : ℝ} (h2 : ¬ 2 < γ ^ 2) : ∀ᵐ r ∂rawWedge γ (2 - γ ^ 2 / 2), One r := by
  have hw : γ ^ 2 / 2 ≤ 2 - γ ^ 2 / 2 := by linarith
  have hS : MeasurableSet {r : RawChain HField | One r} := by
    have := measurableSet_shp (X := HField) False (E := fun _ => True) (by simp)
    convert this using 1
    ext r
    simp [Shp]
  unfold rawWedge
  rw [ite_eq_left hw]
  refine (ae_map_iff RawChain.measurable_single.aemeasurable hS).2 (ae_of_all _ fun h => ⟨0, by simp [RawChain.single], fun m hm => ?_⟩)
  by_contra hne
  simp [RawChain.single, hne] at hm

/-- The decorated wedge of a half has the property. -/
theorem ae_shp_raw {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    ∀ᵐ s ∂rawDecorated γ (2 - γ ^ 2 / 2) (fillLaw γ), Shp (2 < γ ^ 2) (fun p : Dec hWin 1 => Ends (p.2 0)) s := by
  have hS : MeasurableSet {s : RawChain (Dec hWin 1) | Shp (2 < γ ^ 2) (fun p : Dec hWin 1 => Ends (p.2 0)) s} :=
    measurableSet_shp _ (measurableSet_ends.preimage ((measurable_pi_apply 0).comp measurable_snd))
  unfold rawDecorated
  rw [asProb_eq]
  refine (ae_map_iff S15O1.measurable_attach.aemeasurable hS).2 ?_
  have hs : ∀ (q : RawChain HField × (ℕ → Fin 1 → Curve)) i, (attach q i).isSome = (q.1 i).isSome := fun q i => by simp [attach]
  have hl : ∀ (q : RawChain HField × (ℕ → Fin 1 → Curve)) i, lab (attach q) i = lab q.1 i := fun q i => by
    unfold lab attach; cases q.1 i <;> rfl
  by_cases h2 : 2 < γ ^ 2
  · have h3 : ∀ᵐ c ∂Measure.infinitePi fun _ : ℕ => fillLaw γ, ∀ i, Ends (c i 0) := ae_all_iff.2 fun i =>
      (measurePreserving_eval_infinitePi (fun _ : ℕ => fillLaw γ) i).quasiMeasurePreserving.ae (ae_ends hγ h2)
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (thin_dens hγ h2), Measure.quasiMeasurePreserving_snd.ae h3] with q a b
    refine ⟨fun _ => ⟨⟨?_, ?_, ?_, ?_⟩, fun i => ?_⟩, fun h => absurd h2 h⟩
    · simpa only [hs] using a.some
    · simpa only [hs, hl] using a.before
    · simpa only [hs, hl] using a.after
    · simpa only [hs, hl] using a.between
    · have hi := i.2
      obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 (hs q i ▸ hi)
      have h4 : attach q i = some (l, p, q.2 i) := by simp [attach, hp]
      have h5 := (eq_some (attach q) i).symm.trans h4
      have h6 : ob (attach q) i = (p, q.2 i) := congrArg Prod.snd (Option.some.inj h5)
      show Ends ((ob (attach q) i).2 0)
      rw [h6]
      exact b i
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae (thick_single h2)] with q a
    refine ⟨fun h => absurd h h2, fun _ => ?_⟩
    simpa only [One, hs] using a

/-- **Every list of the half has the property.** -/
theorem ae_shp {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {ξ : Ω → Contour} (hC : Coupled γ P h ξ) (a : ℝ) (e : Side) :
    ∀ᵐ x ∂P, (∃ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r) ∧ ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) a e r →
      Shp (2 < γ ^ 2) (fun p : Dec hWin 1 => Ends (p.2 0)) r := by
  have hP := hC.prob
  obtain ⟨r, hr, hH, hlaw⟩ := Sfc.prop19_1 γ hγ P h ξ hC a
  set S : Set (Chain (DBead γ 1)) := {c | Quotient.lift (fun r : RawChain (DBead γ 1) => Shp (2 < γ ^ 2) (EndsB γ) r)
    (fun _ _ h => propext ⟨Shp.congr h, Shp.congr (SameChain.symm h)⟩) c} with hS
  have hSm : MeasurableSet S := by
    show MeasurableSet (Chain.mk ⁻¹' S)
    exact measurableSet_shp _ (measurableSet_endsB γ)
  have hmap : ∀ s : RawChain (Dec hWin 1), beads γ s ∈ S ↔ Shp (2 < γ ^ 2) (fun p : Dec hWin 1 => Ends (p.2 0)) s := fun s => by
    show Shp (2 < γ ^ 2) (EndsB γ) (s.map (DBead.mk γ)) ↔ _
    refine and_congr (imp_congr_right fun _ => and_congr ?_ ?_) (imp_congr_right fun _ => ?_)
    · refine ⟨fun H => ⟨?_, ?_, ?_, ?_⟩, fun H => ⟨?_, ?_, ?_, ?_⟩⟩
      · simpa only [S22C1.mk_isSome] using H.some
      · simpa only [S22C1.mk_isSome, S22C1.mk_lab] using H.before
      · simpa only [S22C1.mk_isSome, S22C1.mk_lab] using H.after
      · simpa only [S22C1.mk_isSome, S22C1.mk_lab] using H.between
      · simpa only [S22C1.mk_isSome] using H.some
      · simpa only [S22C1.mk_isSome, S22C1.mk_lab] using H.before
      · simpa only [S22C1.mk_isSome, S22C1.mk_lab] using H.after
      · simpa only [S22C1.mk_isSome, S22C1.mk_lab] using H.between
    · have key : ∀ i : Occ s, EndsB γ (ob (s.map (DBead.mk γ)) (occMap (DBead.mk γ) s i)) ↔ Ends ((ob s i).2 0) := fun i => by
        rw [ob_map]; rfl
      exact ⟨fun H i => (key i).1 (H _), fun H i => by
        obtain ⟨j, rfl⟩ := (occMap (DBead.mk γ) s).surjective i
        exact (key j).2 (H j)⟩
    · simp only [One, S22C1.mk_isSome]
  have hhalf : ∀ᵐ c ∂halfLaw γ, c ∈ S := by
    unfold halfLaw
    refine (ae_map_iff (measurable_beads γ 1).aemeasurable hSm).2 ?_
    filter_upwards [ae_shp_raw hγ] with s hs using (hmap s).2 hs
  have : IsProbabilityMeasure (halfLaw γ) := by
    unfold halfLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
  have hm : ∀ e, AEMeasurable (fun x => beads γ (r e x)) P := fun e => (measurable_beads γ 1).comp_aemeasurable (hr e)
  have hboth : ∀ᵐ x ∂P, beads γ (r .left x) ∈ S ∧ beads γ (r .right x) ∈ S := by
    have h1 : ∀ᵐ q ∂(halfLaw γ).prod (halfLaw γ), q.1 ∈ S ∧ q.2 ∈ S :=
      (Measure.quasiMeasurePreserving_fst.ae hhalf).and (Measure.quasiMeasurePreserving_snd.ae hhalf)
    rw [← hlaw] at h1
    exact ae_of_ae_map ((hm .left).prodMk (hm .right)) h1
  filter_upwards [hH, hboth, MoT.Pf.S19_N19_U.isHalf_unique γ hγ P h ξ hC a e] with x h1 h2 h3
  refine ⟨⟨_, h1 e⟩, fun s hs => ?_⟩
  rw [← hmap, h3 s _ hs (h1 e)]
  cases e
  exacts [h2.1, h2.2]

end MoT.S19BRA
