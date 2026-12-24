import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.S36Jordan
import MoT.Anc16Def
import MoT.SfcLength

/-!
# 18.N18.4, second part: from the cut of Lemma 16.1 to the length of a walk

Everything here is about one field and one curve. If the two shores of the curve match as in Lemma 16.1 and the length of the
cut is read in every shore chart, then it is the common quantum length of the curve, with the properties of 18.N18.4.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint MoT.Sfc MoT.Anc

/-- The walk of colour `i` from the time `t` has a common quantum length with the properties of Lemma 18.1. -/
def WalkLength (γ : ℝ) (h : PlaneField) (c : Contour) (t : ℝ) (i : Side) : Prop :=
  let A := walk (γ ^ 2) c t i
  let ν := wallLen γ h A
  (A.start = pt (c.η t) ∧ A.finish = pole ∧ A.times pole = {1}) ∧
  (IsCommonLength γ h A ν ∧ (∀ a, ν {a} = 0) ∧ (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) ∧
    (∀ b < 1, ν (Iic b) < ⊤) ∧ ν univ = ⊤) ∧
  ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0

/-- `m` is read in every shore chart of `A`, from either side, as the length on the line of the field in this chart. -/
def ChartLength (γ : ℝ) (h : PlaneField) (A : Curve) (m : Measure ℝ) : Prop :=
  ∀ (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart A i F J u →
    m.restrict (u '' J) = ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J).map u

/-! ### A length clock -/

theorem clock_noAtom {μ : Measure ℝ} (h : LengthClock μ) (a : ℝ) : μ {a} = 0 := by
  by_cases ha : a ∈ Ioo (0 : ℝ) 1
  swap
  · exact measure_mono_null (singleton_subset_iff.2 ha) h.carried
  have hfin : μ (Iic a) ≠ ⊤ := (h.finite a ha).ne
  have hsub : ∀ s : Set ℝ, s ⊆ Iic a → μ s ≠ ⊤ := fun s hs => ne_top_of_le_ne_top hfin (measure_mono hs)
  have hle : ∀ b ∈ Ioo (0 : ℝ) a, (μ {a}).toReal ≤ (μ (Iic a)).toReal - (μ (Iic b)).toReal := by
    intro b hb
    have h1 : μ (Iic b) + μ {a} ≤ μ (Iic a) := by
      rw [← measure_union (disjoint_singleton_right.2 (show a ∉ Iic b from not_le.2 hb.2)) (measurableSet_singleton a)]
      exact measure_mono (union_subset (Iic_subset_Iic.2 hb.2.le) (by simp))
    have h2 := ENNReal.toReal_mono hfin h1
    rw [ENNReal.toReal_add (hsub _ (Iic_subset_Iic.2 hb.2.le)) (hsub _ (by simp))] at h2
    linarith
  have ht : Tendsto (fun b => (μ (Iic a)).toReal - (μ (Iic b)).toReal) (𝓝[<] a) (𝓝 0) := by
    have h1 := (h.cont.continuousAt (Ioo_mem_nhds ha.1 ha.2)).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio a))
    have h2 := (tendsto_const_nhds (x := (μ (Iic a)).toReal) (f := 𝓝[<] a)).sub h1
    rwa [sub_self] at h2
  have h0 : (μ {a}).toReal ≤ 0 :=
    ge_of_tendsto ht (by filter_upwards [Ioo_mem_nhdsLT ha.1] with b hb using hle b hb)
  have := le_antisymm h0 ENNReal.toReal_nonneg
  exact ((ENNReal.toReal_eq_zero_iff _).1 this).resolve_right (hsub _ (by simp))

theorem clock_pos {μ : Measure ℝ} (h : LengthClock μ) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    0 < μ (Ioo a b) := by
  obtain ⟨s, has, hsb⟩ := exists_between hab
  obtain ⟨t, hst, htb⟩ := exists_between hsb
  have hs : s ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt has, hsb.trans_le hb⟩
  have ht : t ∈ Ioo (0 : ℝ) 1 := ⟨hs.1.trans hst, htb.trans_le hb⟩
  have hlt := h.mono hs ht hst
  refine pos_iff_ne_zero.2 fun h0 => ?_
  have h1 : μ (Iic t) ≤ μ (Iic s) := by
    have hsub : Iic t ⊆ Iic s ∪ Ioo a b := fun x hx =>
      (le_or_gt x s).imp id fun hxs => ⟨has.trans hxs, lt_of_le_of_lt hx htb⟩
    exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [h0, add_zero]))
  exact (ENNReal.toReal_mono (h.finite s hs).ne h1).not_gt hlt

theorem clock_finite {μ : Measure ℝ} (h : LengthClock μ) (b : ℝ) (hb : b < 1) : μ (Iic b) < ⊤ := by
  obtain ⟨t, ht1, ht2⟩ := exists_between (max_lt hb zero_lt_one)
  exact (measure_mono (Iic_subset_Iic.2 ((le_max_left _ _).trans ht1.le))).trans_lt
    (h.finite t ⟨(le_max_right _ _).trans_lt ht1, ht2⟩)

theorem clock_univ {μ : Measure ℝ} (h : LengthClock μ) : μ univ = ⊤ := by
  by_contra hne
  have h1 : (μ univ).toReal + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.2 (by positivity)
  rw [← h.onto] at h1
  obtain ⟨t, -, ht⟩ := h1
  have := ENNReal.toReal_mono hne (measure_mono (μ := μ) (subset_univ (Iic t)))
  simp only at ht
  linarith

theorem multiple_null {μ : Measure ℝ} {A : Curve} (h : LengthClock μ) (hm : μ (multipleTimes A) = 0) :
    μ {a ∈ unitInterval | A.run a ∈ A.multiple} = 0 := by
  refine measure_mono_null (t := multipleTimes A ∪ (Ioo (0 : ℝ) 1)ᶜ) ?_ (measure_union_null hm h.carried)
  rintro a ⟨-, hmu⟩
  by_cases h01 : a ∈ Ioo (0 : ℝ) 1
  swap
  · exact Or.inr h01
  obtain ⟨s, t, hs, ht, hst⟩ := Set.one_lt_encard_iff.1 (show 1 < (A.times (A.run a)).encard from hmu)
  refine Or.inl ⟨h01, ?_⟩
  by_cases hsa : s = a
  · exact ⟨t, ht.1, fun e => hst (hsa.trans e.symm), ht.2⟩
  · exact ⟨s, hs.1, hsa, hs.2⟩

/-! ### The walls of a piece are shore charts -/

/-- The times which a wall of a piece runs are seen from the open side opposite to the name of the wall. -/
theorem wall_seen {A : Curve} (hA : A.finish = pole) {p : Piece} (hp : IsPiece planeRegion (fun _ => A) p) (s : Side) :
    Ioo (p.a s) (p.b s) ⊆ seen A s.opp := by
  obtain ⟨hcomp, hs⟩ := hp
  obtain ⟨⟨hE, -, -⟩, ha, -, hb, hc, hm, him, hv⟩ := hs s
  have htr : planeRegion \ (A.trace ∪ A.trace) = A.traceᶜ := by
    have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [← hA]; rfl⟩
    ext x
    rw [union_self]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (show x ≠ pole from fun e => h (e ▸ hpole))
    exact ⟨z, mem_univ _, rfl⟩
  rw [htr] at hcomp
  have hsub : Ioo (p.a s) (p.b s) ⊆ Ioo 0 1 := Ioo_subset_Ioo ha hb
  have key : ∀ (J : Set ℝ) (v : ℝ → ℝ), IsOpen J → J.OrdConnected → ContinuousOn v J →
      s.opp.select (StrictMonoOn v J) (StrictAntiOn v J) → v '' J = Ioo (p.a s) (p.b s) →
      (∀ y ∈ J, p.F (realPt y) = A.run (v y)) → Ioo (p.a s) (p.b s) ⊆ seen A s.opp := by
    intro J v ho hco hcv hmo himv hval t ht
    refine ⟨p.F, J, v, ⟨⟨p.U, hcomp, hE⟩, ho, hco, hcv, hmo, ?_, hval⟩, himv ▸ ht⟩
    exact fun y hy => hsub (himv ▸ mem_image_of_mem v hy)
  cases s
  · have hneg : ∀ y : ℝ, y ∈ Iio (0 : ℝ) → -y ∈ Ioi (0 : ℝ) := fun y hy => show (0 : ℝ) < -y from neg_pos.2 hy
    refine key (Iio 0) (fun y => p.u .left (-y)) isOpen_Iio ordConnected_Iio
      (hc.comp continuous_neg.continuousOn hneg) ?_ ?_ ?_
    · show StrictAntiOn (fun y => p.u .left (-y)) (Iio 0)
      exact fun x hx y hy hxy => hm (hneg y hy) (hneg x hx) (neg_lt_neg hxy)
    · rw [← him]
      ext t
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨-y, hneg y hy, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨-x, show -x < (0 : ℝ) from neg_lt_zero.2 hx, by simp⟩
    · intro y hy
      have := hv (-y) (hneg y hy)
      simpa [Side.sign] using this
  · refine key (Ioi 0) (p.u .right) isOpen_Ioi ordConnected_Ioi hc ?_ him ?_
    · show StrictMonoOn (p.u .right) (Ioi 0)
      exact hm
    · intro y hy
      have := hv y hy
      simpa [Side.sign] using this

/-- The length of a shore of the cut gives no mass to the times which are not seen from the opposite open side. -/
theorem shoreLen_unseen (γ : ℝ) (h : PlaneField) {A : Curve} (hA : A.finish = pole) {d : CutData}
    (hd : IsSlitCut γ (h, fun _ => A) d) (s : Side) : shoreLen γ d s (seen A s.opp)ᶜ = 0 := by
  set V : Set ℝ := ⋃ m, ⋃ _ : (d.out m).isSome, Ioo ((d.piece m).a s) ((d.piece m).b s) with hVdef
  have hVm : MeasurableSet V := .iUnion fun m => .iUnion fun _ => measurableSet_Ioo
  have hpiece : ∀ m, (d.out m).isSome → IsPiece planeRegion (fun _ => A) (d.piece m) := by
    intro m hm
    obtain ⟨⟨l', g⟩, he⟩ := Option.isSome_iff_exists.1 hm
    obtain ⟨l, f, c, hr, hp, -⟩ := hd.1 m l' g he
    unfold RawChain.single at hr
    split_ifs at hr
    simp only [Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl, rfl⟩ := hr
    exact hp
  have hV : V ⊆ seen A s.opp := iUnion_subset fun m => iUnion_subset fun hm => wall_seen hA (hpiece m hm) s
  refine measure_mono_null (compl_subset_compl.2 hV) ?_
  unfold shoreLen
  rw [Measure.sum_apply _ hVm.compl, ENNReal.tsum_eq_zero]
  intro m
  split_ifs with hm
  swap
  · rfl
  obtain ⟨-, -, -, hc, -, him, -⟩ := (hpiece m hm).2 s |>.2
  set β := bankLen γ (fieldAt d.out m) s with hβ
  have hβr : β.restrict (Ioi 0) = β := by
    rw [hβ]
    unfold bankLen
    rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
  have hu : AEMeasurable ((d.piece m).u s) β := hβr ▸ hc.aemeasurable measurableSet_Ioi
  have hae : ∀ᵐ t ∂β.map ((d.piece m).u s), t ∈ V := by
    refine (ae_map_iff hu hVm).2 ?_
    have : ∀ᵐ x ∂β, x ∈ Ioi (0 : ℝ) := hβr ▸ ae_restrict_mem measurableSet_Ioi
    filter_upwards [this] with x hx
    exact mem_iUnion₂.2 ⟨m, hm, him ▸ mem_image_of_mem _ hx⟩
  exact mem_ae_iff.1 hae

/-! ### The length of the curve -/

/-- **The length of a matched cut is the length of the curve**, once it is read in every shore chart. -/
theorem walkLength_of_cut {γ : ℝ} {h : PlaneField} {A : Curve} (hA : A.finish = pole) {d : CutData}
    (hd : IsSlitCut γ (h, fun _ => A) d) (hm : SlitMatches γ A d) (hc : ChartLength γ h A (shoreLen γ d .left)) :
    let ν := wallLen γ h A
    (IsCommonLength γ h A ν ∧ (∀ a, ν {a} = 0) ∧ (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) ∧
      (∀ b < 1, ν (Iic b) < ⊤) ∧ ν univ = ⊤) ∧
    ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0 := by
  intro ν
  have hL : IsCommonLength γ h A (shoreLen γ d .left) := by
    intro i
    refine ⟨?_, hc i⟩
    cases i
    · rw [hm.shores]
      exact shoreLen_unseen γ h hA hd .right
    · exact shoreLen_unseen γ h hA hd .left
  have hν : ν = shoreLen γ d .left := wallLen_eq hL
  have hk := hm.clock .left
  rw [hν]
  exact ⟨⟨hL, clock_noAtom hk, clock_pos hk, clock_finite hk, clock_univ hk⟩, multiple_null hk (hm.multiple .left)⟩

end MoT.Pf.S18_N4
