import MoT.Sec21H1
import MoT.Pf.S19_N19_U
import MoT.SkBDef

/-!
# Bridge for 21.H1, 21.H2: the words of the two forms

* `landing_read`: `Sec21H.landing` is contained in the graph of the timed curve `b n` of a `HalfLift` (up to the change of the chart).
* `sameHat_of_halfSame`: the only lemma which depends on the definition `Sec21H.halfSame`.
* `ReadFacts`: the traversal intervals; `tsum_blocks`: sums over components are sums over the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.SkB MoT.Sec21H MoT.Pf.S19_N19_U

namespace MoT.S21BR

variable {γ : ℝ} {h : PlaneField} {c : Contour} {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)} {V : ℕ → Region}
  {F : ℕ → SphereMap} {b : ℕ → ℝ → Sph}

theorem pole_notMem {U : Region} (hU : IsComp (openHalf c a e) U) : pole ∉ U := by
  obtain ⟨z, -, hz⟩ := hU
  intro hm
  rw [hz] at hm
  obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hm
  exact OnePoint.coe_ne_infty w hw

/-- The graph of the landing points is in the graph of the timed curve; `D` is the change of the chart. -/
theorem landing_read {U : Region} {p : Dec hWin 1} {G f D : SphereMap} {β : ℝ → Sph} (H : BeadLift γ h c a e U p G β)
    (hf : MapsTo f half U) (hD : Continuous D) (hDm : MapsTo D half half) (hfD : EqOn f (G ∘ D) half) {w : Sph} {u : ℝ}
    (hw : (w, u) ∈ landing c a e f) : u ∈ beadTimes c a e U ∧ β u = D w := by
  obtain ⟨x, y, hG⟩ := H.chart
  have hcl : IsClosed {q : Sph × ℝ | q.2 ∈ beadTimes c a e U ∧ β q.2 = D q.1} := by
    have h1 : IsClosed (Prod.snd ⁻¹' beadTimes c a e U : Set (Sph × ℝ)) := isClosed_closure.preimage continuous_snd
    have h2 : ContinuousOn (fun q : Sph × ℝ => (β q.2, D q.1)) (Prod.snd ⁻¹' beadTimes c a e U) :=
      (H.cont.comp continuous_snd.continuousOn fun _ hq => hq).prodMk (hD.comp continuous_fst).continuousOn
    exact h2.preimage_isClosed_of_isClosed h1 isClosed_diagonal
  refine closure_minimal ?_ hcl hw
  rintro ⟨w, u⟩ ⟨-, hwh, hwu⟩
  have hwu : f w = outPath c a e u := hwu
  have hV : outPath c a e u ∈ U := hwu ▸ hf hwh
  have hB : u ∈ beadTimes c a e U := subset_closure hV
  obtain ⟨h1, h2⟩ := H.maps u hB
  refine ⟨hB, hG.1.1.2.2.1.injOn ?_ (hDm hwh) ?_⟩
  · by_contra hc
    exact chart_outside hG.1 (pole_notMem H.comp) h1 hc (h2 ▸ hV)
  · exact h2.trans (hwu.symm.trans (hfD hwh))

/-- **The bridge for `halfSame`** (nothing else depends on this definition). The two clauses on the curve are those of
`n17_1_balls` in the clock of `c`. -/
theorem sameHat_of_halfSame (H : HalfLift γ h c a e r V F b) (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ ρ > 0, c.η ⁻¹' Metric.ball z ρ ⊆ Ioo s t) {u v : ℝ} (hS : halfSame c a e u v) :
    SameHat c a e r V b u v := by
  rcases hS with h1 | ⟨U, f, β, hU, ⟨⟨x, y, hf⟩, h2, h3, h4, h5⟩, w, hwu, hwv⟩
  · exact Or.inl h1
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := H.all U hU
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  have hL := (H.entry n l p hlp).2
  obtain ⟨x', y', hF⟩ := hL.chart
  have hpole : pole ∉ V n := pole_notMem hU
  obtain ⟨t, ht, heq, -⟩ := chart_unique hF.1 hf.1 hpole hL.start hL.finish hL.trace h2 h3 h4 (hL.block.trans h5.symm)
    (fun G hG => enters_inBlock hc hs hb a e (trace_inBlock hL.isBlock) G (hG.trans h5))
  have hDm : MapsTo (atInfinity (mulChart (t : ℂ))) half half := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨(t : ℂ) * z, ?_, rfl⟩
    show (0 : ℝ) < ((t : ℂ) * z).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos ht hz
  have hfm : MapsTo f half (V n) := hf.1.1.2.2.1.mapsTo
  have hfD : EqOn f (F n ∘ atInfinity (mulChart (t : ℂ))) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : pt z ∈ half := ⟨z, hz, rfl⟩
    have h6 : value (f (pt z)) = value (F n (pt ((t : ℂ) * z))) := heq hz
    have h7 : F n (pt ((t : ℂ) * z)) ∈ V n := hF.1.1.2.2.1.mapsTo (hDm hz')
    have h8 := IGBlueprint.Lib.N17_2Chart.pt_value (fun h => hpole (h ▸ hfm hz') : f (pt z) ≠ pole)
    have h9 := IGBlueprint.Lib.N17_2Chart.pt_value (fun h => hpole (h ▸ h7) : F n (pt ((t : ℂ) * z)) ≠ pole)
    show f (pt z) = F n (pt ((t : ℂ) * z))
    rw [← h8, ← h9, h6]
  have hD := continuous_dil (Complex.ofReal_ne_zero.2 ht.ne')
  obtain ⟨hu1, hu2⟩ := landing_read hL hfm hD hDm hfD hwu
  obtain ⟨hv1, hv2⟩ := landing_read hL hfm hD hDm hfD hwv
  exact Or.inr ⟨n, hn, hu1, hv1, hu2.trans hv2.symm⟩

/-- The curve in the quantum clock: proper, onto, and every time interval contains all visits of a ball. -/
theorem curve_facts {Ω : Type} [MeasurableSpace Ω] (hγ : γ ∈ Ioo 0 2) {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      η.proper ∧ Function.Surjective η.η ∧ ∀ s t, s < t → ∃ z, ∃ ρ > 0, η.η ⁻¹' Metric.ball z ρ ⊆ Ioo s t := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs] with x hx hbx
  obtain ⟨-, hp, hs, -, -, τ, -, -, hξ⟩ := hx
  refine ⟨hp, hs, fun s t hst => ?_⟩
  obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm s) (τ.symm t) (τ.symm.strictMono hst)
  refine ⟨z, ρ, hρ, fun u hu => ?_⟩
  have h1 : τ.symm u ∈ Ioo (τ.symm s) (τ.symm t) := by
    refine hsub ?_
    show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
    rw [hξ]
    show (quantumCurve γ (h x) (ξ x)).η (τ (τ.symm u)) ∈ Metric.ball z ρ
    rw [τ.apply_symm_apply]
    exact hu
  exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩

/-! ## The traversal intervals -/

theorem beadTimes_cases (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) :
    (∃ o d, 0 < o ∧ o < d ∧ beadTimes c a e (V n) = Icc o d) ∨ beadTimes c a e (V n) = Ici 0 := by
  rcases lt_or_ge 2 (γ ^ 2) with hk | hk
  · exact Or.inl ((R.thin hk).1 n hn)
  · obtain ⟨m, -, hm, he⟩ := R.thick hk
    exact Or.inr (hm n hn ▸ he)

theorem beadTimes_nonneg (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) : beadTimes c a e (V n) ⊆ Ici 0 := by
  rcases beadTimes_cases R hn with ⟨o, d, ho, -, he⟩ | he
  · rw [he]; exact fun u hu => ho.le.trans hu.1
  · exact he.subset

/-- The times of their `timesIn` are dense in the interval. -/
theorem closure_timesIn (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) :
    closure (timesIn c a e (V n)) = beadTimes c a e (V n) :=
  congrArg closure (Subset.antisymm (fun _ hu => hu.2) fun _ hu => ⟨beadTimes_nonneg R hn (subset_closure hu), hu⟩)

theorem mem_interior_of (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) {u : ℝ} (hu : u ∈ beadTimes c a e (V n))
    (h0 : b n u ≠ pt 0) (h1 : b n u ≠ pole) : u ∈ interior (beadTimes c a e (V n)) := by
  have h2 := mt (R.opening n hn u hu).2 h0
  have h3 := mt (R.closing n hn u hu).2 h1
  rcases beadTimes_cases R hn with ⟨o, d, -, hod, he⟩ | he
  · rw [he] at hu h2 h3 ⊢
    rw [interior_Icc]
    exact ⟨lt_of_le_of_ne hu.1 fun h => h2 (by rw [← h]; exact isLeast_Icc hod.le),
      lt_of_le_of_ne hu.2 fun h => h3 (by rw [h]; exact isGreatest_Icc hod.le)⟩
  · rw [he] at hu h2 ⊢
    rw [interior_Ici]
    exact lt_of_le_of_ne (mem_Ici.1 hu) fun h => h2 (by rw [← h]; exact isLeast_Ici)

theorem opening_notMem (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) {u : ℝ}
    (hu : u ∈ interior (beadTimes c a e (V n))) : b n u ≠ pt 0 := by
  intro h0
  obtain ⟨-, hl⟩ := (R.opening n hn u (interior_subset hu)).1 h0
  obtain ⟨v, hv, hvu⟩ := (mem_closure_iff_nhds.1 (by rw [closure_Iio]; exact self_mem_Iic : u ∈ closure (Iio u))) _
    (isOpen_interior.mem_nhds hu)
  exact absurd (hl (interior_subset hv)) (not_le.2 hvu)

/-- Outside the open interval all times of the block are on one side. -/
theorem side_of_notMem (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) {u : ℝ}
    (hu : u ∉ interior (beadTimes c a e (V n))) :
    (∀ v ∈ timesIn c a e (V n), v ≤ u) ∨ ∀ v ∈ timesIn c a e (V n), u ≤ v := by
  have hsub : timesIn c a e (V n) ⊆ beadTimes c a e (V n) := fun v hv => subset_closure hv.2
  rcases beadTimes_cases R hn with ⟨o, d, -, -, he⟩ | he
  · rw [he] at hu hsub
    rw [interior_Icc] at hu
    rcases le_or_gt u o with h1 | h1
    · exact Or.inr fun v hv => h1.trans (hsub hv).1
    · exact Or.inl fun v hv => (hsub hv).2.trans (not_lt.1 fun h => hu ⟨h1, h⟩)
  · rw [he] at hu
    rw [interior_Ici] at hu
    exact Or.inr fun v hv => (not_lt.1 hu).trans hv.1

/-- Inside the open interval there are times of the block on both sides. -/
theorem times_both (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) {u : ℝ}
    (hu : u ∈ interior (beadTimes c a e (V n))) :
    (∃ v ∈ timesIn c a e (V n), v < u) ∧ ∃ v ∈ timesIn c a e (V n), u < v := by
  have key : ∀ O : Set ℝ, IsOpen O → u ∈ closure O → ∃ v ∈ timesIn c a e (V n), v ∈ O := by
    intro O hO huO
    obtain ⟨v, hv1, hv2⟩ := mem_closure_iff.1 huO _ isOpen_interior hu
    have h3 : v ∈ closure (timesIn c a e (V n)) := closure_timesIn R hn ▸ interior_subset hv1
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 h3 _ hO hv2
    exact ⟨w, hw2, hw1⟩
  exact ⟨key (Iio u) isOpen_Iio (by rw [closure_Iio]; exact self_mem_Iic),
    key (Ioi u) isOpen_Ioi (by rw [closure_Ioi]; exact self_mem_Ici)⟩

/-- The order of the labels is their order of the blocks. -/
theorem lab_lt_iff (H : HalfLift γ h c a e r V F b) (R : HalfRead γ h c a e r V b) {j n : ℕ} (hj : (r j).isSome)
    (hn : (r n).isSome) :
    lab r j < lab r n ↔ V j ≠ V n ∧ ∀ u ∈ timesIn c a e (V j), ∀ v ∈ timesIn c a e (V n), u < v := by
  constructor
  · intro hl
    refine ⟨fun hV => ?_, fun u hu v hv => (R.order j n hj hn).1 hl u (subset_closure hu.2) v (subset_closure hv.2)⟩
    obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
    have : j = n := (H.all _ (H.entry n l p hlp).2.comp).unique ⟨hj, hV⟩ ⟨hn, rfl⟩
    exact lt_irrefl _ (this ▸ hl)
  · rintro ⟨hV, hlt⟩
    refine (R.order j n hj hn).2 fun u hu v hv => ?_
    have h1 : ∀ v ∈ timesIn c a e (V n), beadTimes c a e (V j) ⊆ Iic v := fun v hv => by
      rw [← closure_timesIn R hj]
      exact closure_minimal (fun u hu => (hlt u hu v hv).le) isClosed_Iic
    have h2 : beadTimes c a e (V n) ⊆ Ici u := by
      rw [← closure_timesIn R hn]
      exact closure_minimal (fun v hv => h1 v hv hu) isClosed_Ici
    refine lt_of_le_of_ne (h2 hv) ?_
    rintro rfl
    exact disjoint_left.1 (R.disjoint j n hj hn fun h => hV (h ▸ rfl)) hu hv

/-! ## Charts by the component, and sums over the components -/

/-- The chart of the list which belongs to a component. -/
def chartOf (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (F : ℕ → SphereMap) (U : Region) : SphereMap :=
  if H : ∃ n, (r n).isSome ∧ V n = U then F H.choose else id

theorem comp_of (H : HalfLift γ h c a e r V F b) {n : ℕ} (hn : (r n).isSome) : IsComp (openHalf c a e) (V n) := by
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  exact (H.entry n l p hlp).2.comp

theorem chartOf_eq (H : HalfLift γ h c a e r V F b) {n : ℕ} (hn : (r n).isSome) : chartOf r V F (V n) = F n := by
  have h1 : ∃ m, (r m).isSome ∧ V m = V n := ⟨n, hn, rfl⟩
  unfold chartOf
  rw [dite_eq_left h1, (H.all _ (comp_of H hn)).unique h1.choose_spec ⟨hn, rfl⟩]

theorem chartOf_block (H : HalfLift γ h c a e r V F b) (U : Region) (hU : IsComp (openHalf c a e) U) :
    ∃ β, BlockChart (outward c a e) U (chartOf r V F U) β := by
  obtain ⟨n, ⟨hn, rfl⟩, -⟩ := H.all U hU
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  have hL := (H.entry n l p hlp).2
  rw [chartOf_eq H hn]
  exact ⟨p.2 0, hL.chart, hL.start, hL.finish, hL.trace, hL.block⟩

/-- The field of an entry is the field of its component. -/
theorem fieldAt_eq (H : HalfLift γ h c a e r V F b) {n : ℕ} (hn : (r n).isSome) :
    fieldAt (forget r) n = chg γ hWin (localCoord (chartOf r V F (V n))) h := by
  obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
  rw [chartOf_eq H hn, ← (H.entry n l p hlp).2.field]
  simp [fieldAt, forget, RawChain.map, hlp]

theorem tsum_blocks (H : HalfLift γ h c a e r V F b) (φ : Region → ℝ≥0∞) (Q : Region → Prop) (R : ℕ → Prop)
    (hQ : ∀ j, (r j).isSome → (R j ↔ Q (V j))) :
    ∑' U : {U : Region // IsComp (openHalf c a e) U ∧ Q U}, φ U = ∑' j, if (r j).isSome ∧ R j then φ (V j) else 0 := by
  let E : {j // (r j).isSome ∧ R j} → {U : Region // IsComp (openHalf c a e) U ∧ Q U} := fun j =>
    ⟨V j, comp_of H j.2.1, (hQ j j.2.1).1 j.2.2⟩
  have hE : Function.Bijective E := by
    constructor
    · intro i j hij
      exact Subtype.ext ((H.all _ (comp_of H i.2.1)).unique ⟨i.2.1, rfl⟩ ⟨j.2.1, (congrArg Subtype.val hij).symm⟩)
    · rintro ⟨U, hU, hq⟩
      obtain ⟨n, ⟨hn, rfl⟩, -⟩ := H.all U hU
      exact ⟨⟨n, hn, (hQ n hn).2 hq⟩, rfl⟩
  rw [← (Equiv.ofBijective E hE).tsum_eq]
  refine (tsum_subtype {j | (r j).isSome ∧ R j} fun j => φ (V j)).trans (tsum_congr fun j => ?_)
  simp only [indicator_apply, mem_ofPred_eq]

/-- Their length up to a bank point is `bankPos`. -/
theorem bankPos_eq (H : HalfLift γ h c a e r V F b) (R : HalfRead γ h c a e r V b) {n : ℕ} (hn : (r n).isSome) (s : Side) (X : ℝ) :
    bankPos γ (forget r) s n X =
      (∑' U : {U : Region // IsComp (openHalf c a e) U ∧ U ≠ V n ∧ ∀ u ∈ timesIn c a e U, ∀ v ∈ timesIn c a e (V n), u < v},
        bankTotal γ (chg γ hWin (localCoord (chartOf r V F U.1)) h) s) +
          bankLen γ (chg γ hWin (localCoord (chartOf r V F (V n))) h) s (Ioc 0 X) := by
  have hs : ∀ j, ((forget r) j).isSome = (r j).isSome := fun j => Option.isSome_map
  have hl : ∀ j, lab (forget r) j = lab r j := fun j => by
    unfold lab forget RawChain.map
    cases r j <;> rfl
  unfold bankPos
  rw [fieldAt_eq H hn, tsum_blocks H (fun U => bankTotal γ (chg γ hWin (localCoord (chartOf r V F U)) h) s) _
    (fun j => lab r j < lab r n) fun j hj => lab_lt_iff H R hj hn]
  congr 1
  refine tsum_congr fun j => ?_
  rw [hs, hl, hl]
  refine ite_congr rfl (fun hj => ?_) fun _ => rfl
  rw [fieldAt_eq H hj.1]

end MoT.S21BR
