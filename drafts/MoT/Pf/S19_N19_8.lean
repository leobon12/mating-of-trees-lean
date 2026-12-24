import MoT.SfcCone
import MoT.Pf.S17_N17_3
import IGBlueprint.Lib.CurveMeasCore
import IGBlueprint.Lib.N1_2Restart
import MoT.Pf.S18_main

/-!
# Node 19.N19.8, the density clause

Before its merger with the walk from the origin, the walk from a point of a block of a half at time `0` is in the open
block at a dense set of times. The walk spends no length on the walls of time `0` before the merger (18.1: visits to the
walk of the other colour have no length, nor visits before the merger to the walk of the same colour), and its length
charges every interval. A point of the walk off the walls of time `0` is visited by the curve before and after the given
time, both times in the interior of the half, so it lies in the block of the given point by the second clause of 19.N19.3
(a block is left only through its closure), which is taken as the premise `BlockStays`.

`walk_dense` is the same clause for the representative of the part of the walk up to the merger.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.CurveMeas IGBlueprint.Lib.CurveBorel

variable {Ω : Type} [MeasurableSpace Ω]

/-- The second clause of the first part of 19.N19.3 at the time `0`: between two times at which the outward curve of a half
is in a block it stays in the closed block. -/
def BlockStays (c : Contour) : Prop :=
  ∀ e : Side, ∀ U : Set Sph, IsComp (onSphere (win (halfImage c 0 e))) U →
    ∀ s₁ s₂ s : ℝ, 0 < s₁ → pt (c.η (e.sign * s₁)) ∈ U → 0 < s₂ → pt (c.η (e.sign * s₂)) ∈ U → s ∈ Icc s₁ s₂ →
      pt (c.η (e.sign * s)) ∈ closure U

/-- A component of an open set of the plane, seen on the sphere, is open. -/
theorem isOpen_of_isComp {O : Set ℂ} {U : Set Sph} (hO : IsOpen O) (h : IsComp (pt '' O) U) : IsOpen U := by
  obtain ⟨z, ⟨z0, hz0, rfl⟩, rfl⟩ := h
  have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
  have h1 : connectedComponentIn (pt '' O) (pt z0) = pt '' connectedComponentIn O z0 := by
    refine Subset.antisymm ?_ ?_
    · have hsub : connectedComponentIn (pt '' O) (pt z0) ⊆ range pt :=
        (connectedComponentIn_subset _ _).trans (image_subset_range _ _)
      have hpre : IsPreconnected (pt ⁻¹' connectedComponentIn (pt '' O) (pt z0)) :=
        isPreconnected_connectedComponentIn.preimage_of_isOpenMap he.injective he.isOpenMap hsub
      have hmem : z0 ∈ pt ⁻¹' connectedComponentIn (pt '' O) (pt z0) :=
        mem_connectedComponentIn (mem_image_of_mem _ hz0)
      have hinO : pt ⁻¹' connectedComponentIn (pt '' O) (pt z0) ⊆ O := by
        intro w hw
        obtain ⟨w', hw', e⟩ := connectedComponentIn_subset _ _ hw
        exact he.injective e ▸ hw'
      intro y hy
      obtain ⟨w, rfl⟩ := hsub hy
      exact mem_image_of_mem _ (hpre.subset_connectedComponentIn hmem hinO hy)
    · exact (isPreconnected_connectedComponentIn.image _ he.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hz0)) (image_mono (connectedComponentIn_subset _ _))
  rw [h1]
  exact he.isOpenMap _ hO.connectedComponentIn

/-- **A point of the cut at a later time which is off the cut at time `0` lies in the block of the point of that time.** -/
theorem mem_block {c : Contour} (hc : c.proper) (hsurj : Function.Surjective c.η) (hB : BlockStays c) (e : Side)
    {V : Set Sph} (hV : IsComp (onSphere (win (halfImage c 0 e))) V) {s : ℝ} (hs : 0 < s)
    (hsV : pt (c.η (e.sign * s)) ∈ V) {w : ℂ} (hw : w ∈ MoT.Sfc.cut c (e.sign * s)) (hw0 : w ∉ MoT.Sfc.cut c 0) : pt w ∈ V := by
  have key : w ∈ halfImage c 0 e ∧ w ∉ halfImage c 0 e.opp ∧
      ∃ r₁ r₂ : ℝ, 0 < r₁ ∧ r₁ ≤ s ∧ s ≤ r₂ ∧ c.η (e.sign * r₁) = w ∧ c.η (e.sign * r₂) = w := by
    obtain ⟨⟨a, ha, haw⟩, ⟨b, hb, hbw⟩⟩ := hw
    cases e
    · simp only [Side.sign, neg_one_mul] at ha hb ⊢
      have h1 : w ∈ MoT.Sfc.past c 0 := ⟨a, le_trans (show a ≤ -s from ha) (by linarith), haw⟩
      have h2 : w ∉ MoT.Sfc.future c 0 := fun h => hw0 ⟨h1, h⟩
      have hb0 : b < 0 := not_le.1 fun h => h2 ⟨b, h, hbw⟩
      have hbs : -s ≤ b := hb
      have has : a ≤ -s := ha
      exact ⟨h1, h2, -b, -a, by linarith, by linarith, by linarith, by rw [neg_neg]; exact hbw,
        by rw [neg_neg]; exact haw⟩
    · simp only [Side.sign, one_mul] at ha hb ⊢
      have h1 : w ∈ MoT.Sfc.future c 0 := ⟨b, le_trans hs.le (show s ≤ b from hb), hbw⟩
      have h2 : w ∉ MoT.Sfc.past c 0 := fun h => hw0 ⟨h, h1⟩
      have ha0 : 0 < a := not_le.1 fun h => h2 ⟨a, h, haw⟩
      exact ⟨h1, h2, a, b, ha0, ha, hb, haw, hbw⟩
  obtain ⟨-, hoff, r₁, r₂, hr1, hr1s, hsr2, hw1, hw2⟩ := key
  have hclosed : IsClosed (halfImage c 0 e.opp) := by
    have he : IsOpenEmbedding (pt : ℂ → Sph) := OnePoint.isOpenEmbedding_coe
    have hp : IsProperMap c.η := by
      refine isProperMap_iff_tendsto_cocompact.2 ⟨hc.1, ?_⟩
      have h1 : Tendsto (pt ∘ c.η) (cocompact ℝ) (𝓝 pole) := by
        rw [cocompact_eq_atBot_atTop]; exact hc.2.1.sup hc.2.2
      have h2 : Tendsto c.η (cocompact ℝ) (comap pt (𝓝 (OnePoint.infty : Sph))) := tendsto_comap_iff.2 h1
      have h3 : comap ((↑) : ℂ → Sph) (𝓝 (OnePoint.infty : Sph)) = cocompact ℂ :=
        (OnePoint.comap_coe_nhds_infty (X := ℂ)).trans coclosedCompact_eq_cocompact
      exact h3 ▸ h2
    cases e
    · exact hp.isClosedMap _ isClosed_Ici
    · exact hp.isClosedMap _ isClosed_Iic
  have hsub : (halfImage c 0 e.opp)ᶜ ⊆ halfImage c 0 e := by
    intro y hy
    obtain ⟨t, rfl⟩ := hsurj y
    cases e
    · rcases le_total t 0 with h | h
      · exact ⟨t, h, rfl⟩
      · exact absurd ⟨t, h, rfl⟩ hy
    · rcases le_total t 0 with h | h
      · exact absurd ⟨t, h, rfl⟩ hy
      · exact ⟨t, h, rfl⟩
  have hint : w ∈ interior (halfImage c 0 e) := interior_maximal hsub hclosed.isOpen_compl hoff
  have hW : pt w ∈ onSphere (win (halfImage c 0 e)) := mem_image_of_mem _ hint
  set U : Set Sph := connectedComponentIn (onSphere (win (halfImage c 0 e))) (pt w) with hU
  have hUc : IsComp (onSphere (win (halfImage c 0 e))) U := ⟨_, hW, rfl⟩
  have hwU : pt w ∈ U := mem_connectedComponentIn hW
  have hcl : pt (c.η (e.sign * s)) ∈ closure U :=
    hB e U hUc r₁ r₂ s hr1 (hw1 ▸ hwU) (hr1.trans_le (hr1s.trans hsr2)) (hw2 ▸ hwU) ⟨hr1s, hsr2⟩
  have hVo : IsOpen V := isOpen_of_isComp (O := interior (halfImage c 0 e)) isOpen_interior
    (show IsComp (pt '' interior (halfImage c 0 e)) V from hV)
  obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.1 hcl V hVo hsV
  obtain ⟨z, -, hz⟩ := hV
  have e1 : V = connectedComponentIn (onSphere (win (halfImage c 0 e))) y := by
    rw [hz]; exact connectedComponentIn_eq (hz ▸ hyV)
  have e2 : U = connectedComponentIn (onSphere (win (halfImage c 0 e))) y := by
    rw [hU]; exact connectedComponentIn_eq hyU
  rw [e1, ← e2]
  exact hwU

/-- **The density, for good walks.** -/
theorem dense_of_good {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (G : GoodWalks γ h c S) (hc : c.proper)
    (hsurj : Function.Surjective c.η) (hB : BlockStays c) (h0 : (0 : ℝ) ∈ S) (e : Side) {V : Set Sph}
    (hV : IsComp (onSphere (win (halfImage c 0 e))) V) (i : Side) {s : ℝ} (hs : 0 < s) (htS : e.sign * s ∈ S)
    (hsV : pt (c.η (e.sign * s)) ∈ V) :
    let B := walk (γ ^ 2) c (e.sign * s) i
    let m := B.merger (walk (γ ^ 2) c 0 i)
    Icc 0 m.1 ⊆ closure {a ∈ Icc 0 m.1 | B.run a ∈ V} := by
  intro B m
  set t : ℝ := e.sign * s with ht
  have ht0 : t ≠ 0 := by
    cases e <;> simp only [ht, Side.sign, neg_one_mul, one_mul] <;> linarith
  have hm : m.1 ∈ Ioo (0 : ℝ) 1 := (G.merge t htS 0 h0 ht0 i).1.1
  obtain ⟨-, hfull, -⟩ := (G.common t htS i).2.1, (G.common t htS i).2.2.1, trivial
  have hsame := G.same t htS 0 h0 ht0 i
  have hother := G.other t htS 0 h0 i
  set bad : Set ℝ := {a ∈ Ioo 0 m.1 | B.run a ∈ (walk (γ ^ 2) c 0 i).trace} ∪
    {a ∈ Ioo 0 1 | B.run a ∈ (walk (γ ^ 2) c 0 i.opp).trace} with hbad
  have hnull : wallLen γ h B bad = 0 := measure_union_null hsame hother
  have good : ∀ a ∈ Ioo 0 m.1, a ∉ bad → B.run a ∈ V := by
    intro a ha hab
    have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha.2.trans hm.2⟩
    have haI : a ∈ unitInterval := ⟨ha1.1.le, ha1.2.le⟩
    have hfin : B.run a ≠ pole := by
      intro hp
      have h1 : a ∈ B.times pole := ⟨haI, hp⟩
      rw [(G.ends t htS i).2.2] at h1
      exact ha1.2.ne h1
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hfin
    have hwB : w ∈ B.finiteTrace := ⟨a, haI, hw.symm⟩
    have hwt : w ∈ MoT.Sfc.cut c t := by
      rw [G.frontier t htS]
      cases i
      · exact Or.inl hwB
      · exact Or.inr hwB
    have hw0 : w ∉ MoT.Sfc.cut c 0 := by
      rw [G.frontier 0 h0]
      intro hcut
      have key : ∀ j : Side, pt w ∈ (walk (γ ^ 2) c 0 j).trace → False := by
        intro j hj
        by_cases hij : j = i
        · subst hij
          exact hab (Or.inl ⟨ha, hw ▸ hj⟩)
        · have : j = i.opp := by cases i <;> cases j <;> first | rfl | exact absurd rfl hij
          subst this
          exact hab (Or.inr ⟨ha1, hw ▸ hj⟩)
      rcases hcut with h1 | h1
      · exact key .left h1
      · exact key .right h1
    exact hw ▸ mem_block hc hsurj hB e hV hs hsV hwt hw0
  intro a ha
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hlt : max 0 (a - ε) < min m.1 (a + ε) :=
    max_lt (lt_min hm.1 (by linarith [ha.1])) (lt_min (by linarith [ha.2]) (by linarith))
  have hpos := hfull _ _ (le_max_left _ _) hlt ((min_le_left _ _).trans hm.2.le)
  have : ¬ Ioo (max 0 (a - ε)) (min m.1 (a + ε)) ⊆ bad := fun hsub =>
    hpos.ne' (measure_mono_null hsub hnull)
  obtain ⟨b, hb, hbb⟩ := not_subset.1 this
  have hbm : b ∈ Ioo 0 m.1 := ⟨(le_max_left _ _).trans_lt hb.1, hb.2.trans_le (min_le_left _ _)⟩
  refine ⟨b, ⟨⟨hbm.1.le, hbm.2.le⟩, good b hbm hbb⟩, ?_⟩
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hb.2.trans_le (min_le_right _ _)], by linarith [(le_max_right _ _).trans_lt hb.1]⟩

/-- **19.N19.8 (D)**, from the second clause of 19.N19.3. -/
theorem n19_8_dense (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hB : ∀ᵐ x ∂P, BlockStays (quantumCurve γ (h x) (ξ x))) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V → ∀ i : Side,
        ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
          let B := walk (γ ^ 2) η (e.sign * s) i
          let m := B.merger (walk (γ ^ 2) η 0 i)
          Icc 0 m.1 ⊆ closure {a ∈ Icc 0 m.1 | B.run a ∈ V} := by
  have hG := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1
  filter_upwards [hG, hB, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x G hBx hclk
  intro η e V hV i
  obtain ⟨-, hproper, hsurj, -, -, -⟩ := hclk
  have G' : ∀ᵐ t : ℝ, GoodWalks γ (h x) η (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range (fun _ : Fin 1 => t)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae G
  have G'' : ∀ᵐ s : ℝ, GoodWalks γ (h x) η (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range (fun _ : Fin 1 => e.sign * s)) := by
    cases e
    · simp only [Side.sign, neg_one_mul]
      exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae G'
    · simpa only [Side.sign, one_mul] using G'
  filter_upwards [G''] with s hs hs0 hsV
  exact dense_of_good hs hproper hsurj hBx (Or.inl (Or.inr ⟨0, rfl⟩)) e hV i hs0 (Or.inr ⟨0, rfl⟩) hsV

/-! ### The same clause for the representative of the part up to the merger -/

section Rep

attribute [local instance] IGBlueprint.Lib.CurveBorel.sphMetric

/-- The representative of a curve which is constant on an interval of times is constant. -/
theorem rep_const (c : Curve) {a b : unitInterval} (hab : a < b)
    (hc : ∀ t, a ≤ t → t ≤ b → c.rep t = c.rep a) (u v : unitInterval) : c.rep u = c.rep v := by
  have hclk : ∀ t : unitInterval, Curve.clock c.rep t = (t : ℝ) * Curve.clock c.rep 1 :=
    (Classical.epsilon_spec (N4_3Rep.hasRep c)).2
  have h1 := N1_1.clock_eq_of_const c.rep hab.le hc
  have hL : Curve.clock c.rep 1 = 0 := by
    rw [hclk a, hclk b] at h1
    have : ((b : ℝ) - a) * Curve.clock c.rep 1 = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · have : (a : ℝ) < b := hab
      linarith
    · exact h
  have h0 : ∀ u : unitInterval, c.rep 0 = c.rep u := fun u =>
    N4_3Rep.eq_of_clock_eq c.rep (show (0 : unitInterval) ≤ u from u.2.1)
      (by rw [N4_3Rep.clock_zero, hclk u, hL, mul_zero])
  exact (h0 u).symm.trans (h0 v)

/-- Density of the times in an open set passes to a raw curve at distance zero which is constant on no interval. -/
theorem dense_of_cost_zero {q p : RawCurve} (h0 : matchCost q p = 0)
    (light : ∀ s t : unitInterval, s < t → ∃ r, s < r ∧ r < t ∧ q r ≠ q s) {V : Set Sph}
    (hD : Dense {u : unitInterval | p u ∈ V}) : Dense {r : unitInterval | q r ∈ V} := by
  have near : ∀ n : ℕ, ∃ e : unitInterval ≃o unitInterval, ∀ u, dist (q u) (p (e u)) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt
      (show matchCost q p < 1 / ((n : ℝ) + 1) by rw [h0]; positivity)
    exact ⟨e, fun u => (CurveBorel.dist_le_sdist _ _).trans ((CurveBorel.le_mc q p e u).trans he.le)⟩
  choose e he using near
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have lim : ∀ x : ℕ → unitInterval, ∃ y, Tendsto x U (𝓝 y) := fun x => by
    obtain ⟨y, -, hy⟩ := isCompact_univ.ultrafilter_le_nhds (U.map x) (by simp)
    exact ⟨y, hy⟩
  choose b hb using fun r => lim fun n => e n r
  have small : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) U (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hU
  have hq : ∀ r, q r = p (b r) := fun r => by
    have t1 : Tendsto (fun n => p (e n r)) U (𝓝 (p (b r))) := (p.continuous.tendsto _).comp (hb r)
    have t2 : Tendsto (fun n => p (e n r)) U (𝓝 (q r)) := tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun n => by rw [dist_comm]; exact he n r) small)
    exact tendsto_nhds_unique t2 t1
  have bm : Monotone b := fun u v huv =>
    le_of_tendsto_of_tendsto' (hb u) (hb v) fun n => (e n).monotone huv
  refine dense_of_exists_between fun s t hst => ?_
  obtain ⟨r1, r1s, r1t⟩ := exists_between hst
  obtain ⟨r2, r12, rr, hne⟩ := light r1 t r1t
  have hlt : b r1 < b r2 := lt_of_le_of_ne (bm r12.le) fun h => hne (by rw [hq r2, hq r1, h])
  obtain ⟨u, huV, u1, u2⟩ := hD.exists_between hlt
  have mem : ∀ᶠ n in (U : Filter ℕ), (e n).symm u ∈ Icc r1 r2 := by
    filter_upwards [(hb r1).eventually (gt_mem_nhds u1), (hb r2).eventually (lt_mem_nhds u2)] with n m1 m2
    exact ⟨((e n).symm_apply_apply r1).symm.trans_le ((e n).symm.monotone m1.le),
      ((e n).symm.monotone m2.le).trans_eq ((e n).symm_apply_apply r2)⟩
  have hcl : p u ∈ closure (q '' Icc r1 r2) := by
    refine mem_closure_of_tendsto (f := fun n => q ((e n).symm u)) (b := (U : Filter ℕ)) ?_
      (mem.mono fun n hn => mem_image_of_mem _ hn)
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) small)
    simpa only [OrderIso.apply_symm_apply] using he n ((e n).symm u)
  rw [(isCompact_Icc.image q.continuous).isClosed.closure_eq] at hcl
  obtain ⟨r, hr, hqr⟩ := hcl
  exact ⟨r, show q r ∈ V from hqr ▸ huV, r1s.trans_le hr.1, hr.2.trans_lt rr⟩

/-- The density of the times of a walk in an open set up to a time `m`, for the representative of the part. -/
theorem dense_rep_part (B : Curve) {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) {V : Set Sph} (hV : IsOpen V)
    (h0 : B.run 0 ∈ V) (hD : Icc 0 m ⊆ closure {a ∈ Icc 0 m | B.run a ∈ V}) :
    Dense {u : unitInterval | (B.part 0 m).rep u ∈ V} := by
  set p : RawCurve := partOf B.rep 0 m with hp
  set W : Curve := B.part 0 m with hW
  have hpu : ∀ u : unitInterval, p u = B.run (u * m) := by
    intro u
    have hmem : (u : ℝ) * m ∈ unitInterval :=
      ⟨mul_nonneg u.2.1 hm.1.le, mul_le_one₀ u.2.2 hm.1.le hm.2.le⟩
    rw [N17_2Window.run_eq]
    change B.rep (aff 0 m u) = B.rep (projIcc 0 1 zero_le_one (u * m))
    congr 1
    simp only [aff, zero_add, sub_zero, mul_comm]
  have cost : matchCost W.rep p = 0 := by
    rw [← CurveBorel.dist_ofRaw, CurveMeas.ofRaw_rep, hW, part_eq_partOf, dist_self]
  have pD : Dense {u : unitInterval | p u ∈ V} := by
    refine dense_of_exists_between fun s t hst => ?_
    have hst' : (s : ℝ) < t := hst
    have hsm : (s : ℝ) * m < t * m := mul_lt_mul_of_pos_right hst' hm.1
    have htm : (t : ℝ) * m ≤ m := mul_le_of_le_one_left hm.1.le t.2.2
    have hsm0 : 0 ≤ (s : ℝ) * m := mul_nonneg s.2.1 hm.1.le
    have hmid : ((s : ℝ) * m + t * m) / 2 ∈ Icc 0 m := ⟨by linarith, by linarith⟩
    obtain ⟨a, ⟨-, haV⟩, ha⟩ := Metric.mem_closure_iff.1 (hD hmid) (((t : ℝ) * m - s * m) / 2) (by linarith)
    rw [Real.dist_eq, abs_lt] at ha
    have h1 : (s : ℝ) * m < a := by linarith [ha.2]
    have h2 : a < t * m := by linarith [ha.1]
    have q1 : (s : ℝ) < a / m := (lt_div_iff₀ hm.1).2 h1
    have q2 : a / m < t := (div_lt_iff₀ hm.1).2 h2
    have hq : a / m ∈ unitInterval := ⟨le_trans s.2.1 q1.le, le_trans q2.le t.2.2⟩
    refine ⟨⟨a / m, hq⟩, ?_, q1, q2⟩
    change p ⟨a / m, hq⟩ ∈ V
    rw [hpu]
    change B.run (a / m * m) ∈ V
    rwa [div_mul_cancel₀ _ hm.1.ne']
  by_cases hlight : ∀ s t : unitInterval, s < t → ∃ r, s < r ∧ r < t ∧ W.rep r ≠ W.rep s
  · exact dense_of_cost_zero cost hlight pD
  · push Not at hlight
    obtain ⟨s, t, hst, hc⟩ := hlight
    obtain ⟨a, sa, at'⟩ := exists_between hst
    obtain ⟨b, ab, bt⟩ := exists_between at'
    have hconst : ∀ u v, W.rep u = W.rep v := rep_const W ab fun r h1 h2 =>
      (hc r (sa.trans_le h1) (h2.trans_lt bt)).trans (hc a sa at').symm
    have hpW : ∀ u, p u = W.rep 0 := by
      intro u
      refine dist_le_zero.1 (le_of_forall_pos_le_add fun ε hε => ?_)
      obtain ⟨e, he⟩ := CurveBorel.exists_mc_lt (show matchCost W.rep p < ε by rw [cost]; exact hε)
      have h1 := (CurveBorel.le_mc W.rep p e (e.symm u)).trans he.le
      rw [hconst (e.symm u) 0, e.apply_symm_apply] at h1
      rw [zero_add, dist_comm]
      exact (CurveBorel.dist_le_sdist _ _).trans h1
    have hW0 : W.rep 0 ∈ V := by
      have : p 0 = B.run 0 := by rw [hpu]; simp
      rw [← hpW 0, this]; exact h0
    exact fun x => subset_closure (show W.rep x ∈ V from hconst 0 x ▸ hW0)

/-- **Up to its merger with the walk from the origin, the walk from a point of a block is in the open block at a dense set
of times**, for the representative of this part of the walk; from the second clause of 19.N19.3. -/
theorem walk_dense (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (hB : ∀ᵐ x ∂P, BlockStays (quantumCurve γ (h x) (ξ x))) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V → ∀ i : Side,
      ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
        let B := walk (γ ^ 2) η (e.sign * s) i
        Dense {u : unitInterval | (B.part 0 (B.merger (walk (γ ^ 2) η 0 i)).1).rep u ∈ V} := by
  have hG := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 1).1
  filter_upwards [n19_8_dense γ hγ P h ξ hC hB, hG] with x hx G
  intro η e V hV i
  have G' : ∀ᵐ t : ℝ, GoodWalks γ (h x) η (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range (fun _ : Fin 1 => t)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae G
  have G'' : ∀ᵐ s : ℝ, GoodWalks γ (h x) η (markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range (fun _ : Fin 1 => e.sign * s)) := by
    cases e
    · simp only [Side.sign, neg_one_mul]
      exact (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae G'
    · simpa only [Side.sign, one_mul] using G'
  filter_upwards [hx e V hV i, G''] with s hs hg hs0 hsV B
  have htS : e.sign * s ∈ markTimes η (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪
      range (fun _ : Fin 1 => e.sign * s) := Or.inr ⟨0, rfl⟩
  have ht0 : e.sign * s ≠ 0 := by
    cases e <;> simp only [Side.sign, neg_one_mul, one_mul] <;> linarith
  have hm := (hg.merge _ htS 0 (Or.inl (Or.inr ⟨0, rfl⟩)) ht0 i).1.1
  have hVo : IsOpen V := isOpen_of_isComp (O := interior (halfImage η 0 e)) isOpen_interior
    (show IsComp (pt '' interior (halfImage η 0 e)) V from hV)
  have hstart : B.run 0 ∈ V := by
    have : B.start = pt (η.η (e.sign * s)) := (hg.ends _ htS i).1
    rw [show B.run 0 = B.start from rfl, this]; exact hsV
  exact dense_rep_part B hm hVo hstart (hs hs0 hsV)

end Rep

end MoT.Pf.S19_N19_8
