import MoT.Pf.S20_N1
import MoT.Pf.S18_N6b
import IGBlueprint.Lib.N7_3FinJoin
import IGBlueprint.Lib.N15_1Simple
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N1_1LiftCut
import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N27_1CurveSplit
import IGBlueprint.Lib.N17_2Raw
import IGBlueprint.Lib.N37_3MC
import MoT.SfcTest

/-!
# 20.N20.2: the landing time

`n20_2`: the point where the walks from two marked points merge is visited, between the two visit times, at a time `τ` which
is a Borel function of the curve, and it lies on the joining paths of pairs of marks whose visit times close up on `τ`. The
walk from the earlier mark of each pair joins the walk from the first point before the merger of the two given walks, or starts
with it; the walk from the later mark joins it exactly at the merger point.

The proof is a REDUCTION: it uses 20.N20.1, which rests on 18.1 (`MoT.Sfc.lemma18_1`) and on 17.N17.3
(`MoT.Sfc.quantum_clock`), neither of which is proved yet. It also uses the order of the mergers at marks
(`MoT.Pf.S18_N6.merger_order_marks`, proved).

`τ` is the last visit time of a marked point whose walk joins the walk from the first point strictly before the merger of the
two given walks (and the first visit time if there is none). The walks from marks visited after `τ` do not have this property,
and by the merger order they cannot join later either. The merger point therefore lies on the joining path of a mark just
before `τ` and a mark just after (`mem_join`, the tree property of the walks). By 20.N20.1 the joining path lies in the image
of the interval between the two visits.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N1_1
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N2

open MoT MoT.Sfc

local notation "I" => unitInterval

/-! ## Suffixes of curves -/

/-- The suffix of a reparametrised curve from the image of `t₀` is the suffix of the parametrisation from `t₀`. -/
theorem part_ofRaw_suffix {q : RawCurve} (hL : 0 < Curve.clock q 1) (t₀ : I) :
    (Curve.ofRaw q).part (N4_3Rep.Phi q t₀) 1 = Curve.ofRaw (sufRaw q t₀) := by
  rw [part_suffix (Curve.ofRaw q) (N4_3Rep.Phi q t₀)]
  set Φ : I := N4_3Rep.Phi q t₀ with hΦ
  have hmono : ∀ u : I, t₀ ≤ sufI t₀ u := fun u => by
    show (t₀ : ℝ) ≤ t₀ + (1 - t₀) * u
    have := mul_nonneg (sub_nonneg.2 t₀.2.2) u.2.1
    linarith
  have hge : ∀ u : I, Φ ≤ N4_3Rep.Phi q (sufI t₀ u) := fun u => N4_3Rep.Phi_mono q (hmono u)
  have hrep : ∀ t : I, (Curve.ofRaw q).rep (N4_3Rep.Phi q t) = q t := fun t => N1_1.rep_ofRaw_Phi hL t
  by_cases h1 : (Φ : ℝ) < 1
  · have hpos : (0 : ℝ) < 1 - Φ := sub_pos.2 h1
    let ψ : I → I := fun u => ⟨((N4_3Rep.Phi q (sufI t₀ u) : ℝ) - Φ) / (1 - Φ),
      div_nonneg (sub_nonneg.2 (hge u)) hpos.le,
      (div_le_one hpos).2 (sub_le_sub_right (N4_3Rep.Phi q (sufI t₀ u)).2.2 _)⟩
    have hsc : Continuous (sufI t₀) :=
      (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    have h1 : Continuous fun u => (N4_3Rep.Phi q (sufI t₀ u) : ℝ) :=
      continuous_subtype_val.comp ((N27_1.CurveSplit.continuous_Phi q).comp hsc)
    have hc : Continuous ψ :=
      Continuous.subtype_mk ((h1.sub (continuous_const (y := (Φ : ℝ)))).div_const _) _
    have hm : Monotone ψ := fun u v huv => by
      show ((N4_3Rep.Phi q (sufI t₀ u) : ℝ) - Φ) / (1 - Φ) ≤ ((N4_3Rep.Phi q (sufI t₀ v) : ℝ) - Φ) / (1 - Φ)
      have h : sufI t₀ u ≤ sufI t₀ v :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (show (u : ℝ) ≤ v from huv) (sub_nonneg.2 t₀.2.2))
      exact div_le_div_of_nonneg_right (sub_le_sub_right
        (show (N4_3Rep.Phi q (sufI t₀ u) : ℝ) ≤ N4_3Rep.Phi q (sufI t₀ v) from N4_3Rep.Phi_mono q h) _) hpos.le
    have hs0 : sufI t₀ 0 = t₀ := Subtype.ext (by show (t₀ : ℝ) + (1 - t₀) * 0 = t₀; ring)
    have hs1 : sufI t₀ 1 = 1 := Subtype.ext (by show (t₀ : ℝ) + (1 - t₀) * 1 = 1; ring)
    have hψ0 : ψ 0 = 0 := Subtype.ext (by
      show ((N4_3Rep.Phi q (sufI t₀ 0) : ℝ) - Φ) / (1 - Φ) = 0
      rw [hs0, ← hΦ, sub_self, zero_div])
    have hψ1 : ψ 1 = 1 := Subtype.ext (by
      show ((N4_3Rep.Phi q (sufI t₀ 1) : ℝ) - Φ) / (1 - Φ) = 1
      rw [hs1, N4_3Rep.Phi_one q hL]
      exact div_self hpos.ne')
    symm
    refine N6_3.ofRaw_comp_mono hc hm hψ0 hψ1 fun u => ?_
    have e : sufI Φ (ψ u) = N4_3Rep.Phi q (sufI t₀ u) := by
      apply Subtype.ext
      show (Φ : ℝ) + (1 - Φ) * (((N4_3Rep.Phi q (sufI t₀ u) : ℝ) - Φ) / (1 - Φ)) = N4_3Rep.Phi q (sufI t₀ u)
      rw [mul_div_cancel₀ _ hpos.ne']
      ring
    show q (sufI t₀ u) = (Curve.ofRaw q).rep (sufI Φ (ψ u))
    rw [e, hrep]
  · have h2 : Φ = 1 := Subtype.ext (le_antisymm Φ.2.2 (not_lt.1 h1))
    have hq : ∀ u : I, q (sufI t₀ u) = q 1 := fun u => by
      refine N4_3Rep.eq_of_Phi_eq q hL ?_
      rw [N4_3Rep.Phi_one q hL]
      refine le_antisymm (N4_3Rep.Phi q (sufI t₀ u)).2.2 ?_
      have := hge u
      rwa [h2] at this
    congr 1
    ext u
    show (Curve.ofRaw q).rep (sufI Φ u) = q (sufI t₀ u)
    have e : sufI Φ u = N4_3Rep.Phi q 1 := by
      rw [N4_3Rep.Phi_one q hL, h2]
      apply Subtype.ext
      show ((1 : I) : ℝ) + (1 - ((1 : I) : ℝ)) * u = 1
      simp
    rw [e, hrep, hq]

/-- The suffixes of a suffix are suffixes of the curve, in the same order. -/
theorem suffix_param (c : Curve) (x : I) (hne : c.run x ≠ c.run 1) :
    ∃ φ : I → I, Monotone φ ∧ Function.Surjective φ ∧ ∀ t : I, (c.part x 1).part (φ t) 1 = c.part (sufI x t) 1 := by
  set q := sufRaw c.rep x with hq
  have hx0 : sufI x 0 = x := Subtype.ext (by show (x : ℝ) + (1 - x) * 0 = x; ring)
  have hx1 : sufI x 1 = 1 := Subtype.ext (by show (x : ℝ) + (1 - x) * 1 = 1; ring)
  have h0 : q 0 ≠ q 1 := by
    show c.rep (sufI x 0) ≠ c.rep (sufI x 1)
    rw [hx0, hx1, ← N1_2.run_eq_rep c x, ← N1_2.run_eq_rep c 1]
    exact hne
  have hL : 0 < Curve.clock q 1 := by
    refine lt_of_le_of_ne (N4_3Rep.clock_nonneg q 1) fun h => h0 ?_
    exact N4_3Rep.eq_of_clock_eq q (show (0 : I) ≤ 1 from zero_le_one) (by rw [N4_3Rep.clock_zero, h])
  refine ⟨N4_3Rep.Phi q, N4_3Rep.Phi_mono q, N4_3Rep.Phi_surj q hL, fun t => ?_⟩
  rw [part_suffix c x, part_ofRaw_suffix hL t, part_suffix c (sufI x t)]
  congr 1
  ext u
  show c.rep (sufI x (sufI t u)) = c.rep (sufI (sufI x t) u)
  congr 1
  apply Subtype.ext
  show (x : ℝ) + (1 - x) * (t + (1 - t) * u) = x + (1 - x) * t + (1 - (x + (1 - x) * t)) * u
  ring

theorem run_ne_end {c : Curve} (hf : c.finish = pole) (ht : c.times pole = {1}) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    c.run x ≠ c.run 1 := by
  rw [show c.run 1 = pole from hf]
  intro h
  have : x ∈ c.times pole := ⟨⟨hx.1, hx.2.le⟩, h⟩
  rw [ht] at this
  exact hx.2.ne this

/-- A parameter of a suffix. -/
theorem exists_sufI {x r : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (hr : r ∈ Icc x 1) :
    ∃ t : I, (sufI ⟨x, hx.1, hx.2.le⟩ t : ℝ) = r := by
  have h : (0 : ℝ) < 1 - x := sub_pos.2 hx.2
  refine ⟨⟨(r - x) / (1 - x), div_nonneg (sub_nonneg.2 hr.1) h.le, (div_le_one h).2 (sub_le_sub_right hr.2 _)⟩, ?_⟩
  show x + (1 - x) * ((r - x) / (1 - x)) = r
  rw [mul_div_cancel₀ _ h.ne']
  ring

/-! ## The tree property of three walks -/

/-- A walk ends at `∞` and is there only at its end. -/
def Ends (c : Curve) : Prop := c.finish = pole ∧ c.times pole = {1}

/-- A point of `A` after the merger with `U` and not after the merger with `B` is visited by `U` no later than `U` joins
`B`. -/
theorem mem_join {A U B : Curve} (hA : Ends A) (hU : Ends U) (hB : Ends B)
    (hAU : IsLeast (A.tailPairs U) (A.merger U)) (hAB : IsLeast (A.tailPairs B) (A.merger B))
    (hUB : IsLeast (U.tailPairs B) (U.merger B)) {x0 : ℝ} (hx0I : x0 ∈ Ioo (0 : ℝ) 1)
    (hlt : (A.merger U).1 < x0) (hle : x0 ≤ (A.merger B).1) : A.run x0 ∈ U.run '' Icc 0 (U.merger B).1 := by
  obtain ⟨hx1, hy1, e1⟩ := hAU.1
  set x1 := (A.merger U).1
  set y1 := (A.merger U).2
  obtain ⟨hy3, hz3, e3⟩ := hUB.1
  set y3 := (U.merger B).1
  set z3 := (U.merger B).2
  -- the three parametrisations of the suffixes
  have ne : ∀ c : Curve, Ends c → ∀ x ∈ Ioo (0 : ℝ) 1, c.run x ≠ c.run 1 := fun c hc x hx =>
    run_ne_end hc.1 hc.2 ⟨hx.1.le, hx.2⟩
  obtain ⟨φA, mA, sA, pA⟩ := suffix_param A ⟨x1, Ioo_subset_Icc_self hx1⟩ (ne A hA _ hx1)
  obtain ⟨φU, mU, sU, pU⟩ := suffix_param U ⟨y1, Ioo_subset_Icc_self hy1⟩ (ne U hU _ hy1)
  -- the merger point on `U`
  obtain ⟨t0, ht0⟩ := exists_sufI ⟨hx1.1.le, hx1.2⟩ ⟨hlt.le, hx0I.2.le⟩
  obtain ⟨tr, htr⟩ := sU (φA t0)
  set r : ℝ := (sufI ⟨y1, Ioo_subset_Icc_self hy1⟩ tr : ℝ) with hr
  have er : U.part r 1 = A.part x0 1 := by
    rw [hr, ← pU tr, ← e1, htr, pA t0, ht0]
  have hrun : U.run r = A.run x0 := by
    have := congrArg Curve.start er
    rwa [N31_6.start_part, N31_6.start_part] at this
  by_contra hnot
  have hry : y3 < r := by
    by_contra h
    exact hnot ⟨r, ⟨(sufI _ tr).2.1, not_lt.1 h⟩, hrun⟩
  obtain ⟨φ3, m3, s3, p3⟩ := suffix_param U ⟨y3, Ioo_subset_Icc_self hy3⟩ (ne U hU _ hy3)
  obtain ⟨φB, mB, sB, pB⟩ := suffix_param B ⟨z3, Ioo_subset_Icc_self hz3⟩ (ne B hB _ hz3)
  rcases le_or_gt y3 y1 with h31 | h13
  · -- `U` joins `B` before it joins `A`: then `A` has joined `B` at `x1`
    obtain ⟨t, ht⟩ := exists_sufI ⟨hy3.1.le, hy3.2⟩ ⟨h31, hy1.2.le⟩
    obtain ⟨t', ht'⟩ := sB (φ3 t)
    set h : ℝ := (sufI ⟨z3, Ioo_subset_Icc_self hz3⟩ t' : ℝ) with hh
    have eh : B.part h 1 = A.part x1 1 := by
      rw [hh, ← pB t', ← e3, ht', p3 t, ht, e1]
    have hz : z3 ≤ h := by
      show z3 ≤ z3 + (1 - z3) * t'
      have := mul_nonneg (sub_nonneg.2 hz3.2.le) t'.2.1
      linarith
    have hh1 : h < 1 := by
      refine lt_of_le_of_ne (sufI _ t').2.2 fun h1 => ?_
      have := congrArg Curve.start eh
      rw [N31_6.start_part, N31_6.start_part, show h = 1 from h1] at this
      exact ne A hA _ hx1 (this.symm.trans (hB.1.trans hA.1.symm))
    have := (hAB.2 (show (x1, h) ∈ A.tailPairs B from ⟨hx1, ⟨hz3.1.trans_le hz, hh1⟩, eh.symm⟩)).1
    exact absurd ((hle.trans this).trans_lt hlt) (lt_irrefl _)
  · obtain ⟨t3, ht3⟩ := exists_sufI ⟨hy1.1.le, hy1.2⟩ ⟨h13.le, hy3.2.le⟩
    have ht : t3 ≤ tr := by
      have h1 : y1 + (1 - y1) * (t3 : ℝ) < y1 + (1 - y1) * (tr : ℝ) := by
        have : y1 + (1 - y1) * (t3 : ℝ) = y3 := ht3
        rw [this]
        exact hry
      exact le_of_lt (show (t3 : ℝ) < tr from
        lt_of_mul_lt_mul_left (by linarith) (sub_nonneg.2 hy1.2.le))
    have hv : φU t3 ≤ φA t0 := htr ▸ mU ht
    rcases hv.lt_or_eq with hv | hv
    · obtain ⟨tg, htg⟩ := sA (φU t3)
      have htg0 : tg < t0 := by
        by_contra h
        have := mA (not_lt.1 h)
        rw [htg] at this
        exact absurd (this.trans_lt hv) (lt_irrefl _)
      set g : ℝ := (sufI ⟨x1, Ioo_subset_Icc_self hx1⟩ tg : ℝ) with hg
      have eg : A.part g 1 = B.part z3 1 := by
        rw [hg, ← pA tg, e1, htg, pU t3, ht3, e3]
      have hgx : g < x0 := by
        rw [← ht0]
        exact add_lt_add_right (mul_lt_mul_of_pos_left (show (tg : ℝ) < t0 from htg0) (sub_pos.2 hx1.2)) _
      have hg0 : x1 ≤ g := by
        show x1 ≤ x1 + (1 - x1) * tg
        have := mul_nonneg (sub_nonneg.2 hx1.2.le) tg.2.1
        linarith
      have := (hAB.2 (show (g, z3) ∈ A.tailPairs B from
        ⟨⟨hx1.1.trans_le hg0, hgx.trans hx0I.2⟩, hz3, eg⟩)).1
      exact absurd ((hle.trans this).trans_lt hgx) (lt_irrefl _)
    · have e : U.part y3 1 = U.part r 1 := by
        rw [← ht3, ← pU t3, hv, ← htr, pU tr]
      have := congrArg Curve.start e
      rw [N31_6.start_part, N31_6.start_part] at this
      exact hnot ⟨y3, ⟨hy3.1.le, le_rfl⟩, this.trans hrun⟩

/-- The joining path holds the first walk up to the merger. -/
theorem sub_trace_joinPath {a b : Curve} (hne : a.start ≠ b.start) (hm : IsLeast (a.tailPairs b) (a.merger b)) :
    a.run '' Icc 0 (a.merger b).1 ⊆ (a.joinPath b).trace ∧
      (a.joinPath b).trace ⊆ a.run '' Icc 0 (a.merger b).1 ∪ b.run '' Icc 0 (a.merger b).2 := by
  obtain ⟨h1, h2, h3⟩ := N31_6.merger_mem hm
  have hj : (a.part 0 (a.merger b).1).finish = (b.part 0 (a.merger b).2).rev.start := by
    rw [N31_6.start_rev, N31_6.finish_part, N31_6.finish_part, h3]
  have e : a.joinPath b = (a.part 0 (a.merger b).1).join (b.part 0 (a.merger b).2).rev := by
    unfold Curve.joinPath
    rw [ite_eq_right hne]
  have ea : (a.part 0 (a.merger b).1).trace = a.run '' Icc 0 (a.merger b).1 :=
    N15_1.trace_part a le_rfl h1.1.le h1.2.le
  have eb : (b.part 0 (a.merger b).2).trace = b.run '' Icc 0 (a.merger b).2 :=
    N15_1.trace_part b le_rfl h2.1.le h2.2.le
  rw [e, N7_3Fin.trace_join hj, ea]
  refine ⟨subset_union_left, union_subset_union_right _ ?_⟩
  rw [← eb]
  exact N17_2Raw.trace_rev_subset (N37_3.isCompact_trace _).isClosed subset_rfl

/-! ## The walks from the marked points -/

/-- What is used of the walks from the marks, on the curve alone. -/
structure Marks (γ : ℝ) (z : ℕ → ℂ) (i : Side) (c : Contour) : Prop where
  once : ∀ a, c.η (c.through (z a)) = z a
  start : ∀ a, (walk (γ ^ 2) c (c.through (z a)) i).start = pt (z a)
  ends : ∀ a, Ends (walk (γ ^ 2) c (c.through (z a)) i)
  merge : ∀ a b, c.through (z a) < c.through (z b) →
    let A := walk (γ ^ 2) c (c.through (z a)) i
    let B := walk (γ ^ 2) c (c.through (z b)) i
    IsLeast (A.tailPairs B) (A.merger B) ∧ IsLeast (B.tailPairs A) (B.merger A) ∧
      A.run '' Icc 0 (A.merger B).1 ⊆ pt '' c.interval (c.through (z a)) (c.through (z b)) ∧
      B.run '' Icc 0 (A.merger B).2 ⊆ pt '' c.interval (c.through (z a)) (c.through (z b))

theorem ae_marks (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) (i : Side) : ∀ᵐ c ∂curveLaw γ, Marks γ z i c := by
  have : IsProbabilityMeasure (curveLaw γ) := by
    obtain ⟨P, hC⟩ := MoT.Sfc.exists_coupled hγ
    have := hC.prob
    rw [← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  set μ := coneField γ (4 - γ ^ 2)
  have hC : Coupled γ (μ.prod (curveLaw γ)) Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · simp [Measure.map_fst_prod, μ]
    · simp [Measure.map_snd_prod]
  have h18 := (lemma18_1 γ hγ _ _ _ hC z (fun _ => 0) 0).1
  have h17 := quantum_clock γ hγ _ _ _ hC
  have good : ∀ᵐ x ∂μ.prod (curveLaw γ), x.2.atArea ∧ ∀ a, x.2.atMark (z a) := by
    have h : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ ∀ a, c.atMark (z a) := by
      filter_upwards [MoT.Pf.S17_N1.n17_1 γ hγ, ae_all_iff.2 fun a => MoT.Pf.S17_N1.n17_1_once γ hγ (z a)]
        with c h1 h2
      exact ⟨h1.1, h2⟩
    exact Measure.quasiMeasurePreserving_snd.ae h
  have all : ∀ᵐ x ∂μ.prod (curveLaw γ), Marks γ z i x.2 := by
    filter_upwards [h18, h17, good] with x h1 h2 h3
    obtain ⟨u, hu⟩ := h1.exists
    set c := x.2 with hc
    set η := quantumCurve γ x.1 c with hη
    obtain ⟨-, hprop, -, -, -, τ, -, -, hτ⟩ := h2
    change c = retime η τ at hτ
    have hηc : η = retime c τ.symm := by
      rw [hτ]
      refine congrArg Contour.mk (funext fun t => ?_)
      show η.η t = η.η (τ (τ.symm t))
      rw [τ.apply_symm_apply]
    have hcη : ∀ s, c.η s = η.η (τ s) := fun s => by
      conv_lhs => rw [hτ]
      rfl
    have hw : ∀ s, walk (γ ^ 2) η (τ s) i = walk (γ ^ 2) c s i := fun s => by
      rw [hηc, walk_retime (γ ^ 2) h3.1.2.2, τ.symm_apply_apply]
    have honce : ∀ a, c.η (c.through (z a)) = z a := fun a => by
      have : c.through (z a) ∈ c.η ⁻¹' {z a} := by rw [h3.2 a]; rfl
      exact this
    have hthr : ∀ a, η.through (z a) = τ (c.through (z a)) := fun a => by
      have e : η.η ⁻¹' {z a} = {τ (c.through (z a))} := by
        ext t
        have h4 : c.η (τ.symm t) = η.η t := by rw [hcη, τ.apply_symm_apply]
        have h5 : c.η (τ.symm t) = z a ↔ τ.symm t = c.through (z a) := by
          have := Set.ext_iff.1 (h3.2 a) (τ.symm t)
          simpa using this
        rw [mem_preimage, mem_singleton_iff, mem_singleton_iff, ← h4, h5]
        exact ⟨fun h => by rw [← h, τ.apply_symm_apply], fun h => by rw [h, τ.symm_apply_apply]⟩
      show sInf (η.η ⁻¹' {z a}) = _
      rw [e, csInf_singleton]
    have hS : ∀ a, τ (c.through (z a)) ∈ markTimes η z ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range u := fun a =>
      Or.inl (Or.inl ⟨a, hthr a⟩)
    have hends : ∀ a, let A := walk (γ ^ 2) c (c.through (z a)) i
        A.start = pt (z a) ∧ A.finish = pole ∧ A.times pole = {1} := fun a => by
      have h := hu.ends _ (hS a) i
      simp only [hw, ← hcη, honce] at h
      exact h
    refine ⟨honce, fun a => (hends a).1, fun a => (hends a).2, fun a b hab => ?_⟩
    have hab' : τ (c.through (z a)) < τ (c.through (z b)) := τ.strictMono hab
    have m1 := hu.merge _ (hS a) _ (hS b) hab'.ne i
    have m2 := hu.merge _ (hS b) _ (hS a) hab'.ne' i
    have sub := MoT.Pf.S20_N1.walk_sub hu hprop.1 (hS a) (hS b) hab' i
    have hI : η.interval (τ (c.through (z a))) (τ (c.through (z b))) =
        c.interval (c.through (z a)) (c.through (z b)) := by
      show η.η '' Icc _ _ = c.η '' Icc _ _
      rw [← τ.image_Icc, image_image]
      exact image_congr fun s _ => (hcη s).symm
    simp only [hw] at m1 m2 sub
    rw [hI] at sub
    exact ⟨m1, m2, sub.1, sub.2⟩
  have : IsProbabilityMeasure μ := inferInstance
  exact (Measure.ae_ae_of_ae_prod all).exists.choose_spec

/-! ## The landing time -/

/-- The visit time of a point as a Borel function. -/
def visit (w : ℂ) (c : Contour) : ℝ :=
  (⨅ q : ℚ, open Classical in if MoT.Pf.S18_N6.Hits w q c then ((q : ℝ) : EReal) else ⊤).toReal

theorem measurable_visit (w : ℂ) : Measurable (visit w) := by
  classical
  refine Measurable.ereal_toReal (.iInf fun q => ?_)
  exact Measurable.ite (MoT.Pf.S18_N6.measurableSet_hits w q) measurable_const measurable_const

theorem visit_eq {c : Contour} (hc : c.proper) {w : ℂ} (hw : c.atMark w) : visit w c = c.through w := by
  classical
  have hmem : ∀ t, c.η t = w ↔ t = c.through w := fun t => by
    have := Set.ext_iff.1 hw t
    simpa using this
  have key : ∀ q : ℚ, MoT.Pf.S18_N6.Hits w q c ↔ c.through w ≤ q := fun q => by
    rw [MoT.Pf.S18_N6.hits_iff hc]
    constructor
    · rintro ⟨t, ht, h⟩
      rwa [(hmem t).1 h] at ht
    · exact fun h => ⟨_, h, (hmem _).2 rfl⟩
  have e : (⨅ q : ℚ, if MoT.Pf.S18_N6.Hits w q c then ((q : ℝ) : EReal) else ⊤) = (c.through w : EReal) := by
    refine le_antisymm ?_ (le_iInf fun q => ?_)
    · refine EReal.le_of_forall_lt_iff_le.1 fun y hy => ?_
      obtain ⟨q, h1, h2⟩ := exists_rat_btwn (EReal.coe_lt_coe_iff.1 hy)
      refine iInf_le_of_le q ?_
      rw [ite_eq_left ((key q).2 h1.le)]
      exact EReal.coe_le_coe_iff.2 h2.le
    · split_ifs with h
      · exact EReal.coe_le_coe_iff.2 ((key q).1 h)
      · exact le_top
  unfold visit
  rw [e, EReal.toReal_coe]

/-- The position on the first walk of its merger with the second, as a function of the curve. -/
def low (F G : Contour → Curve) (c : Contour) : ℝ := sInf (Prod.fst '' (F c).tailPairs (G c))

theorem measurable_low {F G : Contour → Curve} (hF : Measurable F) (hG : Measurable G) : Measurable (low F G) := by
  have h : Measurable fun p : Curve × Curve => sInf (Prod.fst '' p.1.tailPairs p.2) :=
    MoT.Pf.S18_N6.meas_low Prod.fst continuous_fst fun x hx => hx.1.1.le
  have h' := h.comp (hF.prodMk hG)
  unfold low
  exact h'

theorem low_eq (F G : Contour → Curve) (c : Contour) : low F G c = sInf (Prod.fst '' (F c).tailPairs (G c)) := rfl

attribute [local irreducible] walk curveLaw visit low

theorem n20_2 (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) (hz : DenseRange z) (n m : ℕ) (i : Side) :
    ∃ τ : Contour → ℝ, Measurable τ ∧ ∀ᵐ c ∂curveLaw γ,
      let v := fun q : ℕ => c.through (z q)
      let W := fun t : ℝ => walk (γ ^ 2) c t i
      let p := (W (v n)).run ((W (v n)).merger (W (v m))).1
      v n < v m →
        τ c ∈ Icc (v n) (v m) ∧ pt (c.η (τ c)) = p ∧
        ∃ a b : ℕ → ℕ, Monotone (fun q => v (a q)) ∧ Antitone (fun q => v (b q)) ∧
          (∀ q, v (a q) ∈ Icc (v n) (τ c) ∧ v (b q) ∈ Icc (τ c) (v m)) ∧
          Tendsto (fun q => v (a q)) atTop (𝓝 (τ c)) ∧ Tendsto (fun q => v (b q)) atTop (𝓝 (τ c)) ∧
          ∀ q, p ∈ ((W (v (a q))).joinPath (W (v (b q)))).trace ∧
            (v (a q) = v n ∨ ((W (v n)).merger (W (v (a q)))).1 < ((W (v n)).merger (W (v m))).1) ∧
            ((W (v n)).merger (W (v (b q)))).1 = ((W (v n)).merger (W (v m))).1 := by
  classical
  have hmk := fun a => MoT.Pf.S18_N6.aemeasurable_walk γ hγ (z a) i
  obtain ⟨G, mG, haeG⟩ : ∃ G : ℕ → Contour → Curve, (∀ a, Measurable (G a)) ∧
      ∀ a, (fun c => walk (γ ^ 2) c (c.through (z a)) i) =ᵐ[curveLaw γ] G a :=
    ⟨fun a => (hmk a).mk _, fun a => (hmk a).measurable_mk, fun a => (hmk a).ae_eq_mk⟩
  set X : ℕ → Contour → ℝ := fun a => low (G n) (G a) with hX
  have mX : ∀ a, Measurable (X a) := fun a => measurable_low (mG n) (mG a)
  set V : ℕ → Contour → ℝ := fun a => visit (z a) with hV
  have mV : ∀ a, Measurable (V a) := fun a => measurable_visit (z a)
  set f : ℕ → Contour → ℝ := fun a c => if V n c < V a c ∧ V a c < V m c ∧ X a c < X m c then V a c else V n c with hf
  refine ⟨fun c => ⨆ a, f a c, .iSup fun a => ?_, ?_⟩
  · exact Measurable.ite ((measurableSet_lt (mV n) (mV a)).inter ((measurableSet_lt (mV a) (mV m)).inter
      (measurableSet_lt (mX a) (mX m)))) (mV a) (mV n)
  filter_upwards [ae_marks γ hγ z i, MoT.Pf.S17_N1.n17_1 γ hγ, MoT.Pf.S17_N1.n17_1_balls γ hγ,
    ae_all_iff.2 fun a => MoT.Pf.S17_N1.n17_1_once γ hγ (z a), ae_all_iff.2 haeG,
    MoT.Pf.S18_N6.merger_order_marks γ hγ z] with c hM h17 hballs honce hGc hord v W p hst
  set τ : ℝ := ⨆ a, f a c with hτ
  set s := v n with hs
  set t := v m with ht
  set x0 := ((W s).merger (W t)).1 with hx0
  have hvis : ∀ a, V a c = v a := fun a => visit_eq h17.1.1 (honce a)
  have hWG : ∀ a, W (v a) = G a c := fun a => hGc a
  have hXv : ∀ a, v n < v a → X a c = ((W s).merger (W (v a))).1 := fun a ha => by
    have hm := (hM.merge n a ha).1
    have e : X a c = sInf (Prod.fst '' (G n c).tailPairs (G a c)) := low_eq (G n) (G a) c
    rw [e, ← hWG, ← hWG]
    refine IsLeast.csInf_eq ⟨mem_image_of_mem _ hm.1, ?_⟩
    rintro y ⟨q, hq, rfl⟩
    exact (hm.2 hq).1
  -- the times of the marks whose walks join before the merger point
  set T : Set ℝ := range fun a => f a c with hT
  have hfv : ∀ a, f a c = s ∨ (f a c = v a ∧ s < v a ∧ v a < t ∧ ((W s).merger (W (v a))).1 < x0) := by
    intro a
    by_cases h : V n c < V a c ∧ V a c < V m c ∧ X a c < X m c
    · have h' := h
      rw [hvis, hvis, hvis] at h'
      refine Or.inr ⟨?_, h'.1, h'.2.1, ?_⟩
      · show (if _ then V a c else V n c) = v a
        rw [if_pos h, hvis]
      · have := h'.2.2
        rwa [hXv a h'.1, hXv m hst] at this
    · refine Or.inl ?_
      show (if _ then V a c else V n c) = s
      rw [if_neg h, hvis]
  have hsT : s ∈ T := ⟨n, by
    show f n c = s
    rcases hfv n with h | ⟨-, h, -⟩
    · exact h
    · exact absurd h (lt_irrefl _)⟩
  have hTt : ∀ y ∈ T, y < t := by
    rintro y ⟨a, rfl⟩
    change f a c < t
    rcases hfv a with h | ⟨h, -, h', -⟩
    · rw [h]; exact hst
    · rw [h]; exact h'
  have hTb : BddAbove T := ⟨t, fun y hy => (hTt y hy).le⟩
  have hτT : τ = sSup T := rfl
  have hsτ : s ≤ τ := le_csSup hTb hsT
  have hτt : τ ≤ t := csSup_le ⟨s, hsT⟩ fun y hy => (hTt y hy).le
  -- marks after `τ` join at or after the merger point
  set B : Set ℝ := {y | y = t ∨ ∃ b, v b = y ∧ τ < y ∧ y < t} with hB
  have hBτ : ∀ y ∈ B, τ ≤ y := by
    rintro y (rfl | ⟨b, -, h, -⟩)
    exacts [hτt, h.le]
  have htB : t ∈ B := Or.inl rfl
  have hBb : BddBelow B := ⟨τ, hBτ⟩
  have hInf : sInf B = τ := by
    refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun y hy => ?_) (le_csInf ⟨t, htB⟩ hBτ)
    rcases le_or_gt t y with h | h
    · exact (csInf_le hBb htB).trans h
    · obtain ⟨w, r, hr, hsub⟩ := hballs.1 τ y hy
      obtain ⟨b, hb⟩ := hz.exists_mem_open Metric.isOpen_ball (Metric.nonempty_ball.2 hr)
      have hbI : v b ∈ Ioo τ y := hsub (show c.η (v b) ∈ Metric.ball w r by rw [hM.once b]; exact hb)
      exact (csInf_le hBb (Or.inr ⟨b, rfl, hbI.1, hbI.2.trans h⟩)).trans hbI.2.le
  obtain ⟨α, αm, αt, αT⟩ := exists_seq_tendsto_sSup ⟨s, hsT⟩ hTb
  obtain ⟨β, βa, βt, βB⟩ := exists_seq_tendsto_sInf (S := B) ⟨t, htB⟩ hBb
  rw [← hτT] at αt
  rw [hInf] at βt
  have hav : ∀ y ∈ T, ∃ a, v a = y ∧ (y = s ∨ (s < y ∧ y < t ∧ ((W s).merger (W y)).1 < x0)) := by
    rintro y ⟨a, rfl⟩
    change ∃ a', v a' = f a c ∧ (f a c = s ∨ (s < f a c ∧ f a c < t ∧ ((W s).merger (W (f a c))).1 < x0))
    rcases hfv a with h | ⟨h, h1, h2, h3⟩
    · exact ⟨n, h.symm, Or.inl h⟩
    · exact ⟨a, h.symm, Or.inr (h.symm ▸ ⟨h1, h2, h3⟩)⟩
  have hbv : ∀ y ∈ B, ∃ b, v b = y := by
    rintro y (rfl | ⟨b, hb, -⟩)
    exacts [⟨m, rfl⟩, ⟨b, hb⟩]
  choose a ha ha' using fun q => hav _ (αT q)
  choose b hb using fun q => hbv _ (βB q)
  have hav' : (fun q => v (a q)) = α := funext ha
  have hbv' : (fun q => v (b q)) = β := funext hb
  have hαs : ∀ q, s ≤ α q := fun q => by
    rcases ha' q with h | h
    exacts [h.ge, h.1.le]
  have hαt : ∀ q, α q < t := fun q => hTt _ (αT q)
  have hατ : ∀ q, α q ≤ τ := fun q => le_csSup hTb (αT q)
  have hβτ : ∀ q, τ ≤ β q := fun q => hBτ _ (βB q)
  have hβt : ∀ q, β q ≤ t := fun q => by
    rcases βB q with h | ⟨-, -, -, h⟩
    exacts [h.le, h.le]
  have hαβ : ∀ q, α q < β q := fun q => by
    rcases βB q with h | ⟨-, -, h, -⟩
    · rw [h]; exact hαt q
    · exact (hατ q).trans_lt h
  have hsβ : ∀ q, s < β q := fun q => (hαs q).trans_lt (hαβ q)
  -- after `τ` the merger with the walk from `s` is at or after the merger point
  have hlate : ∀ q, x0 ≤ ((W s).merger (W (β q))).1 := fun q => by
    rcases βB q with h | ⟨k, hk, h1, h2⟩
    · rw [h]
    · by_contra hlt
      have hsk : s < β q := hsβ q
      have hmem : β q ∈ T := ⟨k, by
        show f k c = β q
        have : V n c < V k c ∧ V k c < V m c ∧ X k c < X m c := by
          rw [hvis, hvis, hvis, hXv k (hk.symm ▸ hsk), hXv m hst, hk]
          exact ⟨hsk, h2, not_le.1 hlt⟩
        show (if _ then V k c else V n c) = β q
        rw [if_pos this, hvis, hk]⟩
      exact absurd ((le_csSup hTb hmem).trans_lt h1) (lt_irrefl _)
  have hp : ∀ q, p ∈ ((W (v (a q))).joinPath (W (v (b q)))).trace ∧ p ∈ pt '' c.interval (α q) (β q) := by
    intro q
    have hab : v (a q) < v (b q) := by rw [ha, hb]; exact hαβ q
    have hm := hM.merge (a q) (b q) hab
    have hne : (W (v (a q))).start ≠ (W (v (b q))).start := by
      rw [show (W (v (a q))).start = pt (z (a q)) from hM.start _,
        show (W (v (b q))).start = pt (z (b q)) from hM.start _]
      intro h
      have h' : z (a q) = z (b q) := OnePoint.coe_injective h
      exact hab.ne (show c.through (z (a q)) = c.through (z (b q)) by rw [h'])
    have hmem : p ∈ (W (v (a q))).run '' Icc 0 ((W (v (a q))).merger (W (v (b q)))).1 := by
      rcases ha' q with h | ⟨h1, h2, h3⟩
      · have e : W (v (a q)) = W s := by rw [ha, h]
        have e' : W (v (b q)) = W (β q) := by rw [hb]
        rw [e, e']
        exact ⟨x0, ⟨(hM.merge n m hst).1.1.1.1.le, hlate q⟩, rfl⟩
      · have hna : v n < v (a q) := by rw [ha]; exact h1
        have hnb : v n < v (b q) := by rw [hb]; exact hsβ q
        have h3' : ((W s).merger (W (v (a q)))).1 < x0 := by rw [ha]; exact h3
        have h3'' : x0 ≤ ((W s).merger (W (v (b q)))).1 := by rw [hb]; exact hlate q
        exact mem_join (hM.ends n) (hM.ends (a q)) (hM.ends (b q)) (hM.merge n _ hna).1 (hM.merge n _ hnb).1
          hm.1 (hM.merge n m hst).1.1.1 h3' h3''
    refine ⟨(sub_trace_joinPath hne hm.1).1 hmem, ?_⟩
    have := hm.2.2.1 hmem
    rwa [show c.through (z (a q)) = α q from ha q, show c.through (z (b q)) = β q from hb q] at this
  have hw : ∀ q, ∃ y ∈ Icc (α q) (β q), pt (c.η y) = p := fun q => by
    obtain ⟨u, ⟨y, hy, rfl⟩, h⟩ := (hp q).2
    exact ⟨y, hy, h⟩
  choose w hwI hwp using hw
  have hwτ : Tendsto w atTop (𝓝 τ) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le αt βt (fun q => (hwI q).1) fun q => (hwI q).2
  have hpτ : pt (c.η τ) = p := by
    have h1 : Tendsto (fun q => pt (c.η (w q))) atTop (𝓝 (pt (c.η τ))) :=
      (OnePoint.continuous_coe.tendsto _).comp ((h17.1.1.1.tendsto τ).comp hwτ)
    simp only [hwp] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm
  -- the walks on the two sides join the walk from `s` before the merger point and at it
  have hca : ∀ q, v (a q) = v n ∨ ((W s).merger (W (v (a q)))).1 < x0 := fun q => by
    rcases ha' q with h | ⟨-, -, h⟩
    · exact Or.inl ((ha q).trans h)
    · exact Or.inr (by rw [ha]; exact h)
  have hcb : ∀ q, ((W s).merger (W (v (b q)))).1 = x0 := fun q => by
    refine le_antisymm ?_ (by rw [hb]; exact hlate q)
    have h : v (b q) ≤ t := by rw [hb]; exact hβt q
    rcases h.lt_or_eq with h | h
    · exact hord n (b q) m (show s < v (b q) by rw [hb]; exact hsβ q) h i
    · rw [h]
  refine ⟨⟨hsτ, hτt⟩, hpτ, a, b, ?_, ?_, fun q => ?_, ?_, ?_, fun q => ⟨(hp q).1, hca q, hcb q⟩⟩
  · rw [hav']; exact αm
  · rw [hbv']; exact βa
  · rw [ha, hb]
    exact ⟨⟨hαs q, hατ q⟩, hβτ q, hβt q⟩
  · rw [hav']; exact αt
  · rw [hbv']; exact βt

end MoT.Pf.S20_N2
