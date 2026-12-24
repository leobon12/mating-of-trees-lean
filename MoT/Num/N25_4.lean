import MoT.Num.N25_4Once
import MoT.Num.N25_4Chart

/-!
# 25.4: the order in which an inserted loop visits its boundary

`paper/proof.tex`, lines 13044 to 13118 (label `l:windside`). `N25_4.n25_4_two`: the rooted filling (root `∞`) visits two real points `x < y` once each, first `x`
with the force on the left and first `y` with the force on the right. In the chart of a small cut the filling is a plain filling from `0` to `∞`, and the two
points are real points of one sign (`chart_points`). The plain filling visits the near point first (`plain_order`, `real_order`). The statement for lists,
and for lists prescribed given the wedge and the critical chords, follows.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

namespace N25_4

open IGBlueprint.Lib.N49_2Fin (mov_back ix)
open IGBlueprint.Lib.N51_3Fin (exchange_eq bd)

local notation "I" => unitInterval

/-- The order at all real points. -/
theorem real_order {B : Curve} (h : Ordered B) {a b : ℝ} (hab : 0 < a ∧ a < b ∨ b < a ∧ a < 0) :
    ∃ s ∈ I, ∃ t ∈ I, s < t ∧ B.run s = realPt a ∧ B.run t = realPt b := by
  have hc := N17_2Window.continuous_run B
  have hK : IsCompact ((I ×ˢ I) ∩ {p : ℝ × ℝ | p.1 ≤ p.2}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)
  have hS := (hK.image ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd))).isClosed
  have hr : Continuous realPt := OnePoint.continuous_coe.comp Complex.continuous_ofReal
  have hS' := hS.preimage ((hr.comp continuous_fst).prodMk (hr.comp continuous_snd))
  have hU : IsOpen {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2 ∨ p.2 < p.1 ∧ p.1 < 0} :=
    ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_snd)).union
      ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const))
  have hd : DenseRange (Prod.map ((↑) : ℚ → ℝ) ((↑) : ℚ → ℝ)) := Rat.denseRange_cast.prodMap Rat.denseRange_cast
  have h1 := hd.open_subset_closure_inter hU (show (a, b) ∈ _ from hab)
  obtain ⟨⟨s, t⟩, ⟨⟨hs, ht⟩, hst⟩, e⟩ := closure_minimal (t := _) (by
    rintro _ ⟨hx, ⟨p, q⟩, rfl⟩
    obtain ⟨s, hs, t, ht, hst, e1, e2⟩ := h p q (by
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Rat.cast_pos.1 h1, Rat.cast_lt.1 h2⟩
      · exact Or.inr ⟨Rat.cast_lt.1 h1, Rat.cast_lt_zero.1 h2⟩)
    exact ⟨(s, t), ⟨⟨hs, ht⟩, hst.le⟩, Prod.ext e1 e2⟩) hS' h1
  have e1 : B.run s = realPt a := congrArg Prod.fst e
  have e2 : B.run t = realPt b := congrArg Prod.snd e
  refine ⟨s, hs, t, ht, lt_of_le_of_ne hst fun h2 => ?_, e1, e2⟩
  subst h2
  have h3 : a = b := by exact_mod_cast OnePoint.coe_injective (e1.symm.trans e2)
  rcases hab with h4 | h4 <;> linarith [h4.1, h4.2]

/-- The order of the filling seen from `0`. -/
theorem cut_order {s : Side} {r : Radial} {A : Curve} (h : Cuts s r A) {x y : ℝ} (hxy : x < y) :
    ∃ a b : I, A.run a = bd x ∧ A.run b = bd y ∧ s.select (a < b) (b < a) := by
  obtain ⟨t, h1, B, b1, b2, b3, b4, b5, b6⟩ := h.small _ (chart_points h.fine h.gen N49_2Fin.I_mem hxy)
  obtain ⟨a, b, hab, ea, eb⟩ := h1 b4
  obtain ⟨-, c1, -, -⟩ := N49_2Fin.chartR s _ r t N49_2Fin.I_mem h.fine b4
  obtain ⟨ι, i1, -, i3, -⟩ := N49_2Fin.block_clock0 (N49_2Fin.nc_of_sparse h.sparse) b2 b1.2.2.2.1 c1 b5 b6
  cases s with
  | left =>
    obtain ⟨p, hp, q, hq, hpq, e1, e2⟩ := real_order b3 (Or.inl hab)
    exact ⟨ι ⟨p, hp⟩, ι ⟨q, hq⟩, by rw [i3]; exact (congrArg _ e1).trans ea, by rw [i3]; exact (congrArg _ e2).trans eb, i1 hpq⟩
  | right =>
    obtain ⟨q, hq, p, hp, hpq, e1, e2⟩ := real_order b3 (Or.inr hab)
    exact ⟨ι ⟨p, hp⟩, ι ⟨q, hq⟩, by rw [i3]; exact (congrArg _ e2).trans ea, by rw [i3]; exact (congrArg _ e1).trans eb, i1 hpq⟩

theorem precedes_of {c : Curve} {X Y : Sph} {a b : I} (hab : a < b) (ha : c.run a = X) (hb : c.run b = Y) (hY : ∃! t, t ∈ c.times Y) :
    c.precedes X Y := by
  have mY : Y ∈ c.trace := ⟨b, b.2, hb⟩
  refine ⟨⟨a, a.2, ha⟩, mY, (N16_1Fin.firstTime_le a.2 ha).trans ?_⟩
  obtain ⟨h1, h2⟩ := N17_2Step.firstTime_spec mY
  rw [hY.unique ⟨h1, h2⟩ ⟨b.2, hb⟩]
  exact hab.le

/-- **25.4, two points.** -/
theorem n25_4_two (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (s : Side) (x y : ℝ) (hxy : x < y) :
    ∀ᵐ u ∂s.rootLaw K, (∃! t, t ∈ (rootFill K s u).times (realPt x)) ∧ (∃! t, t ∈ (rootFill K s u).times (realPt y)) ∧
      s.select ((rootFill K s u).precedes (realPt x) (realPt y)) ((rootFill K s u).precedes (realPt y) (realPt x)) := by
  have hK' : narrow K := hK
  filter_upwards [cuts_ae hK' s, root_once hK' s x, root_once hK' s y, sparse_root hK' s] with u h hx hy hs
  refine ⟨hx, hy, ?_⟩
  obtain ⟨a, b, ea, eb, hab⟩ := cut_order h hxy
  have m := mov_back 0
  obtain ⟨e, he⟩ := m.clock hs
  have back : ∀ {t : I} {z : ℝ}, ((rootFill K s u).map exchange).run t = bd z → (rootFill K s u).run (e.symm t) = realPt z := fun {t z} h1 => by
    have h2 := he (e.symm t)
    rw [e.apply_symm_apply, exchange_eq, h1] at h2
    exact (m.inj (by rw [exchange_eq]; exact h2)).symm
  cases s with
  | left => exact precedes_of (e.symm.lt_iff_lt.2 hab) (back ea) (back eb) hy
  | right => exact precedes_of (e.symm.lt_iff_lt.2 hab) (back eb) (back ea) hx

open MoT.Sk25

/-- 25.4 for a finite list of points of one loop. -/
theorem n25_4_list (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (s : Side) {n : ℕ} (x : Fin n → ℝ) :
    ∀ᵐ u ∂s.rootLaw K, VisitsInOrder s (rootFill K s u) x := by
  have h1 : ∀ i, ∀ᵐ u ∂s.rootLaw K, ∃! t, t ∈ (rootFill K s u).times (realPt (x i)) := fun i =>
    (n25_4_two K hK s (x i) (x i + 1) (lt_add_one _)).mono fun u hu => hu.1
  have h2 : ∀ i j, ∀ᵐ u ∂s.rootLaw K, x i < x j →
      s.select ((rootFill K s u).precedes (realPt (x i)) (realPt (x j))) ((rootFill K s u).precedes (realPt (x j)) (realPt (x i))) := fun i j => by
    by_cases h : x i < x j
    · exact (n25_4_two K hK s _ _ h).mono fun u hu _ => hu.2.2
    · exact Eventually.of_forall fun u hu => absurd hu h
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 fun i => ae_all_iff.2 (h2 i)] with u g1 g2
  exact ⟨g1, g2⟩

end N25_4

open MoT.Sk25 N25_4

/-- **25.4**, `2 < γ² < 4`, `K = 16/γ²`, `z` a dense list of points of the half-plane.
1. For each side `s` of the passive force and every finite list of distinct boundary accesses other than the root, the loop almost surely visits each of
   them once, in clockwise order from the root for the right force, counterclockwise for the left force.
2. The list can be prescribed given the data of 25.1: given the wedge and all critical chords `c` there are the sides `σ n i` of the components of the points `z i` in the
   beads `n`, and for every list `x`, which may depend on `c`, `n` and `i`, the loop inserted in this component is `rootFill K (σ n i)` of the auxiliary field and visits the
   list in the order said. This is said for the model of 25.1, which has the law of the future half (`Sk25.thm25_1`, clause 4). -/
theorem n25_4 (γ : ℝ) (hγ : γ ∈ Ioo (√2) 2) (z : SeedList) (hz : inHalf z) :
    (∀ (s : Side) (n : ℕ) (x : Fin n → ℝ), ∀ᵐ u ∂s.rootLaw (bigK γ), VisitsInOrder s (rootFill (bigK γ) s u) x) ∧
    Conditional (modelLaw γ) (fun q => (q.1, modelChords γ q)) id fun _ L => ∃ σ : ℕ → ℕ → Side,
      (∀ᵐ q ∂L, ∀ n i, (modelComp γ q n (z i)).side = σ n i) ∧
      ∀ (n i m : ℕ) (x : Fin m → ℝ), ∀ᵐ q ∂L, VisitsInOrder (σ n i) (rootFill (bigK γ) (σ n i) (modelComp γ q n (z i)).unsigned) x := by
  have hK : bigK γ ∈ Ioo (4 : ℝ) 8 := narrow_bigK hγ
  refine ⟨fun s n x => n25_4_list _ hK s x, ?_⟩
  obtain ⟨Q, hQ, hR⟩ := MoT.S25BRA.n25_Fl2_chain γ hγ z hz
  refine ⟨Q, hQ, hR.mono fun c hc => ?_⟩
  obtain ⟨σ, h1, h2, -⟩ := hc
  refine ⟨σ, h1.mono fun q hq n i => (hq n i).1, fun n i m x => ?_⟩
  have h3 := h2 n i
  exact ae_of_ae_map h3.1 (by rw [h3.2]; exact n25_4_list _ hK (σ n i) x)

end MoT.Num
