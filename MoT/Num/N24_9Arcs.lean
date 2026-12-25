import MoT.Num.N24_9Order
import MoT.Pf.S19_N19_8foc

/-!
# 24.9: two arms with a common arc run together

`Whole`: what is used of one sample. `Whole.ahead`: if arms of two seeds have a common arc, in the same or in opposite directions, then the directions are the same, the colours are the same, and the
arms run together from there. `baire`: one of countably many closed sets which cover an interval contains an interval.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N59_1Fin (Ahead)
open IGBlueprint.Lib.N28_2Fin (Co neg LocArc)
open IGBlueprint.Lib.N28_4Fin (Germ)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

/-- **What is used of one sample `g`**: the order of the seeds (`Smp`), the two banks at each seed read outward, that is after `z ↦ -1/z` (`host`), the rule that two rays with a common arc have the same
direction and colour (`rule`), and that the filling visits each rational point of the real line except `0` once (`once`). -/
structure Whole (C : Set Sample) (K : ℝ) (u : ℕ → ℂ) (g : HField) : Prop where
  smp : Smp K u g
  host : Host C K .bare (fun j => -(u j)⁻¹) g
  rule : N68_2Fin.RayRule K .bare (fun j => -(u j)⁻¹) g
  once : ∀ q : ℚ, q ≠ 0 → (plainFill K g).visits (realPt q) = 1

/-- **An arc in a simple arc** is run through in one direction. -/
theorem arc_in {x y : ℝ → ℂ} {c d p q : ℝ} (hcd : c < d) (hx : ContinuousOn x (Icc c d)) (ix : InjOn x (Icc c d)) (hy : ContinuousOn y (Icc p q)) (iy : InjOn y (Icc p q))
    (h : ∀ t ∈ Icc c d, ∃ r ∈ Icc p q, y r = x t) : ∃ r ∈ Icc p q, y r = x c ∧ (Co x y c r ∨ Co x (neg y) c (-r)) := by
  choose! σ h1 h2 using h
  have hc : ContinuousOn σ (Icc c d) := by
    have e : IsClosedEmbedding ((Icc p q).domRestrict y) := (continuousOn_iff_continuous_domRestrict.1 hy).isClosedEmbedding (injOn_iff_injective.1 iy)
    have h3 : Continuous fun t : Icc c d => (⟨σ t, h1 t t.2⟩ : Icc p q) := by
      rw [e.isEmbedding.continuous_iff]
      refine (continuousOn_iff_continuous_domRestrict.1 hx).congr fun t => ?_
      exact (h2 t t.2).symm
    exact continuousOn_iff_continuous_domRestrict.2 (continuous_subtype_val.comp h3)
  have hi : InjOn σ (Icc c d) := fun a ha b hb e => ix ha hb (by rw [← h2 a ha, ← h2 b hb, e])
  have mc : c ∈ Icc c d := ⟨le_rfl, hcd.le⟩
  refine ⟨σ c, h1 c mc, h2 c mc, ?_⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hcd.le hi with h3 | h3
  · exact Or.inl ⟨d, hcd, σ, rfl, hc, h3, h2⟩
  · exact Or.inr ⟨d, hcd, fun t => -σ t, rfl, hc.neg, fun a ha b hb hab => neg_lt_neg (h3 ha hb hab), fun t ht => by
      show y (- -σ t) = _; rw [neg_neg]; exact h2 t ht⟩

/-- **Baire** for a countable closed cover of an interval. -/
theorem baire {ι : Type} [Countable ι] {c d : ℝ} (hcd : c < d) {F : ι → Set ℝ} (hF : ∀ i, IsClosed (F i)) (h : Icc c d ⊆ ⋃ i, F i) :
    ∃ i, ∃ c' d', c < c' ∧ c' < d' ∧ d' < d ∧ Icc c' d' ⊆ F i := by
  have : Nonempty (Icc c d) := ⟨⟨c, le_rfl, hcd.le⟩⟩
  obtain ⟨i, ⟨t, ht⟩, hi⟩ := nonempty_interior_of_iUnion_of_closed (X := Icc c d) (f := fun i => Subtype.val ⁻¹' F i) (fun i => (hF i).preimage continuous_subtype_val) (by
    rw [← preimage_iUnion]; exact eq_univ_of_forall fun t => h t.2)
  obtain ⟨O, hO, e⟩ := isOpen_induced_iff.1 (isOpen_interior (s := Subtype.val ⁻¹' F i))
  have h1 : (⟨t, ht⟩ : Icc c d) ∈ Subtype.val ⁻¹' O := by rw [e]; exact hi
  have h2 : (O ∩ Ioo c d).Nonempty := by
    have : t ∈ closure (Ioo c d) := by rw [closure_Ioo hcd.ne]; exact ht
    exact mem_closure_iff.1 this O hO h1
  obtain ⟨t', ht'⟩ := h2
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hO.inter isOpen_Ioo) t' ht'
  rw [Real.ball_eq_Ioo] at hb
  refine ⟨i, t' - ε / 2, t' + ε / 2, (hb ⟨by linarith, by linarith⟩).2.1, by linarith, (hb ⟨by linarith, by linarith⟩).2.2, fun r hr => ?_⟩
  have h3 := hb (show r ∈ Ioo (t' - ε) (t' + ε) from ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  have h4 : (⟨r, Ioo_subset_Icc_self h3.2⟩ : Icc c d) ∈ Subtype.val ⁻¹' O := h3.1
  rw [e] at h4
  exact interior_subset (s := Subtype.val ⁻¹' F i) h4

namespace Whole

variable {C : Set Sample} {K : ℝ} {u : ℕ → ℂ} {g : HField} (h : Whole C K u g)
include h

/-- The banks of the seed `u i`, read outward. -/
theorem seat (i : ℕ) : Seat C K .bare (fun j => -(u j)⁻¹) (u i) g := by
  have := h.host.seat i
  rwa [show -(-(u i)⁻¹)⁻¹ = u i by rw [inv_neg, neg_neg, inv_inv]] at this

/-- Near each interior point the bank runs along a ray and is a simple arc. -/
theorem arc (i : ℕ) (s : Side) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hh : (outBank K .bare (u i) g s).run t ∈ half) : ∃ k, ∃ τ ∈ N43_2Fin.Lv (dual K) s.θ (Word.bare.outerSteps K) (-(u k)⁻¹) (centeredOut (dual K) g),
    Germ (fun x => value ((outBank K .bare (u i) g s).run x)) (N43_2Fin.Xr (dual K) s.θ (Word.bare.outerSteps K) (-(u k)⁻¹) (centeredOut (dual K) g)) t τ ∧
      LocArc (fun x => value ((outBank K .bare (u i) g s).run x)) t := by
  obtain ⟨k, τ, hτ, G⟩ := ((h.seat i).main (hcA K) s univ).1.ride t ht hh ⟨value ((outBank K .bare (u i) g s).run t), mem_univ _, by
    obtain ⟨p, -, e⟩ := hh; rw [← e]; rfl⟩
  exact ⟨k, τ, hτ, G, N68_2Fin.locArc_germ G (h.rule.loc s k τ hτ)⟩

/-- Two banks with a common arc: the same colour, and they go on together. -/
theorem ahead {i j : ℕ} {s r : Side} {t v : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (hh : (outBank K .bare (u i) g s).run t ∈ half)
    (hv' : (outBank K .bare (u j) g r).run v ∈ half)
    (hc : Co (fun x => value ((outBank K .bare (u i) g s).run x)) (fun x => value ((outBank K .bare (u j) g r).run x)) t v ∨
      Co (fun x => value ((outBank K .bare (u i) g s).run x)) (neg fun x => value ((outBank K .bare (u j) g r).run x)) t (-v)) :
    s = r ∧ Ahead (outBank K .bare (u i) g s) (outBank K .bare (u j) g r) t v := by
  obtain ⟨k, a, ha, G, L⟩ := h.arc i s ht hh
  obtain ⟨l, b, hb, G', L'⟩ := h.arc j r hv hv'
  rcases hc with hc | hc
  swap
  · exact absurd ((G.co.symm.trans hc).trans G'.co_neg) (h.rule.dir s r k l a ha b hb)
  refine ⟨h.rule.same s r k l a ha b hb ((G.co.symm.trans hc).trans G'.co), ?_⟩
  have ho : IsOpen ({pole}ᶜ : Set Sph) := isClosed_singleton.isOpen_compl
  have hnp : ∀ {p : Sph}, p ∈ half → p ≠ pole := fun {p} hp e => by
    obtain ⟨v, -, rfl⟩ := hp; exact OnePoint.coe_ne_infty v e
  have A : ∀ {Z : Curve} {r : ℝ}, r ∈ Ioo (0 : ℝ) 1 → Z.run r ∈ half → ∃ δ > 0, Metric.ball r δ ⊆ {v | Z.run v ≠ pole ∧ v ∈ Ioo (0 : ℝ) 1} := fun {Z r} hr hz =>
    Metric.mem_nhds_iff.1 (((N17_2Window.continuous_run Z).continuousAt.eventually (ho.mem_nhds (hnp hz))).and (Ioo_mem_nhds hr.1 hr.2))
  obtain ⟨δ, hδ, a1⟩ := A ht hh
  obtain ⟨δ', hδ', a2⟩ := A hv hv'
  obtain ⟨p, hp, q, hq, htp, htq, e⟩ := hc.arcs L L' (Metric.ball_mem_nhds t hδ) (Metric.ball_mem_nhds v hδ')
  refine ⟨p, ⟨htp, (a1 hp).2.2.le⟩, q, ⟨htq, (a2 hq).2.2.le⟩, ?_⟩
  have B : ∀ {r δ p v : ℝ}, 0 < δ → p ∈ Metric.ball r δ → r < p → v ∈ Icc r p → v ∈ Metric.ball r δ := fun {r δ p v} hd hp hrp hv => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hp ⊢
    constructor <;> linarith [hp.1, hp.2, hv.1, hv.2]
  rw [part_arc htp.le fun v hv => (a1 (B hδ hp htp hv)).1, part_arc htq.le fun v hv => (a2 (B hδ' hq htq hv)).1]
  exact e

end Whole

end MoT.Num.N24_9
