import IGBlueprint.S64Turn
import MoT.Sec25Comp

/-!
# Piece 25.Fl11, part A: the side of a component from the order of the chord, half-plane

Text `38-flats` 316-345. Node 60.4 writes the bank of the side `s` of the lifted chord `d.old` as `I.join T`,
where the simple arc `I` lies over the perimeter `d.perimeter s`; node 64.1 says `s = d.side`. The lifted chord visits its bank backwards
(`BackwardsOn`), so the chord visits the points of the perimeter which it sees once in the order opposite to `d.perimeter d.side`, and this
runs along the real line downwards for `right`, upwards for `left`.

* `precedes_map`: the order of two points, each visited once by the image of a curve, is the order in the curve.
* `precedes_join`: the order on the first arc of a join.
* `goes_of_oldLap`: the deterministic statement; `ae_goes`: almost surely, for every branching word.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S25FL11

open MoT.Sec25Comp
open IGBlueprint.Lib.N62_7Fin (Clk Clocked exists_clocked)
open IGBlueprint.Lib.N60_3Fin (per yy per_in per_cont yy_surj tan_mono perimeter_eq Fused)

variable {X I T : Curve} {F : SphereMap} {a b : Sph} {d : Fusion}

/-- The clock of the image of a curve. -/
theorem map_clocked (hF : ContinuousOn F X.trace) :
    ∃ φ, Clk φ ∧ ∀ t ∈ Icc (0 : ℝ) 1, (X.map F).run (φ t) = F (X.run t) := by
  have h1 : ContinuousOn X.run (Icc 0 1) := (Lib.N60_4Fin.run_cont X).continuousOn
  have h2 : ContinuousOn (fun u => F (X.run u)) (Icc 0 1) := hF.comp h1 fun u hu => ⟨u, hu, rfl⟩
  have h3 : X.map F = Curve.ofFun fun u => F (X.run u) := by
    conv_lhs => rw [← Lib.N62_7Fin.ofFun_run X]
    exact Lib.N62_7Fin.map_ofFun h1 h2
  obtain ⟨φ, hφ⟩ := exists_clocked h2
  exact ⟨φ, hφ.toClk, fun u hu => by rw [h3]; exact hφ.run u hu⟩

theorem firstTime_unique {t : ℝ} {p : Sph} (hu : ∃! t, t ∈ X.times p) (ht : t ∈ X.times p) : X.firstTime {p} = t := by
  obtain ⟨h1, h2⟩ := Lib.N17_2Step.firstTime_spec (c := X) (z := p) ⟨t, ht.1, ht.2⟩
  exact hu.unique ⟨h1, h2⟩ ht

/-- **Points visited once by the image of a curve are visited in the order of the curve.** -/
theorem precedes_map (hF : ContinuousOn F X.trace) (h : X.precedes a b) (ha : ∃! t, t ∈ (X.map F).times (F a))
    (hb : ∃! t, t ∈ (X.map F).times (F b)) : (X.map F).precedes (F a) (F b) := by
  obtain ⟨φ, hφ, hr⟩ := map_clocked hF
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨a1, a2⟩ := Lib.N17_2Step.firstTime_spec h1
  obtain ⟨b1, b2⟩ := Lib.N17_2Step.firstTime_spec h2
  have ha' : φ (X.firstTime {a}) ∈ (X.map F).times (F a) := ⟨hφ.maps a1, by rw [hr _ a1, a2]⟩
  have hb' : φ (X.firstTime {b}) ∈ (X.map F).times (F b) := ⟨hφ.maps b1, by rw [hr _ b1, b2]⟩
  refine ⟨⟨_, ha'.1, ha'.2⟩, ⟨_, hb'.1, hb'.2⟩, ?_⟩
  rw [firstTime_unique ha ha', firstTime_unique hb hb']
  exact hφ.mono a1 b1 h3

/-- The order on the first arc of a simple join. -/
theorem precedes_join (hs : (I.join T).Simple) (h : I.finish = T.start) {r r' : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (hr' : r' ∈ Icc (0 : ℝ) 1)
    (hle : r ≤ r') : (I.join T).precedes (I.run r) (I.run r') := by
  obtain ⟨φ, hφ⟩ := exists_clocked (Lib.N1_1J.continuous_joinF h).continuousOn
  have key : ∀ t ∈ Icc (0 : ℝ) 1, φ (t / 2) ∈ (I.join T).times (I.run t) := fun t ht => by
    have h2 : t / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨hφ.maps h2, (hφ.run _ h2).trans ?_⟩
    unfold Lib.N1_1J.joinF
    rw [ite_eq_left (by linarith [ht.2])]; congr 1; ring
  have huniq : ∀ t ∈ Icc (0 : ℝ) 1, ∃! u, u ∈ (I.join T).times (I.run t) := fun t ht =>
    ⟨_, key t ht, fun u hu => hs hu.1 (key t ht).1 (hu.2.trans (key t ht).2.symm)⟩
  refine ⟨⟨_, (key r hr).1, (key r hr).2⟩, ⟨_, (key r' hr').1, (key r' hr').2⟩, ?_⟩
  rw [firstTime_unique (huniq r hr) (key r hr), firstTime_unique (huniq r' hr') (key r' hr')]
  exact hφ.mono ⟨by linarith [hr.1], by linarith [hr.2]⟩ ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ (by linarith)

theorem subset_coverFill (A : Region) : A ⊆ coverFill A := fun _ hx h => connectedComponentIn_subset _ _ h hx

/-- **The chord visits the perimeter backwards.** Of two points of the perimeter of the side `s`, each visited once by the chord, the later one
on the perimeter is visited first. -/
theorem past_backwards {s : Side} (hF : Fused d) (hi : InjOn d.chart (closure half)) (ho : d.oneTurn) (hL : d.oldLap s I T) {t t' : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1) (hlt : t < t')
    (h1 : ∃! u, u ∈ d.past.times (d.chart (realPt (yy s t)))) (h2 : ∃! u, u ∈ d.past.times (d.chart (realPt (yy s t')))) :
    d.past.precedes (d.chart (realPt (yy s t'))) (d.chart (realPt (yy s t))) := by
  obtain ⟨⟨-, ⟨hord, hcl, -, -⟩, -, hcont⟩, -, -, hIf, hTs, -, hImap, hbank, -, htr⟩ := hL
  have hpast : d.old.map (coverIn d.u) = d.past := ho.2.1
  have hcold : ContinuousOn (coverIn d.u) d.old.trace := hcont.mono (hcl ▸ subset_coverFill _)
  have hcI : ContinuousOn (coverIn d.u) I.trace := hcold.mono fun x hx => (htr.symm.subset hx).1
  obtain ⟨φ, hφ, hφr⟩ := map_clocked hcI
  obtain ⟨ψ, hψ⟩ := exists_clocked (per_cont hF s)
  -- the points of the arc over the two points of the perimeter
  have lift : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, φ r = ψ t ∧ coverIn d.u (I.run r) = d.chart (realPt (yy s t)) := fun t ht => by
    have ht0 := Ioo_subset_Icc_self ht
    obtain ⟨r, hr, e⟩ := hφ.surj (hψ.maps ht0)
    refine ⟨r, hr, e, ?_⟩
    rw [← hφr r hr, e, hImap, perimeter_eq, hψ.run t ht0, per_in ht]
  obtain ⟨r, hr, e, er⟩ := lift t ht
  obtain ⟨r', hr', e', er'⟩ := lift t' ht'
  have hne : d.chart (realPt (yy s t)) ≠ d.chart (realPt (yy s t')) := fun h =>
    hlt.ne (Lib.N60_3Fin.yy_inj s ht ht' (by
      have := hi (Lib.N9_8.realPt_mem_closure_half _) (Lib.N9_8.realPt_mem_closure_half _) h
      exact Complex.ofReal_injective (OnePoint.coe_injective this)))
  have hle : r ≤ r' := by
    by_contra hn
    have h3 := hφ.mono hr' hr (not_le.1 hn).le
    rw [e, e'] at h3
    have h4 := le_antisymm h3 (hψ.mono (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self ht') hlt.le)
    refine hne ?_
    rw [← er, ← er', ← hφr r hr, ← hφr r' hr', e, e', h4]
  have hb := hord.2.2.2.2.2.2.1 s
  rw [hbank] at hb
  have hp := precedes_join (hbank ▸ (hord.1 s).1) (hIf.trans hTs.symm) hr hr' hle
  have hq := (hb.2 _ hp.1 _ hp.2.1).1 hp
  rw [← hpast] at h1 h2 ⊢
  rw [← er] at h1; rw [← er'] at h2; rw [← er, ← er']
  exact precedes_map hcold hq h2 h1

/-- **25.Fl11, deterministic form.** -/
theorem goes_of_oldLap (hF : Fused d) (hi : InjOn d.chart (closure half)) (ht : d.turned) (hL : ∃ s I T, d.oldLap s I T) :
    d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart) := by
  obtain ⟨s, I, T, hL⟩ := hL
  have hs : s = d.side := ht.2.2.2.2.1 s I T hL
  rw [← hs]
  have back : ∀ x y : ℝ, (∃! u, u ∈ d.past.times (d.chart (realPt x))) → (∃! u, u ∈ d.past.times (d.chart (realPt y))) →
      s.sign * y < s.sign * x → d.past.precedes (d.chart (realPt y)) (d.chart (realPt x)) := fun x y hx hy hlt => by
    obtain ⟨t, ht1, rfl⟩ := yy_surj s x
    obtain ⟨t', ht2, rfl⟩ := yy_surj s y
    refine past_backwards hF hi ht.1 hL ht1 ht2 ?_ hx hy
    have e : ∀ t, s.sign * yy s t = -Real.tan (π * (t - 1/2)) := fun t => by
      unfold yy; rcases Lib.N60_3Fin.sq_sign s with h | h <;> rw [h] <;> ring
    rw [e, e] at hlt
    rcases lt_trichotomy t t' with h | h | h
    · exact h
    · subst h; exact absurd hlt (lt_irrefl _)
    · exact absurd (tan_mono ht2 ht1 h) (not_lt.2 (by linarith))
  cases s with
  | left =>
    show GoesCw d.past d.chart
    intro x y hxy hx hy
    exact back x y hx hy (by simp only [Side.sign]; linarith)
  | right =>
    show GoesCcw d.past d.chart
    intro x y hxy hx hy
    exact back y x hy hx (by simp only [Side.sign]; linarith)

/-- **25.Fl11** for every branching word. -/
theorem ae_goes (K : ℝ) (w : Word) (u : ℂ) (hK : narrow K) (hw : w.branching K) (hu : u ∈ H) :
    ∀ᵐ g ∂w.field K, let d := fusedAt K w g u
      d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart) := by
  filter_upwards [Lib.N60_3Fin.randomStep n35_3 n47_2 n59_1 K w u hK hw hu, n60_4 K w u ∅ hK hw hu countable_empty (fun _ h => absurd h (notMem_empty _)),
    n64_1 K w u hK hw hu] with g h1 h2 h3
  obtain ⟨s, I, T, hL⟩ := h2.1
  exact goes_of_oldLap h1.1 hL.2.1.2.2.1 h3 ⟨s, I, T, hL⟩

end MoT.S25FL11
