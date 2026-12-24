import MoT.S27UCDef

/-!
# 27.U3a, part K: almost every auxiliary field of a bead is good (`GoodN`)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Sk25 MoT.Sec25Comp

variable {γ : ℝ}

theorem swallowed_congr {K : ℝ} {Γ A : Curve} {V : Region} {s : Side} {φ φ' : SphereMap} {u : HField} (h : IsSwallowed K Γ A V s φ u)
    (e : EqOn φ' φ (closure half)) (ht : (rootFill K s u).trace ⊆ closure half) : IsSwallowed K Γ A V s φ' u := by
  have e0 : φ' pole = φ pole := e N1_1.pole_mem_closure_half
  exact ⟨h.face, by rw [e0]; exact h.born, h.jordan, N11_4Sri.ext_congr h.chart e, h.inj.congr e.symm, h.block,
    h.filled.trans (N17_2Chart.map_congr ht e.symm), by rw [e0]; exact h.start, by rw [e0]; exact h.finish⟩

theorem goes_congr {Γ : Curve} {V : Region} {s : Side} {φ φ' : SphereMap} (h : GoesAs s Γ V φ) (e : EqOn φ' φ (closure half)) : GoesAs s Γ V φ' := by
  obtain ⟨t, ht, hg⟩ := h
  have e1 : ∀ x : ℝ, φ' (realPt x) = φ (realPt x) := fun x => e (N9_8.realPt_mem_closure_half x)
  refine ⟨t, ht, ?_⟩
  cases s
  · intro x y hxy; simp only [e1]; exact hg x y hxy
  · intro x y hxy; simp only [e1]; exact hg x y hxy

theorem ae_goodN (hγ : γ ∈ Ioo (√2) 2) {z : SeedList} (hz : inHalf z) : ∃ R, ∀ᵐ g ∂noise γ, GoodN γ z R g := by
  have hK := narrow_bigK hγ
  set K := bigK γ
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  have hw := (MoT.Pf.S25_Fl1.profiles K hK).2.2.2
  choose hm f hf hfe using fun i => (MoT.S25BRA.n25_Fl2_kernel K hK z hz).1 (z i) (hzH i)
  refine ⟨fun k c => ((f k c).2.2.1, (f k c).2.2.2.2), ?_⟩
  have h1 : ∀ᵐ g ∂noise γ, ∀ i, let d := fusedAt K (criticalPair K) g (z i)
      d.side.select (GoesCw d.past d.chart) (GoesCcw d.past d.chart) := ae_all_iff.2 fun i => S25FL11.ae_goes K _ (z i) hK hw (hzH i)
  have h2 : ∀ᵐ g ∂noise γ, ∀ i, (rootFill K (Fusion.side (fusedAt K (criticalPair K) g (z i)))
      (Fusion.unsigned (fusedAt K (criticalPair K) g (z i)))).trace = closure half :=
    ae_all_iff.2 fun i => N51_1Fin.cell_law n35_3 N51_1Fin.lawStep hK hw (hzH i) (p := fun s h => (rootFill K s h).trace = closure half)
      fun s => by filter_upwards [(n49_2 K s hK).2.1.2.2.2.2.1] with h hh using hh.2
  filter_upwards [ae_isBeadComp K hK z hz, h1, h2, ae_all_iff.2 hfe, MoT.S25BRA.n25_Fl2_chord K hK] with g g1 g2 g3 g4 g5
  have hcell : ∀ k, (fusedAt K (criticalPair K) g (z k)).cell = (graphPath K (criticalPair K) g).offCell (z k) := fun k => by
    have hC := g1.2 k
    have hmem : pt (z k) ∈ (fusedAt K (criticalPair K) g (z k)).cell := by
      have hne : (fusedAt K (criticalPair K) g (z k)).cell.Nonempty := by
        obtain ⟨y, hy, e⟩ := hC.face
        rw [e]; exact ⟨y, mem_connectedComponentIn hy⟩
      exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 hne)
    obtain ⟨y, hy, e⟩ := hC.face
    rw [e] at hmem ⊢
    exact connectedComponentIn_eq hmem
  refine ⟨?_, ?_, fun k => ?_⟩
  · have h := (g5 1 one_pos).2
    have e : dilation 1 = id := by
      funext x; induction x using OnePoint.rec with
      | infty => rfl
      | coe w => simp [dilation, atInfinity]
    rw [e, N1_1.map_id, N1_1.map_id] at h
    exact h
  · rw [g1.1]; congr 1; funext k; exact hcell k
  · intro c d
    have hC := g1.2 k
    have e1 : f k c = d.code := g4 k
    have es : d.side = (f k c).2.2.1 := by rw [e1]; rfl
    have ec : EqOn (f k c).2.2.2.2 d.chart (closure half) := fun p hp => by rw [e1]; exact ite_eq_left hp
    have hsw : IsSwallowed K c (pairedFill K g) d.cell d.side d.chart d.unsigned := by
      obtain ⟨t, ht, hp⟩ := hC.born
      exact ⟨hC.face, ⟨t, ht, by rw [hC.root, ← hp, N1_1J.part_finish]⟩, S25FL11.jordan_of_chart hC.chart hC.inj, hC.chart, hC.inj, hC.block, hC.filled,
        hC.start.trans hC.root.symm, hC.finish.trans hC.root.symm⟩
    have hgo : GoesAs d.side c d.cell d.chart := by
      obtain ⟨t, ht, hp⟩ := hC.born
      exact ⟨t, ht, by rw [hp]; exact g2 k⟩
    refine ⟨es, ?_⟩
    show IsSwallowed K c _ (c.offCell (z k)) (f k c).2.2.1 (f k c).2.2.2.2 _ ∧ GoesAs (f k c).2.2.1 c (c.offCell (z k)) (f k c).2.2.2.2 ∧
      (rootFill K (f k c).2.2.1 _).trace ⊆ _
    rw [← es, ← hcell k]
    exact ⟨swallowed_congr hsw ec (g3 k).subset, goes_congr hgo ec, (g3 k).subset⟩

end MoT.S27UC
