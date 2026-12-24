import MoT.Sk25Def

/-!
# 25.Fl10, the deterministic part

`exists_theta`: the outward clock `θ` of the chord in one bead, from the collapse of the filling. `exists_gap`: an interval which misses a closed set
lies in one of its gaps. `fill_inside`: a filling interval lies in the traversal interval of its bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal Classical

namespace MoT.S25FL10

open MoT.Sfc MoT.Lev MoT.Sec25Comp MoT.Sk25
open IGBlueprint.Lib

/-- The clock of the chord, read outwards: `θ u = T (φ ((e - u) / (e - o)))`, where `T` is the clock of the collapse and `φ` the change of clock from
the quantum time of the bead to the parameter of the filling. Off its flats the curve is the chord; it takes one value twice exactly when nothing is
taken from the domain left over. -/
theorem exists_theta {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (hb : BeadPath γ h η a D p F o e β) {Γ : Curve} {T : ℝ → ℝ} (hT : (readIn p).collapse half pole Γ T) :
    ∃ θ : ℝ → ℝ, ContinuousOn θ (Icc o e) ∧ AntitoneOn θ (Icc o e) ∧ θ o = 1 ∧ θ e = 0 ∧
      (∀ u ∈ Icc (o : ℝ) e, (¬∃ v ∈ Icc (o : ℝ) e, ∃ w ∈ Icc (o : ℝ) e, v < u ∧ u < w ∧ θ v = θ w) → β u = Γ.run (θ u)) ∧
      ∀ u ∈ Icc (o : ℝ) e, ∀ v ∈ Icc (o : ℝ) e, (θ u = θ v ↔ leftOver β u = leftOver β v) := by
  have hoe : (o : ℝ) < e := NNReal.coe_lt_coe.2 hb.lt
  have hd : 0 < (e : ℝ) - o := sub_pos.2 hoe
  set G : ℝ → Sph := fun s => β (e - s * (e - o)) with hG
  have hGc : ContinuousOn G (Icc 0 1) := (hb.cont.comp (by fun_prop)).continuousOn
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked hGc
  set A := readIn p with hA
  have hrun : ∀ s ∈ Icc (0 : ℝ) 1, A.run (φ s) = G s := fun s hs => by rw [hA, hb.fill]; exact hφ.run s hs
  set σ : ℝ → ℝ := fun u => (e - u) / (e - o) with hσ
  have hσm : ∀ u ∈ Icc (o : ℝ) e, σ u ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨div_nonneg (by linarith [hu.2]) hd.le, (div_le_one hd).2 (by linarith [hu.1])⟩
  have hσG : ∀ u, G (σ u) = β u := fun u => by
    show β (e - (e - u) / (e - o) * (e - o)) = β u
    rw [div_mul_cancel₀ _ hd.ne']; congr 1; ring
  have hσa : ∀ u v, u ≤ v → σ v ≤ σ u := fun u v huv => div_le_div_of_nonneg_right (by linarith) hd.le
  have hσo : σ o = 1 := div_self hd.ne'
  have hσe : σ e = 0 := by simp [hσ]
  -- each parameter is the one of an outward time
  have hσs : ∀ s ∈ Icc (0 : ℝ) 1, e - s * (e - o) ∈ Icc (o : ℝ) e ∧ σ (e - s * (e - o)) = s := fun s hs =>
    ⟨⟨by nlinarith [hs.2], by nlinarith [hs.1]⟩, by
      show (e - (e - s * (e - o))) / (e - o) = s
      rw [sub_sub_cancel, mul_div_cancel_right₀ _ hd.ne']⟩
  obtain ⟨⟨T1, T2, T3⟩, -, -, H⟩ := hT
  have hTm : ∀ s ∈ Icc (0 : ℝ) 1, T s ∈ Icc (0 : ℝ) 1 := fun s hs => T3.subset ⟨s, hs, rfl⟩
  have i0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have i1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have T0 : T 0 = 0 := by
    obtain ⟨x, hx, hx'⟩ := T3.symm.subset i0
    exact le_antisymm (hx' ▸ T2 i0 hx hx.1) (hTm 0 i0).1
  have T11 : T 1 = 1 := by
    obtain ⟨x, hx, hx'⟩ := T3.symm.subset i1
    exact le_antisymm (hTm 1 i1).2 (hx'.symm.trans_le (T2 hx i1 hx.2))
  -- the past of the filling is the outward future of the lifted curve
  have hpast : ∀ u ∈ Icc (o : ℝ) e, (A.part 0 (φ (σ u))).trace = β '' Ici u := fun u hu => by
    have hs := hσm u hu
    have hps := hφ.maps hs
    rw [N15_1.trace_part A le_rfl hps.1 hps.2]
    apply Subset.antisymm
    · rintro _ ⟨r, hr, rfl⟩
      obtain ⟨r', hr', rfl⟩ := hφ.surj ⟨hr.1, hr.2.trans hps.2⟩
      rcases le_total r' (σ u) with h1 | h1
      · refine ⟨e - r' * (e - o), ?_, (hrun r' hr').symm⟩
        have := mul_le_mul_of_nonneg_right h1 hd.le
        rw [show σ u * (e - o) = e - u from div_mul_cancel₀ _ hd.ne'] at this
        show u ≤ _
        linarith
      · rw [le_antisymm hr.2 (hφ.mono hs hr' h1), hrun _ hs, hσG]
        exact ⟨u, self_mem_Ici, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      rcases le_total v e with h1 | h1
      · have hvI : v ∈ Icc (o : ℝ) e := ⟨hu.1.trans hv, h1⟩
        exact ⟨φ (σ v), ⟨(hφ.maps (hσm v hvI)).1, hφ.mono (hσm v hvI) hs (hσa u v hv)⟩, by rw [hrun _ (hσm v hvI), hσG]⟩
      · have hz := hrun 0 i0
        rw [hφ.zero] at hz
        refine ⟨0, ⟨le_rfl, hps.1⟩, hz.trans ?_⟩
        show β (e - 0 * (e - o)) = β v
        rw [zero_mul, sub_zero, hb.after e le_rfl, hb.after v h1]
  have hsurv : ∀ u ∈ Icc (o : ℝ) e, A.survivor half pole (φ (σ u)) = leftOver β u := fun u hu => by
    rw [Curve.survivor, hpast u hu, leftOver]
  refine ⟨fun u => T (φ (σ u)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact T1.comp (hφ.toClk.cont.comp (by fun_prop) hσm) fun u hu => hφ.maps (hσm u hu)
  · exact fun u hu v hv huv => T2 (hφ.maps (hσm v hv)) (hφ.maps (hσm u hu)) (hφ.mono (hσm v hv) (hσm u hu) (hσa u v huv))
  · show T (φ (σ o)) = 1
    rw [hσo, hφ.one, T11]
  · show T (φ (σ e)) = 0
    rw [hσe, hφ.zero, T0]
  · intro u hu hn
    have hs := hσm u hu
    rw [← hσG u, ← hrun _ hs]
    refine (H _ (hφ.maps hs)).2.1 ?_
    rintro ⟨s, hs1, t, ht1, h1, h2, h3⟩
    obtain ⟨s', hs', rfl⟩ := hφ.surj hs1
    obtain ⟨t', ht', rfl⟩ := hφ.surj ht1
    have h4 : s' < σ u := not_le.1 fun h => absurd (hφ.mono hs hs' h) (not_le.2 h1)
    have h5 : σ u < t' := not_le.1 fun h => absurd (hφ.mono ht' hs h) (not_le.2 h2)
    obtain ⟨g1, g2⟩ := hσs s' hs'
    obtain ⟨g3, g4⟩ := hσs t' ht'
    refine hn ⟨_, g3, _, g1, ?_, ?_, ?_⟩
    · exact not_le.1 fun h => absurd (hσa _ _ h) (not_le.2 (g4.symm ▸ h5))
    · exact not_le.1 fun h => absurd (hσa _ _ h) (not_le.2 (g2.symm ▸ h4))
    · show T (φ (σ _)) = T (φ (σ _))
      rw [g2, g4, h3]
  · intro u hu v hv
    rw [← hsurv u hu, ← hsurv v hv]
    exact (H _ (hφ.maps (hσm u hu))).2.2 _ (hφ.maps (hσm v hv))

/-- An interval between two points of a closed set which misses the set lies in a gap. -/
theorem exists_gap {A : Set ℝ≥0} (hA : IsClosed A) {o u v e : ℝ≥0} (ho : o ∈ A) (he : e ∈ A) (hou : o ≤ u) (huv : u < v) (hve : v ≤ e)
    (hn : ∀ w ∈ Ioo u v, w ∉ A) : ∃ c d, IsGap A c d ∧ c ≤ u ∧ v ≤ d := by
  have n1 : (A ∩ Iic u).Nonempty := ⟨o, ho, hou⟩
  have b1 : BddAbove (A ∩ Iic u) := bddAbove_Iic.mono inter_subset_right
  have n2 : (A ∩ Ici v).Nonempty := ⟨e, he, hve⟩
  have b2 : BddBelow (A ∩ Ici v) := bddBelow_Ici.mono inter_subset_right
  have m1 := (hA.inter isClosed_Iic).csSup_mem n1 b1
  have m2 := (hA.inter isClosed_Ici).csInf_mem n2 b2
  refine ⟨sSup (A ∩ Iic u), sInf (A ∩ Ici v), ⟨m1.2.trans_lt (huv.trans_le m2.2), m1.1, m2.1, fun t ht htA => ?_⟩, m1.2, m2.2⟩
  rcases le_or_gt t u with h1 | h1
  · exact absurd (le_csSup b1 ⟨htA, h1⟩) (not_le.2 ht.1)
  rcases le_or_gt v t with h2 | h2
  · exact absurd (csInf_le b2 ⟨htA, h2⟩) (not_le.2 ht.2)
  exact hn t ⟨h1, h2⟩ htA

/-- A nonempty filling interval lies in the traversal interval of its bead. -/
theorem fill_inside {γ : ℝ} {h : PlaneField} {η : Contour} {a : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {o e : ℝ≥0} {β : ℝ → Sph}
    (hb : BeadPath γ h η a D p F o e β) {Γ : Curve} {V : Region} (hV : V ∈ Γ.faces) (hlt : fillStart β V < fillEnd β V) :
    (o : ℝ) ≤ fillStart β V ∧ fillEnd β V ≤ e := by
  have hVh : V ⊆ half := by
    obtain ⟨v, -, rfl⟩ := hV
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hne : (β ⁻¹' V).Nonempty := by
    by_contra h0
    rw [not_nonempty_iff_eq_empty] at h0
    simp [fillStart, fillEnd, h0] at hlt
  have key : ∀ u ∈ β ⁻¹' V, (o : ℝ) ≤ u ∧ u ≤ e := fun u hu => by
    have hu' : β u ∈ half := hVh hu
    refine ⟨not_lt.1 fun h1 => ?_, not_lt.1 fun h1 => ?_⟩
    · rw [hb.before u h1.le] at hu'
      exact IGBlueprint.Lib.N17_2Comp.pole_not_mem_half hu'
    · rw [hb.after u h1.le] at hu'
      obtain ⟨w, hw, he⟩ := hu'
      have : w = 0 := OnePoint.coe_injective he
      exact lt_irrefl (0 : ℝ) (by simpa [this] using (show 0 < w.im from hw))
  exact ⟨le_csInf hne fun u hu => (key u hu).1, csSup_le hne fun u hu => (key u hu).2⟩

end MoT.S25FL10
