import MoT.Num.N25_4Def
import IGBlueprint.S51Tour
import IGBlueprint.S35Targets
import IGBlueprint.S34Cells
import IGBlueprint.S34Inward
import IGBlueprint.Lib.N48_5Fin

/-!
# 25.4: the plain filling visits the near boundary point first

`plain_order`: for real points `p`, `q` with `-p⁻¹ < -q⁻¹ < 0` or `0 < -q⁻¹ < -p⁻¹` the filling of `(ℍ; 0, ∞)` visits `p` before `q`. The order is read from
the tour of `IGBlueprint.S51Tour`: the branches to `p` and `q` separate at a boundary point between them, and the side away from the closing comes first.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_4

open IGBlueprint.Lib.N51_3Fin
open IGBlueprint.Lib.N1_1 (Lc Lc_part Lc_nonneg part_part part_zero_one part_run)

local notation "I" => unitInterval

theorem steps : N36_2Fin.Steps := N49_1Fin.steps36 n34_2 n34_3 n34_4 n35_3

/-! ### The tour -/

section Tour

variable {S : Set Sph} {B : Sph → Curve} {e : BoundaryList} {Z : Curve} {v : Curve → ℝ}

/-- The branch to the near point ends first. -/
theorem ps_le_ps (h : Rd S B e Z v) {i j : Lab S} (hij : sg i < sg j ∧ sg j < 0 ∨ 0 < sg j ∧ sg j < sg i) :
    ps S B v (B i) ≤ ps S B v (B j) := by
  have ht := h.tree
  set T := ht.twig h.hp with hT
  have hne : i ≠ j := by rintro rfl; rcases hij with h1 | h1 <;> linarith [h1.1, h1.2]
  have e1 : T.κ i j = com B i j := rfl
  have e2 : T.L i = Lc (B i) := rfl
  have e3 : T.L j = Lc (B j) := rfl
  have s1 : T.s i = sg i := rfl
  have s2 : T.s j = sg j := rfl
  have hj : com B i j < Lc (B j) := by
    refine lt_of_le_of_ne (by rw [ht.com_symm]; exact ht.com_le j i) fun h1 => ?_
    have h2 := T.miss j i hne.symm (by rw [T.symm j i]; exact h1)
    rw [s1, s2] at h2
    rcases hij with h3 | h3
    · rcases h2.1 (h3.1.trans h3.2) with h4 | h4 <;> linarith [h3.1, h3.2]
    · rcases h2.2 (h3.1.trans h3.2) with h4 | h4 <;> linarith [h3.1, h3.2]
  refine h.ps_le (N68_4Fin.lab_grown ht i) fun A hA => ?_
  obtain ⟨u, hu, rfl⟩ := strict_piece hA.2
  have hi0 := ht.len' i
  have hj0 := ht.len' j
  have hl : Lc ((B i).part 0 u) = u * Lc (B i) := Lc_part _ ⟨hu.1, hu.2.le⟩
  have hpi : ((B i).part 0 u).Prefix (B i) := ⟨u, ⟨hu.1, hu.2.le⟩, rfl⟩
  rcases le_or_gt (Lc ((B i).part 0 u)) (com B i j) with h1 | h1
  · -- a common beginning
    refine h.le_ps ⟨hA.1, ?_⟩
    have h2 : ((B i).part 0 u).Prefix (B j) := by
      rw [eq_bg hi0 hpi, ht.com_eq (Lc_nonneg _) h1]
      exact bg_prefix hj0 (Lc_nonneg _) (h1.trans hj.le)
    exact ⟨h2, fun e' => by rw [e'] at h1; exact absurd hj (not_lt.2 h1)⟩
  · -- after the separation
    have hi : com B i j < Lc (B i) := h1.trans_le (len_le hpi)
    have hk0 := ht.com_pos i j
    obtain ⟨w, hw, hwB⟩ := (N68_4Fin.lab_grown ht j).bf ht (t := com B i j / Lc (B j)) ⟨by positivity, (div_lt_one hj0).2 hj⟩
    have hwI : w ∈ I := ⟨(div_nonneg hk0.le hj0.le).trans hw.1.le, hw.2.le⟩
    refine le_trans (le_of_lt ?_) (h.le_ps hwB)
    refine (h.iff hA.1 hwB.1 hpi ⟨w, hwI, rfl⟩).2 (Or.inr ⟨h1, ?_, ⟨hi, hj⟩, ?_⟩)
    · show com B i j < Lc ((B j).part 0 w)
      rw [Lc_part _ hwI]; exact (div_lt_iff₀ hj0).1 hw.1
    · obtain ⟨h0, h2⟩ := T.fork i j hi hj
      rw [s1, s2] at h2
      show (T.X i (T.κ i j) < 0 ∧ T.s i < T.X i (T.κ i j) ∧ T.X i (T.κ i j) < T.s j) ∨
        (0 < T.X i (T.κ i j) ∧ T.s j < T.X i (T.κ i j) ∧ T.X i (T.κ i j) < T.s i)
      rw [s1, s2]
      rcases hij with h3 | h3 <;> rcases h2 with h2 | h2
      · exact Or.inl ⟨h2.2.trans h3.2, h2⟩
      · linarith [h2.1, h2.2, h3.1]
      · linarith [h2.1, h2.2, h3.2]
      · exact Or.inr ⟨h3.1.trans h2.1, h2⟩

/-- A time of the insertion which the erasure sends to `c`. -/
theorem exists_time {T : ℝ → ℝ} (hT : erasureClock T) {c : ℝ} (hc : c ∈ I) :
    ∃ s ∈ I, T s = c ∧ ¬ flatInterior T s := by
  have hK : IsCompact {s ∈ I | T s = c} := by
    have h1 : {s ∈ I | T s = c} = I ∩ T ⁻¹' {c} := rfl
    rw [h1]
    exact isCompact_Icc.of_isClosed_subset (hT.1.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hne : {s ∈ I | T s = c}.Nonempty := by
    obtain ⟨s, hs, e⟩ := hT.2.2.symm ▸ hc
    exact ⟨s, hs, e⟩
  obtain ⟨h1, h2⟩ := hK.sInf_mem hne
  refine ⟨_, h1, h2, ?_⟩
  rintro ⟨a, ha, b, hb, hab, hbb, he⟩
  have h3 : T a = c := le_antisymm (h2 ▸ hT.2.1 ha h1 hab.le) (by rw [he, ← h2]; exact hT.2.1 h1 hb hbb.le)
  exact absurd (csInf_le hK.bddBelow ⟨ha, h3⟩) (not_le.2 hab)

/-- The insertion is at the ends of the branches in the order of the tour. -/
theorem run_order {X : Curve} {T : ℝ → ℝ} (h : Rd S B e Z v) (hT : erasureClock T)
    (hX : ∀ s ∈ I, ¬ flatInterior T s → X.run s = Z.run (T s))
    {i j : Lab S} (hij : sg i < sg j ∧ sg j < 0 ∨ 0 < sg j ∧ sg j < sg i) :
    ∃ s ∈ I, ∃ t ∈ I, s < t ∧ X.run s = i ∧ X.run t = j := by
  have ht := h.tree
  obtain ⟨a1, a2⟩ := h.place (N68_4Fin.lab_grown ht i)
  obtain ⟨b1, b2⟩ := h.place (N68_4Fin.lab_grown ht j)
  have e1 : (B i).finish = i := (ht.runs i i.2.1 i.2.2).1.1
  have e2 : (B j).finish = j := (ht.runs j j.2.1 j.2.2).1.1
  obtain ⟨s, hs, s1, s2⟩ := exists_time hT a1
  obtain ⟨t, ht', t1, t2⟩ := exists_time hT b1
  have x1 : X.run s = i := by rw [hX s hs s2, s1, a2, e1]
  have x2 : X.run t = j := by rw [hX t ht' t2, t1, b2, e2]
  refine ⟨s, hs, t, ht', ?_, x1, x2⟩
  by_contra! hts
  have h1 := hT.2.1 ht' hs hts
  rw [s1, t1] at h1
  have h2 := le_antisymm (ps_le_ps h hij) h1
  rw [h2, b2, e1, e2] at a2
  have h3 : sg i = sg j := by rw [← a2]
  rcases hij with h4 | h4 <;> linarith [h4.1, h4.2]

end Tour

/-! ### The filling -/

theorem tree_eq_plain {K : ℝ} (hK : narrow K) : treeFill K .bare =ᵐ[Word.bare.field K] plainFill K :=
  N48_5Fin.treeStep_of steps n49_2 N48_5Fin.pairStep N48_5Fin.cellStep N48_5Fin.Tou.tourStep K hK _ (n51_3 K .bare hK (N63_3Fin.bare_two hK)).1

/-- A boundary list of all rational points and `∞`. -/
theorem exists_list : ∃ e : BoundaryList, e.good ∧ ∀ q : ℚ, realPt q ∈ range e := by
  obtain ⟨e, he⟩ := N51_3Fin.exists_good
  obtain ⟨f, hf⟩ := exists_surjective_nat ℚ
  refine ⟨fun n => if n % 2 = 0 then e (n / 2) else realPt (f (n / 2) : ℚ), ⟨?_, ?_, ?_⟩, fun q => ?_⟩
  · rintro _ ⟨n, rfl⟩
    dsimp only
    split_ifs
    · exact he.1 (mem_range_self _)
    · refine ⟨N2_9.realPt_mem_closure_half _, fun h => ?_⟩
      exact N7_3Fin.realPt_not_half _ (interior_subset h)
  · obtain ⟨n, hn⟩ := he.2.1
    exact ⟨2 * n, by simp [hn]⟩
  · refine he.2.2.trans (closure_mono ?_)
    rintro _ ⟨n, rfl⟩
    exact ⟨2 * n, by simp⟩
  · obtain ⟨n, rfl⟩ := hf q
    refine ⟨2 * n + 1, ?_⟩
    have h1 : (2 * n + 1) % 2 = 1 := by omega
    have h2 : (2 * n + 1) / 2 = n := by omega
    simp only [h1, h2, one_ne_zero, ite_false]

/-- **The order of the plain filling**: of two rational boundary points on one side the near one comes first. -/
def Ordered (X : Curve) : Prop :=
  ∀ p q : ℚ, (0 < p ∧ p < q ∨ q < p ∧ p < 0) → ∃ s ∈ I, ∃ t ∈ I, s < t ∧ X.run s = realPt p ∧ X.run t = realPt q

theorem plain_order {K : ℝ} (hK : narrow K) : ∀ᵐ g ∂Word.bare.field K, Ordered (plainFill K g) := by
  obtain ⟨e, he, hq⟩ := exists_list
  obtain ⟨z, hz⟩ := N49_2Fin.exists_inHalf
  have h1 := (n51_3 K .bare hK (N63_3Fin.bare_two hK)).1.2 e he z hz
  have h2 := N51_3Fin.branchStep (N51_3Fin.inputs_of n35_3 n49_2) K .bare e hK (N63_3Fin.bare_two hK) he
  filter_upwards [h1, h2, tree_eq_plain hK] with g h0 b d
  obtain ⟨Z, v, T, a1, a2, -, -, -, a6, -⟩ := h0
  intro p q hpq
  rw [← d]
  have hR : Rd (range e) (fun v => targetBranch K .bare v g) e Z v :=
    ⟨b, he.2.1, he.2.2, fun _ => ite_eq_left rfl, rfl, a1⟩
  have hp0 : p ≠ 0 := by rcases hpq with h | h; exacts [h.1.ne', h.2.ne]
  have hq0 : q ≠ 0 := by rcases hpq with h | h; exacts [(h.1.trans h.2).ne', (h.1.trans h.2).ne]
  have hne : ∀ {q : ℚ}, q ≠ 0 → realPt q ≠ pt 0 := fun h h' => h (by exact_mod_cast OnePoint.coe_injective h')
  refine run_order hR a2 a6 (i := ⟨_, hq p, hne hp0⟩) (j := ⟨_, hq q, hne hq0⟩) ?_
  show sg (realPt p) < sg (realPt q) ∧ sg (realPt q) < 0 ∨ 0 < sg (realPt q) ∧ sg (realPt q) < sg (realPt p)
  rw [N51_3Fin.sg_real (by exact_mod_cast hp0), N51_3Fin.sg_real (by exact_mod_cast hq0)]
  rcases hpq with ⟨h, h'⟩ | ⟨h, h'⟩
  · have h1 : (0:ℝ) < p := by exact_mod_cast h
    have h2 : (p:ℝ) < q := by exact_mod_cast h'
    exact Or.inl ⟨neg_lt_neg (inv_strictAnti₀ h1 h2), neg_lt_zero.2 (inv_pos.2 (h1.trans h2))⟩
  · have h1 : (p:ℝ) < 0 := by exact_mod_cast h'
    have h2 : (q:ℝ) < p := by exact_mod_cast h
    exact Or.inr ⟨neg_pos.2 (inv_lt_zero.2 (h2.trans h1)), neg_lt_neg ((inv_lt_inv_of_neg h1 (h2.trans h1)).2 h2)⟩

end MoT.Num.N25_4
