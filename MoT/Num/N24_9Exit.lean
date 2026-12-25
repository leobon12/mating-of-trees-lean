import MoT.Num.N24_9Merge
import IGBlueprint.Lib.N79_1RulPstMovMea

/-!
# 24.9: two curves with common tails, and the exit from an open set

`no_self_tail`: a curve is not one of its own strict tails. `exits`: let `J` be a closed set in the open set `B`, and let two curves have common tails wherever one of them is off `J`; then both stay in `B`, or
they have a common tail which starts before both exits from `B`. `same_prefix`: a curve with the same part before the exit from `B` has the same prefixes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped Real Classical
open IGBlueprint.Lib.N59_1Fin (Ahead)

namespace MoT.Num.N24_9

attribute [-instance] curveTopology

local notation "I" => unitInterval

variable {X Y X' Y' : Curve} {B J : Set Sph}

/-- **A curve of positive length is not one of its own strict tails.** -/
theorem no_self_tail (hX : 0 < N1_1.Lc X) {t w : ℝ} (ht : 0 ≤ t) (htw : t < w) (hw : w < 1) (e : X.part t 1 = X.part w 1) : False := by
  have hc : IsClosed {v : ℝ | X.part v 1 = X.part t 1} := isClosed_eq ((N79_1RulPst.Mov.part_cont X).comp (Continuous.prodMk continuous_id continuous_const)) continuous_const
  have hK : IsCompact (Icc t 1 ∩ {v : ℝ | X.part v 1 = X.part t 1}) := isCompact_Icc.inter_right hc
  obtain ⟨S, ⟨hS, hSe⟩, hmax⟩ := hK.exists_isGreatest ⟨w, ⟨htw.le, hw.le⟩, e.symm⟩
  have hwS : w ≤ S := hmax ⟨⟨htw.le, hw.le⟩, e.symm⟩
  have hS1 : S < 1 := lt_of_le_of_ne hS.2 fun h1 => by
    have h2 := N67_1Fin.not_flat hX ht (htw.trans hw) le_rfl
    rw [show X.part t 1 = X.part S 1 from (show X.part S 1 = X.part t 1 from hSe).symm, h1] at h2
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, h3⟩ := h2
    have h5 : ∀ x ∈ Icc (0 : ℝ) 1, (X.part 1 1).run x = X.run 1 := N5_2Fin.run_const fun r => by
      show X.run (1 + (1 - 1) * r) = _
      congr 1; ring
    exact h3 ((h5 x hx).trans (h5 y hy).symm)
  obtain ⟨c', hc', -, h1, h2⟩ := N67_1Fin.arc_cut' (A := X) (B := X) hX hS1 ht (htw.trans hw) le_rfl hSe (c := S) ⟨hS.1, hS1⟩
  have h3 := (h2 (htw.trans_le hwS)).1
  exact absurd (hmax (show c' ∈ _ from ⟨⟨hS.1.trans hc'.1, hc'.2.le⟩, h1.trans hSe⟩)) (not_le.2 h3)

/-- In each time interval during which `X` is off `J` there is a time from which on `X` is a tail of `Y`. -/
def Tails (J : Set Sph) (X Y : Curve) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → (∀ t ∈ Ioo a b, X.run t ∉ J) → ∃ t ∈ Ioo a b, ∃ t' ∈ Ioo (0 : ℝ) 1, X.part t 1 = Y.part t' 1

/-- The first exit from `B`. -/
theorem first_exit (hB : IsOpen B) (h0 : X.run 0 ∈ B) (h : ∃ t ∈ Icc (0 : ℝ) 1, X.run t ∉ B) : ∃ a ∈ Ioc (0 : ℝ) 1, X.run a ∉ B ∧ ∀ t ∈ Ico 0 a, X.run t ∈ B := by
  obtain ⟨t, ht, h1⟩ := h
  obtain ⟨a, ⟨h2, h3⟩, h4⟩ := (isCompact_Icc.inter_right (hB.isClosed_compl.preimage (N17_2Window.continuous_run X))).exists_isLeast ⟨t, ht, h1⟩
  exact ⟨a, ⟨h2.1.lt_of_ne fun e => h3 (e ▸ h0), h2.2⟩, h3, fun r hr => by
    by_contra h5; exact absurd (h4 ⟨⟨hr.1, hr.2.le.trans h2.2⟩, h5⟩) (not_le.2 hr.2)⟩

/-- Before the exit there is a common tail. -/
theorem near_exit (hJ : IsClosed J) (hJB : J ⊆ B) (hT : Tails J X Y) {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (h : X.run a ∉ B) :
    ∃ t ∈ Ioo 0 a, ∃ t' ∈ Ioo (0 : ℝ) 1, X.part t 1 = Y.part t' 1 := by
  obtain ⟨ε, hε, h1⟩ := Metric.eventually_nhds_iff.1 ((N17_2Window.continuous_run X).continuousAt.eventually (hJ.isOpen_compl.mem_nhds fun h2 => h (hJB h2)))
  have h2 : max 0 (a - ε / 2) < a := max_lt ha.1 (by linarith)
  obtain ⟨t, ht, t', ht', e⟩ := hT _ _ (le_max_left _ _) h2 ha.2 fun t ht => h1 (by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, le_max_right 0 (a - ε / 2)])
  exact ⟨t, ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩, t', ht', e⟩

/-- **The exits.** Two curves which have common tails off `J ⊆ B` both stay in `B`, or they have a common tail which starts before both exits from `B`. -/
theorem exits (hX : 0 < N1_1.Lc X) (hY : 0 < N1_1.Lc Y) (hB : IsOpen B) (hJ : IsClosed J) (hJB : J ⊆ B) (h0 : X.run 0 ∈ B) (h0' : Y.run 0 ∈ B) (hT : Tails J X Y) (hT' : Tails J Y X) :
    ((∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ B) ∧ ∀ t ∈ Icc (0 : ℝ) 1, Y.run t ∈ B) ∨
      ∃ t ∈ Ioo (0 : ℝ) 1, ∃ t' ∈ Ioo (0 : ℝ) 1, X.part t 1 = Y.part t' 1 ∧ (∀ r ∈ Icc 0 t, X.run r ∈ B) ∧ ∀ r ∈ Icc 0 t', Y.run r ∈ B := by
  by_cases hxB : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ B
  · by_cases hyB : ∀ t ∈ Icc (0 : ℝ) 1, Y.run t ∈ B
    · exact Or.inl ⟨hxB, hyB⟩
    push Not at hyB
    obtain ⟨b, hb, b1, b2⟩ := first_exit hB h0' hyB
    obtain ⟨t', ht', t, ht, e⟩ := near_exit hJ hJB hT' hb b1
    exact Or.inr ⟨t, ht, t', ⟨ht'.1, ht'.2.trans_le hb.2⟩, e.symm, fun r hr => hxB r ⟨hr.1, hr.2.trans ht.2.le⟩, fun r hr => b2 r ⟨hr.1, hr.2.trans_lt ht'.2⟩⟩
  push Not at hxB
  obtain ⟨a, ha, a1, a2⟩ := first_exit hB h0 hxB
  obtain ⟨t, ht, t', ht', e⟩ := near_exit hJ hJB hT ha a1
  by_cases hyB : ∀ r ∈ Icc (0 : ℝ) t', Y.run r ∈ B
  · exact Or.inr ⟨t, ⟨ht.1, ht.2.trans_le ha.2⟩, t', ht', e, fun r hr => a2 r ⟨hr.1, hr.2.trans_lt ht.2⟩, hyB⟩
  push Not at hyB
  obtain ⟨r₀, hr₀, hr₁⟩ := hyB
  obtain ⟨b, hb, b1, b2⟩ := first_exit hB h0' ⟨r₀, ⟨hr₀.1, hr₀.2.trans ht'.2.le⟩, hr₁⟩
  have hbt : b ≤ t' := not_lt.1 fun hlt => hr₁ (b2 r₀ ⟨hr₀.1, hr₀.2.trans_lt hlt⟩)
  obtain ⟨v', hv', v, hv, e'⟩ := near_exit hJ hJB hT' hb b1
  by_cases hva : v < a
  · exact Or.inr ⟨v, hv, v', ⟨hv'.1, hv'.2.trans_le hb.2⟩, e'.symm, fun r hr => a2 r ⟨hr.1, hr.2.trans_lt hva⟩, fun r hr => b2 r ⟨hr.1, hr.2.trans_lt hv'.2⟩⟩
  exfalso
  have hva := not_lt.1 hva
  -- a strict tail of `X` is the tail of `X`
  obtain ⟨w, hw, -, h1, h2⟩ := N67_1Fin.arc_cut' (A := X) (B := Y) hY hv.2 hv'.1.le (hv'.2.trans_le hb.2) le_rfl e'.symm (c := t') ⟨(hv'.2.trans_le hbt).le, ht'.2⟩
  exact no_self_tail hX ht.1.le (ht.2.trans_le (hva.trans hw.1)) hw.2 (e.trans h1.symm)

/-- **The same prefixes** of two curves with the same part before the exit from `B`. -/
theorem same_prefix (hX : 0 < N1_1.Lc X) (hB : IsOpen B) (e : X.through Bᶜ = X'.through Bᶜ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) (h : ∀ q ∈ Icc 0 r, X.run q ∈ B) :
    ∃ r' ∈ Icc (0 : ℝ) 1, X.part 0 r = X'.part 0 r' ∧ (r < 1 → r' < 1 ∧ Ahead X X' r r') ∧ (r = 1 → r' = 1) := by
  have hF : IsClosed Bᶜ := hB.isClosed_compl
  set T := X.firstTime Bᶜ with hT
  set T' := X'.firstTime Bᶜ with hT'
  have mT : T ∈ I := N37_3.firstTime_mem X _
  have mT' : T' ∈ I := N37_3.firstTime_mem X' _
  have e' : X.part 0 T = X'.part 0 T' := e
  have hh := (N65_4Fin.head_iff mT mT').1 e'
  have hit : ∀ {Z : Curve}, Z.firstTime Bᶜ = 1 ∨ Z.run (Z.firstTime Bᶜ) ∈ Bᶜ := fun {Z} => by
    by_cases hn : ∃ t ∈ Icc (0 : ℝ) 1, Z.run t ∉ B
    · right
      obtain ⟨t, ht, h1⟩ := hn
      have hK : IsCompact {t ∈ unitInterval | Z.run t ∈ Bᶜ} := isCompact_Icc.inter_right (hF.preimage (N17_2Window.continuous_run Z))
      have hle : sInf {t ∈ unitInterval | Z.run t ∈ Bᶜ} ≤ 1 := (csInf_le hK.bddBelow ⟨ht, h1⟩).trans ht.2
      have h2 : Z.firstTime Bᶜ = sInf {t ∈ unitInterval | Z.run t ∈ Bᶜ} := by
        unfold Curve.firstTime; rw [csInf_insert hK.bddBelow ⟨t, ht, h1⟩]; exact min_eq_right hle
      rw [h2]; exact (hK.sInf_mem ⟨t, ht, h1⟩).2
    · left
      push Not at hn
      unfold Curve.firstTime
      rw [show {t ∈ unitInterval | Z.run t ∈ Bᶜ} = ∅ from eq_empty_of_forall_notMem fun t ht => ht.2 (hn t ht.1), insert_empty_eq, csInf_singleton]
  have hend : X.run T = X'.run T' := by have := hh 1 ⟨zero_le_one, le_rfl⟩; rwa [mul_one, mul_one] at this
  rcases lt_or_ge r T with h1 | h1
  · have hT0 : 0 < T := hr.1.trans_lt h1
    have hx : r / T ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg hr.1 hT0.le, (div_le_one hT0).2 h1.le⟩
    have hx1 : r / T < 1 := (div_lt_one hT0).2 h1
    have hrT : T * (r / T) = r := mul_div_cancel₀ _ hT0.ne'
    have hT0' : 0 < T' := mT'.1.lt_of_ne fun h0 => by
      have h2 := N67_1Fin.not_flat hX le_rfl hT0 mT.2
      unfold Curve.Nontrivial at h2
      rw [N47_3Fin.trace_part X le_rfl hT0.le mT.2] at h2
      obtain ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, h3⟩ := h2
      have h4 : ∀ p ∈ Icc 0 T, X.run p = X'.run 0 := fun p hp => by
        have := hh (p / T) ⟨div_nonneg hp.1 hT0.le, (div_le_one hT0).2 hp.2⟩
        rwa [mul_div_cancel₀ _ hT0.ne', ← h0, zero_mul] at this
      exact h3 ((h4 p hp).trans (h4 q hq).symm)
    have hlt : T' * (r / T) < T' := mul_lt_of_lt_one_right hT0' hx1
    refine ⟨T' * (r / T), ⟨mul_nonneg mT'.1 hx.1, hlt.le.trans mT'.2⟩, ?_, fun _ => ⟨hlt.trans_le mT'.2, T, ⟨h1, mT.2⟩, T', ⟨hlt, mT'.2⟩, ?_⟩, fun h2 => absurd (h2 ▸ h1) (not_lt.2 mT.2)⟩
    · have h2 := MoT.Num.N24_8.part_zero_part X mT hx
      have h3 := MoT.Num.N24_8.part_zero_part X' mT' hx
      rw [hrT] at h2
      rw [← h2, ← h3, e']
    · refine N1_2.ofFun_congr fun q hq => ?_
      show X.run _ = X'.run _
      have h4 := hh (r / T + (1 - r / T) * q) ⟨add_nonneg hx.1 (mul_nonneg (by linarith) hq.1), by nlinarith [hq.2, hq.1]⟩
      rw [show r + (T - r) * q = T * (r / T + (1 - r / T) * q) by field_simp, h4]
      congr 1; ring
  · have hTB : X.run T ∈ B := h T ⟨mT.1, h1⟩
    have hT1 : T = 1 := hit.resolve_right fun h2 => h2 hTB
    have hT1' : T' = 1 := hit.resolve_right fun h2 => h2 (hend ▸ hTB)
    have hr1 : r = 1 := le_antisymm hr.2 (hT1 ▸ h1)
    exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [hr1]; rw [hT1, hT1'] at e'; exact e', fun h2 => absurd hr1 h2.ne, fun _ => rfl⟩

end MoT.Num.N24_9
