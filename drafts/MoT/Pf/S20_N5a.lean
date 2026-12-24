import IGBlueprint.Lib.N29_1TailClock
import IGBlueprint.Lib.N31_6
import IGBlueprint.Lib.N1_2Restart

/-!
# 20.N20.5, first part: common tails of two curves, and lengths along a curve

Two curves whose pieces from `m1` and from `m2` on agree also agree, point for point, further along. A measure on the
time of a curve with no atoms, positive on intervals, finite before time one and infinite in total gives a length
`a ↦ ν [0,a]` which is a homeomorphism of `[0,1)` onto `[0,∞)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.Pf.S20_N5

open IGBlueprint
open IGBlueprint.Lib

local notation "I" => unitInterval

lemma continuous_run (c : Curve) : Continuous c.run := by
  have : c.run = IccExtend (zero_le_one (α := ℝ)) c.rep := by
    funext t
    unfold Curve.run IccExtend
    simp only [Function.comp_apply]
    split_ifs with h h0
    · rw [projIcc_of_mem _ h]
    · rw [projIcc_of_le_left _ h0.le]; rfl
    · have : 1 ≤ t := by
        by_contra hc
        exact h ⟨not_lt.1 h0, (not_le.1 hc).le⟩
      rw [projIcc_of_right_le _ this]; rfl
  rw [this]
  exact c.rep.continuous.Icc_extend'

/-- The raw curve of the piece of `A` from `m` on. -/
def piece (A : Curve) (m : ℝ) : RawCurve :=
  ⟨fun u : I => A.run (m + (1 - m) * u), (continuous_run A).comp (by fun_prop)⟩

lemma ofRaw_piece (A : Curve) (m : ℝ) : Curve.ofRaw (piece A m) = A.part m 1 :=
  (N1_2.ofFun_eq_ofRaw (fun _ => rfl)).symm

lemma clock_piece_pos {A : Curve} {m : ℝ} (h : A.run m ≠ A.run 1) : 0 < Curve.clock (piece A m) 1 := by
  have h0 : Curve.clock (piece A m) 0 = 0 := N4_3Rep.clock_zero _
  have hnn : 0 ≤ Curve.clock (piece A m) 1 := by
    rw [← h0]; exact N4_3Rep.clock_mono _ (zero_le_one (α := I))
  refine lt_of_le_of_ne hnn fun e => h ?_
  have := N4_3Rep.eq_of_clock_eq (piece A m) (a := 0) (b := 1) zero_le_one (by rw [h0]; exact e)
  have e0 : piece A m 0 = A.run m := by simp [piece]
  have e1 : piece A m 1 = A.run 1 := by
    show A.run (m + (1 - m) * ((1 : I) : ℝ)) = A.run 1
    rw [Icc.coe_one]; ring_nf
  rwa [e0, e1] at this

lemma ofRaw_piece_tail (A : Curve) {m p : ℝ} (s : I) (hs : (s : ℝ) * (1 - m) = p - m) :
    Curve.ofRaw ((piece A m).comp (N24_5.tailMap s)) = A.part p 1 := by
  refine (N1_2.ofFun_eq_ofRaw (fun u => ?_)).symm
  show A.run (m + (1 - m) * ((s : ℝ) + (1 - (s : ℝ)) * (u : ℝ))) = A.run (p + (1 - p) * (u : ℝ))
  congr 1
  linear_combination (1 - (u : ℝ)) * hs

/-- A point of `A` beyond the common tail's start has its partner on `B`. -/
theorem tail_point {A B : Curve} {m1 m2 p : ℝ} (hm : A.part m1 1 = B.part m2 1) (h1 : m1 < 1) (h2 : m2 < 1)
    (hp : p ∈ Ico m1 1) (hne : A.run p ≠ A.run 1) (hne0 : A.run m1 ≠ A.run 1) :
    ∃ q ∈ Ico m2 1, A.part p 1 = B.part q 1 := by
  have hm1 : (0 : ℝ) < 1 - m1 := by linarith
  set s : I := ⟨(p - m1) / (1 - m1), div_nonneg (by linarith [hp.1]) hm1.le,
    (div_le_one hm1).2 (by linarith [hp.2])⟩ with hs
  have hsm : (s : ℝ) * (1 - m1) = p - m1 := by
    show (p - m1) / (1 - m1) * (1 - m1) = p - m1
    exact div_mul_cancel₀ _ hm1.ne'
  have hAB : Curve.ofRaw (piece A m1) = Curve.ofRaw (piece B m2) := by
    rw [ofRaw_piece, ofRaw_piece]; exact hm
  have hBne : B.run m2 ≠ B.run 1 := by
    have e0 := congrArg Curve.start hm
    have e1 := congrArg Curve.finish hm
    rw [N31_6.start_part, N31_6.start_part] at e0
    rw [N31_6.finish_part, N31_6.finish_part] at e1
    rwa [← e0, ← e1]
  have hLA := clock_piece_pos hne0
  have hLB := clock_piece_pos hBne
  have hsA : (N4_3Rep.Phi (piece A m1) s : ℝ) < 1 := by
    refine lt_of_le_of_ne (N4_3Rep.Phi (piece A m1) s).2.2 fun e => hne ?_
    have e' : N4_3Rep.Phi (piece A m1) s = N4_3Rep.Phi (piece A m1) 1 := by
      rw [N4_3Rep.Phi_one _ hLA]; exact Subtype.ext e
    have := N4_3Rep.eq_of_Phi_eq _ hLA e'
    have ep : piece A m1 s = A.run p := by
      show A.run (m1 + (1 - m1) * (s : ℝ)) = A.run p
      congr 1; linear_combination hsm
    have e1 : piece A m1 1 = A.run 1 := by
      show A.run (m1 + (1 - m1) * ((1 : I) : ℝ)) = A.run 1
      rw [Icc.coe_one]; ring_nf
    rwa [ep, e1] at this
  obtain ⟨t, ht⟩ := N4_3Rep.Phi_surj _ hLB (N4_3Rep.Phi (piece A m1) s)
  have htB : (N4_3Rep.Phi (piece B m2) t : ℝ) < 1 := by rw [ht]; exact hsA
  have ht1 : (t : ℝ) < 1 := by
    refine lt_of_le_of_ne t.2.2 fun e => ?_
    have : t = 1 := Subtype.ext e
    rw [this, N4_3Rep.Phi_one _ hLB] at htB
    exact lt_irrefl (1 : ℝ) htB
  have hm2 : (0 : ℝ) < 1 - m2 := by linarith
  refine ⟨m2 + (1 - m2) * t, ⟨by nlinarith [t.2.1], by nlinarith⟩, ?_⟩
  have eA := N29_1.raw_tail_eq_part hLA s hsA
  have eB := N29_1.raw_tail_eq_part hLB t htB
  rw [ofRaw_piece_tail A s hsm, hAB] at eA
  rw [ofRaw_piece_tail B (p := m2 + (1 - m2) * t) t (by ring), ht] at eB
  rw [eA, eB]

/-! ## Lengths -/

/-- A length on the time of a curve. -/
structure Good (ν : Measure ℝ) : Prop where
  atom : ∀ a, ν {a} = 0
  pos : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)
  fin : ∀ b < 1, ν (Iic b) < ⊤
  total : ν univ = ⊤
  supp : ν (Ioo 0 1)ᶜ = 0

/-- The length up to the time `a`. -/
def len (ν : Measure ℝ) (a : ℝ) : ℝ := (ν (Icc 0 a)).toReal

namespace Good

variable {ν : Measure ℝ} (G : Good ν)
include G

lemma ne_top {a : ℝ} (ha : a < 1) : ν (Icc 0 a) ≠ ⊤ :=
  ((measure_mono Icc_subset_Iic_self).trans_lt (G.fin a ha)).ne

lemma mono {a b : ℝ} (h : a ≤ b) (hb : b < 1) : len ν a ≤ len ν b :=
  ENNReal.toReal_mono (G.ne_top hb) (measure_mono (Icc_subset_Icc_right h))

lemma split {m q : ℝ} (hm : 0 ≤ m) (hmq : m ≤ q) (hq : q < 1) :
    len ν q = len ν m + (ν (Icc m q)).toReal := by
  have hae : ν (Icc m q) = ν (Ioc m q) := by
    refine le_antisymm ?_ (measure_mono Ioc_subset_Icc_self)
    calc ν (Icc m q) = ν ({m} ∪ Ioc m q) := by rw [singleton_union, Ioc_insert_left hmq]
      _ ≤ ν {m} + ν (Ioc m q) := measure_union_le _ _
      _ = ν (Ioc m q) := by rw [G.atom, zero_add]
  have hu : ν (Icc 0 q) = ν (Icc 0 m) + ν (Ioc m q) := by
    rw [← Icc_union_Ioc_eq_Icc hm hmq, measure_union _ measurableSet_Ioc]
    exact Set.disjoint_left.2 fun x hx hx' => absurd hx'.1 (not_lt.2 hx.2)
  have h2 : ν (Ioc m q) ≠ ⊤ :=
    ((measure_mono (Ioc_subset_Iic_self)).trans_lt (G.fin q hq)).ne
  rw [hae]
  show (ν (Icc 0 q)).toReal = (ν (Icc 0 m)).toReal + _
  rw [hu, ENNReal.toReal_add (G.ne_top (hmq.trans_lt hq)) h2]

lemma strict {a b : ℝ} (ha : 0 ≤ a) (h : a < b) (hb : b < 1) : len ν a < len ν b := by
  have hp : 0 < ν (Icc a b) := (G.pos a b ha h hb.le).trans_le (measure_mono Ioo_subset_Icc_self)
  have hf : ν (Icc a b) ≠ ⊤ :=
    ((measure_mono (Icc_subset_Iic_self)).trans_lt (G.fin b hb)).ne
  rw [G.split ha h.le hb]
  exact lt_add_of_pos_right _ (ENNReal.toReal_pos hp.ne' hf)

lemma len_zero : len ν 0 = 0 := by rw [len, Icc_self, G.atom]; rfl

/-- Convergence of lengths is convergence of times. -/
lemma tendsto_time {a : ℕ → ℝ} (ha : ∀ n, a n < 1) {q : ℝ} (hq : q ∈ Ico (0 : ℝ) 1)
    (h0 : ∀ n, 0 ≤ a n) (h : Tendsto (fun n => len ν (a n)) atTop (𝓝 (len ν q))) : Tendsto a atTop (𝓝 q) := by
  rw [tendsto_order]
  refine ⟨fun l hl => ?_, fun u hu => ?_⟩
  · rcases lt_or_ge l 0 with hl0 | hl0
    · exact Eventually.of_forall fun n => hl0.trans_le (h0 n)
    · filter_upwards [h.eventually_const_lt (G.strict hl0 hl hq.2)] with n hn
      by_contra hc
      exact absurd (G.mono (not_lt.1 hc) (hl.trans hq.2)) (not_le.2 hn)
  · set b := min u ((q + 1) / 2) with hb
    have hqb : q < b := lt_min hu (by linarith [hq.2])
    have hb1 : b < 1 := (min_le_right _ _).trans_lt (by linarith [hq.2])
    filter_upwards [h.eventually_lt_const (G.strict hq.1 hqb hb1)] with n hn
    refine lt_of_lt_of_le ?_ (min_le_left u ((q + 1) / 2))
    by_contra hc
    exact absurd (G.mono (not_lt.1 hc) (ha n)) (not_le.2 hn)

/-- Every length is attained before time one. -/
lemma exists_len {l : ℝ} (hl : 0 ≤ l) : ∃ q ∈ Ico (0 : ℝ) 1, len ν q = l := by
  have htop : ν (⋃ n : ℕ, Icc (0 : ℝ) (1 - 1 / (n + 2))) = ⊤ := by
    have hsub : Ioo (0 : ℝ) 1 ⊆ ⋃ n : ℕ, Icc (0 : ℝ) (1 - 1 / (n + 2)) := by
      intro x hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - x by linarith [hx.2])
      refine mem_iUnion.2 ⟨n, hx.1.le, ?_⟩
      have : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞) = ν univ := G.total.symm
      _ ≤ ν (Ioo 0 1) + ν (Ioo (0 : ℝ) 1)ᶜ := by
        rw [← union_compl_self (Ioo (0 : ℝ) 1)]; exact measure_union_le _ _
      _ = ν (Ioo 0 1) := by rw [G.supp, add_zero]
      _ ≤ _ := measure_mono hsub
  have hmono : Monotone fun n : ℕ => Icc (0 : ℝ) (1 - 1 / (n + 2)) := by
    intro m n hmn
    refine Icc_subset_Icc_right ?_
    have : (1 : ℝ) / (n + 2) ≤ 1 / (m + 2) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 2)
    linarith
  rw [hmono.measure_iUnion] at htop
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (htop ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal l < _)
  set b : ℝ := 1 - 1 / (n + 2) with hb
  have hb1 : b < 1 := by
    have : (0 : ℝ) < 1 / (n + 2) := by positivity
    linarith
  have hb0 : 0 ≤ b := by
    have : (1 : ℝ) / (n + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hlb : l < len ν b := by
    have := ENNReal.toReal_strict_mono (G.ne_top hb1) hn
    rwa [ENNReal.toReal_ofReal hl] at this
  set μ := ν.restrict (Iic b) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact G.fin b hb1⟩
  have : NullSingletonClass μ := ⟨fun x => le_antisymm ((Measure.restrict_apply_le _ _).trans (G.atom x).le) zero_le⟩
  have hF : Continuous fun a => ∫ _ in (0 : ℝ)..a, (1 : ℝ) ∂μ :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_const) 0
  have hFlen : ∀ a ∈ Icc (0 : ℝ) b, (∫ _ in (0 : ℝ)..a, (1 : ℝ) ∂μ) = len ν a := by
    intro a ha
    rw [intervalIntegral.integral_of_le ha.1, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hμ,
      Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (show Ioc (0 : ℝ) a ⊆ Iic b from fun x hx => le_trans hx.2 ha.2)]
    have := G.split (m := 0) (q := a) le_rfl ha.1 (ha.2.trans_lt hb1)
    rw [G.len_zero, zero_add] at this
    rw [this]
    congr 1
    refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
    calc ν (Icc 0 a) = ν ({0} ∪ Ioc 0 a) := by rw [singleton_union, Ioc_insert_left ha.1]
      _ ≤ ν {0} + ν (Ioc 0 a) := measure_union_le _ _
      _ = ν (Ioc 0 a) := by rw [G.atom, zero_add]
  have hIVT := intermediate_value_Icc hb0 hF.continuousOn
  rw [hFlen 0 (left_mem_Icc.2 hb0), hFlen b (right_mem_Icc.2 hb0), G.len_zero] at hIVT
  obtain ⟨q, hq, hql⟩ := hIVT ⟨hl, hlb.le⟩
  exact ⟨q, ⟨hq.1, hq.2.trans_lt hb1⟩, (hFlen q hq).symm.trans hql⟩

end Good

end MoT.Pf.S20_N5
