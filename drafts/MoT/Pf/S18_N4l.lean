import MoT.Pf.S18_N4c
import MoT.Anc3Test
import QuantumZipper.Proofs.LQG.LocalRule

/-!
# 18.N18.4, `slit_chart_length`: the length of a shore chart is the length of the cut

One field, one curve and one cut of the plane along the curve. If the two shores match as in Lemma 16.1, every shore chart of the curve
lies on one piece of the cut up to a conformal map of the half-plane (`ChartOnPiece`), and the field satisfies the edge rule in the shore
charts, then the length of the left shore is read in every shore chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint MoT.Sfc MoT.Anc

/-! ### The clock -/

/-- A clock orders times as their lengths. -/
theorem clock_le {μ : Measure ℝ} (h : LengthClock μ) {a b : ℝ} (ha : 0 ≤ a) (ha1 : a < 1) (hle : μ (Iic b) ≤ μ (Iic a)) :
    b ≤ a := by
  by_contra hab
  push Not at hab
  have hm : a < min b 1 := lt_min hab ha1
  obtain ⟨t₁, h1, h1'⟩ := exists_between hm
  obtain ⟨t₂, h2, h2'⟩ := exists_between h1'
  have ht1 : t₁ ∈ Ioo (0 : ℝ) 1 := ⟨ha.trans_lt h1, h1'.trans_le (min_le_right _ _)⟩
  have ht2 : t₂ ∈ Ioo (0 : ℝ) 1 := ⟨ht1.1.trans h2, h2'.trans_le (min_le_right _ _)⟩
  refine absurd (h.mono ht1 ht2 h2) (not_lt.2 (ENNReal.toReal_mono (h.finite t₁ ht1).ne ?_))
  exact (measure_mono (Iic_subset_Iic.2 (h2'.le.trans (min_le_left _ _)))).trans
    (hle.trans (measure_mono (Iic_subset_Iic.2 h1.le)))

/-! ### The pieces of a slit cut -/

variable {γ : ℝ} {h : PlaneField} {A : Curve} {d : CutData}

theorem piece_of_slit (hd : IsSlitCut γ (h, fun _ => A) d) {m : ℕ} (hm : (d.out m).isSome) :
    IsPiece planeRegion (fun _ => A) (d.piece m) ∧
      fieldAt d.out m = chg γ hWin (localCoord (d.piece m).F) h := by
  obtain ⟨⟨l', g⟩, he⟩ := Option.isSome_iff_exists.1 hm
  obtain ⟨l, f, c, hr, hp, hg⟩ := hd.1 m l' g he
  unfold RawChain.single at hr
  split_ifs at hr
  simp only [Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨-, rfl, rfl⟩ := hr
  refine ⟨hp, ?_⟩
  simp [fieldAt, he, hg]

/-- The wall `s` of a piece, as a shore chart from the opposite side. -/
theorem wall_chart (hA : A.finish = pole) {p : Piece} (hp : IsPiece planeRegion (fun _ => A) p) (s : Side) :
    ∃ v : ℝ → ℝ, ShoreChart A s.opp p.F s.ray v ∧ (∀ y ∈ s.ray, v y = p.u s (s.sign * y)) ∧
      0 ≤ p.a s ∧ p.a s < p.b s ∧ p.b s ≤ 1 := by
  obtain ⟨hcomp, hs⟩ := hp
  obtain ⟨⟨hE, -, -⟩, ha, hab, hb, hc, hm, him, hv⟩ := hs s
  have htr : planeRegion \ (A.trace ∪ A.trace) = A.traceᶜ := by
    have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [← hA]; rfl⟩
    ext x
    rw [union_self]
    refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 (show x ≠ pole from fun e => h (e ▸ hpole))
    exact ⟨z, mem_univ _, rfl⟩
  rw [htr] at hcomp
  have hpos : ∀ y ∈ s.ray, s.sign * y ∈ Ioi (0 : ℝ) := fun y hy => hy
  have hmaps : ∀ y ∈ s.ray, p.u s (s.sign * y) ∈ Ioo (0 : ℝ) 1 := fun y hy =>
    Ioo_subset_Ioo ha hb (him ▸ mem_image_of_mem _ (hpos y hy))
  have hmul : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by cases s <;> simp [Side.sign]
  refine ⟨fun y => p.u s (s.sign * y), ⟨⟨p.U, hcomp, hE⟩, ?_, ?_, ?_, ?_, hmaps, ?_⟩, fun _ _ => rfl, ha, hab, hb⟩
  · exact isOpen_lt continuous_const (continuous_const.mul continuous_id)
  · cases s
    · have e : Side.left.ray = Iio 0 := by
        ext x; simp [Side.ray, Side.sign]
      rw [e]; exact ordConnected_Iio
    · have e : Side.right.ray = Ioi 0 := by
        ext x; simp [Side.ray, Side.sign]
      rw [e]; exact ordConnected_Ioi
  · exact hc.comp (continuous_const.mul continuous_id).continuousOn hpos
  · cases s
    · show StrictAntiOn (fun y => p.u .left (Side.left.sign * y)) Side.left.ray
      exact fun x hx y hy hxy => hm (hpos y hy) (hpos x hx) (by simp [Side.sign]; linarith)
    · show StrictMonoOn (fun y => p.u .right (Side.right.sign * y)) Side.right.ray
      exact fun x hx y hy hxy => hm (hpos x hx) (hpos y hy) (by simpa [Side.sign] using hxy)
  · intro y hy
    have := hv _ (hpos y hy)
    rwa [hmul] at this

/-! ### Every shore chart lies on a piece -/

/-- Every shore chart of the curve is a chart of a piece of the cut after a conformal map `M` of the half-plane, with boundary values
`g` on the arc of the chart, in one ray; and the times of the chart are those of the wall of the piece. -/
def ChartOnPiece (A : Curve) (d : CutData) : Prop :=
  ∀ (i : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart A i F J u →
    ∃ (m : ℕ) (M : ℂ → ℂ) (g : ℝ → ℝ), (d.out m).isSome ∧ Conf M hWin hWin ∧
      EqOn (localCoord F) (localCoord (d.piece m).F ∘ M) (points hWin) ∧
      (∀ x ∈ J, g x ∈ i.opp.ray ∧ Tendsto M (𝓝[points hWin] (x : ℂ)) (𝓝 (g x : ℂ))) ∧
      ∀ x ∈ J, u x = (d.piece m).u i.opp (i.opp.sign * g x)

/-! ### The walls of different pieces run disjoint times -/

/-- Distinct listed pieces have distinct labels. -/
def NoTie (r : RawChain HField) : Prop := ∀ n m, (r n).isSome → (r m).isSome → lab r n = lab r m → n = m

theorem walls_disjoint (hA : A.finish = pole) (hd : IsSlitCut γ (h, fun _ => A) d) (hm : SlitMatches γ A d) (ht : NoTie d.out)
    {n m : ℕ} (hn : (d.out n).isSome) (hm' : (d.out m).isSome) (hnm : n ≠ m) (s : Side) :
    Disjoint (Ioo ((d.piece n).a s) ((d.piece n).b s)) (Ioo ((d.piece m).a s) ((d.piece m).b s)) := by
  have key : ∀ n m, (d.out n).isSome → (d.out m).isSome → lab d.out n < lab d.out m →
      (d.piece n).b s ≤ (d.piece m).a s := by
    intro n m hn hm' hlt
    obtain ⟨-, -, -, ha, hab, hb⟩ := wall_chart hA (piece_of_slit hd hm').1 s
    refine clock_le (hm.clock s) ha (hab.trans_le hb) ?_
    rw [(hm.pinch n s hn).2, (hm.pinch m s hm').1]
    unfold prefixLen
    set f : ℕ → ℝ≥0∞ := fun j =>
      if (d.out j).isSome ∧ lab d.out j < lab d.out n then bankTotal γ (fieldAt d.out j) s else 0 with hf
    have e : (∑' j, f j) + bankTotal γ (fieldAt d.out n) s =
        ∑' j, (f j + if j = n then bankTotal γ (fieldAt d.out n) s else 0) := by
      rw [ENNReal.tsum_add, tsum_ite_eq]
    rw [e]
    refine ENNReal.tsum_le_tsum fun j => ?_
    by_cases hj : j = n
    · subst hj
      simp [hf, hn, hlt]
    · simp only [hf, ite_eq_right hj, add_zero]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd ⟨h1.1, h1.2.trans hlt⟩ h2
      · exact zero_le
      · exact le_rfl
  refine Set.disjoint_left.2 fun t h1 h2 => ?_
  rcases lt_trichotomy (lab d.out n) (lab d.out m) with hlt | heq | hlt
  · exact lt_irrefl t ((h1.2.trans_le (key n m hn hm' hlt)).trans h2.1)
  · exact hnm (ht n m hn hm' heq)
  · exact lt_irrefl t ((h2.2.trans_le (key m n hm' hn hlt)).trans h1.1)

/-- The same for any cut, if one cut of the same curve has distinct labels and carries every shore chart. -/
theorem walls_disjoint_of (hA : A.finish = pole) {d' : CutData} (hd : IsSlitCut γ (h, fun _ => A) d)
    (hd' : IsSlitCut γ (h, fun _ => A) d') (hm : SlitMatches γ A d') (ht : NoTie d'.out) (hG : ChartOnPiece A d')
    {n m : ℕ} (hn : (d.out n).isSome) (hm' : (d.out m).isSome) (hnm : n ≠ m) (s : Side) :
    Disjoint (Ioo ((d.piece n).a s) ((d.piece n).b s)) (Ioo ((d.piece m).a s) ((d.piece m).b s)) := by
  have key : ∀ k, (d.out k).isSome → ∃ k', (d'.out k').isSome ∧ (d'.piece k').U = (d.piece k).U ∧
      Ioo ((d.piece k).a s) ((d.piece k).b s) ⊆ Ioo ((d'.piece k').a s) ((d'.piece k').b s) := by
    intro k hk
    have hp := (piece_of_slit hd hk).1
    obtain ⟨v, hv, hvu, -⟩ := wall_chart hA hp s
    obtain ⟨k', M, g, hk', hM, heq, hg, hu⟩ := hG _ _ _ _ hv
    have hopp : s.opp.opp = s := by cases s <;> rfl
    rw [hopp] at hg hu
    have hp' := (piece_of_slit hd' hk').1
    obtain ⟨v', hv', -⟩ := wall_chart hA hp' s
    refine ⟨k', hk', ?_, ?_⟩
    · -- the two components meet
      obtain ⟨U, hU, ⟨⟨-, -, hbij, -⟩, -⟩⟩ := hv.comp
      have hI : (Complex.I : ℂ) ∈ points hWin := by
        show 0 < Complex.I.im
        simp
      have hF := (conf_chart hA hv).2
      have hF' := (conf_chart hA hv').2
      have e1 : (d.piece k).F (pt Complex.I) = (d'.piece k').F (pt (M Complex.I)) := by
        obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (hF _ hI)
        obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hF' _ (hM.maps hI))
        have := heq hI
        unfold localCoord at this
        simp only [Function.comp_apply, ← hx, ← hy] at this
        rw [← hx, ← hy]
        exact congrArg _ this
      have hhalf : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
      have h1 : (d.piece k).F (pt Complex.I) ∈ (d.piece k).U := by
        obtain ⟨⟨hE, -⟩, -⟩ := hp.2 s
        exact hE.1.2.2.1.mapsTo (hhalf _ hI)
      have h2 : (d.piece k).F (pt Complex.I) ∈ (d'.piece k').U := by
        obtain ⟨⟨hE, -⟩, -⟩ := hp'.2 s
        rw [e1]
        exact hE.1.2.2.1.mapsTo (hhalf _ (hM.maps hI))
      obtain ⟨z, -, hz⟩ := hp.1
      obtain ⟨z', -, hz'⟩ := hp'.1
      rw [hz] at h1 ⊢
      rw [hz'] at h2 ⊢
      exact (connectedComponentIn_eq h2).trans (connectedComponentIn_eq h1).symm
    · obtain ⟨⟨-, -⟩, -, -, -, -, -, him, -⟩ := hp.2 s
      obtain ⟨⟨-, -⟩, -, -, -, -, -, him', -⟩ := hp'.2 s
      rw [← him, ← him']
      rintro t ⟨x, hx, rfl⟩
      have hmul : s.sign * (s.sign * x) = x := by cases s <;> simp [Side.sign]
      have hxs : s.sign * x ∈ s.ray := show 0 < s.sign * (s.sign * x) by rw [hmul]; exact hx
      refine ⟨s.sign * g (s.sign * x), (hg _ hxs).1, ?_⟩
      rw [← hu _ hxs, hvu _ hxs, hmul]
  obtain ⟨n', hn', hUn, hsn⟩ := key n hn
  obtain ⟨m'', hm'', hUm, hsm⟩ := key m hm'
  have hidx : ∀ k, (d.out k).isSome → d.idx k = 0 := by
    intro k hk
    obtain ⟨⟨l', g⟩, he⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨l, f, c, hr, -⟩ := hd.1 k l' g he
    unfold RawChain.single at hr
    split_ifs at hr with h0
    exact h0
  have hne : n' ≠ m'' := fun e =>
    hnm (hd.2.1 n m hn hm' (by rw [hidx n hn, hidx m hm']) (by rw [← hUn, ← hUm, e]))
  exact (walls_disjoint hA hd' hm ht hn' hm'' hne s).mono hsn hsm

/-! ### The length in a chart -/

/-- A piece of a matched cut has a boundary length which does not vanish: the limit exists on both rays at once. -/
theorem qLen_ne_zero (hA : A.finish = pole) (hd : IsSlitCut γ (h, fun _ => A) d) (hm : SlitMatches γ A d) {m : ℕ}
    (hm' : (d.out m).isSome) : qLen γ (fieldAt d.out m) ≠ 0 := by
  intro h0
  obtain ⟨-, -, -, ha, hab, hb⟩ := wall_chart hA (piece_of_slit hd hm').1 .left
  have hz : bankTotal γ (fieldAt d.out m) .left = 0 := by
    rw [bankTotal_eq, h0]; rfl
  refine hab.not_ge (clock_le (hm.clock .left) ha (hab.trans_le hb) ?_)
  rw [(hm.pinch m .left hm').2, (hm.pinch m .left hm').1, hz, add_zero]

/-- **The length of the cut in every shore chart.** -/
theorem chartLength_of_pieces (hA : A.finish = pole) (hd : IsSlitCut γ (h, fun _ => A) d) (hm : SlitMatches γ A d)
    (he : ∀ (j : Side) (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), ShoreChart A j F J u →
      EdgeRule γ hWin J (chg γ hWin (localCoord F) h))
    (hG : ChartOnPiece A d)
    (hdis : ∀ n m, (d.out n).isSome → (d.out m).isSome → n ≠ m → ∀ s : Side,
      Disjoint (Ioo ((d.piece n).a s) ((d.piece n).b s)) (Ioo ((d.piece m).a s) ((d.piece m).b s))) :
    ChartLength γ h A (shoreLen γ d .left) := by
  intro i F J u hF
  obtain ⟨m, M, g, hm', hM, heq, hg, hu⟩ := hG i F J u hF
  set s := i.opp with hs
  set p := d.piece m with hpdef
  have hp := (piece_of_slit hd hm').1
  set k := fieldAt d.out m with hk
  have hkF : k = chg γ hWin (localCoord p.F) h := (piece_of_slit hd hm').2
  obtain ⟨v, hv, -⟩ := wall_chart hA hp s
  -- the rule of the length in the chart of the piece
  have hE := he _ _ _ _ hv
  rw [← hkF] at hE
  have hsray : IsOpen s.ray := hv.isOpen
  have hfl : ∀ I : Set ℝ, IsOpen I → FlatEdge hWin I := by
    refine fun I hI => ⟨hI, fun x _ => ⟨1, one_pos, ?_⟩⟩
    rw [inter_comm]
    rfl
  have h0 : k + regular hWin (fun _ => (0 : ℝ)) = k := by rw [regular_zero, add_zero]
  -- the length of the piece on the ray
  have hlim : QuantumZipper.IsVagueLimitOnR s.ray (lenSeq γ k) (edgeLen γ s.ray k) := by
    have := (EdgeRule.len (hfl _ hsray) hE).1
    rwa [edgeSeq_half] at this
  have hlen : (qLen γ k).restrict s.ray = edgeLen γ s.ray k := by
    have hex : ∃ ν, QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ k) ν := by
      by_contra hc
      exact qLen_ne_zero hA hd hm hm' (show qLen γ (fieldAt d.out m) = 0 by rw [← hk]; exact dite_eq_right hc)
    have hq : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ k) (qLen γ k) := by
      unfold qLen qLenOn
      rw [dite_eq_left hex]
      exact hex.choose_spec
    have hsub : s.ray ⊆ {0}ᶜ := by
      rintro x hx rfl
      have : (0 : ℝ) < s.sign * 0 := hx
      simp at this
    refine QuantumZipper.LocalRule.isVagueLimitOnR_unique hsray ⟨?_, fun K hK hKs => ?_, fun f hf hfc hfs => ?_⟩ hlim
    · rw [Measure.restrict_apply hsray.measurableSet.compl, compl_inter_self, measure_empty]
    · exact lt_of_le_of_lt (Measure.restrict_le_self K) (hq.2.1 K hK (hKs.trans hsub))
    · rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        image_eq_zero_of_notMem_tsupport fun h' => ht (hfs h')]
      exact hq.2.2 f hf hfc (hfs.trans hsub)
  -- the change of chart
  have hcG := (conf_chart hA hv).1
  have hcF := (conf_chart hA hF).1
  have hchg : chg γ hWin (localCoord F) h = chg γ hWin M k := by
    rw [hkF, chg_comp γ hcG hM h]
    unfold chg
    refine Lib.N21_2Fin.pullAdd_congr_window h (fun z hz => heq hz) fun z hz => ?_
    have : deriv (localCoord F) z = deriv (localCoord p.F ∘ M) z :=
      Filter.EventuallyEq.deriv_eq (heq.eventuallyEq_of_mem (hWin.isOpen.mem_nhds hz))
    simp only [corr, this]
    rfl
  have hrule : ∀ B ⊆ J, MeasurableSet B →
      qLenOn γ J (chg γ hWin (localCoord F) h) B = qLen γ k (g '' B) := by
    intro B hB hBm
    have hec : EdgeChart M hWin hWin J s.ray g := ⟨hM, hfl _ hF.isOpen, hg⟩
    have := (hE (fun _ => (0 : ℝ)) continuousOn_const hWin M J g hec).2.2 B hB hBm
    rw [h0] at this
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one] at this
    rw [hchg, ← edgeLen_half, this, ← hlen, Measure.restrict_eq_self]
    rintro y ⟨x, hx, rfl⟩
    exact (hg x (hB hx)).1
  -- the two sides
  obtain ⟨⟨-, -⟩, -, -, -, hpc, hpm, him, -⟩ := hp.2 s
  set w : ℝ → ℝ := (Ioi (0 : ℝ)).piecewise (p.u s) 0 with hw
  have hwm : Measurable w := hpc.measurable_piecewise continuousOn_const measurableSet_Ioi
  set w' : ℝ → ℝ := J.piecewise u 0 with hw'
  have hJm : MeasurableSet J := hF.isOpen.measurableSet
  have hw'm : Measurable w' := hF.cont.measurable_piecewise continuousOn_const hJm
  have hinj : InjOn u J := hF.injOn
  have hIm : MeasurableSet (u '' J) := hJm.image_of_continuousOn_injOn hF.cont hinj
  have hIsub : u '' J ⊆ Ioo (p.a s) (p.b s) := by
    rintro t ⟨x, hx, rfl⟩
    rw [← him, hu x hx]
    exact mem_image_of_mem _ (hg x hx).1
  have hterm : ∀ n, (d.out n).isSome → ∀ S : Set ℝ, MeasurableSet S →
      ((bankLen γ (fieldAt d.out n) s).map ((d.piece n).u s)) S =
        bankLen γ (fieldAt d.out n) s (Ioi 0 ∩ (d.piece n).u s ⁻¹' S) ∧
      ((bankLen γ (fieldAt d.out n) s).map ((d.piece n).u s)) (Ioo ((d.piece n).a s) ((d.piece n).b s))ᶜ = 0 := by
    intro n hn S hS
    obtain ⟨⟨-, -⟩, -, -, -, hc, -, himn, -⟩ := (piece_of_slit hd hn).1.2 s
    set β := bankLen γ (fieldAt d.out n) s with hβ
    have hβr : β.restrict (Ioi 0) = β := by
      rw [hβ]
      unfold bankLen
      rw [Measure.restrict_restrict measurableSet_Ioi, inter_self]
    have hu' : AEMeasurable ((d.piece n).u s) β := hβr ▸ hc.aemeasurable measurableSet_Ioi
    have hpos : ∀ᵐ x ∂β, x ∈ Ioi (0 : ℝ) := hβr ▸ ae_restrict_mem measurableSet_Ioi
    have h1 : ∀ T : Set ℝ, MeasurableSet T → β.map ((d.piece n).u s) T = β (Ioi 0 ∩ (d.piece n).u s ⁻¹' T) := by
      intro T hT
      rw [Measure.map_apply_of_aemeasurable hu' hT]
      refine measure_congr ?_
      filter_upwards [hpos] with x hx
      show (x ∈ (d.piece n).u s ⁻¹' T) = (x ∈ Ioi 0 ∩ (d.piece n).u s ⁻¹' T)
      exact propext ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    refine ⟨h1 S hS, ?_⟩
    rw [h1 _ measurableSet_Ioo.compl]
    have : Ioi 0 ∩ (d.piece n).u s ⁻¹' (Ioo ((d.piece n).a s) ((d.piece n).b s))ᶜ = ∅ :=
      eq_empty_iff_forall_notMem.2 fun x hx => hx.2 (himn ▸ mem_image_of_mem _ hx.1)
    rw [this, measure_empty]
  refine Measure.ext fun T hT => ?_
  have hR : ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J).map u T =
      qLen γ k (g '' (J ∩ u ⁻¹' T)) := by
    have hae : u =ᵐ[(qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J] w' := by
      filter_upwards [ae_restrict_mem hJm] with x hx
      exact (piecewise_eq_of_mem _ _ _ hx).symm
    have e : w' ⁻¹' T ∩ J = J ∩ u ⁻¹' T := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        rw [mem_preimage, hw', piecewise_eq_of_mem _ _ _ h2] at h1
        exact ⟨h2, h1⟩
      · rintro ⟨h1, h2⟩
        refine ⟨?_, h1⟩
        rw [mem_preimage, hw', piecewise_eq_of_mem _ _ _ h1]
        exact h2
    rw [Measure.map_congr hae, Measure.map_apply hw'm hT, Measure.restrict_apply (hw'm hT), e]
    refine hrule _ inter_subset_left (e ▸ (hw'm hT).inter hJm)
  have hTI : MeasurableSet (T ∩ u '' J) := hT.inter hIm
  have hL : (shoreLen γ d .left).restrict (u '' J) T = bankLen γ k s (Ioi 0 ∩ p.u s ⁻¹' (T ∩ u '' J)) := by
    have hshore : shoreLen γ d .left = shoreLen γ d s := by
      cases s
      · rfl
      · exact hm.shores
    rw [Measure.restrict_apply hT, hshore]
    unfold shoreLen
    rw [Measure.sum_apply _ hTI, tsum_eq_single m]
    · rw [ite_eq_left hm', ← hk, ← hpdef]
      exact (hterm m hm' _ hTI).1
    · intro n hn
      split_ifs with hn'
      swap
      · rfl
      have hsub : T ∩ u '' J ⊆ (Ioo ((d.piece n).a s) ((d.piece n).b s))ᶜ := fun t ht h1 =>
        Set.disjoint_left.1 (hdis n m hn' hm' hn s) h1 (hIsub ht.2)
      exact measure_mono_null hsub (hterm n hn' _ hTI).2
  rw [hL, hR]
  have hmul : ∀ y : ℝ, s.sign * (s.sign * y) = y := fun y => by cases s <;> simp [Side.sign]
  have e : g '' (J ∩ u ⁻¹' T) = (fun x => s.sign * x) ⁻¹' (Ioi 0 ∩ p.u s ⁻¹' (T ∩ u '' J)) := by
    ext z
    constructor
    · rintro ⟨x, ⟨hx, hxT⟩, rfl⟩
      refine ⟨(hg x hx).1, ?_⟩
      show p.u s (s.sign * g x) ∈ T ∩ u '' J
      rw [← hu x hx]
      exact ⟨hxT, mem_image_of_mem _ hx⟩
    · rintro ⟨hz, hzT, x, hx, hxz⟩
      have h1 : p.u s (s.sign * g x) = p.u s (s.sign * z) := by rw [← hu x hx, hxz]
      have h2 : s.sign * g x = s.sign * z := hpm.injOn (hg x hx).1 hz h1
      have h3 : g x = z := by rw [← hmul (g x), h2, hmul]
      exact ⟨x, ⟨hx, show u x ∈ T from hxz ▸ hzT⟩, h3⟩
  have hsm : Measurable fun x : ℝ => s.sign * x := measurable_const_mul _
  have hSm : MeasurableSet (Ioi (0 : ℝ) ∩ p.u s ⁻¹' (T ∩ u '' J)) := by
    have : Ioi (0 : ℝ) ∩ p.u s ⁻¹' (T ∩ u '' J) = Ioi 0 ∩ w ⁻¹' (T ∩ u '' J) := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [mem_preimage, hw, piecewise_eq_of_mem _ _ _ h1]
        exact h2
      · rintro ⟨h1, h2⟩
        rw [mem_preimage, hw, piecewise_eq_of_mem _ _ _ h1] at h2
        exact ⟨h1, h2⟩
    rw [this]
    exact measurableSet_Ioi.inter (hwm hTI)
  unfold bankLen
  rw [Measure.restrict_apply hSm, inter_eq_left.2 inter_subset_left, Measure.map_apply hsm hSm, e]

end MoT.Pf.S18_N4
