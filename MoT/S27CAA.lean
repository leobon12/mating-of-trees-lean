import MoT.Sk27Def
import MoT.S22C1B

/-!
# 27.C1, part A: one sample; the curve in the closed chain is continuous, proper and onto; its fibres

`Sit`: one sample of the future half at the time zero with a list `r`, the timed curves `β n` of its beads (`Sk25.BeadPath`) and the curve `b` in the
closed chain with these coordinates. Everything here is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27CA

open MoT.For MoT.Lev MoT.Sfc MoT.Sk27 MoT.S22C1
open IGBlueprint.Lib (N3_2.exchange_exchange)

/-- One sample of the future half at zero, its beads with their timed curves, and the curve `b` in the closed chain. -/
structure Sit (γ : ℝ) (h : PlaneField) (η : Contour) (Z : ℝ → ℝ × ℝ) (r : RawChain (Dec hWin 1)) (V : ℕ → Region) (F : ℕ → SphereMap)
    (o e : ℕ → ℝ≥0) (β : ℕ → ℝ → Sph) (b : ℝ≥0 → Pos) : Prop where
  thin : 2 < γ ^ 2
  half : Half γ h η Z 0 .right r V (fun n => F n ∘ exchange) (fun n => exchange ∘ β n)
  path : ∀ n l p, r n = some (l, p) → Sk25.BeadPath γ h η 0 (V n) p (F n) (o n) (e n) (β n)
  base : ∀ u, (b u).1 = 0 ∧ (b u).2.2 = fun _ _ => pole
  none : ∀ n, n ∉ occ r → ∀ u, (b u).2.1 n = pt 0
  coord : ∀ n ∈ occ r, ∀ u : ℝ≥0, (b u).2.1 n = exchange (β n u)

theorem forget_halfChain (r : RawChain (Dec hWin 1)) : forget (halfChain r) = forget r := by
  funext n
  simp only [forget, halfChain, outwards, Sk25.chorded, RawChain.map, Option.map_map]
  rfl

theorem pt_zero_ne_pole : pt 0 ≠ pole := OnePoint.coe_ne_infty _

theorem pos_ext {x y : Pos} (h1 : x.1 = y.1) (h2 : ∀ n, x.2.1 n = y.2.1 n) (h3 : x.2.2 = y.2.2) : x = y :=
  Prod.ext h1 (Prod.ext (funext h2) h3)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {Z : ℝ → ℝ × ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph} {b : ℝ≥0 → Pos}

namespace Sit

variable (S : Sit γ h η Z r V F o e β b)
include S

theorem bead {n : ℕ} (hn : n ∈ occ r) : ∃ p, Sk25.BeadPath γ h η 0 (V n) p (F n) (o n) (e n) (β n) := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  exact ⟨p, S.path n l p hp⟩

theorem lt {n : ℕ} (hn : n ∈ occ r) : o n < e n := by
  obtain ⟨p, H⟩ := S.bead hn
  exact H.lt

theorem times {n : ℕ} (hn : n ∈ occ r) : SkB.beadTimes η 0 .right (V n) = Icc (o n : ℝ) (e n) := by
  obtain ⟨p, H⟩ := S.bead hn
  exact H.times

theorem op_eq {n : ℕ} (hn : n ∈ occ r) : op η 0 .right V n = o n := by
  rw [op, S.times hn, csInf_Icc (NNReal.coe_le_coe.2 (S.lt hn).le)]

theorem cl_eq {n : ℕ} (hn : n ∈ occ r) : cl η 0 .right V n = e n := by
  rw [cl, S.times hn, csSup_Icc (NNReal.coe_le_coe.2 (S.lt hn).le)]

theorem ivl : Ivl (occ r) (op η 0 .right V) (cl η 0 .right V) := read_ivl S.half.read S.thin

theorem order {n m : ℕ} (hn : n ∈ occ r) (hm : m ∈ occ r) : lab (forget r) n < lab (forget r) m ↔ e n < o m := by
  rw [lab_forget, lab_forget, read_order S.half.read S.thin hn hm, S.cl_eq hn, S.op_eq hm, NNReal.coe_lt_coe]

theorem disj {n m : ℕ} (hn : n ∈ occ r) (hm : m ∈ occ r) (hnm : n ≠ m) : e n < o m ∨ e m < o n := by
  have := S.ivl.disj n hn m hm hnm
  rwa [S.cl_eq hn, S.op_eq hm, S.cl_eq hm, S.op_eq hn, NNReal.coe_lt_coe, NNReal.coe_lt_coe] at this

theorem beyond (u : ℝ≥0) : ∃ n ∈ occ r, u ≤ o n := by
  obtain ⟨n, hn, h1⟩ := S.ivl.beyond u.2
  exact ⟨n, hn, by rwa [S.op_eq hn, ← NNReal.coe_le_coe] at *⟩

/-- A time in no closed interval, or in none of the open ones. -/
theorem mem_res {u : ℝ≥0} : (u : ℝ) ∈ Res (occ r) (op η 0 .right V) (cl η 0 .right V) ↔ ∀ n ∈ occ r, u ≤ o n ∨ e n ≤ u := by
  constructor
  · intro hu n hn
    have := hu.2 n hn
    rw [S.op_eq hn, S.cl_eq hn] at this
    by_contra hc
    push Not at hc
    exact this ⟨NNReal.coe_lt_coe.2 hc.1, NNReal.coe_lt_coe.2 hc.2⟩
  · refine fun hu => ⟨u.2, fun n hn h1 => ?_⟩
    rw [S.op_eq hn, S.cl_eq hn] at h1
    rcases hu n hn with h2 | h2
    · exact absurd (NNReal.coe_lt_coe.1 h1.1) (not_lt.2 h2)
    · exact absurd (NNReal.coe_lt_coe.1 h1.2) (not_lt.2 h2)

theorem before {n : ℕ} (hn : n ∈ occ r) {u : ℝ≥0} (hu : u ≤ o n) : (b u).2.1 n = pt 0 := by
  obtain ⟨p, H⟩ := S.bead hn
  rw [S.coord n hn, H.before u (NNReal.coe_le_coe.2 hu), IGBlueprint.Lib.N6_3.exchange_pole]

theorem after {n : ℕ} (hn : n ∈ occ r) {u : ℝ≥0} (hu : e n ≤ u) : (b u).2.1 n = pole := by
  obtain ⟨p, H⟩ := S.bead hn
  rw [S.coord n hn, H.after u (NNReal.coe_le_coe.2 hu), IGBlueprint.Lib.N17_2Ends.exchange_pt_zero]

/-- The closing point of a bead is reached at its end. -/
theorem pole_iff {n : ℕ} (hn : n ∈ occ r) (u : ℝ≥0) : (b u).2.1 n = pole ↔ e n ≤ u := by
  refine ⟨fun h1 => ?_, S.after hn⟩
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt u (o n) with h2 | h2
  · exact pt_zero_ne_pole ((S.before hn h2).symm.trans h1)
  · have hu : (u : ℝ) ∈ SkB.beadTimes η 0 .right (V n) := by
      rw [S.times hn]; exact ⟨NNReal.coe_le_coe.2 h2.le, NNReal.coe_le_coe.2 hc.le⟩
    have h3 := (S.half.read.closing n hn u hu).1 ((S.coord n hn u).symm.trans h1)
    rw [S.times hn] at h3
    exact absurd (NNReal.coe_le_coe.1 (h3.2 ⟨NNReal.coe_le_coe.2 (S.lt hn).le, le_rfl⟩)) (not_le.2 hc)

/-- The opening point of a bead is left at its beginning. -/
theorem zero_iff {n : ℕ} (hn : n ∈ occ r) (u : ℝ≥0) : (b u).2.1 n = pt 0 ↔ u ≤ o n := by
  refine ⟨fun h1 => ?_, S.before hn⟩
  by_contra hc
  rw [not_le] at hc
  rcases le_or_gt (e n) u with h2 | h2
  · exact pt_zero_ne_pole (h1.symm.trans (S.after hn h2))
  · have hu : (u : ℝ) ∈ SkB.beadTimes η 0 .right (V n) := by
      rw [S.times hn]; exact ⟨NNReal.coe_le_coe.2 hc.le, NNReal.coe_le_coe.2 h2.le⟩
    have h3 := (S.half.read.opening n hn u hu).1 ((S.coord n hn u).symm.trans h1)
    rw [S.times hn] at h3
    exact absurd (NNReal.coe_le_coe.1 (h3.2 ⟨le_rfl, NNReal.coe_le_coe.2 (S.lt hn).le⟩)) (not_le.2 hc)

/-- During the closed interval of a bead the curve is in this closed bead. -/
theorem bead_eq {n : ℕ} (hn : n ∈ occ r) {u : ℝ≥0} (h1 : o n ≤ u) (h2 : u ≤ e n) :
    b u = beadPt (forget r) n (exchange (β n u)) := by
  refine pos_ext (S.base u).1 (fun m => ?_) (S.base u).2
  show _ = if m = n then exchange (β n u) else if (forget r m).isSome ∧ lab (forget r) m < lab (forget r) n then pole else pt 0
  by_cases hmn : m = n
  · subst hmn; rw [ite_eq_left rfl, S.coord m hn]
  rw [ite_eq_right hmn]
  by_cases hm : m ∈ occ r
  · by_cases hl : lab (forget r) m < lab (forget r) n
    · rw [ite_eq_left ⟨(occ_forget m).2 hm, hl⟩]
      exact S.after hm (((S.order hm hn).1 hl).le.trans h1)
    · rw [ite_eq_right fun h => hl h.2]
      rcases S.disj hm hn hmn with h3 | h3
      · exact absurd ((S.order hm hn).2 h3) hl
      · exact S.before hm (h2.trans h3.le)
  · rw [ite_eq_right fun h => hm ((occ_forget m).1 h.1), S.none m hm]

/-- A time which separates the beads of `A` from the others is at the point of the chain behind `A`. -/
theorem cut_eq {A : Set ℕ} {u : ℝ≥0} (h1 : ∀ n ∈ occ r, n ∈ A → e n ≤ u) (h2 : ∀ n ∈ occ r, n ∉ A → u ≤ o n) :
    b u = cutPt (forget r) A := by
  refine pos_ext (S.base u).1 (fun m => ?_) (S.base u).2
  show _ = if (forget r m).isSome ∧ m ∈ A then pole else pt 0
  by_cases hm : m ∈ occ r
  · by_cases hA : m ∈ A
    · rw [ite_eq_left ⟨(occ_forget m).2 hm, hA⟩, S.after hm (h1 m hm hA)]
    · rw [ite_eq_right fun h => hA h.2, S.before hm (h2 m hm hA)]
  · rw [ite_eq_right fun h => hm ((occ_forget m).1 h.1), S.none m hm]

theorem maps (u : ℝ≥0) : b u ∈ pts γ (forget r) (noForest γ) := by
  by_cases hu : ∀ n ∈ occ r, u ≤ o n ∨ e n ≤ u
  · refine Or.inr (Or.inl (Or.inl (Or.inr ⟨{n | e n ≤ u}, ⟨fun i j hi hj hiu hl => ?_, ?_⟩,
      S.cut_eq (fun n _ h => h) fun n hn h => (hu n hn).resolve_right h⟩)))
    · have h1 := (S.order ((occ_forget j).1 hj) ((occ_forget i).1 hi)).1 hl
      exact (h1.le.trans (S.lt ((occ_forget i).1 hi)).le).trans hiu
    · obtain ⟨n, hn, h1⟩ := S.beyond u
      exact ⟨n, (occ_forget n).2 hn, fun h => absurd (h1.trans_lt (S.lt hn)) (not_lt.2 h)⟩
  · push Not at hu
    obtain ⟨n, hn, h1, h2⟩ := hu
    obtain ⟨p, H⟩ := S.bead hn
    have h3 : exchange (β n u) ∈ closure IGBlueprint.half :=
      IGBlueprint.Lib.N17_2Raw.mapsTo_exchange (H.inside ▸ mem_range_self _)
    have h4 : exchange (β n u) ≠ pole := fun h => absurd ((S.pole_iff hn u).1 ((S.coord n hn u).trans h)) (not_le.2 h2)
    obtain ⟨z, hz⟩ := OnePoint.ne_infty_iff_exists.1 h4
    refine Or.inr (Or.inl (Or.inl (Or.inl ⟨n, z, (occ_forget n).2 hn, ?_, ?_⟩)))
    · exact IGBlueprint.Lib.N1_1.mem_closure_half (z := z) (by rw [show pt z = _ from hz]; exact h3)
    · rw [S.bead_eq hn h1.le h2.le, ← hz]; rfl

theorem cont : Continuous b := by
  have e1 : b = fun u => ((0 : ℝ), (fun n => (b u).2.1 n), fun _ _ => pole) :=
    funext fun u => pos_ext (S.base u).1 (fun _ => rfl) (S.base u).2
  rw [e1]
  refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun n => ?_) continuous_const)
  by_cases hn : n ∈ occ r
  · obtain ⟨p, H⟩ := S.bead hn
    simp only [S.coord n hn]
    exact IGBlueprint.Lib.N17_2Rev.continuous_exchange.comp (H.cont.comp NNReal.continuous_coe)
  · simp only [S.none n hn]; exact continuous_const

/-- The curve leaves every compact set: the end `∞` of the chain is not a point of it. -/
theorem proper {K : Set Pos} (hK : K ⊆ pts γ (forget r) (noForest γ)) (hc : IsCompact K) : IsCompact (b ⁻¹' K) := by
  set w : Pos := (0, fun n => if n ∈ occ r then pole else pt 0, fun _ _ => pole) with hw
  have hlim : Tendsto b atTop (𝓝 w) := by
    have e1 : b = fun u => ((0 : ℝ), (fun n => (b u).2.1 n), fun _ _ => pole) :=
      funext fun u => pos_ext (S.base u).1 (fun _ => rfl) (S.base u).2
    rw [e1, hw]
    refine tendsto_const_nhds.prodMk_nhds (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun n => ?_) tendsto_const_nhds)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (e n)] with u hu
    by_cases hn : n ∈ occ r
    · rw [ite_eq_left hn, S.after hn hu]
    · rw [ite_eq_right hn, S.none n hn]
  have hwK : w ∉ K := fun h => by
    obtain ⟨n0, hn0, -⟩ := S.beyond 0
    have hwn : ∀ n ∈ occ r, w.2.1 n = pole := fun n hn => ite_eq_left hn
    rcases hK h with h1 | (((⟨n, z, hn, -, h1⟩ | ⟨A, ⟨-, n, hn, hA⟩, h1⟩) | ⟨s, G, t, h1, -⟩) | ⟨s, G, v, z, h1, -⟩)
    · exact pt_zero_ne_pole ((congrArg (fun x : Pos => x.2.1 n0) h1).symm.trans (hwn n0 hn0))
    · have h2 := (congrArg (fun x : Pos => x.2.1 n) h1).symm.trans (hwn n ((occ_forget n).1 hn))
      have h3 : (beadPt (forget r) n (pt z)).2.1 n = pt z := ite_eq_left rfl
      exact OnePoint.coe_ne_infty z (h3.symm.trans h2)
    · have h2 := (congrArg (fun x : Pos => x.2.1 n) h1).symm.trans (hwn n ((occ_forget n).1 hn))
      have h3 : (cutPt (forget r) A).2.1 n = pt 0 := ite_eq_right fun h => hA h.2
      exact pt_zero_ne_pole (h3.symm.trans h2)
    · exact absurd h1 (by simp [noForest])
    · exact absurd h1 (by simp [noForest])
  obtain ⟨M, hM⟩ := eventually_atTop.1 (hlim (hc.isClosed.isOpen_compl.mem_nhds hwK))
  exact (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).of_isClosed_subset (hc.isClosed.preimage S.cont)
    fun u hu => ⟨zero_le, not_lt.1 fun h1 => hM u h1.le hu⟩

theorem onto {w : Pos} (hw : w ∈ pts γ (forget r) (noForest γ)) : ∃ u, b u = w := by
  rcases hw with h1 | (((⟨n, z, hn, hz, h1⟩ | ⟨A, ⟨hA, n, hn, hnA⟩, h1⟩) | ⟨s, G, t, h1, -⟩) | ⟨s, G, v, z, h1, -⟩)
  · refine ⟨0, (pos_ext (S.base 0).1 (fun n => ?_) (S.base 0).2).trans h1.symm⟩
    by_cases hn : n ∈ occ r
    · exact S.before hn zero_le
    · exact S.none n hn 0
  · replace hn := (occ_forget n).1 hn
    obtain ⟨p, H⟩ := S.bead hn
    obtain ⟨u, hu⟩ : exchange (pt z) ∈ range (β n) :=
      H.inside ▸ IGBlueprint.Lib.N17_2Raw.mapsTo_exchange (IGBlueprint.Lib.N1_1.pt_mem_cl hz)
    have hlt := S.lt hn
    obtain ⟨v, h2, h3, h4⟩ : ∃ v : ℝ≥0, o n ≤ v ∧ v ≤ e n ∧ β n v = β n u := by
      rcases le_total u (o n) with h2 | h2
      · exact ⟨o n, le_rfl, hlt.le, by rw [H.before _ le_rfl, H.before _ h2]⟩
      rcases le_total (e n : ℝ) u with h3 | h3
      · exact ⟨e n, hlt.le, le_rfl, by rw [H.after _ le_rfl, H.after _ h3]⟩
      · exact ⟨⟨u, (o n).2.trans h2⟩, h2, h3, rfl⟩
    exact ⟨v, by rw [S.bead_eq hn h2 h3, h4, hu, N3_2.exchange_exchange, h1]⟩
  · replace hn := (occ_forget n).1 hn
    set T : Set ℝ≥0 := {t | ∃ m ∈ occ r, m ∉ A ∧ t = o m} with hT
    have hne : T.Nonempty := ⟨o n, n, hn, hnA, rfl⟩
    refine ⟨sInf T, (S.cut_eq (fun m hm hmA => le_csInf hne ?_) fun m hm hmA => csInf_le (OrderBot.bddBelow _) ⟨m, hm, hmA, rfl⟩).trans h1.symm⟩
    rintro _ ⟨i, hi, hiA, rfl⟩
    rcases S.disj hm hi (fun h => hiA (h ▸ hmA)) with h2 | h2
    · exact h2.le
    · exact absurd (hA m i ((occ_forget m).2 hm) ((occ_forget i).2 hi) hmA ((S.order hi hm).2 h2)) hiA
  · exact absurd h1 (by simp [noForest])
  · exact absurd h1 (by simp [noForest])

/-- Two times have the same point of the chain exactly when they have the same point of the intrinsic half. -/
theorem same_iff (u u' : ℝ≥0) : b u = b u' ↔ SkB.SameHat η 0 .right r V (fun n => exchange ∘ β n) u u' := by
  have key : ∀ u u' : ℝ≥0, u < u' → b u = b u' → SkB.SameHat η 0 .right r V (fun n => exchange ∘ β n) u u' := by
    intro u u' hlt hb
    have hc : ∀ n, (b u).2.1 n = (b u').2.1 n := fun n => by rw [hb]
    obtain ⟨n, hn, h1, h2⟩ : ∃ n ∈ occ r, o n ≤ u ∧ u' ≤ e n := by
      by_cases hu : ∀ n ∈ occ r, u ≤ o n ∨ e n ≤ u
      · by_cases hu' : ∀ n ∈ occ r, u' ≤ o n ∨ e n ≤ u'
        · obtain ⟨n, hn, h1, h2⟩ := S.ivl.between (S.mem_res.2 hu) (S.mem_res.2 hu') (NNReal.coe_lt_coe.2 hlt)
          rw [S.op_eq hn, NNReal.coe_le_coe] at h1
          rw [S.cl_eq hn, NNReal.coe_le_coe] at h2
          exact absurd ((S.before hn h1).symm.trans ((hc n).trans (S.after hn h2))) pt_zero_ne_pole
        · push Not at hu'
          obtain ⟨n, hn, h1, h2⟩ := hu'
          refine ⟨n, hn, not_lt.1 fun h3 => ?_, h2.le⟩
          exact absurd ((S.zero_iff hn u').1 ((hc n).symm.trans (S.before hn h3.le))) (not_le.2 h1)
      · push Not at hu
        obtain ⟨n, hn, h1, h2⟩ := hu
        refine ⟨n, hn, h1.le, not_lt.1 fun h3 => ?_⟩
        exact absurd ((S.pole_iff hn u).1 ((hc n).trans (S.after hn h3.le))) (not_le.2 h2)
    refine Or.inr ⟨n, hn, ?_, ?_, ?_⟩
    · rw [S.times hn]; exact ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 (hlt.le.trans h2)⟩
    · rw [S.times hn]; exact ⟨NNReal.coe_le_coe.2 (h1.trans hlt.le), NNReal.coe_le_coe.2 h2⟩
    · exact (S.coord n hn u).symm.trans ((hc n).trans (S.coord n hn u'))
  constructor
  · intro hb
    rcases lt_trichotomy u u' with h1 | h1 | h1
    · exact key u u' h1 hb
    · exact Or.inl (congrArg _ h1)
    · exact (key u' u h1 hb.symm).symm
  · rintro (h1 | ⟨n, hn, h1, h2, h3⟩)
    · rw [NNReal.coe_injective h1]
    · rw [S.times hn] at h1 h2
      rw [S.bead_eq hn (NNReal.coe_le_coe.1 h1.1) (NNReal.coe_le_coe.1 h1.2), S.bead_eq hn (NNReal.coe_le_coe.1 h2.1) (NNReal.coe_le_coe.1 h2.2)]
      exact congrArg _ h3

end Sit

end MoT.S27CA
