import MoT.Num.N24_9Tails
import IGBlueprint.S48Reverse

/-!
# 24.9: the order of the seeds in one sample

`Smp`: what holds almost surely (`smp_ae`) for the filling `plainFill K g` of the half-plane and a dense list of seeds `u`. The two arms of a seed close up to a loop outside the half-plane; the index of
this loop at another seed is `1` or `0`, and it says which of the two seeds is visited first. The arms of a seed are in the past and in the future of its visit.
`Smp.joint`: a point of an arm of `u i` which is off the image between the visits of `u i` and `u j` is on an arm of `u j`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N68_3Fin (Idx)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

local notation "I" => unitInterval

/-- The inputs of node 68.3 of *Imaginary Geometry* (the order of the seeds read off the arms), collected from the proved nodes. -/
theorem inp : N68_3Fin.Inp N49_2Fin.rootFillN := by
  have a := N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3
  have i : N66_3Fin.Inp := ⟨n35_3, n47_2, a, n63_7⟩
  have r := N65_4Fin.rideStep i (N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3
  exact ⟨n35_3, fun K w a b => (n51_3 K w a b).1, n64_5, n64_7, N66_3Fin.used66_3_of n35_3 n47_2 a n63_7 (N65_4Fin.stemStep_of i r) (N65_4Fin.measStep_of i),
    N66_3Fin.bankMatch_of n35_3 n47_2 a n63_7, r, n67_1, n25_6⟩

/-- The time of the visit of the seed `u`. -/
abbrev tm (K : ℝ) (u : ℂ) (g : HField) : ℝ := (plainFill K g).firstTime {pt u}

/-- **One sample.** What holds almost surely for the filling `plainFill K g` and a dense list `u` of distinct seeds: every seed is visited once, the visits are dense in time (`dense`); the loop of the two arms
of `u j` has at `u i` the index `1` if `u i` is visited before `u j` (`early`), and `0` if after (`late`); the arms of `u j` are covered before the visit of `u j` (`past`) and again after it (`fut`); they do
not contain infinity or another seed (`npole`, `off`). -/
structure Smp (K : ℝ) (u : ℕ → ℂ) (g : HField) : Prop where
  list : inHalf u
  shape : N36_2Fin.Shape (plainFill K g)
  dense : (plainFill K g).denseVisits u
  early : ∀ i j, tm K (u i) g < tm K (u j) g → Idx K .bare g (u i) (u j) 1
  late : ∀ i j, tm K (u j) g < tm K (u i) g → Idx K .bare g (u i) (u j) 0
  past : ∀ j s, (stoppedArm K .bare (u j) g s).trace ⊆ (plainFill K g).run '' Icc 0 (tm K (u j) g)
  fut : ∀ j s, (stoppedArm K .bare (u j) g s).trace ⊆ (plainFill K g).run '' Icc (tm K (u j) g) 1
  npole : ∀ j s, pole ∉ (stoppedArm K .bare (u j) g s).trace
  off : ∀ i j, i ≠ j → ∀ s, pt (u i) ∉ (stoppedArm K .bare (u j) g s).trace
  law : ∀ j, stoppingLaw K .bare (u j) g
  start : ∀ j s, (stoppedArm K .bare (u j) g s).start = pt (u j)

/-- A projection of a curve is in the past of its target. -/
theorem proj_past {A b : Curve} {u : ℂ} (hu : u ∈ H) (h0 : A.start = pt 0) (h : A.projectsTo half (pt u) b) : b.trace ⊆ A.run '' Icc 0 (A.firstTime {pt u}) := by
  obtain ⟨-, h1⟩ := h
  rw [ite_eq_right (by rw [h0]; exact fun e => N67_1Fin.h_ne hu (OnePoint.coe_injective e))] at h1
  obtain ⟨T, hT⟩ := h1
  rw [← N6_3Fin.trace_through]
  exact N36_2Fin.Phy.collapse_trace hT

/-- The arms are on the branch of the seed. -/
theorem arm_branch {K : ℝ} {w : Word} {u : ℂ} {g : HField} (hu : u ∈ H) (hs : properShape K w u g (geometricBanks K w u g)) (hl : stoppingLaw K w u g) (s : Side) :
    (stoppedArm K w u g s).trace ⊆ (targetBranch K w (pt u) g).trace := by
  refine Subset.trans ?_ (N68_3Fin.rim_branch hu hs)
  obtain ⟨τ, α, x, F⟩ := N68_3Fin.foot_of hu hs hl s
  have hc := (N56_9Fin.ban_of hs hu s).cont
  have hsub := N67_1Fin.part_sub (c := geometricBanks K w u g s) le_rfl F.time.1.le F.time.2.le
  have hA : stoppedArm K w u g s = ((geometricBanks K w u g s).part 0 τ).map (coverIn u) := F.arm
  rw [hA, N67_1Fin.trace_map' (hc.mono hsub)]
  refine image_mono (hsub.trans ?_)
  rintro _ ⟨t, ht, rfl⟩
  exact N68_2Fin.run_rim _ s ht

/-- **Almost every sample has these properties**, from node 68.3 for the filling and for its reversal. -/
theorem smp_ae {K : ℝ} (hK : K ∈ Ioo (4 : ℝ) 8) {u : ℕ → ℂ} (hu : inHalf u) : ∀ᵐ g ∂Word.bare.field K, Smp K u g := by
  have hw := bare_stopped hK
  have hw' := wB_stopped hK
  have hH : ∀ i, u i ∈ H := fun i => hu.1.1 (mem_range_self i)
  obtain ⟨-, hun, hlaw, -⟩ := n68_3 K .bare hK hw
  have e1 : plainFill K =ᵐ[Word.bare.field K] treeFill K .bare := hun _ (n48_5 K hK).2.2.1
  have hF := (n68_3 K .bare hK hw).1.1.1
  have hF' := (n68_3 K (wB K) hK hw').1.1.1
  have ez : (fun i => localCoord exchange (u i)) = fun i => -(u i)⁻¹ := funext fun i => N68_3Fin.exch_point (hH i)
  have hH' : ∀ i, localCoord exchange (u i) ∈ H := fun i => by rw [N68_3Fin.exch_point (hH i)]; exact N57_2Fin.neg_inv_mem (hH i)
  have p1 : ∀ᵐ g ∂Word.bare.field K, ∀ i, (treeFill K .bare g).projectsTo half (pt (u i)) (targetBranch K .bare (pt (u i)) g) :=
    ae_all_iff.2 fun i => hF.2.2.2.1 _ (subset_closure ⟨_, hH i, rfl⟩)
  have p2 : ∀ᵐ g ∂(wB K).field K, (treeFill K (wB K) g).start = pt 0 ∧
      ∀ i, (treeFill K (wB K) g).projectsTo half (pt (localCoord exchange (u i))) (targetBranch K (wB K) (pt (localCoord exchange (u i))) g) :=
    (hF'.2.2.1.mono fun g h => h.1).and (ae_all_iff.2 fun i => hF'.2.2.2.1 _ (subset_closure ⟨_, hH' i, rfl⟩))
  rw [← hlaw.2] at p2
  filter_upwards [e1, N68_3Fin.pair_ae inp hK hw hu, hF.2.2.1, p1, ae_of_ae_map hlaw.1 p2] with g a1 ⟨e, e', s1, s2, s3, s4⟩ a3 a4 ⟨a5, a6⟩
  have ord := fun {i j : ℕ} (hij : i ≠ j) => N68_3Fin.order_of N68_3Fin.closeStep N68_3Fin.lowerStep N68_3Fin.flipStep N68_3Fin.cellStep N68_3Fin.innerStep N68_3Fin.collarStep
    hK s1 s2 s3 s4 hij
  set A := treeFill K .bare g with hA
  set A' := treeFill K (wB K) (exchangeSigned K g) with hA'
  have hC := fun j => N68_3Fin.closeStep K .bare (u j) g (s1.stop j)
  -- the reversed filling
  have d1 : A.denseVisits u := s1.dense
  have hz' : inHalf fun i => localCoord exchange (u i) := by rw [ez]; exact N48_2Fin.inHalf_inv hu
  have hrev : A.rev.map exchange = A' := N68_3Fin.rev_eq a3 hu s1.dense s2.dense fun i j hij => (ord hij).2
  obtain ⟨φ, hφ⟩ := N48_3Fin.pair_run (K := 0) (G := fun _ => A) (g := 0) a3
  rw [show N48_1Fin.pairG 0 (fun _ => A) (0 : HField) = A' from (N48_1Fin.rev_exchange A).trans hrev] at hφ
  have key : ∀ i j, i ≠ j → ∃ n : ℤ, Idx K .bare g (u i) (u j) n ∧ (A.visitOrder u i j → n = 1) ∧ (A.visitOrder u j i → n = 0) := fun i j hij => by
    obtain ⟨n, -, h2⟩ := N68_3Fin.lowerStep K .bare (u j) (u i) g (hH j) (hH i) (s1.good j) (s1.shape j) (s1.stop j) (s1.away j) (s1.off i j hij).1
    have h5 := N68_3Fin.flipStep K .bare (u j) (u i) g n (hH j) (hH i) (s1.shape j) (s1.stop j) (s1.away j) (s1.off i j hij).1 (s3 j) (s4 j) h2
    have hC' := N68_3Fin.closeStep _ _ _ _ (s2.stop j)
    refine ⟨n, h2, fun h => (N68_3Fin.precedes_iff (hC j) h2).1 ((ord hij).1.1 h), fun h => ?_⟩
    have h6 := (ord hij).2.2 h
    obtain ⟨k, k1, k2⟩ := N68_3Fin.early_index N68_3Fin.lowerStep N68_3Fin.cellStep N68_3Fin.innerStep N68_3Fin.collarStep hK s2 hij h6
    obtain ⟨m, m1, m2⟩ := N68_3Fin.lowerStep K .bare (u j) (u i) g (hH j) (hH i) (s1.good j) (s1.shape j) (s1.stop j) (s1.away j) (s1.off i j hij).1
    have q1 := N68_3Fin.idx_unique hC' h5 k2
    have q2 := N68_3Fin.idx_unique (hC j) h2 m2
    have q3 : 0 ≤ m := le_trans (by split_ifs <;> simp) m1
    omega
  have hbr := fun j s => arm_branch (hH j) (s1.shape j) (s1.stop j) s
  have ep : plainFill K g = A := a1
  have hne : ∀ {i j : ℕ}, A.firstTime {pt (u i)} < A.firstTime {pt (u j)} → i ≠ j := fun h e => by rw [e] at h; exact lt_irrefl _ h
  refine ⟨hu, ep ▸ a3, ep ▸ s1.dense, ?_, ?_, ?_, ?_, fun j s hm => s1.away j ?_, fun i j hij s hm => (s1.off i j hij).2 (hbr j s hm), s1.stop, fun j s => ?_⟩ <;> try (unfold tm; rw [ep])
  · intro i j h
    obtain ⟨n, h1, h2, -⟩ := key i j (hne h)
    rw [← h2 h]; exact h1
  · intro i j h
    obtain ⟨n, h1, -, h2⟩ := key i j (hne h).symm
    rw [← h2 h]; exact h1
  · exact fun j s => (hbr j s).trans (proj_past (hH j) a3.1 (a4 j))
  · intro j s x hx
    have h1 := proj_past (hH' j) a5 (a6 j)
    have h2 := arm_branch (hH' j) (s2.shape j) (s2.stop j) s.opp
    have h3 : exchange x ∈ (stoppedArm K (wB K) (localCoord exchange (u j)) (exchangeSigned K g) s.opp).trace := by
      rw [show stoppedArm K (wB K) (localCoord exchange (u j)) (exchangeSigned K g) s.opp = _ from s3 j s, N67_1Fin.trace_map' N67_1Fin.ex_cont.continuousOn]
      exact mem_image_of_mem _ hx
    obtain ⟨r, hr, e3⟩ := h1 (h2 h3)
    have hrI : r ∈ I := ⟨hr.1, hr.2.trans (N37_3.firstTime_mem _ _).2⟩
    -- the visit of the seed in the reversed clock
    let σ : I := ⟨A.firstTime {pt (u j)}, N37_3.firstTime_mem A _⟩
    have ht : (φ (unitInterval.symm σ) : ℝ) = A'.firstTime {pt (localCoord exchange (u j))} :=
      N44_1Fin.Cod.visit_only s2.dense (i := j) (φ _).2 (by
        refine (hφ _).trans ?_
        rw [ show (1 : ℝ) - ((unitInterval.symm σ : I) : ℝ) = A.firstTime {pt (u j)} from sub_sub_cancel _ _, N44_1Fin.Cod.visit_run d1 j,
          N48_2Fin.exch_pt (N43_5Fin.ne_zero_of_H (hH j)), N68_3Fin.exch_point (hH j)])
    set q : I := φ.symm ⟨r, hrI⟩ with hq
    have hqr : φ q = ⟨r, hrI⟩ := φ.apply_symm_apply _
    have hle : q ≤ unitInterval.symm σ := by
      rw [← φ.le_iff_le, hqr]
      show r ≤ (φ (unitInterval.symm σ) : ℝ)
      rw [ht]; exact hr.2
    refine ⟨1 - q, ⟨?_, by linarith [q.2.1]⟩, ?_⟩
    · have : (q : ℝ) ≤ 1 - A.firstTime {pt (u j)} := hle
      show A.firstTime {pt (u j)} ≤ _
      linarith
    · have h4 := hφ q
      rw [hqr] at h4
      have h5 : exchange (A.run (1 - q)) = exchange x := h4.symm.trans e3
      rw [← N3_2.exchange_exchange (A.run (1 - q)), h5, N3_2.exchange_exchange]
  · obtain ⟨τ, α, x, F⟩ := N68_3Fin.foot_of (hH j) (s1.shape j) (s1.stop j) s
    have hc := (N56_9Fin.ban_of (s1.shape j) (hH j) s).cont
    have hsub := N67_1Fin.part_sub (c := geometricBanks K .bare (u j) g s) le_rfl F.time.1.le F.time.2.le
    have hA : stoppedArm K .bare (u j) g s = ((geometricBanks K .bare (u j) g s).part 0 τ).map (coverIn (u j)) := F.arm
    rw [hA, N67_1Fin.trace_map' (hc.mono hsub)] at hm
    obtain ⟨y, hy, e⟩ := hm
    obtain ⟨t, ht, rfl⟩ := hsub hy
    exact ⟨_, N68_2Fin.run_rim _ s ht, e⟩
  · choose τ α x hF using N68_3Fin.foot_of (hH j) (s1.shape j) (s1.stop j)
    exact (N68_3Fin.feet_ends (N68_3Fin.bks_of (hH j) (s1.shape j)) hF (s1.away j) s).1

namespace Smp

variable {K : ℝ} {u : ℕ → ℂ} {g : HField} (h : Smp K u g)
include h

theorem up (i : ℕ) : u i ∈ H := h.list.1.1 (mem_range_self i)

omit h in
theorem tm_mem (i : ℕ) : tm K (u i) g ∈ I := N37_3.firstTime_mem _ _

/-- At its time the seed is visited. -/
theorem tm_run (i : ℕ) : (plainFill K g).run (tm K (u i) g) = pt (u i) := N44_1Fin.Cod.visit_run h.dense i

/-- Different seeds have different times. -/
theorem tm_ne {i j : ℕ} (hij : i ≠ j) : tm K (u i) g ≠ tm K (u j) g := fun e =>
  hij (h.list.2 (OnePoint.coe_injective ((h.tm_run i).symm.trans ((congrArg _ e).trans (h.tm_run j)))))

/-- The loop of the two arms is off the half-plane, except for the arms. -/
theorem loop {j : ℕ} {E : Curve} (hE : exteriorClose K .bare (u j) g E) : N68_2Fin.Ext (stoppedArm K .bare (u j) g) E ∧ E.trace ⊆ halfᶜ := by
  obtain ⟨E1, E2, E3, -, E5⟩ := hE
  refine ⟨⟨fun s => (h.start j s).trans (h.start j s.opp).symm, E1, E2, E5⟩, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  rcases ht.1.eq_or_lt with h1 | h1
  · obtain ⟨x, -, e⟩ := N68_3Fin.arm_foot (h.law j) .right
    rw [← h1, show E.run 0 = _ from E1]; exact e ▸ N7_3Fin.realPt_not_half _
  rcases ht.2.eq_or_lt with h2 | h2
  · obtain ⟨x, -, e⟩ := N68_3Fin.arm_foot (h.law j) .left
    rw [h2, show E.run 1 = _ from E2]; exact e ▸ N7_3Fin.realPt_not_half _
  · exact E3 ⟨t, ⟨h1, h2⟩, rfl⟩

/-- Near each time of the filling there is a visit of a seed near the point. -/
theorem seed_near {r : ℝ} (hr : r ∈ I) {q : ℂ} (hq : (plainFill K g).run r = pt q) {O : Set ℝ} (hO : IsOpen O) (hrO : r ∈ O) {D : Set ℂ} (hD : IsOpen D) (hqD : q ∈ D) :
    ∃ k, tm K (u k) g ∈ O ∧ u k ∈ D := by
  have h1 : IsOpen (O ∩ (plainFill K g).run ⁻¹' (pt '' D)) := hO.inter ((sph_open hD).preimage (N17_2Window.continuous_run _))
  obtain ⟨_, ⟨h2, h3⟩, k, rfl⟩ := mem_closure_iff.1 (h.dense.2 hr) _ h1 ⟨hrO, by rw [mem_preimage, hq]; exact mem_image_of_mem _ hqD⟩
  refine ⟨k, h2, ?_⟩
  obtain ⟨p, hp, e⟩ := h3
  rw [show u k = p from OnePoint.coe_injective ((h.tm_run k).symm.trans e.symm)]; exact hp

/-- **A point of an arm of `u i` off the image between `u i` and `u j` is on an arm of `u j`.** -/
theorem joint {i j : ℕ} {s : Side} {x : Sph} (hx : x ∈ (stoppedArm K .bare (u i) g s).trace)
    (hI : x ∉ (plainFill K g).run '' uIcc (tm K (u i) g) (tm K (u j) g)) : ∃ r, x ∈ (stoppedArm K .bare (u j) g r).trace := by
  by_contra! hn
  obtain ⟨E, hE⟩ := N68_3Fin.closeStep K .bare (u j) g (h.law j)
  obtain ⟨X, hEh⟩ := h.loop hE
  obtain ⟨q, rfl⟩ : ∃ q : ℂ, x = pt q := ⟨value x, (N74_1Full.pt_value fun e => h.npole i s (e ▸ hx)).symm⟩
  have hcl : IsClosed (pt ⁻¹' ((stoppedArm K .bare (u j) g .left).trace ∪ (stoppedArm K .bare (u j) g .right).trace)) :=
    ((N4_1.isCompact_trace _).isClosed.union (N4_1.isCompact_trace _).isClosed).preimage OnePoint.continuous_coe
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl q (by rintro (h1 | h1); exacts [hn _ h1, hn _ h1])
  have hW : IsPreconnected (Metric.ball q ε ∩ H) := ((convex_ball _ _).inter N68_2Fin.convex_half').isPreconnected
  have hd : Disjoint (Metric.ball q ε ∩ H) (pt ⁻¹' (stoppedLoop K .bare (u j) g E).trace) := disjoint_left.2 fun v hv h2 => by
    rcases X.trace h2 with (h3 | h3) | h3
    · exact hb hv.1 (Or.inr h3)
    · exact hEh h3 ⟨v, hv.2, rfl⟩
    · exact hb hv.1 (Or.inl h3)
  obtain ⟨r₁, hr₁, e₁⟩ := h.past i s hx
  obtain ⟨r₂, hr₂, e₂⟩ := h.fut i s hx
  have mi := tm_mem (K := K) (u := u) (g := g) i
  have mj := tm_mem (K := K) (u := u) (g := g) j
  have l1 : r₁ < tm K (u j) g := not_le.1 fun hle => hI ⟨r₁, mem_uIcc.2 (Or.inr ⟨hle, hr₁.2⟩), e₁⟩
  have l2 : tm K (u j) g < r₂ := not_le.1 fun hle => hI ⟨r₂, mem_uIcc.2 (Or.inl ⟨hr₂.1, hle⟩), e₂⟩
  obtain ⟨k₁, a1, a2⟩ := h.seed_near ⟨hr₁.1, hr₁.2.trans mi.2⟩ e₁ isOpen_Iio l1 Metric.isOpen_ball (Metric.mem_ball_self hε)
  obtain ⟨k₂, b1, b2⟩ := h.seed_near ⟨mi.1.trans hr₂.1, hr₂.2⟩ e₂ isOpen_Ioi l2 Metric.isOpen_ball (Metric.mem_ball_self hε)
  have := N31_7Fin.winds_const hW hd ⟨a2, h.up k₁⟩ ⟨b2, h.up k₂⟩ (h.early _ _ a1 E hE) (h.late _ _ b1 E hE)
  norm_num at this

/-- A real point which the filling visits once is on no arm: it would be visited before and after the seed. -/
theorem no_real {x : ℝ} (hv : (plainFill K g).visits (realPt x) = 1) (i : ℕ) (s : Side) : realPt x ∉ (stoppedArm K .bare (u i) g s).trace := fun hx => by
  obtain ⟨t, ht⟩ := encard_eq_one.1 hv
  obtain ⟨r₁, hr₁, e₁⟩ := h.past i s hx
  obtain ⟨r₂, hr₂, e₂⟩ := h.fut i s hx
  have mi := tm_mem (K := K) (u := u) (g := g) i
  have h1 : r₁ ∈ (plainFill K g).times (realPt x) := ⟨⟨hr₁.1, hr₁.2.trans mi.2⟩, e₁⟩
  have h2 : r₂ ∈ (plainFill K g).times (realPt x) := ⟨⟨mi.1.trans hr₂.1, hr₂.2⟩, e₂⟩
  rw [ht] at h1 h2
  have h3 : r₁ = tm K (u i) g := le_antisymm hr₁.2 (hr₂.1.trans_eq ((show r₂ = t from h2).trans (show r₁ = t from h1).symm))
  rw [h3, h.tm_run i] at e₁
  have h4 : 0 < (u i).im := h.up i
  rw [show u i = (x : ℂ) from OnePoint.coe_injective e₁] at h4
  simp at h4

end Smp

end MoT.Num.N24_9
