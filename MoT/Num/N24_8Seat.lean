import MoT.Num.N24_8Core
import IGBlueprint.LowStops
import IGBlueprint.Lib.N67_1FinAsm
import IGBlueprint.Lib.N63_5FinCri

/-!
# 24.8: the banks of a word with one break, almost surely

`Seat`: what holds almost surely for the two geometric banks of a two-ended word at one seed (`IGBlueprint.n67_1`). `Seat.main`: the image `X` of a bank in the outward half-plane has
the local description `Local`, and the stopped arm is `X` up to its first time `τ` of the kind `Stops`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (clean)
open IGBlueprint.Lib.N67_1Fin (RealTurn Sheet Weak Pic)
open IGBlueprint.Lib.N56_9Fin (Ban stopSet)

namespace MoT.Num.N24_8

/-- What is used about the two banks at the seed `u`. -/
structure Seat (C : Set Sample) (K : ℝ) (w : Word) (z : ℕ → ℂ) (u : ℂ) (g : HField) : Prop where
  up : u ∈ H
  ban : ∀ s, Ban u (geometricBanks K w u g s)
  sheet : ∀ s, Sheet C K w z u g s (geometricBanks K w u g s)
  law : stoppingLaw K w u g

/-- The bank of colour `s` in the outward half-plane. -/
def outBank (K : ℝ) (w : Word) (u : ℂ) (g : HField) (s : Side) : Curve := (geometricBanks K w u g s).map (coverOut u)

theorem seat_ae {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} (hC : Carrier (dual K) C) (hK : narrow K) (hw : w.stoppedProfile K) (hu : u ∈ H)
    (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, Seat C K w z u g := by
  have hi : Lib.N66_3Fin.Inp := ⟨n35_3, n47_2, Lib.N50_2Fin.used50_2_of n34_2 n34_3 n34_4 n35_3, n63_7⟩
  have hR := Lib.N65_4Fin.rideStep hi (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7) n65_3
  have hL := Lib.N65_4Fin.lapRule'_of hi (Lib.N65_1Fin.strong_fin n35_3 n47_2 n57_2 n63_7)
  filter_upwards [N67_1Fin.sheet_ae hi (Lib.N65_4Fin.stemStep_of hi hR) hR hL n25_6 hC hK (N56_9Fin.twoEnded_of hw) hu hz, (n67_1 K w u hK hw hu).2.2] with g h1 h2
  exact ⟨hu, fun s => (h1 s).1, fun s => (h1 s).2, h2.1⟩

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {u : ℂ} {g : HField}

theorem weak_iff {s σ : Side} {x : Sph} {y : ℝ} {m : ℕ} (hu : u ∈ H) (hx : x ∈ closure half) (h0 : x ≠ pt 0) (hy : coverOut u x = realPt y)
    (hl : σ.sign * lapOf x ∈ Ioo (-(m + 1 : ℝ)) (-m)) : Weak u s x ↔ (m = 0 ∧ σ = s) ∧ y ∈ s.ray := by
  have hs : lapOf x ∈ Ioo ((s.select 0 (-1) : ℤ) : ℝ) ((s.select 0 (-1) : ℤ) + 1) ↔ s.sign * lapOf x ∈ Ioo (-((0 : ℕ) + 1 : ℝ)) (-(0 : ℕ)) := by
    cases s <;> simp only [Side.select, Side.sign, mem_Ioo] <;> norm_num
    exact and_comm
  obtain ⟨ζ, h5⟩ := N67_1Fin.cover_real hu hx h0 hy
  constructor
  · rintro ⟨ζ', y', h1, h2, h3, h4⟩
    obtain rfl : y' = y := N7_3Fin.realPt_inj (h2.symm.trans hy)
    have h6 : lapOf x = ζ' / (2 * π) := by rw [h1]; exact N65_2Fin.lapOf_wp ζ'
    rw [← h6, hs] at h4
    obtain ⟨h7, h8⟩ := lap_turns h4 hl
    exact ⟨⟨h8, h7⟩, h3⟩
  · rintro ⟨⟨rfl, rfl⟩, h3⟩
    refine ⟨ζ, y, h5, hy, h3, ?_⟩
    rw [← N65_2Fin.lapOf_wp, ← h5]; exact hs.2 hl

theorem Seat.fin (h : Seat C K w z u g) (s : Side) : (outBank K w u g s).run 1 = pole := by
  rw [show (outBank K w u g s).run 1 = _ from (N67_1Fin.map_ends (h.sheet s).cont).2, (h.sheet s).fin]; exact out_pole h.up

theorem Seat.main (h : Seat C K w z u g) (hc : ∀ y ∈ (w.outerSteps K).changes, y = 0) (s : Side) (U : Set ℂ) :
    Local C K w (clean (w.outerSteps K)) z s g g U (outBank K w u g s) ∧ ∃ τ, Stops C K (clean (w.outerSteps K)) s g U (· ∈ s.ray) (outBank K w u g s) τ ∧
      (stoppedArm K w u g s).map exchange = (outBank K w u g s).part 0 τ := by
  have hu := h.up
  have H := h.sheet s
  set c := geometricBanks K w u g s with hcdef
  have hX : outBank K w u g s = c.map (coverOut u) := rfl
  obtain ⟨φ, hφ, hφs⟩ := H.pic
  have I0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hin : ∀ {t}, t ∈ Ioo (0 : ℝ) 1 → φ t ∈ Ioo (0 : ℝ) 1 := fun ht => hφ.inner hφs ht
  have hsurj : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, φ t = r := fun r hr => by
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc zero_le_one hφ.cts (show r ∈ Icc (φ 0) (φ 1) by rw [hφ.zero, hφ.one]; exact Ioo_subset_Icc_self hr)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hr.1.ne ?_, lt_of_le_of_ne ht.2 fun h => hr.2.ne ?_⟩, e⟩
    · rw [← e, ← h, hφ.zero]
    · rw [← e, h, hφ.one]
  have hrun : ∀ t ∈ Icc (0 : ℝ) 1, (outBank K w u g s).run (φ t) = coverOut u (c.run t) := fun t ht => hφ.run t ht
  -- the rule at each time of the lift
  have rule : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x : ℝ, (outBank K w u g s).run (φ t) = realPt x → ∃ (m : ℕ) (σ : Side),
      RealTurn C K (clean (w.outerSteps K)) s g (outBank K w u g s) (φ t) x m σ ∧ σ.sign * lapOf (c.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m) := fun t ht x hx => by
    refine H.real t ht (φ t) (hin ht) ?_ x ((hrun t (Ioo_subset_Icc_self ht)).symm.trans hx)
    have := hφ.part 0 t le_rfl ht.1.le ht.2.le
    rwa [hφ.zero] at this
  have full : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, (outBank K w u g s).run (φ t) = realPt y → ∃ (m : ℕ) (σ : Side),
      RealTurn C K (clean (w.outerSteps K)) s g (outBank K w u g s) (φ t) y m σ ∧ Before C K (clean (w.outerSteps K)) s g (outBank K w u g s) (φ t) m σ ∧
        σ.sign * lapOf (c.run t) ∈ Ioo (-(m + 1 : ℝ)) (-m) := fun t ht y hy => by
    obtain ⟨m, σ, h4, h5⟩ := rule t ht y hy
    refine ⟨m, σ, h4, ?_, h5⟩
    have hne : lapOf (c.run t) ≠ 0 := fun e => by
      rw [e, mul_zero] at h5; have := h5.2; have : (0 : ℝ) ≤ m := Nat.cast_nonneg m; linarith
    have h6 : ∀ᶠ r in 𝓝 t, σ.sign * lapOf (c.run r) ∈ Ioo (-(m + 1 : ℝ)) (-m) :=
      (continuousAt_const.mul (ContinuousAt.comp (g := lapOf) (lap_cont hne) (N17_2Window.continuous_run c).continuousAt)).eventually (isOpen_Ioo.mem_nhds h5)
    obtain ⟨δ, hδ, h7⟩ := Metric.eventually_nhds_iff.1 h6
    have h8 : max 0 (t - δ / 2) < t := max_lt ht.1 (by linarith)
    have h8I : max 0 (t - δ / 2) ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, h8.le.trans ht.2.le⟩
    refine ⟨φ (max 0 (t - δ / 2)), hφs h8I (Ioo_subset_Icc_self ht) h8, fun r hr hr0 x hx => ?_⟩
    obtain ⟨p, hp, rfl⟩ := hsurj r ⟨hr0, hr.2.trans (hin ht).2⟩
    have hpI := Ioo_subset_Icc_self hp
    have h9 := (hφs.lt_iff_lt h8I hpI).1 hr.1
    have h10 := (hφs.lt_iff_lt hpI (Ioo_subset_Icc_self ht)).1 hr.2
    obtain ⟨m₁, σ₁, h11, h12⟩ := rule p hp x hx
    obtain ⟨rfl, rfl⟩ := lap_turns (h7 (by
      rw [Real.dist_eq, abs_lt]; constructor <;> linarith [le_max_right 0 (t - δ / 2)])) h12
    exact h11
  have hfin : (outBank K w u g s).finish = pole := by
    show (outBank K w u g s).run 1 = _
    rw [← hφ.one, hrun 1 I1, H.fin]; exact out_pole hu
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, c.run t ∈ closure half := fun t ht => H.sub (mem_image_of_mem _ ht)
  refine ⟨⟨hφ.len, by rw [show (outBank K w u g s).run 1 = pole from hfin]; exact fun ⟨p, _, hp⟩ => OnePoint.coe_ne_infty p hp, ?_, fun t ht hh _ => H.ride t ht hh, fun t' ht' y hy _ => ?_⟩, ?_⟩
  · rw [hX, N67_1Fin.trace_map' H.cont]
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    rcases ht.1.eq_or_lt with h1 | h1
    · rw [← h1, H.start, N67_1Fin.out_zero hu]; exact subset_closure ⟨_, N67_1Fin.inv_uh hu, rfl⟩
    · have hn : c.run t ≠ pt 0 := N67_1Fin.ne_of_start H.simple H.start t ⟨h1, ht.2⟩
      rcases ht.2.eq_or_lt with h2 | h2
      · rw [h2, H.fin, out_pole hu]; exact frontier_subset_closure N17_2Far.pole_mem_frontier
      · rcases H.cases ⟨h1, h2⟩ with h3 | ⟨ζ, y, -, h3⟩
        · exact subset_closure (N67_1Fin.cover_half hu h3)
        · rw [h3]; exact frontier_subset_closure (N56_9Fin.real_front y)
  · obtain ⟨t, ht, rfl⟩ := hsurj t' ht'
    obtain ⟨m, σ, h1, h2, -⟩ := full t ht y hy
    exact ⟨m, σ, h1, h2⟩
  · set S := stopSet w s.opp (s.select 0 (-1)) u with hS
    have hA : c.run (c.firstTime S) ∈ S := (N63_5Fin.law_iff hu h.ban fun s => (h.sheet s).simple).1 h.law s
    have hTI : c.firstTime S ∈ Icc (0 : ℝ) 1 := N56_9Fin.firstTime_mem_I c S
    have h3 : c.firstTime S ≠ 0 := fun h0 => N56_9Fin.zero_nmem hu (by rw [h0, H.start] at hA; exact hA)
    have h4 : c.firstTime S ≠ 1 := fun h0 => N56_9Fin.pole_nmem hu (by rw [h0, H.fin] at hA; exact hA)
    have hT : c.firstTime S ∈ Ioo (0 : ℝ) 1 := ⟨hTI.1.lt_of_ne h3.symm, hTI.2.lt_of_ne h4⟩
    have stop : ∀ t ∈ Ioo (0 : ℝ) 1, c.run t ∈ S ↔ Weak u s (c.run t) := fun t ht =>
      ⟨N67_1Fin.weak_of hu (hsub t (Ioo_subset_Icc_self ht)) (N67_1Fin.ne_of_start H.simple H.start t ⟨ht.1, ht.2.le⟩), fun hw =>
        N67_1Fin.stop_mem hw fun y hy hm => H.miss t (Ioo_subset_Icc_self ht) (by rw [hy, hc y hm]; exact congrArg pt Complex.ofReal_zero)⟩
    refine ⟨φ (c.firstTime S), ⟨hin hT, fun t' ht' hle y hy _ => ?_, ?_⟩, ?_⟩
    · obtain ⟨t, ht, rfl⟩ := hsurj t' ht'
      have htI := Ioo_subset_Icc_self ht
      obtain ⟨m, σ, h1, h2, h5⟩ := full t ht y hy
      refine ⟨m, σ, h1, h2, ?_⟩
      rw [← weak_iff hu (hsub t htI) (N67_1Fin.ne_of_start H.simple H.start t ⟨ht.1, ht.2.le⟩) ((hrun t htI).symm.trans hy) h5, ← stop t ht]
      have hle' : t ≤ c.firstTime S := (hφs.le_iff_le htI hTI).1 hle
      constructor
      · intro e; rw [hφs.injOn htI hTI e]; exact hA
      · intro hs; rw [le_antisymm hle' (N63_5Fin.first_le htI hs)]
    · obtain ⟨ζ, y, -, h5, -⟩ := (stop _ hT).1 hA
      exact fun _ => ⟨y, (hrun _ hTI).trans h5⟩
    · have hp : (outBank K w u g s).part 0 (φ (c.firstTime S)) = (c.part 0 (c.firstTime S)).map (coverOut u) := by
        have := hφ.part 0 (c.firstTime S) le_rfl hTI.1 hTI.2
        rwa [hφ.zero] at this
      refine Eq.trans ?_ hp.symm
      have ha : stoppedArm K w u g s = (c.part 0 (c.firstTime S)).map (coverIn u) := N56_9Fin.arm_eq hu (h.ban s) h.law
      rw [ha]
      exact N67_1Fin.map_map' ((h.ban s).cont.mono (N67_1Fin.part_sub le_rfl hTI.1 hTI.2)) N67_1Fin.ex_cont.continuousOn

end MoT.Num.N24_8
