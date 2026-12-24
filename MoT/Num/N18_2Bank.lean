import MoT.Num.N18_2Lift
import IGBlueprint.Lib.N66_1FinRRay
import IGBlueprint.Lib.N72_7FinAbtGlu
import IGBlueprint.Lib.N53_3FinRdA
import IGBlueprint.Lib.N46_3FinRdXRes

/-!
# 18.2: the offset is read on both banks of every arc

`IGBlueprint.Lib.N66_1Fin.ray_seat`: almost surely every ray of the family has its heights in all side charts at every time.
`bankOffset_of_seats`: these local readings give the reading along the whole diameter of any chart of an arc.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N18_2

open IGBlueprint.Lib
open IGBlueprint.Lib.N62_8Fin (SideChart Banked bankHeight base cap_pts)
open IGBlueprint.Lib.N66_1Fin (Seat ray_seat cont_inv)
open IGBlueprint.Lib.N53_3Fin.Rd (RdAt HB HB_pts HB_le hb restr)

variable {k r x : ℝ} {h : PlaneField} {F : ℂ → ℂ} {L : ℂ → ℂ → ℝ} {α : ℂ → ℝ}

theorem norm_shift {ρ : ℝ} (hρ : ρ ≤ r - |x|) {z : ℂ} (hz : ‖z‖ < ρ) : ‖(x : ℂ) + z‖ < r := by
  have h1 := norm_add_le (x : ℂ) z
  rw [Complex.norm_real, Real.norm_eq_abs] at h1
  linarith

/-- A value in the half disc of the chart moved to `x` is a value near `x`. -/
theorem value_at (hx : |x| < r) (hd : DifferentiableOn ℂ F (ball 0 r ∩ H)) (hi : InjOn F (ball 0 r ∩ H)) (hα : ContinuousOn α (ball 0 r ∩ H))
    {ρ v : ℝ} (hρ : 0 < ρ) (hρr : ρ ≤ r - |x|)
    (hv : boundaryValue (coordField (hCap ρ) (fun z => F (x + z)) (fun z => α (x + z)) (chi k) h) (Ioo (-ρ) ρ) v) :
    ∃ ε > 0, boundaryValue (coordField (win (ball 0 r ∩ H)) F α (chi k) h) (Ioo (x - ε) (x + ε)) v := by
  have hm : MapsTo (fun z : ℂ => (x : ℂ) + z) (hb 0 ρ) (ball 0 r ∩ H) := fun z hz => by
    refine ⟨mem_ball_zero_iff.2 (norm_shift hρr (by simpa using hz.1)), ?_⟩
    have h2 : 0 < z.im := hz.2
    show 0 < ((x : ℂ) + z).im
    simpa using h2
  have hW : hCap ρ = HB 0 ρ := by
    unfold hCap HB win; congr 2
    unfold halfDisk hb; rw [inter_comm, Complex.ofReal_zero]
  have h0 : RdAt h (fun z => F (x + z)) (fun z => -chi k * α (x + z)) 0 v := by
    refine ⟨ρ, hρ, hd.comp (by fun_prop) hm, fun z hz w hw e => add_left_cancel (hi (hm hz) (hm hw) e), fun _ _ => mem_univ _,
      continuousOn_const.mul (hα.comp (by fun_prop) hm), ?_⟩
    rw [hW] at hv; rw [zero_sub, zero_add]; exact hv
  have h1 := h0.germ (x := x) (κ := fun z => z - x) (R := 1) (γ := fun _ => 0) (c := 0) one_pos ⟨by fun_prop, fun t _ => by simp⟩
    (fun z hz => by have : 0 < z.im := hz.2; simpa using this) (fun z _ hz => by simpa using hz) (by simp) (by simp)
    continuousOn_const fun _ _ => rfl
  rw [add_zero] at h1
  obtain ⟨ε, hε, -, -, -, -, h2⟩ := (h1.congr (f' := F) (g' := fun z => -chi k * α z) one_pos (fun z _ => by simp) (fun z _ => by simp)).small
    (show 0 < r - |x| by linarith)
  refine ⟨ε, hε.1, ?_⟩
  have hO : IsOpen (ball (0 : ℂ) r ∩ H) := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hP : points (win (ball (0 : ℂ) r ∩ H)) = ball (0 : ℂ) r ∩ H := hO.interior_eq
  have hle : HB x ε ≤ win (ball (0 : ℂ) r ∩ H) := fun z hz => by
    have h3 : z ∈ points (HB x ε) := hz
    show z ∈ points (win (ball (0 : ℂ) r ∩ H))
    rw [HB_pts] at h3
    rw [hP]
    refine ⟨mem_ball_zero_iff.2 ?_, h3.2⟩
    have h4 := norm_shift hε.2 (z := z - x) (by simpa [dist_eq_norm] using h3.1)
    simpa using h4
  refine N46_3Fin.RdX.bv_up hle ?_
  unfold coordField
  rw [restr hle (by rwa [hP]) (by rwa [hP]) (fun _ _ => mem_univ _) (by rw [hP]; exact continuousOn_const.mul hα)]
  exact h2

/-- **From the readings at all times of an arc to the reading in every chart of the arc.** -/
theorem bankOffset_of_seats {a : Passage} {s₁ s₂ : ℝ} (hI : Icc s₁ s₂ ⊆ a.I) (hc : ContinuousOn a.pos (Icc s₁ s₂))
    (hl : liftedSecants (Icc s₁ s₂) a.pos a.arg) (hs : ∀ s ∈ Icc s₁ s₂, Banked k h a s) (e : Side) :
    BankOffset k h a.pos (Icc s₁ s₂) a.arg e a.offset := by
  intro r F L α σ hr hFc hFi hFd hL hα hLα hσ hm hF hA
  have hinj : InjOn a.pos (Icc s₁ s₂) := fun u hu v hv huv => by
    rcases lt_trichotomy u v with h1 | h1 | h1
    · exact absurd (sub_eq_zero.2 huv.symm) (hl.2 (u, v) ⟨hu, hv, h1⟩).1
    · exact h1
    · exact absurd (sub_eq_zero.2 huv) (hl.2 (v, u) ⟨hv, hu, h1⟩).1
  have hbase : ∀ y ∈ Ioo (-r) r, (y : ℂ) ∈ halfBase r := fun y hy =>
    ⟨by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_lt.2 hy, by simp⟩
  have hσc : ContinuousOn σ (Ioo (-r) r) := by
    have h1 := cont_inv isCompact_Icc hc hinj
    have h2 : ContinuousOn (fun y : ℝ => F y) (Ioo (-r) r) := hFc.comp Complex.continuous_ofReal.continuousOn hbase
    refine (h1.comp h2 fun y hy => ⟨σ y, hσ hy, (hF y hy).symm⟩).congr fun y hy => ?_
    have h3 : a.pos (σ y) ∈ a.pos '' Icc s₁ s₂ := ⟨σ y, hσ hy, rfl⟩
    show σ y = Function.invFunOn a.pos (Icc s₁ s₂) (F y)
    rw [hF y hy]
    exact hinj (hσ hy) (Function.invFunOn_mem h3) (Function.invFunOn_eq h3).symm
  have hsub : ball (0 : ℂ) r ∩ H ⊆ halfBase r := fun z hz => ⟨mem_ball_zero_iff.1 hz.1, le_of_lt hz.2⟩
  refine N72_7Fin.Abt.bv_glue fun x hx => ?_
  have hx' : |x| < r := abs_lt.2 hx
  set q := r - |x| with hq
  have hq0 : 0 < q := by linarith
  have hB : MapsTo (fun z : ℂ => (x : ℂ) + z) (base q) (halfBase r) := fun z hz =>
    ⟨norm_shift le_rfl hz.2, by have := hz.1; simpa using this⟩
  have hD : MapsTo (fun z : ℂ => (x : ℂ) + z) (halfDisk q) (ball (0 : ℂ) r ∩ H) := fun z hz =>
    ⟨mem_ball_zero_iff.2 (norm_shift le_rfl (mem_ball_zero_iff.1 hz.2)), by
      have h2 : 0 < z.im := hz.1
      show 0 < ((x : ℂ) + z).im
      simpa using h2⟩
  have hJ : ∀ y ∈ Ioo (-q) q, x + y ∈ Ioo (-r) r := fun y hy => by
    have h1 := abs_add_le x y
    have h2 := abs_lt.2 hy
    exact abs_lt.1 (by linarith)
  have S : SideChart a e (σ x) q (fun z => F (x + z)) (fun z w => L (x + z) (x + w)) (fun z => α (x + z)) (fun y => σ (x + y)) := by
    refine ⟨hq0, hFc.comp (by fun_prop) hB, fun z hz w hw h1 => add_left_cancel (hFi (hB hz) (hB hw) h1), hFd.comp (by fun_prop) hD,
      ⟨?_, fun z hz w hw hzw => ?_⟩, fun z hz => ?_, by simp, hσc.comp (by fun_prop) hJ, fun y hy w hw hyw => ?_, fun y hy => ⟨hI (hσ (hJ y hy)), ?_⟩⟩
    · exact hL.1.comp (f := fun p : ℂ × ℂ => ((x : ℂ) + p.1, (x : ℂ) + p.2)) (by fun_prop) fun p hp =>
        ⟨hB hp.1, hB hp.2.1, fun e => hp.2.2 (add_left_cancel e)⟩
    · have h1 := hL.2 _ (hB hz) _ (hB hw) fun e => hzw (add_left_cancel e)
      rwa [add_sub_add_left_eq_sub] at h1
    · exact (hLα _ (hD hz)).comp (tendsto_nhdsWithin_iff.2 ⟨((continuous_const.add continuous_id).tendsto z).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with w hw using fun e => hw (add_left_cancel e)⟩)
    · have h1 := hm (hJ y hy) (hJ w hw) (by linarith)
      cases e <;> simpa [Side.opp, Side.sign] using h1
    · have := hF _ (hJ y hy)
      push_cast at this; exact this
  obtain ⟨ρ, hρ, hval⟩ := hs _ (hσ hx) _ _ _ _ _ _ S fun _ _ => mem_univ _
  have y0 : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨by linarith [hρ.1], hρ.1⟩
  have y1 : ρ / 2 ∈ Ioo (-ρ) ρ := ⟨by linarith [hρ.1], by linarith [hρ.1]⟩
  have hv := hval 0 y0 (ρ / 2) y1 (by linarith [hρ.1])
  have hin : ∀ y ∈ Ioo (-ρ) ρ, x + y ∈ Ioo (-r) r := fun y hy => hJ y ⟨by linarith [hy.1, hρ.2], by linarith [hy.2, hρ.2]⟩
  have hH : bankHeight k a e (fun z w => L (x + z) (x + w)) (fun y => σ (x + y)) 0 (ρ / 2) = e.sign * lam k + a.offset := by
    have h1 := hm (hin 0 y0) (hin _ y1) (by linarith [hρ.1])
    have hne : ((x + 0 : ℝ) : ℂ) ≠ ((x + ρ / 2 : ℝ) : ℂ) := fun h => by
      have := Complex.ofReal_injective h; linarith [hρ.1]
    unfold bankHeight
    dsimp only
    cases e
    · have h2 : σ (x + 0) < σ (x + ρ / 2) := by simpa [Side.sign] using h1
      have h3 := hA _ (hin 0 y0) _ (hin _ y1) h2
      rw [min_eq_left h2.le, max_eq_right h2.le, h3]
      push_cast; ring
    · have h2 : σ (x + ρ / 2) < σ (x + 0) := by simpa [Side.sign] using h1
      have h3 := hA _ (hin _ y1) _ (hin 0 y0) h2
      rw [min_eq_right h2.le, max_eq_left h2.le, h3, ← (hL.2 _ (hbase _ (hin 0 y0)) _ (hbase _ (hin _ y1)) hne).2]
      push_cast; ring
  rw [hH] at hv
  exact value_at hx' hFd (hFi.mono hsub) hα.1 hρ.1 hρ.2 hv

variable {Ω : Type} [MeasurableSpace Ω]

/-- **18.2, the reading on the banks.** One representative `h` of the field is used for all passages: on every simple arc of a walk on which the argument
of the passage is a continuous lift, the offset of the passage is read on both banks. -/
theorem n18_2_bank (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (z : ℕ → ℂ) (h : Ω → PlaneField) (X : Ω → ℕ × Side → Ray)
    (hX : WalkFamily (γ ^ 2) P z h X) :
    ∀ᵐ x ∂P, ∀ (q : ℕ × Side) (s₁ s₂ : ℝ), s₁ < s₂ →
      let a := walkPass (γ ^ 2) (z q.1) q.2 (X x q)
      liftedSecants (Icc s₁ s₂) a.pos a.arg → ∀ e, BankOffset (γ ^ 2) (h x) a.pos (Icc s₁ s₂) a.arg e a.offset := by
  have : Countable Side := Function.Injective.countable (f := fun s : Side => decide (s = Side.left))
    (by intro a b; cases a <;> cases b <;> simp)
  filter_upwards [ray_seat hX, Pf.S18_N1.n18_1 γ hγ P z h X hX] with x h1 h2 q s₁ s₂ _ a hl e
  have hI : ∀ s, s ∈ a.I := fun s => by
    obtain ⟨d, hd, h3, -⟩ := h2.1 q s
    exact h3 ⟨by linarith, by linarith⟩
  have hc : Continuous a.pos := continuous_iff_continuousAt.2 fun s => by
    obtain ⟨d, hd, -, h3, -⟩ := h2.1 q s
    exact h3.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  exact bankOffset_of_seats (fun s _ => hI s) hc.continuousOn hl (fun s _ => ((h1 q).2 s (hI s)).self_of_nhds.1) e

end MoT.Num.N18_2
