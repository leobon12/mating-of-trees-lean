import MoT.S22G6BC
import MoT.S22G6CB
import MoT.S22G6CC
import MoT.S22G6CE
import MoT.S22G6CF

/-!
# 22.G6c, part G: the chart of the future at time one, for one sample

`chart_sample` puts the parts together: the hull is that of the capacity time `s` of the quantum time `1`; the centred map up to a dilation is the change of chart
(part D), so the field at time one is the rest of the field (part E); and each bank point beyond the hull is visited at a record time after `1`, which is a record
of the half at `1` as well, so its two lengths differ by `Z^i_1` (part F takes the limit at the end of the support interval).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open MoT.Sfc MoT.SkB MoT.S22G6B
open IGBlueprint.Lib.N33_1FinHo (Full gm gm_zero)
open MoT.S29N0 (rest)

namespace MoT.S22G6C

variable {γ : ℝ} {g : PlaneField} {c : Contour}

theorem coord_sub (i : Side) (p q : ℝ × ℝ) : coord i (p - q) = coord i p - coord i q := by
  cases i <;> simp [coord, Side.select]

theorem halfZ_right (z : ℝ → ℝ × ℝ) (t : ℝ) (i : Side) (u : ℝ) : halfZ z t .right i u = coord i (z (t + u)) - coord i (z t) := by
  unfold halfZ; rw [coord_sub]; simp [Side.sign]

/-- A bank point of the half with one bead, at a positive time. -/
theorem onBank_one {t l : ℝ} {p : Dec hWin 1} {V : ℕ → Region} {b : ℕ → ℝ → Sph} (hT : beadTimes c t .right (V 0) = Ici 0) {i : Side} {u y : ℝ}
    (hu : 0 < u) (h : OnBank γ c t .right (one l p) V b (bankOf .right i) u y) :
    ∃ X, 0 < X ∧ b 0 u = realPt (i.sign * X) ∧ bankLen γ p.1 i (Ioc 0 X) = ENNReal.ofReal y := by
  have hb : bankOf .right i = i := by simp [bankOf, Side.select]
  rw [hb] at h
  have hi : u ∈ interior (beadTimes c t .right (V 0)) := by rw [hT, interior_Ici]; exact hu
  rcases h.2 with ⟨n, X, h1, -, h3, h4, h5⟩ | ⟨h1, -⟩
  · have hn : n = 0 := by
      by_contra hn
      simp [one, hn] at h1
    subst hn
    refine ⟨X, h3, h4, ?_⟩
    have e : forget (one l p) = forget (oneBead l p.1 (p.2 0)) := by
      funext n
      by_cases hn : n = 0 <;> simp [forget, RawChain.map, one, oneBead, hn]
    rw [e, bankPos_one] at h5
    exact h5
  · exact absurd hi (h1 0 rfl)

/-- **The chart of the future at time one, for one sample.** -/
theorem chart_sample (hk : γ ^ 2 ≤ 2) {h₀ : HField} {a : Stage} {l₀ l₁ : ℝ} {p₁ : Dec hWin 1} {V V' : ℕ → Region} {F F' : ℕ → SphereMap}
    {b b' : ℕ → ℝ → Sph} {Z : ℝ → ℝ × ℝ}
    (hL : HalfLift γ g c 0 .right (one l₀ (h₀, fun _ => a.path)) V F b) (hR : HalfRead γ g c 0 .right (one l₀ (h₀, fun _ => a.path)) V b)
    (hL' : HalfLift γ g c 1 .right (one l₁ p₁) V' F' b') (hR' : HalfRead γ g c 1 .right (one l₁ p₁) V' b')
    (hη : Continuous c.η) (hA : planeArea γ g = volume.map c.η) (hM : planeArea γ g {z | (c.η ⁻¹' {z}).Nontrivial} = 0) (hc : ContourFacts c)
    (h : Full a) (hq : ∀ q : ℚ, a.path.visits (realPt q) = 1) (hZ0 : Z 0 = 0) (hZc : Continuous Z) (hrec : Records γ h₀ (b 0) Z)
    (hrec1 : ∀ i u, IsRecord (halfZ Z 1 .right i) u → OnBank γ c 1 .right (one l₁ p₁) V' b' (bankOf .right i) u (-halfZ Z 1 .right i u))
    (G₀ : ∀ i : Side, Sk04.Grows fun x => bankLen γ h₀ i (Ioc 0 x)) (G₁ : ∀ i : Side, Sk04.Grows fun x => bankLen γ p₁.1 i (Ioc 0 x)) :
    let A := Sk22.quantumHull γ h₀ a.toDrive 1
    let φ := a.toDrive.centered (Sk22.chordTime γ h₀ a.toDrive 1)
    ∃ r α β : ℝ, 0 < r ∧ α ≤ 0 ∧ 0 ≤ β ∧ Sk22.IsSupport A φ α β ∧
      restrictField (win (QuantumZipper.H \ A)) h₀ = chg γ (win (QuantumZipper.H \ A)) (fun z => r * φ z) p₁.1 ∧
      bankLen γ p₁.1 .left (Ioc 0 (r * -α)) = ENNReal.ofReal (coord .left (Z 1) + Sk22.runDepth Z .left 1) ∧
      bankLen γ p₁.1 .right (Ioc 0 (r * β)) = ENNReal.ofReal (coord .right (Z 1) + Sk22.runDepth Z .right 1) := by
  obtain ⟨-, T⟩ := timed_of (l := l₀) hk hL hR hη hA hM
  have H₀ := half_chart hk hL hR
  have H₁ := half_chart hk hL' hR'
  obtain ⟨s, hs⟩ := T.to_cap h.nice zero_le_one
  have ht := T.time_eq h zero_le_one hs
  have hd := drives h.nice
  have hs0 : 0 < s := by
    refine pos_iff_ne_zero.2 fun e => ?_
    have h1 := T.area_hull h zero_le_one hs
    have h2 : a.toDrive.hull s = ∅ := by rw [e]; exact QuantumZipper.RS.fwdHull_zero_eq_empty (N33_1Fin.real_cont h.nice)
    rw [h2, measure_empty] at h1
    simp at h1
  obtain ⟨r, hr, hdil⟩ := chart_dil T h hs H₀ H₁ hc
  obtain ⟨α, β, G, k1, k2, k3, k4⟩ := support_ends (N33_1Fin.real_cont h.nice) (N33_1Fin.real_zero h.nice) (NNReal.coe_pos.2 hs0)
  have k2 : EqOn G (a.toDrive.centered s) (rest a s) := k2
  -- the length on each side
  have side : ∀ i : Side, 0 ≤ endOf α β i ∧
      bankLen γ p₁.1 i (Ioc 0 (r * endOf α β i)) = ENNReal.ofReal (coord i (Z 1) + Sk22.runDepth Z i 1) := by
    intro i
    have hne : ∀ y : ℝ, 0 < y → i.sign * y ≠ 0 := fun y hy => by cases i <;> simp [Side.sign, hy.ne']
    have hm : 0 ≤ Sk22.runDepth Z i 1 := by
      have h1 : sInf ((fun s => coord i (Z s)) '' Icc 0 1) ≤ coord i (Z 0) :=
        csInf_le (isCompact_Icc.image ((coord_cont i).comp hZc)).bddBelow ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      have h2 : coord i (Z 0) = 0 := by rw [hZ0]; cases i <;> simp [coord, Side.select]
      unfold Sk22.runDepth; linarith
    refine bank_end (G₀ i) (G₁ i) (by simp) hr hm (k4 i) (fun y hy => ?_) (fun y hy hlt => ⟨hy, ?_⟩) fun y hy => ?_
    · exact (marks T h hq hZc hrec G₀ zero_le_one i hy.1).2 ((off_hull h hs hs0 (hne y hy.1)).1 hy.2)
    · exact (off_hull h hs hs0 (hne y hy)).2 ((marks T h hq hZc hrec G₀ zero_le_one i hy).1 hlt)
    · have hun := (off_hull h hs hs0 (hne y hy.1)).1 hy.2
      obtain ⟨hfin, v, v0, v1, v2, v3⟩ := hrec i y hy.1
      have hv : 1 < v := by
        by_contra hn
        exact hun ⟨v, ⟨v0, not_lt.1 hn⟩, v2⟩
      have h1 := link_real T h hs H₀ H₁ hc hdil k2 hy.2 (k3 _ hy.2).1 hv v2
      have hu : 0 < v - 1 := by linarith
      have hI : IsRecord (halfZ Z 1 .right i) (v - 1) := by
        refine ⟨hu.le, fun w hw => ?_⟩
        rw [halfZ_right, halfZ_right, add_sub_cancel]
        have := v1 (1 + w) ⟨by linarith [hw.1], by linarith [hw.2]⟩
        linarith
      obtain ⟨X, x1, x2, x3⟩ := onBank_one (beadTimes_one hk hR') hu (hrec1 i _ hI)
      rw [halfZ_right, add_sub_cancel, v3] at x3
      have hX : r * (i.sign * (G ((i.sign * y : ℝ) : ℂ)).re) = X := by
        have h2 : (r : ℂ) * G ((i.sign * y : ℝ) : ℂ) = ((i.sign * X : ℝ) : ℂ) := OnePoint.coe_injective (h1.symm.trans x2)
        have h3 := congrArg Complex.re h2
        rw [Complex.re_ofReal_mul, Complex.ofReal_re] at h3
        have h4 : i.sign * i.sign = 1 := by cases i <;> simp [Side.sign]
        calc r * (i.sign * (G ((i.sign * y : ℝ) : ℂ)).re) = i.sign * (r * (G ((i.sign * y : ℝ) : ℂ)).re) := by ring
          _ = X := by rw [h3, ← mul_assoc, h4, one_mul]
      refine ⟨hX ▸ x1, ?_⟩
      rw [hX, x3]; congr 1; ring
  intro A φ
  have hAe : A = a.toDrive.hull s := by show a.toDrive.hull _ = _; rw [ht]
  have hφe : φ = a.toDrive.centered s := by show a.toDrive.centered _ = _; rw [ht]
  obtain ⟨sl, sl'⟩ := side .left
  obtain ⟨sr, sr'⟩ := side .right
  rw [endOf_left] at sl sl'
  rw [endOf_right] at sr sr'
  rw [hAe, hφe]
  refine ⟨r, α, β, hr, by linarith, sr, k1, ?_, sl', sr'⟩
  exact field_rest H₀ H₁ h (image_rest T h hs H₀ hc) hdil ((hL.entry 0 _ _ rfl).2.field) ((hL'.entry 0 _ _ rfl).2.field) (trans_conf T h hs H₀ H₁ hc)

end MoT.S22G6C
