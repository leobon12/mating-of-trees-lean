import MoT.Num.N25_4Cut
import IGBlueprint.Lib.N48_5FinBdy
import IGBlueprint.Lib.N48_5FinExt
import IGBlueprint.Lib.N72_7FinAboFre
import IGBlueprint.Lib.N49_2FinMkrLnk

/-!
# 25.4: the side of the marked points in the chart of a small cut

`chart_points`: at a small cut, two boundary points `x < y` (coordinates at `0` after `z ↦ -1/z`) are the images of two real points `a < b` of the chart of the
plain filling. With the force on the left both are positive, and with the force on the right both are negative.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N25_4

open IGBlueprint.Lib.N33_1Fin (hd)
open IGBlueprint.Lib.N49_3Fin (Flow Free toH)
open IGBlueprint.Lib.N49_2Fin (FineR ix gq)
open IGBlueprint.Lib.N48_5Fin.Bdy (bA bA_strict bA_mem toH_bA)
open IGBlueprint.Lib.N51_3Fin (bd)
open IGBlueprint.Lib.N49_1Fin (cis_add cis_ne cis_neg)

/-! ### The chart of the cut on the real line -/

/-- The real point of the chart over the angle `2 φ` from the mark. -/
def rp (φ₀ φ : ℝ) : ℝ := Real.sin (φ - φ₀) / Real.sin φ

theorem rp_lt {φ₀ φ ψ : ℝ} (h₀ : φ₀ ∈ Ioo 0 π) (h1 : 0 < φ) (h2 : φ < ψ) (h3 : ψ < π) : rp φ₀ φ < rp φ₀ ψ := by
  have s1 := Real.sin_pos_of_pos_of_lt_pi h1 (h2.trans h3)
  have s2 := Real.sin_pos_of_pos_of_lt_pi (h1.trans h2) h3
  have s3 := Real.sin_pos_of_mem_Ioo h₀
  have s4 := Real.sin_pos_of_pos_of_lt_pi (sub_pos.2 h2) (by linarith)
  unfold rp
  rw [div_lt_div_iff₀ s1 s2]
  have e : Real.sin (ψ - φ₀) * Real.sin φ - Real.sin (φ - φ₀) * Real.sin ψ = Real.sin φ₀ * Real.sin (ψ - φ) := by
    rw [Real.sin_sub, Real.sin_sub, Real.sin_sub]; ring
  nlinarith [mul_pos s3 s4]

theorem rp_self (φ₀ : ℝ) : rp φ₀ φ₀ = 0 := by simp [rp]

theorem hd_rp {φ₀ φ : ℝ} (h₀ : φ₀ ∈ Ioo 0 π) (h : φ ∈ Ioo 0 π) : hd (cis φ₀) (rp φ₀ φ : ℝ) = cis (2 * φ) := by
  have s1 := (Real.sin_pos_of_mem_Ioo h).ne'
  have s3 := (Real.sin_pos_of_mem_Ioo h₀).ne'
  have c : star (cis φ₀) = cis (-φ₀) := N49_1Fin.conj_cis φ₀
  have e0 : ∀ x : ℝ, cis x = Real.cos x + Real.sin x * Complex.I := fun x => by
    unfold cis; rw [Complex.exp_mul_I]; push_cast; rfl
  have hne : ((rp φ₀ φ : ℝ) : ℂ) - star (cis φ₀) ≠ 0 := fun h' => by
    have := congrArg Complex.im h'
    rw [c, e0] at this
    simp at this
    exact s3 this
  unfold hd
  rw [div_eq_iff hne, c, e0, e0, e0]
  have hp : rp φ₀ φ * Real.sin φ = Real.sin φ * Real.cos φ₀ - Real.cos φ * Real.sin φ₀ := by
    unfold rp; rw [Real.sin_sub, div_mul_cancel₀ _ s1]
  rw [Real.cos_neg, Real.sin_neg, Real.cos_two_mul, Real.sin_two_mul]
  have h2 := Real.sin_sq_add_cos_sq φ
  generalize rp φ₀ φ = P at hp ⊢
  generalize Real.sin φ = S at hp h2 s1 ⊢
  generalize Real.cos φ = C at hp h2 ⊢
  generalize Real.sin φ₀ = a at hp ⊢
  generalize Real.cos φ₀ = b at hp ⊢
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    linear_combination 2 * S * hp - 2 * (P - b) * h2
  · simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im,
      Complex.sub_im, Complex.mul_im]
    linear_combination (-2) * C * hp

theorem f_rp {u : ℂ} {r : Radial} {i : ℕ} {t : ℝ≥0} (hs : (⟨u, r, i, t⟩ : OneCut).separated) {φ : ℝ} (hφ : φ ∈ Ioo 0 π) :
    (⟨u, r, i, t⟩ : OneCut).f (realPt (rp ((fullTurn - (r.V i t - r.W t)) / 2) φ)) = toH u (r.inv t (cis (r.V i t + 2 * φ))) := by
  have h₀ : (fullTurn - (r.V i t - r.W t)) / 2 ∈ Ioo 0 π := by
    have h1 : r.V i t - r.W t ∈ Ioo 0 (2 * π) := hs
    have h2 : fullTurn = 2 * π := rfl
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hv : cis ((fullTurn - (r.V i t - r.W t)) / 2) ∈ H := N49_1Fin.sin_pos' h₀
  show diskToHalf u (atInfinity (r.inv t) (atInfinity (fun z => cis (r.V i t) * z)
    (roundIn (cis ((fullTurn - (r.V i t - r.W t)) / 2)) (pt ((rp ((fullTurn - (r.V i t - r.W t)) / 2) φ : ℝ) : ℂ))))) = _
  rw [N47_2Fin.roundIn_pt hv (by simp), hd_rp h₀ hφ, cis_add]
  rfl

/-! ### The angles -/

variable {s : Side} {u : ℂ} {r : Radial}

/-- The mark flows. -/
theorem mark_flow (F : FineR s u r) (t : ℝ≥0) : Flow (fun x => r.W x.toNNReal) (fun x => r.V (ix s) x.toNNReal) t := by
  have hi := F.int t
  refine ⟨((F.cV _).comp continuous_real_toNNReal).continuousOn, hi, fun x hx => ?_, ?_⟩
  · have h1 := F.mark' hx.1
    have h2 := F.mark' (le_refl (0:ℝ))
    rw [intervalIntegral.integral_same, add_zero] at h2
    show r.V (ix s) x.toNNReal = r.V (ix s) (0:ℝ).toNNReal + _
    rw [h1, h2]; rfl
  · have := (F.free t).1
    rwa [ae_restrict_iff' measurableSet_Icc] at this

theorem free_small (F : FineR s u r) {a : ℝ} (ha : a ∈ Ioo (r.W 0) (r.W 0 + 2 * π)) : ∀ᶠ t in 𝓝 (0 : ℝ≥0), Free r.W t a := by
  have hw := F.whole
  have h0 : r.tip 0 = cis (r.W 0) := N20_2.radialTip_time_zero (hw.gen 0)
  have hne : r.tip 0 ≠ cis a := fun h => by
    rw [h0] at h
    have := N72_7Fin.Abo.cis_inj h (by rw [abs_lt]; constructor <;> linarith [ha.1, ha.2])
    linarith [ha.1]
  have hd0 : 0 < ‖cis a - r.tip 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  obtain ⟨t₀, ht₀, h1⟩ := (NNReal.nhds_zero_basis.mem_iff).1 (hw.tip_cont.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hne))
  set δ := min (1/2) (‖cis a - r.tip 0‖ / 4) with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
  filter_upwards [Iio_mem_nhds ht₀, N49_2Fin.dom_small hw hδ0 ((min_le_left _ _).trans_lt (by norm_num))] with t ht h2
  refine ⟨fun x hx => h1 (hx.trans_lt ht), ?_⟩
  have hO : IsOpen {z : ℂ | 2 * δ < ‖z - r.tip 0‖} := isOpen_lt continuous_const (by fun_prop)
  have hm : cis a ∈ {z : ℂ | 2 * δ < ‖z - r.tip 0‖} := by
    show 2 * δ < ‖cis a - r.tip 0‖
    have := min_le_right (1/2) (‖cis a - r.tip 0‖ / 4)
    linarith
  have hc : cis a ∈ closure D := by
    rw [show D = Metric.ball (0:ℂ) 1 from rfl, closure_ball _ one_ne_zero, mem_closedBall_zero_iff, N20_2.norm_cis']
  exact closure_mono (fun z hz => h2 z hz.2 hz.1) (hO.inter_closure ⟨hm, hc⟩)

/-- **The marked points in the chart of a small cut.** -/
theorem chart_points (F : FineR s u r) (hA : N23_1Fin.AllGen r.W) (hu : u ∈ H) {x y : ℝ} (hxy : x < y) :
    ∀ᶠ t in 𝓝 (0 : ℝ≥0), (⟨u, r, ix s, t⟩ : OneCut).separated → ∃ a b : ℝ, s.select (0 < a ∧ a < b) (a < b ∧ b < 0) ∧
      (⟨u, r, ix s, t⟩ : OneCut).f (realPt a) = bd x ∧ (⟨u, r, ix s, t⟩ : OneCut).f (realPt b) = bd y := by
  have hm : ∀ z, bA u z ∈ Ioo (r.W 0) (r.W 0 + 2 * π) := fun z => by
    have := bA_mem hu z
    rw [F.start]; exact ⟨by linarith [this.1], by linarith [this.2]⟩
  have hV0 : r.V (ix s) 0 = r.W 0 + s.select (2 * π) 0 := by
    rw [F.mark, F.start, show cotInt (gq (ix s) r) 0 = 0 from intervalIntegral.integral_same, add_zero]
  filter_upwards [free_small F (hm (x - 1)), free_small F (hm x), free_small F (hm y), free_small F (hm (y + 1))] with t f0 f1 f2 f3 hs
  obtain ⟨θ0, a0, b0, c0, d0⟩ := N72_7Fin.Abo.free_line hA (hm _) f0
  obtain ⟨θ1, a1, b1, c1, d1⟩ := N72_7Fin.Abo.free_line hA (hm _) f1
  obtain ⟨θ2, a2, b2, c2, d2⟩ := N72_7Fin.Abo.free_line hA (hm _) f2
  obtain ⟨θ3, a3, b3, c3, d3⟩ := N72_7Fin.Abo.free_line hA (hm _) f3
  have htt : (t : ℝ) ∈ Icc (0 : ℝ) t := ⟨t.2, le_rfl⟩
  have ord : ∀ {z z' : ℝ} {θ θ' : ℝ → ℝ}, z < z' → θ 0 = bA u z → θ' 0 = bA u z' → Flow (fun x => r.W x.toNNReal) θ t →
      Flow (fun x => r.W x.toNNReal) θ' t → radialInv r.W t (cis (θ t)) = cis (bA u z) → radialInv r.W t (cis (θ' t)) = cis (bA u z') → θ t < θ' t := by
    intro z z' θ θ' hz h1 h2 h3 h4 h5 h6
    have h7 := bA_strict hu hz
    refine lt_of_le_of_ne (N48_5Fin.Ext.flow_le h3 h4 (by rw [h1, h2]; exact h7.le) htt) fun e => h7.ne ?_
    refine N72_7Fin.Abo.cis_inj (by rw [← h5, ← h6, e]) (abs_lt.2 ⟨?_, ?_⟩) <;> linarith [(hm z).1, (hm z).2, (hm z').1, (hm z').2]
  have o0 := ord (by linarith) a0 a1 b0 b1 d0 d1
  have o1 := ord hxy a1 a2 b1 b2 d1 d2
  have o2 := ord (by linarith) a2 a3 b2 b3 d2 d3
  have mf := mark_flow F t
  have hWt : (t : ℝ).toNNReal = t := Real.toNNReal_coe
  have e1 := c1 t htt
  have e2 := c2 t htt
  rw [hWt] at e1 e2
  have hsep : r.V (ix s) t - r.W t ∈ Ioo 0 (2 * π) := hs
  have hft : fullTurn = 2 * π := rfl
  have h₀ : (fullTurn - (r.V (ix s) t - r.W t)) / 2 ∈ Ioo 0 π := by
    rw [hft]; exact ⟨by linarith [hsep.2], by linarith [hsep.1]⟩
  have pull : ∀ {z φ : ℝ} {θ : ℝ → ℝ}, radialInv r.W t (cis (θ t)) = cis (bA u z) → φ ∈ Ioo 0 π → cis (r.V (ix s) t + 2 * φ) = cis (θ t) →
      (⟨u, r, ix s, t⟩ : OneCut).f (realPt (rp ((fullTurn - (r.V (ix s) t - r.W t)) / 2) φ)) = bd z := by
    intro z φ θ h1 h2 h3
    rw [f_rp hs h2, h3, show r.inv t (cis (θ t)) = _ from h1]
    exact toH_bA hu z
  cases s with
  | left =>
    have hV : θ3 t ≤ r.V (ix .left) t := by
      have h1 := N48_5Fin.Ext.flow_le b3 mf (by
        show θ3 0 ≤ r.V (ix .left) (0:ℝ).toNNReal
        rw [a3, Real.toNNReal_zero, hV0]; exact (hm _).2.le) htt
      rwa [hWt] at h1
    have g : ∀ θ : ℝ → ℝ, cis (r.V (ix .left) t + 2 * ((θ t - r.V (ix .left) t) / 2 + π)) = cis (θ t) := fun θ => by
      rw [show r.V (ix .left) t + 2 * ((θ t - r.V (ix .left) t) / 2 + π) = θ t + 2 * π by ring, cis_add, N49_1Fin.cis_two_pi, mul_one]
    refine ⟨_, _, ⟨?_, ?_⟩, pull d1 ⟨?_, ?_⟩ (g θ1), pull d2 ⟨?_, ?_⟩ (g θ2)⟩
    · rw [← rp_self ((fullTurn - (r.V (ix .left) t - r.W t)) / 2)]
      exact rp_lt h₀ h₀.1 (by rw [hft]; linarith [e1.1]) (by linarith)
    · exact rp_lt h₀ (by linarith [e1.1, hsep.2]) (by linarith) (by linarith)
    all_goals linarith [e1.1, e2.1, hsep.2]
  | right =>
    have hV : r.V (ix .right) t ≤ θ0 t := by
      have h1 := N48_5Fin.Ext.flow_le mf b0 (by
        show r.V (ix .right) (0:ℝ).toNNReal ≤ θ0 0
        rw [a0, Real.toNNReal_zero, hV0]; show r.W 0 + 0 ≤ _; linarith [(hm (x - 1)).1]) htt
      rwa [hWt] at h1
    have g : ∀ θ : ℝ → ℝ, cis (r.V (ix .right) t + 2 * ((θ t - r.V (ix .right) t) / 2)) = cis (θ t) := fun θ => by
      congr 1; ring
    refine ⟨_, _, ⟨?_, ?_⟩, pull d1 ⟨?_, ?_⟩ (g θ1), pull d2 ⟨?_, ?_⟩ (g θ2)⟩
    · exact rp_lt h₀ (by linarith) (by linarith) (by linarith [e2.2, hsep.1])
    · rw [← rp_self ((fullTurn - (r.V (ix .right) t - r.W t)) / 2)]
      exact rp_lt h₀ (by linarith) (by rw [hft]; linarith [e2.2]) h₀.2
    all_goals linarith [e1.2, e2.2, hsep.1]

end MoT.Num.N25_4
