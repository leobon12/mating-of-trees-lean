import QuantumZipper.Proofs.Complex.BasicsMontel
import QuantumZipper.Proofs.Complex.BasicsHurwitz
import QuantumZipper.Proofs.Complex.BasicsReflection
import QuantumZipper.Proofs.Complex.BasicsCayley
import QuantumZipper.Proofs.Complex.BasicsUnivalent
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.OpenMapping

/-!
# 24.L2, tools: reflection in the circle, convergence of bounded families, a maximum principle

`differentiableOn_refl` (Schwarz reflection in the circle, read in half-plane coordinates near each point), `vitali` (a uniformly
bounded holomorphic family which converges on an open part converges locally uniformly) and `norm_le_one_of_boundary` (bounded,
and at most one in the limit at every boundary point but one).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex
open scoped ComplexConjugate

namespace MoT.Pf.S24_L2

open QuantumZipper QuantumZipper.CA

/-! ### Reflection in the circle -/

/-- `h` continued across the unit circle by reflection. -/
def refl (h : ℂ → ℂ) (z : ℂ) : ℂ := if ‖z‖ ≤ 1 then h z else (conj (h (conj z)⁻¹))⁻¹

/-- `cay a` exchanges `a` and `0`; with `‖a‖ = 1` it takes the disk to the upper half plane. -/
def cay (a z : ℂ) : ℂ := I * ((a - z) / (a + z))

/-- The inverse of `cay a`. -/
def icay (a w : ℂ) : ℂ := a * ((I - w) / (I + w))

theorem I_add_ne {w : ℂ} (hw : ‖w‖ < 1) : I + w ≠ 0 := fun h => by
  have : w = -I := by linear_combination h
  rw [this, norm_neg, norm_I] at hw
  exact lt_irrefl _ hw

theorem I_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : I - w ≠ 0 := fun h => by
  have : w = I := by linear_combination -h
  rw [this, norm_I] at hw
  exact lt_irrefl _ hw

theorem add_ne_of_near {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b - a‖ < 1) : a + b ≠ 0 := fun h => by
  have : b - a = -(2 * a) := by linear_combination h
  rw [this, norm_neg, norm_mul, ha] at hb
  norm_num at hb

theorem cay_icay {a w : ℂ} (ha : a ≠ 0) (hw : I + w ≠ 0) : cay a (icay a w) = w := by
  have h1 : a + icay a w = a * (2 * I) / (I + w) := by
    unfold icay; field_simp; ring
  have h2 : a - icay a w = a * (2 * w) / (I + w) := by
    unfold icay; field_simp; ring
  rw [cay, h1, h2]
  field_simp

theorem icay_cay {a z : ℂ} (ha : a ≠ 0) (hz : a + z ≠ 0) : icay a (cay a z) = z := by
  have h1 : I + cay a z = I * (2 * a) / (a + z) := by
    unfold cay; field_simp; ring
  have h2 : I - cay a z = I * (2 * z) / (a + z) := by
    unfold cay; field_simp; ring
  rw [icay, h1, h2]
  field_simp

theorem cay_self (a : ℂ) : cay a a = 0 := by simp [cay]

theorem icay_zero (a : ℂ) : icay a 0 = a := by
  rw [icay, sub_zero, add_zero, div_self I_ne_zero, mul_one]

theorem im_cay {a z : ℂ} (ha : ‖a‖ = 1) : (cay a z).im = (1 - ‖z‖ ^ 2) / normSq (a + z) := by
  have h1 : normSq a = 1 := by rw [normSq_eq_norm_sq, ha, one_pow]
  rw [normSq_apply] at h1
  rw [← normSq_eq_norm_sq, cay, I_mul_im, div_re, ← add_div]
  congr 1
  rw [normSq_apply z]
  simp only [add_re, sub_re, add_im, sub_im]
  linear_combination h1

theorem reflect_icay {a w : ℂ} (ha : ‖a‖ = 1) (hw : ‖w‖ < 1) : (conj (icay a w))⁻¹ = icay a (conj w) := by
  have h1 : a * conj a = 1 := by rw [mul_conj', ha]; norm_num
  have h2 : (conj a)⁻¹ = a := inv_eq_of_mul_eq_one_left h1
  have h3 : conj (icay a w) = conj a * ((-I - conj w) / (-I + conj w)) := by
    simp [icay, map_div₀]
  rw [h3, mul_inv, h2, inv_div, icay]
  congr 1
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

theorem differentiableAt_cay {a z : ℂ} (hz : a + z ≠ 0) : DifferentiableAt ℂ (cay a) z := by
  unfold cay
  exact (((differentiableAt_const a).sub differentiableAt_id).div
    ((differentiableAt_const a).add differentiableAt_id) hz).const_mul I

theorem differentiableAt_icay {a w : ℂ} (hw : I + w ≠ 0) : DifferentiableAt ℂ (icay a) w := by
  unfold icay
  exact (((differentiableAt_const I).sub differentiableAt_id).div
    ((differentiableAt_const I).add differentiableAt_id) hw).const_mul a

theorem reflect_mem {x z : ℂ} {r : ℝ} (hx : ‖x‖ = 1) (hz : z ∈ ball x r) (h1 : 1 ≤ ‖z‖) :
    (conj z)⁻¹ ∈ ball x r := by
  have hz0 : z ≠ 0 := norm_pos_iff.1 (one_pos.trans_le h1)
  have hcz : conj z ≠ 0 := (map_ne_zero _).2 hz0
  have hxx : x * conj x = 1 := by rw [mul_conj', hx]; norm_num
  have e : (conj z)⁻¹ - x = x * conj (x - z) / conj z := by
    rw [eq_div_iff hcz, map_sub, sub_mul, inv_mul_cancel₀ hcz]
    linear_combination -hxx
  rw [mem_ball, dist_eq_norm] at hz ⊢
  rw [e, norm_div, norm_mul, hx, one_mul, norm_conj, norm_conj, norm_sub_rev]
  exact (div_le_self (norm_nonneg _) h1).trans_lt hz

/-- **Reflection in the circle**: a map holomorphic on the disk side near `x`, continuous and without zeros up to the circle, and
unimodular on it, continues holomorphically by reflection. -/
theorem differentiableOn_refl {h : ℂ → ℂ} {x : ℂ} {r : ℝ} (hx : ‖x‖ = 1)
    (hd : DifferentiableOn ℂ h (ball 0 1 ∩ ball x r)) (hc : ContinuousOn h (closedBall 0 1 ∩ ball x r))
    (hu : ∀ z ∈ ball x r, ‖z‖ = 1 → ‖h z‖ = 1) (h0 : ∀ z ∈ closedBall 0 1 ∩ ball x r, h z ≠ 0) :
    DifferentiableOn ℂ (refl h) (ball x r) := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hopen : IsOpen (ball (0 : ℂ) 1 ∩ ball x r) := isOpen_ball.inter isOpen_ball
  rcases lt_trichotomy ‖z₀‖ 1 with hlt | heq | hgt
  · have hmem : z₀ ∈ ball (0 : ℂ) 1 ∩ ball x r := ⟨mem_ball_zero_iff.2 hlt, hz₀⟩
    refine (hd.differentiableAt (hopen.mem_nhds hmem)).congr_of_eventuallyEq ?_
    filter_upwards [hopen.mem_nhds hmem] with z hz
    exact ite_eq_left (mem_ball_zero_iff.1 hz.1).le
  swap
  · have hz00 : z₀ ≠ 0 := norm_pos_iff.1 (one_pos.trans hgt)
    have hmem : (conj z₀)⁻¹ ∈ ball (0 : ℂ) 1 ∩ ball x r := by
      refine ⟨?_, reflect_mem hx hz₀ hgt.le⟩
      rw [mem_ball_zero_iff, norm_inv, norm_conj]
      exact inv_lt_one_of_one_lt₀ hgt
    have h1 : DifferentiableAt ℂ (conj ∘ h ∘ conj) z₀⁻¹ := by
      have h2 := (hd.differentiableAt (hopen.mem_nhds hmem)).conj_conj
      rwa [map_inv₀, conj_conj] at h2
    have h3 : DifferentiableAt ℂ (fun z => ((conj ∘ h ∘ conj) z⁻¹)⁻¹) z₀ := by
      refine (h1.comp z₀ (differentiableAt_inv hz00)).inv ?_
      simp only [Function.comp_apply, map_inv₀]
      exact (map_ne_zero _).2 (h0 _ ⟨ball_subset_closedBall hmem.1, hmem.2⟩)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hgt] with z hz
    simp only [refl, ite_eq_right (not_le.2 hz), Function.comp_apply, map_inv₀]
  · have hz0mem : z₀ ∈ closedBall (0 : ℂ) 1 ∩ ball x r := ⟨mem_closedBall_zero_iff.2 heq.le, hz₀⟩
    set u := h z₀ with hu_def
    have hu1 : ‖u‖ = 1 := hu z₀ hz₀ heq
    have hu0 : u ≠ 0 := norm_pos_iff.1 (hu1 ▸ one_pos)
    have hz00 : z₀ ≠ 0 := norm_pos_iff.1 (heq ▸ one_pos)
    have h2z : z₀ + z₀ ≠ 0 := add_ne_of_near heq (by simp)
    obtain ⟨d, hd0, hdh⟩ : ∃ d > 0, ∀ z ∈ closedBall (0 : ℂ) 1, dist z z₀ < d → z ∈ ball x r ∧ ‖h z - u‖ < 1 := by
      obtain ⟨d1, hd1, hd1s⟩ := Metric.isOpen_iff.1 isOpen_ball z₀ hz₀
      obtain ⟨d2, hd2, hd2s⟩ := Metric.continuousWithinAt_iff.1 (hc z₀ hz0mem) 1 one_pos
      refine ⟨min d1 d2, lt_min hd1 hd2, fun z hz hzd => ?_⟩
      have hzr : z ∈ ball x r := hd1s (mem_ball.2 (hzd.trans_le (min_le_left _ _)))
      refine ⟨hzr, ?_⟩
      have := hd2s ⟨hz, hzr⟩ (hzd.trans_le (min_le_right _ _))
      rwa [dist_eq_norm] at this
    obtain ⟨ρ0, hρ0, hρ1, hρs⟩ : ∃ ρ0 > 0, ρ0 ≤ 1 / 2 ∧ ∀ w : ℂ, ‖w‖ < ρ0 → dist (icay z₀ w) z₀ < d := by
      have h1 : ContinuousAt (icay z₀) 0 := (differentiableAt_icay (by simp [I_ne_zero])).continuousAt
      obtain ⟨e, he, hes⟩ := Metric.continuousAt_iff.1 h1 d hd0
      refine ⟨min e (1 / 2), lt_min he (by norm_num), min_le_right _ _, fun w hw => ?_⟩
      have := hes (x := w) (by rw [dist_zero_right]; exact hw.trans_le (min_le_left _ _))
      rwa [icay_zero] at this
    set g : ℂ → ℂ := fun w => cay u (h (icay z₀ w)) with hg
    have hb : ∀ w ∈ ball ((0 : ℝ) : ℂ) ρ0, ‖w‖ < 1 ∧ I + w ≠ 0 ∧ dist (icay z₀ w) z₀ < d := by
      intro w hw
      rw [ofReal_zero, mem_ball_zero_iff] at hw
      have h1 : ‖w‖ < 1 := by linarith
      exact ⟨h1, I_add_ne h1, hρs w hw⟩
    have hnorm : ∀ w ∈ ball ((0 : ℝ) : ℂ) ρ0, 0 ≤ w.im → icay z₀ w ∈ closedBall (0 : ℂ) 1 := by
      intro w hw him
      obtain ⟨_, hI, _⟩ := hb w hw
      have h1 := im_cay (z := icay z₀ w) heq
      rw [cay_icay hz00 hI] at h1
      have h2 : z₀ + icay z₀ w ≠ 0 := by
        intro hcon
        have : z₀ * (2 * I) / (I + w) = 0 := by
          rw [← hcon]; unfold icay; field_simp; ring
        simp [hz00, hI, I_ne_zero] at this
      have h3 : 0 < normSq (z₀ + icay z₀ w) := normSq_pos.2 h2
      rw [h1, le_div_iff₀ h3, zero_mul] at him
      rw [mem_closedBall_zero_iff]
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 (by linarith)
    have hstrict : ∀ w ∈ ball ((0 : ℝ) : ℂ) ρ0, 0 < w.im → icay z₀ w ∈ ball (0 : ℂ) 1 := by
      intro w hw him
      have h0' := mem_closedBall_zero_iff.1 (hnorm w hw him.le)
      refine mem_ball_zero_iff.2 (lt_of_le_of_ne h0' fun hcon => ?_)
      have h1 := im_cay (z := icay z₀ w) heq
      rw [cay_icay hz00 (hb w hw).2.1, hcon] at h1
      rw [h1] at him
      simp at him
    have hgood : ∀ w ∈ ball ((0 : ℝ) : ℂ) ρ0, 0 ≤ w.im →
        icay z₀ w ∈ closedBall (0 : ℂ) 1 ∩ ball x r ∧ u + h (icay z₀ w) ≠ 0 := by
      intro w hw him
      have h1 := hnorm w hw him
      have h2 := hdh _ h1 (hb w hw).2.2
      exact ⟨⟨h1, h2.1⟩, add_ne_of_near hu1 h2.2⟩
    have hgd : DifferentiableOn ℂ g (H ∩ ball ((0 : ℝ) : ℂ) ρ0) := by
      rintro w ⟨hwH, hw⟩
      have him : 0 < w.im := hwH
      obtain ⟨hmem, hne⟩ := hgood w hw him.le
      have h1 : icay z₀ w ∈ ball (0 : ℂ) 1 ∩ ball x r := ⟨hstrict w hw him, hmem.2⟩
      refine DifferentiableAt.differentiableWithinAt ?_
      have a1 : DifferentiableAt ℂ (h ∘ icay z₀) w :=
        (hd.differentiableAt (hopen.mem_nhds h1)).comp w (differentiableAt_icay (hb w hw).2.1)
      have a2 : DifferentiableAt ℂ (cay u) ((h ∘ icay z₀) w) := differentiableAt_cay hne
      exact a2.comp w a1
    have hgc : ContinuousOn g (Hbar ∩ ball ((0 : ℝ) : ℂ) ρ0) := by
      rintro w ⟨hwH, hw⟩
      have him : 0 ≤ w.im := hwH
      obtain ⟨hmem, hne⟩ := hgood w hw him
      have h1 : ContinuousWithinAt (fun w => h (icay z₀ w)) (Hbar ∩ ball ((0 : ℝ) : ℂ) ρ0) w :=
        (hc _ hmem).comp (differentiableAt_icay (hb w hw).2.1).continuousAt.continuousWithinAt
          fun v hv => (hgood v hv.2 hv.1).1
      have a2 : ContinuousAt (cay u) (h (icay z₀ w)) := (differentiableAt_cay hne).continuousAt
      exact ContinuousAt.comp_continuousWithinAt (g := cay u) (f := fun w => h (icay z₀ w)) a2 h1
    have hgr : ∀ w ∈ ball ((0 : ℝ) : ℂ) ρ0, w.im = 0 → (g w).im = 0 := by
      intro w hw him
      obtain ⟨hmem, _⟩ := hgood w hw him.ge
      have h1 := im_cay (z := icay z₀ w) heq
      rw [cay_icay hz00 (hb w hw).2.1, him] at h1
      have h2 : z₀ + icay z₀ w ≠ 0 := by
        intro hcon
        have : z₀ * (2 * I) / (I + w) = 0 := by
          rw [← hcon]; unfold icay; have := (hb w hw).2.1; field_simp; ring
        simp [hz00, (hb w hw).2.1, I_ne_zero] at this
      have h3 : normSq (z₀ + icay z₀ w) ≠ 0 := (normSq_pos.2 h2).ne'
      rw [eq_comm, div_eq_zero_iff, or_iff_left h3, sub_eq_zero, eq_comm, sq_eq_one_iff] at h1
      have h4 : ‖icay z₀ w‖ = 1 := h1.resolve_right (by linarith [norm_nonneg (icay z₀ w)])
      change (cay u (h (icay z₀ w))).im = 0
      rw [im_cay hu1, hu _ hmem.2 h4]
      simp
    obtain ⟨G, hGd, hGg, hGs⟩ := exists_reflection_extension hgd hgc hgr
    have h0b : (0 : ℂ) ∈ ball ((0 : ℝ) : ℂ) ρ0 := by simpa using hρ0
    have hG0 : G 0 = 0 := by
      have h00 : (0 : ℂ) ∈ Hbar := show (0 : ℝ) ≤ (0 : ℂ).im by simp
      rw [hGg ⟨h00, h0b⟩]
      change cay u (h (icay z₀ 0)) = 0
      rw [icay_zero, ← hu_def, cay_self]
    have hGat : DifferentiableAt ℂ G 0 := hGd.differentiableAt (isOpen_ball.mem_nhds h0b)
    have hcayz : DifferentiableAt ℂ (cay z₀) z₀ := differentiableAt_cay h2z
    have hGat' : DifferentiableAt ℂ G (cay z₀ z₀) := by rwa [cay_self]
    have hcomp : DifferentiableAt ℂ (fun z => icay u (G (cay z₀ z))) z₀ := by
      have a1 : DifferentiableAt ℂ (G ∘ cay z₀) z₀ := hGat'.comp z₀ hcayz
      have a2 : DifferentiableAt ℂ (icay u) ((G ∘ cay z₀) z₀) := by
        rw [Function.comp_apply, cay_self, hG0]; exact differentiableAt_icay (by simp [I_ne_zero])
      exact a2.comp z₀ a1
    refine hcomp.congr_of_eventuallyEq ?_
    have hP : Tendsto (cay z₀) (𝓝 z₀) (𝓝 0) := by simpa only [cay_self] using hcayz.continuousAt.tendsto
    have hGP : Tendsto (fun z => G (cay z₀ z)) (𝓝 z₀) (𝓝 0) := by
      simpa only [hG0, Function.comp_def] using hGat.continuousAt.tendsto.comp hP
    filter_upwards [hP.eventually (ball_mem_nhds (0 : ℂ) hρ0), hGP.eventually (ball_mem_nhds (0 : ℂ) one_pos),
      ball_mem_nhds z₀ (lt_min hd0 one_pos)] with z hzP hzG hzd
    have hzd1 : dist z z₀ < d := (mem_ball.1 hzd).trans_le (min_le_left _ _)
    have hzs : z₀ + z ≠ 0 := add_ne_of_near heq (by
      rw [← dist_eq_norm]; exact (mem_ball.1 hzd).trans_le (min_le_right _ _))
    set w := cay z₀ z with hw
    have hwb : w ∈ ball ((0 : ℝ) : ℂ) ρ0 := by simpa using hzP
    have hwz : icay z₀ w = z := icay_cay hz00 hzs
    have hGw : ‖G w‖ < 1 := mem_ball_zero_iff.1 hzG
    have him : w.im = (1 - ‖z‖ ^ 2) / normSq (z₀ + z) := im_cay heq
    have hN : 0 < normSq (z₀ + z) := normSq_pos.2 hzs
    by_cases hz1 : ‖z‖ ≤ 1
    · have hwim : 0 ≤ w.im := by
        rw [him]
        exact div_nonneg (by nlinarith [norm_nonneg z]) hN.le
      have hGw' : G w = cay u (h z) := by
        rw [hGg ⟨hwim, hwb⟩]
        change cay u (h (icay z₀ w)) = _
        rw [hwz]
      have h1 := hdh z (mem_closedBall_zero_iff.2 hz1) hzd1
      rw [refl, ite_eq_left hz1, hGw', icay_cay hu0 (add_ne_of_near hu1 h1.2)]
    · have hz1' := not_le.1 hz1
      have hwim : w.im < 0 := by
        rw [him]
        exact div_neg_of_neg_of_pos (by nlinarith [norm_nonneg z]) hN
      have hcwb : conj w ∈ ball ((0 : ℝ) : ℂ) ρ0 := conj_mem_ball_ofReal hwb
      have hcim : 0 ≤ (conj w).im := by rw [conj_im]; linarith
      have hrefl : icay z₀ (conj w) = (conj z)⁻¹ := by
        rw [← reflect_icay heq (hb w hwb).1, hwz]
      have hmem := (hgood _ hcwb hcim)
      rw [hrefl] at hmem
      set v := h (conj z)⁻¹ with hv
      have hGc : G (conj w) = cay u v := by
        rw [hGg ⟨hcim, hcwb⟩]
        change cay u (h (icay z₀ (conj w))) = _
        rw [hrefl]
      have hGw' : G w = conj (cay u v) := by
        have h1 := hGs _ hcwb
        rwa [conj_conj, hGc] at h1
      have hs : ‖cay u v‖ < 1 := by rwa [hGw', norm_conj] at hGw
      have hvd : ‖v - u‖ < 1 := by
        have h1 := hmem.1.1
        have h2 : dist (conj z)⁻¹ z₀ < d := by
          rw [← hrefl]; exact (hb _ hcwb).2.2
        exact (hdh _ h1 h2).2
      have h3 := reflect_icay hu1 hs
      rw [icay_cay hu0 (add_ne_of_near hu1 hvd)] at h3
      rw [refl, ite_eq_right hz1, ← hv, hGw', h3]

/-! ### Two facts on bounded holomorphic functions -/

/-- A uniformly bounded family on a connected open set which converges on an open part converges everywhere. -/
theorem vitali {W V : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W) (hV : IsOpen V) (hVne : V.Nonempty) (hVW : V ⊆ W)
    {F : ℕ → ℂ → ℂ} (hF : ∀ n, DifferentiableOn ℂ (F n) W) {C : ℝ} (hb : ∀ n, ∀ z ∈ W, ‖F n z‖ ≤ C) {g : ℂ → ℂ}
    (hlim : ∀ z ∈ V, Tendsto (fun n => F n z) atTop (𝓝 (g z))) :
    ∃ G, DifferentiableOn ℂ G W ∧ EqOn G g V ∧ TendstoLocallyUniformlyOn F G atTop W := by
  have key : ∀ χ : ℕ → ℕ, Tendsto χ atTop atTop → ∃ (φ : ℕ → ℕ) (G : ℂ → ℂ), StrictMono φ ∧ DifferentiableOn ℂ G W ∧
      TendstoLocallyUniformlyOn (fun k => F (χ (φ k))) G atTop W ∧ EqOn G g V := by
    intro χ hχ
    obtain ⟨φ, G, hφ, hGd, hG⟩ := montel hW (F := fun k => F (χ k)) (fun k => hF _)
      fun K hK _ => ⟨C, fun n z hz => hb _ _ (hK hz)⟩
    refine ⟨φ, G, hφ, hGd, hG, fun z hz => ?_⟩
    exact tendsto_nhds_unique (hG.tendsto_at (hVW hz)) ((hlim z hz).comp (hχ.comp hφ.tendsto_atTop))
  obtain ⟨_, G, _, hGd, _, hGg⟩ := key id tendsto_id
  refine ⟨G, hGd, hGg, (tendstoLocallyUniformlyOn_iff_forall_isCompact hW).2 fun K hK hKc => ?_⟩
  rw [Metric.tendstoUniformlyOn_iff]
  intro η hη
  by_contra hcon
  obtain ⟨χ, hχ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hcon)
  obtain ⟨φ, G', hφ, hGd', hG', hGg'⟩ := key χ hχ.tendsto_atTop
  obtain ⟨v, hv⟩ := hVne
  have heq : EqOn G' G W := by
    refine (hGd'.analyticOnNhd hW).eqOn_of_preconnected_of_eventuallyEq (hGd.analyticOnNhd hW) hWc (hVW hv) ?_
    filter_upwards [hV.mem_nhds hv] with z hz
    rw [hGg' hz, hGg hz]
  have h := Metric.tendstoUniformlyOn_iff.1
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hW).1 hG' K hK hKc) η hη
  obtain ⟨k, hk⟩ := h.exists
  exact hbad (φ k) fun z hz => by rw [← heq (hK hz)]; exact hk z hz

/-- Maximum principle for a bounded function with one exceptional boundary point. -/
theorem norm_le_one_of_boundary {g : ℂ → ℂ} {ρ : ℂ} (hρ : ‖ρ‖ = 1) (hg : DifferentiableOn ℂ g (ball 0 1)) {M : ℝ}
    (hM : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ M)
    (hbd : ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → ∀ e > 0, ∀ᶠ z in 𝓝[ball 0 1] x, ‖g z‖ ≤ 1 + e) :
    ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ ≤ 1 := by
  have hρρ : ρ * conj ρ = 1 := by rw [mul_conj', hρ]; norm_num
  have hncρ : ‖conj ρ‖ = 1 := by rw [norm_conj, hρ]
  set b : ℂ → ℂ := fun z => (1 - conj ρ * z) / 2 with hbdef
  have hbre : ∀ z ∈ ball (0 : ℂ) 1, 0 < (b z).re := by
    intro z hz
    have h1 : ‖conj ρ * z‖ < 1 := by
      rw [norm_mul, hncρ, one_mul]; exact mem_ball_zero_iff.1 hz
    have h2 := (re_le_norm (conj ρ * z)).trans_lt h1
    have h3 : (b z).re = (1 - (conj ρ * z).re) / 2 := by
      simp only [hbdef, div_ofNat_re, sub_re, one_re]
    rw [h3]; linarith
  have hb0 : ∀ z ∈ ball (0 : ℂ) 1, 0 < ‖b z‖ := fun z hz =>
    norm_pos_iff.2 fun h => by
      have := hbre z hz
      rw [h] at this
      simp at this
  have hb1 : ∀ z ∈ closedBall (0 : ℂ) 1, ‖b z‖ ≤ 1 := by
    intro z hz
    have h1 : ‖conj ρ * z‖ ≤ 1 := by
      rw [norm_mul, hncρ, one_mul]; exact mem_closedBall_zero_iff.1 hz
    have h2 : ‖1 - conj ρ * z‖ ≤ 2 := (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    simp only [hbdef, norm_div, RCLike.norm_ofNat]
    linarith
  have key : ∀ η > (0 : ℝ), ∀ e > (0 : ℝ), ∀ z ∈ ball (0 : ℂ) 1, ‖b z‖ ^ η * ‖g z‖ ≤ 1 + e := by
    intro η hη e he
    set k : ℂ → ℂ := fun z => b z ^ (η : ℂ) * g z with hk
    have hkn : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ = ‖b z‖ ^ η * ‖g z‖ := by
      intro z hz
      rw [hk]
      simp only [norm_mul]
      rw [norm_cpow_real]
    have hkd : DifferentiableOn ℂ k (ball 0 1) := by
      refine DifferentiableOn.mul (fun z hz => ?_) hg
      refine DifferentiableAt.differentiableWithinAt ?_
      have hbz : DifferentiableAt ℂ b z := by
        rw [hbdef]
        exact ((differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.const_mul (conj ρ))).div_const 2
      exact hbz.cpow_const (Or.inl (hbre z hz))
    intro z₁ hz₁
    rw [← hkn z₁ hz₁]
    by_contra hcon
    rw [not_le] at hcon
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM z₁ hz₁)
    have hbdd : BddAbove ((fun z => ‖k z‖) '' ball (0 : ℂ) 1) := by
      refine ⟨M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      change ‖k z‖ ≤ M
      rw [hkn z hz]
      have h1 : ‖b z‖ ^ η ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (hb1 z (ball_subset_closedBall hz)) hη.le
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (hM z hz)
    set S := sSup ((fun z => ‖k z‖) '' ball (0 : ℂ) 1) with hS
    have hleS : ∀ z ∈ ball (0 : ℂ) 1, ‖k z‖ ≤ S := fun z hz => le_csSup hbdd ⟨z, hz, rfl⟩
    have hSe : 1 + e < S := hcon.trans_le (hleS z₁ hz₁)
    have hSpos : 0 < S := by linarith
    obtain ⟨s, _, hs, hsmem⟩ := exists_seq_tendsto_sSup (S := (fun z => ‖k z‖) '' ball (0 : ℂ) 1)
      ⟨_, z₁, hz₁, rfl⟩ hbdd
    choose y hy hys using hsmem
    obtain ⟨a, ha, φ, hφ, hya⟩ := (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq
      fun n => ball_subset_closedBall (hy n)
    have hkS : Tendsto (fun n => ‖k (y (φ n))‖) atTop (𝓝 S) :=
      (hs.comp hφ.tendsto_atTop).congr fun n => (hys (φ n)).symm
    have hyw : Tendsto (fun n => y (φ n)) atTop (𝓝[ball 0 1] a) :=
      tendsto_nhdsWithin_iff.2 ⟨hya, Eventually.of_forall fun n => hy _⟩
    -- the value `S` is not approached at a point of the circle other than `ρ`
    have hside : ∀ x : ℂ, ‖x‖ = 1 → x ≠ ρ → ∀ᶠ z in 𝓝[ball 0 1] x, ‖k z‖ ≤ 1 + e := by
      intro x hx hxρ
      filter_upwards [hbd x hx hxρ e he, self_mem_nhdsWithin] with z hz hzm
      rw [hkn z hzm]
      have h1 : ‖b z‖ ^ η ≤ 1 :=
        Real.rpow_le_one (norm_nonneg _) (hb1 z (ball_subset_closedBall hzm)) hη.le
      exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hz
    rcases (mem_closedBall_zero_iff.1 ha).lt_or_eq with ha1 | ha1
    · have haD : a ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 ha1
      have hka : ‖k a‖ = S :=
        tendsto_nhds_unique ((hkd.differentiableAt (isOpen_ball.mem_nhds haD)).continuousAt.norm.tendsto.comp hya) hkS
      have hmax : IsMaxOn (norm ∘ k) (ball 0 1) a := fun z hz => by
        change ‖k z‖ ≤ ‖k a‖
        rw [hka]; exact hleS z hz
      have hconst := eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hkd haD hmax
      have hx : ‖-ρ‖ = 1 := by rw [norm_neg, hρ]
      have hxρ : -ρ ≠ ρ := fun h => by
        have : ρ = 0 := by linear_combination (-1 / 2 : ℂ) * h
        rw [this, norm_zero] at hρ
        exact zero_ne_one hρ
      have : (𝓝[ball (0 : ℂ) 1] (-ρ)).NeBot := by
        refine mem_closure_iff_nhdsWithin_neBot.1 ?_
        rw [closure_ball (0 : ℂ) one_ne_zero]
        exact mem_closedBall_zero_iff.2 hx.le
      obtain ⟨z, hz, hzm⟩ := ((hside (-ρ) hx hxρ).and self_mem_nhdsWithin).exists
      rw [hconst hzm] at hz
      change ‖k a‖ ≤ 1 + e at hz
      rw [hka] at hz
      linarith
    · by_cases haρ : a = ρ
      · have h1 : Tendsto (fun n => ‖b (y (φ n))‖ ^ η * M) atTop (𝓝 (0 ^ η * M)) := by
          have h2 : Tendsto (fun n => b (y (φ n))) atTop (𝓝 (b a)) := by
            have : Continuous b := by rw [hbdef]; fun_prop
            exact this.continuousAt.tendsto.comp hya
          have h3 : b a = 0 := by
            simp only [hbdef, haρ]
            rw [mul_comm, hρρ, sub_self, zero_div]
          rw [h3] at h2
          have h4 := h2.norm
          rw [norm_zero] at h4
          exact (h4.rpow_const (Or.inr hη.le)).mul_const M
        rw [Real.zero_rpow hη.ne', zero_mul] at h1
        have h5 : S ≤ 0 := by
          refine le_of_tendsto_of_tendsto' hkS h1 fun n => ?_
          rw [hkn _ (hy _)]
          exact mul_le_mul_of_nonneg_left (hM _ (hy _)) (Real.rpow_nonneg (norm_nonneg _) _)
        linarith
      · have h1 : S ≤ 1 + e := le_of_tendsto hkS (hyw.eventually (hside a ha1 haρ))
        linarith
  intro z hz
  refine le_of_forall_pos_le_add fun e he => ?_
  have h1 : Tendsto (fun η : ℝ => ‖b z‖ ^ η * ‖g z‖) (𝓝[>] 0) (𝓝 (‖b z‖ ^ (0 : ℝ) * ‖g z‖)) :=
    ((Real.continuousAt_const_rpow (hb0 z hz).ne').tendsto.mono_left nhdsWithin_le_nhds).mul_const _
  rw [Real.rpow_zero, one_mul] at h1
  refine le_of_tendsto h1 ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact key η hη e he z hz

end MoT.Pf.S24_L2
