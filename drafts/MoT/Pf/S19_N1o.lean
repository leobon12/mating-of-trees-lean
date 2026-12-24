import MoT.Pf.S19_N1c

/-!
# 19.N19.1: the pieces along one wall

Two different pieces of one half have disjoint time intervals on each wall. The proof compares
winding numbers: if the two intervals met, the two charts would run along a common arc of the wall
with the same orientation. The image of a half disk under one chart, closed up by the image of the
corresponding curve in the other chart, would then wind `-1` around points of the first piece and
`+1` around points of the second one, which can be taken in one small disk off the loop.

With this, `WallOrder` follows from two further facts, which are named here: the pieces come in the
same order on the two walls (`SameOrder`), and their intervals carry all the length (`FullLength`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N1o

open MoT MoT.Sfc MoT.Anc MoT.S19 MoT.Pf.S19_N1 QuantumZipper.CA

local notation "QH" => QuantumZipper.H

/-! ## Continuous logarithms -/

/-- `Θ` is a continuous logarithm of `g` on `K`. -/
def Logs {α : Type} [TopologicalSpace α] (K : Set α) (g Θ : α → ℂ) : Prop :=
  ContinuousOn Θ K ∧ ∀ x ∈ K, Complex.exp (Θ x) = g x

/-- Two logarithms have the same increments. -/
lemma logs_sub {α : Type} [TopologicalSpace α] {K : Set α} {g Θ Φ : α → ℂ} (hK : IsPreconnected K)
    (hΘ : Logs K g Θ) (hΦ : Logs K g Φ) {a b : α} (ha : a ∈ K) (hb : b ∈ K) :
    Θ b - Θ a = Φ b - Φ a := by
  set D : α → ℂ := fun x => Θ x - Φ x with hD
  have hn : ∀ x ∈ K, ∃ n : ℤ, D x = n * (2 * π * Complex.I) := by
    intro x hx
    refine Complex.exp_eq_one_iff.1 ?_
    rw [hD]
    simp only [Complex.exp_sub, hΘ.2 x hx, hΦ.2 x hx]
    exact div_self (by rw [← hΦ.2 x hx]; exact Complex.exp_ne_zero _)
  have him : ∀ (x : α) (n : ℤ), D x = n * (2 * π * Complex.I) → (D x).im = 2 * π * n := by
    intro x n h
    rw [h]
    simp [mul_comm]
  have hc : ContinuousOn (fun x => (D x).im) K :=
    Complex.continuous_im.comp_continuousOn (hΘ.1.sub hΦ.1)
  have key : ∀ x ∈ K, ∀ y ∈ K, ∀ n m : ℤ, D x = n * (2 * π * Complex.I) →
      D y = m * (2 * π * Complex.I) → ¬ n < m := by
    intro x hx y hy n m h1 h2 hnm
    have hπ := Real.pi_pos
    have hm' : (n : ℝ) + 1 ≤ m := by exact_mod_cast hnm
    have hmem : 2 * π * n + π ∈ Icc ((D x).im) ((D y).im) := by
      rw [him x n h1, him y m h2]
      constructor
      · linarith
      · nlinarith
    obtain ⟨w, hw, e⟩ := hK.intermediate_value hx hy hc hmem
    obtain ⟨k, hk⟩ := hn w hw
    simp only at e
    rw [him w k hk] at e
    have h3 : π * (2 * (k : ℝ)) = π * (2 * n + 1) := by linarith
    have h4 : (2 * (k : ℝ)) = 2 * n + 1 := mul_left_cancel₀ hπ.ne' h3
    have h5 : 2 * k = 2 * n + 1 := by exact_mod_cast h4
    omega
  obtain ⟨n, h1⟩ := hn a ha
  obtain ⟨m, h2⟩ := hn b hb
  have hnm : n = m :=
    le_antisymm (not_lt.1 (key b hb a ha m n h2 h1)) (not_lt.1 (key a ha b hb n m h1 h2))
  have : D a = D b := by rw [h1, h2, hnm]
  simp only [hD] at this
  linear_combination -this

/-- A nonvanishing function on a convex set has a logarithm. -/
lemma logs_exists {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    (hK : Convex ℝ K) (hne : K.Nonempty) {g : E → ℂ} (hg : ContinuousOn g K) (h0 : ∀ x ∈ K, g x ≠ 0) :
    ∃ Θ, Logs K g Θ := by
  have : ContractibleSpace K := hK.contractibleSpace hne
  have : LocallyPathConnectedSpace K := hK.locallyPathConnectedSpace
  set F : C(K, {z : ℂ // z ≠ 0}) := ⟨fun x => ⟨g x, h0 x x.2⟩,
    (continuousOn_iff_continuous_domRestrict.1 hg).subtype_mk _⟩ with hF
  obtain ⟨a, ha⟩ := hne
  have he : (⟨Complex.exp (Complex.log (g a)), Complex.exp_ne_zero _⟩ : {z : ℂ // z ≠ 0}) = F ⟨a, ha⟩ :=
    Subtype.ext (Complex.exp_log (h0 a ha))
  obtain ⟨L, ⟨-, hL⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts F ⟨a, ha⟩ _ he
  refine ⟨fun x => if h : x ∈ K then L ⟨x, h⟩ else 0, ?_, fun x hx => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine L.continuous.congr fun x => ?_
    simp [Set.domRestrict_apply]
  · have := congrFun hL ⟨x, hx⟩
    simp only [dite_eq_left hx]
    exact congrArg Subtype.val this

/-- A small change of the base point changes a logarithm by a principal one. -/
lemma logs_shift {K : Set ℝ} {γ : ℝ → ℂ} {P z : ℂ} {Θ : ℝ → ℂ} (hγ : ContinuousOn γ K)
    (h : ∀ τ ∈ K, ‖z - P‖ < ‖γ τ - P‖) (hΘ : Logs K (fun τ => γ τ - P) Θ) :
    Logs K (fun τ => γ τ - z) (fun τ => Θ τ + Complex.log (1 - (z - P) / (γ τ - P))) := by
  have h0 : ∀ τ ∈ K, γ τ - P ≠ 0 := fun τ hτ => norm_pos_iff.1 ((norm_nonneg _).trans_lt (h τ hτ))
  have hsl : ∀ τ ∈ K, 1 - (z - P) / (γ τ - P) ∈ Complex.slitPlane := by
    intro τ hτ
    have h1 : ‖(z - P) / (γ τ - P)‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 (h0 τ hτ))]
      exact h τ hτ
    refine Or.inl ?_
    have h2 := (Complex.re_le_norm ((z - P) / (γ τ - P))).trans_lt h1
    rw [Complex.sub_re, Complex.one_re]
    linarith
  refine ⟨hΘ.1.add (ContinuousOn.clog ?_ hsl), fun τ hτ => ?_⟩
  · exact continuousOn_const.sub (continuousOn_const.div (hγ.sub continuousOn_const) h0)
  · simp only [Complex.exp_add, hΘ.2 τ hτ, Complex.exp_log (Complex.slitPlane_ne_zero (hsl τ hτ))]
    have := h0 τ hτ
    field_simp
    ring

/-! ## The rectangle and the path over its top -/

def rect (X1 X2 : ℝ) : Set ℂ := {z | z.re ∈ Icc X1 X2 ∧ z.im ∈ Icc 0 1}

lemma convex_rect (X1 X2 : ℝ) : Convex ℝ (rect X1 X2) :=
  ((convex_Icc X1 X2).linear_preimage Complex.reLm).inter ((convex_Icc 0 1).linear_preimage Complex.imLm)

lemma ofReal_mem_rect {X1 X2 x : ℝ} (hx : x ∈ Icc X1 X2) : (x : ℂ) ∈ rect X1 X2 :=
  ⟨by simpa using hx, by simp⟩

/-- Up the left side, along the top, and down the right side. -/
def top (X1 X2 τ : ℝ) : ℂ :=
  ((X1 + (X2 - X1) * max 0 (min 1 (τ - 1)) : ℝ) : ℂ) + ((max 0 (min 1 (min τ (3 - τ))) : ℝ) : ℂ) * Complex.I

lemma continuous_top (X1 X2 : ℝ) : Continuous (top X1 X2) := by
  unfold top
  refine (Complex.continuous_ofReal.comp ?_).add ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
  · fun_prop
  · fun_prop

lemma top_re (X1 X2 τ : ℝ) : (top X1 X2 τ).re = X1 + (X2 - X1) * max 0 (min 1 (τ - 1)) := by
  simp [top]

lemma top_im (X1 X2 τ : ℝ) : (top X1 X2 τ).im = max 0 (min 1 (min τ (3 - τ))) := by
  simp [top]

lemma top_mem {X1 X2 : ℝ} (h : X1 ≤ X2) (τ : ℝ) : top X1 X2 τ ∈ rect X1 X2 := by
  have h1 : (0 : ℝ) ≤ max 0 (min 1 (τ - 1)) := le_max_left _ _
  have h2 : max 0 (min 1 (τ - 1)) ≤ (1 : ℝ) := max_le zero_le_one (min_le_left _ _)
  refine ⟨?_, ?_⟩
  · rw [top_re]
    constructor
    · nlinarith
    · nlinarith
  · rw [top_im]
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

lemma top_zero (X1 X2 : ℝ) : top X1 X2 0 = (X1 : ℂ) := by
  simp [top]

lemma top_three (X1 X2 : ℝ) : top X1 X2 3 = (X2 : ℂ) := by
  have h1 : max 0 (min 1 ((3 : ℝ) - 1)) = 1 := by norm_num
  have h2 : max 0 (min 1 (min (3 : ℝ) (3 - 3))) = 0 := by norm_num
  unfold top
  rw [h1, h2]
  simp

lemma top_im_pos {X1 X2 τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 3) : 0 < (top X1 X2 τ).im := by
  rw [top_im]
  exact lt_max_of_lt_right (lt_min one_pos (lt_min hτ.1 (by linarith [hτ.2])))

/-- The path over the top either has height one or is on one of the vertical sides. -/
lemma top_cases {X1 X2 τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 3) :
    (top X1 X2 τ).im = 1 ∨ (top X1 X2 τ).re = X1 ∨ (top X1 X2 τ).re = X2 := by
  rw [top_re, top_im]
  rcases le_or_gt τ 1 with h1 | h1
  · refine Or.inr (Or.inl ?_)
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
    ring
  rcases le_or_gt τ 2 with h2 | h2
  · refine Or.inl ?_
    rw [min_eq_left (le_min h1.le (by linarith)), max_eq_right zero_le_one]
  · refine Or.inr (Or.inr ?_)
    rw [min_eq_left (by linarith : (1 : ℝ) ≤ τ - 1), max_eq_right zero_le_one]
    ring

/-! ## The two logarithms of `w - w₀` -/

/-- Along the bottom and over the top, from `X1` to `X2`, the increments of `log (w - w₀)` differ by
a full turn. -/
lemma turn {X1 X2 : ℝ} {w0 : ℂ} (h1 : X1 < w0.re) (h2 : w0.re < X2) (h0 : 0 < w0.im) (h3 : w0.im < 1) :
    ∃ top' bot : ℝ → ℂ, Logs (Icc (0 : ℝ) 3) (fun τ => top X1 X2 τ - w0) top' ∧
      Logs (Icc X1 X2) (fun x => (x : ℂ) - w0) bot ∧
      (top' 3 - top' 0) - (bot X2 - bot X1) = -(2 * π * Complex.I) := by
  have hbot : ∀ x : ℝ, (x : ℂ) - w0 ∈ Complex.slitPlane := fun x =>
    Or.inr (by simp [h0.ne'])
  have htop : ∀ τ ∈ Icc (0 : ℝ) 3, -Complex.I * (top X1 X2 τ - w0) ∈ Complex.slitPlane := by
    intro τ hτ
    have hre : (-Complex.I * (top X1 X2 τ - w0)).re = (top X1 X2 τ).im - w0.im := by
      simp
    have him : (-Complex.I * (top X1 X2 τ - w0)).im = -((top X1 X2 τ).re - w0.re) := by
      simp
    rcases top_cases (X1 := X1) (X2 := X2) hτ with h | h | h
    · refine Or.inl ?_
      rw [hre, h]; linarith
    · refine Or.inr ?_
      rw [him, h]
      exact neg_ne_zero.2 (sub_ne_zero.2 h1.ne)
    · refine Or.inr ?_
      rw [him, h]
      exact neg_ne_zero.2 (sub_ne_zero.2 h2.ne')
  refine ⟨fun τ => Complex.log (-Complex.I * (top X1 X2 τ - w0)) + (π / 2 : ℝ) * Complex.I,
    fun x => Complex.log ((x : ℂ) - w0), ⟨?_, fun τ hτ => ?_⟩, ⟨?_, fun x _ => ?_⟩, ?_⟩
  · refine (ContinuousOn.clog ?_ htop).add continuousOn_const
    exact (continuous_const.mul ((continuous_top X1 X2).sub continuous_const)).continuousOn
  · have he : Complex.exp (((π / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [show (((π / 2 : ℝ) : ℂ)) = (π : ℂ) / 2 by push_cast; ring]
      exact Complex.exp_pi_div_two_mul_I
    simp only [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (htop τ hτ)), he]
    linear_combination (-(top X1 X2 τ - w0)) * Complex.I_mul_I
  · refine ContinuousOn.clog ?_ fun x _ => hbot x
    exact (Complex.continuous_ofReal.sub continuous_const).continuousOn
  · exact Complex.exp_log (Complex.slitPlane_ne_zero (hbot x))
  · have hI : Complex.log (-Complex.I) = -(π / 2) * Complex.I := by
      rw [Complex.log_neg_I]
    have hπ := Real.pi_pos
    -- the right end
    have e2 : Complex.log (-Complex.I * ((X2 : ℂ) - w0))
        = -(π / 2) * Complex.I + Complex.log ((X2 : ℂ) - w0) := by
      have hre : 0 < ((X2 : ℂ) - w0).re := by simpa using h2
      have him : ((X2 : ℂ) - w0).im < 0 := by simpa using h0
      have ha1 := (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))
      have ha2 := Complex.arg_neg_iff.2 him
      have ha3 := (abs_lt.1 ha1).1
      rw [Complex.log_mul (neg_ne_zero.2 Complex.I_ne_zero)
        (Complex.slitPlane_ne_zero (hbot X2)), hI]
      rw [Complex.arg_neg_I]
      constructor <;> linarith
    -- the left end
    have e1 : Complex.log (-Complex.I * ((X1 : ℂ) - w0))
        = (π / 2) * Complex.I + (Complex.log ((X1 : ℂ) - w0) + π * Complex.I) := by
      set v : ℂ := w0 - X1 with hv
      have hre : 0 < v.re := by simpa [hv] using h1
      have him : 0 < v.im := by simpa [hv] using h0
      have hv0 : v ≠ 0 := fun h => by rw [h] at him; simp at him
      have ha1 := (abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hre))).2
      have ha2 : 0 ≤ v.arg := Complex.arg_nonneg_iff.2 him.le
      have e3 : -Complex.I * ((X1 : ℂ) - w0) = Complex.I * v := by rw [hv]; ring
      have e4 : (X1 : ℂ) - w0 = -v := by rw [hv]; ring
      have e5 : Complex.log (-v) = Complex.log v - π * Complex.I := by
        rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos him]
        push_cast; ring
      rw [e3, e4, e5, Complex.log_mul Complex.I_ne_zero hv0, Complex.log_I]
      · ring
      · rw [Complex.arg_I]
        constructor <;> linarith
    simp only [top_zero, top_three, e1, e2]
    push_cast
    ring

/-! ## Two charts along one arc -/

/-- A conformal chart `f` of a region of the plane which runs along the wall `β`: on the interval
`[X1, X2]` of the real line its value at `x` is `β (τ x)`. -/
structure Along (f : ℂ → ℂ) (β : ℝ → ℂ) (τ : ℝ → ℝ) (X1 X0 X2 T1 T0 T2 : ℝ) : Prop where
  lt1 : X1 < X0
  lt2 : X0 < X2
  cont : ContinuousOn f (rect X1 X2)
  diff : DifferentiableOn ℂ f QH
  inj : InjOn f QH
  wall : ∀ x ∈ Icc X1 X2, τ x ∈ uIcc T1 T2 ∧ f x = β (τ x)
  tau : ContinuousOn τ (Icc X1 X2)
  at1 : τ X1 = T1
  at0 : τ X0 = T0
  at2 : τ X2 = T2
  off : ∀ w ∈ QH, ∀ t ∈ uIcc T1 T2, f w ≠ β t

variable {f : ℂ → ℂ} {β : ℝ → ℂ} {τ : ℝ → ℝ} {X1 X0 X2 T1 T0 T2 : ℝ}

lemma Along.le (A : Along f β τ X1 X0 X2 T1 T0 T2) : X1 ≤ X2 := (A.lt1.trans A.lt2).le

lemma Along.cont_top (A : Along f β τ X1 X0 X2 T1 T0 T2) :
    ContinuousOn (f ∘ top X1 X2) (Icc (0 : ℝ) 3) :=
  A.cont.comp (continuous_top X1 X2).continuousOn fun t _ => top_mem A.le t

/-- The increment of a logarithm of `β t - z` read on the bottom side. -/
lemma Along.bottom (A : Along f β τ X1 X0 X2 T1 T0 T2) {z : ℂ} {h Θ : ℝ → ℂ}
    (hh : Logs (uIcc T1 T2) (fun t => β t - z) h) (hΘ : Logs (Icc X1 X2) (fun x : ℝ => f x - z) Θ) :
    Θ X2 - Θ X1 = h T2 - h T1 := by
  have h' : Logs (Icc X1 X2) (fun x : ℝ => f x - z) (h ∘ τ) := by
    refine ⟨hh.1.comp A.tau fun x hx => (A.wall x hx).1, fun x hx => ?_⟩
    show Complex.exp (h (τ x)) = f x - z
    rw [(A.wall x hx).2]
    exact hh.2 _ (A.wall x hx).1
  have h1 : X1 ∈ Icc X1 X2 := left_mem_Icc.2 A.le
  have h2 : X2 ∈ Icc X1 X2 := right_mem_Icc.2 A.le
  rw [logs_sub isPreconnected_Icc hΘ h' h1 h2]
  simp only [Function.comp_apply, A.at1, A.at2]

/-- Off the closed rectangle the path over the top turns as the wall does. -/
lemma Along.outside (A : Along f β τ X1 X0 X2 T1 T0 T2) {z : ℂ} {h θ : ℝ → ℂ}
    (hz : ∀ w ∈ rect X1 X2, f w ≠ z) (hh : Logs (uIcc T1 T2) (fun t => β t - z) h)
    (hθ : Logs (Icc (0 : ℝ) 3) (fun t => f (top X1 X2 t) - z) θ) :
    θ 3 - θ 0 = h T2 - h T1 := by
  obtain ⟨Θ, hΘ⟩ := logs_exists (convex_rect X1 X2) ⟨_, ofReal_mem_rect (left_mem_Icc.2 A.le)⟩
    (A.cont.sub continuousOn_const) fun w hw => sub_ne_zero.2 (hz w hw)
  have h1 : Logs (Icc (0 : ℝ) 3) (fun t => f (top X1 X2 t) - z) (Θ ∘ top X1 X2) :=
    ⟨hΘ.1.comp (continuous_top X1 X2).continuousOn fun t _ => top_mem A.le t,
      fun t _ => hΘ.2 _ (top_mem A.le t)⟩
  have h2 : Logs (Icc X1 X2) (fun x : ℝ => f x - z) (fun x : ℝ => Θ x) :=
    ⟨hΘ.1.comp Complex.continuous_ofReal.continuousOn fun x hx => ofReal_mem_rect hx,
      fun x hx => hΘ.2 _ (ofReal_mem_rect hx)⟩
  rw [logs_sub isPreconnected_Icc hθ h1 (left_mem_Icc.2 (by norm_num)) (right_mem_Icc.2 (by norm_num)),
    ← A.bottom hh h2]
  simp only [Function.comp_apply, top_zero, top_three]

/-- Around a point of the image of the rectangle it turns once less. -/
lemma Along.inside (A : Along f β τ X1 X0 X2 T1 T0 T2) {w0 : ℂ} (h1 : X1 < w0.re) (h2 : w0.re < X2)
    (h0 : 0 < w0.im) (h3 : w0.im < 1) {h θ : ℝ → ℂ}
    (hh : Logs (uIcc T1 T2) (fun t => β t - f w0) h)
    (hθ : Logs (Icc (0 : ℝ) 3) (fun t => f (top X1 X2 t) - f w0) θ) :
    θ 3 - θ 0 = h T2 - h T1 - 2 * π * Complex.I := by
  have hHo : IsOpen QH := isOpen_lt continuous_const Complex.continuous_im
  have hw0 : w0 ∈ QH := h0
  have hnhds : rect X1 X2 ∈ 𝓝 w0 := by
    have : {z : ℂ | z.re ∈ Ioo X1 X2 ∧ z.im ∈ Ioo 0 1} ∈ 𝓝 w0 :=
      ((isOpen_Ioo.preimage Complex.continuous_re).inter
        (isOpen_Ioo.preimage Complex.continuous_im)).mem_nhds ⟨⟨h1, h2⟩, ⟨h0, h3⟩⟩
    exact mem_of_superset this fun z hz => ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
  have hdiff : DifferentiableAt ℂ f w0 := A.diff.differentiableAt (hHo.mem_nhds hw0)
  have hderiv : deriv f w0 ≠ 0 := by
    set e := univalentOPH hHo A.diff A.inj with he
    have h4 : (id : ℂ → ℂ) =ᶠ[𝓝 w0] fun w => e.symm (f w) :=
      eventually_of_mem (hHo.mem_nhds hw0) fun w hw =>
        (univalentOPH_symm_apply_apply hHo A.diff A.inj hw).symm
    have htar : f w0 ∈ e.target := e.map_source hw0
    have h5 : HasDerivAt (fun w => e.symm (f w)) (deriv e.symm (f w0) * deriv f w0) w0 := by
      have d1 : DifferentiableAt ℂ e.symm (f w0) :=
        (differentiableOn_univalentOPH_symm hHo A.diff A.inj).differentiableAt
          (e.open_target.mem_nhds htar)
      exact d1.hasDerivAt.comp w0 hdiff.hasDerivAt
    have h6 := (h5.congr_of_eventuallyEq h4).unique (hasDerivAt_id w0)
    intro h
    rw [h, mul_zero] at h6
    exact zero_ne_one h6
  set G := dslope f w0 with hG
  have hGc : ContinuousOn G (rect X1 X2) := (continuousOn_dslope hnhds).2 ⟨A.cont, hdiff⟩
  have hGf : ∀ w, (w - w0) * G w = f w - f w0 := fun w => by
    have := sub_smul_dslope f w0 w
    rwa [smul_eq_mul] at this
  have hG0 : ∀ w ∈ rect X1 X2, G w ≠ 0 := by
    intro w hw hc
    by_cases hne : w = w0
    · rw [hne, hG, dslope_same] at hc
      exact hderiv hc
    have h4 : f w = f w0 := by
      have := hGf w
      rw [hc, mul_zero] at this
      exact sub_eq_zero.1 this.symm
    rcases hw.2.1.lt_or_eq with him | him
    · exact hne (A.inj him hw0 h4)
    · have hx : w = (w.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      have h5 := A.wall w.re hw.1
      rw [← hx] at h5
      exact A.off w0 hw0 _ h5.1 (h4.symm.trans h5.2)
  obtain ⟨Φ, hΦ⟩ := logs_exists (convex_rect X1 X2) ⟨_, ofReal_mem_rect (left_mem_Icc.2 A.le)⟩ hGc hG0
  obtain ⟨tp, bt, htp, hbt, hturn⟩ := turn h1 h2 h0 h3
  have hc1 : Logs (Icc (0 : ℝ) 3) (fun t => f (top X1 X2 t) - f w0)
      (fun t => Φ (top X1 X2 t) + tp t) := by
    refine ⟨(hΦ.1.comp (continuous_top X1 X2).continuousOn fun t _ => top_mem A.le t).add htp.1,
      fun t ht => ?_⟩
    rw [Complex.exp_add, hΦ.2 _ (top_mem A.le t), htp.2 t ht, mul_comm, hGf]
  have hc2 : Logs (Icc X1 X2) (fun x : ℝ => f x - f w0) (fun x : ℝ => Φ x + bt x) := by
    refine ⟨(hΦ.1.comp Complex.continuous_ofReal.continuousOn fun x hx => ofReal_mem_rect hx).add hbt.1,
      fun x hx => ?_⟩
    rw [Complex.exp_add, hΦ.2 _ (ofReal_mem_rect hx), hbt.2 x hx, mul_comm, hGf]
  have e1 := logs_sub isPreconnected_Icc hθ hc1 (left_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 3))
    (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 3))
  have e2 := A.bottom hh hc2
  simp only [top_zero, top_three] at e1
  linear_combination e1 + e2 + hturn

/-- The point of `β` at the time `T0` is not on the path over the top. -/
lemma Along.ne_top (A : Along f β τ X1 X0 X2 T1 T0 T2) (h0 : T0 ∈ uIcc T1 T2) (h1 : β T0 ≠ β T1)
    (h2 : β T0 ≠ β T2) : β T0 ∉ (f ∘ top X1 X2) '' Icc (0 : ℝ) 3 := by
  rintro ⟨t, ht, e⟩
  rw [Function.comp_apply] at e
  rcases ht.1.lt_or_eq with h | h
  · rcases ht.2.lt_or_eq with h' | h'
    · exact A.off _ (top_im_pos ⟨h, h'⟩) _ h0 e
    · rw [h', top_three, (A.wall X2 (right_mem_Icc.2 A.le)).2, A.at2] at e
      exact h2 e.symm
  · rw [← h, top_zero, (A.wall X1 (left_mem_Icc.2 A.le)).2, A.at1] at e
    exact h1 e.symm

/-- A point of the chart near the point of `β` at the time `T0`. -/
lemma Along.near (A : Along f β τ X1 X0 X2 T1 T0 T2) {r : ℝ} (hr : 0 < r) :
    ∃ w : ℂ, w.re = X0 ∧ 0 < w.im ∧ w.im < 1 ∧ ‖f w - β T0‖ < r := by
  have hX0 : X0 ∈ Icc X1 X2 := ⟨A.lt1.le, A.lt2.le⟩
  have hval : f X0 = β T0 := by rw [(A.wall X0 hX0).2, A.at0]
  obtain ⟨δ, hδ, hb⟩ := Metric.continuousWithinAt_iff.1 (A.cont _ (ofReal_mem_rect hX0)) r hr
  set ε := min (δ / 2) (1 / 2) with hε
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hre : (((X0 : ℂ) + ε * Complex.I)).re = X0 := by simp
  have him : (((X0 : ℂ) + ε * Complex.I)).im = ε := by simp
  refine ⟨(X0 : ℂ) + ε * Complex.I, hre, him.symm ▸ hε0, him.symm ▸ hε1, ?_⟩
  have h1 := hb (x := (X0 : ℂ) + ε * Complex.I) ⟨hre.symm ▸ hX0, him.symm ▸ ⟨hε0.le, hε1.le⟩⟩ <| by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hε0.le]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  rwa [dist_eq_norm, hval] at h1

/-- **Two disjoint regions do not run along a common arc of a wall in the same direction.** -/
theorem no_common_arc {f' : ℂ → ℂ} {τ' : ℝ → ℝ} {Y1 Y0 Y2 : ℝ}
    (A : Along f β τ X1 X0 X2 T1 T0 T2) (A' : Along f' β τ' Y1 Y0 Y2 T1 T0 T2)
    (hβ : ContinuousOn β (uIcc T1 T2)) (h0 : T0 ∈ uIcc T1 T2) (h1 : β T0 ≠ β T1) (h2 : β T0 ≠ β T2)
    (hdisj : ∀ w ∈ QH, ∀ w' ∈ QH, f w ≠ f' w') : False := by
  set P := β T0 with hP
  set g := f ∘ top X1 X2 with hg
  set g' := f' ∘ top Y1 Y2 with hg'
  have hgc : ContinuousOn g (Icc (0 : ℝ) 3) := A.cont_top
  have hgc' : ContinuousOn g' (Icc (0 : ℝ) 3) := A'.cont_top
  -- a disk around `P` off the two paths
  have hK : IsClosed (g '' Icc (0 : ℝ) 3 ∪ g' '' Icc (0 : ℝ) 3) :=
    ((isCompact_Icc.image_of_continuousOn hgc).union (isCompact_Icc.image_of_continuousOn hgc')).isClosed
  have hPK : P ∈ (g '' Icc (0 : ℝ) 3 ∪ g' '' Icc (0 : ℝ) 3)ᶜ := by
    rintro (h | h)
    exacts [A.ne_top h0 h1 h2 h, A'.ne_top h0 h1 h2 h]
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hK.isOpen_compl P hPK
  have hfar : ∀ z : ℂ, ‖z - P‖ < r → ∀ t ∈ Icc (0 : ℝ) 3, ‖z - P‖ < ‖g t - P‖ ∧ ‖z - P‖ < ‖g' t - P‖ := by
    intro z hz t ht
    refine ⟨hz.trans_le (not_lt.1 fun h => ?_), hz.trans_le (not_lt.1 fun h => ?_)⟩
    · exact hball (by rwa [Metric.mem_ball, dist_eq_norm]) (Or.inl (mem_image_of_mem _ ht))
    · exact hball (by rwa [Metric.mem_ball, dist_eq_norm]) (Or.inr (mem_image_of_mem _ ht))
  have h3 : (0 : ℝ) ∈ Icc (0 : ℝ) 3 := left_mem_Icc.2 (by norm_num)
  have h4 : (3 : ℝ) ∈ Icc (0 : ℝ) 3 := right_mem_Icc.2 (by norm_num)
  -- logarithms of the two paths around `P`
  have hne : ∀ t ∈ Icc (0 : ℝ) 3, g t - P ≠ 0 ∧ g' t - P ≠ 0 := by
    intro t ht
    have := hfar P (by rwa [sub_self, norm_zero]) t ht
    rw [sub_self, norm_zero] at this
    exact ⟨norm_pos_iff.1 this.1, norm_pos_iff.1 this.2⟩
  obtain ⟨θ, hθ⟩ := logs_exists (convex_Icc (0 : ℝ) 3) ⟨_, h3⟩ (hgc.sub continuousOn_const)
    fun t ht => (hne t ht).1
  obtain ⟨θ', hθ'⟩ := logs_exists (convex_Icc (0 : ℝ) 3) ⟨_, h3⟩ (hgc'.sub continuousOn_const)
    fun t ht => (hne t ht).2
  -- the two paths have the same ends
  have end1 : g 0 = g' 0 := by
    simp only [hg, hg', Function.comp_apply, top_zero]
    rw [(A.wall X1 (left_mem_Icc.2 A.le)).2, (A'.wall Y1 (left_mem_Icc.2 A'.le)).2, A.at1, A'.at1]
  have end2 : g 3 = g' 3 := by
    simp only [hg, hg', Function.comp_apply, top_three]
    rw [(A.wall X2 (right_mem_Icc.2 A.le)).2, (A'.wall Y2 (right_mem_Icc.2 A'.le)).2, A.at2, A'.at2]
  have same : ∀ z : ℂ, ‖z - P‖ < r → ∀ φ φ' : ℝ → ℂ, Logs (Icc (0 : ℝ) 3) (fun t => g t - z) φ →
      Logs (Icc (0 : ℝ) 3) (fun t => g' t - z) φ' →
      (φ 3 - φ 0) - (φ' 3 - φ' 0) = (θ 3 - θ 0) - (θ' 3 - θ' 0) := by
    intro z hz φ φ' hφ hφ'
    have s1 := logs_shift (z := z) hgc (fun t ht => (hfar z hz t ht).1) hθ
    have s2 := logs_shift (z := z) hgc' (fun t ht => (hfar z hz t ht).2) hθ'
    rw [logs_sub isPreconnected_Icc hφ s1 h3 h4, logs_sub isPreconnected_Icc hφ' s2 h3 h4, end1, end2]
    ring
  -- evaluate near `P` in both regions
  have key : ∀ z : ℂ, (∀ t ∈ uIcc T1 T2, z ≠ β t) → ‖z - P‖ < r → ∃ (h φ φ' : ℝ → ℂ),
      Logs (uIcc T1 T2) (fun t => β t - z) h ∧ Logs (Icc (0 : ℝ) 3) (fun t => g t - z) φ ∧
      Logs (Icc (0 : ℝ) 3) (fun t => g' t - z) φ' := by
    intro z hz hzr
    obtain ⟨h, hh⟩ := logs_exists (g := fun t => β t - z) (convex_uIcc T1 T2) ⟨_, h0⟩
      (hβ.sub continuousOn_const) fun t ht => sub_ne_zero.2 (hz t ht).symm
    exact ⟨h, _, _, hh, logs_shift hgc (fun t ht => (hfar z hzr t ht).1) hθ,
      logs_shift hgc' (fun t ht => (hfar z hzr t ht).2) hθ'⟩
  obtain ⟨w, wre, wim, wim1, wr⟩ := A.near hr
  obtain ⟨w', wre', wim', wim1', wr'⟩ := A'.near hr
  have W1 : (θ 3 - θ 0) - (θ' 3 - θ' 0) = -(2 * π * Complex.I) := by
    obtain ⟨h, φ, φ', hh, hφ, hφ'⟩ := key (f w) (A.off w wim) wr
    have i1 := A.inside (wre ▸ A.lt1) (wre ▸ A.lt2) wim wim1 hh hφ
    have i2 := A'.outside (z := f w) (fun v hv e => ?_) hh hφ'
    · rw [← same (f w) wr φ φ' hφ hφ', i1, i2]; ring
    rcases hv.2.1.lt_or_eq with him | him
    · exact hdisj w wim v him e.symm
    · have hx : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      have h5 := A'.wall v.re hv.1
      rw [← hx] at h5
      exact A.off w wim _ h5.1 (e.symm.trans h5.2)
  have W2 : (θ 3 - θ 0) - (θ' 3 - θ' 0) = 2 * π * Complex.I := by
    obtain ⟨h, φ, φ', hh, hφ, hφ'⟩ := key (f' w') (A'.off w' wim') wr'
    have i1 := A'.inside (wre' ▸ A'.lt1) (wre' ▸ A'.lt2) wim' wim1' hh hφ'
    have i2 := A.outside (z := f' w') (fun v hv e => ?_) hh hφ
    · rw [← same (f' w') wr' φ φ' hφ hφ', i1, i2]; ring
    rcases hv.2.1.lt_or_eq with him | him
    · exact hdisj v him w' wim' e
    · have hx : v = (v.re : ℂ) := Complex.ext (by simp) (by simp [← him])
      have h5 := A.wall v.re hv.1
      rw [← hx] at h5
      exact A'.off w' wim' _ h5.1 (e.symm.trans h5.2)
  have h5 : (2 : ℂ) * (2 * π * Complex.I) = 0 := by linear_combination W1 - W2
  exact Complex.two_pi_I_ne_zero ((mul_eq_zero.1 h5).resolve_left two_ne_zero)

/-! ## Pieces -/

lemma selL {α : Type} (a b : α) : Side.left.select a b = a := rfl
lemma selR {α : Type} (a b : α) : Side.right.select a b = b := rfl

lemma continuousAt_value {x : Sph} (hx : x ≠ pole) : ContinuousAt value x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  exact (OnePoint.isOpenEmbedding_coe.continuousAt_iff (g := value)).1 continuousAt_id

lemma pt_value {x : Sph} (hx : x ≠ pole) : pt (value x) = x := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hx
  rfl

lemma continuousOn_run (C : Curve) : ContinuousOn C.run unitInterval := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (map_continuous C.rep).congr fun t => ?_
  simp [Set.domRestrict_apply, Curve.run, t.2]

/-- The wall in the coordinate of the plane, run by one bank of a piece, is an `Along`. -/
lemma along_of_piece {C : Curve} {s : Side} {p : Piece} (hfin : p.U ⊆ planeRegion) {x y : Sph}
    (hF : ChordChart p.F p.U x y) (hr : RunsAlong p.F s C (p.a s) (p.b s) (p.u s))
    (hU : Disjoint p.U C.trace) (hpole : ∀ t ∈ Ioo (0 : ℝ) 1, C.run t ≠ pole)
    {t1 t0 t2 : ℝ} (h1 : t1 ∈ Ioo (p.a s) (p.b s)) (h0 : t0 ∈ Ioo (p.a s) (p.b s))
    (h2 : t2 ∈ Ioo (p.a s) (p.b s)) (h10 : t1 < t0) (h02 : t0 < t2) :
    ∃ (τ : ℝ → ℝ) (X1 X0 X2 : ℝ), Along (localCoord p.F) (fun t => value (C.run t)) τ X1 X0 X2
      (s.select t2 t1) t0 (s.select t1 t2) := by
  obtain ⟨ha, hab, hb, huc, hum, huim, hrun⟩ := hr
  obtain ⟨hval, hd, hi⟩ := chart_coord hF hfin
  have hbij : BijOn p.F half p.U := hF.1.1.2.2.1
  have hcont : ContinuousOn p.F (closure half) := hF.1.2
  have h01 : ∀ t ∈ Ioo (p.a s) (p.b s), t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨ha.trans_lt ht.1, ht.2.trans_le hb⟩
  obtain ⟨y1, hy1, e1⟩ := huim ▸ h1
  obtain ⟨y0, hy0, e0⟩ := huim ▸ h0
  obtain ⟨y2, hy2, e2⟩ := huim ▸ h2
  have y10 : y1 < y0 := (hum.lt_iff_lt hy1 hy0).1 (by rwa [e1, e0])
  have y02 : y0 < y2 := (hum.lt_iff_lt hy0 hy2).1 (by rwa [e0, e2])
  have ss : ∀ v : ℝ, s.sign * (s.sign * v) = v := fun v => by cases s <;> simp [Side.sign]
  set X1 := s.select (-y2) y1 with hX1
  set X0 := s.sign * y0 with hX0
  set X2 := s.select (-y1) y2 with hX2
  set T1 := s.select t2 t1 with hT1
  set T2 := s.select t1 t2 with hT2
  have hlt1 : X1 < X0 := by
    cases s <;> simp only [hX1, hX0, selL, selR, Side.sign] <;> linarith
  have hlt2 : X0 < X2 := by
    cases s <;> simp only [hX2, hX0, selL, selR, Side.sign] <;> linarith
  have hsx : ∀ v ∈ Icc X1 X2, s.sign * v ∈ Icc y1 y2 := by
    intro v hv
    cases s <;> simp only [hX1, hX2, selL, selR, Side.sign, mem_Icc] at hv ⊢ <;>
      constructor <;> linarith [hv.1, hv.2]
  have hpos : ∀ v ∈ Icc X1 X2, 0 < s.sign * v := fun v hv => lt_of_lt_of_le hy1 (hsx v hv).1
  have hbank : ∀ v ∈ Icc X1 X2, p.F (pt (v : ℂ)) = C.run (p.u s (s.sign * v)) := by
    intro v hv
    have := hrun _ (hpos v hv)
    rwa [ss] at this
  have hrange : ∀ v ∈ Icc X1 X2, p.u s (s.sign * v) ∈ Icc t1 t2 := by
    intro v hv
    have hv' := hsx v hv
    have hm := hum.monotoneOn
    refine ⟨e1 ▸ hm hy1 (hpos v hv) hv'.1, e2 ▸ hm (hpos v hv) hy2 hv'.2⟩
  have hTT : uIcc T1 T2 = Icc t1 t2 := by
    have h12 : t1 ≤ t2 := (h10.trans h02).le
    cases s <;> simp only [hT1, hT2, selL, selR]
    · exact uIcc_of_ge h12
    · exact uIcc_of_le h12
  have hIcc : ∀ t ∈ Icc t1 t2, t ∈ Ioo (p.a s) (p.b s) := fun t ht =>
    ⟨h1.1.trans_le ht.1, ht.2.trans_lt h2.2⟩
  have hfinv : ∀ v ∈ Icc X1 X2, localCoord p.F (v : ℂ) = value (C.run (p.u s (s.sign * v))) := by
    intro v hv
    show value (p.F (pt (v : ℂ))) = _
    rw [hbank v hv]
  have hU' : ∀ w ∈ QH, p.F (pt w) ∈ p.U := fun w hw => hbij.mapsTo (mem_image_of_mem pt hw)
  refine ⟨fun v => p.u s (s.sign * v), X1, X0, X2, hlt1, hlt2, ?_, hd, hi, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    have hcl : ∀ w ∈ rect X1 X2, pt w ∈ closure half := by
      intro w hw
      have h1' : w ∈ closure QH := by
        have : QH = {z : ℂ | (0 : ℝ) < z.im} := rfl
        rw [this, Complex.closure_setOfPred_lt_im]
        exact hw.2.1
      exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ h1')
    have hne : p.F (pt z) ≠ pole := by
      rcases hz.2.1.lt_or_eq with him | him
      · rw [hval z him]; exact OnePoint.coe_ne_infty _
      · have hx : z = (z.re : ℂ) := Complex.ext (by simp) (by simp [← him])
        rw [hx, hbank _ hz.1]
        exact hpole _ (h01 _ (hIcc _ (hrange _ hz.1)))
    have c1 : ContinuousWithinAt (fun w => p.F (pt w)) (rect X1 X2) z :=
      (hcont _ (hcl z hz)).comp (OnePoint.continuous_coe.continuousWithinAt) fun w hw => hcl w hw
    exact ContinuousAt.comp_continuousWithinAt (f := fun w => p.F (pt w)) (x := z)
      (continuousAt_value hne) c1
  · intro v hv
    exact ⟨hTT ▸ hrange v hv, hfinv v hv⟩
  · refine huc.comp (continuous_const.mul continuous_id).continuousOn fun v hv => ?_
    exact hpos v hv
  · cases s <;> simp only [hX1, hT1, selL, selR, Side.sign, neg_one_mul, neg_neg, one_mul]
    exacts [e2, e1]
  · show p.u s (s.sign * X0) = t0
    rw [hX0, ss, e0]
  · cases s <;> simp only [hX2, hT2, selL, selR, Side.sign, neg_one_mul, neg_neg, one_mul]
    exacts [e1, e2]
  · intro w hw t ht e
    rw [hTT] at ht
    have hne := hpole t (h01 t (hIcc t ht))
    have h3 : p.F (pt w) = C.run t := by
      rw [hval w hw, e, pt_value hne]
    exact disjoint_left.1 hU (hU' w hw) (h3 ▸ mem_image_of_mem _ (Ioo_subset_Icc_self (h01 t (hIcc t ht))))

/-- A wall which is not constant on any interval takes a different value on each side of a time. -/
lemma exists_ne_of_multiple {C : Curve} {a b : ℝ}
    (hm : ¬ ∀ t ∈ Ioo a b, C.run t ∈ C.multiple) (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (t0 : ℝ) (h0 : t0 ∈ unitInterval) (h0' : t0 ∉ Ioo a b) :
    ∃ t ∈ Ioo a b, C.run t ≠ C.run t0 := by
  by_contra h
  push Not at h
  refine hm fun t ht => ?_
  show 1 < C.visits (C.run t)
  refine Set.one_lt_encard_iff.2 ⟨t, t0, ⟨⟨ha.trans ht.1.le, ht.2.le.trans hb⟩, rfl⟩,
    ⟨h0, (h t ht).symm⟩, fun e => h0' (e ▸ ht)⟩

/-- **Different pieces have disjoint intervals on each wall.** -/
theorem disjoint_intervals {A : Side → Curve} (hA : Separated A)
    (hpole : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (A s).run t ≠ pole) {p p' : Piece}
    (hp : IsPiece planeRegion A p) (hp' : IsPiece planeRegion A p') (hne : p.U ≠ p'.U) (s : Side) :
    Disjoint (Ioo (p.a s) (p.b s)) (Ioo (p'.a s) (p'.b s)) := by
  rw [disjoint_left]
  intro t0 ht ht'
  have hfin : ∀ {q : Piece}, IsPiece planeRegion A q →
      q.U ⊆ planeRegion ∧ Disjoint q.U (A s).trace := by
    intro q hq
    obtain ⟨z, -, e⟩ := hq.1
    have hsub : q.U ⊆ planeRegion \ ((A .left).trace ∪ (A .right).trace) := by
      rw [e]; exact connectedComponentIn_subset _ _
    refine ⟨hsub.trans sdiff_subset, disjoint_left.2 fun w hw h => (hsub hw).2 ?_⟩
    cases s
    exacts [Or.inl h, Or.inr h]
  have hdisj : Disjoint p.U p'.U := by
    obtain ⟨z, hz, e⟩ := hp.1
    obtain ⟨z', hz', e'⟩ := hp'.1
    rw [disjoint_left]
    intro w hw hw'
    rw [e] at hw
    rw [e'] at hw'
    exact hne (by rw [e, e', connectedComponentIn_eq hw, connectedComponentIn_eq hw'])
  obtain ⟨-, hab, hb1, -⟩ := (hp.2 s).2
  obtain ⟨-, hab', hb1', -⟩ := (hp'.2 s).2
  have ha0 := (hp.2 s).2.1
  have ha0' := (hp'.2 s).2.1
  set lo := max (p.a s) (p'.a s) with hlo
  set hi := min (p.b s) (p'.b s) with hhi
  have hlo0 : lo < t0 := max_lt ht.1 ht'.1
  have hhi0 : t0 < hi := lt_min ht.2 ht'.2
  have l0 : 0 ≤ lo := ha0.trans (le_max_left _ _)
  have h1' : hi ≤ 1 := (min_le_left _ _).trans hb1
  have ht01 : t0 ∈ unitInterval := ⟨l0.trans hlo0.le, hhi0.le.trans h1'⟩
  obtain ⟨t1, h1, n1⟩ := exists_ne_of_multiple (C := A s)
    (hA.multiple s lo t0 l0 hlo0 ht01.2) l0 ht01.2 hlo0 t0 ht01 fun h => lt_irrefl _ h.2
  obtain ⟨t2, h2, n2⟩ := exists_ne_of_multiple (C := A s)
    (hA.multiple s t0 hi ht01.1 hhi0 h1') ht01.1 h1' hhi0 t0 ht01 fun h => lt_irrefl _ h.1
  have m1 : t1 ∈ Ioo lo hi := ⟨h1.1, h1.2.trans hhi0⟩
  have m0 : t0 ∈ Ioo lo hi := ⟨hlo0, hhi0⟩
  have m2 : t2 ∈ Ioo lo hi := ⟨hlo0.trans h2.1, h2.2⟩
  have s1 : Ioo lo hi ⊆ Ioo (p.a s) (p.b s) := Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have s2 : Ioo lo hi ⊆ Ioo (p'.a s) (p'.b s) := Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
  obtain ⟨τ, X1, X0, X2, G⟩ := along_of_piece (hfin hp).1 (hp.2 s).1 (hp.2 s).2 (hfin hp).2 (hpole s)
    (s1 m1) (s1 m0) (s1 m2) h1.2 h2.1
  obtain ⟨τ', Y1, Y0, Y2, G'⟩ := along_of_piece (hfin hp').1 (hp'.2 s).1 (hp'.2 s).2 (hfin hp').2
    (hpole s) (s2 m1) (s2 m0) (s2 m2) h1.2 h2.1
  have h01 : ∀ t ∈ Ioo lo hi, t ∈ Ioo (0 : ℝ) 1 := fun t ht =>
    ⟨l0.trans_lt ht.1, ht.2.trans_le h1'⟩
  have h12 : t1 ≤ t2 := (h1.2.trans h2.1).le
  have hTT : uIcc (s.select t2 t1) (s.select t1 t2) = Icc t1 t2 := by
    cases s <;> simp only [selL, selR]
    · exact uIcc_of_ge h12
    · exact uIcc_of_le h12
  have hIcc : ∀ t ∈ Icc t1 t2, t ∈ Ioo lo hi := fun t ht =>
    ⟨m1.1.trans_le ht.1, ht.2.trans_lt m2.2⟩
  have hval : ∀ a ∈ Ioo lo hi, ∀ b ∈ Ioo lo hi, (A s).run a ≠ (A s).run b →
      value ((A s).run a) ≠ value ((A s).run b) := by
    intro a ha b hb h e
    exact h (by rw [← pt_value (hpole s a (h01 a ha)), ← pt_value (hpole s b (h01 b hb)), e])
  have n1' := hval t0 m0 t1 m1 n1.symm
  have n2' := hval t0 m0 t2 m2 n2.symm
  refine no_common_arc G G' ?_ ?_ ?_ ?_ ?_
  · rw [hTT]
    intro t ht
    have h1t := h01 t (hIcc t ht)
    exact (continuousAt_value (hpole s t h1t)).comp_continuousWithinAt
      ((continuousOn_run (A s) t (Ioo_subset_Icc_self h1t)).mono
        fun u hu => Ioo_subset_Icc_self (h01 u (hIcc u hu)))
  · rw [hTT]; exact ⟨h1.2.le, h2.1.le⟩
  · cases s
    exacts [n2', n1']
  · cases s
    exacts [n1', n2']
  · intro w hw w' hw' e
    have c1 : p.F (pt w) ∈ p.U := (hp.2 s).1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hw)
    have c2 : p'.F (pt w') ∈ p'.U := (hp'.2 s).1.1.1.2.2.1.mapsTo (mem_image_of_mem pt hw')
    have e1 := (chart_coord (hp.2 s).1 (hfin hp).1).1 w hw
    have e2 := (chart_coord (hp'.2 s).1 (hfin hp').1).1 w' hw'
    rw [e1, e] at c1
    rw [e2] at c2
    exact disjoint_left.1 hdisj c1 c2

/-! ## The order on the walls -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- The pieces of one half come in the same order on the two walls. -/
def SameOrder (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q := rootWalls γ (h x) η
    ∀ e : Side, ∀ d, IsHalfCut γ q e d → ∀ m m', (d.out m).isSome → (d.out m').isSome →
      (d.piece m).a .left < (d.piece m').a .left → (d.piece m).a .right < (d.piece m').a .right

/-- The time intervals of the pieces carry all the length of each wall. -/
def FullLength (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    let q := rootWalls γ (h x) η
    ∀ e : Side, ∀ d, IsHalfCut γ q e d → ∀ s : Side,
      wallLen γ (h x) (halfWalls e q.2 s)
        (⋃ m ∈ {m | (d.out m).isSome}, Ioo ((d.piece m).a s) ((d.piece m).b s))ᶜ = 0

/-- **The order of the pieces on the walls.** -/
theorem wallOrder_of (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hgood : RootGood γ P h ξ) (hsame : SameOrder γ P h ξ) (hfull : FullLength γ P h ξ) :
    WallOrder γ P h ξ := by
  filter_upwards [hgood, hsame, hfull] with x hg hS hF
  intro η q e d hd s
  refine ⟨fun m m' hm hm' hmm => ?_, hF e d hd s⟩
  obtain ⟨S, h0, hG⟩ := hg
  change GoodWalks γ (h x) η S at hG
  set A : Side → Curve := halfWalls e q.2 with hAdef
  have hAw : A = fun s => walk (γ ^ 2) η 0 (e.select s.opp s) := by
    funext s
    rw [hAdef]
    cases e <;> cases s <;> rfl
  have hsep : Separated A := by
    rw [hAw]
    exact separated_walks hG h0 (fun s => e.select s.opp s) fun s => by cases e <;> cases s <;> rfl
  have hpole : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, (A s).run t ≠ pole := by
    intro s t ht hc
    have hends := (hG.ends 0 h0 (e.select s.opp s)).2.2
    have : t ∈ (A s).times pole := ⟨Ioo_subset_Icc_self ht, hc⟩
    rw [hAw] at this
    simp only at this
    rw [hends] at this
    exact ht.2.ne this
  -- the single bead
  have hbead : ∀ k, (d.out k).isSome → d.idx k = 0 ∧ IsPiece planeRegion A (d.piece k) := by
    intro k hk
    obtain ⟨⟨l, g⟩, hg'⟩ := Option.isSome_iff_exists.1 hk
    obtain ⟨l', h', c', hr, hp, -⟩ := hd.1 k l g hg'
    unfold RawChain.single at hr
    split_ifs at hr with h1
    have hq : (h', c') = q := (Prod.mk.inj (Option.some.inj hr)).2.symm
    have hc : c' = q.2 := congrArg Prod.snd hq
    subst hc
    exact ⟨h1, hp⟩
  have hU : (d.piece m).U ≠ (d.piece m').U := fun e' =>
    hmm (hd.2.1 m m' hm hm' ((hbead m hm).1.trans (hbead m' hm').1.symm) e')
  have hdis := fun t => disjoint_intervals hsep hpole (hbead m hm).2 (hbead m' hm').2 hU t
  have hne : ∀ k, (d.out k).isSome → ∀ t, (d.piece k).a t < (d.piece k).b t := fun k hk t =>
    ((hbead k hk).2.2 t).2.2.1
  -- the order of two intervals which do not meet
  have sep : ∀ {a b a' b' : ℝ}, a < b → a' < b' → Disjoint (Ioo a b) (Ioo a' b') → a < a' → b ≤ a' := by
    intro a b a' b' _ h2 h3 h4
    rw [Ioo_disjoint_Ioo] at h3
    rcases min_le_iff.1 h3 with h5 | h5 <;> rcases le_max_iff.1 h5 with h6 | h6 <;> linarith
  have hlab : ∀ k k', (d.out k).isSome → (d.out k').isSome → (d.piece k).a .left < (d.piece k').a .left →
      lab d.out k < lab d.out k' ∧ (d.piece k).a s < (d.piece k').a s := by
    intro k k' hk hk' hlt
    refine ⟨(hd.2.2.2 k k' hk hk').2 (Or.inr ⟨(hbead k hk).1.trans (hbead k' hk').1.symm, hlt⟩), ?_⟩
    cases s
    exacts [hlt, hS e d hd k k' hk hk' hlt]
  have hal : (d.piece m).a .left ≠ (d.piece m').a .left := by
    intro e'
    have h1 := hne m hm .left
    have h2 := hne m' hm' .left
    have h3 := hdis .left
    rw [Ioo_disjoint_Ioo, ← e', max_self] at h3
    rw [← e'] at h2
    exact absurd h3 (not_le.2 (lt_min h1 h2))
  rcases lt_or_gt_of_ne hal with hlt | hlt
  · obtain ⟨hl, ha⟩ := hlab m m' hm hm' hlt
    exact Or.inl ⟨hl, sep (hne m hm s) (hne m' hm' s) (hdis s) ha⟩
  · obtain ⟨hl, ha⟩ := hlab m' m hm' hm hlt
    exact Or.inr ⟨hl, sep (hne m' hm' s) (hne m hm s) (hdis s).symm ha⟩

end MoT.Pf.S19_N1o
