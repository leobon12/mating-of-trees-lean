import MoT.Num.N24_10Arc
import IGBlueprint.S36Jordan
import IGBlueprint.Lib.N49_2FinAsm
import IGBlueprint.Lib.N47_2FinRnd

/-!
# 24.10: paths without thin intervals in all round charts of a compact family

`Hv v`: the round chart with centre `v` on the closed half-plane, with values in the plane; it is continuous in `v` too (`Hv_cont`). `Gd c δ r`: the paths so that
in each chart `Hv v`, `|v| = 1`, `im v ≥ c`, every time interval with an image larger than `δ` covers a disk of radius `r`. This set is closed
(`isClosed_Gd`), so there is no question of measurability. `Fat p`: each nondegenerate time interval of `p` covers an open set. A fat path is in `Gd c δ r`
for some `r > 0` (`Fat.good`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real ENNReal

namespace MoT.Num.N24_10

open IGBlueprint.Lib.N33_1Fin (hd)

local notation "I" => unitInterval

variable {c : ℝ} {v : ℂ}

/-! ### The change of the centre -/

/-- The change from the round chart with the centre `i` of the half-plane to the one with the centre `v`. -/
def swing (v z : ℂ) : ℂ := ((Complex.I - v) + (Complex.I + v) * z) / ((Complex.I - star v) + (Complex.I + star v) * z)

theorem swing_sq (hv : ‖v‖ = 1) : ‖Complex.I - star v‖ ^ 2 = 2 + 2 * v.im ∧ ‖Complex.I + star v‖ ^ 2 = 2 - 2 * v.im ∧
    ‖Complex.I - v‖ ^ 2 = 2 - 2 * v.im ∧ ‖Complex.I + v‖ ^ 2 = 2 + 2 * v.im := by
  have h1 : v.re * v.re + v.im * v.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hv, one_pow]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> simp <;> nlinarith

theorem swing_den (hv : ‖v‖ = 1) (h0 : 0 < v.im) {z : ℂ} (hz : ‖z‖ ≤ 1) : v.im ≤ ‖(Complex.I - star v) + (Complex.I + star v) * z‖ ∧
    ‖(Complex.I - star v) + (Complex.I + star v) * z‖ ≤ 4 := by
  obtain ⟨h1, h2, -, -⟩ := swing_sq hv
  have h3 : v.im ≤ 1 := hv ▸ (le_abs_self _).trans (Complex.abs_im_le_norm v)
  have a1 := norm_nonneg (Complex.I - star v)
  have a2 := norm_nonneg (Complex.I + star v)
  have a3 : ‖Complex.I - star v‖ ≤ 2 := by nlinarith
  have a4 : ‖Complex.I + star v‖ ≤ 2 := by nlinarith
  have h4 : ‖(Complex.I + star v) * z‖ ≤ ‖Complex.I + star v‖ := by rw [norm_mul]; nlinarith [norm_nonneg z]
  constructor
  · have h5 := norm_sub_norm_le (Complex.I - star v) (-((Complex.I + star v) * z))
    rw [norm_neg, sub_neg_eq_add] at h5
    have h6 : (‖Complex.I - star v‖ - ‖Complex.I + star v‖) * (‖Complex.I - star v‖ + ‖Complex.I + star v‖) = 4 * v.im := by nlinarith
    have h7 : v.im ≤ ‖Complex.I - star v‖ - ‖Complex.I + star v‖ := by
      by_contra! hlt
      rcases le_or_gt (‖Complex.I - star v‖ - ‖Complex.I + star v‖) 0 with h8 | h8
      · nlinarith [mul_nonneg (neg_nonneg.2 h8) (add_nonneg a1 a2)]
      · nlinarith [mul_le_mul_of_nonneg_left (add_le_add a3 a4) h8.le]
    linarith
  · exact (norm_add_le _ _).trans (by linarith)

/-- The round chart as a function of the centre too. -/
def Hv (v : ℂ) (x : Sph) : ℂ := swing v (value (roundIn Complex.I x))

/-- The compact arc of the centres. -/
def Kc (c : ℝ) : Set ℂ := {v | ‖v‖ = 1 ∧ c ≤ v.im}

theorem Kc_mem (hc : 0 < c) (hv : v ∈ Kc c) : v ∈ H := hc.trans_le hv.2

theorem isCompact_Kc : IsCompact (Kc c) := by
  refine (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ fun v hv => mem_closedBall_zero_iff.2 hv.1.le
  exact (isClosed_eq continuous_norm continuous_const).inter (isClosed_le continuous_const Complex.continuous_im)

theorem Hv_pt (hc : 0 < c) (hv : v ∈ Kc c) {y : ℂ} (hy : 0 ≤ y.im) : Hv v (pt y) = hd v y := by
  unfold Hv
  rw [N47_2Fin.roundIn_pt N49_2Fin.I_mem hy]
  show swing v (hd Complex.I y) = _
  have h1 : y - star Complex.I ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  have h2 : y - star v ≠ 0 := fun h => by
    have := congrArg Complex.im h
    have hv0 := hc.trans_le hv.2
    simp at this; linarith
  have e : (Complex.I - star v) + (Complex.I + star v) * ((y - Complex.I) / (y - star Complex.I)) = 2 * Complex.I * (y - star v) / (y - star Complex.I) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    simp only [Complex.star_def, Complex.conj_I]; ring
  have e' : (Complex.I - v) + (Complex.I + v) * ((y - Complex.I) / (y - star Complex.I)) = 2 * Complex.I * (y - v) / (y - star Complex.I) := by
    rw [eq_div_iff h1, add_mul, mul_assoc, div_mul_cancel₀ _ h1]
    simp only [Complex.star_def, Complex.conj_I]; ring
  unfold swing hd
  rw [e, e', div_div_div_cancel_right₀ h1, mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

theorem Hv_pole (hc : 0 < c) (hv : v ∈ Kc c) : Hv v pole = 1 := by
  unfold Hv
  rw [N47_2Fin.roundIn_pole N49_2Fin.I_mem]
  show swing v 1 = 1
  have h1 := (swing_den hv.1 (hc.trans_le hv.2) (z := 1) (by simp)).1
  unfold swing
  have e : (Complex.I - v) + (Complex.I + v) * 1 = (Complex.I - star v) + (Complex.I + star v) * 1 := by ring
  rw [e, div_self]
  exact norm_pos_iff.1 ((hc.trans_le hv.2).trans_le h1)

theorem Hv_spec (hc : 0 < c) (hv : v ∈ Kc c) {x : Sph} (hx : x ∈ closure half) : roundIn v x = pt (Hv v x) := by
  induction x using OnePoint.rec with
  | infty => exact (N47_2Fin.roundIn_pole (Kc_mem hc hv)).trans (by rw [show (OnePoint.infty : Sph) = pole from rfl, Hv_pole hc hv])
  | coe y =>
    have hy : 0 ≤ y.im := N47_2Fin.mem_chalf.1 hx
    exact (N47_2Fin.roundIn_pt (Kc_mem hc hv) hy).trans (by rw [← Hv_pt hc hv hy]; rfl)

theorem norm_value {x : Sph} (hx : x ∈ closure half) : ‖value (roundIn Complex.I x)‖ ≤ 1 := by
  have h := (N47_2Fin.dth_roundIn N49_2Fin.I_mem hx).1
  rw [N47_2Fin.cdisc_eq] at h
  obtain ⟨z, hz, e⟩ := h
  rw [← e]
  exact mem_closedBall_zero_iff.1 hz

/-- Joint continuity. -/
theorem Hv_cont (hc : 0 < c) : ContinuousOn (fun q : ℂ × Sph => Hv q.1 q.2) (Kc c ×ˢ closure half) := by
  have h1 : ContinuousOn (fun x : Sph => value (roundIn Complex.I x)) (closure half) := by
    have h2 := N47_2Fin.continuousOn_roundIn N49_2Fin.I_mem
    intro x hx
    have h3 := (N47_2Fin.dth_roundIn N49_2Fin.I_mem hx).1
    rw [N47_2Fin.cdisc_eq] at h3
    obtain ⟨z, -, e⟩ := h3
    have h4 : ContinuousAt value (roundIn Complex.I x) := by
      rw [← e]
      exact OnePoint.continuousAt_coe.2 continuousAt_id
    exact h4.comp_continuousWithinAt (h2 x hx)
  have h3 : ContinuousOn (fun q : ℂ × Sph => value (roundIn Complex.I q.2)) (Kc c ×ˢ closure half) := h1.comp continuousOn_snd fun q hq => hq.2
  unfold Hv swing
  refine ContinuousOn.div ?_ ?_ fun q hq => ?_
  · exact (continuousOn_const.sub continuousOn_fst).add ((continuousOn_const.add continuousOn_fst).mul h3)
  · have h4 : ContinuousOn (fun q : ℂ × Sph => star q.1) (Kc c ×ˢ closure half) := (continuous_star.comp continuous_fst).continuousOn
    exact (continuousOn_const.sub h4).add ((continuousOn_const.add h4).mul h3)
  · exact norm_pos_iff.1 ((hc.trans_le hq.1.2).trans_le (swing_den hq.1.1 (hc.trans_le hq.1.2) (norm_value hq.2)).1)

/-- An open set of the half-plane covers a disk, for all near centres. -/
theorem Hv_ball (hc : 0 < c) {v₀ : ℂ} (hv₀ : v₀ ∈ Kc c) {E : Set ℂ} (hE : IsOpen E) {z : ℂ} (hz : z ∈ E) (hzH : z ∈ H) :
    ∃ ρ > 0, ∀ᶠ v in 𝓝 v₀, v ∈ Kc c → closedBall (hd v₀ z) ρ ⊆ (fun y => Hv v (pt y)) '' (E ∩ H) := by
  have hv0 := Kc_mem hc hv₀
  have hn : ‖hd v₀ z‖ < 1 := N47_2Fin.norm_hd_lt hv0 hzH
  have h1 : (1 : ℂ) - hd v₀ z ≠ 0 := fun h => by
    rw [← sub_eq_zero.1 h, norm_one] at hn; exact lt_irrefl _ hn
  have hz0 : z - star v₀ ≠ 0 := fun h => by
    have h2 := congrArg Complex.im h
    have h3 : (0 : ℝ) < v₀.im := hv0
    have h4 : (0 : ℝ) < z.im := hzH
    simp at h2; linarith
  have e : (v₀ - hd v₀ z * star v₀) / (1 - hd v₀ z) = z := by
    rw [div_eq_iff h1]; unfold hd; field_simp; ring
  have h2 : ContinuousAt (fun q : ℂ × ℂ => (q.1 - q.2 * star q.1) / (1 - q.2)) (v₀, hd v₀ z) := by
    refine ContinuousAt.div ?_ ?_ h1
    · exact continuousAt_fst.sub (continuousAt_snd.mul (continuous_star.continuousAt.comp continuousAt_fst))
    · exact continuousAt_const.sub continuousAt_snd
  have hHo : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have h3 : ∀ᶠ q : ℂ × ℂ in 𝓝 (v₀, hd v₀ z), (q.1 - q.2 * star q.1) / (1 - q.2) ∈ E ∩ H ∧ 1 - q.2 ≠ 0 := by
    refine (h2.eventually_mem ?_).and ((continuousAt_const.sub continuousAt_snd).eventually_ne h1)
    show E ∩ H ∈ 𝓝 ((v₀ - hd v₀ z * star v₀) / (1 - hd v₀ z))
    rw [e]
    exact (hE.inter hHo).mem_nhds ⟨hz, hzH⟩
  rw [nhds_prod_eq] at h3
  obtain ⟨p, hp, q, hq, h4⟩ := eventually_prod_iff.1 h3
  obtain ⟨ρ, hρ, h5⟩ := nhds_basis_closedBall.eventually_iff.1 hq
  refine ⟨ρ, hρ, hp.mono fun v hv hvK w hw => ?_⟩
  obtain ⟨h6, h7⟩ := h4 hv (h5 hw)
  refine ⟨_, h6, ?_⟩
  have h8 : (0 : ℝ) < v.im := hc.trans_le hvK.2
  have h9 : v - star v ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp at this; linarith
  show Hv v (pt ((v - w * star v) / (1 - w))) = w
  have h10 : 0 < ((v - w * star v) / (1 - w)).im := h6.2
  rw [Hv_pt hc hvK h10.le]
  unfold hd
  rw [show (v - w * star v) / (1 - w) - v = w * (v - star v) / (1 - w) by rw [eq_div_iff h7, sub_mul, div_mul_cancel₀ _ h7]; ring,
    show (v - w * star v) / (1 - w) - star v = (v - star v) / (1 - w) by rw [eq_div_iff h7, sub_mul, div_mul_cancel₀ _ h7]; ring,
    div_div_div_cancel_right₀ h7, mul_div_cancel_right₀ _ h9]

attribute [irreducible] Hv

theorem Hv_tendsto (hc : 0 < c) {ι : Type*} {l : Filter ι} {a : ι → ℂ} {b : ι → Sph} {x : Sph} (hv : v ∈ Kc c) (hx : x ∈ closure half)
    (ha : Tendsto a l (𝓝 v)) (hb : Tendsto b l (𝓝 x)) (h : ∀ᶠ i in l, a i ∈ Kc c ∧ b i ∈ closure half) :
    Tendsto (fun i => Hv (a i) (b i)) l (𝓝 (Hv v x)) := by
  have h1 : ContinuousWithinAt (fun q : ℂ × Sph => Hv q.1 q.2) (Kc c ×ˢ closure half) (v, x) := Hv_cont hc (v, x) (mk_mem_prod hv hx)
  have h2 : Tendsto (fun i => (a i, b i)) l (𝓝[Kc c ×ˢ closure half] (v, x)) :=
    tendsto_nhdsWithin_iff.2 ⟨ha.prodMk_nhds hb, h.mono fun i hi => mk_mem_prod hi.1 hi.2⟩
  exact Tendsto.comp (g := fun q : ℂ × Sph => Hv q.1 q.2) (f := fun i => (a i, b i)) h1 h2

/-- Limits along an ultrafilter in a compact set. -/
theorem ult_lim {ι X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsCompact S) (f : Ultrafilter ι) {Z : ι → X} (h : ∀ᶠ i in (f : Filter ι), Z i ∈ S) :
    ∃ z ∈ S, Tendsto Z f (𝓝 z) := by
  obtain ⟨z, hz, h1⟩ := hS.ultrafilter_le_nhds (f.map Z) (by rw [le_principal_iff]; exact h)
  exact ⟨z, hz, h1⟩

/-! ### Good paths -/

/-- Paths in the closed half-plane so that each interval with a large image contains a disk. -/
def Gd (c δ r : ℝ) : Set RawCurve := {p | (∀ u, p u ∈ closure half) ∧ ∀ v ∈ Kc c, ∀ s t : I, ∀ u ∈ Icc s t, ∀ w ∈ Icc s t,
  δ < dist (Hv v (p u)) (Hv v (p w)) → ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z r, ∃ x ∈ Icc s t, Hv v (p x) = y}

theorem Gd_anti {δ r r' : ℝ} (h : r' ≤ r) : Gd c δ r ⊆ Gd c δ r' := fun p ⟨h1, h2⟩ => ⟨h1, fun v hv s t u hu w hw hd => by
  obtain ⟨z, hz, h3⟩ := h2 v hv s t u hu w hw hd
  exact ⟨z, hz, fun y hy => h3 y (closedBall_subset_closedBall h hy)⟩⟩

theorem isClosed_Gd (hc : 0 < c) (δ r : ℝ) : IsClosed (Gd c δ r) := by
  refine isClosed_iff_ultrafilter.2 fun p f hf hm => ?_
  have hev : ∀ {τ : RawCurve → I} {x : I}, Tendsto τ f (𝓝 x) → Tendsto (fun q : RawCurve => q (τ q)) f (𝓝 (p x)) := fun {τ x} hτ =>
    (continuous_eval.tendsto (p, x)).comp ((show Tendsto id (f : Filter RawCurve) (𝓝 p) from hf).prodMk_nhds hτ)
  have hcl : ∀ u, p u ∈ closure half := fun u => isClosed_closure.mem_of_tendsto (hev (τ := fun _ => u) tendsto_const_nhds) (by
    filter_upwards [hm] with q hq using hq.1 u)
  have hH : ∀ v ∈ Kc c, ∀ {τ : RawCurve → I} {x : I}, Tendsto τ f (𝓝 x) → Tendsto (fun q : RawCurve => Hv v (q (τ q))) f (𝓝 (Hv v (p x))) := by
    intro v hv τ x hτ
    refine Hv_tendsto hc hv (hcl x) tendsto_const_nhds (hev hτ) ?_
    filter_upwards [hm] with q hq using ⟨hv, hq.1 _⟩
  refine ⟨hcl, fun v hv s t u hu w hw hd => ?_⟩
  have h1 : ∀ᶠ q : RawCurve in f, δ < dist (Hv v (q u)) (Hv v (q w)) :=
    ((hH v hv (τ := fun _ => u) tendsto_const_nhds).dist (hH v hv (τ := fun _ => w) tendsto_const_nhds)).eventually (lt_mem_nhds hd)
  have h2 : ∀ᶠ q : RawCurve in f, ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z r, ∃ x ∈ Icc s t, Hv v (q x) = y := by
    filter_upwards [hm, h1] with q hq hq1 using hq.2 v hv s t u hu w hw hq1
  obtain ⟨Z, hZ⟩ := h2.choice
  obtain ⟨z, hz, hzl⟩ := ult_lim (isCompact_closedBall (0 : ℂ) 1) f (hZ.mono fun q hq => hq.1)
  refine ⟨z, hz, fun y hy => ?_⟩
  have h3 : ∀ᶠ q : RawCurve in f, ∃ x ∈ Icc s t, Hv v (q x) = y + (Z q - z) := hZ.mono fun q hq => hq.2 _ (by
    rw [mem_closedBall, dist_eq_norm] at hy ⊢
    rwa [show y + (Z q - z) - Z q = y - z by ring])
  obtain ⟨τ, hτ⟩ := h3.choice
  obtain ⟨x, hx, hxl⟩ := ult_lim (isCompact_Icc (a := s) (b := t)) f (hτ.mono fun q hq => hq.1)
  refine ⟨x, hx, tendsto_nhds_unique (hH v hv (τ := τ) hxl) ?_⟩
  have h4 : Tendsto (fun q => y + (Z q - z)) f (𝓝 (y + (z - z))) := tendsto_const_nhds.add ((show Tendsto Z f (𝓝 z) from hzl).sub_const z)
  rw [sub_self, add_zero] at h4
  exact h4.congr' (hτ.mono fun q hq => hq.2.symm)

/-- Each nondegenerate time interval covers an open set of the half-plane. -/
def Fat (p : RawCurve) : Prop := ∀ s t : I, s < t → ∃ E : Set ℂ, IsOpen E ∧ E.Nonempty ∧ E ⊆ H ∧ ∀ y ∈ E, ∃ x ∈ Icc s t, p x = pt y

/-- **A fat path is good for some radius.** -/
theorem Fat.good (hc : 0 < c) {p : RawCurve} (hp : ∀ u, p u ∈ closure half) (hf : Fat p) {δ : ℝ} (hδ : 0 < δ) : ∃ n : ℕ, p ∈ Gd c δ ((n : ℝ) + 1)⁻¹ := by
  by_contra! hno
  have h1 : ∀ n : ℕ, ∃ v ∈ Kc c, ∃ s t : I, ∃ u ∈ Icc s t, ∃ w ∈ Icc s t, δ < dist (Hv v (p u)) (Hv v (p w)) ∧
      ¬ ∃ z ∈ closedBall (0 : ℂ) 1, ∀ y ∈ closedBall z ((n : ℝ) + 1)⁻¹, ∃ x ∈ Icc s t, Hv v (p x) = y := fun n => by
    by_contra! h
    refine hno n ⟨hp, fun v hv s t u hu w hw hd => ?_⟩
    obtain ⟨z, hz, h3⟩ := h v hv s t u hu w hw hd
    exact ⟨z, hz, h3⟩
  choose v hv s t u hu w hw hd hb using h1
  let f : Ultrafilter ℕ := hyperfilter ℕ
  have hft : (f : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  obtain ⟨v₀, hv₀, hvl⟩ := ult_lim (isCompact_Kc (c := c)) f (Eventually.of_forall hv)
  have hlim : ∀ τ : ℕ → I, ∃ x, Tendsto τ f (𝓝 x) := fun τ => by
    obtain ⟨x, -, hx⟩ := ult_lim isCompact_univ f (Eventually.of_forall fun n => mem_univ (τ n))
    exact ⟨x, hx⟩
  obtain ⟨s₀, hs⟩ := hlim s
  obtain ⟨t₀, ht⟩ := hlim t
  obtain ⟨u₀, hu'⟩ := hlim u
  obtain ⟨w₀, hw'⟩ := hlim w
  have hH : ∀ {τ : ℕ → I} {x : I}, Tendsto τ f (𝓝 x) → Tendsto (fun n => Hv (v n) (p (τ n))) f (𝓝 (Hv v₀ (p x))) := fun {τ x} hτ =>
    Hv_tendsto hc hv₀ (hp x) hvl ((p.continuous.tendsto x).comp hτ) (Eventually.of_forall fun n => ⟨hv n, hp _⟩)
  have h2 : δ ≤ dist (Hv v₀ (p u₀)) (Hv v₀ (p w₀)) := ge_of_tendsto ((hH hu').dist (hH hw')) (Eventually.of_forall fun n => (hd n).le)
  have h3 : u₀ ≠ w₀ := fun h => by rw [h, dist_self] at h2; linarith
  have hst : s₀ < t₀ := by
    have a1 := le_of_tendsto_of_tendsto' hs hu' fun n => (hu n).1
    have a2 := le_of_tendsto_of_tendsto' hu' ht fun n => (hu n).2
    have a3 := le_of_tendsto_of_tendsto' hs hw' fun n => (hw n).1
    have a4 := le_of_tendsto_of_tendsto' hw' ht fun n => (hw n).2
    refine lt_of_le_of_ne (a1.trans a2) fun h => h3 ?_
    subst h
    exact (le_antisymm a2 a1).trans (le_antisymm a4 a3).symm
  obtain ⟨s₁, h4, h4'⟩ := exists_between hst
  obtain ⟨t₁, h5, h5'⟩ := exists_between h4'
  obtain ⟨E, hE, ⟨z, hz⟩, hEH, hcov⟩ := hf s₁ t₁ h5
  obtain ⟨ρ, hρ, hball⟩ := Hv_ball hc hv₀ hE hz (hEH hz)
  have h6 : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ ≤ ρ := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    filter_upwards [this.eventually (gt_mem_nhds hρ)] with n hn
    rw [← one_div]; exact hn.le
  obtain ⟨n, h7, h8, h9, h10⟩ := ((hvl.eventually hball).and ((hs.eventually (gt_mem_nhds h4)).and ((ht.eventually (lt_mem_nhds h5')).and (h6.filter_mono hft)))).exists
  refine hb n ⟨N33_1Fin.hd v₀ z, ?_, fun y hy => ?_⟩
  · exact mem_closedBall_zero_iff.2 (N47_2Fin.norm_hd_lt (Kc_mem hc hv₀) (hEH hz)).le
  · obtain ⟨e, he, rfl⟩ := h7 (hv n) (closedBall_subset_closedBall h10 hy)
    obtain ⟨x, hx, hxe⟩ := hcov e he.1
    exact ⟨x, ⟨h8.le.trans hx.1, hx.2.trans h9.le⟩, by rw [hxe]⟩

end MoT.Num.N24_10
