import IGBlueprint.Lib.N65_4FinT7
import IGBlueprint.Lib.N67_1FinSht

/-!
# 24.8: the local description at real points under `z ↦ l z + τ`, first part

The charts, the slits, the cuts and the restarts are moved by the affine map; the field `g'` of the image has the field `g` as its pull-back (`Fit`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real
open IGBlueprint.Lib.N59_1Fin
open IGBlueprint.Lib.N27_4Fin (Plate)
open IGBlueprint.Lib.N62_8Fin (Sample)
open IGBlueprint.Lib.N67_1Fin (Pic)
open QuantumZipper (Hbar)

namespace MoT.Num.N24_8

/-- The affine map. -/
def mv (l τ : ℝ) : ℂ → ℂ := fun z => l * z + τ

/-- The affine map on the sphere. -/
def mvS (l τ : ℝ) : SphereMap := atInfinity (mv l τ)

variable {l τ : ℝ}

theorem mv_real (x : ℝ) : mv l τ x = ((l * x + τ : ℝ) : ℂ) := by unfold mv; push_cast; ring
theorem mv_re (z : ℂ) : (mv l τ z).re = l * z.re + τ := by simp [mv]
theorem mv_im (z : ℂ) : (mv l τ z).im = l * z.im := by simp [mv]
theorem mvS_pt (z : ℂ) : mvS l τ (pt z) = pt (mv l τ z) := rfl
theorem mvS_pole : mvS l τ pole = pole := rfl
theorem mvS_real (x : ℝ) : mvS l τ (realPt x) = realPt (l * x + τ) := congrArg pt (mv_real x)

theorem mv_inj (hl : 0 < l) : Function.Injective (mv l τ) := fun a b h => by
  have h1 : (l : ℂ) * a = l * b := add_right_cancel h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hl.ne') h1

theorem mv_cont : Continuous (mv l τ) := by unfold mv; fun_prop
theorem mv_diff : Differentiable ℂ (mv l τ) := by unfold mv; fun_prop
theorem mv_up (hl : 0 < l) {z : ℂ} : mv l τ z ∈ H ↔ z ∈ H := by
  show 0 < (mv l τ z).im ↔ 0 < z.im
  rw [mv_im]; exact mul_pos_iff_of_pos_left hl

theorem mv_left (hl : 0 < l) (z : ℂ) : mv l⁻¹ (-(l⁻¹ * τ)) (mv l τ z) = z := by
  have : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  unfold mv; push_cast; field_simp; ring

theorem mv_right (hl : 0 < l) (z : ℂ) : mv l τ (mv l⁻¹ (-(l⁻¹ * τ)) z) = z := by
  have : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
  unfold mv; push_cast; field_simp; ring

def mvH (hl : 0 < l) (τ : ℝ) : ℂ ≃ₜ ℂ where
  toFun := mv l τ
  invFun := mv l⁻¹ (-(l⁻¹ * τ))
  left_inv := mv_left hl
  right_inv := mv_right hl
  continuous_toFun := mv_cont
  continuous_invFun := mv_cont

theorem mvS_cont (hl : 0 < l) : Continuous (mvS l τ) := (mvH hl τ).onePointCongr.continuous
theorem mvS_inj (hl : 0 < l) : Function.Injective (mvS l τ) := (mvH hl τ).onePointCongr.injective

theorem mvS_half (hl : 0 < l) {x : Sph} : mvS l τ x ∈ half ↔ x ∈ half := by
  induction x using OnePoint.rec with
  | infty => exact ⟨fun ⟨z, _, h⟩ => absurd h (OnePoint.coe_ne_infty z), fun ⟨z, _, h⟩ => absurd h (OnePoint.coe_ne_infty z)⟩
  | coe z =>
    constructor
    · rintro ⟨y, hy, h⟩
      rw [show y = mv l τ z from OnePoint.coe_injective h] at hy
      exact ⟨z, (mv_up hl).1 hy, rfl⟩
    · rintro ⟨y, hy, h⟩
      rw [show y = z from OnePoint.coe_injective h] at hy
      exact ⟨_, (mv_up hl).2 hy, rfl⟩

theorem mvS_value {x : Sph} (hx : x ≠ pole) : value (mvS l τ x) = mv l τ (value x) := by
  induction x using OnePoint.rec with
  | infty => exact absurd rfl hx
  | coe z => rfl

theorem mv_side (hl : 0 < l) (σ : Side) (x y : ℝ) : 0 < σ.sign * (l * x + τ - (l * y + τ)) ↔ 0 < σ.sign * (x - y) := by
  rw [show σ.sign * (l * x + τ - (l * y + τ)) = l * (σ.sign * (x - y)) by ring]; exact mul_pos_iff_of_pos_left hl

theorem mv_side' (hl : 0 < l) (σ : Side) (x y : ℝ) : 0 ≤ σ.sign * (l * x + τ - (l * y + τ)) ↔ 0 ≤ σ.sign * (x - y) := by
  rw [show σ.sign * (l * x + τ - (l * y + τ)) = l * (σ.sign * (x - y)) by ring]; exact mul_nonneg_iff_of_pos_left hl

/-- The field `g'` in the image plane has the pull-back `g`. -/
def Fit (l τ : ℝ) (g g' : HField) : Prop := pullAdd hWin (mv l τ) (fun _ => 0) g' = g

theorem Fit.shift (hl : 0 < l) {g g' : HField} (h : Fit l τ g g') (c : ℝ) : Fit l τ (shift g c) (shift g' c) := by
  unfold Fit at h ⊢
  rw [← h]
  exact N21_2.pullAdd_shift_window (U := hWin) (V := hWin) (f := mv l τ) mv_diff.differentiableOn (mv_inj hl).injOn (fun z (hz : z ∈ H) => (mv_up hl).2 hz) continuousOn_const g' c

/-- **The field in a moved chart.** -/
theorem Fit.coord (hl : 0 < l) {g g' : HField} (h : Fit l τ g g') {f : ℂ → ℂ} {θ : ℂ → ℝ} (hf : Plate f θ) (χ : ℝ) :
    coordField hWin (mv l τ ∘ f) θ χ g' = coordField hWin f θ χ g := by
  unfold Fit at h
  unfold coordField
  rw [← h]
  have := N4_6FieldCompose.pullAdd_comp (U := hWin) (V := hWin) (W := hWin) (f := mv l τ) (g := f) (a := fun _ => 0) (b := fun z => -χ * θ z)
    mv_diff.differentiableOn (mv_inj hl).injOn (fun z (hz : z ∈ H) => (mv_up hl).2 hz) continuousOn_const hf.hol hf.inj hf.up (continuousOn_const.mul hf.lift.1) g'
  rw [this]
  congr 1; funext z; ring

theorem plate_mv (hl : 0 < l) {f : ℂ → ℂ} {θ : ℂ → ℝ} (hf : Plate f θ) : Plate (mv l τ ∘ f) θ where
  cont := mv_cont.comp_continuousOn hf.cont
  hol := mv_diff.comp_differentiableOn hf.hol
  inj := (mv_inj hl).comp_injOn hf.inj
  up := fun z hz => (mv_up hl).2 (hf.up hz)
  far := by
    have h1 : Tendsto (fun z => l * ‖f z‖ - |τ|) (Bornology.cobounded ℂ ⊓ 𝓟 Hbar) atTop :=
      tendsto_atTop_add_const_right _ _ (hf.far.const_mul_atTop hl)
    refine tendsto_atTop_mono (fun z => ?_) h1
    have h2 : ‖(l : ℂ) * f z‖ = l * ‖f z‖ := by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    have h3 := norm_sub_le ((l : ℂ) * f z + τ) (τ : ℂ)
    rw [add_sub_cancel_right, h2, Complex.norm_real, Real.norm_eq_abs] at h3
    show l * ‖f z‖ - |τ| ≤ ‖(l : ℂ) * f z + τ‖
    linarith
  lift := by
    refine ⟨hf.lift.1, fun z hz => ?_⟩
    have hd : DifferentiableAt ℂ f z := (hf.hol z hz).differentiableAt (N59_2Fin.isOpen_uh.mem_nhds hz)
    have e : deriv (mv l τ ∘ f) z = l * deriv f z := by
      have h1 : HasDerivAt (fun z => (l : ℂ) * f z + τ) (l * deriv f z) z := (hd.hasDerivAt.const_mul _).add_const _
      exact h1.deriv
    obtain ⟨h1, h2⟩ := hf.lift.2 z hz
    rw [e]
    refine ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 hl.ne') h1, ?_⟩
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hl]
    conv_lhs => rw [h2]
    push_cast; ring

theorem slit_mv (hl : 0 < l) {r : ℝ} {T : Set ℂ} {a : ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ} (h : Slit r T a f θ) :
    Slit (l * r + τ) (mv l τ '' T) (mv l τ a) (mv l τ ∘ f) θ where
  plate := plate_mv hl h.plate
  closed := (mvH hl τ).isClosedMap _ h.closed
  disj := fun z hz ⟨w, hw, e⟩ => h.disj z hz (mv_inj hl e ▸ hw)
  tip := congrArg (mv l τ) h.tip
  mem := mem_image_of_mem _ h.mem
  bd := fun s x hx => (h.bd s x hx).imp (mem_image_of_mem _) fun ⟨h1, h2⟩ => by
    refine ⟨by show (mv l τ (f x)).im = 0; rw [mv_im, h1, mul_zero], ?_⟩
    show 0 < s.sign * ((mv l τ (f x)).re - (l * r + τ))
    rw [mv_re]; exact (mv_side hl s _ _).2 h2
  flat := fun x hx h1 => h.flat x hx fun h2 => h1 (mem_image_of_mem _ h2)

theorem tip_mv (hl : 0 < l) {r y : ℝ} {σ : Side} {T : Set ℂ} {f : ℂ → ℂ} {θ : ℂ → ℝ} (h : Tip r σ T y f θ) :
    Tip (l * r + τ) σ (mv l τ '' T) (l * y + τ) (mv l τ ∘ f) θ where
  toSlit := by have := slit_mv (τ := τ) hl h.toSlit; rwa [mv_real] at this
  side := (mv_side hl σ _ _).2 h.side
  free := fun x hx ⟨w, hw, e⟩ => h.free x hx (mv_inj hl e ▸ hw)

/-! ### The curves -/

variable {A S : Curve} {φ : ℝ → ℝ} {t : ℝ}

/-- The moved curve and its clock. -/
structure Mvd (l τ : ℝ) (A : Curve) (φ : ℝ → ℝ) : Prop where
  pos : 0 < l
  simple : A.Simple
  pic : Pic (mvS l τ) A φ
  strict : StrictMonoOn φ (Icc 0 1)

theorem exists_mvd (hl : 0 < l) (hA : A.Simple) : ∃ φ, Mvd l τ A φ := by
  obtain ⟨φ, h1, h2⟩ := N67_1Fin.inj_pic (mvS_cont (τ := τ) hl) (mvS_inj hl) hA
  exact ⟨φ, hl, hA, h1, h2⟩

namespace Mvd

variable (M : Mvd l τ A φ)
include M

theorem img : (A.map (mvS l τ)).Simple := N67_1Fin.simple_map M.simple (mvS_cont M.pos) (mvS_inj M.pos)

theorem mem (ht : t ∈ Icc (0 : ℝ) 1) : φ t ∈ Icc (0 : ℝ) 1 := M.pic.mem ht

theorem inner (ht : t ∈ Ioo (0 : ℝ) 1) : φ t ∈ Ioo (0 : ℝ) 1 := M.pic.inner M.strict ht

theorem lt {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) : φ s < φ t ↔ s < t := M.strict.lt_iff_lt hs ht

/-- The times between two images. -/
theorem back {a t u : ℝ} (ha : 0 ≤ a) (ht : t ≤ 1) (hu : u ∈ Ioo (φ a) (φ t)) (hat : a ≤ t) : ∃ v ∈ Ioo a t, φ v = u := by
  obtain ⟨v, hv, e⟩ := M.pic.surj ha hat ht (Ioo_subset_Icc_self hu)
  refine ⟨v, ⟨lt_of_le_of_ne hv.1 fun h => ?_, lt_of_le_of_ne hv.2 fun h => ?_⟩, e⟩
  · rw [← e, ← h] at hu; exact lt_irrefl _ hu.1
  · rw [← e, h] at hu; exact lt_irrefl _ hu.2

theorem back0 {t a' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ha : a' ∈ Ico (0 : ℝ) (φ t)) : ∃ a ∈ Ico (0 : ℝ) t, φ a = a' := by
  obtain ⟨v, hv, e⟩ := M.pic.surj le_rfl ht.1 ht.2 (x := a') ⟨by rw [M.pic.zero]; exact ha.1, ha.2.le⟩
  exact ⟨v, ⟨hv.1, lt_of_le_of_ne hv.2 fun h => by rw [← e, h] at ha; exact lt_irrefl _ ha.2⟩, e⟩

theorem run (ht : t ∈ Icc (0 : ℝ) 1) : (A.map (mvS l τ)).run (φ t) = mvS l τ (A.run t) := M.pic.run t ht

theorem half (ht : t ∈ Icc (0 : ℝ) 1) : (A.map (mvS l τ)).run (φ t) ∈ half ↔ A.run t ∈ half := by rw [M.run ht]; exact mvS_half M.pos

theorem real_iff (ht : t ∈ Icc (0 : ℝ) 1) {x' : ℝ} (h : (A.map (mvS l τ)).run (φ t) = realPt x') : ∃ x : ℝ, x' = l * x + τ ∧ A.run t = realPt x := by
  rw [M.run ht] at h
  have e : mvS l τ (realPt (l⁻¹ * (x' - τ))) = realPt x' := by rw [mvS_real, mul_inv_cancel_left₀ M.pos.ne', sub_add_cancel]
  exact ⟨l⁻¹ * (x' - τ), by rw [mul_inv_cancel_left₀ M.pos.ne', sub_add_cancel], mvS_inj M.pos (h.trans e.symm)⟩

theorem lands (ht : t ∈ Icc (0 : ℝ) 1) : LandsAt (A.map (mvS l τ)) (φ t) ↔ LandsAt A t := by
  rw [landsAt_iff M.img (M.mem ht).2, landsAt_iff M.simple ht.2]
  constructor
  · rintro ⟨a', ha', h⟩
    obtain ⟨a, ha, rfl⟩ := M.back0 ht ha'
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ht.2⟩
    refine ⟨a, ha, fun u hu => ?_⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    exact (M.half hu1).1 (h _ ⟨(M.lt ha1 hu1).2 hu.1, (M.lt hu1 ht).2 hu.2⟩)
  · rintro ⟨a, ha, h⟩
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ht.2⟩
    refine ⟨φ a, ⟨(M.mem ha1).1, (M.lt ha1 ht).2 ha.2⟩, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := M.back ha.1 ht.2 hu ha.2.le
    exact (M.half ⟨ha.1.trans hv.1.le, hv.2.le.trans ht.2⟩).2 (h v hv)

theorem line {r y : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : LineAt (A.map (mvS l τ)) (l * r + τ) (φ t) (l * y + τ) ↔ LineAt A r t y := by
  constructor
  · rintro ⟨a', ha', h⟩
    obtain ⟨a, ha, rfl⟩ := M.back0 ht ha'
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ht.2⟩
    refine ⟨a, ha, fun u hu => ?_⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨ha.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    obtain ⟨x', h1, h2⟩ := h _ ⟨(M.lt ha1 hu1).2 hu.1, (M.lt hu1 ht).2 hu.2⟩
    obtain ⟨x, rfl, h3⟩ := M.real_iff hu1 h1
    exact ⟨x, h3, fun σ hσ => (mv_side M.pos σ _ _).1 (h2 σ ((mv_side M.pos σ _ _).2 hσ))⟩
  · rintro ⟨a, ha, h⟩
    have ha1 : a ∈ Icc (0 : ℝ) 1 := ⟨ha.1, ha.2.le.trans ht.2⟩
    refine ⟨φ a, ⟨(M.mem ha1).1, (M.lt ha1 ht).2 ha.2⟩, fun u hu => ?_⟩
    obtain ⟨v, hv, rfl⟩ := M.back ha.1 ht.2 hu ha.2.le
    obtain ⟨x, h1, h2⟩ := h v hv
    refine ⟨l * x + τ, by rw [M.run ⟨ha.1.trans hv.1.le, hv.2.le.trans ht.2⟩, h1, mvS_real], fun σ hσ => ?_⟩
    exact (mv_side M.pos σ _ _).2 (h2 σ ((mv_side M.pos σ _ _).1 hσ))

theorem acc (ht : t ∈ Ioc (0 : ℝ) 1) : AccAt (A.map (mvS l τ)) (φ t) ↔ AccAt A t := by
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  constructor
  · intro h a ha
    have hm : max a 0 ∈ Icc (0 : ℝ) 1 := ⟨le_max_right _ _, (max_lt ha ht.1).le.trans ht.2⟩
    obtain ⟨u', hu, h1, x', h2⟩ := h (φ (max a 0)) ((M.lt hm htI).2 (max_lt ha ht.1))
    obtain ⟨v, hv, rfl⟩ := M.back hm.1 ht.2 hu (max_lt ha ht.1).le
    have hv1 : v ∈ Icc (0 : ℝ) 1 := ⟨hm.1.trans hv.1.le, hv.2.le.trans ht.2⟩
    obtain ⟨x, -, h3⟩ := M.real_iff hv1 h2
    exact ⟨v, ⟨(le_max_left _ _).trans_lt hv.1, hv.2⟩, (M.lands hv1).1 h1, x, h3⟩
  · intro h a' ha
    obtain ⟨a, ha1, e⟩ := M.back0 htI (a' := max a' 0) ⟨le_max_right _ _, max_lt ha (by
      have := M.strict (a := 0) (b := t) ⟨le_rfl, zero_le_one⟩ htI ht.1; rwa [M.pic.zero] at this)⟩
    obtain ⟨u, hu, h1, x, h2⟩ := h a ha1.2
    have haI : a ∈ Icc (0 : ℝ) 1 := ⟨ha1.1, ha1.2.le.trans ht.2⟩
    have hu1 : u ∈ Icc (0 : ℝ) 1 := ⟨ha1.1.trans hu.1.le, hu.2.le.trans ht.2⟩
    exact ⟨φ u, ⟨(le_max_left _ _).trans_lt (e ▸ (M.lt haI hu1).2 hu.1), (M.lt hu1 htI).2 hu.2⟩, (M.lands hu1).2 h1, l * x + τ, by rw [M.run hu1, h2, mvS_real]⟩

theorem seen_mv (S : Curve) (ht : t ∈ Icc (0 : ℝ) 1) : seen (S.map (mvS l τ)) (A.map (mvS l τ)) (φ t) = mv l τ '' seen S A t := by
  have h1 : (A.map (mvS l τ)).part 0 (φ t) = (A.part 0 t).map (mvS l τ) := by
    have := M.pic.part 0 t le_rfl ht.1 ht.2; rwa [M.pic.zero] at this
  have hc : ∀ B : Curve, (B.map (mvS l τ)).trace = mvS l τ '' B.trace := fun B => N67_1Fin.trace_map' (mvS_cont M.pos).continuousOn
  ext z
  show pt z ∈ (S.map (mvS l τ)).trace ∪ ((A.map (mvS l τ)).part 0 (φ t)).trace ↔ _
  rw [h1, hc, hc, ← image_union]
  constructor
  · rintro ⟨x, hx, e⟩
    induction x using OnePoint.rec with
    | infty => exact absurd e.symm (OnePoint.coe_ne_infty z)
    | coe w => exact ⟨w, hx, OnePoint.coe_injective e⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨pt w, hw, rfl⟩

end Mvd

end MoT.Num.N24_8
