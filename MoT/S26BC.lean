import MoT.Sk26Exp
import MoT.S09D2E
import MoT.S34J1G
import MoT.S08JH

/-!
# 26.B, part C: an interval of a curve read in a closed chart of its component, and the moves of this reading

`Lift γ h c A B F g β`: `F` is a closed chart of `int c[A,B]`, `g` the field and `β` the curve in this chart, on `[A,B]`, in the clock of the area.
`Lift.change`: another chart of the half-plane. `Lift.turn`: the reversed order and the scales. Deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S26B

open MoT.Sfc MoT.Sk26

/-- The interval `[A,B]` of the curve `c` in the closed chart `F` of the interior of its image. -/
structure Lift (γ : ℝ) (h : PlaneField) (c : Contour) (A B : ℝ) (F : SphereMap) (g : HField) (β : ℝ → Sph) : Prop where
  lt : A < B
  chart : Extended F IGBlueprint.half (onSphere (win (c.interval A B)))
  field : g = chg γ hWin (localCoord F) h
  good : Sk03.AreaGood γ g
  cont : ContinuousOn β (Icc A B)
  lift : ∀ u ∈ Icc A B, F (β u) = pt (c.η u)
  onto : β '' Icc A B = closure IGBlueprint.half
  occ : ∀ S ⊆ points hWin, MeasurableSet S → volume {u | u ∈ Icc A B ∧ β u ∈ pt '' S} = qArea γ g S
  bdry : volume {u | u ∈ Icc A B ∧ β u ∉ IGBlueprint.half} = 0

variable {γ : ℝ} {h : PlaneField} {c : Contour} {A B : ℝ} {F : SphereMap} {g : HField} {β : ℝ → Sph}

theorem homeo_half {K : Sph ≃ₜ Sph} {k : ℂ → ℂ} (hk : BijOn k (points hWin) (points hWin)) (hK : ∀ z ∈ points hWin, K (pt z) = pt (k z)) :
    K '' IGBlueprint.half = IGBlueprint.half := by
  ext p
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨k z, hk.mapsTo hz, (hK z hz).symm⟩
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, rfl⟩ := hk.surjOn hw
    exact ⟨pt z, ⟨z, hz, rfl⟩, hK z hz⟩

theorem symm_half {K : Sph ≃ₜ Sph} (hK : K '' IGBlueprint.half = IGBlueprint.half) (p : Sph) :
    K.symm p ∈ IGBlueprint.half ↔ p ∈ IGBlueprint.half := by
  constructor
  · intro hp
    rw [← hK]; exact ⟨_, hp, K.apply_symm_apply p⟩
  · intro hp
    rw [← hK] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    rwa [K.symm_apply_apply]

/-- **Another chart**: `K` is an automorphism of the closed half-plane, `k` its values on the open one. -/
theorem Lift.change (hγ : γ ∈ Ioo 0 2) (H : Lift γ h c A B F g β) (K : Sph ≃ₜ Sph) {k : ℂ → ℂ} (hd : DifferentiableOn ℂ k (points hWin))
    (hk : BijOn k (points hWin) (points hWin)) (hK : ∀ z ∈ points hWin, K (pt z) = pt (k z)) :
    Lift γ h c A B (F ∘ K) (chg γ hWin k g) (K.symm ∘ β) := by
  have hKh := homeo_half hk hK
  have hKc : K '' closure IGBlueprint.half = closure IGBlueprint.half := by rw [K.image_closure, hKh]
  have hKb : BijOn K IGBlueprint.half IGBlueprint.half := ⟨fun p hp => hKh ▸ mem_image_of_mem K hp, K.injective.injOn, fun p hp => hKh.symm ▸ hp⟩
  have hconf : Conf k hWin hWin := ⟨hd, hk.injOn, hk.mapsTo⟩
  obtain ⟨hF, hFl⟩ := S34J1.chart_local H.chart
  have hconfF : Conf (localCoord F) hWin ⊤ := ⟨hF.1, hF.2.injOn, fun _ _ => trivial⟩
  have hloc : EqOn (localCoord (F ∘ K)) (localCoord F ∘ k) (points hWin) := fun z hz => by
    show value (F (K (pt z))) = value (F (pt (k z)))
    rw [hK z hz]
  have hd' := hloc.deriv hWin.isOpen
  refine ⟨H.lt, ⟨⟨H.chart.1.1, H.chart.1.2.1, H.chart.1.2.2.1.comp hKb, ?_, fun z hz _ => ?_⟩, ?_⟩, ?_, (S03A4.area_chart hγ H.good hconf).1,
    K.symm.continuous.comp_continuousOn H.cont, fun u hu => ?_, ?_, fun S hS hm => ?_, ?_⟩
  · exact H.chart.1.2.2.2.1.comp K.continuous.continuousOn hKb.mapsTo
  · obtain ⟨w, hw, e⟩ := hz
    obtain rfl : w = z := OnePoint.coe_injective e
    have h1 : DifferentiableOn ℂ (localCoord F ∘ k) (points hWin) := hF.1.comp hd hk.mapsTo
    exact ((h1.congr hloc) w hw).differentiableAt (hWin.isOpen.mem_nhds hw)
  · exact H.chart.2.comp K.continuous.continuousOn fun p hp => hKc ▸ mem_image_of_mem K hp
  · rw [H.field, chg_comp γ hconfF hconf]
    exact (N21_2Fin.pullAdd_congr_window h hloc fun z hz => by simp only [corr, hd' hz]).symm
  · show F (K (K.symm (β u))) = _
    rw [K.apply_symm_apply]; exact H.lift u hu
  · rw [image_comp, H.onto]
    conv_lhs => rw [← hKc]
    rw [← image_comp]
    simp
  · have hkm : MeasurableSet (k '' S) := hm.image_of_continuousOn_injOn (hd.continuousOn.mono hS) (hk.injOn.mono hS)
    rw [(S03A4.area_chart hγ H.good hconf).2 S hS hm, ← H.occ _ (hk.mapsTo.mono_left hS).image_subset hkm]
    congr 1
    ext u
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨z, hz, e⟩
      refine ⟨k z, ⟨z, hz, rfl⟩, ?_⟩
      rw [← hK z (hS hz), e]; exact K.apply_symm_apply _
    · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
      refine ⟨z, hz, ?_⟩
      show pt z = K.symm (β u)
      rw [← e, ← hK z (hS hz), K.symm_apply_apply]
  · refine measure_mono_null (t := {u | u ∈ Icc A B ∧ β u ∉ IGBlueprint.half}) (fun u hu => ?_) H.bdry
    exact ⟨hu.1, fun hp => hu.2 ((symm_half hKh _).2 hp)⟩

/-- The time of `turnC`. -/
theorem time_mem (e : Side) {q a b t : ℝ} (hq : 0 < q) : t ∈ Icc (e.select (-(q ^ 2 * b)) (q ^ 2 * a)) (e.select (-(q ^ 2 * a)) (q ^ 2 * b)) ↔
    e.sign * t / q ^ 2 ∈ Icc a b := by
  have h2 : 0 < q ^ 2 := by positivity
  rw [mem_Icc, mem_Icc, le_div_iff₀ h2, div_le_iff₀ h2]
  cases e
  · change (-(q ^ 2 * b) ≤ t ∧ t ≤ -(q ^ 2 * a)) ↔ (a * q ^ 2 ≤ -1 * t ∧ -1 * t ≤ b * q ^ 2)
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith
  · change (q ^ 2 * a ≤ t ∧ t ≤ q ^ 2 * b) ↔ (a * q ^ 2 ≤ 1 * t ∧ 1 * t ≤ b * q ^ 2)
    constructor <;> rintro ⟨h3, h4⟩ <;> constructor <;> linarith

theorem sign_mul (e : Side) (t : ℝ) : e.sign * (e.sign * t) = t := by cases e <;> simp [Side.sign]

theorem time_surj (e : Side) {q : ℝ} (hq : 0 < q) (u : ℝ) : e.sign * (e.sign * (q ^ 2 * u)) / q ^ 2 = u := by
  rw [sign_mul, mul_div_cancel_left₀ _ (by positivity)]

theorem image_time {X : Type} (f : ℝ → X) (e : Side) {q a b : ℝ} (hq : 0 < q) :
    (fun t => f (e.sign * t / q ^ 2)) '' Icc (e.select (-(q ^ 2 * b)) (q ^ 2 * a)) (e.select (-(q ^ 2 * a)) (q ^ 2 * b)) = f '' Icc a b := by
  ext y
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, (time_mem e hq).1 ht, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨e.sign * (q ^ 2 * u), (time_mem e hq).2 (by rwa [time_surj e hq]), by simp only [time_surj e hq]⟩

theorem volume_time (e : Side) {q : ℝ} (hq : 0 < q) (S : Set ℝ) : volume {t : ℝ | e.sign * t / q ^ 2 ∈ S} = ENNReal.ofReal (q ^ 2) * volume S := by
  have h2 : 0 < q ^ 2 := by positivity
  have h3 : e.sign / q ^ 2 ≠ 0 := div_ne_zero (by cases e <;> simp [Side.sign]) h2.ne'
  have h4 : {t : ℝ | e.sign * t / q ^ 2 ∈ S} = (fun t => e.sign / q ^ 2 * t) ⁻¹' S := by ext t; simp only [mem_ofPred_eq, mem_preimage, mul_div_right_comm]
  rw [h4, Real.volume_preimage_mul_left h3]
  congr 2
  have h5 : |e.sign| = 1 := by cases e <;> simp [Side.sign]
  rw [abs_inv, abs_div, h5, abs_of_pos h2, one_div, inv_inv]

theorem exp_scale (hγ : 0 < γ) {q : ℝ} (hq : 0 < q) : Real.exp (γ * (2 / γ * Real.log q)) = q ^ 2 := by
  have : γ * (2 / γ * Real.log q) = Real.log q + Real.log q := by field_simp; ring
  rw [this, Real.exp_add, Real.exp_log hq, sq]

/-- **The order `e` and the scale `q`.** The chart is the same. -/
theorem Lift.turn {a b : ℝ} (hγ : γ ∈ Ioo 0 2) (H : Lift γ h c a b F g β) (e : Side) {q : ℝ} (hq : 0 < q) :
    Lift γ (scaleF γ q h) (turnC e q c) (e.select (-(q ^ 2 * b)) (q ^ 2 * a)) (e.select (-(q ^ 2 * a)) (q ^ 2 * b)) F
      (shift g (2 / γ * Real.log q)) (fun t => β (e.sign * t / q ^ 2)) := by
  have h2 : 0 < q ^ 2 := by positivity
  have hint : (turnC e q c).interval (e.select (-(q ^ 2 * b)) (q ^ 2 * a)) (e.select (-(q ^ 2 * a)) (q ^ 2 * b)) = c.interval a b :=
    image_time c.η e hq
  have hA := S09D2.area_shift hγ H.good (2 / γ * Real.log q)
  have hv : ∀ p : ℝ → Prop, volume {t | t ∈ Icc (e.select (-(q ^ 2 * b)) (q ^ 2 * a)) (e.select (-(q ^ 2 * a)) (q ^ 2 * b)) ∧ p (e.sign * t / q ^ 2)} =
      ENNReal.ofReal (q ^ 2) * volume {u | u ∈ Icc a b ∧ p u} := fun p => by
    rw [← volume_time e hq]
    congr 1
    ext t
    exact and_congr_left fun _ => time_mem e hq
  obtain ⟨hF, -⟩ := S34J1.chart_local H.chart
  refine ⟨?_, hint ▸ H.chart, ?_, (hA univ).1, ?_, fun t ht => H.lift _ ((time_mem e hq).1 ht), (image_time β e hq).trans H.onto, fun S hS hm => ?_, ?_⟩
  · have := mul_lt_mul_of_pos_left H.lt h2
    cases e
    · exact neg_lt_neg this
    · exact this
  · rw [H.field]
    exact (S08J.chg_shift (⟨hF.1, hF.2.injOn, fun _ _ => trivial⟩ : Conf (localCoord F) hWin ⊤) h _).symm
  · exact H.cont.comp (by fun_prop) fun t ht => (time_mem e hq).1 ht
  · rw [hv fun u => β u ∈ pt '' S, H.occ S hS hm, (hA S).2, exp_scale hγ.1 hq]
  · rw [hv fun u => β u ∉ IGBlueprint.half, H.bdry, mul_zero]

end MoT.S26B
