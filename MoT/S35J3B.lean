import IGBlueprint.Lib.N14_2Slit
import MoT.S35J3A
import MoT.S13C0A
import MoT.S29N0C

/-!
# Piece 35.J3, part B: the disks of the chord under a dilation

`IsBubble.dl`: a disk with its sweep, `closeCap_dl`: its closing time, `bubbleField_dl`: its field is the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S35J3

open Zip
open Lib.N8_1Fin (Scaled)

variable {γ : ℝ} {s : ℝ≥0} {x x' : HField × Curve} {a b : Stage} {c : Curve} {U : Set ℂ} {e : Side} {β : Sweep}

/-! ### Sets -/

/-- The multiplication by `s`. -/
def mu (hs : 0 < s) : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ ((s : ℝ) : ℂ) (ne hs)

theorem sc_sc (hs : 0 < s) (U : Set ℂ) : sc s⁻¹ (sc s U) = U := by
  unfold sc
  rw [image_image]
  refine (image_congr fun z _ => ?_).trans (image_id U)
  rw [← mul_assoc, ← Complex.ofReal_mul, NNReal.coe_inv, inv_mul_cancel₀ (NNReal.coe_pos.2 hs).ne', Complex.ofReal_one, one_mul]; rfl

theorem sc_sc' (hs : 0 < s) (U : Set ℂ) : sc s (sc s⁻¹ U) = U := by
  have := sc_sc (inv_pos.2 hs) U
  rwa [inv_inv] at this

theorem sc_inj (hs : 0 < s) : Function.Injective (sc s) := fun U V h => by rw [← sc_sc hs U, h, sc_sc hs]

theorem mul_H (hs : 0 < s) {z : ℂ} : ((s : ℝ) : ℂ) * z ∈ IGBlueprint.H ↔ z ∈ IGBlueprint.H := by
  show 0 < (((s : ℝ) : ℂ) * z).im ↔ 0 < z.im
  rw [Complex.im_ofReal_mul]
  exact mul_pos_iff_of_pos_left (NNReal.coe_pos.2 hs)

theorem sc_H (hs : 0 < s) : sc s IGBlueprint.H = IGBlueprint.H := by
  refine Subset.antisymm (by rintro _ ⟨z, hz, rfl⟩; exact (mul_H hs).2 hz) fun z hz => ?_
  have e : ((s : ℝ) : ℂ) * ((mu hs).symm z) = z := (mu hs).apply_symm_apply z
  exact ⟨(mu hs).symm z, (mul_H hs).1 (by rw [e]; exact hz), e⟩

theorem sc_diff (hs : 0 < s) (A B : Set ℂ) : sc s (A \ B) = sc s A \ sc s B := image_sdiff (mu hs).injective A B

theorem comp_dl (hs : 0 < s) {A : Set ℂ} (h : IsComp A U) : IsComp (sc s A) (sc s U) := by
  obtain ⟨z, hz, rfl⟩ := h
  exact ⟨mu hs z, mem_image_of_mem _ hz, (mu hs).image_connectedComponentIn hz⟩

theorem comp_iff (hs : 0 < s) {A : Set ℂ} : IsComp (sc s A) (sc s U) ↔ IsComp A U :=
  ⟨fun h => by have := comp_dl (inv_pos.2 hs) h; rwa [sc_sc hs, sc_sc hs] at this, comp_dl hs⟩

theorem sq_pos' (hs : 0 < s) : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'

theorem time_eq (hs : 0 < s) (t : ℝ≥0) : ∃ r, t = s ^ 2 * r := ⟨(s ^ 2)⁻¹ * t, by rw [mul_inv_cancel_left₀ (sq_pos' hs)]⟩

theorem range_dl (hs : 0 < s) (h : Scaled s a b) : range b.η = sc s (range a.η) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨r, rfl⟩ := time_eq hs t
    exact ⟨a.η r, ⟨r, rfl⟩, (h.eta r).symm⟩
  · rintro ⟨_, ⟨r, rfl⟩, rfl⟩
    exact ⟨_, h.eta r⟩

theorem track_dl (hs : 0 < s) (h : Scaled s a b) (t : ℝ≥0) : b.track (s ^ 2 * t) = sc s (a.track t) := by
  have hp : 0 < s ^ 2 := pow_pos hs 2
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    obtain ⟨r, rfl⟩ := time_eq hs u
    exact ⟨a.η r, ⟨r, ⟨zero_le, le_of_mul_le_mul_left hu.2 hp⟩, rfl⟩, (h.eta r).symm⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨_, ⟨zero_le, mul_le_mul_right hr.2 _⟩, h.eta r⟩

theorem off_dl (hs : 0 < s) (h : Scaled s a b) : IGBlueprint.H \ range b.η = sc s (IGBlueprint.H \ range a.η) := by
  rw [sc_diff hs, sc_H hs, range_dl hs h]

theorem compl_iff (hs : 0 < s) (h : Scaled s a b) : IsComp (IGBlueprint.H \ range b.η) (sc s U) ↔ IsComp (IGBlueprint.H \ range a.η) U := by
  rw [off_dl hs h, comp_iff hs]

/-! ### Times -/

theorem sInf_mul {k : ℝ≥0} (hk : k ≠ 0) (S : Set ℝ≥0) : sInf ((fun t => k * t) '' S) = k * sInf S := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · rw [image_empty, NNReal.sInf_empty, mul_zero]
  · exact ((OrderIso.mulLeft₀ k (pos_iff_ne_zero.2 hk)).map_csInf' hS (OrderBot.bddBelow _)).symm

theorem closeCap_dl (hs : 0 < s) (h : Scaled s a b) (U : Set ℂ) : closeCap b (sc s U) = s ^ 2 * closeCap a U := by
  unfold closeCap
  rw [← sInf_mul (sq_pos' hs)]
  congr 1
  have key : ∀ t, IsComp (IGBlueprint.H \ b.track (s ^ 2 * t)) (sc s U) ↔ IsComp (IGBlueprint.H \ a.track t) U := fun t => by
    rw [track_dl hs h, ← comp_iff (A := IGBlueprint.H \ a.track t) hs, sc_diff hs, sc_H hs]
  ext t
  constructor
  · intro ht
    obtain ⟨r, rfl⟩ := time_eq hs t
    exact ⟨r, (key r).1 ht, rfl⟩
  · rintro ⟨r, hr, rfl⟩
    exact (key r).2 hr

/-! ### Disks -/

theorem pt_sc (s : ℝ≥0) (U : Set ℂ) : pt '' sc s U = dilation s '' (pt '' U) := by
  unfold sc; rw [image_image, image_image]; rfl

theorem ext_post (hs : 0 < s) {F : SphereMap} {V : Region} (h : Extended F half V) : Extended (dilation s ∘ F) half (dilation s '' V) := by
  obtain ⟨⟨hH, hU, hb, hc, hd⟩, hcl⟩ := h
  let d := Lib.N14_2.dilationHomeo (NNReal.coe_pos.2 hs)
  refine ⟨⟨hH, Lib.N14_2.region_image d hU, (d.injective.injOn.bijOn_image).comp hb, d.continuous.comp_continuousOn hc, fun z hz hn => ?_⟩,
    d.continuous.comp_continuousOn hcl⟩
  rw [Lib.N14_2.dilation_coord]
  exact (hd z hz fun h => hn (by rw [Function.comp_apply, h]; rfl)).const_mul _

theorem conf_chart {F : SphereMap} (h : Extended F half (pt '' U)) (hU : U ⊆ IGBlueprint.H) : Conf (localCoord F) hWin hWin := by
  obtain ⟨-, d1, b1⟩ := S13C0.chart_fin (x := F (pt 0)) (y := F pole) ⟨h, rfl, rfl⟩ (by rintro ⟨z, -, hz⟩; exact OnePoint.coe_ne_infty z hz)
  refine ⟨d1, b1.injOn, fun z hz => ?_⟩
  obtain ⟨w, hw, e⟩ := b1.mapsTo hz
  exact OnePoint.coe_injective e ▸ hU hw

/-- **The field of a component in a chart does not change.** -/
theorem chart_field (hs : 0 < s) {F : SphereMap} (h : Extended F half (pt '' U)) (hU : U ⊆ IGBlueprint.H) (f : HField) :
    chg γ hWin (localCoord (dilation s ∘ F)) (chg γ hWin (mulChart (((s : ℝ)⁻¹ : ℝ) : ℂ)) f) = chg γ hWin (localCoord F) f := by
  have h1 : Conf (localCoord (dilation s ∘ F)) hWin hWin :=
    conf_chart (U := sc s U) (by rw [pt_sc]; exact ext_post hs h) (by rw [← sc_H hs]; exact image_mono hU)
  rw [chg_comp γ (conf_mul_half (inv_pos.2 (NNReal.coe_pos.2 hs))) h1, Lib.N14_2.dilation_coord]
  congr 1
  funext z
  show (((s : ℝ)⁻¹ : ℝ) : ℂ) * (((s : ℝ) : ℂ) * localCoord F z) = _
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (ne hs)]

theorem bub_sub (h : IsBubble a e U β) : U ⊆ IGBlueprint.H := (S29N0.comp_sub h.comp).trans sdiff_subset

theorem bubbleField_dl (hs : 0 < s) (h : IsBubble a e U β) (x : HField × Curve) :
    bubbleField γ (dl γ s x).1 (dlSw s β) = bubbleField γ x.1 β := chart_field hs h.chart (bub_sub h) x.1

theorem dil_real (s : ℝ≥0) (r : ℝ) : dilation s (realPt r) = realPt (s * r) := by
  show pt (((s : ℝ) : ℂ) * (r : ℂ)) = pt ((s * r : ℝ) : ℂ)
  rw [Complex.ofReal_mul]

theorem mul_ray (hs : 0 < s) {y : ℝ} (hy : y ∈ e.ray) : (s : ℝ) * y ∈ e.ray := by
  have hs' : (0 : ℝ) < s := hs
  have h1 : 0 < e.sign * y := hy
  show 0 < e.sign * (s * y)
  rw [show e.sign * (s * y) = s * (e.sign * y) by ring]; exact mul_pos hs' h1

theorem IsBubble.dl (hs : 0 < s) (h : Scaled s a b) (hU : IsBubble a e U β) : IsBubble b e (sc s U) (dlSw s β) where
  comp := (compl_iff hs h).2 hU.comp
  chart := by rw [pt_sc]; exact ext_post hs hU.chart
  op_lt := hU.op_lt
  mono x y hx hxy := mul_lt_mul_of_pos_left (hU.mono x y hx hxy) (pow_pos hs 2)
  swept x hx := by
    show dilation s (β.F (realPt x)) = pt (b.η (s ^ 2 * β.T x))
    rw [hU.swept x hx, h.eta]; rfl
  bank x hx := by
    obtain ⟨y, hy, h1, h2⟩ := hU.bank x hx
    refine ⟨s * y, mul_ray hs hy, ?_, ?_⟩
    · show dilation s (β.F (realPt x)) = _
      rw [h1, dil_real]
    · rw [range_dl hs h, Complex.ofReal_mul]
      rintro ⟨w, hw, e⟩
      exact h2 (mul_left_cancel₀ (ne hs) e ▸ hw)
  root := by
    show dilation s (β.F pole) = _
    rw [hU.root, closeCap_dl hs h, h.eta]; rfl
  last := by
    rw [closeCap_dl hs h]
    have h1 := (OrderIso.mulLeft₀ (s ^ 2) (pow_pos hs 2)).isLUB_image'.2 hU.last
    rw [image_image] at h1
    exact h1

end MoT.S35J3
