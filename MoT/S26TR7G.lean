import MoT.S26TR7C
import MoT.S26J2A
import MoT.Pf.S24_N11

/-!
# 26.Tr7, part G: the true curve of a gap is a candidate, and it is the only one (deterministic)

`True7` collects what holds for a gap `(a,b)` of the sample with its timed disk `q`. `True7.cand`: `q.2` is a candidate for the mark. `True7.unique`: every
candidate is `q.2` (`same_curve`, then `eq_of_mob`). `True7.occ`: the occupation of the curve is the area of the disk.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal

namespace MoT.S26TR7

open MoT.Sfc MoT.Sk26 MoT.Lev
open MoT.S02C9 (Mk)
open MoT.Pf.S24_N10

/-- What is known of a gap: its timed disk, the fibres, the path in the gap, the records at the starts `a + Δ + i`. -/
structure True7 (γ : ℝ) (M : ℕ) (Δ : ℝ) (Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)) (h : PlaneField) (η : Contour) (Z : C(ℝ, ℝ × ℝ)) (a b : ℝ≥0)
    (q : TDisk) : Prop where
  timed : IsTimedDisk γ h η a b q
  last : q.2 (b - a) = pole
  disk : DiskCurve (b - a) 0 (b - a) q.curve
  fib : FibreBound M (fun v => Z (a + v)) 0 (b - a) q.curve
  fin : ∀ y : ℂ, ‖y‖ = 1 → y ≠ 1 → {t ∈ Icc (0 : ℝ) (b - a) | q.curve t = y}.Finite
  path : ∃ j, coord j (Z a) < coord j (Z b) ∧ coord j.opp (Z b) = coord j.opp (Z a) ∧
    (∀ i, ∀ s ∈ Ioo a b, coord i (Z a) < coord i (Z s)) ∧ ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (Z u) < coord j (Z b)
  recs : ∀ i d : ℚ, 0 < d → SkB.recAt (a + Δ + i) d η.η = Φ d (SkB.incAt (a + Δ + i) d Z)

variable {γ : ℝ} {M : ℕ} {Δ : ℝ} {Φ : ℚ → C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ)} {h : PlaneField} {η : Contour} {Z : C(ℝ, ℝ × ℝ)} {a b : ℝ≥0} {q : TDisk}

/-- The mark of the interval. -/
abbrev mk7 (Z : C(ℝ, ℝ × ℝ)) (a b : ℝ≥0) : Mk := gapExc (fun t : ℝ≥0 => Z t) a b

theorem coord_sub (i : Side) (x y : ℝ × ℝ) : coord i (x - y) = coord i x - coord i y := by cases i <;> rfl

theorem mk7_apply (Z : C(ℝ, ℝ × ℝ)) (a b : ℝ≥0) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) (b - a)) : ext (mk7 Z a b).1 u = Z (a + u) - Z a := by
  have hab : a ≤ b := NNReal.coe_le_coe.1 (by linarith [hu.1, hu.2])
  have hc : Continuous (piece (fun t : ℝ≥0 => Z t) a b) := by unfold piece; fun_prop
  show (toC (piece (fun t : ℝ≥0 => Z t) a b)) u.toNNReal = _
  rw [toC, dite_eq_left hc]
  show Z ((a + min u.toNNReal (b - a) : ℝ≥0) : ℝ) - Z a = _
  have h1 : u.toNNReal ≤ b - a := by rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hu.1, NNReal.coe_sub hab]; exact hu.2
  rw [min_eq_left h1, NNReal.coe_add, Real.coe_toNNReal _ hu.1]

/-- The bound on the fibres sees only the path up to a constant, on the interval. -/
theorem fib_congr {e e' : ℝ → ℝ × ℝ} {ζ : ℝ} (c : ℝ × ℝ) (he : ∀ u ∈ Icc 0 ζ, e' u = e u - c) {β : ℝ → ℂ} (H : FibreBound M e 0 ζ β) :
    FibreBound M e' 0 ζ β := by
  intro s hs t ht hst hn
  obtain ⟨m, hm, p, h1, h2, h3, h4⟩ := H s hs t ht hst hn
  refine ⟨m, hm, p, h1, h2, h3, fun k hk => ?_⟩
  obtain ⟨i, h5, h6⟩ := h4 k hk
  have a1 := h3 k hk.le
  have a2 := h3 (k + 1) hk
  refine ⟨i, ?_, fun u hu => ?_⟩
  · show coord i (e' (p k)) = coord i (e' (p (k + 1)))
    rw [he _ a1, he _ a2, coord_sub, coord_sub]; exact congrArg (· - _) h5
  · show coord i (e' (p k)) ≤ coord i (e' u)
    rw [he _ a1, he _ (uIcc_subset_Icc a1 a2 hu), coord_sub, coord_sub]
    exact sub_le_sub_right (h6 u hu) _

theorem incAt_congr {s s' d : ℝ} (hd : 0 ≤ d) {z z' : C(ℝ, ℝ × ℝ)} {c : ℝ × ℝ} (H : ∀ u ∈ Icc 0 d, z' (s' + u) = z (s + u) - c) :
    SkB.incAt s' d z' = SkB.incAt s d z := by
  ext1 u
  have hv : max 0 (min u d) ∈ Icc 0 d := ⟨le_max_left _ _, max_le hd (min_le_right _ _)⟩
  have h0 := H 0 ⟨le_rfl, hd⟩
  rw [add_zero, add_zero] at h0
  have h1 : ∀ (s : ℝ) (z : C(ℝ, ℝ × ℝ)), SkB.incAt s d z u = SkB.incAt s d z (max 0 (min u d)) := fun s z => by
    simp [SkB.incAt, Sec23.incr, hd]
  rw [h1, h1 s, SkB.incAt_apply hv, SkB.incAt_apply hv, H _ hv, h0]
  abel

theorem recAt_eq (H : IsTimedDisk γ h η a b q) {s d : ℝ} (hs : 0 ≤ s) (hd : s + d ≤ b - a) :
    SkB.recAt s d (crv q.2) = SkB.recAt (a + s) d η.η := by
  have h1 := S26TR2.n26_Tr2 γ h η a b q H (fun k : ℚ => (a : ℝ) + s + k) (a + s) (a + s + d) (by linarith) (by linarith)
  unfold SkB.recAt
  rw [h1]
  have e1 : (fun k : ℚ => (a : ℝ) + s + k - a) = fun k : ℚ => s + (k : ℝ) := funext fun k => by ring
  rw [e1, show (a : ℝ) + s - a = s by ring, show (a : ℝ) + s + d - a = s + d by ring]
  rfl

namespace True7

variable (H : True7 γ M Δ Φ h η Z a b q)
include H

theorem lt : a < b := NNReal.coe_lt_coe.1 H.timed.lt

theorem len : ((b - a : ℝ≥0) : ℝ) = b - a := NNReal.coe_sub H.lt.le

theorem stop (u : ℝ≥0) (hu : b - a ≤ u) : q.2 u = pole := by
  have h1 : (b : ℝ) - a ≤ u := by rw [← H.len]; exact NNReal.coe_le_coe.2 hu
  rw [H.timed.stop u h1, ← H.len, Real.toNNReal_coe, H.last]

theorem mem (u : ℝ≥0) : q.2 u ∈ closure half := by
  rcases le_total u (b - a) with hu | hu
  · exact H.timed.onto ▸ mem_image_of_mem q.2 (show (u : ℝ) ≤ b - a by rw [← H.len]; exact NNReal.coe_le_coe.2 hu)
  · rw [H.stop u hu]; exact Lib.N1_1.pole_mem_closure_half

theorem null : leb {u | u ≤ b - a ∧ q.2 u ∉ half} = 0 := by
  have h1 := H.timed.bdry
  have e : {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∉ half} = {u | u ≤ b - a ∧ q.2 u ∉ half} := by
    ext u; rw [mem_ofPred_eq, mem_ofPred_eq, ← H.len, NNReal.coe_le_coe]
  rwa [e] at h1

/-- **The occupation of the curve is the area.** -/
theorem occ : occ (b - a) q.2 = qArea γ q.1 := by
  have hh : MeasurableSet (points hWin) := hWin.isOpen.measurableSet
  have hm := measurable_val q.2
  ext B hB
  rw [S26TR7.occ, Measure.map_apply hm hB, Measure.restrict_apply (hm hB)]
  have h1 : qArea γ q.1 B = qArea γ q.1 (B ∩ points hWin) := (measure_inter_conull (Pf.S24_N11.qArea_props γ q.1).1).symm
  rw [h1, ← H.timed.occ _ inter_subset_right (hB.inter hh)]
  have h2 : {u : ℝ≥0 | (u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' (B ∩ points hWin)} =
      ((fun u => value (q.2 u)) ⁻¹' B ∩ Iic (b - a)) \ {u | u ≤ b - a ∧ q.2 u ∉ half} := by
    ext u
    show ((u : ℝ) ≤ b - a ∧ q.2 u ∈ pt '' (B ∩ points hWin)) ↔ (value (q.2 u) ∈ B ∧ u ≤ b - a) ∧ ¬ (u ≤ b - a ∧ q.2 u ∉ half)
    rw [← H.len, NNReal.coe_le_coe]
    constructor
    · rintro ⟨hu, z, ⟨hz, hz'⟩, e⟩
      rw [← e]
      exact ⟨⟨hz, hu⟩, fun hn => hn.2 ⟨z, hz', rfl⟩⟩
    · rintro ⟨⟨hz, hu⟩, hn⟩
      obtain ⟨z, hz', e⟩ : q.2 u ∈ half := by_contra fun h => hn ⟨hu, h⟩
      rw [← e] at hz ⊢
      exact ⟨hu, z, ⟨hz, hz'⟩, rfl⟩
  rw [h2, measure_sdiff_null H.null]

/-- **The true curve is a candidate.** -/
theorem cand : Cand M Δ Φ (mk7 Z a b) q.2 := by
  have e2 : (mk7 Z a b).2 = b - a := rfl
  refine ⟨tsub_pos_of_lt H.lt, H.mem, H.timed.start, H.stop, ?_, ?_, ?_, fun i d hd h1 h2 => ?_⟩
  · rw [e2, H.len]; exact H.disk
  · rw [e2, H.len]; exact fib_congr (Z a) (fun u hu => mk7_apply Z a b hu) H.fib
  · rw [e2, H.occ]; exact H.timed.centred
  · rw [e2, H.len] at h2
    have hd' : (0 : ℝ) < d := by exact_mod_cast hd
    rw [recAt_eq H.timed h1.le h2.le, ← add_assoc, H.recs i d hd]
    congr 1
    refine (incAt_congr hd'.le (c := Z a) fun u hu => ?_).symm
    rw [mk7_apply Z a b ⟨by linarith [hu.1], by linarith [hu.2]⟩]
    congr 2; ring

/-- **There is no other candidate.** -/
theorem unique {β : C(ℝ≥0, Sph)} (C : Cand M Δ Φ (mk7 Z a b) β) : β = q.2 := by
  have C' := H.cand
  have e2 : (((mk7 Z a b).2 : ℝ≥0) : ℝ) = b - a := H.len
  obtain ⟨j, h1, h2, h3, h4⟩ := H.path
  set e := ext (mk7 Z a b).1 with he
  have hev : ∀ u ∈ Icc (0 : ℝ) (b - a), e u = Z (a + u) - Z a := fun u hu => mk7_apply Z a b hu
  have hab : (0 : ℝ) < b - a := sub_pos.2 H.timed.lt
  have hZe : e (b - a) = Z b - Z a := by rw [hev _ ⟨hab.le, le_rfl⟩, add_sub_cancel]
  have hN : ∀ s ∈ Ioo (0 : ℝ) (b - a), ∃ s' : ℝ≥0, (s' : ℝ) = a + s ∧ s' ∈ Ioo a b := fun s hs =>
    ⟨⟨a + s, add_nonneg a.2 hs.1.le⟩, rfl, NNReal.coe_lt_coe.1 (by show (a : ℝ) < a + s; linarith [hs.1]),
      NNReal.coe_lt_coe.1 (by show (a : ℝ) + s < b; linarith [hs.2])⟩
  have hd1 := C'.disk
  have hd2 := C.disk
  have hf := C.fib
  rw [e2] at hd1 hd2 hf
  have hpole : crv q.2 0 = 1 := by simp [crv, H.timed.start, cayley, pole]
  obtain ⟨x, c, hx, hc, hm⟩ := same_curve (fun i : ℚ => Δ + (i : ℝ))
    ((Homeomorph.addLeft Δ).surjective.denseRange.comp Rat.denseRange_cast (Homeomorph.addLeft Δ).continuous) (b - a)
    (coord j (Z b) - coord j (Z a)) (sub_pos.2 h1) j M e e.continuous.continuousOn
    (by rw [hev 0 ⟨le_rfl, hab.le⟩, add_zero, sub_self]) (by rw [hZe, coord_sub]) (by rw [hZe, coord_sub, h2, sub_self])
    (fun i s hs => by
      obtain ⟨s', e', hs'⟩ := hN s hs
      rw [hev s ⟨hs.1.le, hs.2.le⟩, coord_sub, ← e']; exact sub_pos.2 (h3 i s' hs'))
    (fun s hs hmin => by
      obtain ⟨s', e', hs'⟩ := hN s hs
      obtain ⟨u, hu, hlt⟩ := h4 s' hs'
      have hu1 : (s' : ℝ) ≤ u := NNReal.coe_le_coe.2 hu.1
      have hu2 : (u : ℝ) ≤ b := NNReal.coe_le_coe.2 hu.2
      have h5 := hmin (u - a) ⟨by linarith, by linarith⟩
      rw [hev (u - a) ⟨by linarith [hs.1], by linarith⟩, add_sub_cancel, coord_sub] at h5
      linarith)
    (crv q.2) (crv β) hd1 hd2
    (by
      show cayley _ = cayley _
      rw [← H.len, Real.toNNReal_coe, Real.toNNReal_zero, H.last, H.timed.start])
    (by
      have h5 : leb {u | u ≤ b - a ∧ q.2 u ∉ half} = 0 := H.null
      have hS : MeasurableSet {u : ℝ≥0 | u ≤ b - a ∧ q.2 u ∉ half} :=
        (measurableSet_le measurable_id measurable_const).inter (q.2.continuous.measurable isOpen_half.measurableSet).compl
      unfold leb at h5
      rw [Measure.map_apply measurable_real_toNNReal hS, Measure.restrict_apply (measurable_real_toNNReal hS)] at h5
      refine measure_mono_null (fun t ht => ?_) h5
      refine ⟨⟨?_, fun hn => ?_⟩, ht.1.1⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht.1.1, H.len]; exact ht.1.2
      · exact absurd ht.2 (norm_cayley hn).ne)
    (fun y hy hne => H.fin y hy (by rwa [hpole] at hne)) hf
    (fun i i' hi hii hi' => by
      have hii0 : (i : ℝ) < i' := by simpa using hii
      have hii' : (0 : ℚ) < i' - i := sub_pos.2 (by exact_mod_cast hii0)
      have h6 : Δ + (i : ℝ) + ((i' - i : ℚ) : ℝ) < ((mk7 Z a b).2 : ℝ≥0) := by
        rw [e2]; push_cast; linarith
      funext p
      rw [S26J2.intervalRec_eq_recAt, S26J2.intervalRec_eq_recAt, C'.recs i _ hii' hi h6, C.recs i _ hii' hi h6])
  exact eq_of_mob (ζ := b - a) C.mem H.timed.start C.zero H.stop C.stop H.null (by rw [H.occ]; exact H.timed.area) (by rw [H.occ]; exact H.timed.centred) C.bal
    hx hc fun t ht => hm t (by rwa [H.len] at ht)

end True7

end MoT.S26TR7
