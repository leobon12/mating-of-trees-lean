import MoT.Sk26Def
import MoT.S34J1G
import MoT.S04B3BB
import MoT.Pf.S19_N19_Ub
import MoT.Sec23Records

/-!
# 26.D2: an interval has at most one timed disk

Two closed charts of the component differ by a real Möbius map (`mob_between`), extended to a
homeomorphism `S` of the sphere (`mob_homeo`). At the times at which the first curve is in the open half-plane `S` carries it to the second curve;
these times are dense (`bdry`), so `S` carries one curve to the other on the whole interval (`curves`). At the time `0` both curves are at `∞`, so the
map is `z ↦ p z + t` (`affine_of_pole`); it carries one occupation to the other (`occ`), both are balanced, and 24.N10 (`existsUnique_chart`)
gives the identity.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open QuantumZipper.CA (realMobius)

namespace MoT.S26DU

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Pf.S24_N10

/-- A real Möbius map whose extension fixes `∞` is affine. -/
theorem affine_of_pole {p q r s : ℝ} (hdet : 0 < p * s - q * r) {S : Sph ≃ₜ Sph}
    (hS : ∀ z ∈ IGBlueprint.H, S (pt z) = pt (realMobius p q r s z)) (h : S pole = pole) :
    ∃ a t : ℝ, 0 < a ∧ ∀ z ∈ IGBlueprint.H, S (pt z) = pt (chart a t z) := by
  have hr : r = 0 := by
    by_contra hr
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr
    -- the points `(n + 1) i`
    have h1 : Tendsto (fun n : ℕ => ((n : ℂ) + 1) * Complex.I) atTop (Bornology.cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      have e : (fun n : ℕ => ‖((n : ℂ) + 1) * Complex.I‖) = fun n : ℕ => (n : ℝ) + 1 := funext fun n => by
        rw [norm_mul, Complex.norm_I, mul_one]
        exact_mod_cast Complex.norm_natCast (n + 1)
      rw [e]
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    have h2 : Tendsto (fun n : ℕ => pt (((n : ℂ) + 1) * Complex.I)) atTop (𝓝 pole) := by
      have h3 : Tendsto pt (Bornology.cobounded ℂ) (𝓝 pole) := by
        rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
        exact tendsto_comap
      exact h3.comp h1
    have h4 := (S.continuous.tendsto pole).comp h2
    rw [h] at h4
    have hH : ∀ n : ℕ, ((n : ℂ) + 1) * Complex.I ∈ IGBlueprint.H := fun n => by
      show (0 : ℝ) < (((n : ℂ) + 1) * Complex.I).im
      simp; positivity
    have h5 : Tendsto (fun n : ℕ => realMobius p q r s (((n : ℂ) + 1) * Complex.I)) atTop (𝓝 ((p : ℂ) / r)) := by
      have h6 := tendsto_inv₀_cobounded.comp h1
      have h7 : Tendsto (fun n : ℕ => ((p : ℂ) + q * (((n : ℂ) + 1) * Complex.I)⁻¹) / (r + s * (((n : ℂ) + 1) * Complex.I)⁻¹)) atTop
          (𝓝 (((p : ℂ) + q * 0) / (r + s * 0))) :=
        (tendsto_const_nhds.add (tendsto_const_nhds.mul h6)).div (tendsto_const_nhds.add (tendsto_const_nhds.mul h6)) (by simpa using hrc)
      rw [mul_zero, add_zero, mul_zero, add_zero] at h7
      refine h7.congr fun n => ?_
      have hw : ((n : ℂ) + 1) * Complex.I ≠ 0 := fun h0 => by
        have h9 := hH n
        rw [h0] at h9
        exact lt_irrefl (0 : ℝ) h9
      unfold realMobius
      generalize ((n : ℂ) + 1) * Complex.I = w at hw ⊢
      rw [← mul_div_mul_right _ _ hw, add_mul, add_mul, mul_assoc, mul_assoc, inv_mul_cancel₀ hw, mul_one, mul_one]
    have h8 : Tendsto (fun n : ℕ => pt (realMobius p q r s (((n : ℂ) + 1) * Complex.I))) atTop (𝓝 (pt ((p : ℂ) / r))) :=
      (OnePoint.continuous_coe.tendsto _).comp h5
    exact OnePoint.infty_ne_coe _ (tendsto_nhds_unique h4 (h8.congr fun n => (hS _ (hH n)).symm))
  subst hr
  have hs : s ≠ 0 := by rintro rfl; simp at hdet
  refine ⟨p / s, q / s, ?_, fun z hz => ?_⟩
  · have : 0 < p * s := by simpa using hdet
    exact div_pos_iff.2 (mul_pos_iff.1 this)
  · rw [hS z hz]
    refine congrArg pt ?_
    have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs
    simp only [realMobius, chart, Complex.ofReal_zero, zero_mul, zero_add, Complex.ofReal_div]
    field_simp

/-- A set of full measure in `[0,ζ]` is dense there. -/
theorem dense_times {ζ : ℝ≥0} (hζ : 0 < ζ) {A : Set ℝ≥0} (h : leb {u | u ≤ ζ ∧ u ∉ A} = 0) : Iic ζ ⊆ closure (A ∩ Iic ζ) := by
  have h1 : Iio ζ ⊆ closure (A ∩ Iic ζ) := by
    intro w hw
    refine mem_closure_iff.2 fun V hV hwV => ?_
    by_contra hne
    obtain ⟨c, d, hcd, hsub⟩ := (hV.inter isOpen_Iio).exists_Ioo_subset ⟨w, hwV, hw⟩
    obtain ⟨e, he1, he2⟩ := exists_between hcd
    have h2 : Ico e d ⊆ {u | u ≤ ζ ∧ u ∉ A} := fun u hu => by
      have h3 := hsub ⟨he1.trans_le hu.1, hu.2⟩
      exact ⟨h3.2.le, fun h4 => hne ⟨u, h3.1, h4, (mem_Iio.1 h3.2).le⟩⟩
    have h5 := measure_mono_null h2 h
    rw [S04B3B.leb_Ico, ENNReal.coe_eq_zero] at h5
    exact (tsub_pos_of_lt he2).ne' h5
  exact (closure_Iio' (⟨0, hζ⟩ : (Iio ζ).Nonempty)).symm.subset.trans (closure_minimal h1 isClosed_closure)

variable {γ : ℝ} {h : PlaneField} {η : Contour} {a b : ℝ} {q q' : TDisk}

/-- **The transition.** An affine automorphism carries one curve to the other on the interval, and one field to the other. -/
theorem transition (H : IsTimedDisk γ h η a b q) (H' : IsTimedDisk γ h η a b q') :
    ∃ (c t : ℝ) (S : Sph ≃ₜ Sph), 0 < c ∧ (∀ z ∈ IGBlueprint.H, S (pt z) = pt (chart c t z)) ∧
      (∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q'.2 u = S (q.2 u)) ∧ q.1 = chg γ hWin (chart c t) q'.1 := by
  obtain ⟨G, hG, hf, hc⟩ := H.chart
  obtain ⟨G', hG', hf', hc'⟩ := H'.chart
  set U : Set ℂ := points (win (η.interval a b)) with hU
  have hG1 : Extended G half (pt '' U) := hG
  have hG1' : Extended G' half (pt '' U) := hG'
  have hpole : pole ∉ pt '' U := by
    rintro ⟨w, -, hw⟩
    exact OnePoint.coe_ne_infty w hw
  obtain ⟨k, l⟩ := S34J1.chart_local hG1
  obtain ⟨k', l'⟩ := S34J1.chart_local hG1'
  obtain ⟨p, m, r, s, hdet, hE⟩ := S34J1.mob_between k' k
  obtain ⟨S, hS⟩ := N25_6Land.mob_homeo hdet
  have hM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z ∈ IGBlueprint.H := fun z hz => QuantumZipper.CA.realMobius_mem_H hdet hz
  -- where the first curve is in the open half-plane
  have hvis : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u ∈ half → q'.2 u = S (q.2 u) := by
    rintro u hu ⟨z, hz, e⟩
    have h1 : G' (q'.2 u) = G' (pt (realMobius p m r s z)) := by
      rw [hc' u hu, ← hc u hu, ← e]
      show G (pt z) = _
      rw [l z hz, l' _ (hM z hz), hE hz]; rfl
    have h2 : pt (realMobius p m r s z) ∈ half := ⟨_, hM z hz, rfl⟩
    have h3 : q'.2 u ∈ closure half := H'.onto ▸ mem_image_of_mem _ hu
    have h4 : q'.2 u ∈ half := by
      by_contra hn
      exact Pf.S19_N19_U.chart_outside hG1' hpole h3 hn (h1 ▸ hG1'.1.2.2.1.mapsTo h2)
    rw [← e]
    exact (hG1'.1.2.2.1.injOn h4 h2 h1).trans (hS z hz).symm
  have hle : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a ↔ u ≤ (b - a).toNNReal := fun u =>
    (Real.le_toNNReal_iff_coe_le (sub_pos.2 H.lt).le).symm
  have hall : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q'.2 u = S (q.2 u) := fun u hu => by
    have h1 : leb {u : ℝ≥0 | u ≤ (b - a).toNNReal ∧ u ∉ {u | q.2 u ∈ half}} = 0 := by
      have h2 := H.bdry
      simp only [hle] at h2
      exact h2
    have h2 := dense_times (Real.toNNReal_pos.2 (sub_pos.2 H.lt)) h1 ((hle u).1 hu)
    exact closure_minimal (fun w hw => hvis w ((hle w).2 hw.2) hw.1)
      (isClosed_eq q'.2.continuous (S.continuous.comp q.2.continuous)) h2
  have h0 : S pole = pole := by
    have := hall 0 (by simpa using H.lt.le)
    rwa [H.start, H'.start, eq_comm] at this
  obtain ⟨c, t, hc0, hA⟩ := affine_of_pole hdet hS h0
  refine ⟨c, t, S, hc0, hA, hall, ?_⟩
  have hAM : ∀ z ∈ IGBlueprint.H, realMobius p m r s z = chart c t z := fun z hz =>
    OnePoint.coe_injective ((hS z hz).symm.trans (hA z hz))
  have hconf : Conf (localCoord G') hWin ⊤ := ⟨k'.1, k'.2.injOn, fun _ _ => trivial⟩
  have hE' : EqOn (localCoord G) (localCoord G' ∘ realMobius p m r s) (points hWin) := hE
  have hd := hE'.deriv hWin.isOpen
  rw [← S34J1.chg_eqOn (γ := γ) (fun z hz => hAM z hz) q'.1, hf, hf', chg_comp γ hconf (S34J1.conf_mob hdet)]
  exact N21_2Fin.pullAdd_congr_window h hE' fun z hz => by simp only [corr, hd hz]

/-- The areas correspond, because both are occupations. -/
theorem area_map (H : IsTimedDisk γ h η a b q) (H' : IsTimedDisk γ h η a b q') {c t : ℝ} {S : Sph ≃ₜ Sph} (hc : 0 < c)
    (hS : ∀ z ∈ IGBlueprint.H, S (pt z) = pt (chart c t z)) (hq : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q'.2 u = S (q.2 u)) :
    qArea γ q'.1 = (qArea γ q.1).map (chart c t) := by
  have hm := (continuous_chart_map c t).measurable
  have hHm : MeasurableSet QuantumZipper.H := QuantumZipper.isOpen_H.measurableSet
  have hH : ∀ z, chart c t z ∈ QuantumZipper.H ↔ z ∈ QuantumZipper.H := fun z => by
    show 0 < (chart c t z).im ↔ 0 < z.im
    rw [chart_im, mul_pos_iff_of_pos_left hc]
  ext B hB
  have o := H.occ (chart c t ⁻¹' B ∩ QuantumZipper.H) inter_subset_right ((hm hB).inter hHm)
  have o' := H'.occ (B ∩ QuantumZipper.H) inter_subset_right (hB.inter hHm)
  rw [Measure.map_apply hm hB, ← measure_inter_conull H'.area.2.1, ← measure_inter_conull (s := chart c t ⁻¹' B) H.area.2.1, ← o, ← o']
  congr 1
  ext u
  refine and_congr_right fun hu => ?_
  rw [hq u hu]
  constructor
  · rintro ⟨w, ⟨hw, hwH⟩, e⟩
    have hcc : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have e1 : chart c t ((w - t) / c) = w := by unfold chart; field_simp; ring
    have h1 : (w - t) / c ∈ QuantumZipper.H := (hH _).1 (e1.symm ▸ hwH)
    refine ⟨(w - t) / c, ⟨show chart c t _ ∈ B from e1.symm ▸ hw, h1⟩, S.injective ?_⟩
    rw [hS _ h1, e1, e]
  · rintro ⟨w, ⟨hw, hwH⟩, e⟩
    exact ⟨chart c t w, ⟨hw, (hH w).2 hwH⟩, by rw [← e, hS w hwH]⟩

/-- **26.D2.** An interval of a curve has at most one timed disk. -/
theorem n26_D2 (γ : ℝ) (h : PlaneField) (η : Contour) (a b : ℝ) (q q' : TDisk) (H : IsTimedDisk γ h η a b q)
    (H' : IsTimedDisk γ h η a b q') : q = q' := by
  obtain ⟨c, t, S, hc, hS, hq, hf⟩ := transition H H'
  have hid : chart 1 0 = id := funext fun z => by simp [chart]
  have hu := (existsUnique_chart _ H.area).2.2
  have h1 := hu 1 0 one_pos (by rw [hid, Measure.map_id]; exact H.centred)
  have h2 := hu c t hc (area_map H H' hc hS hq ▸ H'.centred)
  obtain rfl : c = 1 := h2.1.trans h1.1.symm
  obtain rfl : t = 0 := h2.2.trans h1.2.symm
  rw [hid] at hf hS
  -- the extension is the identity on the closed half-plane
  have hSi : ∀ x ∈ closure half, S x = x := fun x hx => by
    refine closure_minimal ?_ (isClosed_eq S.continuous continuous_id) hx
    rintro _ ⟨z, hz, rfl⟩
    exact hS z hz
  have hI : ∀ u : ℝ≥0, (u : ℝ) ≤ b - a → q.2 u = q'.2 u := fun u hu => by
    rw [hq u hu, hSi _ (H.onto ▸ mem_image_of_mem _ hu)]
  refine Prod.ext (hf.trans (chg_id γ _)) (ContinuousMap.ext fun u => ?_)
  rcases le_total (u : ℝ) (b - a) with h3 | h3
  · exact hI u h3
  · rw [H.stop u h3, H'.stop u h3]
    exact hI _ (Real.coe_toNNReal _ (sub_pos.2 H.lt).le).le

end MoT.S26DU
