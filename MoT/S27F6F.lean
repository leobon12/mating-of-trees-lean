import MoT.S34J1C
import MoT.S27F6A

/-!
# Piece 27.F6, part F: the boundary of a disk, run by length (deterministic)

`bp ν`: the boundary point at length `v`, for a measure `ν` on the line of mass `l`, without atoms and without gaps. It is a continuous map of `[0,l]`
onto the closed line, injective up to the two ends. `bdryPt γ h` is `bp (rootLen γ h)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27F6

open MoT.Lev MoT.For

/-- The position of the length `v`. -/
def posi (ν : Measure ℝ) (v : ℝ) : ℝ := sInf {x : ℝ | ENNReal.ofReal v ≤ ν (Iic x)}

def bp (ν : Measure ℝ) (v : ℝ) : Sph := if 0 < v ∧ ENNReal.ofReal v < ν univ then realPt (posi ν v) else pole

theorem bdryPt_eq (γ : ℝ) (h : HField) : bdryPt γ h = bp (rootLen γ h) := rfl

section Bp
variable {ν : Measure ℝ} {l u v : ℝ}

/-- Mass `l`, no atoms, no gaps. -/
structure Loop (ν : Measure ℝ) (l : ℝ) : Prop where
  pos : 0 < l
  mass : ν univ = ENNReal.ofReal l
  diffuse : diffuseSupport univ ν

/-- The distribution function. -/
def cdf (ν : Measure ℝ) (x : ℝ) : ℝ := (ν (Iic x)).toReal

theorem Loop.fin (H : Loop ν l) (s : Set ℝ) : ν s ≠ ⊤ :=
  ((measure_mono (subset_univ s)).trans_lt (by rw [H.mass]; exact ENNReal.ofReal_lt_top)).ne

theorem Loop.finite (H : Loop ν l) : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.2 (H.fin univ)⟩

theorem Loop.open_pos (H : Loop ν l) {s : Set ℝ} (hs : IsOpen s) (h : s.Nonempty) : 0 < ν s := H.diffuse.2 s (subset_univ _) hs h

theorem Loop.lt (H : Loop ν l) {x y : ℝ} (h : x < y) : ν (Iic x) < ν (Iic y) := by
  have h2 : ν (Iic x) + ν (Ioo x y) ≤ ν (Iic y) := by
    rw [← measure_union (disjoint_left.2 fun z hz hz' => not_lt.2 (mem_Iic.1 hz) hz'.1) measurableSet_Ioo]
    exact measure_mono (union_subset (Iic_subset_Iic.2 h.le) fun z hz => hz.2.le)
  exact lt_of_lt_of_le (ENNReal.lt_add_right (H.fin _) (H.open_pos isOpen_Ioo (nonempty_Ioo.2 h)).ne') h2

theorem Loop.strict (H : Loop ν l) : StrictMono (cdf ν) := fun _ _ h => (ENNReal.toReal_lt_toReal (H.fin _) (H.fin _)).2 (H.lt h)

theorem Loop.cdf_mem (H : Loop ν l) (x : ℝ) : cdf ν x ∈ Ioo 0 l := by
  have h1 : 0 < ν (Iic x) := (H.open_pos isOpen_Iio nonempty_Iio).trans_le (measure_mono Iio_subset_Iic_self)
  have h2 : ν (Iic x) < ENNReal.ofReal l := (H.lt (lt_add_one x)).trans_le (H.mass ▸ measure_mono (subset_univ _))
  exact ⟨ENNReal.toReal_pos h1.ne' (H.fin _), by
    have := (ENNReal.toReal_lt_toReal (H.fin _) ENNReal.ofReal_ne_top).2 h2
    rwa [ENNReal.toReal_ofReal H.pos.le] at this⟩

theorem Loop.pos_cdf (H : Loop ν l) (x : ℝ) : posi ν (cdf ν x) = x := by
  have : {y : ℝ | ENNReal.ofReal (cdf ν x) ≤ ν (Iic y)} = Ici x := by
    ext y
    rw [mem_ofPred_eq, cdf, ENNReal.ofReal_toReal (H.fin _), mem_Ici]
    exact ⟨fun h => not_lt.1 fun h' => (H.lt h').not_ge h, fun h => measure_mono (Iic_subset_Iic.2 h)⟩
  rw [posi, this, csInf_Ici]

theorem Loop.exists_cdf (H : Loop ν l) (h : v ∈ Ioo 0 l) : ∃ x, cdf ν x = v := by
  have := H.finite
  refine ⟨S34J1.quant ν (ENNReal.ofReal v), ?_⟩
  rw [cdf, S34J1.mass_quant H.diffuse.1 (ENNReal.ofReal_pos.2 h.1) (by rw [H.mass]; exact (ENNReal.ofReal_lt_ofReal_iff H.pos).2 h.2),
    ENNReal.toReal_ofReal h.1.le]

theorem Loop.bp_in (H : Loop ν l) (h : v ∈ Ioo 0 l) : bp ν v = realPt (posi ν v) :=
  ite_eq_left ⟨h.1, by rw [H.mass]; exact (ENNReal.ofReal_lt_ofReal_iff H.pos).2 h.2⟩

theorem Loop.bp_cdf (H : Loop ν l) (x : ℝ) : bp ν (cdf ν x) = realPt x := by rw [H.bp_in (H.cdf_mem x), H.pos_cdf]

theorem bp_zero : bp ν 0 = pole := ite_eq_right fun h => lt_irrefl _ h.1

theorem Loop.bp_end (H : Loop ν l) : bp ν l = pole := ite_eq_right fun h => by rw [H.mass] at h; exact lt_irrefl _ h.2

theorem realPt_ne (x : ℝ) : realPt x ≠ pole := OnePoint.coe_ne_infty _

theorem realPt_inj {x y : ℝ} (h : realPt x = realPt y) : x = y := Complex.ofReal_injective (OnePoint.coe_injective h)

/-- Outside a bounded interval of positions there are only small and large lengths. -/
theorem Loop.bp_cases (H : Loop ν l) (h : v ∈ Icc 0 l) : (v = 0 ∨ v = l) ∨ ∃ x, cdf ν x = v ∧ bp ν v = realPt x := by
  rcases h.1.eq_or_lt with h1 | h1
  · exact Or.inl (Or.inl h1.symm)
  rcases h.2.eq_or_lt with h2 | h2
  · exact Or.inl (Or.inr h2)
  · obtain ⟨x, hx⟩ := H.exists_cdf ⟨h1, h2⟩
    exact Or.inr ⟨x, hx, by rw [← hx, H.bp_cdf]⟩

theorem Loop.bp_eq (H : Loop ν l) (hu : u ∈ Icc 0 l) (hv : v ∈ Icc 0 l) : bp ν u = bp ν v ↔ circDist l u v = 0 := by
  constructor
  · intro h
    rw [cd_zero hu hv]
    have e0 : ∀ {w : ℝ}, (w = 0 ∨ w = l) → bp ν w = pole := by
      rintro w (rfl | rfl)
      · exact bp_zero
      · exact H.bp_end
    rcases H.bp_cases hu with h1 | ⟨a, h1, h2⟩ <;> rcases H.bp_cases hv with h3 | ⟨b, h3, h4⟩
    · rcases h1 with rfl | rfl <;> rcases h3 with rfl | rfl <;> simp
    · rw [e0 h1, h4] at h; exact absurd h.symm (realPt_ne b)
    · rw [e0 h3, h2] at h; exact absurd h (realPt_ne a)
    · rw [h2, h4] at h
      left; rw [← h1, ← h3, realPt_inj h]
  · intro h
    rcases (cd_zero hu hv).1 h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · rw [bp_zero, H.bp_end]
    · rw [bp_zero, H.bp_end]

theorem Loop.bp_image (H : Loop ν l) : bp ν '' Icc 0 l = insert pole (range realPt) := by
  apply Subset.antisymm
  · rintro _ ⟨v, hv, rfl⟩
    rcases H.bp_cases hv with (rfl | rfl) | ⟨x, -, h⟩
    · exact Or.inl bp_zero
    · exact Or.inl H.bp_end
    · exact Or.inr ⟨x, h.symm⟩
  · rintro _ (rfl | ⟨x, rfl⟩)
    · exact ⟨0, ⟨le_rfl, H.pos.le⟩, bp_zero⟩
    · exact ⟨cdf ν x, Ioo_subset_Icc_self (H.cdf_mem x), H.bp_cdf x⟩

/-- Near the two ends the boundary point is near the root. -/
theorem Loop.near_pole (H : Loop ν l) {U : Set Sph} (hU : U ∈ 𝓝 pole) :
    ∃ a ∈ Ioo 0 l, ∃ b ∈ Ioo 0 l, ∀ v ∈ Icc 0 l, (v < a ∨ b < v) → bp ν v ∈ U := by
  obtain ⟨K, ⟨-, hK⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 (show U ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) from hU)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨cdf ν (-|R| - 1), H.cdf_mem _, cdf ν (|R| + 1), H.cdf_mem _, fun v hv h => ?_⟩
  have hp : pole ∈ U := hKU (Or.inr rfl)
  rcases H.bp_cases hv with (rfl | rfl) | ⟨x, hx, h2⟩
  · rw [bp_zero]; exact hp
  · rw [H.bp_end]; exact hp
  · rw [h2]
    refine hKU (Or.inl ⟨(x : ℂ), fun hxK => ?_, rfl⟩)
    have h3 := hR hxK
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs] at h3
    have h4 := abs_le.1 (h3.trans (le_abs_self R))
    rcases h with h | h
    · have := H.strict.lt_iff_lt.1 (hx.trans_lt h); linarith [h4.1]
    · have := H.strict.lt_iff_lt.1 (h.trans_eq hx.symm); linarith [h4.2]

theorem Loop.bp_cont (H : Loop ν l) : ContinuousOn (bp ν) (Icc 0 l) := by
  intro v hv
  have hends : (v = 0 ∨ v = l) → ContinuousWithinAt (bp ν) (Icc 0 l) v := fun h => by
    have h1 : bp ν v = pole := by
      rcases h with rfl | rfl
      · exact bp_zero
      · exact H.bp_end
    intro U hU
    rw [h1] at hU
    obtain ⟨a, ha, b, hb, h2⟩ := H.near_pole hU
    show ∀ᶠ w in 𝓝[Icc 0 l] v, bp ν w ∈ U
    rcases h with rfl | rfl
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ha.1)] with w hw hw' using h2 w hw (Or.inl hw')
    · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hb.2)] with w hw hw' using h2 w hw (Or.inr hw')
  rcases hv.1.eq_or_lt with h1 | h1
  · exact hends (Or.inl h1.symm)
  rcases hv.2.eq_or_lt with h2 | h2
  · exact hends (Or.inr h2)
  have hm : MonotoneOn (posi ν) (Ioo 0 l) := fun u hu w hw huw => by
    obtain ⟨a, rfl⟩ := H.exists_cdf hu
    obtain ⟨b, rfl⟩ := H.exists_cdf hw
    rw [H.pos_cdf, H.pos_cdf]
    exact H.strict.le_iff_le.1 huw
  have hi : posi ν '' Ioo 0 l = univ := eq_univ_of_forall fun x => ⟨cdf ν x, H.cdf_mem x, H.pos_cdf x⟩
  have hc : ContinuousAt (posi ν) v := continuousAt_of_monotoneOn_of_image_mem_nhds hm (Ioo_mem_nhds h1 h2) (by rw [hi]; exact univ_mem)
  have hc' : ContinuousAt (fun w => realPt (posi ν w)) v :=
    (OnePoint.continuous_coe.comp Complex.continuous_ofReal).continuousAt.comp hc
  refine (hc'.congr ?_).continuousWithinAt
  filter_upwards [Ioo_mem_nhds h1 h2] with w hw using (H.bp_in hw).symm

end Bp

/-! ## The closed half-plane -/

theorem closure_half : closure (pt '' {z : ℂ | 0 < z.im}) = insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
  apply Subset.antisymm
  · refine closure_minimal ((image_mono (s := {z : ℂ | 0 < z.im}) (t := {z : ℂ | 0 ≤ z.im}) fun z (hz : 0 < z.im) => hz.le).trans (subset_insert _ _)) ?_
    have h : (insert pole (pt '' {z : ℂ | 0 ≤ z.im}))ᶜ = pt '' {z : ℂ | z.im < 0} := by
      ext w
      induction w using OnePoint.rec with
      | infty =>
        refine iff_of_false (fun h => h (Or.inl rfl)) ?_
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      | coe z =>
        constructor
        · intro h
          exact ⟨z, show z.im < 0 from not_le.1 fun h' => h (Or.inr ⟨z, h', rfl⟩), rfl⟩
        · rintro ⟨w, hw, he⟩ (h | ⟨w', hw', he'⟩)
          · exact OnePoint.coe_ne_infty z h
          · have e1 : w = z := OnePoint.coe_injective he
            have e2 : w' = z := OnePoint.coe_injective he'
            rw [← e1] at e2; rw [e2] at hw'
            exact (show w.im < 0 from hw).not_ge hw'
    rw [← isOpen_compl_iff, h]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  · rintro _ (rfl | ⟨z, hz, rfl⟩)
    · refine mem_closure_iff_nhds.2 fun U hU => ?_
      obtain ⟨K, ⟨-, hK⟩, hKU⟩ := OnePoint.hasBasis_nhds_infty.mem_iff.1 (show U ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) from hU)
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      have h1 : ((|R| + 1 : ℝ) : ℂ) * Complex.I ∉ K := fun h => by
        have := hR h
        rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
        linarith [le_abs_self R]
      exact ⟨_, hKU (Or.inl ⟨_, h1, rfl⟩), _, (by simp; positivity : 0 < (((|R| + 1 : ℝ) : ℂ) * Complex.I).im), rfl⟩
    · refine image_closure_subset_closure_image OnePoint.continuous_coe ⟨z, ?_, rfl⟩
      rw [Complex.closure_setOfPred_lt_im]; exact hz

theorem line_mem_closure {w : Sph} (h : w ∈ insert pole (range realPt)) : w ∈ closure (pt '' {z : ℂ | 0 < z.im}) := by
  rw [closure_half]
  rcases h with rfl | ⟨x, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨x, by simp, rfl⟩

theorem closure_cases {w : Sph} (h : w ∈ closure (pt '' {z : ℂ | 0 < z.im})) :
    w ∈ insert pole (range realPt) ∨ ∃ z : ℂ, 0 < z.im ∧ w = pt z := by
  rw [closure_half] at h
  rcases h with rfl | ⟨z, hz, rfl⟩
  · exact Or.inl (Or.inl rfl)
  · rcases (show 0 ≤ z.im from hz).eq_or_lt with h | h
    · exact Or.inl (Or.inr ⟨z.re, congrArg pt (Complex.ext (by simp) (by simpa using h))⟩)
    · exact Or.inr ⟨z, h, rfl⟩

end MoT.S27F6
