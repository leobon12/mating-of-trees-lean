import MoT.S24BRBD

/-!
# 24.N9a: the disk with its two marks and a third point of its boundary, all permutations (text `35-tagfield.tex` 120-162; N9a)

The proof is shorter than that of the text (no cycle `1/(1-z)`, no scalar with `g³ = id`):
* first and second mark (`swap_ends`): reversal of the bead (4.C1a) and the length in the new chart (3.A4);
* first and third (`swap_first`): the right bank is 24.N8, the left bank its reflection; the translation which exchanges the first and the third
  mark is the reflection after `z ↦ 1 - z̄`, which exchanges `0` and `1` and keeps the field with three equal logarithms (`J_turn`);
* second and third: the composition of the two, in the chart `xz/(x+z)`, which is `markChart 0 x` up to a dilation.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N9A

open MoT.Anc MoT.For MoT.S03F1 MoT.Sk24t

variable {γ : ℝ}

/-! ## First and third mark -/

/-- The integral as the sum of the two banks, each by 24.N8. -/
theorem two_banks (hγ : γ ∈ Ioo 0 2) : ∃ C : ℝ≥0∞, ∀ F : HField × ℝ → ℝ≥0∞, Measurable F → ChartFree γ F →
    I γ F = C * (J γ (fun h => F (h, 1)) + J γ fun h => F (flipFld h, -1)) := by
  obtain ⟨⟨C, -, -, hC⟩, -⟩ := MoT.S24BRB.n8 (γ := γ) (a := dDr γ) hγ (S33P1.drift_pos hγ)
  have right : ∀ F : HField × ℝ → ℝ≥0∞, Measurable F → ChartFree γ F →
      ∫⁻ h, ∫⁻ x in Ioi (0 : ℝ), F (h, x) ∂qLen γ h ∂diskField γ 2 = C * J γ fun h => F (h, 1) := fun F hF hF' => by
    have h1 := hC 0 (fun h => F (h, 1)) (hF.comp measurable_prodMk_right)
    rw [abs_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one] at h1
    refine Eq.trans ?_ h1
    refine lintegral_congr fun h => setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have h2 := hF' h t t ht
    rw [div_self (ne_of_gt ht)] at h2
    show F (h, t) = F (chg γ hWin (mulChart ((t * Real.exp (-0) : ℝ) : ℂ)) h, 1)
    rw [neg_zero, Real.exp_zero, mul_one, h2]
  refine ⟨C, fun F hF hF' => ?_⟩
  have hflip := (S04C1.symm_bead γ (wedgeDrift γ 2)).2.1
  have hd : (diskField γ 2).map flipFld = diskField γ 2 := hflip.2
  have mf : Measurable fun q : HField × ℝ => F (flipFld q.1, -q.2) := hF.comp ((S04C1.measurable_flip.comp measurable_fst).prodMk measurable_snd.neg)
  have left : ∫⁻ h, ∫⁻ x in Iio (0 : ℝ), F (h, x) ∂qLen γ h ∂diskField γ 2 = C * J γ fun h => F (flipFld h, -1) := by
    rw [← right _ mf (free_flip hF')]
    have hm := aem_len hγ hF (T := Iio 0) measurableSet_Iio
    conv_lhs => rw [← hd]
    rw [lintegral_map' (by rwa [hd]) S04C1.measurable_flip.aemeasurable]
    refine lintegral_congr fun h => ?_
    rw [S04C1.len_flip, ← lintegral_indicator measurableSet_Iio, lintegral_map_equiv, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    show (Iio (0 : ℝ)).indicator (fun x => F (flipFld h, x)) (-x) = _
    simp only [indicator, mem_Iio, mem_Ioi, neg_lt_zero]
  rw [mul_add, ← right F hF hF', ← left, ← lintegral_add_left' (aem_len hγ hF measurableSet_Ioi)]
  refine lintegral_congr_ae ((ae_good hγ).mono fun h hh => ?_)
  have hu : (Ioi (0 : ℝ) ∪ Iio 0) = ({0}ᶜ : Set ℝ) := by rw [union_comm]; exact Iio_union_Ioi
  have hr : qLen γ h = (qLen γ h).restrict (Ioi 0 ∪ Iio 0) := by
    rw [hu]; exact (Measure.restrict_eq_self_of_ae_mem (measure_eq_zero_iff_ae_notMem.1 hh.2.1)).symm
  show ∫⁻ x, F (h, x) ∂qLen γ h = _
  conv_lhs => rw [hr]
  exact lintegral_union measurableSet_Iio (by rw [Set.disjoint_left]; intro x (h1 : 0 < x) (h2 : x < 0); exact lt_asymm h1 h2)

theorem swap_first (hγ : γ ∈ Ioo 0 2) {F : HField × ℝ → ℝ≥0∞} (hF : Measurable F) (hF' : ChartFree γ F) : I γ F = I γ (opFirst γ F) := by
  obtain ⟨C, hC⟩ := two_banks hγ
  rw [hC F hF hF', hC _ (meas_first hF) (free_first hF'), add_comm]
  have m1 : Measurable fun h : HField => F (h, 1) := hF.comp measurable_prodMk_right
  have m2 : Measurable fun h : HField => F (flipFld h, -1) := hF.comp (S04C1.measurable_flip.prodMk measurable_const)
  congr 2
  · rw [← J_turn hγ m2]
    congr 1
    funext h
    show F (flipFld (flipFld (chg γ hWin (affChart 1 1) h)), -1) = _
    rw [flip_flip]; rfl
  · rw [← J_turn hγ m1]
    congr 1
    funext h
    show F (flipFld (chg γ hWin (affChart 1 1) h), 1) = F (chg γ hWin (affChart 1 (-1)) (flipFld h), - -1)
    rw [flip_aff _ one_pos, neg_neg]

/-! ## Second and third mark -/

/-- **24.N9a** (`35-tagfield.tex` 120-162): the measure of disks with their two marks and a third point from the length of the boundary is invariant
under the three transpositions, hence under all permutations of the points. Type of `S24N9A.n9a`. -/
theorem n9a : ∀ {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (F : HField × ℝ → ℝ≥0∞) (hF : Measurable F) (hF' : ChartFree γ F),
    ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 =
      ∫⁻ h, ∫⁻ x, F (chg γ hWin (S33P1.markChart 0 x) h, -x⁻¹) ∂qLen γ h ∂diskField γ 2 ∧
    ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 =
      ∫⁻ h, ∫⁻ x, F (chg γ hWin (fun z => -1 / z) h, -x⁻¹) ∂qLen γ h ∂diskField γ 2 ∧
    ∫⁻ h, ∫⁻ x, F (h, x) ∂qLen γ h ∂diskField γ 2 =
      ∫⁻ h, ∫⁻ x, F (chg γ hWin (affChart 1 x) h, -x) ∂qLen γ h ∂diskField γ 2 := fun {γ} hγ F hF hF' => by
  refine ⟨?_, swap_ends hγ hF, swap_first hγ hF hF'⟩
  have m1 := meas_ends (γ := γ) hF
  have f1 := free_ends hF'
  refine (swap_ends hγ hF).trans ((swap_first hγ m1 f1).trans ((swap_ends hγ (meas_first m1)).trans ?_))
  refine lintegral_congr_ae ((ae_good hγ).mono fun h hh => lintegral_congr_ae ?_)
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hh.2.1] with x hx
  exact comp_eq hF' h hx

end MoT.S24N9A
