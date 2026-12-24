import MoT.SfcInverseDef
import MoT.SfcConeDef

/-!
# 21.H1, part a: a length without atoms as a change of variable, and the walls of a cut

The walls of the cut at a time `a` are reached by the walks of the marks, so a walk of a mark meets them, above the level of
its separation from `a`, in a set of lengths of measure zero (18.1 at the marks, 20.1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H1

open MoT MoT.Sfc

/-! ### A length without atoms -/

/-- The length up to `r` of a finite measure without atoms is continuous in `r`. -/
lemma continuous_real_Iic (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] : Continuous fun r => μ.real (Iic r) := by
  have hi : ∀ r : ℝ, IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Iic r) μ := fun r => (integrable_const 1).integrableOn
  have h : (fun r => μ.real (Iic r)) = fun r => μ.real (Iic (0 : ℝ)) + ∫ _ in (0 : ℝ)..r, (1 : ℝ) ∂μ := by
    funext r
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi r)]
    simp [setIntegral_const]
  rw [h]
  exact continuous_const.add (intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_const) 0)

/-- The lengths of the points of a null set of times are a null set of lengths. -/
lemma volume_lengths {ν : Measure ℝ} [NullSingletonClass ν] {b : ℝ} (hfin : ν (Iic b) < ⊤) (h0 : ν (Iic (0 : ℝ)) = 0)
    {E N : Set ℝ} (hE : ν E = 0) (hN : MeasurableSet N) (hsub : N ⊆ Ioc 0 (ν (Iic b)).toReal)
    (hNE : ∀ r ≤ b, (ν (Iic r)).toReal ∈ N → r ∈ E) : volume N = 0 := by
  set μ := ν.restrict (Iic b) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact hfin⟩
  set F : ℝ → ℝ := fun r => μ.real (Iic r) with hF
  have hFc : Continuous F := continuous_real_Iic μ
  have hFm : Monotone F := fun r s h => measureReal_mono (Iic_subset_Iic.2 h)
  have hFb : F b = (ν (Iic b)).toReal := by
    simp only [hF, hμ, Measure.real, Measure.restrict_apply measurableSet_Iic, inter_self]
  have hFr : ∀ r ≤ b, F r = (ν (Iic r)).toReal := fun r hr => by
    simp only [hF, hμ, Measure.real, Measure.restrict_apply measurableSet_Iic,
      inter_eq_left.2 (Iic_subset_Iic.2 hr)]
  have hF0 : F 0 = 0 := by
    have : μ (Iic (0 : ℝ)) = 0 := nonpos_iff_eq_zero.1 ((Measure.restrict_apply_le _ _).trans h0.le)
    simp only [hF, Measure.real, this, ENNReal.toReal_zero]
  have htot : ∀ r, F r ≤ F b := fun r => by
    rw [hFb]
    refine ENNReal.toReal_mono hfin.ne ?_
    rw [hμ, Measure.restrict_apply measurableSet_Iic]
    exact measure_mono inter_subset_right
  have huniv : μ univ = ENNReal.ofReal (F b) := by
    rw [hFb, ENNReal.ofReal_toReal hfin.ne, hμ, Measure.restrict_apply_univ]
  have hFb0 : 0 ≤ F b := measureReal_nonneg
  have hmap : μ.map F = volume.restrict (Ioc 0 (F b)) := by
    refine Measure.ext_of_Iic _ _ fun t => ?_
    rw [Measure.map_apply hFc.measurable measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
    have hv : Iic t ∩ Ioc 0 (F b) = Ioc 0 (min t (F b)) := by
      ext y; simp only [mem_inter_iff, mem_Iic, mem_Ioc, le_min_iff]; tauto
    rw [hv, Real.volume_Ioc, sub_zero]
    rcases lt_or_ge t 0 with ht | ht
    · have : F ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem fun r (hr : F r ≤ t) =>
        absurd (hr.trans_lt ht) (not_lt.2 measureReal_nonneg)
      rw [this, measure_empty, ENNReal.ofReal_of_nonpos ((min_le_left _ _).trans ht.le)]
    rcases le_or_gt (F b) t with htb | htb
    · have : F ⁻¹' Iic t = univ := eq_univ_of_forall fun r => (htot r).trans htb
      rw [this, huniv, min_eq_right htb]
    have hcl : IsClosed (F ⁻¹' Iic t) := isClosed_Iic.preimage hFc
    have hne : (F ⁻¹' Iic t).Nonempty := ⟨0, show F 0 ≤ t by rw [hF0]; exact ht⟩
    have hbd : BddAbove (F ⁻¹' Iic t) := ⟨b, fun r (hr : F r ≤ t) =>
      le_of_not_gt fun h => absurd ((hFm h.le).trans hr) (not_le.2 htb)⟩
    set r0 := sSup (F ⁻¹' Iic t) with hr0
    have hr0m : F r0 ≤ t := hcl.csSup_mem hne hbd
    have heq : F ⁻¹' Iic t = Iic r0 :=
      Subset.antisymm (fun r hr => le_csSup hbd hr) fun r hr => (hFm hr).trans hr0m
    have hr0b : r0 ≤ b := le_of_not_gt fun h => absurd ((hFm h.le).trans hr0m) (not_le.2 htb)
    have hr0t : F r0 = t := by
      refine le_antisymm hr0m ?_
      obtain ⟨r1, hr1, h1⟩ := intermediate_value_Icc hr0b hFc.continuousOn ⟨hr0m, htb.le⟩
      have : r1 ≤ r0 := le_csSup hbd (show F r1 ≤ t from h1.le)
      rw [← h1]; exact hFm this
    rw [heq, min_eq_left htb.le, ← hr0t]
    exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  have h1 : volume N = μ (F ⁻¹' N) := by
    rw [← Measure.map_apply hFc.measurable hN, hmap, Measure.restrict_apply hN,
      inter_eq_left.2 (hFb ▸ hsub)]
  rw [h1, hμ, Measure.restrict_apply (hFc.measurable hN)]
  refine measure_mono_null (fun r hr => ?_) hE
  exact hNE r hr.2 (hFr r hr.2 ▸ hr.1)

/-- The facts on the length of a walk which are used here, from 18.1. -/
structure Lengthy (ν : Measure ℝ) : Prop where
  atom : ∀ a, ν {a} = 0
  fin : ∀ b < (1 : ℝ), ν (Iic b) < ⊤
  total : ν univ = ⊤
  supp : ν (Ioo (0 : ℝ) 1)ᶜ = 0

namespace Lengthy

variable {ν : Measure ℝ}

lemma Iic_zero (h : Lengthy ν) : ν (Iic (0 : ℝ)) = 0 :=
  measure_mono_null (t := (Ioo (0 : ℝ) 1)ᶜ) (fun r hr hm => absurd hm.1 (not_lt.2 (mem_Iic.1 hr))) h.supp

lemma Icc_eq (h : Lengthy ν) (r : ℝ) : ν (Icc 0 r) = ν (Iic r) := by
  refine le_antisymm (measure_mono Icc_subset_Iic_self) ?_
  calc ν (Iic r) ≤ ν (Iic 0 ∪ Icc 0 r) := measure_mono fun y hy =>
        (le_total y 0).imp (fun h => h) fun h => ⟨h, hy⟩
    _ ≤ ν (Iic 0) + ν (Icc 0 r) := measure_union_le _ _
    _ = ν (Icc 0 r) := by rw [h.Iic_zero, zero_add]

lemma ge_one (h : Lengthy ν) {r : ℝ} (hr : 1 ≤ r) : ν (Iic r) = ⊤ := by
  refine top_le_iff.1 ?_
  calc (⊤ : ℝ≥0∞) = ν univ := h.total.symm
    _ ≤ ν (Iic r ∪ (Ioo (0 : ℝ) 1)ᶜ) := measure_mono fun y _ => by
        rcases le_or_gt y r with h1 | h1
        · exact Or.inl h1
        · exact Or.inr fun hy => absurd (hr.trans_lt h1) (not_lt.2 hy.2.le)
    _ ≤ ν (Iic r) + ν (Ioo (0 : ℝ) 1)ᶜ := measure_union_le _ _
    _ = ν (Iic r) := by rw [h.supp, add_zero]

/-- Every positive length is reached. -/
lemma reach (h : Lengthy ν) {ℓ : ℝ} (hℓ : 0 < ℓ) : ∃ r ∈ Ioo (0 : ℝ) 1, (ν (Iic r)).toReal = ℓ := by
  have : NullSingletonClass ν := ⟨h.atom⟩
  have hU : (⋃ n : ℕ, Iic (1 - 1 / ((n : ℝ) + 1))) = Iio (1 : ℝ) := by
    ext y
    simp only [mem_iUnion, mem_Iic, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hy
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
      exact ⟨n, by linarith⟩
  have hmono : Monotone fun n : ℕ => Iic (1 - 1 / ((n : ℝ) + 1)) := fun n m hnm => by
    refine Iic_subset_Iic.2 (sub_le_sub_left (one_div_le_one_div_of_le (by positivity) ?_) _)
    exact_mod_cast Nat.succ_le_succ hnm
  have htop : ν (Iio (1 : ℝ)) = ⊤ := by
    refine top_le_iff.1 ?_
    calc (⊤ : ℝ≥0∞) = ν univ := h.total.symm
      _ ≤ ν (Iio 1 ∪ (Ioo (0 : ℝ) 1)ᶜ) := measure_mono fun y _ => by
          rcases lt_or_ge y 1 with h1 | h1
          · exact Or.inl h1
          · exact Or.inr fun hy => absurd h1 (not_le.2 hy.2)
      _ ≤ ν (Iio 1) + ν (Ioo (0 : ℝ) 1)ᶜ := measure_union_le _ _
      _ = ν (Iio 1) := by rw [h.supp, add_zero]
  rw [← hU, hmono.measure_iUnion] at htop
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (htop ▸ ENNReal.ofReal_lt_top : ENNReal.ofReal ℓ <
    ⨆ n : ℕ, ν (Iic (1 - 1 / ((n : ℝ) + 1))))
  set b := 1 - 1 / ((n : ℝ) + 1) with hb
  have hb1 : b < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  have hb0 : 0 ≤ b := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith
  set μ := ν.restrict (Iic b) with hμ
  have : IsFiniteMeasure μ := ⟨by rw [hμ, Measure.restrict_apply_univ]; exact h.fin b hb1⟩
  have hμr : ∀ r ≤ b, μ.real (Iic r) = (ν (Iic r)).toReal := fun r hr => by
    simp only [hμ, Measure.real, Measure.restrict_apply measurableSet_Iic, inter_eq_left.2 (Iic_subset_Iic.2 hr)]
  have h0 : μ.real (Iic (0 : ℝ)) = 0 := by rw [hμr 0 hb0, h.Iic_zero, ENNReal.toReal_zero]
  have h1 : ℓ ≤ μ.real (Iic b) := by
    rw [hμr b le_rfl]
    exact (ENNReal.ofReal_le_iff_le_toReal (h.fin b hb1).ne).1 hn.le
  obtain ⟨r, hr, hrℓ⟩ := intermediate_value_Icc hb0 (continuous_real_Iic μ).continuousOn
    (show ℓ ∈ Icc (μ.real (Iic 0)) (μ.real (Iic b)) from ⟨by rw [h0]; exact hℓ.le, h1⟩)
  simp only at hrℓ
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 fun e => ?_, hr.2.trans_lt hb1⟩, (hμr r hr.2).symm.trans hrℓ⟩
  rw [← e, h0] at hrℓ
  exact hℓ.ne hrℓ

end Lengthy

/-- The length of a walk of `GoodWalks`. -/
lemma lengthy {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hg : GoodWalks γ h c S) {t : ℝ} (ht : t ∈ S)
    (i : Side) : Lengthy (wallLen γ h (walk (γ ^ 2) c t i)) := by
  obtain ⟨h1, h2, -, h4, h5⟩ := hg.common t ht i
  exact ⟨h2, h4, h5, measure_mono_null (compl_subset_compl.2 (seen_subset _ _)) (h1 .left).1⟩

/-! ### Last times -/

lemma lastTime_spec {z : ℝ → ℝ} (hz : Continuous z) (hunb : ∀ M T : ℝ, ∃ t, t < T ∧ z t < M) (t : ℝ) {u : ℝ}
    (hu : 0 ≤ u) :
    lastTime z t u ≤ t ∧ z (lastTime z t u) = z t - u ∧ ∀ r ∈ Ioc (lastTime z t u) t, z t - u < z r := by
  set A := {s | s ≤ t ∧ z s ≤ z t - u} with hA
  have hcl : IsClosed A := (isClosed_le continuous_id continuous_const).inter (isClosed_le hz continuous_const)
  have hne : A.Nonempty := by
    obtain ⟨s, hs, h⟩ := hunb (z t - u) t
    exact ⟨s, hs.le, h.le⟩
  have hbd : BddAbove A := ⟨t, fun s hs => hs.1⟩
  have hm : lastTime z t u ∈ A := hcl.csSup_mem hne hbd
  have hgt : ∀ r ∈ Ioc (lastTime z t u) t, z t - u < z r := fun r hr =>
    lt_of_not_ge fun h => absurd (le_csSup hbd (show r ∈ A from ⟨hr.2, h⟩)) (not_le.2 hr.1)
  refine ⟨hm.1, le_antisymm hm.2 (le_of_not_gt fun h => ?_), hgt⟩
  obtain ⟨r, hr, hrz⟩ := intermediate_value_Icc hm.1 hz.continuousOn
    (show z t - u ∈ Icc (z (lastTime z t u)) (z t) from ⟨h.le, by linarith⟩)
  have : r ≤ lastTime z t u := le_csSup hbd ⟨hr.2, hrz.le⟩
  rw [le_antisymm this hr.1] at hrz
  exact h.ne hrz

lemma lastTime_eq {z : ℝ → ℝ} {p x h : ℝ} (hp : p ≤ x) (hzp : z p = h) (hgt : ∀ r ∈ Ioc p x, h < z r) :
    lastTime z x (z x - h) = p := by
  refine IsGreatest.csSup_eq ⟨⟨hp, by rw [hzp]; linarith⟩, fun s hs => le_of_not_gt fun hps => ?_⟩
  exact absurd (hgt s ⟨hps, hs.1⟩) (not_lt.2 (by linarith [hs.2]))

/-- If the walks from `t` and `s` meet in the tree at distances `u` and `v`, the coordinate stays above that level between
`t` and `s`. -/
lemma level_between {z : ℝ → ℝ} (hz : Continuous z) (hunb : ∀ M T : ℝ, ∃ t, t < T ∧ z t < M) {t s u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (h : (lastTime z t u, lastTime z s v) ∈ treeRel z) :
    z s - v = z t - u ∧ ∀ r ∈ uIcc t s, z t - u ≤ z r := by
  obtain ⟨h1, h2, h3⟩ := lastTime_spec hz hunb t hu
  obtain ⟨k1, k2, k3⟩ := lastTime_spec hz hunb s hv
  have e : z s - v = z t - u := by rw [← k2, ← h2]; exact h.1.symm
  have A : ∀ r ∈ uIcc (lastTime z t u) t, z t - u ≤ z r := fun r hr => by
    rw [uIcc_of_le h1] at hr
    rcases eq_or_lt_of_le hr.1 with he | hl
    · rw [← he, h2]
    · exact (h3 r ⟨hl, hr.2⟩).le
  have C : ∀ r ∈ uIcc (lastTime z s v) s, z t - u ≤ z r := fun r hr => by
    rw [uIcc_of_le k1] at hr
    rcases eq_or_lt_of_le hr.1 with he | hl
    · rw [← he, k2, e]
    · rw [← e]; exact (k3 r ⟨hl, hr.2⟩).le
  refine ⟨e, fun r hr => ?_⟩
  rcases uIcc_subset_uIcc_union_uIcc (b := lastTime z t u) hr with hr | hr
  · exact A r (uIcc_comm t (lastTime z t u) ▸ hr)
  rcases uIcc_subset_uIcc_union_uIcc (b := lastTime z s v) hr with hr | hr
  · rw [← h2]; exact h.2 r hr
  · exact C r hr

/-! ### The walls of a cut, seen on the walk of a mark -/

/-- The levels `h` at which the walk from `x` is on a wall of the cut at `a`, above the separation of `x` and `a`, are a null
set. -/
theorem walls_null {γ : ℝ} {h : PlaneField} {η : Contour} {S : Set ℝ} {mk : ℕ → ℂ} {z : Side → ℝ → ℝ}
    (hg : GoodWalks γ h η S) (hS : markTimes η mk ⊆ S) (h20 : ∀ i, TreeOf γ h η i (z i) (markTimes η mk))
    (hcut : ∀ t, cut η t = ⋃ i, lengthWalk η.η (z i) t '' Ici 0)
    (hunb : ∀ i, ∀ M T : ℝ, ∃ t, t < T ∧ z i t < M)
    (a x : ℝ) (i : Side) {h'' : ℝ} (hx : h'' < z i x) (hm : sInf (z i '' uIcc a x) < h'')
    (ha : sInf (z i '' uIcc a x) < z i a) :
    volume {h' | h' ∈ Ioo (sInf (z i '' uIcc a x)) h'' ∧ η.η (lastTime (z i) x (z i x - h')) ∈ cut η a ∧
      η.η (lastTime (z i) x (z i x - h')) ≠ η.η a} = 0 := by
  have hzc : ∀ j, Continuous (z j) := fun j => (h20 j).cont
  set m := sInf (z i '' uIcc a x) with hmdef
  have hmem : ∀ j, ∃ d ∈ uIcc a x, z j d = sInf (z j '' uIcc a x) := fun j =>
    (isCompact_uIcc.image (hzc j)).sInf_mem (nonempty_uIcc.image _)
  have hlow : ∀ (j : Side) (p q : ℝ), ∀ r ∈ uIcc p q, sInf (z j '' uIcc p q) ≤ z j r := fun j p q r hr =>
    csInf_le (isCompact_uIcc.image (hzc j)).bddBelow (mem_image_of_mem _ hr)
  obtain ⟨d, hd, hdm⟩ := hmem i
  have hu : (0 : ℝ) < z i x - h'' := sub_pos.2 hx
  obtain ⟨s, hs, v, hv, hr, hw⟩ := (h20 i).inner x _ hu
  obtain ⟨hzs, hbtw⟩ := level_between (hzc i) (hunb i) hu.le hv hr
  rw [sub_sub_cancel] at hzs hbtw
  have hdxs : d ∉ uIcc x s := fun h1 => absurd (hbtw d h1) (not_le.2 (hdm.trans_lt hm))
  have hsS : s ∈ S := hS hs
  let T : ℝ → Side → Set ℝ := fun s' j => {h' | h' ∈ Ioo m h'' ∧ (j = i → m < sInf (z i '' uIcc a s')) ∧
    ∃ w ≥ 0, lengthWalk η.η (z i) s (z i s - h') = lengthWalk η.η (z j) s' w}
  have hT : ∀ s' ∈ markTimes η mk, ∀ j, volume (T s' j) = 0 := by
    intro s' hs' j
    by_cases hc : j = i → m < sInf (z i '' uIcc a s')
    swap
    · rw [show T s' j = ∅ from eq_empty_of_forall_notMem fun h' h1 => hc h1.2.1, measure_empty]
    have hs'S : s' ∈ S := hS hs'
    set A := walk (γ ^ 2) η s i with hA
    set B := walk (γ ^ 2) η s' j with hB
    have hLA : Lengthy (wallLen γ h A) := lengthy hg hsS i
    have hLB : Lengthy (wallLen γ h B) := lengthy hg hs'S j
    have : NullSingletonClass (wallLen γ h A) := ⟨hLA.atom⟩
    have hBc : IsClosed B.trace := by
      have : B.trace = range (B.rep : C(unitInterval, Sph)) := by
        ext y
        constructor
        · rintro ⟨r, hr, rfl⟩; exact ⟨⟨r, hr⟩, by simp [Curve.run, hr]⟩
        · rintro ⟨r, rfl⟩; exact ⟨r.1, r.2, by simp [Curve.run, r.2]⟩
      rw [this]; exact (isCompact_range (map_continuous _)).isClosed
    set N := {ℓ | ℓ ∈ Ioo 0 (z i s - m) ∧ pt (lengthWalk η.η (z i) s ℓ) ∈ B.trace} with hN
    have hNm : MeasurableSet N := by
      have hc : ContinuousOn (fun ℓ => pt (lengthWalk η.η (z i) s ℓ)) (Ici 0) :=
        OnePoint.continuous_coe.comp_continuousOn ((h20 i).walks s).1
      obtain ⟨C, hC, hCe⟩ := continuousOn_iff_isClosed.1 hc B.trace hBc
      have : N = C ∩ Ioo 0 (z i s - m) := by
        ext ℓ
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨(hCe ▸ (show ℓ ∈ _ ∩ Ici (0 : ℝ) from ⟨h2, h1.1.le⟩) : ℓ ∈ C ∩ Ici 0).1, h1⟩
        · rintro ⟨h2, h1⟩
          exact ⟨h1, ((hCe.symm ▸ (show ℓ ∈ C ∩ Ici (0 : ℝ) from ⟨h2, h1.1.le⟩)) : ℓ ∈ _ ∩ Ici 0).1⟩
      rw [this]; exact hC.measurableSet.inter measurableSet_Ioo
    have hN0 : volume N = 0 := by
      have hpos : 0 < z i s - m := by linarith [hm, hzs, hv]
      obtain ⟨b, hb, hbm⟩ := hLA.reach hpos
      have hray : ∀ r ∈ Ioo (0 : ℝ) 1, A.run r = pt (lengthWalk η.η (z i) s (wallLen γ h A (Iic r)).toReal) := by
        intro r hr'
        have := (h20 i).ray s hs r ⟨hr'.1.le, hr'.2⟩
        dsimp only at this
        rwa [← hA, hLA.Icc_eq] at this
      have hpos' : ∀ r, (wallLen γ h A (Iic r)).toReal ∈ N → 0 < r := fun r h1 =>
        lt_of_not_ge fun h2 => by
          have : wallLen γ h A (Iic r) = 0 := measure_mono_null (Iic_subset_Iic.2 h2) hLA.Iic_zero
          rw [this, ENNReal.toReal_zero] at h1
          exact lt_irrefl _ h1.1.1
      have hsub : N ⊆ Ioc 0 (wallLen γ h A (Iic b)).toReal := fun ℓ hℓ => ⟨hℓ.1.1, hbm ▸ hℓ.1.2.le⟩
      by_cases hj : j = i
      swap
      · have hj' : j = i.opp := by cases i <;> cases j <;> first | rfl | exact absurd rfl hj
        refine volume_lengths (hLA.fin b hb.2) hLA.Iic_zero (E := {r ∈ Ioo (0 : ℝ) 1 | A.run r ∈ B.trace})
          ?_ hNm hsub fun r hrb h1 => ?_
        · rw [hB, hj']; exact hg.other s hsS s' hs'S i
        have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hpos' r h1, hrb.trans_lt hb.2⟩
        exact ⟨hr1, (hray r hr1).symm ▸ h1.2⟩
      have hBi : B = walk (γ ^ 2) η s' i := by rw [hB, hj]
      have hds : d ∉ uIcc a s' := fun h1 =>
        absurd ((hc hj).trans_le (hlow i a s' d h1)) (by rw [hdm]; exact lt_irrefl _)
      have hdss : d ∈ uIcc s s' := by
        have h1 : d ∈ uIcc a s ∪ uIcc s x := uIcc_subset_uIcc_union_uIcc hd
        rcases h1 with h1 | h1
        swap
        · exact absurd (uIcc_comm s x ▸ h1) hdxs
        rcases uIcc_subset_uIcc_union_uIcc (b := s') h1 with h2 | h2
        · exact absurd h2 hds
        · exact uIcc_comm s' s ▸ h2
      have hne : s ≠ s' := fun e => by
        rw [← e, uIcc_self, mem_singleton_iff] at hdss
        exact hdxs (hdss ▸ right_mem_uIcc)
      have hABne : A ≠ B := fun e => by
        have h1 : A.start = pt (η.η s) := (hg.ends s hsS i).1
        have h2 : B.start = pt (η.η s') := hBi ▸ (hg.ends s' hs'S i).1
        rw [e, h2] at h1
        have h3 : η.η s' = η.η s := OnePoint.coe_injective h1
        have h4 : s' ∈ η.η ⁻¹' {η.η s} := h3
        rw [hg.single s hsS] at h4
        exact hne h4.symm
      set M := (A.merger B).1 with hM
      have hlen : (wallLen γ h A (Icc 0 M)).toReal = z i s - sInf (z i '' uIcc s s') := by
        have h1 := (h20 i).dist s hs s' hs' hne
        have h2 := (h20 i).net s' hs' s hs
        simp only [← hA, ← hBi] at h1
        rw [increment, netLen, ← hA, ← hBi, if_neg hABne, ← hM] at h2
        unfold treeDist at h1
        linarith
      have hMle : sInf (z i '' uIcc s s') ≤ m := (hlow i s s' d hdss).trans hdm.le
      refine volume_lengths (hLA.fin b hb.2) hLA.Iic_zero (E := {r ∈ Ioo (0 : ℝ) M | A.run r ∈ B.trace})
        ?_ hNm hsub fun r hrb h1 => ?_
      · rw [hM, hBi]; exact hg.same s hsS s' hs'S hne i
      have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨hpos' r h1, hrb.trans_lt hb.2⟩
      refine ⟨⟨hr1.1, lt_of_not_ge fun hMr => ?_⟩, (hray r hr1).symm ▸ h1.2⟩
      have h3 : (wallLen γ h A (Icc 0 M)).toReal ≤ (wallLen γ h A (Iic r)).toReal := by
        rw [hLA.Icc_eq]
        exact ENNReal.toReal_mono (hLA.fin r hr1.2).ne (measure_mono (Iic_subset_Iic.2 hMr))
      linarith [h1.1.2]
    have hsubT : T s' j ⊆ (fun h' => z i s - h') ⁻¹' N := by
      rintro h' ⟨h1, -, w, hw0, hww⟩
      refine ⟨⟨by linarith [h1.2, hzs, hv], by linarith [h1.1]⟩, ?_⟩
      rw [hww]
      have : ∃ r ∈ Ico (0 : ℝ) 1, (wallLen γ h B (Icc 0 r)).toReal = w := by
        rcases eq_or_lt_of_le hw0 with e | hwpos
        · refine ⟨0, ⟨le_rfl, one_pos⟩, ?_⟩
          rw [hLB.Icc_eq, hLB.Iic_zero, ENNReal.toReal_zero, e]
        · obtain ⟨r, hr', h2⟩ := hLB.reach hwpos
          exact ⟨r, ⟨hr'.1.le, hr'.2⟩, hLB.Icc_eq r ▸ h2⟩
      obtain ⟨r, hr', h2⟩ := this
      have h3 := (h20 j).ray s' hs' r hr'
      rw [← hB] at h3
      simp only [h2] at h3
      exact h3 ▸ mem_image_of_mem _ ⟨hr'.1, hr'.2.le⟩
    refine measure_mono_null hsubT ?_
    exact (MeasureTheory.Measure.measurePreserving_sub_left volume (z i s)).preimage_null hN0
  have hcount : (markTimes η mk).Countable := countable_range _
  have : Countable Side := ⟨⟨fun s => if s = .left then 0 else 1, fun a b h => by
    cases a <;> cases b <;> simp_all⟩⟩
  refine measure_mono_null (t := ⋃ s' ∈ markTimes η mk, ⋃ j, T s' j) ?_
    ((measure_biUnion_null_iff hcount).2 fun s' hs' => measure_iUnion_null fun j => hT s' hs' j)
  rintro h' ⟨h1, h2, h3⟩
  have hq : η.η (lastTime (z i) x (z i x - h')) = lengthWalk η.η (z i) s (z i s - h') := by
    have := hw (h'' - h') (by linarith [h1.2])
    rw [show z i x - h'' + (h'' - h') = z i x - h' by ring,
      show v + (h'' - h') = z i s - h' by linarith] at this
    exact this
  rw [hcut a, mem_iUnion] at h2
  obtain ⟨j, ℓ, hℓ, hℓq⟩ := h2
  have hℓ0 : 0 < ℓ := lt_of_le_of_ne hℓ fun e => h3 (by rw [← hℓq, ← e]; exact ((h20 j).walks a).2.1)
  obtain ⟨u', hu'0, hu'ℓ, hu'a⟩ : ∃ u' : ℝ, 0 < u' ∧ u' ≤ ℓ ∧ u' < z i a - m := by
    refine ⟨min ℓ (z i a - m) / 2, half_pos (lt_min hℓ0 (sub_pos.2 ha)), ?_, ?_⟩
    · linarith [min_le_left ℓ (z i a - m)]
    · linarith [min_le_right ℓ (z i a - m), sub_pos.2 ha]
  obtain ⟨s', hs', v', hv', hr', hw'⟩ := (h20 j).inner a u' hu'0
  obtain ⟨-, hbtw'⟩ := level_between (hzc j) (hunb j) hu'0.le hv' hr'
  refine mem_iUnion₂.2 ⟨s', hs', mem_iUnion.2 ⟨j, h1, fun hj => ?_, v' + (ℓ - u'), by linarith, ?_⟩⟩
  · have h4 : z j a - u' ≤ sInf (z j '' uIcc a s') :=
      le_csInf (nonempty_uIcc.image _) (by rintro _ ⟨r, hr, rfl⟩; exact hbtw' r hr)
    rw [hj] at h4
    linarith
  · have := hw' (ℓ - u') (by linarith)
    rw [add_sub_cancel, hℓq, hq] at this
    exact this

end MoT.Pf.S21_H1
