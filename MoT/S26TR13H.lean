import IGBlueprint.Lib.N11_4SriLan
import IGBlueprint.Lib.N36_3Pair
import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S17Reversal
import IGBlueprint.S53Dual
import MoT.S26TR15B
import MoT.S26J3
import MoT.S27F6F
import MoT.S26TR13Def
import MoT.S26TR14D
import MoT.S26TRHA
import MoT.S33P1D

/-!
# 26.Tr13, part H: scaling and mirror (deterministic)

`fits_scaled`: if the enlarged disk of the enlarged gap fits, the gap fits. `fits_mirror`: if the mirror image fits with the colour `L`, the disk fits with the
colour `R`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.S26TR15 MoT.S03A1B MoT.S03A2

variable {γ : ℝ}

theorem coord_smul (j : Side) (c : ℝ) (p : ℝ × ℝ) : coord j (c • p) = c * coord j p := by cases j <;> rfl

theorem len_scaled (hγ : 0 < γ) {g : HField} (H : EdgeEvent γ univ g) {c : ℝ≥0} (hc : 0 < c) :
    rootLen γ (shift g (lift γ c)) = (c : ℝ≥0∞) • rootLen γ g := by
  have h7 := vague_smul (edgeSeq_shift (c := lift γ c)) H.lim.1 H.lim.2.1 H.lim.2.2
  have h8 : Real.exp (γ / 2 * lift γ c) = c := by
    rw [lift, ← mul_assoc, show γ / 2 * (2 / γ) = 1 by field_simp, one_mul, Real.exp_log (NNReal.coe_pos.2 hc)]
  rw [h8, ENNReal.ofReal_coe_nnreal] at h7
  rw [← S33P1.edgeLen_univ, ← S33P1.edgeLen_univ]
  exact Vg.unique isOpen_univ (edgeLen_spec h7) h7

theorem bdry_scaled {g g' : HField} {c : ℝ≥0} (hc : 0 < c) (H : rootLen γ g' = (c : ℝ≥0∞) • rootLen γ g) (w : ℝ) :
    bdryPt γ g' (c * w) = bdryPt γ g w := by
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have h0 : (c : ℝ≥0∞) ≠ 0 := by exact_mod_cast hc.ne'
  have e : ENNReal.ofReal (c * w) = (c : ℝ≥0∞) * ENNReal.ofReal w := by rw [ENNReal.ofReal_mul hc'.le, ENNReal.ofReal_coe_nnreal]
  have e1 : ∀ s, ENNReal.ofReal (c * w) ≤ rootLen γ g' s ↔ ENNReal.ofReal w ≤ rootLen γ g s := fun s => by
    rw [H, e, Measure.smul_apply, smul_eq_mul, ENNReal.mul_le_mul_iff_right h0 ENNReal.coe_ne_top]
  have e2 : ENNReal.ofReal (c * w) < rootLen γ g' univ ↔ ENNReal.ofReal w < rootLen γ g univ := by
    rw [H, e, Measure.smul_apply, smul_eq_mul, ENNReal.mul_lt_mul_iff_right h0 ENNReal.coe_ne_top]
  unfold bdryPt
  simp only [e1, e2, mul_pos_iff_of_pos_left hc']

theorem fits_scaled (hγ : 0 < γ) {z z' : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {c : ℝ≥0} (hc : 0 < c) (Hz : ∀ t, z' t = (c : ℝ) • z ((c ^ 2)⁻¹ * t))
    {j : Side} {a b : ℝ≥0} {q : TDisk} (hq : S33P1.Nice γ q.1) (H : Fits γ z' j (c ^ 2 * a) (c ^ 2 * b) (bigger γ c q)) : Fits γ z j a b q := by
  have h2 : (0 : ℝ≥0) < c ^ 2 := by positivity
  have hc' : (0 : ℝ) < c := NNReal.coe_pos.2 hc
  have hz' : ∀ t, z' (c ^ 2 * t) = (c : ℝ) • z t := fun t => by rw [Hz, inv_mul_cancel_left₀ h2.ne']
  have hL := len_scaled hγ hq.ev hc
  have hb : ∀ u, (bigger γ c q).2 (c ^ 2 * u) = q.2 u := fun u => by rw [bigger_snd, mul_div_cancel_left₀ _ h2.ne']
  have hl : coord j (z' (c ^ 2 * b)) - coord j (z' (c ^ 2 * a)) = c * (coord j (z b) - coord j (z a)) := by
    rw [hz', hz', coord_smul, coord_smul, mul_sub]
  refine ⟨fun i s t has hst htb he hm => ?_, ?_, fun u v hu => ?_⟩
  · have h1 := H.links i (c ^ 2 * s) (c ^ 2 * t) (mul_lt_mul_of_pos_left has h2) (mul_le_mul_of_nonneg_left hst h2.le) (mul_lt_mul_of_pos_left htb h2)
      (by rw [hz', hz', coord_smul, coord_smul, he]) fun w hw => by
        have e : w = c ^ 2 * ((c ^ 2)⁻¹ * w) := (mul_inv_cancel_left₀ h2.ne' w).symm
        rw [e] at hw ⊢
        rw [hz', hz', coord_smul, coord_smul]
        exact mul_le_mul_of_nonneg_left (hm _ ⟨le_of_mul_le_mul_left hw.1 h2, le_of_mul_le_mul_left hw.2 h2⟩) hc'.le
    rwa [← mul_tsub, ← mul_tsub, hb, hb] at h1
  · have h1 := H.len
    rw [hl, show (bigger γ c q).1 = shift q.1 (lift γ c) from rfl, hL, Measure.smul_apply, smul_eq_mul, ENNReal.ofReal_mul hc'.le,
      ENNReal.ofReal_coe_nnreal] at h1
    exact (ENNReal.mul_right_inj (by exact_mod_cast hc.ne') ENNReal.coe_ne_top).1 h1
  · obtain ⟨h3, h4, h5, h6⟩ := hu
    have hg : ∀ w, (gapExc z' (c ^ 2 * a) (c ^ 2 * b)).1 (c ^ 2 * w) = (c : ℝ) • (gapExc z a b).1 w := fun w => by
      rw [gapExc_scaled hz hc Hz, S02C9.scaleMark_eq]
      show (c : ℝ) • (gapExc z a b).1 (c ^ 2 * w / c ^ 2) = _
      rw [mul_div_cancel_left₀ _ h2.ne']
    have hg2 : (gapExc z' (c ^ 2 * a) (c ^ 2 * b)).2 = c ^ 2 * (gapExc z a b).2 := (mul_tsub _ _ _).symm
    have h1 := H.pos (c ^ 2 * u) (c * v) ⟨mul_pos h2 h3, by rw [hg2]; exact mul_lt_mul_of_pos_left h4 h2, by rw [hg, coord_smul, h5], fun w hw => by
      have e : w = c ^ 2 * ((c ^ 2)⁻¹ * w) := (mul_inv_cancel_left₀ h2.ne' w).symm
      rw [hg2] at hw
      rw [e] at hw ⊢
      rw [hg, coord_smul]
      exact mul_le_mul_of_nonneg_left (h6 _ ⟨le_of_mul_le_mul_left hw.1 h2, le_of_mul_le_mul_left hw.2 h2⟩) hc'.le⟩
    rw [hb, hl] at h1
    rw [h1]
    have key := bdry_scaled hc hL
    cases j
    · show bdryPt γ (shift q.1 (lift γ c)) (c * _ - c * v) = bdryPt γ q.1 (_ - v)
      rw [← mul_sub, key]
    · exact key v

theorem gap_scaled {z z' : ℝ≥0 → ℝ × ℝ} {c : ℝ≥0} (hc : 0 < c) (Hz : ∀ t, z' t = (c : ℝ) • z ((c ^ 2)⁻¹ * t)) {a b : ℝ≥0} (H : IsGap (ancFree z) a b) :
    IsGap (ancFree z') (c ^ 2 * a) (c ^ 2 * b) := by
  have h2 : (0 : ℝ≥0) < c ^ 2 := by positivity
  have e : ancFree z' = (fun t => c ^ 2 * t) '' ancFree z := by
    rw [show z' = fun t => (c : ℝ) • z ((c ^ 2)⁻¹ * t) from funext Hz]
    exact Pf.S02_C5.ancFree_scale _ (NNReal.coe_pos.2 hc) h2
  rw [e]
  refine ⟨mul_lt_mul_of_pos_left H.lt h2, mem_image_of_mem _ H.left, mem_image_of_mem _ H.right, ?_⟩
  rintro _ ht ⟨t, h, rfl⟩
  exact H.empty t ⟨lt_of_mul_lt_mul_left ht.1 h2.le, lt_of_mul_lt_mul_left ht.2 h2.le⟩ h

/-! ## The mirror -/

theorem len_flip (g : HField) : rootLen γ (Anc.flip g) = (rootLen γ g).map Neg.neg := by
  have h := S13X.qLenOn_mir (γ := γ) isOpen_univ (S13X.mir_flip g)
  rwa [neg_univ] at h

theorem nice_loop {g : HField} (H : S33P1.Nice γ g) {l : ℝ} (hl : 0 < l) (hm : rootLen γ g univ = ENNReal.ofReal l) : S27F6.Loop (rootLen γ g) l := by
  refine ⟨hl, hm, H.atom, fun B _ hB hn => ?_⟩
  obtain ⟨x, hx⟩ := hn
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.1 hB x hx
  rw [Real.ball_eq_Ioo] at he
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - ε < x by linarith)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show x < x + ε by linarith)
  exact (H.supp p r (by exact_mod_cast hp2.trans hr1)).trans_le (measure_mono fun y hy => he ⟨hp1.trans hy.1, hy.2.trans hr2⟩)

theorem loop_neg {ν : Measure ℝ} {l : ℝ} (H : S27F6.Loop ν l) : S27F6.Loop (ν.map Neg.neg) l := by
  refine ⟨H.pos, by rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, H.mass], fun x => ?_, fun B _ hB hn => ?_⟩
  · rw [Measure.map_apply measurable_neg (measurableSet_singleton x)]
    have : (Neg.neg ⁻¹' {x} : Set ℝ) = {-x} := by ext y; simp
    rw [this]; exact H.diffuse.1 _
  · rw [Measure.map_apply measurable_neg hB.measurableSet]
    obtain ⟨x, hx⟩ := hn
    exact H.diffuse.2 _ (subset_univ _) (hB.preimage continuous_neg) ⟨-x, by simpa using hx⟩

/-- The boundary points of the mirror image. -/
theorem bdry_flip {g : HField} {l : ℝ} (H : S27F6.Loop (rootLen γ g) l) {v : ℝ} (hv : v ∈ Ioo 0 l) :
    bdryPt γ (Anc.flip g) (l - v) = mirror (bdryPt γ g v) := by
  obtain ⟨x, rfl⟩ := H.exists_cdf hv
  have := H.finite
  have H' := loop_neg H
  rw [S27F6.bdryPt_eq, S27F6.bdryPt_eq, H.bp_cdf, S13X.mir_real, len_flip, ← H'.bp_cdf]
  congr 1
  rw [S27F6.cdf, S27F6.cdf, Measure.map_apply measurable_neg measurableSet_Iic]
  have e1 : (Neg.neg ⁻¹' Iic (-x) : Set ℝ) = Ici x := by ext y; simp
  have e2 : rootLen γ g (Ici x) = rootLen γ g (Ioi x) := by
    have : NullSingletonClass (rootLen γ g) := ⟨H.diffuse.1⟩
    exact measure_congr Ioi_ae_eq_Ici.symm
  have e3 : (rootLen γ g).real (Ioi x) = (rootLen γ g).real univ - (rootLen γ g).real (Iic x) := by rw [← compl_Iic, measureReal_compl measurableSet_Iic]
  have e4 : (rootLen γ g).real univ = l := by rw [measureReal_def, H.mass, ENNReal.toReal_ofReal H.pos.le]
  rw [e1, e2, ← measureReal_def, ← measureReal_def, e3, e4]

theorem fits_mirror {z z' : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (Hz : ∀ t, z' t = (z t).swap) {a b : ℝ≥0} {q : TDisk} (hq : S33P1.Nice γ q.1)
    (hlv : ∀ u v, IsStop (gapExc z a b) .right u v → v ∈ Ioo 0 (coord .right (z b) - coord .right (z a)))
    (H : Fits γ z' .left a b q.flip) : Fits γ z .right a b q := by
  have hz' : Continuous z' := by rw [show z' = fun t => (z t).swap from funext Hz]; fun_prop
  have hs : ∀ i t, coord i (z' t) = coord i.opp (z t) := fun i t => by rw [Hz]; exact S26J3.coord_swap i _
  have hmi : ∀ {u v}, q.flip.2 u = mirror v → q.2 u = v := fun {u v} h => by
    rw [S26J3.flip_snd] at h
    simpa [Lib.N1_1.mirror_mirror] using congrArg mirror h
  have hlen : rootLen γ q.1 univ = ENNReal.ofReal (coord .right (z b) - coord .right (z a)) := by
    have h1 := H.len
    rw [hs, hs, S26J3.flip_fst, len_flip, Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ] at h1
    exact h1
  refine ⟨fun i s t has hst htb he hm => ?_, hlen, fun u v hu => ?_⟩
  · have e : i.opp.opp = i := by cases i <;> rfl
    have h1 := H.links i.opp s t has hst htb (by rw [hs, hs, e]; exact he) fun w hw => by rw [hs, hs, e]; exact hm w hw
    exact hmi (h1.trans (S26J3.flip_snd q _))
  · have hv := hlv u v hu
    have hL := nice_loop hq (hv.1.trans hv.2) hlen
    obtain ⟨h1, h2, h3, h4⟩ := hu
    have hg : ∀ w, coord .left ((gapExc z' a b).1 w) = coord .right ((gapExc z a b).1 w) := fun w => by
      rw [S26TR14.gapExc_apply hz, S26TR14.gapExc_apply hz', S26TRH.coord_sub, S26TRH.coord_sub, hs, hs]; rfl
    have h5 := H.pos u v ⟨h1, h2, by rw [hg]; exact h3, fun w hw => by rw [hg]; exact h4 w hw⟩
    rw [hs, hs] at h5
    refine hmi (h5.trans ?_)
    show bdryPt γ q.flip.1 (_ - v) = mirror (bdryPt γ q.1 v)
    rw [S26J3.flip_fst]
    exact bdry_flip hL hv

end MoT.S26TR13
