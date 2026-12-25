import MoT.Num.N30_CutCounts
import MoT.ZipSweepDef

/-!
# Clocks of all windows

`Clk W γ CA x m`: the measure `m` is the limit of the normalized counts in all windows `(s, t]` with `s ∈ W`, has no atoms, is positive on windows and sits on the
times at which the tip is inside. `W` is the set of all times, or that of the positive times. The property is stable under `H ↦ H + φ` (`clk_add`) and under
the cut at a time (`clk_cut`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ CA : ℝ} {x : HField × Curve} {m : Measure ℝ≥0} {W : Set ℝ≥0}

/-- `m` is the clock of the pair for all windows `(s, t]` with `s ∈ W`. -/
structure Clk (W : Set ℝ≥0) (γ CA : ℝ) (x : HField × Curve) (m : Measure ℝ≥0) : Prop where
  fin : ∀ s ∈ W, ∀ t, m (Icc s t) < ⊤
  cnt : ∀ s ∈ W, ∀ t, ∀ ε : ℝ, 0 < ε → (dsel γ x s t ε).Finite
  lim : ∀ s ∈ W, ∀ t, s ≤ t → Tendsto (dcnt γ CA x s t) (𝓝[>] 0) (𝓝 (m (Ioc s t)).toReal)
  atom : ∀ t, m {t} = 0
  pos : ∀ s ∈ W, ∀ t, s < t → 0 < m (Ioc s t)
  once : m {t | ¬ Zip.OnceAt (Zip.capOf x.2) t} = 0

/-- The density after adding `φ`. -/
def dens (γ : ℝ) (c : Curve) (φ : ℂ → ℝ) (m : Measure ℝ≥0) : Measure ℝ≥0 :=
  m.withDensity fun t => ENNReal.ofReal (Real.exp (cN γ * φ (tip c t)))

theorem clk_add (hγ : Zip.Range γ) (hCA : 0 < CA) (G : Good γ x) (H : Clk W γ CA x m) (hW : ∀ s ∈ W, ∀ t, s ≤ t → t ∈ W) {D : Set ℂ}
    (hD : IGBlueprint.H ⊆ D) {φ : ℂ → ℝ} (hφ : ContinuousOn φ D) (htip : ∀ u ∈ W, tip x.2 u ∈ D) :
    Clk W γ CA (addF x φ) (dens γ x.2 φ m) := by
  have hc : ∀ s ∈ W, ∀ t, ContinuousOn (fun u => Real.exp (cN γ * φ (tip x.2 u))) (Icc s t) := fun s hs t =>
    (continuousOn_const.mul (hφ.comp (tip_cont G).continuousOn fun u hu => htip u (hW s hs u hu.1))).rexp
  have hac : dens γ x.2 φ m ≪ m := withDensity_absolutelyContinuous _ _
  have hI : ∀ s ∈ W, ∀ t, IntegrableOn (fun u => Real.exp (cN γ * φ (tip x.2 u))) (Icc s t) m := fun s hs t =>
    (hc s hs t).integrableOn_of_subset_isCompact isCompact_Icc measurableSet_Icc subset_rfl (H.fin s hs t).ne
  have hv : ∀ s ∈ W, ∀ t, ∀ S ⊆ Icc s t, MeasurableSet S → dens γ x.2 φ m S = ENNReal.ofReal (∫ u in S, Real.exp (cN γ * φ (tip x.2 u)) ∂m) :=
    fun s hs t S hS hm => by
      unfold dens
      rw [withDensity_apply _ hm, ← ofReal_integral_eq_lintegral_ofReal ((hI s hs t).mono_set hS) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  refine ⟨fun s hs t => ?_, fun s hs t ε hε => ?_, fun s hs t hst => ?_, fun t => hac (H.atom t), fun s hs t hst => ?_, hac H.once⟩
  · rw [hv s hs t _ subset_rfl measurableSet_Icc]; exact ENNReal.ofReal_lt_top
  · rcases le_total s t with h | h
    · exact (conv_add hγ hCA G hD hφ h (fun u hu => htip u (hW s hs u hu.1)) (H.fin s hs t).ne (H.cnt s hs t)
        fun u v h1 h2 h3 => H.lim u (hW s hs u h1) v h2).1 ε hε
    · refine Set.finite_empty.subset fun U hU => ?_
      exact absurd (hU.2.1.trans_le hU.2.2.1) (not_lt.2 h)
  · rw [hv s hs t _ Ioc_subset_Icc_self measurableSet_Ioc, ENNReal.toReal_ofReal (integral_nonneg fun _ => (Real.exp_pos _).le)]
    exact (conv_add hγ hCA G hD hφ hst (fun u hu => htip u (hW s hs u hu.1)) (H.fin s hs t).ne (H.cnt s hs t)
        fun u v h1 h2 h3 => H.lim u (hW s hs u h1) v h2).2
  · rw [hv s hs t _ Ioc_subset_Icc_self measurableSet_Ioc, ENNReal.ofReal_pos]
    refine (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) ((hI s hs t).mono_set Ioc_subset_Icc_self)).2 ?_
    have : Function.support (fun u => Real.exp (cN γ * φ (tip x.2 u))) = univ := by ext u; simp [Real.exp_ne_zero]
    rw [this, univ_inter]; exact H.pos s hs t hst

/-- Visits after the cut. -/
theorem once_tail {a : Stage} {c : Curve} (h : Zip.Drives a c) {s t : ℝ≥0} (ht : 0 < t) (H : Zip.OnceAt a (s + t)) : Zip.OnceAt (tail a s) t := by
  obtain ⟨h1, h2⟩ := H
  constructor
  · rcases (tail_eta_im h s t).lt_or_eq with h3 | h3
    · exact h3
    exfalso
    have h4 := gBar_real h s h3.symm
    rw [gBar_tail h] at h4
    have h5 : a.η (s + t) ∉ a.track s := by
      rintro ⟨r, hr, h6⟩
      have h7 := h2 r h6
      have h8 : r ≤ s := hr.2
      rw [h7] at h8
      exact absurd h8 (not_le.2 (lt_add_of_pos_right s ht))
    have h6 := closure_rest h (after_closure h (le_self_add : s ≤ s + t)) h1
    tauto
  · intro r hr
    have h3 := h2 (s + r) (by rw [← gBar_tail h, ← gBar_tail h, hr])
    exact add_left_cancel h3

/-- The clock after the time `s`, from zero. -/
def shiftM (m : Measure ℝ≥0) (s : ℝ≥0) : Measure ℝ≥0 := (m.restrict (Ioi s)).map fun t => t - s

theorem meas_sub (s : ℝ≥0) : Measurable fun t : ℝ≥0 => t - s := (continuous_id.sub continuous_const).measurable

theorem shiftM_apply (m : Measure ℝ≥0) (s : ℝ≥0) {S : Set ℝ≥0} (hS : MeasurableSet S) : shiftM m s S = m {t | s < t ∧ t - s ∈ S} := by
  unfold shiftM
  rw [Measure.map_apply (meas_sub s) hS, Measure.restrict_apply ((meas_sub s) hS)]
  congr 1; ext t; exact and_comm

theorem shiftM_Ioc (m : Measure ℝ≥0) (s u v : ℝ≥0) : shiftM m s (Ioc u v) = m (Ioc (s + u) (s + v)) := by
  rw [shiftM_apply m s measurableSet_Ioc]
  congr 1; ext t
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨by rw [add_comm]; exact lt_tsub_iff_right.1 h2, by rw [add_comm]; exact tsub_le_iff_right.1 h3⟩
  · rintro ⟨h1, h2⟩
    exact ⟨lt_of_le_of_lt le_self_add h1, lt_tsub_iff_right.2 (by rwa [add_comm]), tsub_le_iff_right.2 (by rwa [add_comm])⟩

theorem clk_cut (hγ : Zip.Range γ) (G : Good γ x) (H : Clk (Ioi 0) γ CA x m) {s : ℝ≥0} (hs : 0 < s) :
    Clk univ γ CA (Zip.cutAt γ x s) (shiftM m s) := by
  have hp : ∀ u, s + u ∈ Ioi (0 : ℝ≥0) := fun u => lt_of_lt_of_le hs le_self_add
  have ha : ∀ t, shiftM m s {t} = 0 := fun t => by
    rw [shiftM_apply m s (measurableSet_singleton t)]
    refine measure_mono_null (fun r hr => ?_) (H.atom (s + t))
    show r = s + t
    rw [← (show r - s = t from hr.2), add_tsub_cancel_of_le hr.1.le]
  refine ⟨fun u _ v => ?_, fun u _ v ε hε => (dfin_cut hγ G s u v ε).2 (H.cnt _ (hp u) _ ε hε), fun u _ v huv => ?_, ha, fun u _ v huv => ?_, ?_⟩
  · rw [shiftM_apply m s measurableSet_Icc]
    refine (measure_mono fun t ht => ?_).trans_lt (H.fin s hs (s + v))
    exact ⟨ht.1.le, by rw [add_comm]; exact tsub_le_iff_right.1 ht.2.2⟩
  · rw [dcnt_cut hγ G, shiftM_Ioc]; exact H.lim _ (hp u) _ (add_le_add_right huv s)
  · rw [shiftM_Ioc]; exact H.pos _ (hp u) _ (add_lt_add_right huv s)
  · obtain ⟨N, h1, h2, h3⟩ := exists_measurable_superset_of_null H.once
    have h4 : shiftM m s ((fun t => s + t) ⁻¹' N ∪ {0}) = 0 := by
      refine measure_union_null ?_ (ha 0)
      rw [shiftM_apply m s ((show Measurable fun t : ℝ≥0 => s + t from measurable_const.add measurable_id) h2)]
      refine measure_mono_null (fun t ht => ?_) h3
      have := ht.2
      rwa [mem_preimage, add_tsub_cancel_of_le ht.1.le] at this
    refine measure_mono_null (fun t ht => ?_) h4
    by_contra h5
    rw [mem_union, not_or] at h5
    have h6 : Zip.OnceAt (Zip.capOf x.2) (s + t) := by by_contra h7; exact h5.1 (h1 h7)
    have h7 := once_tail G.drv (pos_iff_ne_zero.2 h5.2) h6
    refine ht ?_
    unfold Zip.OnceAt at h7 ⊢
    rw [cut_eta G.chd]; exact h7

/-- The clock of `θ_s x`. -/
theorem clk_theta (hγ : Zip.Range γ) (hCA : 0 < CA) (G : Good γ x) (H : Clk (Ioi 0) γ CA x m) (ρ : ℂ → ℝ) {s : ℝ≥0} (hs : 0 < s) :
    Clk univ γ CA (theta γ ρ s x) (dens γ (Zip.cutAt γ x s).2 (fun _ => -capC γ ρ x s) (shiftM m s)) := by
  rw [theta_eq]
  exact clk_add hγ hCA (good_cut hγ G s) (clk_cut hγ G H hs) (fun _ _ _ _ => mem_univ _) (subset_univ _) continuousOn_const fun _ _ => mem_univ _

end MoT.N30
