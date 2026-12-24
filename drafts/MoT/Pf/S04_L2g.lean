import MoT.Pf.S04_L2f

/-!
# 4.L2 at drift zero, the joint law at fixed times

The values of the norm of a Brownian motion in space at fixed times before its last visit of a level and at fixed times
after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-- No visit of `b` after `s1`'s predecessor: a visit after `s1` and none after `s2`. -/
def lastIn (b : ℝ) (s1 s2 : ℝ≥0) : Set Path := hits b s1 \ hits b s2

lemma meas_lastIn (b : ℝ) (s1 s2 : ℝ≥0) : MeasurableSet (lastIn b s1 s2) := (meas_hits b s1).diff (meas_hits b s2)

/-- The values at the times `q + p j` of the motion from `0`. -/
def Qv {n : ℕ} (p : Fin n → ℝ≥0) (H : (Fin n → ℝ) → ℝ≥0∞) (q : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, H (fun j => ‖W ω (q + p j)‖) ∂W3

lemma meas_shifted (c : E3) (s : ℝ≥0) {n : ℕ} (p : Fin n → ℝ≥0) :
    Measurable fun ω : Om × Om => (fun j => ‖c + W ω.1 s + W ω.2 (p j)‖ : Fin n → ℝ) :=
  measurable_pi_iff.2 fun _ => ((measurable_const.add ((meas_W _).comp measurable_fst)).add
    ((meas_W _).comp measurable_snd)).norm

lemma W_split (s u : ℝ≥0) (c : E3) (ω : Om) : c + W ω (s + u) = c + W ω s + W (shf3 s ω) u := by
  rw [W_shf]; abel

/-- Markov property at time `s` for functions of the values at later times and the position at time `s`. -/
lemma markov_vals (c : E3) (s : ℝ≥0) {n : ℕ} (p : Fin n → ℝ≥0) {F : Om × Om → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (stp3 s ω, shf3 s ω) ∂W3 = ∫⁻ ω, ∫⁻ ω', F (stp3 s ω, ω') ∂W3 ∂W3 := markov3 s hF

lemma shifted {m : ℕ} (dp : Fin m → ℝ≥0) (hdp : ∀ i, dp i ≠ 0) (p : Fin m → ℝ≥0)
    (hp : ∀ i, ∑ j ∈ Finset.Iic i, dp j = p i) {q : ℝ≥0} (hq : q ≠ 0) (c : E3) {H : (Fin m → ℝ) → ℝ≥0∞}
    (hH : Measurable H) :
    ∫⁻ ω, H (fun j => ‖c + W ω (q + p j)‖) ∂W3
      = ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (rho q ‖c‖ w) * KR m dp w H := by
  set F : Om × Om → ℝ≥0∞ := fun ω => H (fun j => ‖c + W ω.1 q + W ω.2 (p j)‖) with hF
  have hFm : Measurable F := hH.comp (meas_shifted c q p)
  have e1 : ∀ ω, H (fun j => ‖c + W ω (q + p j)‖) = F (stp3 q ω, shf3 q ω) := fun ω => by
    simp only [hF, W_stp, W_split q]
  have hk : Measurable fun w : ℝ => KR m dp w H :=
    (meas_KR m dp (α := ℝ) (Φ := fun a => H a.2) (hH.comp measurable_snd)).comp (f := fun w : ℝ => (w, w)) (by fun_prop)
  have e2 : ∀ ω, ∫⁻ ω', F (stp3 q ω, ω') ∂W3 = KR m dp ‖c + W ω q‖ H := fun ω => by
    simp only [hF, W_stp]
    rw [← rad_fdd m dp hdp (c + W ω q) hH]
    refine lintegral_congr fun ω' => congrArg H (funext fun j => ?_)
    simp only [rval, hp]
  simp only [e1]
  rw [markov3 q hFm]
  simp only [e2]
  exact step3 hq c hk

lemma G_ae_ne {s : ℝ≥0} (hs : s ≠ 0) (c : E3) {b : ℝ} : ∀ᵐ ω ∂W3, ‖c + W ω s‖ ≠ b := by
  have hm : MeasurableSet {ω : Om | ‖c + W ω s‖ = b} :=
    measurableSet_eq_fun (measurable_const.add (meas_W _)).norm measurable_const
  rw [ae_iff]
  simp only [not_not]
  have hH : Measurable (({b} : Set ℝ).indicator (1 : ℝ → ℝ≥0∞)) :=
    measurable_one.indicator (measurableSet_singleton b)
  rw [← lintegral_indicator_one hm]
  have e : ∀ ω, ({ω : Om | ‖c + W ω s‖ = b}).indicator (1 : Om → ℝ≥0∞) ω
      = ({b} : Set ℝ).indicator 1 ‖c + W ω s‖ := fun ω => by
    simp only [indicator_apply, mem_ofPred_eq, mem_singleton_iff, Pi.one_apply]
  simp only [e]
  rw [step3 hs c hH]
  refine (setLIntegral_eq_zero_iff' measurableSet_Ioi ?_).2 ?_ |>.trans rfl
  · exact ((ENNReal.measurable_ofReal.comp (measurable_rho.comp (f := fun r : ℝ => (s, ‖c‖, r))
      (by fun_prop))).mul hH).aemeasurable
  · have : ∀ᵐ r : ℝ, r ∉ ({b} : Set ℝ) := measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton)
    filter_upwards [this] with r hr _
    rw [indicator_of_notMem hr, mul_zero]

/-- No visit after `s`, at times `t1 + p j` later. -/
lemma none_after {x b : ℝ} (hb : 0 < b) (hx : 0 < x) {a : E3} (ha : ‖a‖ = x) {s t1 : ℝ≥0} (hs : s ≠ 0)
    (hst : s < t1) {m : ℕ} (dp : Fin m → ℝ≥0) (hdp : ∀ i, dp i ≠ 0) (p : Fin m → ℝ≥0)
    (hp : ∀ i, ∑ j ∈ Finset.Iic i, dp j = p i) {H : (Fin m → ℝ) → ℝ≥0∞} (hH : Measurable H) (hH1 : ∀ v, H v ≤ 1) :
    ∫⁻ ω, (hits b s)ᶜ.indicator (fun y : Path => H (fun j => y (t1 + p j) - b)) (rpath a ω) ∂W3
      = ENNReal.ofReal x⁻¹ * ∫⁻ w in Ioi (0:ℝ), (ENNReal.ofReal w * KR m dp w H)
          * ∫⁻ y in Ioi b, ENNReal.ofReal (k s x y) * ENNReal.ofReal (k (t1 - s) (y - b) w) := by
  set T := t1 - s with hT
  have hT0 : T ≠ 0 := (tsub_pos_of_lt hst).ne'
  have hsT : s + T = t1 := add_tsub_cancel_of_le hst.le
  have hk : Measurable fun w : ℝ => KR m dp w H :=
    (meas_KR m dp (α := ℝ) (Φ := fun a => H a.2) (hH.comp measurable_snd)).comp (f := fun w : ℝ => (w, w)) (by fun_prop)
  have hHb : Measurable fun y : Path => H (fun j => y (T + p j) - b) :=
    hH.comp (measurable_pi_iff.2 fun j => (meas_ev _).sub_const b)
  set h : E3 → ℝ≥0∞ := fun a' => ∫⁻ ω', (hits b 0)ᶜ.indicator (fun y : Path => H (fun j => y (T + p j) - b))
    (rpath a' ω') ∂W3 with hh
  set ht : ℝ → ℝ≥0∞ := (Ioi b).indicator (fun y => ENNReal.ofReal y⁻¹
    * ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (k T (y - b) w) * (ENNReal.ofReal w * KR m dp w H)) with hht
  have hkm : Measurable fun q : ℝ × ℝ => ENNReal.ofReal (k T (q.1 - b) q.2) * (ENNReal.ofReal q.2 * KR m dp q.2 H) := by
    refine (ENNReal.measurable_ofReal.comp ?_).mul
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul (hk.comp measurable_snd))
    exact measurable_k.comp (f := fun q : ℝ × ℝ => (T, q.1 - b, q.2)) (by fun_prop)
  have htm : Measurable ht :=
    ((ENNReal.measurable_ofReal.comp measurable_inv).mul
      (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))) hkm)).indicator measurableSet_Ioi
  -- the value from a given start
  have hval : ∀ a' : E3, ‖a'‖ ≠ b → h a' = ht ‖a'‖ := by
    intro a' hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : h a' = 0 := by
        rw [hh]
        refine lintegral_eq_zero_of_ae_eq_zero ((never_below hb hlt).mono fun ω hω => ?_)
        exact indicator_of_notMem (notMem_compl_iff.2 hω) _
      rw [this, hht, indicator_of_notMem (show ‖a'‖ ∉ Ioi b from fun h => lt_asymm hlt h)]
    · have hy0 : 0 < ‖a'‖ - b := sub_pos.2 hgt
      have ha'0 : 0 < ‖a'‖ := hb.trans hgt
      have e := never_above hb hgt (fun j => T + p j) hH hH1
      simp only [hh]
      rw [e, shifted dp hdp p hp hT0 _ hH, show ‖ax (‖a'‖ - b)‖ = ‖a'‖ - b from axis_norm hy0.le,
        hht, indicator_of_mem (show ‖a'‖ ∈ Ioi b from hgt)]
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
      have hw0 : (0:ℝ) < w := hw
      have e2 : ENNReal.ofReal ((‖a'‖ - b) / ‖a'‖) * ENNReal.ofReal (rho T (‖a'‖ - b) w)
          = ENNReal.ofReal ‖a'‖⁻¹ * (ENNReal.ofReal (k T (‖a'‖ - b) w) * ENNReal.ofReal w) := by
        rw [← ENNReal.ofReal_mul (div_nonneg hy0.le ha'0.le), ← ENNReal.ofReal_mul (k_nonneg _ hy0.le hw0.le),
          ← ENNReal.ofReal_mul (inv_nonneg.2 ha'0.le), rho, if_neg hy0.ne']
        congr 1
        have := ha'0.ne'; have := hy0.ne'
        field_simp
      rw [← mul_assoc, e2]
      ring
  -- Markov property at time `s`
  set F : Om × Om → ℝ≥0∞ := fun ω => (hits b 0)ᶜ.indicator (fun y : Path => H (fun j => y (T + p j) - b))
    (rpath (a + W ω.1 s) ω.2) with hF
  have hr2 : Measurable fun ω : Om × Om => rpath (a + W ω.1 s) ω.2 :=
    meas_path fun _ => ((measurable_const.add ((meas_W _).comp measurable_fst)).add
      ((meas_W _).comp measurable_snd)).norm
  have hFm : Measurable F := (hHb.indicator (meas_hits b 0).compl).comp hr2
  have e1 : ∀ ω, (hits b s)ᶜ.indicator (fun y : Path => H (fun j => y (t1 + p j) - b)) (rpath a ω)
      = F (stp3 s ω, shf3 s ω) := by
    intro ω
    have hpath : ∀ u, rpath a ω (s + u) = rpath (a + W (stp3 s ω) s) (shf3 s ω) u := fun u => by
      simp only [rpath_apply, W_stp, W_split s]
    have hiff : rpath a ω ∈ hits b s ↔ rpath (a + W (stp3 s ω) s) (shf3 s ω) ∈ hits b 0 := by
      constructor
      · rintro ⟨u, hu, e⟩
        refine ⟨u - s, tsub_pos_of_lt hu, ?_⟩
        rwa [← hpath, add_tsub_cancel_of_le hu.le]
      · rintro ⟨u, hu, e⟩
        exact ⟨s + u, lt_add_of_pos_right s hu, by rwa [hpath]⟩
    have hv : (fun j => rpath a ω (t1 + p j) - b) = fun j => rpath (a + W (stp3 s ω) s) (shf3 s ω) (T + p j) - b :=
      funext fun j => by rw [← hpath, ← add_assoc, hsT]
    simp only [hF]
    by_cases hω : rpath a ω ∈ hits b s
    · rw [indicator_of_notMem (notMem_compl_iff.2 hω), indicator_of_notMem (notMem_compl_iff.2 (hiff.1 hω))]
    · rw [indicator_of_mem (mem_compl hω), indicator_of_mem (mem_compl (mt hiff.2 hω))]
      exact congrArg H hv
  have e2 : ∀ ω, ∫⁻ ω', F (stp3 s ω, ω') ∂W3 = h (a + W ω s) := fun ω => by
    simp only [hF, hh, W_stp]
  simp only [e1]
  rw [markov3 s hFm]
  simp only [e2]
  have e3 : ∫⁻ ω, h (a + W ω s) ∂W3 = ∫⁻ ω, ht ‖a + W ω s‖ ∂W3 :=
    lintegral_congr_ae ((G_ae_ne hs a).mono fun ω hω => hval _ hω)
  rw [e3, step3 hs a htm, ha]
  -- collect the kernels
  have e4 : ∀ y ∈ Ioi (0:ℝ), ENNReal.ofReal (rho s x y) * ht y = ENNReal.ofReal x⁻¹
      * (Ioi b).indicator (fun y => ENNReal.ofReal (k s x y)
          * ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (k T (y - b) w) * (ENNReal.ofReal w * KR m dp w H)) y := by
    intro y hy
    have hy0 : (0:ℝ) < y := hy
    by_cases hyb : y ∈ Ioi b
    · simp only [hht, indicator_of_mem hyb]
      have e : ENNReal.ofReal (rho s x y) * ENNReal.ofReal y⁻¹ = ENNReal.ofReal x⁻¹ * ENNReal.ofReal (k s x y) := by
        rw [← ENNReal.ofReal_mul (rho_nonneg _ hx.le hy0.le), ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le), rho,
          if_neg hx.ne']
        congr 1
        have := hx.ne'; have := hy0.ne'
        field_simp
      rw [← mul_assoc, e, mul_assoc]
    · simp only [hht, indicator_of_notMem hyb, mul_zero]
  have hmk : Measurable fun y : ℝ => ENNReal.ofReal (k s x y) :=
    ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (s, x, y)) (by fun_prop))
  rw [setLIntegral_congr_fun measurableSet_Ioi e4, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    setLIntegral_indicator measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hb.le)]
  congr 1
  have hsw : ∫⁻ y in Ioi b, ENNReal.ofReal (k s x y)
        * ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (k T (y - b) w) * (ENNReal.ofReal w * KR m dp w H)
      = ∫⁻ y in Ioi b, ∫⁻ w in Ioi (0:ℝ), ENNReal.ofReal (k s x y)
          * (ENNReal.ofReal (k T (y - b) w) * (ENNReal.ofReal w * KR m dp w H)) :=
    lintegral_congr fun y => (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  rw [hsw, lintegral_lintegral_swap (f := fun y w => ENNReal.ofReal (k s x y)
    * (ENNReal.ofReal (k T (y - b) w) * (ENNReal.ofReal w * KR m dp w H)))
    ((hmk.comp measurable_fst).mul hkm).aemeasurable]
  refine lintegral_congr fun w => ?_
  have hm2 : Measurable fun y : ℝ => ENNReal.ofReal (k s x y) * ENNReal.ofReal (k T (y - b) w) :=
    hmk.mul (ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (T, y - b, w)) (by fun_prop)))
  rw [← lintegral_const_mul _ hm2]
  exact lintegral_congr fun y => by ring

/-- The last visit in `(s1, s2]`, at times after it, from a point at positive distance. -/
lemma last_from {x b : ℝ} (hb : 0 < b) (hx : 0 < x) {a : E3} (ha : ‖a‖ = x) {s1 s2 t1 : ℝ≥0} (hs1 : s1 ≠ 0)
    (h12 : s1 ≤ s2) (h2t : s2 < t1) {m : ℕ} (dp : Fin m → ℝ≥0) (hdp : ∀ i, dp i ≠ 0) (p : Fin m → ℝ≥0)
    (hp : ∀ i, ∑ j ∈ Finset.Iic i, dp j = p i) {H : (Fin m → ℝ) → ℝ≥0∞} (hH : Measurable H) (hH1 : ∀ v, H v ≤ 1) :
    ∫⁻ ω, (lastIn b s1 s2).indicator (fun y : Path => H (fun j => y (t1 + p j) - b)) (rpath a ω) ∂W3
      = ∫⁻ r in Ioc (s1:ℝ) s2, ENNReal.ofReal (k r.toNNReal x b / (2 * x)) * Qv p H (t1 - r.toNNReal) := by
  have h1t : s1 < t1 := h12.trans_lt h2t
  have hs2 : s2 ≠ 0 := fun h => hs1 (le_antisymm (h ▸ h12) zero_le)
  have hk : Measurable fun w : ℝ => KR m dp w H :=
    (meas_KR m dp (α := ℝ) (Φ := fun a => H a.2) (hH.comp measurable_snd)).comp (f := fun w : ℝ => (w, w)) (by fun_prop)
  set V : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal w * KR m dp w H with hV
  have hVm : Measurable V := ENNReal.measurable_ofReal.mul hk
  set Fs : ℝ≥0 → ℝ → ℝ≥0∞ := fun s w =>
    ∫⁻ y in Ioi b, ENNReal.ofReal (k s x y) * ENNReal.ofReal (k (t1 - s) (y - b) w) with hFs
  set f : ℝ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (k q.1.toNNReal x b * u (t1 - q.1.toNNReal) q.2) with hf
  have hfm : Measurable f := by
    refine ENNReal.measurable_ofReal.comp (Measurable.mul ?_ ?_)
    · exact measurable_k.comp (f := fun q : ℝ × ℝ => (q.1.toNNReal, x, b)) (by fun_prop)
    · exact measurable_u.comp (f := fun q : ℝ × ℝ => (t1 - q.1.toNNReal, q.2))
        ((measurable_const.sub (measurable_real_toNNReal.comp measurable_fst)).prodMk measurable_snd)
  set Is : ℝ → ℝ≥0∞ := fun w => ∫⁻ r in Ioc (s1:ℝ) s2, f (r, w) with hIs
  have hIm : Measurable Is := Measurable.lintegral_prod_left' (μ := volume.restrict (Ioc (s1:ℝ) s2)) hfm
  have hFm : ∀ s, Measurable (Fs s) := fun s => by
    refine Measurable.lintegral_prod_left' (μ := volume.restrict (Ioi b))
      (f := fun q : ℝ × ℝ => ENNReal.ofReal (k s x q.1) * ENNReal.ofReal (k (t1 - s) (q.1 - b) q.2)) ?_
    refine (ENNReal.measurable_ofReal.comp ?_).mul (ENNReal.measurable_ofReal.comp ?_)
    · exact measurable_k.comp (f := fun q : ℝ × ℝ => (s, x, q.1)) (by fun_prop)
    · exact measurable_k.comp (f := fun q : ℝ × ℝ => (t1 - s, q.1 - b, q.2)) (by fun_prop)
  have hstep : ∀ w ∈ Ioi (0:ℝ), Fs s2 w = Fs s1 w + Is w := by
    intro w hw
    have hw0 : (0:ℝ) < w := hw
    have e1 := split_last (T := t1) hs1 h1t hx.le hb hw0
    have e2 := split_last (T := t1) hs2 h2t hx.le hb hw0
    have hsplit : ∫⁻ r in Ioo (s1:ℝ) t1, f (r, w) = Is w + ∫⁻ r in Ioo (s2:ℝ) t1, f (r, w) := by
      have h12' : (s1:ℝ) ≤ s2 := by exact_mod_cast h12
      have h2t' : (s2:ℝ) < t1 := by exact_mod_cast h2t
      rw [hIs, ← Ioc_union_Ioo_eq_Ioo h12' h2t', lintegral_union measurableSet_Ioo]
      exact Set.disjoint_left.2 fun r h1 h2 => not_lt.2 h1.2 h2.1
    have hfin : ∫⁻ r in Ioo (s2:ℝ) t1, f (r, w) ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (le_add_self.trans e2.le)
    have e : Fs s1 w + Is w + ∫⁻ r in Ioo (s2:ℝ) t1, f (r, w) = Fs s2 w + ∫⁻ r in Ioo (s2:ℝ) t1, f (r, w) := by
      rw [add_assoc, ← hsplit]
      exact e1.trans e2.symm
    exact ((ENNReal.add_left_inj hfin).1 e).symm
  -- the two probabilities of no visit
  set M : ℝ≥0 → ℝ≥0∞ := fun s => ∫⁻ ω, (hits b s)ᶜ.indicator (fun y : Path => H (fun j => y (t1 + p j) - b))
    (rpath a ω) ∂W3 with hM
  have hM1 : M s1 = ENNReal.ofReal x⁻¹ * ∫⁻ w in Ioi (0:ℝ), V w * Fs s1 w :=
    none_after hb hx ha hs1 h1t dp hdp p hp hH hH1
  have hM2 : M s2 = ENNReal.ofReal x⁻¹ * ∫⁻ w in Ioi (0:ℝ), V w * Fs s2 w :=
    none_after hb hx ha hs2 h2t dp hdp p hp hH hH1
  have hadd : M s2 = M s1 + ENNReal.ofReal x⁻¹ * ∫⁻ w in Ioi (0:ℝ), V w * Is w := by
    rw [hM1, hM2, ← mul_add, ← lintegral_add_left (f := fun w => V w * Fs s1 w) (hVm.mul (hFm s1))]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    rw [hstep w hw, mul_add]
  have hHb : Measurable fun y : Path => H (fun j => y (t1 + p j) - b) :=
    hH.comp (measurable_pi_iff.2 fun j => (meas_ev _).sub_const b)
  have hmono : hits b s2 ⊆ hits b s1 := fun y ⟨v, hv, e⟩ => ⟨v, h12.trans_lt hv, e⟩
  have hsum : M s2 = M s1 + ∫⁻ ω, (lastIn b s1 s2).indicator (fun y : Path => H (fun j => y (t1 + p j) - b))
      (rpath a ω) ∂W3 := by
    rw [hM, ← lintegral_add_left
      (f := fun ω => (hits b s1)ᶜ.indicator (fun y : Path => H (fun j => y (t1 + p j) - b)) (rpath a ω))
      ((hHb.indicator (meas_hits b s1).compl).comp (meas_rpath a))]
    refine lintegral_congr fun ω => ?_
    set y := rpath a ω
    by_cases h2 : y ∈ hits b s2
    · have h1 := hmono h2
      rw [indicator_of_notMem (notMem_compl_iff.2 h2), indicator_of_notMem (notMem_compl_iff.2 h1),
        indicator_of_notMem (show y ∉ lastIn b s1 s2 from fun h => h.2 h2), add_zero]
    · rw [indicator_of_mem (mem_compl h2)]
      by_cases h1 : y ∈ hits b s1
      · rw [indicator_of_notMem (notMem_compl_iff.2 h1),
          indicator_of_mem (show y ∈ lastIn b s1 s2 from ⟨h1, h2⟩), zero_add]
      · rw [indicator_of_mem (mem_compl h1), indicator_of_notMem (show y ∉ lastIn b s1 s2 from fun h => h1 h.1),
          add_zero]
  have hfinM : M s1 ≠ ∞ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc M s1 ≤ ∫⁻ _, 1 ∂W3 := lintegral_mono fun ω => (indicator_le_self (hits b s1)ᶜ
          (fun y : Path => H (fun j => y (t1 + p j) - b)) _).trans (hH1 _)
      _ = 1 := by simp
  rw [(ENNReal.add_right_inj hfinM).1 (hsum.symm.trans hadd)]
  -- exchange the two integrals
  have hsw : ∫⁻ w in Ioi (0:ℝ), V w * Is w = ∫⁻ r in Ioc (s1:ℝ) s2, ∫⁻ w in Ioi (0:ℝ), V w * f (r, w) := by
    have e : ∫⁻ w in Ioi (0:ℝ), V w * Is w = ∫⁻ w in Ioi (0:ℝ), ∫⁻ r in Ioc (s1:ℝ) s2, V w * f (r, w) :=
      lintegral_congr fun w => (lintegral_const_mul _ (hfm.comp measurable_prodMk_right)).symm
    rw [e]
    exact lintegral_lintegral_swap (f := fun w r => V w * f (r, w))
      ((hVm.comp measurable_fst).mul (hfm.comp measurable_swap)).aemeasurable
  have hVf : Measurable fun q : ℝ × ℝ => V q.2 * f q := (hVm.comp measurable_snd).mul hfm
  rw [hsw, ← lintegral_const_mul _ (Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ))) hVf)]
  refine setLIntegral_congr_fun measurableSet_Ioc fun r hr => ?_
  set q : ℝ≥0 := t1 - r.toNNReal with hq
  have hr0 : 0 ≤ r := le_of_lt (lt_of_le_of_lt s1.coe_nonneg hr.1)
  have hrt : r.toNNReal < t1 := lt_of_le_of_lt (Real.toNNReal_le_iff_le_coe.2 hr.2) h2t
  have hq0 : q ≠ 0 := (tsub_pos_of_lt hrt).ne'
  have hQ : Qv p H q = 2 * ∫⁻ w in Ioi (0:ℝ), V w * ENNReal.ofReal (u q w) := by
    have h := shifted dp hdp p hp hq0 (0 : E3) hH
    simp only [zero_add, norm_zero] at h
    unfold Qv
    rw [h, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    have hw0 : (0:ℝ) < w := hw
    have e : ENNReal.ofReal (rho q 0 w) = 2 * (ENNReal.ofReal w * ENNReal.ofReal (u q w)) := by
      rw [rho, if_pos rfl, ← ENNReal.ofReal_mul hw0.le,
        show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm, ← ENNReal.ofReal_mul zero_le_two]
      congr 1; ring
    simp only [hV, e]
    ring
  have hkk : ENNReal.ofReal (k r.toNNReal x b / (2 * x)) * 2
      = ENNReal.ofReal x⁻¹ * ENNReal.ofReal (k r.toNNReal x b) := by
    rw [show (2:ℝ≥0∞) = ENNReal.ofReal 2 from (ENNReal.ofReal_ofNat 2).symm,
      ← ENNReal.ofReal_mul (div_nonneg (k_nonneg _ hx.le hb.le) (by positivity)),
      ← ENNReal.ofReal_mul (inv_nonneg.2 hx.le)]
    congr 1
    have := hx.ne'
    field_simp
  have e : ∫⁻ w in Ioi (0:ℝ), V w * f (r, w)
      = ENNReal.ofReal (k r.toNNReal x b) * ∫⁻ w in Ioi (0:ℝ), V w * ENNReal.ofReal (u q w) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun w hw => ?_
    simp only [hf, ← hq]
    rw [ENNReal.ofReal_mul (k_nonneg _ hx.le hb.le)]
    ring
  show ENNReal.ofReal x⁻¹ * ∫⁻ w in Ioi (0:ℝ), V w * f (r, w)
    = ENNReal.ofReal (k r.toNNReal x b / (2 * x)) * Qv p H q
  rw [e, hQ, ← mul_assoc (ENNReal.ofReal (k r.toNNReal x b / (2 * x))), hkk, mul_assoc]

end MoT.Pf.S04_L2
