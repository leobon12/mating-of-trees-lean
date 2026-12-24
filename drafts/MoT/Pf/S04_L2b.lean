import MoT.LevDrift
import MoT.SrfRad
import MoT.Pf.S01_E4
import MoT.Pf.S04_L2a

/-!
# 4.L2 at drift zero, Brownian motion killed at zero

The finite dimensional densities of Brownian motion from `x > 0` killed at zero, with the Markov property at the last time,
and the density of the first passage time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT MoT.Lev
open scoped NNReal ENNReal Real

namespace MoT.Pf.S04_L2

/-- Continuous paths on the half line. -/
abbrev Path := C(ℝ≥0, ℝ)

lemma meas_path {α : Type*} [MeasurableSpace α] {f : α → Path} (h : ∀ s, Measurable fun a => f a s) : Measurable f := by
  have hle : (inferInstance : MeasurableSpace Path) ≤
      MeasurableSpace.comap (fun f : Path => ⇑f) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  have hc : Measurable fun a => (⇑(f a) : ℝ≥0 → ℝ) := measurable_pi_iff.2 h
  intro s hs
  obtain ⟨t, ht, rfl⟩ := hle s hs
  exact hc ht

lemma meas_ev (t : ℝ≥0) : Measurable fun ω : Path => ω t := (continuous_eval_const t).measurable

lemma meas_ev2 : Measurable fun p : ℝ≥0 × Path => p.2 p.1 :=
  (by fun_prop : Continuous fun p : ℝ≥0 × Path => p.2 p.1).measurable

lemma ext_path {μ ν : Measure Path} (h : μ.map (fun f : Path => ⇑f) = ν.map (fun f : Path => ⇑f)) : μ = ν := by
  have hc : Measurable fun f : Path => ⇑f := measurable_pi_iff.mpr meas_ev
  ext s hs
  have hle : (inferInstance : MeasurableSpace Path) ≤
      MeasurableSpace.comap (fun f : Path => ⇑f) MeasurableSpace.pi := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
    exact le_rfl
  obtain ⟨t, ht, rfl⟩ := hle s hs
  rw [← Measure.map_apply hc ht, ← Measure.map_apply hc ht, h]

/-! ## Wiener measure -/

lemma pre : IsPreBrownianReal (fun t (ω : Path) => ω t) wiener := isWiener_wiener.toIsPreBrownianReal

lemma zero_ae : ∀ᵐ ω ∂wiener, ω (0 : ℝ≥0) = 0 := pre.eval_zero_ae_eq_zero

instance : IsProbabilityMeasure wiener := pre.isGaussianProcess.isProbabilityMeasure

/-- The path up to time `d`. -/
def stp (d : ℝ≥0) (ω : Path) : Path := ω.comp ⟨fun s => min s d, by fun_prop⟩

/-- The increments after time `d`. -/
def shf (d : ℝ≥0) (ω : Path) : Path := ⟨fun s => ω (d + s) - ω d, by fun_prop⟩

@[simp] lemma stp_apply (d s : ℝ≥0) (ω : Path) : stp d ω s = ω (min s d) := rfl

@[simp] lemma shf_apply (d s : ℝ≥0) (ω : Path) : shf d ω s = ω (d + s) - ω d := rfl

lemma meas_stp (d : ℝ≥0) : Measurable (stp d) := meas_path fun _ => meas_ev _

lemma meas_shf (d : ℝ≥0) : Measurable (shf d) := meas_path fun _ => (meas_ev _).sub (meas_ev _)

lemma shf_shf (d e : ℝ≥0) (ω : Path) : shf e (shf d ω) = shf (d + e) ω := by
  ext s; simp only [shf_apply, add_assoc]; ring

lemma map_shf (d : ℝ≥0) : wiener.map (shf d) = wiener := by
  refine ext_path ?_
  have hc : Measurable fun f : Path => ⇑f := measurable_pi_iff.mpr meas_ev
  rw [Measure.map_map hc (meas_shf d)]
  exact MoT.Pf.S01_E4.map_path_eq (pre.shift d) pre (fun s => (meas_ev _).sub (meas_ev _)) meas_ev

lemma indep_shf (d : ℝ≥0) : IndepFun (stp d) (shf d) wiener := by
  have h := pre.indepFun_shift d
  rw [IndepFun_iff_Indep] at h ⊢
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right h.symm ?_) ?_
  · set X : Path → (ℝ≥0 → ℝ) := fun ω t => ω (d + t) - ω d
    have : @Measurable _ _ (MeasurableSpace.comap X MeasurableSpace.pi) _ (shf d) := by
      letI : MeasurableSpace Path := MeasurableSpace.comap X MeasurableSpace.pi
      exact meas_path fun s => (measurable_pi_apply s).comp (comap_measurable X)
    exact this.comap_le
  · set X : Path → (Iic d → ℝ) := fun ω t => ω t
    have : @Measurable _ _ (MeasurableSpace.comap X MeasurableSpace.pi) _ (stp d) := by
      letI : MeasurableSpace Path := MeasurableSpace.comap X MeasurableSpace.pi
      exact meas_path fun s =>
        (measurable_pi_apply (⟨min s d, mem_Iic.2 (min_le_right s d)⟩ : Iic d)).comp (comap_measurable X)
    exact this.comap_le

/-- Markov property at a fixed time. -/
lemma markov (d : ℝ≥0) {F : Path × Path → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ ω, F (stp d ω, shf d ω) ∂wiener = ∫⁻ ω, ∫⁻ ω', F (stp d ω, ω') ∂wiener ∂wiener := by
  have h := (indepFun_iff_map_prod_eq_prod_map_map (meas_stp d).aemeasurable (meas_shf d).aemeasurable).1 (indep_shf d)
  rw [← lintegral_map hF ((meas_stp d).prodMk (meas_shf d)), h, map_shf, lintegral_prod _ hF.aemeasurable,
    lintegral_map hF.lintegral_prod_right' (meas_stp d)]

/-! ## Killing at zero -/

/-- The motion from `x` stays positive up to time `t`. -/
def alive (x : ℝ) (t : ℝ≥0) : Set Path := {ω | ∀ s ∈ Icc (0:ℝ≥0) t, 0 < x + ω s}

lemma meas_alive2 (t : ℝ≥0) : MeasurableSet {p : ℝ × Path | p.2 ∈ alive p.1 t} := by
  have : IsOpen {p : ℝ × Path | p.2 ∈ alive p.1 t} := by
    have hc : Continuous fun p : ℝ × Path => (ContinuousMap.const ℝ≥0 p.1) + p.2 :=
      (ContinuousMap.continuous_const'.comp continuous_fst).add continuous_snd
    exact (ContinuousMap.isOpen_setOf_mapsTo (isCompact_Icc (a := (0:ℝ≥0)) (b := t)) isOpen_Ioi).preimage hc
  exact this.measurableSet

lemma meas_alive (x : ℝ) (t : ℝ≥0) : MeasurableSet (alive x t) :=
  (meas_alive2 t).preimage (measurable_prodMk_left (x := x))

lemma alive_add (x : ℝ) (d e : ℝ≥0) (ω : Path) :
    ω ∈ alive x (d + e) ↔ ω ∈ alive x d ∧ shf d ω ∈ alive (x + ω d) e := by
  have key : ∀ s : ℝ≥0, x + ω d + shf d ω s = x + ω (d + s) := fun s => by simp only [shf_apply]; ring
  constructor
  · intro h
    refine ⟨fun s hs => h s ⟨zero_le, hs.2.trans (le_self_add)⟩, fun s hs => ?_⟩
    rw [key]
    exact h _ ⟨zero_le, by gcongr; exact hs.2⟩
  · rintro ⟨h1, h2⟩ s hs
    rcases le_total s d with hsd | hsd
    · exact h1 s ⟨zero_le, hsd⟩
    · have := h2 (s - d) ⟨zero_le, tsub_le_iff_left.2 hs.2⟩
      rwa [key, add_tsub_cancel_of_le hsd] at this

lemma alive_stp (x : ℝ) (d : ℝ≥0) (ω : Path) : stp d ω ∈ alive x d ↔ ω ∈ alive x d := by
  refine forall₂_congr fun s hs => ?_
  rw [stp_apply, min_eq_left hs.2]

lemma not_alive (x : ℝ) (t : ℝ≥0) (ω : Path) :
    ω ∉ alive x t ↔ x ≤ MoT.Pf.S01_E4.supTo (fun s => -ω s) t := by
  have hcont : Continuous fun s => -ω s := by fun_prop
  have hne : ((fun s => -ω s) '' Icc 0 t).Nonempty := ⟨_, 0, ⟨le_rfl, zero_le⟩, rfl⟩
  have hcp : IsCompact ((fun s => -ω s) '' Icc 0 t) := isCompact_Icc.image hcont
  unfold MoT.Pf.S01_E4.supTo
  constructor
  · intro h
    simp only [alive, mem_ofPred_eq, not_forall, not_lt] at h
    obtain ⟨s, hs, h⟩ := h
    exact le_trans (by linarith) (le_csSup hcp.bddAbove ⟨s, hs, rfl⟩)
  · intro h ha
    obtain ⟨s, hs, hs'⟩ := hcp.sSup_mem hne
    rw [← hs'] at h
    have := ha s hs
    linarith

lemma law_ev {t : ℝ≥0} (ht : t ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    wiener ((fun ω : Path => ω t) ⁻¹' S) = ∫⁻ y in S, ENNReal.ofReal (g t y) := by
  rw [← Measure.map_apply (meas_ev t) hS, (pre.hasLaw_eval t).map_eq, gaussianReal_apply _ ht]
  rfl

lemma law_neg_ev {t : ℝ≥0} (ht : t ≠ 0) {S : Set ℝ} (hS : MeasurableSet S) :
    wiener ((fun ω : Path => -ω t) ⁻¹' S) = ∫⁻ y in S, ENNReal.ofReal (g t y) := by
  have h := pre.neg.hasLaw_eval t
  have hm : Measurable fun ω : Path => -ω t := (meas_ev t).neg
  have h' : wiener.map (fun ω : Path => -ω t) = gaussianReal 0 t := h.map_eq
  rw [← Measure.map_apply hm hS, h', gaussianReal_apply _ ht]
  rfl

lemma reflect {x a : ℝ} (hx : 0 < x) (ha : 0 ≤ a) {t : ℝ≥0} (ht : t ≠ 0) :
    wiener ((fun ω : Path => x + ω t) ⁻¹' Ioi a ∩ (alive x t)ᶜ) = ∫⁻ y in Ioi (x + a), ENNReal.ofReal (g t y) := by
  have h := MoT.Pf.S01_E4.prob_reflect (b := fun t (ω : Path) => -ω t) (P := wiener) pre.neg
    (fun ω => by fun_prop) (fun s => (meas_ev s).neg) t hx (show x - a ≤ x by linarith)
  have e1 : (fun ω : Path => x + ω t) ⁻¹' Ioi a ∩ (alive x t)ᶜ
      = {ω : Path | x ≤ MoT.Pf.S01_E4.supTo (fun s => -ω s) t ∧ -ω t < x - a} := by
    ext ω
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, mem_compl_iff, mem_ofPred_eq, not_alive]
    rw [and_comm]
    refine and_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  have e2 : {ω : Path | 2 * x - (x - a) < -ω t} = (fun ω : Path => -ω t) ⁻¹' Ioi (x + a) := by
    ext ω
    simp only [mem_ofPred_eq, mem_preimage, mem_Ioi]
    rw [show 2 * x - (x - a) = x + a by ring]
  rw [e1, h, e2, law_neg_ev ht measurableSet_Ioi]

lemma lint_shift (f : ℝ → ℝ≥0∞) (c a : ℝ) : ∫⁻ y in Ioi a, f (y + c) = ∫⁻ z in Ioi (a + c), f z := by
  have h := (measurePreserving_add_right (volume : Measure ℝ) c).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight c).measurableEmbedding f (Ioi (a + c))
  rw [← h]
  have : (fun y => y + c) ⁻¹' Ioi (a + c) = Ioi a := by ext y; simp
  rw [this]

lemma lint_g_lt_top (t : ℝ≥0) (c : ℝ) (S : Set ℝ) : ∫⁻ y in S, ENNReal.ofReal (g t (y + c)) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (setLIntegral_le_lintegral _ _)
  rw [lintegral_add_right_eq_self (fun z => ENNReal.ofReal (g t z)) c]
  by_cases ht : t = 0
  · subst ht; simp [g, gaussianPDFReal_zero_var]
  · have := lintegral_gaussianPDFReal_eq_one 0 ht
    unfold g
    have e : (fun z => ENNReal.ofReal (gaussianPDFReal 0 t z)) = gaussianPDF 0 t := rfl
    change lintegral volume (gaussianPDF 0 t) ≠ ⊤
    rw [← e, this]; exact ENNReal.one_ne_top

/-- The density of Brownian motion killed at zero. -/
lemma one_step {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : t ≠ 0) {H : ℝ → ℝ≥0∞} (hH : Measurable H) :
    ∫⁻ ω, (alive x t).indicator (fun ω => H (x + ω t)) ω ∂wiener
      = ∫⁻ y in Ioi 0, ENNReal.ofReal (k t x y) * H y := by
  have hm : Measurable fun ω : Path => x + ω t := (meas_ev t).const_add x
  set μ : Measure ℝ := (wiener.restrict (alive x t)).map (fun ω : Path => x + ω t) with hμ
  set ν : Measure ℝ := (volume.restrict (Ioi (0:ℝ))).withDensity (fun y => ENNReal.ofReal (k t x y)) with hν
  have hkm : Measurable fun y => ENNReal.ofReal (k t x y) :=
    ENNReal.measurable_ofReal.comp (measurable_k.comp (f := fun y : ℝ => (t, x, y)) (by fun_prop))
  have hμa : ∀ a, μ (Ioi a) = wiener ((fun ω : Path => x + ω t) ⁻¹' Ioi a ∩ alive x t) := fun a => by
    rw [hμ, Measure.map_apply hm measurableSet_Ioi, Measure.restrict_apply (hm measurableSet_Ioi)]
  have hνa : ∀ a, ν (Ioi a) = ∫⁻ y in Ioi a ∩ Ioi 0, ENNReal.ofReal (k t x y) := fun a => by
    rw [hν, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi]
  have main : ∀ a, 0 ≤ a → μ (Ioi a) = ν (Ioi a) := by
    intro a ha
    have h1 : μ (Ioi a) + ∫⁻ y in Ioi a, ENNReal.ofReal (g t (y + x)) = ∫⁻ y in Ioi a, ENNReal.ofReal (g t (y + -x)) := by
      have hsplit := measure_inter_add_diff (μ := wiener) ((fun ω : Path => x + ω t) ⁻¹' Ioi a) (meas_alive x t)
      rw [Set.diff_eq, reflect hx ha ht, ← hμa] at hsplit
      rw [lint_shift (fun z => ENNReal.ofReal (g t z)), lint_shift (fun z => ENNReal.ofReal (g t z)), add_comm x a]
        at *
      rw [hsplit, ← sub_eq_add_neg]
      have e : (fun ω : Path => x + ω t) ⁻¹' Ioi a = (fun ω : Path => ω t) ⁻¹' Ioi (a - x) := by
        ext ω; simp only [mem_preimage, mem_Ioi]; constructor <;> intro h <;> linarith
      rw [e, law_ev ht measurableSet_Ioi]
    have h2 : ν (Ioi a) + ∫⁻ y in Ioi a, ENNReal.ofReal (g t (y + x)) = ∫⁻ y in Ioi a, ENNReal.ofReal (g t (y + -x)) := by
      have e : Ioi a ∩ Ioi (0:ℝ) = Ioi a := inter_eq_left.2 (Ioi_subset_Ioi ha)
      rw [hνa, e, ← lintegral_add_left hkm]
      refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hy0 : 0 < y := lt_of_le_of_lt ha hy
      rw [← ENNReal.ofReal_add (k_nonneg _ hx.le hy0.le) (g_nonneg _ _), k, sub_add_cancel, sub_eq_add_neg]
    exact (ENNReal.add_left_inj (lint_g_lt_top t x _)).1 (h1.trans h2.symm)
  have : IsFiniteMeasure μ := by rw [hμ]; infer_instance
  have huniv : μ univ = ν univ := by
    have e1 : μ univ = μ (Ioi 0) := by
      rw [hμa, hμ, Measure.map_apply hm MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
      congr 1
      ext ω
      exact ⟨fun h => ⟨h t ⟨zero_le, le_rfl⟩, h⟩, fun h => h.2⟩
    have e2 : ν univ = ν (Ioi 0) := by
      rw [hνa, inter_self, hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    rw [e1, e2, main 0 le_rfl]
  have : IsFiniteMeasure ν := ⟨huniv ▸ measure_lt_top μ univ⟩
  have hIoi : ∀ a, μ (Ioi a) = ν (Ioi a) := fun a => by
    rcases le_total 0 a with ha | ha
    · exact main a ha
    · have e1 : μ (Ioi a) = μ (Ioi 0) := by
        rw [hμa, hμa]
        congr 1
        ext ω
        simp only [mem_inter_iff, mem_preimage, mem_Ioi]
        refine and_congr_left fun h => ?_
        have h0 : 0 < x + ω t := h t ⟨zero_le, le_rfl⟩
        exact iff_of_true (lt_of_le_of_lt ha h0) h0
      have e2 : ν (Ioi a) = ν (Ioi 0) := by
        rw [hνa, hνa, inter_self, inter_eq_right.2 (Ioi_subset_Ioi ha)]
      rw [e1, e2, main 0 le_rfl]
  have hμν : μ = ν := by
    refine Measure.ext_of_Iic μ ν fun a => ?_
    rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
      measure_compl measurableSet_Ioi (measure_ne_top _ _), hIoi a, huniv]
  have h := lintegral_map (μ := wiener.restrict (alive x t)) hH hm
  rw [← hμ, hμν, hν, lintegral_withDensity_eq_lintegral_mul _ hkm hH] at h
  rw [lintegral_indicator (meas_alive x t), ← h]
  rfl

/-! ## Finite dimensional densities -/

/-- The iterated integral of the killed kernel along the time increments `d`, from `x`. -/
def K : (n : ℕ) → (Fin n → ℝ≥0) → ℝ → ((Fin n → ℝ) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, Φ => Φ Fin.elim0
  | n + 1, d, x, Φ => ∫⁻ y in Ioi 0, ENNReal.ofReal (k (d 0) x y) * K n (Fin.tail d) y (fun v => Φ (Fin.cons y v))

/-- The values of the motion from `x` at the times with increments `d`. -/
def val (n : ℕ) (d : Fin n → ℝ≥0) (x : ℝ) (ω : Path) : Fin n → ℝ := fun i => x + ω (∑ j ∈ Finset.Iic i, d j)

/-- The last value, `x` if there is none. -/
def vlast {n : ℕ} (x : ℝ) (v : Fin n → ℝ) : ℝ := (Fin.cons x v : Fin (n + 1) → ℝ) (Fin.last n)

lemma meas_cons (n : ℕ) : Measurable fun p : ℝ × (Fin n → ℝ) => (Fin.cons p.1 p.2 : Fin (n + 1) → ℝ) := by
  refine measurable_pi_iff.2 fun i => ?_
  induction i using Fin.cases with
  | zero => simpa using measurable_fst
  | succ i => simp only [Fin.cons_succ]; fun_prop

lemma vlast_cons {n : ℕ} (x y : ℝ) (v : Fin n → ℝ) : vlast x (Fin.cons y v : Fin (n + 1) → ℝ) = vlast y v := by
  simp only [vlast, ← Fin.succ_last, Fin.cons_succ]

lemma meas_vlast {n : ℕ} (x : ℝ) : Measurable fun v : Fin n → ℝ => vlast x v :=
  (measurable_pi_apply (Fin.last n)).comp ((meas_cons n).comp (f := fun v => (x, v)) (by fun_prop))

lemma meas_K {α : Type*} [MeasurableSpace α] : ∀ (n : ℕ) (d : Fin n → ℝ≥0) {Φ : α × (Fin n → ℝ) → ℝ≥0∞},
    Measurable Φ → Measurable fun p : α × ℝ => K n d p.2 (fun v => Φ (p.1, v)) := by
  intro n
  induction n generalizing α with
  | zero => intro d Φ hΦ; exact hΦ.comp (f := fun p : α × ℝ => (p.1, Fin.elim0)) (by fun_prop)
  | succ n ih =>
    intro d Φ hΦ
    simp only [K]
    refine Measurable.lintegral_prod_right' (ν := volume.restrict (Ioi (0:ℝ)))
      (f := fun q : (α × ℝ) × ℝ => ENNReal.ofReal (k (d 0) q.1.2 q.2)
        * K n (Fin.tail d) q.2 (fun v => Φ (q.1.1, Fin.cons q.2 v))) ?_
    refine Measurable.mul ?_ ?_
    · exact ENNReal.measurable_ofReal.comp
        (measurable_k.comp (f := fun q : (α × ℝ) × ℝ => (d 0, q.1.2, q.2)) (by fun_prop))
    · have hΨ : Measurable fun p : (α × ℝ) × (Fin n → ℝ) => Φ (p.1.1, Fin.cons p.1.2 p.2) :=
        hΦ.comp ((measurable_fst.comp measurable_fst).prodMk
          ((meas_cons n).comp (f := fun p : (α × ℝ) × (Fin n → ℝ) => (p.1.2, p.2)) (by fun_prop)))
      exact (ih (α := α × ℝ) (Fin.tail d) hΨ).comp (f := fun q : (α × ℝ) × ℝ => ((q.1.1, q.2), q.2)) (by fun_prop)

lemma meas_Kx {n : ℕ} (d : Fin n → ℝ≥0) {Φ : (Fin n → ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    Measurable fun x => K n d x Φ :=
  (meas_K n d (α := Unit) (Φ := fun p => Φ p.2) (hΦ.comp measurable_snd)).comp
    (f := fun x : ℝ => ((), x)) (by fun_prop)

lemma K_congr : ∀ (n : ℕ) (d : Fin n → ℝ≥0) {x : ℝ}, 0 < x → ∀ {Φ Ψ : (Fin n → ℝ) → ℝ≥0∞},
    (∀ v, (∀ i, 0 < v i) → 0 < vlast x v → Φ v = Ψ v) → K n d x Φ = K n d x Ψ := by
  intro n
  induction n with
  | zero => intro d x hx Φ Ψ h; exact h _ (fun i => i.elim0) (by simpa [vlast] using hx)
  | succ n ih =>
    intro d x _ Φ Ψ h
    simp only [K]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    rw [ih (Fin.tail d) hy (Ψ := fun v => Ψ (Fin.cons y v)) fun v hv hl => ?_]
    refine h _ (fun i => ?_) (by rwa [vlast_cons])
    induction i using Fin.cases with
    | zero => simpa using hy
    | succ i => simpa using hv i

lemma meas_val (n : ℕ) (d : Fin n → ℝ≥0) (x : ℝ) : Measurable (val n d x) :=
  measurable_pi_iff.2 fun _ => (meas_ev _).const_add x

lemma sum_Iic_succ {n : ℕ} (d : Fin (n + 1) → ℝ≥0) (i : Fin n) :
    ∑ j ∈ Finset.Iic i.succ, d j = d 0 + ∑ j ∈ Finset.Iic i, Fin.tail d j := by
  have e : Finset.Iic i.succ = insert 0 ((Finset.Iic i).map (Fin.succEmb n)) := by
    ext j
    induction j using Fin.cases with
    | zero => simp
    | succ j => simp [Fin.succ_ne_zero]
  rw [e, Finset.sum_insert (by simp [Fin.succ_ne_zero]), Finset.sum_map]
  rfl

lemma val_succ (n : ℕ) (d : Fin (n + 1) → ℝ≥0) (x : ℝ) (ω : Path) :
    val (n + 1) d x ω = Fin.cons (x + ω (d 0)) (val n (Fin.tail d) (x + ω (d 0)) (shf (d 0) ω)) := by
  funext i
  induction i using Fin.cases with
  | zero =>
    have : Finset.Iic (0 : Fin (n + 1)) = {0} := by
      ext j; simp
    simp [val, this]
  | succ i =>
    simp only [val, Fin.cons_succ, shf_apply, sum_Iic_succ]
    ring

/-- The law of the motion killed at zero at finitely many times, with the Markov property at the last one. -/
theorem killed_fdd : ∀ (n : ℕ) (d : Fin n → ℝ≥0), (∀ i, d i ≠ 0) → ∀ {x : ℝ}, 0 < x →
    ∀ {Φ : (Fin n → ℝ) × Path → ℝ≥0∞}, Measurable Φ →
    ∫⁻ ω, (alive x (∑ i, d i)).indicator (fun ω => Φ (val n d x ω, shf (∑ i, d i) ω)) ω ∂wiener
      = K n d x (fun v => ∫⁻ ω', Φ (v, ω') ∂wiener) := by
  intro n
  induction n with
  | zero =>
    intro d _ x hx Φ hΦ
    simp only [Finset.univ_eq_empty, Finset.sum_empty, K]
    refine lintegral_congr_ae (zero_ae.mono fun ω hω => ?_)
    have ha : ω ∈ alive x 0 := fun s hs => by
      rw [show s = 0 from le_antisymm hs.2 zero_le, hω, add_zero]; exact hx
    have e1 : shf 0 ω = ω := by ext s; simp [hω]
    have e2 : val 0 d x ω = Fin.elim0 := funext fun i => i.elim0
    simp only [indicator_of_mem ha, e1, e2]
  | succ n ih =>
    intro d hd x hx Φ hΦ
    set T' := ∑ i, Fin.tail d i with hT'
    have hsum : ∑ i, d i = d 0 + T' := Fin.sum_univ_succ d
    set Ψ : (Fin n → ℝ) × Path → ℝ → ℝ≥0∞ := fun p y => Φ (Fin.cons y p.1, p.2) with hΨ
    have hΨm : Measurable fun q : ℝ × ((Fin n → ℝ) × Path) => Ψ q.2 q.1 :=
      hΦ.comp (((meas_cons n).comp (f := fun q : ℝ × ((Fin n → ℝ) × Path) => (q.1, q.2.1)) (by fun_prop)).prodMk
        (measurable_snd.comp measurable_snd))
    -- the functional of the past and of the future at time `d 0`
    set F : Path × Path → ℝ≥0∞ := fun p => (alive x (d 0)).indicator (fun _ => (1:ℝ≥0∞)) p.1
      * (alive (x + p.1 (d 0)) T').indicator
          (fun w => Ψ (val n (Fin.tail d) (x + p.1 (d 0)) w, shf T' w) (x + p.1 (d 0))) p.2 with hF
    have hx' : Measurable fun p : Path × Path => x + p.1 (d 0) := ((meas_ev (d 0)).comp measurable_fst).const_add x
    have hFm : Measurable F := by
      refine Measurable.mul ?_ ?_
      · exact (measurable_const.indicator (meas_alive x (d 0))).comp measurable_fst
      · have hS : MeasurableSet {p : Path × Path | p.2 ∈ alive (x + p.1 (d 0)) T'} :=
          (meas_alive2 T').preimage (hx'.prodMk measurable_snd)
        have hv : Measurable fun p : Path × Path => val n (Fin.tail d) (x + p.1 (d 0)) p.2 :=
          measurable_pi_iff.2 fun i => hx'.add ((meas_ev _).comp measurable_snd)
        have hf : Measurable fun p : Path × Path =>
            Ψ (val n (Fin.tail d) (x + p.1 (d 0)) p.2, shf T' p.2) (x + p.1 (d 0)) :=
          hΨm.comp (hx'.prodMk (hv.prodMk ((meas_shf T').comp measurable_snd)))
        exact hf.indicator hS
    have e1 : ∀ ω, (alive x (∑ i, d i)).indicator (fun ω => Φ (val (n + 1) d x ω, shf (∑ i, d i) ω)) ω
        = F (stp (d 0) ω, shf (d 0) ω) := by
      intro ω
      have hs : stp (d 0) ω (d 0) = ω (d 0) := by rw [stp_apply, min_self]
      simp only [hF, hs, hsum]
      by_cases h1 : ω ∈ alive x (d 0)
      · rw [indicator_of_mem ((alive_stp x (d 0) ω).2 h1), one_mul]
        by_cases h2 : shf (d 0) ω ∈ alive (x + ω (d 0)) T'
        · rw [indicator_of_mem ((alive_add x (d 0) T' ω).2 ⟨h1, h2⟩), indicator_of_mem h2, val_succ, shf_shf]
        · rw [indicator_of_notMem (fun h => h2 ((alive_add x (d 0) T' ω).1 h).2), indicator_of_notMem h2]
      · rw [indicator_of_notMem (fun h => h1 ((alive_add x (d 0) T' ω).1 h).1),
          indicator_of_notMem (fun h => h1 ((alive_stp x (d 0) ω).1 h)), zero_mul]
    set H : ℝ → ℝ≥0∞ := fun y => K n (Fin.tail d) y (fun v => ∫⁻ ω', Φ (Fin.cons y v, ω') ∂wiener) with hH
    have hHm : Measurable H := by
      have h1 : Measurable fun p : ℝ × (Fin n → ℝ) => ∫⁻ ω', Φ (Fin.cons p.1 p.2, ω') ∂wiener := by
        refine Measurable.lintegral_prod_right' (ν := wiener)
          (f := fun q : (ℝ × (Fin n → ℝ)) × Path => Φ (Fin.cons q.1.1 q.1.2, q.2)) ?_
        exact hΦ.comp (((meas_cons n).comp measurable_fst).prodMk measurable_snd)
      exact (meas_K n (Fin.tail d) (α := ℝ) h1).comp (f := fun y : ℝ => (y, y)) (by fun_prop)
    have e2 : ∀ ω, ∫⁻ ω', F (stp (d 0) ω, ω') ∂wiener
        = (alive x (d 0)).indicator (fun ω => H (x + ω (d 0))) ω := by
      intro ω
      have hs : stp (d 0) ω (d 0) = ω (d 0) := by rw [stp_apply, min_self]
      simp only [hF, hs]
      by_cases h1 : ω ∈ alive x (d 0)
      · have hy : 0 < x + ω (d 0) := h1 (d 0) ⟨zero_le, le_rfl⟩
        rw [indicator_of_mem h1]
        simp only [indicator_of_mem ((alive_stp x (d 0) ω).2 h1), one_mul]
        have hΦ' : Measurable fun p : (Fin n → ℝ) × Path => Ψ p (x + ω (d 0)) :=
          hΨm.comp (f := fun p : (Fin n → ℝ) × Path => (x + ω (d 0), p)) (by fun_prop)
        exact ih (Fin.tail d) (fun i => hd _) hy hΦ'
      · rw [indicator_of_notMem h1]
        simp only [indicator_of_notMem (fun h => h1 ((alive_stp x (d 0) ω).1 h)), zero_mul, lintegral_zero]
    simp only [e1]
    rw [markov (d 0) hFm]
    simp only [e2]
    rw [one_step hx (hd 0) hHm]
    rfl

/-! ## The first passage time -/

lemma lint_u {x : ℝ} (hx : 0 < x) {t : ℝ≥0} (ht : t ≠ 0) :
    ∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal (u s.toNNReal x) = 2 * ∫⁻ y in Ioi x, ENNReal.ofReal (g t y) := by
  have htr : (0:ℝ) < t := by exact_mod_cast pos_iff_ne_zero.2 ht
  set φ : ℝ → ℝ := fun y => t * x ^ 2 / y ^ 2 with hφ
  have hd : ∀ y ∈ Ici x, HasDerivWithinAt φ (-(2 * t * x ^ 2 / y ^ 3)) (Ici x) y := by
    intro y hy
    have h0 : y ≠ 0 := (lt_of_lt_of_le hx hy).ne'
    have h1 : HasDerivAt φ ((0 * y ^ 2 - t * x ^ 2 * (2 * y ^ 1)) / (y ^ 2) ^ 2) y :=
      (hasDerivAt_const y ((t:ℝ) * x ^ 2)).div (hasDerivAt_pow 2 y) (pow_ne_zero 2 h0)
    refine (h1.congr_deriv ?_).hasDerivWithinAt
    field_simp; ring
  have hinj : InjOn φ (Ici x) := by
    intro a ha b hb hab
    have ha0 : 0 < a := lt_of_lt_of_le hx ha
    have hb0 : 0 < b := lt_of_lt_of_le hx hb
    simp only [hφ] at hab
    rw [div_eq_div_iff (pow_ne_zero 2 ha0.ne') (pow_ne_zero 2 hb0.ne')] at hab
    have h3 : b ^ 2 = a ^ 2 := mul_left_cancel₀ (mul_ne_zero htr.ne' (pow_ne_zero 2 hx.ne')) hab
    exact ((pow_left_inj₀ hb0.le ha0.le two_ne_zero).1 h3).symm
  have himg : φ '' Ici x = Ioc (0:ℝ) t := by
    refine Subset.antisymm ?_ fun s hs => ?_
    · rintro _ ⟨y, hy, rfl⟩
      have hy0 : 0 < y := lt_of_lt_of_le hx hy
      refine ⟨by simp only [hφ]; positivity, ?_⟩
      simp only [hφ]
      rw [div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hy 2) htr.le
    · have hq : 0 < (t:ℝ) / s := div_pos htr hs.1
      refine ⟨x * √(t / s), ?_, ?_⟩
      · have : 1 ≤ √(t / s) := by
          rw [Real.one_le_sqrt, one_le_div hs.1]; exact hs.2
        exact le_mul_of_one_le_right hx.le this
      · simp only [hφ, mul_pow, Real.sq_sqrt hq.le]
        have := hs.1.ne'
        field_simp
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ici hd hinj
    (fun s => ENNReal.ofReal (u s.toNNReal x))
  rw [himg] at h
  rw [h, ← lintegral_const_mul _ (by
    exact ENNReal.measurable_ofReal.comp (measurable_g.comp (f := fun y : ℝ => (t, y)) (by fun_prop))),
    setLIntegral_congr Ioi_ae_eq_Ici]
  refine setLIntegral_congr_fun measurableSet_Ici fun y hy => ?_
  have hy0 : 0 < y := lt_of_lt_of_le hx hy
  have hφ0 : 0 ≤ φ y := by simp only [hφ]; positivity
  have hD : 0 ≤ 2 * t * x ^ 2 / y ^ 3 := by positivity
  simp only [abs_neg, abs_of_nonneg hD]
  rw [← ENNReal.ofReal_mul hD, show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul zero_le_two]
  congr 1
  have e1 : (((φ y).toNNReal : ℝ≥0) : ℝ) = t * x ^ 2 / y ^ 2 := Real.coe_toNNReal _ hφ0
  rw [u, g_eq, g_eq, e1]
  have hs : √(2 * π * (t * x ^ 2 / y ^ 2)) = √(2 * π * t) * x / y := by
    rw [show 2 * π * (t * x ^ 2 / y ^ 2) = 2 * π * t * x ^ 2 / y ^ 2 by ring,
      Real.sqrt_div' _ (sq_nonneg y), Real.sqrt_sq hy0.le, Real.sqrt_mul' _ (sq_nonneg x), Real.sqrt_sq hx.le]
  have he : Real.exp (-x ^ 2 / (2 * (t * x ^ 2 / y ^ 2))) = Real.exp (-y ^ 2 / (2 * t)) := by
    congr 1
    have := hx.ne'; have := hy0.ne'; have := htr.ne'
    field_simp
  have hRp : 0 < √(2 * π * t) := Real.sqrt_pos.2 (by positivity)
  rw [hs, he]
  have := hx.ne'; have := hy0.ne'; have := htr.ne'; have := hRp.ne'
  field_simp

/-- The first passage time of zero from `x` has the density `u`. -/
theorem hit_mass {x : ℝ} (hx : 0 < x) (t : ℝ≥0) :
    wiener (alive x t)ᶜ = ∫⁻ s in Ioc (0:ℝ) t, ENNReal.ofReal (u s.toNNReal x) := by
  by_cases ht : t = 0
  · subst ht
    rw [NNReal.coe_zero, Ioc_self, Measure.restrict_empty, lintegral_zero_measure]
    refine measure_mono_null (fun ω hω (h0 : ω 0 = 0) => hω fun s hs => ?_) (ae_iff.1 zero_ae |> fun h => ?_)
    · rw [show s = 0 from le_antisymm hs.2 zero_le, h0, add_zero]; exact hx
    · exact h
  have hm : Measurable fun ω : Path => x + ω t := (meas_ev t).const_add x
  have hsplit := measure_inter_add_diff (μ := wiener) ((alive x t)ᶜ) (hm (measurableSet_Ioi (a := (0:ℝ))))
  have e1 : (alive x t)ᶜ ∩ (fun ω : Path => x + ω t) ⁻¹' Ioi 0 = (fun ω : Path => x + ω t) ⁻¹' Ioi 0 ∩ (alive x t)ᶜ :=
    inter_comm _ _
  have e2 : (alive x t)ᶜ \ (fun ω : Path => x + ω t) ⁻¹' Ioi 0 = (fun ω : Path => -ω t) ⁻¹' Ici x := by
    ext ω
    simp only [Set.mem_diff, mem_compl_iff, mem_preimage, mem_Ioi, mem_Ici, not_lt]
    constructor
    · intro h; linarith [h.2]
    · intro h
      refine ⟨fun ha => ?_, by linarith⟩
      have := ha t ⟨zero_le, le_rfl⟩; linarith
  rw [e1, e2, reflect hx le_rfl ht, add_zero, law_neg_ev ht measurableSet_Ici,
    setLIntegral_congr (Ioi_ae_eq_Ici (a := x)).symm] at hsplit
  rw [← hsplit, lint_u hx ht, two_mul]

end MoT.Pf.S04_L2
