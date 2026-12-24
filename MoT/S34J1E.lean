import MoT.S34J1DDef
import MoT.Pf.S27_L1g

/-!
# Pieces 34.J1 and 35.S3b, part E: constant fields, and a.e. properties of the wedge and of the forest

`A` is an invariant Borel set of fields which carries the disk laws. Then almost surely all beads of the exterior wedge, in every embedding, and all
disks of the forest are in `A` (for the forest up to the junk value `default`, which is a constant field and has length zero: `rootLen_const`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Anc MoT.For MoT.Zip

variable {γ : ℝ}

/-! ## Constant fields -/

theorem int_asTest (s x : ℝ) : ∫ z, (asTest hWin (atScale edgeBump (x : ℂ) s)) z = 1 := by
  have h1 : ∀ z, (asTest hWin (atScale edgeBump (x : ℂ) s)) z = atScale edgeBump (x : ℂ) s z := S10.edT_coe s x
  simp only [h1]
  have := S03A1A.integral_atScale edgeBump x s fun _ => 1
  simpa [S10.edgeBump_integral] using this

theorem rootLen_const (hγ : 0 < γ) (c : ℝ) : rootLen γ (IGBlueprint.shift 0 c) = 0 := by
  set E := γ ^ 2 / 4 with hE
  have hE0 : 0 < E := by positivity
  set L := logEnergy (evenPart edgeBump) with hL
  set C := Real.exp (-E * L) * Real.exp (γ / 2 * c) with hC
  have h1 : ∀ s x, lenDens γ (IGBlueprint.shift 0 c) s x = C * Real.exp (-E * s) := fun s x => by
    unfold lenDens
    rw [S03F1.shift_eval, int_asTest, mul_add, Real.exp_add, hC]
    show _ * Real.exp (γ / 2 * (0 + c * 1)) = _
    rw [zero_add, mul_one]; ring
  set a : ℕ → ℝ := fun n => (n : ℝ)⁻¹ * ∫ s in (n : ℝ)..(2 * n : ℝ), C * Real.exp (-E * s) with ha
  have h2 : ∀ n, lenApp γ (IGBlueprint.shift 0 c) n = ENNReal.ofReal (a n) • volume := fun n => by
    unfold lenApp
    simp only [h1]
    exact withDensity_const _
  have hC0 : 0 < C := by positivity
  have h3 : ∀ n : ℕ, 0 < n → |a n| ≤ C * Real.exp (-E * n) := fun n hn => by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have h4 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (n : ℝ)) (b := 2 * n) (f := fun s => C * Real.exp (-E * s))
      (C := C * Real.exp (-E * n)) fun s hs => by
        rw [uIoc_of_le (by linarith)] at hs
        rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith [hs.1])) hC0.le
    rw [show |2 * (n : ℝ) - n| = n by rw [two_mul, add_sub_cancel_right, abs_of_pos hn']] at h4
    rw [ha]
    simp only [abs_mul, abs_inv, abs_of_pos hn']
    rw [inv_mul_le_iff₀ hn', mul_comm (n : ℝ)]
    exact h4
  have h5 : Tendsto (fun j : ℕ => a (2 ^ j)) atTop (𝓝 0) := by
    have t1 : Tendsto (fun j : ℕ => C * Real.exp (-E * ((2 ^ j : ℕ) : ℝ))) atTop (𝓝 (C * 0)) := by
      refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      refine Tendsto.const_mul_atTop_of_neg (by linarith) (tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two))
    rw [mul_zero] at t1
    exact squeeze_zero_norm (fun j => h3 _ (by positivity)) t1
  have H : QuantumZipper.IsVagueLimitOnR univ (lenSeq γ (IGBlueprint.shift 0 c)) 0 := by
    refine ⟨by simp, fun K _ _ => by simp, fun f _ _ _ => ?_⟩
    have e : ∀ j, ∫ t, f t ∂lenSeq γ (IGBlueprint.shift 0 c) j = (ENNReal.ofReal (a (2 ^ j))).toReal * ∫ t, f t := fun j => by
      unfold lenSeq
      rw [h2, integral_smul_measure, smul_eq_mul]
    simp only [e, integral_zero_measure]
    have t1 : Tendsto (fun j : ℕ => (ENNReal.ofReal (a (2 ^ j))).toReal) atTop (𝓝 0) := by
      simp only [ENNReal.toReal_ofReal']
      simpa using h5.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using t1.mul_const (∫ t, f t)
  unfold rootLen qLenOn
  have he : ∃ ν, QuantumZipper.IsVagueLimitOnR univ (lenSeq γ (IGBlueprint.shift 0 c)) ν := ⟨0, H⟩
  rw [dite_eq_left he]
  exact QuantumZipper.LocalRule.isVagueLimitOnR_unique isOpen_univ he.choose_spec H

/-- The constant fields. -/
def consts : Set HField := range fun c : ℝ => IGBlueprint.shift 0 c

theorem measurableSet_consts : MeasurableSet consts := by
  have h1 : Measurable fun c : ℝ => IGBlueprint.shift (0 : HField) c := S04C3.meas_shift measurable_const measurable_id
  refine (h1.measurableEmbedding fun c c' h => ?_).measurableSet_range
  have := congrArg (fun g : HField => g (asTest hWin (atScale edgeBump ((0 : ℝ) : ℂ) 0))) h
  simp only [S03F1.shift_eval, int_asTest] at this
  linarith

theorem chg_aff_zero {a : ℝ} (b : ℝ) (ha : 0 < a) : chg γ hWin (affChart a b) (0 : HField) = IGBlueprint.shift 0 (Q γ * Real.log a) := by
  have hC := conf_aff b ha
  obtain ⟨P, h1, h2, -, h4⟩ := Lib.N4_6FieldCompose.pullAdd_rule (U := hWin) (V := hWin) hC.diff hC.inj hC.maps (hC.corr_cont γ)
  refine S03S2.fext fun φ => ?_
  rw [S03F1.shift_eval]
  unfold chg
  rw [h2]
  have : (fun z => corr γ (affChart a b) z * φ z) = fun z => (Q γ * Real.log a) * φ z := by
    funext z
    rw [corr, S33P1.aff_deriv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  rw [this, integral_const_mul]
  rfl

theorem consts_aff {a : ℝ} (b : ℝ) (ha : 0 < a) {g : HField} (hg : g ∈ consts) : chg γ hWin (affChart a b) g ∈ consts := by
  obtain ⟨c, rfl⟩ := hg
  refine ⟨Q γ * Real.log a + c, ?_⟩
  show IGBlueprint.shift 0 (Q γ * Real.log a + c) = chg γ hWin (affChart a b) (IGBlueprint.shift 0 c)
  rw [Anc8.chg_shift (conf_aff b ha), chg_aff_zero b ha, S04C3.shift_shift]

theorem Q_pos (hγ : 0 < γ) : 0 < Q γ := by unfold Q QuantumZipper.Qc; positivity

theorem mk_default (hγ : 0 < γ) {g : HField} : RDisk.mk γ g = default ↔ g ∈ consts := by
  let F : RDisk γ → Prop := Quot.lift (fun g => g ∈ consts) (by
    rintro g _ ⟨a, b, ha, rfl⟩
    refine propext ⟨consts_aff b ha, fun h => ?_⟩
    have := consts_aff (γ := γ) (-(b / a)) (inv_pos.2 ha) h
    rwa [chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', show a * -(b / a) + b = 0 by field_simp; ring, chg_aff_one] at this)
  have h0 : (0 : HField) ∈ consts := ⟨0, shift_zero' 0⟩
  constructor
  · intro h
    have h1 : F (RDisk.mk γ g) = F default := congrArg F h
    have h2 : F default := h0
    exact h1.mpr h2
  · rintro ⟨c, rfl⟩
    have h1 : SameRooted γ 0 (IGBlueprint.shift 0 c) := ⟨Real.exp (c / Q γ), 0, Real.exp_pos _, by
      rw [chg_aff_zero 0 (Real.exp_pos _), Real.log_exp, mul_div_cancel₀ _ (Q_pos hγ).ne']⟩
    exact (Quot.sound h1).symm

/-! ## The wedge -/

variable {A : Set HField}

/-- The set of beads given by a dilation invariant set of fields. -/
def beadSet (γ : ℝ) (A : Set HField) (hA : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) : Bead γ → Prop :=
  Quot.lift (fun p : Dec hWin 0 => p.1 ∈ A) (by
    rintro p _ ⟨a, ha, rfl⟩
    show (p.1 ∈ A) = (chg γ hWin (mulChart a) p.1 ∈ A)
    rw [chg_id_mul]; exact propext (hA a 0 ha p.1).symm)

/-- The set of rooted disks given by an invariant set of fields. -/
def diskSet (γ : ℝ) (A : Set HField) (hA : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) : RDisk γ → Prop :=
  Quot.lift (fun g => g ∈ A) (by
    rintro g _ ⟨a, b, ha, rfl⟩
    exact propext (hA a b ha g).symm)

theorem measurableSet_some {X : Type} [MeasurableSpace X] {B : Set X} (hB : MeasurableSet B) : MeasurableSet {o : Option X | ∀ x, o = some x → x ∈ B} := by
  have h1 : MeasurableSet ((some : X → Option X) '' Bᶜ) := MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hB.compl, rfl⟩)
  convert h1.compl using 1
  ext o
  simp only [mem_ofPred_eq, mem_compl_iff, mem_image, not_exists, not_and]
  constructor
  · rintro h x hx rfl; exact hx (h x rfl)
  · intro h x hx; by_contra hne; exact h x hne hx.symm

theorem wedge_ae (hγ : Range γ) (hAm : MeasurableSet A) (hA : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A)
    (hae : ∀ᵐ f ∂diskField γ 2, f ∈ A) :
    ∀ᵐ C ∂wedge γ (γ ^ 2 - 2), ∀ r, plainBeads γ r = C → ∀ i, (r i).isSome → fieldAt r i ∈ A := by
  have hγ' := Zrange hγ
  have hs : SigmaFinite (diskField γ 2) := SRO3.sigmaFinite_beadMeasure hγ' (drift_pos hγ')
  have h1 : ∀ᵐ r ∂thinRaw γ (γ ^ 2 - 2), ∀ i l f, r i = some (l, f) → 0 < l ∧ f ∈ A := by
    rw [thinRaw_eq_disk, sub_sub_cancel]
    exact S04J0.ae_mark _ hae
  -- the property of a chain
  let Qc : Chain (Bead γ) → Prop := Quotient.lift (fun s : RawChain (Bead γ) => ∀ i, ∀ q, s i = some q → beadSet γ A hA q.2) (by
    have key : ∀ s t : RawChain (Bead γ), SameChain s t → (∀ i, ∀ q, s i = some q → beadSet γ A hA q.2) → ∀ i, ∀ q, t i = some q → beadSet γ A hA q.2 := by
      rintro s t ⟨e, h1, -⟩ hs i q hq
      have ht : (t i).isSome := by rw [hq]; rfl
      set n := e.symm ⟨i, ht⟩ with hn
      have h2 := h1 n
      have h3 : e n = ⟨i, ht⟩ := by rw [hn, Equiv.apply_symm_apply]
      have h5 : t (e n : ℕ) = some q := by rw [h3]; exact hq
      have h4 : (t (e n)).get (e n).2 = q := Option.get_of_eq_some _ h5
      rw [h4] at h2
      rw [← h2]
      exact hs n _ (Option.some_get n.2).symm
    exact fun s t h => propext ⟨key s t h, key t s h.symm⟩)
  have hB : MeasurableSet {b : Bead γ | beadSet γ A hA b} := by
    have : MeasurableSet (Quot.mk _ ⁻¹' {b : Bead γ | beadSet γ A hA b} : Set (Dec hWin 0)) := measurable_fst hAm
    exact this
  have hQm : MeasurableSet {C : Chain (Bead γ) | Qc C} := by
    have : MeasurableSet (Chain.mk ⁻¹' {C : Chain (Bead γ) | Qc C}) := by
      have e : Chain.mk ⁻¹' {C : Chain (Bead γ) | Qc C} = ⋂ i, (fun s : RawChain (Bead γ) => s i) ⁻¹' {o | ∀ q, o = some q → q ∈ {q : ℝ × Bead γ | beadSet γ A hA q.2}} := by
        ext s; simp only [mem_iInter]; rfl
      rw [e]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_some (measurable_snd hB))
    exact this
  have hw : wedge γ (γ ^ 2 - 2) = (thinRaw γ (γ ^ 2 - 2)).map (plainBeads γ) := by
    unfold wedge rawWedge
    have := (sq_range hγ).2.2
    rw [ite_eq_right (by linarith : ¬ γ ^ 2 / 2 ≤ γ ^ 2 - 2)]
  have h2 : ∀ᵐ C ∂wedge γ (γ ^ 2 - 2), Qc C := by
    rw [hw, ae_map_iff (measurable_plainBeads γ).aemeasurable hQm]
    filter_upwards [h1] with r hr i q hq
    obtain ⟨⟨l, f⟩, h3, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact (hr i l f h3).2
  filter_upwards [h2] with C hC r hr i hi
  subst hr
  obtain ⟨⟨l, f⟩, hq⟩ := Option.isSome_iff_exists.1 hi
  have h3 : fieldAt r i = f := by simp [fieldAt, hq]
  rw [h3]
  exact hC i (l, Bead.of γ f) (by simp [RawChain.map, hq])

/-! ## The forest -/

theorem measurable_attachDisk (γ : ℝ) : Measurable (attachDisk γ) := by
  refine measurable_pi_iff.2 fun i => ?_
  let f : Option (ℝ × ℝ) × HField → Option (ℝ × ℝ × HField) := fun q => q.1.map fun j => (j.1, j.2, resize γ j.2 q.2)
  have hf : Measurable f := by
    intro B hB
    have hs : MeasurableEmbedding (some : ℝ × ℝ → Option (ℝ × ℝ)) :=
      ⟨Option.some_injective _, measurable_some, fun {B} hB => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)⟩
    have h0 : Measurable fun q : (ℝ × ℝ) × HField => resize γ q.1.2 q.2 :=
      (measurable_resize γ).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
    have h1 : MeasurableSet ((Prod.map some id : (ℝ × ℝ) × HField → _) ''
        ((fun q : (ℝ × ℝ) × HField => (some (q.1.1, q.1.2, resize γ q.1.2 q.2) : Option (ℝ × ℝ × HField))) ⁻¹' B)) :=
      (hs.prodMap MeasurableEmbedding.id).measurableSet_image.2
        ((measurable_some.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk h0))) hB)
    have h2 : MeasurableSet ({q : Option (ℝ × ℝ) × HField | q.1 ∉ range some ∧ none ∈ B}) := by
      by_cases hn : (none : Option (ℝ × ℝ × HField)) ∈ B
      · simp only [hn, and_true]; exact measurable_fst hs.measurableSet_range.compl
      · simp [hn]
    convert h1.union h2 using 1
    ext ⟨o, y⟩
    cases o <;> simp [f]
  have h3 : Measurable fun p : RawChain ℝ × (ℕ → HField) => (p.1 i, p.2 i) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact hf.comp h3

theorem forest_ae (hγ : Range γ) (e : Side) (hAm : MeasurableSet A)
    (hA : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A) (hS : ∀ c f, IGBlueprint.shift f c ∈ A ↔ f ∈ A)
    (hae : ∀ᵐ f ∂diskSeed γ, f ∈ A) :
    ∀ᵐ F ∂forestLaw γ e, ∀ v, diskSet γ A hA (F.disk v) ∨ F.disk v = default := by
  have hγ' := Zrange hγ
  have hP := MoT.GEN.isProb_diskSeed hγ'
  -- the raw entries
  have h1 : ∀ᵐ r ∂rawForest γ, ∀ i, ∀ q, r i = some q → q ∈ {q : ℝ × ℝ × HField | q.2.2 ∈ A} := by
    have hm : MeasurableSet {r : RawForest | ∀ i, ∀ q, r i = some q → q ∈ {q : ℝ × ℝ × HField | q.2.2 ∈ A}} := by
      have e : {r : RawForest | ∀ i, ∀ q, r i = some q → q ∈ {q : ℝ × ℝ × HField | q.2.2 ∈ A}} =
          ⋂ i, (fun s : RawForest => s i) ⁻¹' {o | ∀ q, o = some q → q ∈ {q : ℝ × ℝ × HField | q.2.2 ∈ A}} := by
        ext s; simp only [mem_iInter]; rfl
      rw [e]
      exact MeasurableSet.iInter fun i => measurable_pi_apply i (measurableSet_some ((measurable_snd.comp measurable_snd) hAm))
    unfold rawForest
    refine (ae_map_iff (measurable_attachDisk γ).aemeasurable hm).2 ?_
    have e : asProb (diskSeed γ) = diskSeed γ := ite_eq_left hP
    have h2 : ∀ᵐ g ∂Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ), ∀ n, g n ∈ A := by
      refine ae_all_iff.2 fun n => ?_
      have h3 := measurePreserving_eval_infinitePi (fun _ : ℕ => asProb (diskSeed γ)) n
      have h4 : ∀ᵐ f ∂asProb (diskSeed γ), f ∈ A := by rw [e]; exact hae
      exact h3.quasiMeasurePreserving.ae h4
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae h2] with p hp i q hq
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hq
    exact (hS _ _).2 (hp i)
  -- the property of a forest
  set B : Set (RDisk γ) := {d | diskSet γ A hA d ∨ d = default} with hB
  have hBm : MeasurableSet B := by
    have : MeasurableSet (Quot.mk _ ⁻¹' B : Set HField) := by
      have e : (Quot.mk _ ⁻¹' B : Set HField) = A ∪ consts := by
        ext g
        show (g ∈ A ∨ RDisk.mk γ g = default) ↔ _
        rw [mk_default hγ'.1]; rfl
      rw [e]; exact hAm.union measurableSet_consts
    exact this
  set M : Forest γ e → Measure (ℝ≥0 × RDisk γ) := fun F => Lev.markMeasure (Lev.jumps F.path) F.disk with hM
  have hMm : Measurable M := by
    have h : Measurable fun F : Forest γ e => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path) := comap_measurable _
    exact h.fst.snd
  have hR : MeasurableSet (univ ×ˢ Bᶜ : Set (ℝ≥0 × RDisk γ)) := MeasurableSet.univ.prod hBm.compl
  have hiff : ∀ F : Forest γ e, M F (univ ×ˢ Bᶜ) = 0 ↔ ∀ v, F.disk v ∈ B := fun F => by
    rw [hM]
    simp only [Lev.markMeasure]
    rw [Measure.sum_apply _ hR, ENNReal.tsum_eq_zero]
    constructor
    · intro h v
      by_cases hv : v ∈ Lev.jumps F.path
      · by_contra hne
        have h2 := h ⟨v, hv⟩
        rw [Measure.dirac_apply' _ hR, indicator_of_mem (show ((v, F.disk v) : ℝ≥0 × RDisk γ) ∈ univ ×ˢ Bᶜ from ⟨mem_univ _, hne⟩)] at h2
        exact one_ne_zero h2
      · exact Or.inr (F.off v hv)
    · intro h v
      rw [Measure.dirac_apply' _ hR]
      exact indicator_of_notMem (fun h2 => h2.2 (h v)) _
  have hm : MeasurableSet {F : Forest γ e | ∀ v, F.disk v ∈ B} := by
    have : {F : Forest γ e | ∀ v, F.disk v ∈ B} = {F | M F (univ ×ˢ Bᶜ) = 0} := by ext F; exact (hiff F).symm
    rw [this]
    exact ((Measure.measurable_coe hR).comp hMm) (measurableSet_singleton 0)
  unfold forestLaw
  refine (ae_map_iff (MoT.Pf.S27_L1.aemeasurable_toForest hγ) hm).2 ?_
  filter_upwards [h1] with r hr v
  show (toForest γ e r).disk v ∈ B
  unfold toForest
  by_cases H : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧ ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = v
  · simp only [dite_eq_left H]
    obtain ⟨n, hn⟩ := H.2.choose_spec.1
    exact Or.inl (hr n _ hn)
  · simp only [dite_eq_right H]
    exact Or.inr rfl

end MoT.S34J1
