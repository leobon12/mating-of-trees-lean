import MoT.S29N0E

/-!
# Piece 29.N0, part F: capacity time, chart and cut are Borel

A chord with a capacity time is determined by its driver, and the driver by the chord; the drivers of chords form a Borel set of a
Polish space. So the chords form a Borel set, and the driver is a Borel function on it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint InteractingSLE
open scoped NNReal ENNReal Classical

namespace MoT.S29N0

variable {a : Stage} {c : Curve}

theorem meas_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f g : α → β} (hf : Measurable f) (h : f = g) :
    Measurable g := h ▸ hf

/-- The chord driven by `w`. -/
def ofW (w : C(ℝ≥0, ℝ)) : Stage := ⟨⟨w, fun _ _ _ => 0, ⊤⟩, Lib.StageLaw.ctrace ⟨w, fun _ _ _ => 0, ⊤⟩⟩

theorem measurable_coe : Measurable fun w : C(ℝ≥0, ℝ) => (w : ℝ≥0 → ℝ) :=
  measurable_pi_iff.2 fun t => (continuous_eval_const t).measurable

theorem measurable_ofW_drive : Measurable fun w : C(ℝ≥0, ℝ) => (ofW w).toDrive := by
  have h1 : Measurable fun w : C(ℝ≥0, ℝ) => decide (Continuous (ofW w).W ∧ ∀ s i, Continuous ((ofW w).V s i)) := by
    have h2 : (fun w : C(ℝ≥0, ℝ) => decide (Continuous (ofW w).W ∧ ∀ s i, Continuous ((ofW w).V s i))) = fun _ => true := by
      funext w
      exact decide_eq_true ⟨w.continuous, fun _ _ => continuous_const⟩
    rw [h2]; exact measurable_const
  have hV : Measurable fun w : C(ℝ≥0, ℝ) => (ofW w).V := measurable_const
  have hl : Measurable fun w : C(ℝ≥0, ℝ) => (ofW w).life := measurable_const
  exact Lib.StageLaw.measurable_of_comap (measurable_coe.prodMk (hV.prodMk (hl.prodMk h1)))

theorem measurable_ofW_eta : Measurable fun w : C(ℝ≥0, ℝ) => (ofW w).η :=
  Lib.N2_3.measurable_ctrace_comp (d := fun w => (ofW w).toDrive) measurable_coe measurable_const

theorem measurable_ofW : Measurable ofW := by
  have h1 : Measurable fun w : C(ℝ≥0, ℝ) => decide (Continuous (ofW w).η) := by
    have h2 : (fun w : C(ℝ≥0, ℝ) => decide (Continuous (ofW w).η)) = fun _ => true := by
      funext w
      exact decide_eq_true (Lib.StageLaw.continuous_creg _)
    rw [h2]; exact measurable_const
  exact Lib.StageLaw.measurable_of_comap (measurable_ofW_drive.prodMk (measurable_ofW_eta.prodMk h1))

/-- A second generated stage with the same driver. -/
theorem drives_ctrace (h : Zip.Drives a c) (V : Side → ℕ → ℝ≥0 → ℝ) :
    Zip.Drives (⟨⟨a.W, V, ⊤⟩, Lib.StageLaw.ctrace ⟨a.W, V, ⊤⟩⟩ : Stage) c ∧ Lib.StageLaw.ctrace ⟨a.W, V, ⊤⟩ = a.η := by
  have h1 : Stage.generated ⟨⟨a.W, V, ⊤⟩, Lib.StageLaw.ctrace ⟨a.W, V, ⊤⟩⟩ :=
    Lib.StageLaw.generated_ctrace (η₀ := a.η) (gen_top h) h.cont h.zero fun _ =>
      (tendsto_norm_cocompact_atTop).comp ((tendsto_pole a.η).1 (h.gen.2.2.2 h.life))
  set b : Stage := ⟨⟨a.W, V, ⊤⟩, Lib.StageLaw.ctrace ⟨a.W, V, ⊤⟩⟩
  have h2 : Zip.Drives b b.path := ⟨h1, rfl, h.cont, h.zero, rfl⟩
  have h3 : b.η = a.η := by funext t; rw [eta_tip h2, eta_tip h]; rfl
  refine ⟨⟨h1, rfl, h.cont, h.zero, ?_⟩, h3⟩
  rw [← h.path]
  have h4 : b.endPoint = a.endPoint := by
    unfold Stage.endPoint; rw [ite_eq_left h.life]; exact ite_eq_left rfl
  unfold Stage.path Stage.fromTime
  rw [h3, h4]

theorem eta_ctrace (h : Zip.Drives a c) : a.η = Lib.StageLaw.ctrace a.toDrive := by
  rw [← (drives_ctrace h a.V).2]
  simp only [Lib.StageLaw.ctrace, h.life]

/-- The drivers of chords. -/
def Dr : Set C(ℝ≥0, ℝ) := ofW ⁻¹' Lib.N4_6Gen.Gen

theorem measurableSet_Dr : MeasurableSet Dr := measurable_ofW Lib.N4_6Gen.measurableSet_gen

/-- The chord of a driver. -/
def crv (w : C(ℝ≥0, ℝ)) : Curve := Curve.ofRaw (Lib.PathMeasurable.raw (ofW w))

theorem measurable_crv : Measurable crv := Lib.PathMeasurable.measurable_path'.comp measurable_ofW

theorem drives_crv {w : C(ℝ≥0, ℝ)} (hw : w ∈ Dr) : Zip.Drives (ofW w) (crv w) where
  gen := Lib.N4_6Gen.generated_of_mem hw
  life := rfl
  cont := w.continuous
  zero := hw.1.2.1
  path := Lib.PathMeasurable.path_eq_raw (Lib.PathMeasurable.good_of_generated (Lib.N4_6Gen.generated_of_mem hw))

/-- The driver of a chord as a point of the Polish space. -/
def drW (h : Zip.Drives a c) : C(ℝ≥0, ℝ) := ⟨a.W, h.cont⟩

theorem drW_mem (h : Zip.Drives a c) : drW h ∈ Dr ∧ crv (drW h) = c := by
  have h1 : Zip.Drives (ofW (drW h)) c := (drives_ctrace h fun _ _ _ => 0).1
  have h2 : ofW (drW h) ∈ Lib.N4_6Gen.Gen :=
    ⟨⟨⟨h.cont, fun _ _ => continuous_const, Lib.StageLaw.continuous_creg _⟩, h.zero,
      Lib.PathMeasurable.good_of_generated h1.gen⟩, h1.gen.1, rfl⟩
  exact ⟨h2, (drives_crv h2).path.symm.trans h1.path⟩

theorem inj_crv : InjOn crv Dr := fun w hw w' hw' he => by
  have h0 : Zip.Drives (ofW w') (crv w) := by rw [he]; exact drives_crv hw'
  have h1 : (ofW w).W = (ofW w').W := ((drives_crv hw).unique h0 0).2.1
  have h2 : (w : ℝ≥0 → ℝ) = w' := h1
  exact DFunLike.coe_injective h2

theorem chords_eq : Chords = crv '' Dr := by
  ext c
  constructor
  · rintro ⟨a, h⟩; exact ⟨_, drW_mem h⟩
  · rintro ⟨w, hw, rfl⟩; exact ⟨_, drives_crv hw⟩

theorem measurableSet_image {S : Set C(ℝ≥0, ℝ)} (hS : MeasurableSet S) (h : S ⊆ Dr) : MeasurableSet (crv '' S) :=
  hS.image_of_measurable_injOn measurable_crv (inj_crv.mono h)

theorem measurableSet_chords : MeasurableSet Chords := by
  rw [chords_eq]; exact measurableSet_image measurableSet_Dr Subset.rfl

theorem dc (c : Chords) : Zip.Drives (Zip.capOf c) c := Zip.capOf_spec c.2

/-- The driver as a function of the chord. -/
def code (c : Chords) : C(ℝ≥0, ℝ) := drW (dc c)

theorem measurable_code : Measurable code := by
  intro B hB
  have h1 : code ⁻¹' B = Subtype.val ⁻¹' (crv '' (Dr ∩ B)) := by
    ext c
    have h2 := drW_mem (dc c)
    constructor
    · intro hc; exact ⟨_, ⟨h2.1, hc⟩, h2.2⟩
    · rintro ⟨w, hw, he⟩
      have h3 : w = code c := inj_crv hw.1 h2.1 (he.trans h2.2.symm)
      rw [mem_preimage, ← h3]; exact hw.2
  rw [h1]
  exact measurable_subtype_coe (measurableSet_image (measurableSet_Dr.inter hB) inter_subset_left)

/-- The chord in capacity time, with a Borel choice of the irrelevant components. -/
def stg (c : Chords) : Stage := ofW (code c)

theorem measurable_stg : Measurable stg := measurable_ofW.comp measurable_code

theorem drives_stg (c : Chords) : Zip.Drives (stg c) c := by
  have h2 := drW_mem (dc c)
  have h3 := drives_crv h2.1
  rw [h2.2] at h3
  exact h3

theorem stg_eq (c : Chords) (t : ℝ≥0) : (Zip.capOf c).η = (stg c).η ∧ (Zip.capOf c).W = (stg c).W ∧
    (Zip.capOf c).liftedFuture t = (stg c).liftedFuture t := (dc c).unique (drives_stg c) t

/-! ## Joint measurability -/

theorem meas_eta : Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).η p.2 := by
  have h1 : Measurable (Function.uncurry fun (t : ℝ≥0) (c : Chords) => (stg c).η t) :=
    measurable_uncurry_of_continuous_of_measurable (fun c => eta_cont (drives_stg c))
      fun t => (Lib.PathMeasurable.measurable_eta_at t).comp measurable_stg
  refine meas_eq (h1.comp measurable_swap) ?_
  funext p
  show (stg p.1).η p.2 = _
  rw [(stg_eq p.1 0).1]

theorem meas_W : Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).W p.2 := by
  have h1 := Lib.N37_3Gm.measurable_W_rand (G := fun p : Chords × ℝ≥0 => stg p.1) (measurable_stg.comp measurable_fst)
    (fun p => (drives_stg p.1).cont) measurable_snd
  refine meas_eq h1 ?_
  funext p
  rw [(stg_eq p.1 0).2.1]

theorem stg_unzip (p : Chords × ℝ≥0) : (Zip.capOf p.1).unzip p.2 = (stg p.1).unzip p.2 := unzip_congr (stg_eq p.1 0).2.1 _

theorem meas_unzip {z : ℂ} (hz : z ∈ IGBlueprint.H) : Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).unzip p.2 z := by
  have h1 := Lib.N37_3Gm.measurable_unzip (G := fun p : Chords × ℝ≥0 => stg p.1) (measurable_stg.comp measurable_fst)
    (fun p => (drives_stg p.1).cont) (fun p => (drives_stg p.1).zero) measurable_snd hz
  refine meas_eq h1 ?_
  funext p
  rw [stg_unzip]; rfl

theorem meas_deriv {z : ℂ} (hz : z ∈ IGBlueprint.H) : Measurable fun p : Chords × ℝ≥0 => deriv ((Zip.capOf p.1).unzip p.2) z := by
  have h1 := Lib.N37_3Gm.measurable_deriv_unzip (G := fun p : Chords × ℝ≥0 => stg p.1) (measurable_stg.comp measurable_fst)
    (fun p => (drives_stg p.1).cont) (fun p => (drives_stg p.1).zero) measurable_snd hz
  refine meas_eq h1 ?_
  funext p
  rw [stg_unzip]; rfl

theorem meas_field (γ : ℝ) : Measurable fun p : HField × (Chords × ℝ≥0) => Zip.cutField γ p.1 (Zip.capOf p.2.1) p.2.2 :=
  Lib.N21_2Fin.measurable_pullAdd_chartFamily (U := hWin) (V := hWin)
    (fun p : Chords × ℝ≥0 => (Zip.capOf p.1).unzip p.2) (fun p => corr γ ((Zip.capOf p.1).unzip p.2))
    (fun p => (unzip_conf (dc p.1) p.2).diff) (fun p => (unzip_conf (dc p.1) p.2).inj) (fun p => (unzip_conf (dc p.1) p.2).maps)
    (fun _ hz => meas_unzip hz) (fun p => (unzip_conf (dc p.1) p.2).corr_cont γ)
    fun _ hz => ((Real.measurable_log.comp (meas_deriv hz).norm).const_mul _)

theorem meas_future : Measurable fun p : Chords × ℝ≥0 => (Zip.capOf p.1).liftedFuture p.2 := by
  refine meas_eq (Lib.N62_4.measurable_futureCode.comp ((measurable_stg.comp measurable_fst).prodMk measurable_snd)) ?_
  funext p
  have h1 := drives_tail (drives_stg p.1) p.2
  rw [(stg_eq p.1 p.2).2.2, ← h1.path]
  exact Lib.N62_4.futureCode_eq (drives_stg p.1).cont h1.gen rfl ENNReal.top_sub_coe.symm (eta_ctrace h1)

end MoT.S29N0
