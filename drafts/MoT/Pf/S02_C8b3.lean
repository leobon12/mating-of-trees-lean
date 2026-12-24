import MoT.Sec02C8b
import MoT.Pf.S02_B7
import MoT.Pf.S02_C5
import MoT.Pf.S02_C8b2

/-!
# 2.C8b in the coordinates of the quadrant

`MoT.Sec2.gapMeasure`: the gap measure of the quadrant is mapped by the whitening map `whiten σ ρ`, the parts of 2.C8b
are applied to the image, and they are mapped back. The sides of the sector become the two axes.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology InteractingSLE MoT.Lev MoT.Sec2 MoT.Sec2C8b
open scoped NNReal ENNReal Real
open MoT.Pf.S02_B7 (CadPath toD gapMarkC)

namespace MoT.Pf.S02_C8b3

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}

/-! ## Poisson processes -/

lemma isPoisson_map {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {N : Ω → Measure S} {M : Measure S}
    (h : IsPoisson N M P) {f : S → T} (hf : Measurable f) : IsPoisson (fun ω => (N ω).map f) (M.map f) P := by
  refine ⟨fun A hA hfin => ?_, fun n A hA hfin hd => ?_⟩
  · rw [Measure.map_apply hf hA] at hfin ⊢
    simp only [Measure.map_apply hf hA]
    exact h.law _ (hf hA) hfin
  · have e : ∀ (μ : Measure S) i, μ.map f (A i) = μ (f ⁻¹' A i) := fun μ i => Measure.map_apply hf (hA i)
    simp only [e] at hfin ⊢
    exact h.indep n (fun i => f ⁻¹' A i) (fun i => hf (hA i)) hfin fun i j hij => (hd hij).preimage f

lemma isPoisson_congr {S : Type*} [MeasurableSpace S] {N N' : Ω → Measure S} {M : Measure S}
    (h : IsPoisson N M P) (e : ∀ᵐ ω ∂P, N ω = N' ω) : IsPoisson N' M P := by
  refine ⟨fun A hA hfin => (h.law A hA hfin).congr ?_, fun n A hA hfin hd => ?_⟩
  · filter_upwards [e] with ω hω
    rw [hω]
  · refine (iIndepFun_congr fun i => ?_).1 (h.indep n A hA hfin hd)
    filter_upwards [e] with ω hω
    rw [hω]

lemma poisson_inj {a b : ℝ≥0} (h : (poissonMeasure a).map (fun k : ℕ => (k : ℝ≥0∞)) =
    (poissonMeasure b).map fun k : ℕ => (k : ℝ≥0∞)) : a = b := by
  have hm : Measurable fun k : ℕ => (k : ℝ≥0∞) := measurable_from_top
  have e : (fun k : ℕ => (k : ℝ≥0∞)) ⁻¹' {0} = {0} := by
    ext k; simp
  have h0 := congrArg (fun μ : Measure ℝ≥0∞ => μ {0}) h
  simp only [Measure.map_apply hm (measurableSet_singleton _), e, poissonMeasure_singleton, pow_zero,
    Nat.factorial_zero, Nat.cast_one, mul_one, div_one] at h0
  rw [ENNReal.ofReal_eq_ofReal_iff (Real.exp_pos _).le (Real.exp_pos _).le, Real.exp_eq_exp, neg_inj] at h0
  exact_mod_cast h0

lemma intensity_apply {S : Type*} [MeasurableSpace S] {N : Ω → Measure S} {M M' : Measure S} [IsProbabilityMeasure P]
    (h : IsPoisson N M P) (h' : IsPoisson N M' P) {A : Set S} (hA : MeasurableSet A) (hM : M A ≠ ⊤) (hM' : M' A ≠ ⊤) :
    M A = M' A := by
  have l := (h.law A hA hM).map_eq
  rw [(h'.law A hA hM').map_eq] at l
  have := poisson_inj l.symm
  rw [← ENNReal.coe_toNNReal hM, ← ENNReal.coe_toNNReal hM', this]

/-- The intensity of the image of a Poisson process under `g` is the image of the intensity, when every measurable set is
a preimage under `g`. -/
lemma intensity_map {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {N : Ω → Measure S} {M : Measure S}
    {M' : Measure T} [IsProbabilityMeasure P] [SigmaFinite M] [SigmaFinite M'] {g : S → T} (hg : Measurable g)
    (hpre : ∀ C : Set S, MeasurableSet C → ∃ B, MeasurableSet B ∧ g ⁻¹' B = C)
    (h : IsPoisson N M P) (h' : IsPoisson (fun ω => (N ω).map g) M' P) {B : Set T} (hB : MeasurableSet B) :
    M (g ⁻¹' B) = M' B := by
  have h2 := isPoisson_map h hg
  choose A hA hAS using fun k => hpre (spanningSets M k) (measurableSet_spanningSets M k)
  set U : ℕ → Set T := fun k => spanningSets M' k ∩ Set.accumulate A k with hU
  have hUm : ∀ k, MeasurableSet (U k) := fun k =>
    (measurableSet_spanningSets M' k).inter (MeasurableSet.biUnion (to_countable _) fun j _ => hA j)
  have hUmono : Monotone U := fun i j hij =>
    inter_subset_inter (monotone_spanningSets M' hij) (Set.monotone_accumulate hij)
  have hUpre : ∀ k, g ⁻¹' U k ⊆ spanningSets M k := by
    intro k ω hω
    obtain ⟨j, hj, hjω⟩ := Set.mem_accumulate.1 hω.2
    have : ω ∈ g ⁻¹' A j := hjω
    rw [hAS j] at this
    exact monotone_spanningSets M hj this
  have hUU : (⋃ k, U k) = ⋃ k, A k := by
    ext y
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k, hk⟩
      obtain ⟨j, -, hj⟩ := Set.mem_accumulate.1 hk.2
      exact ⟨j, hj⟩
    · rintro ⟨j, hj⟩
      have : y ∈ ⋃ k, spanningSets M' k := by rw [iUnion_spanningSets]; trivial
      obtain ⟨i, hi⟩ := mem_iUnion.1 this
      exact ⟨max i j, monotone_spanningSets M' (le_max_left _ _) hi, Set.mem_accumulate.2 ⟨j, le_max_right _ _, hj⟩⟩
  have hpreU : (⋃ k, g ⁻¹' U k) = univ := by
    rw [← preimage_iUnion, hUU, preimage_iUnion]
    simp only [hAS, iUnion_spanningSets]
  -- sets of finite intensity on both sides
  have key : ∀ (C : Set T) (k : ℕ), MeasurableSet C → M' (C ∩ spanningSets M' k) ≠ ⊤ → ∀ D ⊆ C ∩ spanningSets M' k,
      MeasurableSet D → M (g ⁻¹' D) ≠ ⊤ → M (g ⁻¹' D) = M' D := by
    intro C k hC hfin D hD hDm hM
    rw [← Measure.map_apply hg hDm]
    exact intensity_apply h2 h' hDm (by rwa [Measure.map_apply hg hDm]) (ne_top_of_le_ne_top hfin (measure_mono hD))
  have hfinM' : ∀ (C : Set T) (k : ℕ), M' (C ∩ spanningSets M' k) ≠ ⊤ := fun C k =>
    ne_top_of_le_ne_top (measure_spanningSets_lt_top M' k).ne (measure_mono inter_subset_right)
  have hfinM : ∀ (C : Set T) (k : ℕ), M (g ⁻¹' (C ∩ U k)) ≠ ⊤ := fun C k =>
    ne_top_of_le_ne_top (measure_spanningSets_lt_top M k).ne
      (measure_mono ((preimage_mono inter_subset_right).trans (hUpre k)))
  have h1 : M (g ⁻¹' B) = M' (B ∩ ⋃ k, U k) := by
    have mono : Monotone fun k => B ∩ U k := fun i j hij => inter_subset_inter_right _ (hUmono hij)
    have e : g ⁻¹' B = ⋃ k, g ⁻¹' (B ∩ U k) := by
      simp only [preimage_inter]
      rw [← inter_iUnion, hpreU, inter_univ]
    rw [e, inter_iUnion, mono.measure_iUnion,
      (show Monotone fun k => g ⁻¹' (B ∩ U k) from fun i j hij => preimage_mono (mono hij)).measure_iUnion]
    refine iSup_congr fun k => key B k hB (hfinM' B k) _ ?_ (hB.inter (hUm k)) (hfinM B k)
    exact inter_subset_inter_right _ inter_subset_left
  have h3 : M' (⋃ k, U k)ᶜ = 0 := by
    have e : (⋃ k, U k)ᶜ = ⋃ k, (⋃ k, U k)ᶜ ∩ spanningSets M' k := by
      rw [← inter_iUnion, iUnion_spanningSets, inter_univ]
    rw [e, measure_iUnion_null_iff]
    intro k
    have hm : MeasurableSet (⋃ k, U k)ᶜ := (MeasurableSet.iUnion hUm).compl
    have hempty : g ⁻¹' ((⋃ k, U k)ᶜ ∩ spanningSets M' k) = ∅ := by
      rw [preimage_inter, preimage_compl, preimage_iUnion, hpreU, compl_univ, empty_inter]
    rw [← key _ k hm (hfinM' _ k) _ Subset.rfl (hm.inter (measurableSet_spanningSets M' k)) 
      (by rw [hempty, measure_empty]; exact ENNReal.zero_ne_top), hempty, measure_empty]
  rw [h1, measure_inter_conull h3]

/-! ## The whitening map -/

variable {σ ρ : ℝ}

/-- `whiten` as a continuous linear map. -/
def lin (σ ρ : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := whiten σ ρ
      map_add' := fun a b => by
        simp only [whiten, Prod.fst_add, Prod.snd_add]; push_cast; ring
      map_smul' := fun c a => by
        simp only [whiten, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply, Complex.real_smul]
        push_cast; ring }

/-- Its inverse. -/
def lin' (σ ρ : ℝ) : ℂ →L[ℝ] ℝ × ℝ :=
  (σ • (Real.sin (angle ρ) • Complex.reCLM - Real.cos (angle ρ) • Complex.imCLM)).prod (σ • Complex.imCLM)

lemma lin_apply (w : ℝ × ℝ) : lin σ ρ w = whiten σ ρ w := rfl

lemma lin'_apply (z : ℂ) :
    lin' σ ρ z = (σ * (Real.sin (angle ρ) * z.re - Real.cos (angle ρ) * z.im), σ * z.im) := rfl

lemma whiten_re (w : ℝ × ℝ) : (whiten σ ρ w).re = (w.1 + w.2 * Real.cos (angle ρ)) / (σ * Real.sin (angle ρ)) := by
  simp only [whiten, Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]

lemma whiten_im (w : ℝ × ℝ) : (whiten σ ρ w).im = w.2 / σ := by
  simp only [whiten, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, zero_add]

lemma sin_pos (hρ : -1 < ρ ∧ ρ < 1) : 0 < Real.sin (angle ρ) :=
  Real.sin_pos_of_mem_Ioo (MoT.Pf.S02_C8b2.angle_mem hρ)

lemma lin'_lin (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (w : ℝ × ℝ) : lin' σ ρ (lin σ ρ w) = w := by
  have h1 := (sin_pos hρ).ne'
  have h2 := hσ.ne'
  rw [lin_apply, lin'_apply, whiten_re, whiten_im]
  refine Prod.ext ?_ ?_
  · dsimp only; field_simp; ring
  · dsimp only; field_simp

/-- The map of paths. -/
def paths {E F : Type*} [TopologicalSpace E] [TopologicalSpace F] (L : C(E, F)) (q : C(ℝ≥0, E) × ℝ≥0) :
    C(ℝ≥0, F) × ℝ≥0 :=
  (L.comp q.1, q.2)

lemma measurable_paths (L : C(ℝ × ℝ, ℂ)) : Measurable (paths L) :=
  (((ContinuousMap.continuous_postcomp L).comp continuous_fst).prodMk continuous_snd).measurable

lemma measurable_paths' (L : C(ℂ, ℝ × ℝ)) : Measurable (paths L) :=
  (((ContinuousMap.continuous_postcomp L).comp continuous_fst).prodMk continuous_snd).measurable

/-- `whiten` on marks. -/
def W (σ ρ : ℝ) : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → C(ℝ≥0, ℂ) × ℝ≥0 := paths (lin σ ρ : C(ℝ × ℝ, ℂ))

/-- Its inverse. -/
def W' (σ ρ : ℝ) : C(ℝ≥0, ℂ) × ℝ≥0 → C(ℝ≥0, ℝ × ℝ) × ℝ≥0 := paths (lin' σ ρ : C(ℂ, ℝ × ℝ))

lemma measurable_W : Measurable (W σ ρ) := measurable_paths _

lemma measurable_W' : Measurable (W' σ ρ) := measurable_paths' _

lemma W'_W (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) : W' σ ρ (W σ ρ q) = q :=
  Prod.ext (ContinuousMap.ext fun t => lin'_lin hσ hρ (q.1 t)) rfl

lemma map_W'_W (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) :
    (n.map (W σ ρ)).map (W' σ ρ) = n := by
  rw [Measure.map_map measurable_W' measurable_W,
    show W' σ ρ ∘ W σ ρ = id from funext (W'_W hσ hρ), Measure.map_id]

lemma toC_of_continuous {E : Type*} [TopologicalSpace E] [Zero E] {f : ℝ≥0 → E} (hf : Continuous f) :
    (toC f : ℝ≥0 → E) = f := by
  rw [toC, dif_pos hf]; rfl

lemma continuous_piece {E : Type*} [AddGroup E] [TopologicalSpace E] [ContinuousSub E] {x : ℝ≥0 → E}
    (hx : Continuous x) (a b : ℝ≥0) : Continuous (piece x a b) := by
  unfold piece
  exact (hx.comp (continuous_const.add (continuous_id.min continuous_const))).sub continuous_const

lemma gapMark_white (ℓ : ℝ≥0 → ℝ≥0) {x : ℝ≥0 → ℝ × ℝ} (hx : Continuous x) (v : ℝ≥0) :
    gapMark ℓ (fun t => whiten σ ρ (x t)) v = W σ ρ (gapMark ℓ x v) := by
  refine Prod.ext (ContinuousMap.ext fun t => ?_) rfl
  have e : piece (fun t => whiten σ ρ (x t)) (invL ℓ v) (invR ℓ v) =
      fun t => lin σ ρ (piece x (invL ℓ v) (invR ℓ v) t) := by
    funext u; simp only [piece, map_sub, lin_apply]
  have h1 := continuous_piece hx (invL ℓ v) (invR ℓ v)
  change toC (piece (fun t => whiten σ ρ (x t)) (invL ℓ v) (invR ℓ v)) t =
    lin σ ρ (toC (piece x (invL ℓ v) (invR ℓ v)) t)
  have h2 : Continuous fun t => lin σ ρ (piece x (invL ℓ v) (invR ℓ v) t) := (lin σ ρ).continuous.comp h1
  rw [e, toC_of_continuous h2, toC_of_continuous h1]

/-! ## Continuous paths as càdlàg paths -/

/-- A mark with a continuous path as a mark with a càdlàg path. -/
def toCad {E : Type*} [TopologicalSpace E] (q : C(ℝ≥0, E) × ℝ≥0) : CadPath E × ℝ≥0 :=
  (⟨q.1, q.1.continuous.isCadlag⟩, q.2)

lemma measurable_toCad : Measurable (toCad (E := ℝ × ℝ)) :=
  (Measurable.subtype_mk (measurable_pi_iff.2 fun a =>
    (continuous_eval_const (F := C(ℝ≥0, ℝ × ℝ)) a).measurable.comp measurable_fst)).prodMk measurable_snd

lemma comap_toCad : MeasurableSpace.comap (toCad (E := ℝ × ℝ)) inferInstance =
    (inferInstance : MeasurableSpace (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)) := by
  refine le_antisymm measurable_toCad.comap_le ?_
  set m : MeasurableSpace (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) := MeasurableSpace.comap (toCad (E := ℝ × ℝ)) inferInstance
  have hc : Measurable[m] (toCad (E := ℝ × ℝ)) := comap_measurable _
  have h1 : Measurable[m] (Prod.fst : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → C(ℝ≥0, ℝ × ℝ)) :=
    ContinuousMap.measurable_iff_eval.2 fun a => by
      have := (measurable_pi_apply a).comp (measurable_subtype_coe.comp (measurable_fst.comp hc))
      exact this
  have h2 : Measurable[m] (Prod.snd : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 → ℝ≥0) := by
    have := measurable_snd.comp hc
    exact this
  exact (h1.prodMk h2).comap_le.trans' (le_of_eq MeasurableSpace.comap_id.symm)

lemma gapMarkC_eq (ℓ : ℝ≥0 → ℝ≥0) {x : ℝ≥0 → ℝ × ℝ} (hx : Continuous x) (v : ℝ≥0) :
    gapMarkC ℓ x v = toCad (gapMark ℓ x v) := by
  have h1 := continuous_piece hx (invL ℓ v) (invR ℓ v)
  refine Prod.ext (Subtype.ext ?_) rfl
  change (toD (piece x (invL ℓ v) (invR ℓ v))).1 = (toC (piece x (invL ℓ v) (invR ℓ v)) : ℝ≥0 → ℝ × ℝ)
  rw [toD, dif_pos h1.isCadlag, toC_of_continuous h1]

lemma map_markMeasure {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] (J : Set ℝ≥0) (m : ℝ≥0 → S) {f : S → T}
    (hf : Measurable f) : (markMeasure J m).map (Prod.map id f) = markMeasure J fun v => f (m v) := by
  have h : Measurable (Prod.map (id : ℝ≥0 → ℝ≥0) f) := measurable_id.prodMap hf
  rw [markMeasure, markMeasure, Measure.map_sum h.aemeasurable]
  exact congrArg _ (funext fun v => Measure.map_dirac' h _)

/-! ## The measure of the marks of the quadrant -/

variable [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} {β : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0}
  {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)}

lemma facts (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P) (h0 : 0 < β)
    (h1 : β < 1) (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    n {q | q.2 = 0} = 0 ∧ (∀ t : ℝ, 0 < t → n {q | t < q.2} = ENNReal.ofReal (t ^ (-β) / Real.Gamma (1 - β))) ∧
      ∀ r : ℝ, 0 < r → n {q | ∃ u, r < ‖q.1 u‖} < ⊤ := by
  have hreg := MoT.Pf.S02_C5.lemma_2_3 hσ hρ hZ h𝓕
  obtain ⟨n1, hs1, hz, htail, -, hsup, hp⟩ := MoT.Pf.S02_B7.lemma_2_2_cadlagPath hreg h0 h1 hℓ
  haveI := hs1
  set g : ℝ≥0 × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) → ℝ≥0 × (CadPath (ℝ × ℝ) × ℝ≥0) := Prod.map id toCad with hg
  have hgm : Measurable g := measurable_id.prodMap measurable_toCad
  have hpre : ∀ C, MeasurableSet C → ∃ B, MeasurableSet B ∧ g ⁻¹' B = C := by
    intro C hC
    have e : MeasurableSpace.comap g inferInstance =
        (inferInstance : MeasurableSpace (ℝ≥0 × (C(ℝ≥0, ℝ × ℝ) × ℝ≥0))) := by
      rw [show (inferInstance : MeasurableSpace (ℝ≥0 × (CadPath (ℝ × ℝ) × ℝ≥0))) =
        MeasurableSpace.prod inferInstance inferInstance from rfl, hg, MeasurableSpace.comap_prodMap,
        MeasurableSpace.comap_id, comap_toCad]
      rfl
    have h : MeasurableSet[MeasurableSpace.comap g inferInstance] C := by rw [e]; exact hC
    exact h
  have hp' : IsPoisson (fun ω => (markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))).map g)
      (leb.prod n1) P := by
    refine isPoisson_congr hp ?_
    filter_upwards [hZ.cont] with ω hω
    rw [hg, map_markMeasure _ _ measurable_toCad]
    exact congrArg _ (funext fun v => gapMarkC_eq _ hω v)
  have e : ∀ B : Set (CadPath (ℝ × ℝ) × ℝ≥0), MeasurableSet B → n (toCad ⁻¹' B) = n1 B := by
    intro B hB
    have h := intensity_map hgm hpre hn hp' (B := Icc 0 1 ×ˢ B) (measurableSet_Icc.prod hB)
    have e1 : g ⁻¹' (Icc (0 : ℝ≥0) 1 ×ˢ B) = Icc 0 1 ×ˢ (toCad ⁻¹' B) := rfl
    have e2 : leb (Icc (0 : ℝ≥0) 1) = 1 := by
      have : Icc (0 : ℝ≥0) 1 = Iic 1 := by
        ext x; simp
      rw [this, MoT.Pf.S02_C8ba.leb_Iic_one]
    rwa [e1, Measure.prod_prod, Measure.prod_prod, e2, one_mul, one_mul] at h
  have hm2 : Measurable fun q : CadPath (ℝ × ℝ) × ℝ≥0 => q.2 := measurable_snd
  refine ⟨?_, fun t ht => ?_, fun r hr => ?_⟩
  · exact (e {q | q.2 = 0} (hm2 (measurableSet_singleton 0))).trans hz
  · refine (e {q | t < q.2} ?_).trans (htail t ht)
    exact measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp hm2)
  · set B := toMeasurable n1 {q : CadPath (ℝ × ℝ) × ℝ≥0 | ∃ u, r < ‖q.1.1 u‖} with hB
    have h : n {q | ∃ u, r < ‖q.1 u‖} ≤ n (toCad ⁻¹' B) :=
      measure_mono fun q hq => subset_toMeasurable n1 _ (show toCad q ∈ {q | ∃ u, r < ‖q.1.1 u‖} from hq)
    rw [e B (measurableSet_toMeasurable _ _), hB, measure_toMeasurable] at h
    exact h.trans_lt (hsup r hr)

lemma localTime_white (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) :
    IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) (white σ ρ Z) β ℓ P := by
  refine ⟨hℓ.adapted, hℓ.clock, hℓ.sub, hℓ.range, ?_, hℓ.gaps⟩
  set M : ℝ × (ℝ × ℝ) →L[ℝ] ℝ × ℂ := (ContinuousLinearMap.id ℝ ℝ).prodMap (lin σ ρ) with hM
  have h := hℓ.levy
  refine ⟨fun t => ?_, ?_, h.indep.map M, fun s t hst => ?_, ?_⟩
  · exact M.continuous.measurable.comp_aemeasurable (h.meas t)
  · filter_upwards [h.zero] with ω hω
    have := congrArg M hω
    rw [map_zero] at this
    exact this
  · have := (h.stat s t hst).comp M.continuous.measurable
    simp only [Function.comp_def, map_sub] at this
    exact this
  · filter_upwards [h.cadlag] with ω hω
    exact hω.continuous_comp M.continuous

lemma isGapMeasure_white (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) (h𝓕 : IsIncrFilt 𝓕 Z P)
    (h0 : 0 < β) (h1 : β < 1) (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    MoT.Sec2C8b.IsGapMeasure 𝓕 σ ρ Z β ℓ (n.map (W σ ρ)) P := by
  obtain ⟨hz, htail, hsup⟩ := facts hσ hρ hZ h𝓕 h0 h1 hℓ hn
  have hW : Measurable (W σ ρ) := measurable_W
  have hsf : SigmaFinite (n.map (W σ ρ)) := by
    refine SigmaFinite.of_map _ (measurable_W' (σ := σ) (ρ := ρ)).aemeasurable ?_
    rw [map_W'_W hσ hρ]
    infer_instance
  refine ⟨hσ, hρ, hZ, h𝓕, ⟨h0, h1⟩, localTime_white hℓ, hsf, ?_, fun t ht => ?_, fun r hr => ?_, ?_⟩
  · have hm : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | q.2 = 0} := measurable_snd (measurableSet_singleton 0)
    rw [Measure.map_apply hW hm]
    exact hz
  · have hm : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | t < q.2} :=
      measurableSet_lt measurable_const (measurable_coe_nnreal_real.comp measurable_snd)
    rw [Measure.map_apply hW hm]
    exact htail t ht
  · have hm : MeasurableSet {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∃ u, r < ‖q.1 u‖} := by
      have e : {q : C(ℝ≥0, ℂ) × ℝ≥0 | ∃ u, r < ‖q.1 u‖} = ⋃ u : ℝ≥0, {q | r < ‖q.1 u‖} := by
        ext q; simp
      rw [e]
      exact (isOpen_iUnion fun u => isOpen_lt continuous_const
        ((continuous_eval_const u).comp continuous_fst).norm).measurableSet
    rw [Measure.map_apply hW hm]
    set c := ‖lin σ ρ‖ + 1 with hc
    have hc0 : 0 < c := by positivity
    refine (measure_mono fun q hq => ?_).trans_lt (hsup (r / c) (div_pos hr hc0))
    obtain ⟨u, hu⟩ := hq
    refine ⟨u, (div_lt_iff₀ hc0).2 (hu.trans_le ?_)⟩
    change ‖lin σ ρ (q.1 u)‖ ≤ ‖q.1 u‖ * c
    rw [mul_comm]
    exact ((lin σ ρ).le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  · have h := isPoisson_map hn (measurable_id.prodMap hW)
    rw [← Measure.map_prod_map _ _ measurable_id hW, Measure.map_id] at h
    refine isPoisson_congr h ?_
    filter_upwards [hZ.cont] with ω hω
    rw [map_markMeasure _ _ hW]
    exact congrArg _ (funext fun v => (gapMark_white _ hω v).symm)

/-! ## Back to the quadrant -/

lemma scaleMark_eq (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (c : ℝ≥0) (q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0) :
    W σ ρ (scaleMark c q) = scaleGap c (W σ ρ q) := by
  have h1 : Continuous fun t : ℝ≥0 => (c : ℝ) • q.1 (t / c ^ 2) := by fun_prop
  have h2 : Continuous fun t : ℝ≥0 => (c : ℝ) • (W σ ρ q).1 (t / c ^ 2) := by fun_prop
  refine Prod.ext (ContinuousMap.ext fun t => ?_) rfl
  change lin σ ρ (toC (fun t => (c : ℝ) • q.1 (t / c ^ 2)) t) = toC (fun t => (c : ℝ) • (W σ ρ q).1 (t / c ^ 2)) t
  rw [toC_of_continuous h1, toC_of_continuous h2, map_smul]
  rfl

lemma measurable_scaleGap (c : ℝ≥0) : Measurable (scaleGap c) := by
  have e : ∀ q : C(ℝ≥0, ℂ) × ℝ≥0, ∀ t, (scaleGap c q).1 t = (c : ℝ) • q.1 (t / c ^ 2) := by
    intro q t
    change toC (fun t => (c : ℝ) • q.1 (t / c ^ 2)) t = _
    have h1 : Continuous fun t : ℝ≥0 => (c : ℝ) • q.1 (t / c ^ 2) := by fun_prop
    rw [toC_of_continuous h1]
  refine Measurable.prodMk (ContinuousMap.measurable_iff_eval.2 fun t => ?_) (measurable_snd.const_mul _)
  have : (fun q : C(ℝ≥0, ℂ) × ℝ≥0 => (scaleGap c q).1 t) = fun q => (c : ℝ) • q.1 (t / c ^ 2) :=
    funext fun q => e q t
  change Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => (scaleGap c q).1 t
  rw [this]
  have h0 : Measurable fun f : C(ℝ≥0, ℂ) => f (t / c ^ 2) := (continuous_eval_const (t / c ^ 2)).measurable
  have h1 : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 (t / c ^ 2) := h0.comp measurable_fst
  exact h1.const_smul (c : ℝ)

lemma map_scaleMark (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (c : ℝ≥0) (k : ℝ≥0∞) {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)}
    (h : (n.map (W σ ρ)).map (scaleGap c) = k • n.map (W σ ρ)) : n.map (scaleMark c) = k • n := by
  have e : scaleMark c = fun q => W' σ ρ (scaleGap c (W σ ρ q)) :=
    funext fun q => by rw [← scaleMark_eq hσ hρ, W'_W hσ hρ]
  have hm : Measurable (scaleMark c) := by
    rw [e]
    exact measurable_W'.comp ((measurable_scaleGap c).comp measurable_W)
  have h2 : (n.map (scaleMark c)).map (W σ ρ) = k • n.map (W σ ρ) := by
    rw [← h, Measure.map_map measurable_W hm, Measure.map_map (measurable_scaleGap c) measurable_W]
    exact congrArg (fun f => n.map f) (funext fun q => scaleMark_eq hσ hρ c q)
  have h3 := congrArg (fun μ => μ.map (W' σ ρ)) h2
  rw [map_W'_W hσ hρ, Measure.map_smul, map_W'_W hσ hρ] at h3
  · exact h3
  · exact measurable_W'.aemeasurable

/-- The mass of the sides of the sector which a set of the axes sees, after the change `r = a x`. -/
lemma side {s : ℝ} (hs : 0 < s) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ r in {r | s * r ∈ A} ∩ Ioi 0, g r = ∫⁻ x in A, ENNReal.ofReal s⁻¹ * g (s⁻¹ * x) := by
  have e : {r | s * r ∈ A} ∩ Ioi 0 = (fun x => s⁻¹ * x) '' A := by
    ext r
    constructor
    · rintro ⟨h, -⟩
      exact ⟨s * r, h, inv_mul_cancel_left₀ hs.ne' r⟩
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, mul_pos (inv_pos.2 hs) (hA0 hx)⟩
      change s * (s⁻¹ * x) ∈ A
      rwa [mul_inv_cancel_left₀ hs.ne']
  rw [e, lintegral_image_eq_lintegral_abs_deriv_mul hA (f := fun x => s⁻¹ * x) (f' := fun _ => s⁻¹)
    (fun x _ => by simpa using ((hasDerivAt_id x).const_mul s⁻¹).hasDerivWithinAt)
    (fun x _ y _ h => mul_left_cancel₀ (inv_ne_zero hs.ne') h)]
  simp only [abs_of_pos (inv_pos.2 hs)]

/-- The measure `onSides` of a set, as two integrals over the radius. -/
lemma onSides_apply (θ : ℝ) (g : ℂ → ℝ) {E : Set ℂ} (hE : MeasurableSet E) :
    onSides θ g E = (∫⁻ r in (fun r : ℝ => (r : ℂ)) ⁻¹' E ∩ Ioi 0, ENNReal.ofReal (g r)) +
      ∫⁻ r in (fun r : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I)) ⁻¹' E ∩ Ioi 0,
        ENNReal.ofReal (g (r * Complex.exp (θ * Complex.I))) := by
  have m1 : Measurable fun r : ℝ => (r : ℂ) := Complex.measurable_ofReal
  have m2 : Measurable fun r : ℝ => (r : ℂ) * Complex.exp (θ * Complex.I) := m1.mul_const _
  rw [onSides, Measure.add_apply, Measure.map_apply m1 hE, Measure.map_apply m2 hE, withDensity_apply _ (m1 hE),
    withDensity_apply _ (m2 hE), Measure.restrict_restrict (m1 hE), Measure.restrict_restrict (m2 hE)]

lemma side_int {s p H : ℝ} (hs : 0 < s) (hH : 0 ≤ H) {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0)
    {d : ℝ → ℂ} (hd : ∀ r, 0 < r → ‖d r‖ = r) {N : ℝ → ℝ} (hN : ∀ x, 0 < x → N x = s⁻¹ * x) :
    ∫⁻ r in {r | s * r ∈ A} ∩ Ioi 0, ENNReal.ofReal (H * exitVertex p ‖d r‖) =
      ∫⁻ x in A, ENNReal.ofReal (H * exitVertex p (N x) * s⁻¹) := by
  have e : ∫⁻ r in {r | s * r ∈ A} ∩ Ioi 0, ENNReal.ofReal (H * exitVertex p ‖d r‖) =
      ∫⁻ r in {r | s * r ∈ A} ∩ Ioi 0, ENNReal.ofReal (H * exitVertex p r) :=
    setLIntegral_congr_fun ((measurable_const_mul s hA).inter measurableSet_Ioi) fun r hr => by
      rw [hd r hr.2]
  rw [e, side hs hA hA0]
  refine setLIntegral_congr_fun hA fun x hx => ?_
  rw [hN x (hA0 hx), ← ENNReal.ofReal_mul (inv_nonneg.2 hs.le), mul_comm s⁻¹ (H * _)]

lemma exit_axes (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} {p H : ℝ} (hH : 0 ≤ H)
    (h : (n.map (W σ ρ)).map (fun q => q.1 q.2) = onSides (angle ρ) fun ξ => H * exitVertex p ‖ξ‖)
    {A : Set ℝ} (hA : MeasurableSet A) (hA0 : A ⊆ Ioi 0) :
    n {q | (q.1 q.2).1 ∈ A ∧ (q.1 q.2).2 = 0} =
        ∫⁻ x in A, ENNReal.ofReal (H * exitVertex p ‖whiten σ ρ (x, 0)‖ * ‖whiten σ ρ (1, 0)‖) ∧
      n {q | (q.1 q.2).1 = 0 ∧ (q.1 q.2).2 ∈ A} =
        ∫⁻ x in A, ENNReal.ofReal (H * exitVertex p ‖whiten σ ρ (0, x)‖ * ‖whiten σ ρ (0, 1)‖) := by
  set s := σ * Real.sin (angle ρ) with hs
  have hs0 : 0 < s := mul_pos hσ (sin_pos hρ)
  have hθ := MoT.Pf.S02_C8b2.angle_mem hρ
  have hev : Measurable fun q : C(ℝ≥0, ℂ) × ℝ≥0 => q.1 q.2 := continuous_eval.measurable
  have key : ∀ T : Set (ℝ × ℝ), MeasurableSet T →
      n {q | q.1 q.2 ∈ T} = onSides (angle ρ) (fun ξ => H * exitVertex p ‖ξ‖) (lin' σ ρ ⁻¹' T) := by
    intro T hT
    have hE : MeasurableSet (lin' σ ρ ⁻¹' T) := (lin' σ ρ).continuous.measurable hT
    rw [← h, Measure.map_apply hev hE, Measure.map_apply measurable_W (hev hE)]
    congr 1
    ext q
    change q.1 q.2 ∈ T ↔ lin' σ ρ (lin σ ρ (q.1 q.2)) ∈ T
    rw [lin'_lin hσ hρ]
  -- the images of the two sides
  have c1 : ∀ r : ℝ, lin' σ ρ (r : ℂ) = (s * r, 0) := fun r => by
    rw [lin'_apply, hs]
    simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact Prod.ext (by ring) rfl
  have c2 : ∀ r : ℝ, lin' σ ρ ((r : ℂ) * Complex.exp (angle ρ * Complex.I)) = (0, s * r) := fun r => by
    have e : (r : ℂ) * Complex.exp (angle ρ * Complex.I) =
        ((r * Real.cos (angle ρ) : ℝ) : ℂ) + ((r * Real.sin (angle ρ) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [e, lin'_apply, hs]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, zero_add, add_zero]
    exact Prod.ext (by ring) (by ring)
  have n1 : ∀ r : ℝ, 0 < r → ‖(r : ℂ)‖ = r := fun r hr => by
    rw [Complex.norm_real, Real.norm_of_nonneg hr.le]
  have n2 : ∀ r : ℝ, 0 < r → ‖(r : ℂ) * Complex.exp (angle ρ * Complex.I)‖ = r := fun r hr => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, n1 r hr]
  have w1 : ∀ x : ℝ, 0 < x → ‖whiten σ ρ (x, 0)‖ = s⁻¹ * x := fun x hx => by
    have e : whiten σ ρ (x, 0) = ((s⁻¹ * x : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [whiten_re, Complex.ofReal_re, ← hs]
        simp only [zero_mul, add_zero]
        rw [div_eq_inv_mul]
      · rw [whiten_im, Complex.ofReal_im]; simp
    rw [e, n1 _ (mul_pos (inv_pos.2 hs0) hx)]
  have w2 : ∀ x : ℝ, 0 < x → ‖whiten σ ρ (0, x)‖ = s⁻¹ * x := fun x hx => by
    have e : whiten σ ρ (0, x) = ((s⁻¹ * x : ℝ) : ℂ) * Complex.exp (angle ρ * Complex.I) := by
      have h1 := (sin_pos hρ).ne'
      have h2 := hσ.ne'
      apply Complex.ext
      · rw [whiten_re, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, hs]
        simp only [zero_add]; ring
      · rw [whiten_im, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im, hs]
        field_simp
    rw [e, n2 _ (mul_pos (inv_pos.2 hs0) hx)]
  have w10 : ‖whiten σ ρ (1, 0)‖ = s⁻¹ := by rw [w1 1 one_pos, mul_one]
  have w01 : ‖whiten σ ρ (0, 1)‖ = s⁻¹ := by rw [w2 1 one_pos, mul_one]
  have h0A : (0 : ℝ) ∉ A := fun h => lt_irrefl (0 : ℝ) (hA0 h)
  refine ⟨?_, ?_⟩
  · have e : {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | (q.1 q.2).1 ∈ A ∧ (q.1 q.2).2 = 0} = {q | q.1 q.2 ∈ A ×ˢ {0}} := by
      ext q; simp [mem_prod]
    have hT : MeasurableSet (A ×ˢ ({0} : Set ℝ)) := hA.prod (measurableSet_singleton 0)
    rw [e, key _ hT, onSides_apply _ _ ((lin' σ ρ).continuous.measurable hT)]
    have s1 : (fun r : ℝ => (r : ℂ)) ⁻¹' (lin' σ ρ ⁻¹' (A ×ˢ {0})) ∩ Ioi 0 = {r | s * r ∈ A} ∩ Ioi 0 := by
      ext r; simp [c1, mem_prod]
    have s2 : (fun r : ℝ => (r : ℂ) * Complex.exp (angle ρ * Complex.I)) ⁻¹' (lin' σ ρ ⁻¹' (A ×ˢ {0})) ∩ Ioi 0 = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_preimage, c2, mem_prod, mem_singleton_iff, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨-, h⟩ hr
      exact (mul_pos hs0 hr).ne' h
    rw [s1, s2, Measure.restrict_empty, lintegral_zero_measure, add_zero, w10]
    exact side_int hs0 hH hA hA0 n1 w1
  · have e : {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | (q.1 q.2).1 = 0 ∧ (q.1 q.2).2 ∈ A} = {q | q.1 q.2 ∈ {0} ×ˢ A} := by
      ext q; simp [mem_prod]
    have hT : MeasurableSet (({0} : Set ℝ) ×ˢ A) := (measurableSet_singleton 0).prod hA
    rw [e, key _ hT, onSides_apply _ _ ((lin' σ ρ).continuous.measurable hT)]
    have s1 : (fun r : ℝ => (r : ℂ)) ⁻¹' (lin' σ ρ ⁻¹' ({0} ×ˢ A)) ∩ Ioi 0 = ∅ := by
      ext r
      simp only [mem_inter_iff, mem_preimage, c1, mem_prod, mem_singleton_iff, mem_Ioi, mem_empty_iff_false,
        iff_false, not_and]
      rintro ⟨h, -⟩ hr
      exact (mul_pos hs0 hr).ne' h
    have s2 : (fun r : ℝ => (r : ℂ) * Complex.exp (angle ρ * Complex.I)) ⁻¹' (lin' σ ρ ⁻¹' ({0} ×ˢ A)) ∩ Ioi 0 =
        {r | s * r ∈ A} ∩ Ioi 0 := by
      ext r; simp [c2, mem_prod]
    rw [s1, s2, Measure.restrict_empty, lintegral_zero_measure, zero_add, w01]
    exact side_int hs0 hH hA hA0 n2 w2

/-- **2.C8b (b), (c), last clause of (e)**, in the coordinates of the quadrant. -/
theorem gapMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ}
    {Z : ℝ≥0 → Ω → ℝ × ℝ} {𝓕 : Filtration ℝ≥0 mΩ} (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P)
    (h𝓕 : IsIncrFilt 𝓕 Z P) {β : ℝ} (h0 : 0 < β) (h1 : β < 1) {ℓ : ℝ≥0 → Ω → ℝ≥0}
    (hℓ : IsLocalTime 𝓕 (fun ω => ancFree (path Z ω)) Z β ℓ P) {n : Measure (C(ℝ≥0, ℝ × ℝ) × ℝ≥0)} [SigmaFinite n]
    (hn : IsPoisson (fun ω => markMeasure (gapLabels (path ℓ ω)) (gapMark (path ℓ ω) (path Z ω))) (leb.prod n) P) :
    β = expo ρ / 2 ∧ MoT.Sec2.IsGapMeasure σ ρ n := by
  have hG := isGapMeasure_white hσ hρ hZ h𝓕 h0 h1 hℓ hn
  have hβ : β = expo ρ / 2 := MoT.Pf.S02_C8b.index_eq hG
  have hH := (MoT.Pf.S02_C8b.integral_harm_ageMeas hG).1
  refine ⟨hβ, ⟨fun c hc => ?_, _, hH, fun A hA hA0 => ?_⟩⟩
  · have h := MoT.Pf.S02_C8b.gapMeasure_scaling hG c hc
    rw [show (2 : ℝ) * β = expo ρ by rw [hβ]; ring] at h
    exact map_scaleMark hσ hρ c _ h
  · exact exit_axes hσ hρ hH.le (MoT.Pf.S02_C8b2.map_exit_gapMeasure hG) hA hA0

end MoT.Pf.S02_C8b3
