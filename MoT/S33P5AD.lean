import MoT.S33P5AC
import MoT.S27FO

/-!
# 33.P5a, part D: the forest is a Borel function of the list of its marked jumps

`exists_reader`: the path is the compensated sum of the jumps (27.F1); it is right continuous with left limits on a Borel set of lists of full
Poisson measure (`exists_cad`); the disks are read at the enumerated jumps.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P5A

open MoT.Lev MoT.Pf.S27_F1 MoT.For MoT.Zip

variable {γ : ℝ} {e : Side}

/-- Times and sizes of a list. -/
def jl (M : Lst) : Measure (ℝ≥0 × ℝ) := M.map fun q => (q.1, q.2.1)

theorem measurable_two {S : Type} [MeasurableSpace S] : Measurable fun q : ℝ≥0 × ℝ × S => (q.1, q.2.1) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

theorem measurable_jl : Measurable jl := Measure.measurable_map _ measurable_two

/-- A measure given by the enumeration of the jumps of `x`. -/
theorem mark_enum {S : Type} [MeasurableSpace S] {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (m : ℝ≥0 → S) :
    markMeasure (jumps x) m = Measure.sum fun p : ℕ × ℕ => if p ∈ idx x then Measure.dirac (tmP p x, m (tmP p x)) else 0 := by
  refine Measure.ext fun A hA => ?_
  rw [markMeasure, Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← tsum_idx hx fun r => Measure.dirac (r, m r) A]
  refine tsum_congr fun p => ?_
  split_ifs <;> rfl

theorem measurable_enum {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {C : ℕ × ℕ → Set Ω} (hC : ∀ p, MeasurableSet (C p))
    {f : ℕ × ℕ → Ω → S} (hf : ∀ p, Measurable (f p)) :
    Measurable fun ω => Measure.sum fun p : ℕ × ℕ => if ω ∈ C p then Measure.dirac (f p ω) else 0 := by
  refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
  simp only [Measure.sum_apply _ hA]
  refine Measurable.tsum fun p => ?_
  have h : (fun ω => (if ω ∈ C p then Measure.dirac (f p ω) else (0 : Measure S)) A) = fun ω => if ω ∈ C p then A.indicator 1 (f p ω) else 0 := by
    funext ω
    split_ifs
    · exact Measure.dirac_apply' _ hA
    · rfl
  rw [h]
  exact Measurable.ite (hC p) ((measurable_one.indicator hA).comp (hf p)) measurable_const

theorem jl_lst (x : ℝ≥0 → ℝ) (m : ℝ≥0 → HField) : jl (lst x m) = markMeasure (jumps x) (jump x) := by
  refine Measure.ext fun A hA => ?_
  have h1 : MeasurableSet ((fun q : ℝ≥0 × ℝ × HField => (q.1, q.2.1)) ⁻¹' A) := measurable_two hA
  rw [jl, Measure.map_apply measurable_two hA, lst, markMeasure, markMeasure, Measure.sum_apply _ h1, Measure.sum_apply _ hA]
  refine tsum_congr fun r => ?_
  rw [Measure.dirac_apply' _ h1, Measure.dirac_apply' _ hA]; rfl

/-- The compensated sum of a list of times and sizes. -/
def pth (γ : ℝ) (K : Measure (ℝ≥0 × ℝ)) : ℝ≥0 → ℝ := fun t => Phi 1 (pIdx γ) K t

theorem measurable_pth (γ : ℝ) : Measurable (pth γ) := measurable_pi_iff.2 fun t => measurable_Phi 1 (pIdx γ) t

/-- On a Borel set of full measure the compensated sum is right continuous with left limits. -/
theorem exists_cad (hγ : Range γ) (e : Side) : ∃ A : Set (Measure (ℝ≥0 × ℝ)), MeasurableSet A ∧ (∀ K ∈ A, IsCadlag (pth γ K)) ∧
    ∀ᵐ F ∂forestLaw γ e, IsCadlag F.path ∧ F.path = pth γ (markMeasure (jumps F.path) (jump F.path)) ∧
      markMeasure (jumps F.path) (jump F.path) ∈ A := by
  have hp : 1 < pIdx γ ∧ pIdx γ < 2 := index_range hγ
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps (MoT.S27FO.path_isPosStable (s := e) hγ) hp one_pos
  set ν := (forestLaw γ e).map N with hν
  have hνp : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.map_apply hNm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h1 : IsPoisson (fun K : Measure (ℝ≥0 × ℝ) => K) (IntSt 1 (pIdx γ)) ν :=
    MoT.POIA.of_identDistrib hN ⟨hNm.aemeasurable, aemeasurable_id, (Measure.map_id (μ := ν)).symm⟩
  have h2 : ∀ᵐ K ∂ν, IsCadlag (pth γ K) := cadlag_Phi h1 measurable_id one_pos hp
  set B := toMeasurable ν {K | ¬ IsCadlag (pth γ K)} with hB
  have hB0 : ν B = 0 := by rw [hB, measure_toMeasurable]; exact ae_iff.1 h2
  refine ⟨Bᶜ, (measurableSet_toMeasurable _ _).compl, fun K hK => ?_, ?_⟩
  · by_contra h
    exact hK (subset_toMeasurable _ _ h)
  · have h3 : ∀ᵐ F ∂forestLaw γ e, N F ∈ Bᶜ := ae_of_ae_map hNm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hB0)
    filter_upwards [hae, h3] with F hF hF3
    obtain ⟨a1, -, a3, a4⟩ := hF
    have a4' : N F = markMeasure (jumps F.path) (jump F.path) := a4
    refine ⟨a1, ?_, a4' ▸ hF3⟩
    rw [← a4']; exact a3

theorem forest_ext {F G : Forest γ e} (h1 : F.path = G.path) (h2 : F.disk = G.disk) : F = G := by
  cases F; cases G
  simp only at h1 h2
  subst h1 h2
  rfl

/-- The disks of the list `M` at the jumps of `x`. -/
def rdDisk (γ : ℝ) (x : ℝ≥0 → ℝ) (M : Lst) (v : ℝ≥0) : RDisk γ :=
  if H : ∃ p, p ∈ idx x ∧ tmP p x = v then RDisk.mk γ (pick H.choose.1 v M) else default

theorem rdDisk_at {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (M : Lst) {p : ℕ × ℕ} (hp : p ∈ idx x) :
    rdDisk γ x M (tmP p x) = RDisk.mk γ (pick p.1 (tmP p x) M) := by
  have H : ∃ q, q ∈ idx x ∧ tmP q x = tmP p x := ⟨p, hp, rfl⟩
  unfold rdDisk
  rw [dite_eq_left H, idx_inj hx H.choose_spec.1 hp H.choose_spec.2]

theorem rdDisk_off {x : ℝ≥0 → ℝ} (hx : IsCadlag x) (M : Lst) {v : ℝ≥0} (hv : v ∉ jumps x) : rdDisk γ x M v = default :=
  dite_eq_right fun ⟨_, hp, h⟩ => hv (h ▸ idx_mem hx hp)

/-- A reader which reads the disks at the jumps of a Borel path is Borel. -/
theorem measurable_reader {X : Lst → ℝ≥0 → ℝ} (hX : Measurable X) {A : Set Lst} (hA : MeasurableSet A) (hc : ∀ M ∈ A, IsCadlag (X M))
    {R : Lst → Forest γ e} (h1 : ∀ M ∈ A, (R M).path = X M ∧ (R M).disk = rdDisk γ (X M) M) (h0 : ∀ M ∉ A, R M = default) : Measurable R := by
  refine measurable_comap_iff.2 ?_
  set C : ℕ × ℕ → Set Lst := fun p => X ⁻¹' {x | p ∈ idx x} with hC
  have hCm : ∀ p, MeasurableSet (C p) := fun p => hX (measurableSet_idx p)
  set f : ℕ × ℕ → Lst → ℝ≥0 × RDisk γ := fun p M => (tmP p (X M), RDisk.mk γ (pick p.1 (tmP p (X M)) M)) with hf
  have hfm : ∀ p, Measurable (f p) := fun p => by
    have h2 : Measurable fun M => tmP p (X M) := (measurable_tmP p).comp hX
    have h3 : Measurable fun M : Lst => pick p.1 (tmP p (X M)) M := (measurable_pick p.1).comp (h2.prodMk measurable_id)
    exact h2.prodMk ((RDisk.measurable_mk γ).comp h3)
  have hS := measurable_enum hCm hfm
  set S : Lst → Measure (ℝ≥0 × RDisk γ) := fun M => Measure.sum fun p : ℕ × ℕ => if M ∈ C p then Measure.dirac (f p M) else 0 with hSd
  have hdisk : ∀ M ∈ A, markMeasure (jumps (X M)) (rdDisk γ (X M) M) = S M := fun M hM => by
    rw [mark_enum (hc M hM), hSd]
    refine congrArg Measure.sum (funext fun p => ?_)
    by_cases hp : p ∈ idx (X M)
    · rw [ite_eq_left hp, ite_eq_left (show M ∈ C p from hp), rdDisk_at (hc M hM) M hp]
    · rw [ite_eq_right hp, ite_eq_right (show M ∉ C p from hp)]
  have hm : Measurable fun M => if M ∈ A then ((X M, S M), True) else
      (((default : Forest γ e).path, markMeasure (jumps (default : Forest γ e).path) (default : Forest γ e).disk), IsCadlag (default : Forest γ e).path) :=
    Measurable.ite hA ((hX.prodMk hS).prodMk measurable_const) measurable_const
  have e1 : (fun F : Forest γ e => ((F.path, markMeasure (jumps F.path) F.disk), IsCadlag F.path)) ∘ R = fun M => if M ∈ A then ((X M, S M), True) else
      (((default : Forest γ e).path, markMeasure (jumps (default : Forest γ e).path) (default : Forest γ e).disk), IsCadlag (default : Forest γ e).path) := by
    funext M
    show (((R M).path, markMeasure (jumps (R M).path) (R M).disk), IsCadlag (R M).path) = _
    by_cases hM : M ∈ A
    · rw [ite_eq_left hM, (h1 M hM).1, (h1 M hM).2, hdisk M hM, eq_true (hc M hM)]
    · rw [ite_eq_right hM, h0 M hM]
  rw [e1]
  exact hm

/-- **The forest is read from the list of its marked jumps**, with any embeddings `m` of the disks. -/
theorem exists_reader (hγ : Range γ) (e : Side) : ∃ R : Lst → Forest γ e, Measurable R ∧ ∀ᵐ F ∂forestLaw γ e, IsCadlag F.path ∧
    ∀ m : ℝ≥0 → HField, (∀ v ∈ jumps F.path, RDisk.mk γ (m v) = F.disk v) → R (lst F.path m) = F := by
  obtain ⟨A, hA, hc, hae⟩ := exists_cad hγ e
  let R : Lst → Forest γ e := fun M => if h : jl M ∈ A then
    ⟨pth γ (jl M), rdDisk γ (pth γ (jl M)) M, fun _ hv => rdDisk_off (hc _ h) M hv⟩ else default
  have h1 : ∀ M ∈ jl ⁻¹' A, (R M).path = pth γ (jl M) ∧ (R M).disk = rdDisk γ (pth γ (jl M)) M := fun M hM => by
    have : R M = ⟨pth γ (jl M), rdDisk γ (pth γ (jl M)) M, fun _ hv => rdDisk_off (hc _ hM) M hv⟩ := dite_eq_left hM
    rw [this]; exact ⟨rfl, rfl⟩
  have hX : Measurable fun M : Lst => pth γ (jl M) := (measurable_pth γ).comp measurable_jl
  refine ⟨R, measurable_reader hX (measurable_jl hA) (fun M hM => hc _ hM) h1 fun M hM => dite_eq_right hM, ?_⟩
  filter_upwards [hae] with F hF
  obtain ⟨a1, a2, a3⟩ := hF
  refine ⟨a1, fun m hm => ?_⟩
  have h4 : lst F.path m ∈ jl ⁻¹' A := by rw [mem_preimage, jl_lst]; exact a3
  have h5 : pth γ (jl (lst F.path m)) = F.path := by rw [jl_lst]; exact a2.symm
  obtain ⟨b1, b2⟩ := h1 _ h4
  rw [h5] at b1 b2
  refine forest_ext b1 (b2.trans (funext fun v => ?_))
  by_cases hv : v ∈ jumps F.path
  · obtain ⟨p, ⟨hp, rfl⟩, -⟩ := idx_bij a1 hv
    rw [rdDisk_at a1 _ hp, pick_eq a1 m hp, hm _ hv]
  · rw [rdDisk_off a1 _ hv, F.off v hv]

end MoT.S33P5A
