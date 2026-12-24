import MoT.S27OBG
import MoT.S33P5AD

/-!
# Piece 27.O1b, part H: the forest which is read from two forests, and that the reading is Borel

`exists_good`: a Borel set of lists of times and sizes, of full measure, on which the compensated sum has exactly the jumps of the list. `asm`: the path is
the compensated sum of the list `tsl`, the disk at the time `u` is the one with this time. `measurable_asm`: Borel in every Borel family with `Fit`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.Pf.S27_F1 MoT.S33P5A MoT.S33P3A MoT.Zip

variable {γ p : ℝ} {s : Side} {A : Set (Measure (ℝ≥0 × ℝ))} {F F' : (s : Side) → Forest γ s}

/-- The lists whose compensated sum has the jumps of the list. -/
def GoodSet (γ : ℝ) (A : Set (Measure (ℝ≥0 × ℝ))) : Prop :=
  MeasurableSet A ∧ ∀ K ∈ A, IsCadlag (pth γ K) ∧ K = markMeasure (jumps (pth γ K)) (jump (pth γ K))

theorem exists_good (hγ : Range γ) (e : Side) : ∃ A, GoodSet γ A ∧ ∀ᵐ F ∂forestLaw γ e, IsCadlag F.path ∧
    F.path = pth γ (markMeasure (jumps F.path) (jump F.path)) ∧ markMeasure (jumps F.path) (jump F.path) ∈ A := by
  have hp : 1 < pIdx γ ∧ pIdx γ < 2 := index_range hγ
  obtain ⟨N, hNm, hN, hae⟩ := stable_jumps (MoT.S27FO.path_isPosStable (s := e) hγ) hp one_pos
  set ν := (forestLaw γ e).map N with hν
  have hνp : IsProbabilityMeasure ν := ⟨by rw [hν, Measure.map_apply hNm MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have h1 : IsPoisson (fun K : Measure (ℝ≥0 × ℝ) => K) (IntSt 1 (pIdx γ)) ν :=
    MoT.POIA.of_identDistrib hN ⟨hNm.aemeasurable, aemeasurable_id, (Measure.map_id (μ := ν)).symm⟩
  have h2 : ∀ᵐ K ∂ν, IsCadlag (pth γ K) ∧ K = markMeasure (jumps (pth γ K)) (jump (pth γ K)) :=
    (cadlag_Phi h1 measurable_id one_pos hp).and ((ae_atoms h1 measurable_id one_pos hp).mono fun _ h => h.2)
  set B := toMeasurable ν {K | ¬ (IsCadlag (pth γ K) ∧ K = markMeasure (jumps (pth γ K)) (jump (pth γ K)))} with hB
  have hB0 : ν B = 0 := by rw [hB, measure_toMeasurable]; exact ae_iff.1 h2
  refine ⟨Bᶜ, ⟨(measurableSet_toMeasurable _ _).compl, fun K hK => ?_⟩, ?_⟩
  · by_contra h
    exact hK (subset_toMeasurable _ _ h)
  · have h3 : ∀ᵐ F ∂forestLaw γ e, N F ∈ Bᶜ := ae_of_ae_map hNm.aemeasurable (measure_eq_zero_iff_ae_notMem.1 hB0)
    filter_upwards [hae, h3] with F hF hF3
    obtain ⟨a1, -, a3, a4⟩ := hF
    have a4' : N F = markMeasure (jumps F.path) (jump F.path) := a4
    refine ⟨a1, ?_, a4' ▸ hF3⟩
    rw [← a4']; exact a3

/-! ## The times of the disks are the jumps -/

section Times
variable {x : Side → ℝ≥0 → ℝ} {y : ℝ≥0 → ℝ}

theorem tsl_at (u : ℝ≥0) : tsl p s x ({u} ×ˢ univ) = ∑' q : Jm x, if tau p s x q = u then 1 else 0 := by
  have hB : MeasurableSet ({u} ×ˢ univ : Set (ℝ≥0 × ℝ)) := (measurableSet_singleton u).prod MeasurableSet.univ
  rw [tsl, Measure.sum_apply _ hB]
  refine tsum_congr fun q => ?_
  rw [Measure.dirac_apply' _ hB]
  by_cases h : tau p s x q = u <;> simp [h]

theorem times_mem (h : tsl p s x = markMeasure (jumps y) (jump y)) {q : Dsk} (hq : q ∈ Jm x) : tau p s x q ∈ jumps y := by
  by_contra hn
  have h1 : tsl p s x ({tau p s x q} ×ˢ univ) = 0 := by
    rw [h, marks_zero ((measurableSet_singleton _).prod MeasurableSet.univ)]
    rintro v hv ⟨h2, -⟩
    exact hn ((show v = _ from h2) ▸ hv)
  rw [tsl_at, ENNReal.tsum_eq_zero] at h1
  exact one_ne_zero ((ite_eq_left rfl).symm.trans (h1 ⟨q, hq⟩))

theorem times_bij (h : tsl p s x = markMeasure (jumps y) (jump y)) :
    Function.Bijective fun q : Jm x => (⟨tau p s x q, times_mem h q.2⟩ : jumps y) := by
  have h1 : ∀ u ∈ jumps y, ∑' q : Jm x, (if tau p s x q = u then 1 else 0 : ℝ≥0∞) = 1 := fun u hu => by
    rw [← tsl_at, h, MoT.POIA.markMeasure_singleton hu MeasurableSet.univ]
    simp
  constructor
  · intro q q' he
    have he' : tau p s x q = tau p s x q' := congrArg Subtype.val he
    by_contra hne
    have h2 := ENNReal.sum_le_tsum (f := fun a : Jm x => (if tau p s x a = tau p s x q' then 1 else 0 : ℝ≥0∞)) {q, q'}
    rw [h1 _ (times_mem h q'.2), Finset.sum_pair hne, ite_eq_left he', ite_eq_left rfl, one_add_one_eq_two] at h2
    exact absurd h2 (not_le.2 ENNReal.one_lt_two)
  · rintro ⟨u, hu⟩
    by_contra hn
    push Not at hn
    have h2 := h1 u hu
    rw [ENNReal.tsum_eq_zero.2 fun q => ite_eq_right fun h => hn q (Subtype.ext h)] at h2
    exact zero_ne_one h2

end Times

theorem rdD_at {y : ℝ≥0 → ℝ} (h : tsl p s (pa F) = markMeasure (jumps y) (jump y)) {q : Dsk} (hq : q ∈ Jm (pa F)) :
    rdD p s F (tau p s (pa F) q) = (F q.1).disk q.2 := by
  have H : ∃ d, ∃ q' ∈ Jm (pa F), tau p s (pa F) q' = tau p s (pa F) q ∧ (F q'.1).disk q'.2 = d := ⟨_, q, hq, rfl, rfl⟩
  unfold rdD
  rw [dite_eq_left H]
  obtain ⟨q', hq', h1, h2⟩ := H.choose_spec
  rw [← h2]
  have h3 : (⟨q', hq'⟩ : Jm (pa F)) = ⟨q, hq⟩ := (times_bij h).1 (Subtype.ext h1)
  rw [show q' = q from congrArg Subtype.val h3]

theorem rdD_off {y : ℝ≥0 → ℝ} (h : tsl p s (pa F) = markMeasure (jumps y) (jump y)) {u : ℝ≥0} (hu : u ∉ jumps y) : rdD p s F u = default :=
  dite_eq_right fun ⟨_, _, hq, h1, _⟩ => hu (h1 ▸ times_mem h hq)

/-! ## The reading -/

/-- The forest with the disks of `F` at their times. -/
def asm (s : Side) (hA : GoodSet γ A) (F : (s : Side) → Forest γ s) : Forest γ s :=
  if h : tsl (pIdx γ) s (pa F) ∈ A then ⟨pth γ (tsl (pIdx γ) s (pa F)), rdD (pIdx γ) s F, fun _ hv => rdD_off (hA.2 _ h).2 hv⟩ else default

/-- The list of the times and the disks. -/
def dl (p : ℝ) (s : Side) (F : (s : Side) → Forest γ s) : Measure (ℝ≥0 × RDisk γ) :=
  Measure.sum fun q : Jm (pa F) => Measure.dirac (tau p s (pa F) q, (F q.1.1).disk q.1.2)

theorem dl_eq {y : ℝ≥0 → ℝ} (h : tsl p s (pa F) = markMeasure (jumps y) (jump y)) : markMeasure (jumps y) (rdD p s F) = dl p s F := by
  refine Measure.ext fun B hB => ?_
  rw [markMeasure, dl, Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← (Equiv.ofBijective _ (times_bij h)).tsum_eq]
  refine tsum_congr fun q => ?_
  show Measure.dirac (tau p s (pa F) q, rdD p s F (tau p s (pa F) q)) B = _
  rw [rdD_at h q.2]

section Meas
variable {α : Type} [MeasurableSpace α] {R : RDisk γ → ℝ≥0∞} {G : α → (s : Side) → Forest γ s}

theorem fam (hG : ∀ e, Measurable fun a => G a e) (hf : ∀ a e, Fit R (G a e)) : Fam fun a => pa (G a) :=
  ⟨fun e u => (measurable_path u).comp (hG e), fun a e => (hf a e).1⟩

theorem measurable_dl (hR : Measurable R) (hG : ∀ e, Measurable fun a => G a e) (hf : ∀ a e, Fit R (G a e)) (p : ℝ) (s : Side) :
    Measurable fun a => dl p s (G a) := by
  choose κ hκ hκM using fun e => exists_ker (measurable_marks.comp (hG e)) (measurable_band hR)
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  have ht : ∀ e, MeasurableSet {y : α × ℝ≥0 × RDisk γ | (tau p s (pa (G y.1)) (e, y.2.1), y.2.2) ∈ B} := fun e =>
    ((((fam hG hf).comp measurable_fst).tau p s e measurable_snd.fst).prodMk measurable_snd.snd) hB
  have h : ∀ a, dl p s (G a) B = ∑' e : Side, κ e a (Prod.mk a ⁻¹' {y : α × ℝ≥0 × RDisk γ | (tau p s (pa (G y.1)) (e, y.2.1), y.2.2) ∈ B}) := fun a => by
    let φ : (Σ e : Side, jumps (G a e).path) ≃ Jm (pa (G a)) :=
      ⟨fun z => ⟨(z.1, z.2.1), z.2.2⟩, fun q => ⟨q.1.1, q.1.2, q.2⟩, fun _ => rfl, fun _ => rfl⟩
    rw [dl, Measure.sum_apply _ hB, ← φ.tsum_eq, ENNReal.tsum_sigma']
    refine tsum_congr fun e => ?_
    have hm := measurable_prodMk_left (x := a) (ht e)
    rw [hκM e a fun n => (hf a e).fin hR n]
    show _ = markMeasure (jumps (G a e).path) (G a e).disk _
    rw [markMeasure, Measure.sum_apply _ hm]
    refine tsum_congr fun v => ?_
    rw [Measure.dirac_apply' _ hB, Measure.dirac_apply' _ hm]
    rfl
  simp only [h]
  exact Measurable.tsum fun e => have := hκ e; Kernel.measurable_kernel_prodMk_left (ht e)

/-- **The reading is Borel.** -/
theorem measurable_asm (hR : Measurable R) (hG : ∀ e, Measurable fun a => G a e) (hf : ∀ a e, Fit R (G a e)) (hA : GoodSet γ A) :
    Measurable fun a => asm s hA (G a) := by
  refine measurable_comap_iff.2 ?_
  have hK := (fam hG hf).tsl (pIdx γ) s
  have hB : MeasurableSet {a | tsl (pIdx γ) s (pa (G a)) ∈ A} := hK hA.1
  have hm : Measurable fun a => if a ∈ {a | tsl (pIdx γ) s (pa (G a)) ∈ A} then ((pth γ (tsl (pIdx γ) s (pa (G a))), dl (pIdx γ) s (G a)), True) else
      (((default : Forest γ s).path, markMeasure (jumps (default : Forest γ s).path) (default : Forest γ s).disk), IsCadlag (default : Forest γ s).path) :=
    Measurable.ite hB ((((measurable_pth γ).comp hK).prodMk (measurable_dl hR hG hf _ s)).prodMk measurable_const) measurable_const
  refine Eq.mpr (congrArg Measurable (funext fun a => ?_)) hm
  show (((asm s hA (G a)).path, markMeasure (jumps (asm s hA (G a)).path) (asm s hA (G a)).disk), IsCadlag (asm s hA (G a)).path) = _
  by_cases h : tsl (pIdx γ) s (pa (G a)) ∈ A
  · have h1 : asm s hA (G a) = ⟨pth γ (tsl (pIdx γ) s (pa (G a))), rdD (pIdx γ) s (G a), fun _ hv => rdD_off (hA.2 _ h).2 hv⟩ := dite_eq_left h
    rw [ite_eq_left (show a ∈ {a | tsl (pIdx γ) s (pa (G a)) ∈ A} from h), h1]
    show ((_, markMeasure (jumps (pth γ (tsl (pIdx γ) s (pa (G a))))) (rdD (pIdx γ) s (G a))), IsCadlag (pth γ (tsl (pIdx γ) s (pa (G a))))) = _
    rw [dl_eq (hA.2 _ h).2]
    exact congrArg _ (eq_true (hA.2 _ h).1)
  · rw [ite_eq_right (show a ∉ {a | tsl (pIdx γ) s (pa (G a)) ∈ A} from h), show asm s hA (G a) = default from dite_eq_right h]

end Meas

/-! ## The reading depends on the disks and their order only -/

theorem asm_congr (hA : GoodSet γ A) {T : Dsk → Dsk} (hT : BijOn T (Jm (pa F)) (Jm (pa F')))
    (h1 : ∀ q ∈ Jm (pa F), (F q.1).disk q.2 = (F' (T q).1).disk (T q).2 ∧ siz (pa F) q = siz (pa F') (T q))
    (h2 : ∀ q ∈ Jm (pa F), ∀ q' ∈ Jm (pa F), Bf s (pa F) q q' ↔ Bf s (pa F') (T q) (T q')) : asm s hA F = asm s hA F' := by
  let E : Jm (pa F) ≃ Jm (pa F') := Equiv.ofBijective _ hT.bijective
  have hE : ∀ q : Jm (pa F), (E q : Dsk) = T q := fun _ => rfl
  have ht : ∀ p, ∀ q ∈ Jm (pa F), tau p s (pa F') (T q) = tau p s (pa F) q := fun p q hq => by
    unfold tau
    congr 2
    funext n
    unfold cnt
    rw [← E.tsum_eq]
    congr 1
    refine tsum_congr fun q' => ?_
    simp only [hE, ← h2 q' q'.2 q hq, hT.injOn.eq_iff q'.2 hq, (h1 q' q'.2).2]
  have hl : tsl (pIdx γ) s (pa F) = tsl (pIdx γ) s (pa F') := by
    refine Measure.ext fun B hB => ?_
    rw [tsl, tsl, Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← E.tsum_eq]
    refine tsum_congr fun q => ?_
    rw [hE, ht _ q q.2, (h1 q q.2).2]
  have hr : rdD (pIdx γ) s F = rdD (pIdx γ) s F' := by
    funext u
    have h3 : (fun d => ∃ q ∈ Jm (pa F), tau (pIdx γ) s (pa F) q = u ∧ (F q.1).disk q.2 = d) =
        fun d => ∃ q ∈ Jm (pa F'), tau (pIdx γ) s (pa F') q = u ∧ (F' q.1).disk q.2 = d := by
      funext d
      refine propext ⟨?_, ?_⟩
      · rintro ⟨q, hq, h4, h5⟩
        exact ⟨T q, hT.mapsTo hq, by rw [ht _ q hq, h4], by rw [← (h1 q hq).1, h5]⟩
      · rintro ⟨q', hq', h4, h5⟩
        obtain ⟨q, hq, rfl⟩ := hT.surjOn hq'
        exact ⟨q, hq, by rw [← ht _ q hq, h4], by rw [(h1 q hq).1, h5]⟩
    unfold rdD
    simp only [h3]
  unfold asm
  simp only [hl, hr]

end MoT.S27OB
