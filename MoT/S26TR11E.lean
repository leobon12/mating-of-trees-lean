import MoT.S26TR11Def
import MoT.S12E1C
import MoT.S26TR7C
import MoT.S33M1B

/-!
# 26.Tr11, part E: the relation `Tm` is Borel
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric IGBlueprint
open scoped ENNReal NNReal unitInterval

namespace MoT.S26TR11

open MoT.Sfc MoT.Sk26 MoT.Lev MoT.Pf.S24_N10

/-- "There is a `t` in a closed and in an open set" is a Borel condition, if `t` runs over a σ-compact space. -/
theorem meas_ex {X T : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace T] [TopologicalSpace.MetrizableSpace T] [SigmaCompactSpace T] {C O : Set (X × T)} (hC : IsClosed C) (hO : IsOpen O) :
    MeasurableSet {x | ∃ t, (x, t) ∈ C ∧ (x, t) ∈ O} := by
  have e : {x | ∃ t, (x, t) ∈ C ∧ (x, t) ∈ O} = ⋃ n, {x | ∃ k : compactCovering T n, (x, (k : T)) ∈ C ∧ (x, (k : T)) ∈ O} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨t, h⟩
      obtain ⟨n, hn⟩ := exists_mem_compactCovering t
      exact ⟨n, ⟨t, hn⟩, h⟩
    · rintro ⟨n, k, h⟩; exact ⟨k, h⟩
  rw [e]
  refine MeasurableSet.iUnion fun n => ?_
  have : CompactSpace (compactCovering T n) := isCompact_iff_compactSpace.1 (isCompact_compactCovering T n)
  have hc : Continuous fun q : X × compactCovering T n => (q.1, (q.2 : T)) := by fun_prop
  exact S26TR7.meas_proj (hC.preimage hc) (hO.preimage hc)

/-- The holomorphic maps are a closed set. -/
theorem closed_hol : IsClosed {G : C(HH, ℂ) | DifferentiableOn ℂ (out G) {z | 0 < z.im}} := by
  refine IsSeqClosed.isClosed fun G G₀ hG hl => ?_
  have h1 := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 hl
  have h2 : TendstoLocallyUniformlyOn (fun n => out (G n)) (out G₀) atTop {z | 0 < z.im} := by
    rw [tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe]
    have e : ∀ G : C(HH, ℂ), out G ∘ ((↑) : HH → ℂ) = G := fun G => funext fun z => dite_eq_left z.2
    have e' : (fun (n : ℕ) (z : HH) => out (G n) z) = fun n z => G n z := funext fun n => e (G n)
    rw [e, e']; exact h1
  exact h2.differentiableOn (Eventually.of_forall hG) (isOpen_lt continuous_const Complex.continuous_im)

abbrev Rel : Type := Dt × Sol

theorem meas_tm : MeasurableSet {x : Rel | Tm x.1 x.2} := by
  have hhalf : IsOpen half := S26TR7.isOpen_half
  have cβ : ∀ {T : Type} [TopologicalSpace T] {f : Rel × T → ℝ≥0}, Continuous f → Continuous fun q : Rel × T => q.1.2.2 (f q) := fun {T} _ f hf =>
    (by fun_prop : Continuous fun q : Sol × ℝ≥0 => q.1.2 q.2).comp ((by fun_prop : Continuous fun q : Rel × T => q.1.2).prodMk hf)
  have cc : ∀ {T : Type} [TopologicalSpace T] {f : Rel × T → ℝ}, Continuous f → Continuous fun q : Rel × T => q.1.1.1 (f q) := fun {T} _ f hf =>
    (by fun_prop : Continuous fun q : Dt × ℝ => q.1.1 q.2).comp ((by fun_prop : Continuous fun q : Rel × T => q.1.1).prodMk hf)
  have cG : ∀ {T : Type} [TopologicalSpace T] {f : Rel × T → HH}, Continuous f → Continuous fun q : Rel × T => q.1.2.1 (f q) := fun {T} _ f hf =>
    (by fun_prop : Continuous fun q : Sol × HH => q.1.1 q.2).comp ((by fun_prop : Continuous fun q : Rel × T => q.1.2).prodMk hf)
  have cp : Continuous fun z : HH => (pt (z : ℂ) : Sph) := OnePoint.continuous_coe.comp continuous_subtype_val
  have hL : Continuous fun x : Rel => x.1.2.2.toNNReal := continuous_real_toNNReal.comp (by fun_prop)
  have h1 : MeasurableSet {x : Rel | 0 < x.1.2.2} := measurableSet_lt measurable_const (by fun_prop : Continuous fun x : Rel => x.1.2.2).measurable
  have h2 : MeasurableSet {x : Rel | DifferentiableOn ℂ (out x.2.1) {z | 0 < z.im}} :=
    (closed_hol.preimage (by fun_prop : Continuous fun x : Rel => x.2.1)).measurableSet
  have h3 : MeasurableSet {x : Rel | Function.Injective x.2.1} := by
    have h := meas_ex (X := Rel) (T := HH × HH) (C := {q | q.1.2.1 q.2.1 = q.1.2.1 q.2.2}) (O := {q | q.2.1 ≠ q.2.2})
      (isClosed_eq (cG (by fun_prop)) (cG (by fun_prop))) (isOpen_ne_fun (by fun_prop) (by fun_prop))
    convert h.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, Prod.forall, not_and, not_not, Function.Injective]
  have h4 : MeasurableSet {x : Rel | ∀ u, x.2.2 u ∈ closure half} := by
    simp only [ofPred_forall]
    exact (isClosed_iInter fun u => isClosed_closure.preimage (by fun_prop : Continuous fun x : Rel => x.2.2 u)).measurableSet
  have h5 : MeasurableSet {x : Rel | x.2.2 0 = pole} :=
    (isClosed_eq (by fun_prop : Continuous fun x : Rel => x.2.2 0) continuous_const).measurableSet
  have ev : ∀ {f : Rel → ℝ≥0}, Continuous f → Continuous fun x : Rel => x.2.2 (f x) := fun {f} hf =>
    (by fun_prop : Continuous fun q : Sol × ℝ≥0 => q.1.2 q.2).comp ((by fun_prop : Continuous fun x : Rel => x.2).prodMk hf)
  have h6 : MeasurableSet {x : Rel | ∀ u : ℝ≥0, x.2.2 (x.1.2.2.toNNReal + u) = x.2.2 x.1.2.2.toNNReal} := by
    simp only [ofPred_forall]
    exact (isClosed_iInter fun u => isClosed_eq (ev (by fun_prop)) (ev hL)).measurableSet
  have h7 : MeasurableSet {x : Rel | ∀ n, ∃ u : ℝ≥0, (u : ℝ) ≤ x.1.2.2 ∧ x.2.2 u = pt (TopologicalSpace.denseSeq HH n : ℂ)} := by
    simp only [ofPred_forall]
    refine MeasurableSet.iInter fun n => ?_
    have h := meas_ex (X := Rel) (T := ℝ≥0) (C := {q | (q.2 : ℝ) ≤ q.1.1.2.2} ∩ {q | q.1.2.2 q.2 = pt (TopologicalSpace.denseSeq HH n : ℂ)}) (O := univ)
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (cβ (by fun_prop)) continuous_const)) isOpen_univ
    convert h using 1
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_univ, and_true]
  have h8 : MeasurableSet {x : Rel | ∀ (u : ℝ≥0) (z : HH), (u : ℝ) ≤ x.1.2.2 → x.2.2 u = pt (z : ℂ) → x.2.1 z = x.1.1 (x.1.2.1 + u)} := by
    have h := meas_ex (X := Rel) (T := ℝ≥0 × HH) (C := {q | (q.2.1 : ℝ) ≤ q.1.1.2.2} ∩ {q | q.1.2.2 q.2.1 = pt (q.2.2 : ℂ)})
      (O := {q | q.1.2.1 q.2.2 ≠ q.1.1.1 (q.1.1.2.1 + q.2.1)})
      ((isClosed_le (by fun_prop) (by fun_prop)).inter (isClosed_eq (cβ (by fun_prop)) (cp.comp (by fun_prop))))
      (isOpen_ne_fun (cG (by fun_prop)) (cc (by fun_prop)))
    convert h.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, Prod.forall, not_and, not_not, mem_inter_iff, and_imp, ne_eq]
  have h9 : MeasurableSet {x : Rel | ∀ (u : ℝ≥0) (r : ℝ), 0 < r → (u : ℝ) ≤ x.1.2.2 →
      (∀ k : closedBall (0 : ℂ) 1, ∃ v : I, x.1.1 (x.1.2.1 + v * x.1.2.2) = x.1.1 (x.1.2.1 + u) + r * k) → x.2.2 u ∈ half} := by
    have hK : IsClosed {q : Rel × ℝ≥0 × ℝ | ∀ k : closedBall (0 : ℂ) 1, ∃ v : I, q.1.1.1 (q.1.1.2.1 + v * q.1.1.2.2) = q.1.1.1 (q.1.1.2.1 + q.2.1) + q.2.2 * k} := by
      simp only [ofPred_forall]
      refine isClosed_iInter fun k => S26TR7.closed_proj
        (C := {p : (Rel × ℝ≥0 × ℝ) × I | p.1.1.1.1 (p.1.1.1.2.1 + p.2 * p.1.1.1.2.2) = p.1.1.1.1 (p.1.1.1.2.1 + p.1.2.1) + p.1.2.2 * k}) ?_
      have c1 : ∀ {f : (Rel × ℝ≥0 × ℝ) × I → ℝ}, Continuous f → Continuous fun p : (Rel × ℝ≥0 × ℝ) × I => p.1.1.1.1 (f p) := fun {f} hf =>
        (by fun_prop : Continuous fun q : Dt × ℝ => q.1.1 q.2).comp ((by fun_prop : Continuous fun p : (Rel × ℝ≥0 × ℝ) × I => p.1.1.1).prodMk hf)
      exact isClosed_eq (c1 (by fun_prop)) ((c1 (by fun_prop)).add (by fun_prop))
    have h := meas_ex (X := Rel) (T := ℝ≥0 × ℝ) (C := ({q | (q.2.1 : ℝ) ≤ q.1.1.2.2} ∩ {q | ∀ k : closedBall (0 : ℂ) 1, ∃ v : I,
        q.1.1.1 (q.1.1.2.1 + v * q.1.1.2.2) = q.1.1.1 (q.1.1.2.1 + q.2.1) + q.2.2 * k}) ∩ {q | q.1.2.2 q.2.1 ∈ halfᶜ})
      (O := {q | 0 < q.2.2}) (((isClosed_le (by fun_prop) (by fun_prop)).inter hK).inter
        (hhalf.isClosed_compl.preimage (cβ (by fun_prop)))) (isOpen_lt (by fun_prop) (by fun_prop))
    convert h.compl using 1
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, not_exists, Prod.forall, not_and, mem_inter_iff, not_lt, and_imp]
    constructor
    · intro H u r h1 h2 h3
      by_contra hr
      exact h3 (H u r (not_le.1 hr) h1 h2)
    · intro H u r hr h1 h2
      by_contra h3
      exact absurd (H u r h1 h2 h3) (not_le.2 hr)
  have mβ : Measurable fun q : Rel × ℝ≥0 => q.1.2.2 q.2 := (cβ continuous_snd).measurable
  have mle : MeasurableSet {q : Rel × ℝ≥0 | q.2 ≤ q.1.1.2.2.toNNReal} :=
    measurableSet_le measurable_snd (hL.measurable.comp measurable_fst)
  have h10 : MeasurableSet {x : Rel | leb {u : ℝ≥0 | u ≤ x.1.2.2.toNNReal ∧ x.2.2 u ∉ half} = 0} :=
    measurable_measure_prodMk_left (ν := leb) (mle.inter (mβ hhalf.measurableSet.compl)) (measurableSet_singleton 0)
  have h11 : MeasurableSet {x : Rel | IsBalanced (S26TR7.occ x.1.2.2.toNNReal x.2.2)} :=
    S26TR7.meas_bal.preimage (((measurable_const (a := (0 : C(ℝ≥0, ℝ × ℝ)))).prodMk hL.measurable).prodMk
      (by fun_prop : Continuous fun x : Rel => x.2.2).measurable)
  convert h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter (h7.inter (h8.inter (h9.inter (h10.inter h11))))))))) using 1
  ext x
  exact ⟨fun h => ⟨h.pos, h.hol, h.inj, h.mem, h.zero, h.stop, h.onto, h.lift, h.inner, h.bdry, h.bal⟩,
    fun ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩ => ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11⟩⟩

end MoT.S26TR11
