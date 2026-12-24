import MoT.S33M3A
import MoT.S33M3B

/-!
# 33.M3, part D: a record together with its passage times

`enr p a ρ` is the point measure of the points of `ρ`, each with the passage times at all rational fractions of its size, and one more point
for the duration and the passages of the line. `rfl' p a ρ` is the same for the record read backwards, as it should be. `dec` forgets.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33M3

open MoT.Lev MoT.Pf.S27_F1 MoT.S32L6C

/-- The rational fractions in `[0,1)`. -/
abbrev Qu : Type := {r : ℚ // 0 ≤ r ∧ r < 1}

/-- A time, and times indexed by the fractions. -/
abbrev Vp : Type := ℝ≥0 × (Qu → ℝ≥0)

variable {𝓓 : Type*} [MeasurableSpace 𝓓] {p a : ℝ}

/-- What does not move: the line, or a size with its mark. -/
abbrev Cp (𝓓 : Type*) : Type _ := Unit ⊕ (ℝ × 𝓓)

def szA (s : ℝ≥0 × ℝ × 𝓓) : ℝ := s.2.1
def szC : Cp 𝓓 → ℝ := Sum.elim (fun _ => 2) Prod.fst

theorem measurable_szA : Measurable (szA : ℝ≥0 × ℝ × 𝓓 → ℝ) := measurable_fst.comp measurable_snd
theorem measurable_szC : Measurable (szC : Cp 𝓓 → ℝ) := measurable_const.sumElim measurable_fst

/-- The point of the line, and one point for each point of the record. -/
def root (A : Rcd 𝓓 → Vp) (B : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) → Vp) (ρ : Rcd 𝓓) : Measure (Vp × Cp 𝓓) :=
  Measure.dirac (A ρ, Sum.inl ()) + kmap measurable_szA (fun s => (B (ρ, s), Sum.inr s.2)) ρ.2

theorem measurable_root {A : Rcd 𝓓 → Vp} {B : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) → Vp} (hA : Measurable A) (hB : Measurable B) :
    Measurable (root A B) := by
  refine Measure.measurable_of_measurable_coe _ fun E hE => ?_
  have h1 : Measurable fun ρ : Rcd 𝓓 => (Measure.dirac (A ρ, (Sum.inl () : Cp 𝓓)) : Measure (Vp × Cp 𝓓)) :=
    Measure.measurable_dirac.comp (hA.prodMk measurable_const)
  have h2 := measurable_kmap (X := Rcd 𝓓) (measurable_szA (𝓓 := 𝓓)) measurable_snd (G := fun x => (B x, (Sum.inr x.2.2 : Cp 𝓓)))
    (hB.prodMk (measurable_inr.comp (measurable_snd.comp measurable_snd)))
  exact ((Measure.measurable_coe hE).comp h1).add ((Measure.measurable_coe hE).comp h2)

/-- A point measure with a point for the line. -/
def rep {I : Type*} (v : Vp) (w : I → Vp) (c : I → ℝ × 𝓓) : Measure (Vp × Cp 𝓓) :=
  Measure.sum fun i : Option I => Measure.dirac (i.elim v w, (i.elim (Sum.inl ()) fun i => Sum.inr (c i) : Cp 𝓓))

theorem rep_eq {I : Type*} (v : Vp) (w : I → Vp) (c : I → ℝ × 𝓓) :
    rep v w c = Measure.dirac (v, Sum.inl ()) + Measure.sum fun i => Measure.dirac (w i, Sum.inr (c i)) := by
  refine Measure.ext fun E hE => ?_
  rw [rep, Measure.add_apply, Measure.sum_apply _ hE, Measure.sum_apply _ hE, ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  rw [← (Option.some_injective I).tsum_eq]
  · exact tsum_congr fun i => ite_eq_right (by simp)
  · rintro (_ | i) hi
    · simp at hi
    · exact ⟨i, rfl⟩

/-- The point measure of a family of points. -/
def pts {I : Type*} (s : I → ℝ≥0) (c : I → ℝ × 𝓓) : Measure (ℝ≥0 × ℝ × 𝓓) := Measure.sum fun i => Measure.dirac (s i, c i)

/-- Positive sizes, finitely many above each positive size. -/
def Fam {I : Type*} (c : I → ℝ × 𝓓) : Prop := (∀ i, 0 < (c i).1) ∧ ∀ δ : ℝ, 0 < δ → {i | δ < (c i).1}.Finite

omit [MeasurableSpace 𝓓] in
theorem Fam.option {I : Type*} {c : I → ℝ × 𝓓} (h : Fam c) :
    (∀ i : Option I, 0 < szC (i.elim (Sum.inl ()) fun i => Sum.inr (c i) : Cp 𝓓)) ∧
      ∀ δ : ℝ, 0 < δ → {i : Option I | δ < szC (i.elim (Sum.inl ()) fun i => Sum.inr (c i) : Cp 𝓓)}.Finite := by
  refine ⟨?_, fun δ hδ => ?_⟩
  · rintro (_ | i)
    · exact two_pos
    · exact h.1 i
  · refine (((h.2 δ hδ).image some).insert none).subset ?_
    rintro (_ | i) hi
    · exact Or.inl rfl
    · exact Or.inr ⟨i, hi, rfl⟩

theorem Fam.bands {I : Type*} {c : I → ℝ × 𝓓} (h : Fam c) (s : I → ℝ≥0) (j : ℕ) : pts s c (Bd szA j) ≠ ⊤ := by
  have hB := measurableSet_Bd (measurable_szA (𝓓 := 𝓓)) j
  have hsub : ∃ t : Finset I, ∀ i ∉ t, (s i, c i) ∉ Bd (szA (𝓓 := 𝓓)) j := by
    rcases j with _ | j
    · exact ⟨∅, fun i _ hi => absurd (h.1 i) (not_lt.2 hi)⟩
    · exact ⟨(h.2 _ (lev_pos j)).toFinset, fun i hi hi' => hi ((h.2 _ (lev_pos j)).mem_toFinset.2 hi'.1)⟩
  obtain ⟨t, ht⟩ := hsub
  rw [pts, Measure.sum_apply _ hB, tsum_eq_sum (s := t) fun i hi => by
    rw [Measure.dirac_apply' _ hB, indicator_of_notMem (ht i hi)]]
  exact (ENNReal.sum_lt_top.2 fun i _ => measure_lt_top _ _).ne

theorem map_pts {I T : Type*} [MeasurableSpace T] {g : ℝ≥0 × ℝ × 𝓓 → T} (hg : Measurable g) (s : I → ℝ≥0) (c : I → ℝ × 𝓓) :
    (pts s c).map g = Measure.sum fun i => Measure.dirac (g (s i, c i)) := by
  rw [pts, Measure.map_sum hg.aemeasurable]
  exact congrArg _ (funext fun i => Measure.map_dirac' hg _)

/-- The enlarged record of a point measure. -/
theorem root_pts {I : Type*} {A : Rcd 𝓓 → Vp} {B : Rcd 𝓓 × (ℝ≥0 × ℝ × 𝓓) → Vp} (hB : Measurable B) {d : ℝ≥0} {s : I → ℝ≥0}
    {c : I → ℝ × 𝓓} (h : Fam c) : root A B (d, pts s c) = rep (A (d, pts s c)) (fun i => B ((d, pts s c), s i, c i)) c := by
  have hg : Measurable fun x : ℝ≥0 × ℝ × 𝓓 => (B ((d, pts s c), x), (Sum.inr x.2 : Cp 𝓓)) :=
    (hB.comp measurable_prodMk_left).prodMk (measurable_inr.comp measurable_snd)
  rw [root, rep_eq, kmap_eq _ hg (h.bands s)]
  exact congrArg _ (map_pts hg s c)

/-! ## Forgetting the passage times -/

variable [Nonempty 𝓓]

/-- The size and the mark of a point (junk for the point of the line). -/
def rgt : Cp 𝓓 → ℝ × 𝓓 := Sum.elim (fun _ => Classical.arbitrary _) id

theorem measurable_rgt : Measurable (rgt : Cp 𝓓 → ℝ × 𝓓) := measurable_const.sumElim measurable_id

/-- The record inside an enlarged record. -/
def dec (M : Measure (Vp × Cp 𝓓)) : Rcd 𝓓 :=
  ((∫⁻ x, (range Sum.inl).indicator 1 x.2 * (x.1.1 : ℝ≥0∞) ∂M).toNNReal,
    (M.restrict (univ ×ˢ range Sum.inr)).map fun x => (x.1.1, rgt x.2))

theorem measurable_dec : Measurable (dec : Measure (Vp × Cp 𝓓) → Rcd 𝓓) := by
  refine Measurable.prodMk ?_ ?_
  · refine ENNReal.measurable_toNNReal.comp (Measure.measurable_lintegral ?_)
    exact ((measurable_one.indicator measurableSet_range_inl).comp measurable_snd).mul (by fun_prop)
  · exact (Measure.measurable_map _ ((by fun_prop : Measurable fun x : Vp × Cp 𝓓 => x.1.1).prodMk (measurable_rgt.comp measurable_snd))).comp
      (MoT.POIA.measurable_restr (MeasurableSet.univ.prod measurableSet_range_inr))

theorem dec_rep {I : Type*} (v : Vp) (w : I → Vp) (c : I → ℝ × 𝓓) : dec (rep v w c) = (v.1, pts (fun i => (w i).1) c) := by
  have hm : Measurable fun x : Vp × Cp 𝓓 => (range Sum.inl).indicator 1 x.2 * (x.1.1 : ℝ≥0∞) :=
    ((measurable_one.indicator measurableSet_range_inl).comp measurable_snd).mul (by fun_prop)
  have hS : MeasurableSet (univ ×ˢ range Sum.inr : Set (Vp × Cp 𝓓)) := MeasurableSet.univ.prod measurableSet_range_inr
  have hf : Measurable fun x : Vp × Cp 𝓓 => (x.1.1, rgt x.2) :=
    (by fun_prop : Measurable fun x : Vp × Cp 𝓓 => x.1.1).prodMk (measurable_rgt.comp measurable_snd)
  refine Prod.ext ?_ ?_
  · show ENNReal.toNNReal _ = _
    rw [rep_eq, lintegral_add_measure, lintegral_dirac' _ hm, lintegral_sum_measure]
    simp only [lintegral_dirac' _ hm]
    simp
  · show Measure.map _ _ = _
    rw [rep_eq, Measure.restrict_add, restrict_dirac' hS, ite_eq_right (by simp), zero_add, Measure.restrict_sum _ hS, pts,
      Measure.map_sum hf.aemeasurable]
    refine congrArg _ (funext fun i => ?_)
    rw [restrict_dirac' hS, ite_eq_left (by simp), Measure.map_dirac' hf]
    rfl

end MoT.S33M3
