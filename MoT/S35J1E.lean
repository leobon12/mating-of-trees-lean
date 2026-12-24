import MoT.S35J1C
import MoT.S35J1D
import MoT.S35S1
import MoT.Sk33Join

/-!
# 35.J1, part E: one side of the figure on the product space

The figure is realized on the space of its law, `figLaw`. There 35.S1 is applied to each side: the half-axis `t ≥ 0` is a function of the
upper surface (33.2), the half-axis `t < 0` one of the lower forest (27.L1).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J1

open MoT.Sk35

variable {γ : ℝ}

/-! ## The product space -/

/-- The law of the upper surface with its chord. -/
def baseLaw (γ : ℝ) : Measure (HField × Curve) := (thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0)

/-- The law of the two lower forests. -/
def lowLaw (γ : ℝ) : Measure (For.Forest γ Side.left.opp × For.Forest γ Side.right.opp) :=
  (For.forestLaw γ Side.left.opp).prod (For.forestLaw γ Side.right.opp)

instance : IsProbabilityMeasure (lowLaw γ) := by unfold lowLaw; infer_instance

/-- The law of the figure. -/
def figLaw (γ : ℝ) : Measure (Fig γ) := (baseLaw γ).prod (lowLaw γ)

theorem prob_base (hγ : Zip.Range γ) : IsProbabilityMeasure (baseLaw γ) := by
  have := Zip.isProb_chord (show 0 < Zip.ctr γ by linarith [(Zip.ctr_range hγ).1])
  unfold baseLaw; infer_instance

theorem prob_fig (hγ : Zip.Range γ) : IsProbabilityMeasure (figLaw γ) := by
  have := prob_base hγ
  unfold figLaw; infer_instance

theorem base_setting (hγ : Zip.Range γ) : Zip.Setting γ (baseLaw γ) Prod.fst Prod.snd :=
  ⟨prob_base hγ, measurable_id.aemeasurable, Measure.map_id⟩

theorem fig_setting (hγ : Zip.Range γ) : Zip.Setting γ (figLaw γ) (fun q => q.1.1) fun q => q.1.2 := by
  have := prob_base hγ
  exact ⟨prob_fig hγ, (IsProj.fst (baseLaw γ) (lowLaw γ)).law⟩

/-- A lower forest. -/
def lowOf : (e : Side) → For.Forest γ Side.left.opp × For.Forest γ Side.right.opp → For.Forest γ e.opp
  | .left => fun p => p.1
  | .right => fun p => p.2

theorem low_eq (q : Fig γ) (e : Side) : q.low e = lowOf e q.2 := by cases e <;> rfl

theorem proj_lowOf (e : Side) : IsProj (lowLaw γ) (lowOf e) (For.forestLaw γ e.opp) := by
  cases e
  · exact IsProj.fst _ _
  · exact IsProj.snd _ _

theorem proj_low (hγ : Zip.Range γ) (e : Side) : IsProj (figLaw γ) (fun q => q.low e) (For.forestLaw γ e.opp) := by
  have := prob_base hγ
  simp only [low_eq]
  exact (IsProj.snd (baseLaw γ) (lowLaw γ)).comp (proj_lowOf e)

/-! ## The lists of the two halves -/

theorem range_mem (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Zip.sq_range hγ).1, hγ.2⟩

theorem meas_cut (hγ : Zip.Range γ) (e : Side) : AEMeasurable (fun x => Zip.cutList γ x e) (baseLaw γ) := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := MoT.Sk33.n33_2 hγ (base_setting hγ)
  cases e
  · exact measurable_fst.comp_aemeasurable h
  · exact measurable_snd.comp_aemeasurable h

theorem measurable_path {s : Side} : Measurable fun F : For.Forest γ s => F.path :=
  (measurable_fst.comp measurable_fst).comp
    (comap_measurable fun F : For.Forest γ s => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path))

/-- Path and list of a lower forest. -/
def lowPair (e : Side) (p : For.Forest γ Side.left.opp × For.Forest γ Side.right.opp) : (ℝ≥0 → ℝ) × Measure (ℝ≥0 × ℝ × For.RDisk γ) :=
  ((lowOf e p).path, Sk33.encList (lowOf e p))

theorem meas_low (hγ : Zip.Range γ) (e : Side) : AEMeasurable (lowPair (γ := γ) e) (lowLaw γ) := by
  have h : AEMeasurable (fun F : For.Forest γ e.opp => (F.path, Sk33.encList F)) (For.forestLaw γ e.opp) :=
    measurable_path.aemeasurable.prodMk (MoT.S33P3B.side_law hγ e.opp).aemeasurable_snd
  have hl := (proj_lowOf (γ := γ) e).law
  rw [← hl.2] at h
  exact h.comp_aemeasurable hl.1

/-! ## One side -/

/-- What 35.S1 gives for one side, with the lists of 33.2. -/
structure SideFacts (γ : ℝ) (e : Side) : Prop where
  path : ∀ᵐ q ∂figLaw γ, (q.code e).path 0 = 0 ∧ IsCadlag (q.code e).path ∧ ∀ r m : ℝ, ∃ v < r, (q.code e).path v < m
  jump : ∀ t : ℝ, ∀ᵐ q ∂figLaw γ, Lev.jump (q.code e).path t = 0
  law : ∀ u : ℝ, IdentDistrib (fun q => (((q.code e).shift u).path, ((q.code e).shift u).list))
    (fun q => ((q.code e).path, (q.code e).list)) (figLaw γ) (figLaw γ)
  code : ∀ᵐ q ∂figLaw γ, codeMap γ (Zip.cutList γ q.1 e, lowPair e q.2) = ((q.code e).path, (q.code e).list)

theorem side_facts (hγ : Zip.Range γ) (e : Side) : SideFacts γ e := by
  have := prob_fig hγ
  have := prob_base hγ
  have hp : 1 < Zip.pIdx γ ∧ Zip.pIdx γ < 2 := (Zip.pIdx_eq hγ).2
  have hF := proj_low hγ e
  obtain ⟨a1, a2, a3, -⟩ := MoT.Sk33.n33_2 hγ (fig_setting hγ)
  have hY := a1 e
  have hX0 := MoT.S27FO.path_isPosStable (s := e.opp) hγ
  have hX : Lev.IsPosStable (Zip.pIdx γ) 1 (fun t (q : Fig γ) => (q.low e).path t) (figLaw γ) := posStable_comp hX0 hF.law
  have hDm := hF.marks (X := fun t F => F.path t) measurable_path (MoT.S27FO.disk_condIndep (s := e.opp) hγ)
  have hl : ∀ᵐ q ∂figLaw γ, Zip.cutList γ q.1 e = Lev.markMeasure {u | Lev.jump (Zip.netPath γ q.1 e) u < 0}
      fun u => (-Lev.jump (Zip.netPath γ q.1 e) u, Zip.markAt γ q.1 e u) := by
    filter_upwards [a2] with q hq using hq e
  have hcut : AEMeasurable (fun q : Fig γ => Zip.cutList γ q.1 e) (figLaw γ) := (meas_cut hγ e).comp_fst
  have hlow : AEMeasurable (fun q : Fig γ => lowPair e q.2) (figLaw γ) := (meas_low hγ e).comp_snd
  have hDmmeas : AEMeasurable (fun q : Fig γ => Sk33.encList (q.low e)) (figLaw γ) := by
    simp only [low_eq]
    exact measurable_snd.comp_aemeasurable hlow
  have hind : IndepFun (fun q : Fig γ => (Zip.netPath γ q.1 e, Lev.markMeasure {u | Lev.jump (Zip.netPath γ q.1 e) u < 0}
      fun u => (-Lev.jump (Zip.netPath γ q.1 e) u, Zip.markAt γ q.1 e u)))
      (fun q : Fig γ => ((q.low e).path, Sk33.encList (q.low e))) (figLaw γ) := by
    have h1 := (indepFun_prod₀ (meas_cut hγ e) (meas_low hγ e)).comp ((measurable_downPath γ).prodMk measurable_id) measurable_id
    refine h1.congr ?_ (ae_of_all _ fun q => ?_)
    · filter_upwards [hl] with q hq
      exact Prod.ext rfl hq
    · show lowPair e q.2 = ((Fig.low q e).path, Sk33.encList (Fig.low q e))
      rw [low_eq]; rfl
  obtain ⟨c1, c2, c3, -⟩ := MoT.S35S1.n35_S1 (P := figLaw γ) (diskKer (range_mem hγ)) hp (Y := fun t q => Zip.netPath γ q.1 e t)
    (Xm := fun t q => (q.low e).path t) hY hX (fun t q => Zip.markAt γ q.1 e t) (fun t q => (q.low e).disk t) (a3 e) hDm
    (hcut.congr hl) hDmmeas hind
  have hYc : ∀ᵐ q ∂figLaw γ, IsCadlag (Zip.netPath γ q.1 e) ∧ Zip.netPath γ q.1 e 0 = 0 := by
    filter_upwards [hY.cadlag, hY.zero] with q h1 h2
    refine ⟨?_, neg_eq_zero.1 h2⟩
    have h3 : Zip.netPath γ q.1 e = fun t => -Lev.path (fun u q => -Zip.netPath γ q.1 e u) q t := funext fun t => (neg_neg _).symm
    rw [h3]
    exact ⟨fun t => (h1.1 t).neg, fun t => by
      obtain ⟨l, hl⟩ := h1.2 t
      exact ⟨-l, hl.neg⟩⟩
  refine ⟨?_, c2, c3, ?_⟩
  · filter_upwards [c1.zero, c1.cadlag, hX.cadlag, MoT.Pf.S27_F3.f3_unbounded hp hX] with q h1 h2 h3 h4
    exact ⟨h1, h2, low_two h3 h4.2⟩
  · filter_upwards [hYc, hX.cadlag, hX.zero, hl] with q h1 h2 h3 h4
    have h5 := codeMap_eq (x := q.1) (F := q.low e) h2 h1.1 (h1.2.trans h3.symm) h4
    unfold lowPair
    rw [← low_eq]
    exact h5

/-! ## The two sides are independent -/

theorem indep_pairs (hγ : Zip.Range γ) :
    IndepFun (fun q : Fig γ => ((q.code .left).path, (q.code .left).list)) (fun q => ((q.code .right).path, (q.code .right).list))
      (figLaw γ) := by
  have := prob_base hγ
  obtain ⟨-, -, -, h, -⟩ := MoT.Sk33.n33_2 hγ (base_setting hγ)
  have g : IndepFun (lowPair (γ := γ) .left) (lowPair .right) (lowLaw γ) :=
    indepFun_prod₀ (X := fun F : For.Forest γ Side.left.opp => (F.path, Sk33.encList F))
      (Y := fun F : For.Forest γ Side.right.opp => (F.path, Sk33.encList F))
      (measurable_path.aemeasurable.prodMk (MoT.S33P3B.side_law hγ _).aemeasurable_snd)
      (measurable_path.aemeasurable.prodMk (MoT.S33P3B.side_law hγ _).aemeasurable_snd)
  exact ((indep_rect (meas_cut hγ .left) (meas_cut hγ .right) (meas_low hγ .left) (meas_low hγ .right) h g).comp
    (measurable_codeMap γ) (measurable_codeMap γ)).congr (side_facts hγ .left).code (side_facts hγ .right).code

end MoT.S35J1
