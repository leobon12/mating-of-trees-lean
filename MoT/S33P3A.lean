import MoT.S33P3AA
import MoT.S33P3AD

/-!
# Piece 33.P3a: the list of a side is a Borel function of the surfaces

Text: 47-orient.tex 243 to 297 (silent there).

Proof. The exterior: the lengths of a bead, taken as the essential supremum over all its charts, are Borel and exactly invariant functions of the
surface, right for good beads (part A); `S05M5.recd` lists the beads of a chain by a rational number in the glued interval of each, a Borel function of the
chain of surfaces. The forest: its marked jumps are an s-finite kernel, as the size of a jump is read from the disk (parts C and D). Passage times
are jointly Borel in path and level (part B).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3A

open MoT.For MoT.Zip MoT.Sk33 MoT.S05M5

variable {γ : ℝ} {e : Side}

/-- The object of an entry, with a value for empty entries. -/
def obD (r : RawChain (ℝ≥0∞ × RDisk γ)) (n : ℕ) : ℝ≥0∞ × RDisk γ := (r n).elim (0, default) Prod.snd

theorem obD_occ (r : RawChain (ℝ≥0∞ × RDisk γ)) (i : Occ r) : obD r i = ob r i := by unfold obD; rw [eq_some r i]; rfl

theorem measurable_obD (n : ℕ) : Measurable fun r : RawChain (ℝ≥0∞ × RDisk γ) => obD r n :=
  (S04J0.measurable_elim _ measurable_snd).comp (measurable_pi_apply n)

/-- The point of the list which the entry `n` of the list of beads gives. -/
def pt3 (R : RDisk γ → ℝ≥0∞) (r : RawChain (ℝ≥0∞ × RDisk γ)) (F : Forest γ e) (n : ℕ) : ℝ≥0 × ℝ × RDisk γ :=
  (if F ∈ cad γ e then Lev.lineTime F.path (lab r n + (obD r n).1.toReal) else 0, (R (obD r n).2).toReal, (obD r n).2)

theorem measurable_pt3 {R : RDisk γ → ℝ≥0∞} (hR : Measurable R) {E : Chain (Bead γ) → RawChain (ℝ≥0∞ × RDisk γ)} (hE : Measurable E) (n : ℕ) :
    Measurable fun q : Chain (Bead γ) × Forest γ e => pt3 R (E q.1) q.2 n := by
  have h1 : Measurable fun q : Chain (Bead γ) × Forest γ e => E q.1 := hE.comp measurable_fst
  have h2 := (measurable_obD n).comp h1
  have h3 := (measurable_lab n).comp h1
  exact ((measurable_lineTime measurable_path measurableSet_cad fun F h => h).comp (measurable_snd.prodMk (h3.add h2.fst.ennreal_toReal))).prodMk
    ((hR.comp h2.snd).ennreal_toReal.prodMk h2.snd)

/-- The exterior part of the list. -/
def beadPart (R : RDisk γ → ℝ≥0∞) (r : RawChain (ℝ≥0∞ × RDisk γ)) (F : Forest γ e) : Measure (ℝ≥0 × ℝ × RDisk γ) :=
  Measure.sum fun n => if (r n).isSome then Measure.dirac (pt3 R r F n) else 0

theorem measurable_beadPart {R : RDisk γ → ℝ≥0∞} (hR : Measurable R) {E : Chain (Bead γ) → RawChain (ℝ≥0∞ × RDisk γ)} (hE : Measurable E) :
    Measurable fun q : Chain (Bead γ) × Forest γ e => beadPart R (E q.1) q.2 := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [beadPart, Measure.sum_apply _ hB]
  refine Measurable.tsum fun n => ?_
  have h1 : Measurable fun q : Chain (Bead γ) × Forest γ e => if (E q.1 n).isSome then Measure.dirac (pt3 R (E q.1) q.2 n) else 0 :=
    Measurable.ite ((hE.comp measurable_fst) (measurableSet_occ n)) (Measure.measurable_dirac.comp (measurable_pt3 hR hE n)) measurable_const
  exact (Measure.measurable_coe hB).comp h1

theorem beadPart_eq (R : RDisk γ → ℝ≥0∞) (r : RawChain (ℝ≥0∞ × RDisk γ)) (F : Forest γ e) :
    beadPart R r F = Measure.sum fun j : Occ r => Measure.dirac (pt3 R r F j) := by
  ext B hB
  rw [beadPart, Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  have h : Function.support (fun n => (if (r n).isSome then Measure.dirac (pt3 R r F n) else 0 : Measure (ℝ≥0 × ℝ × RDisk γ)) B) ⊆ {n | (r n).isSome} := by
    intro n hn
    by_contra h
    exact hn (by simp only [show ¬ (r n).isSome from h]; simp)
  rw [← tsum_subtype_eq_of_support_subset h]
  exact tsum_congr fun j => by rw [ite_eq_left (show (r j).isSome from j.2)]

/-- **33.P3a.** One Borel map `G` gives, for every law of good exterior chains and the independent forest, the list by disconnection from the
chain of surfaces and the forest, for any embeddings and labels (47-orient.tex 243 to 297). -/
theorem side_list : ∀ {γ : ℝ} (hγ : Range γ) (e : Side),
    ∃ G : Chain (Bead γ) × For.Forest γ e → Measure (ℝ≥0 × ℝ × For.RDisk γ), Measurable G ∧
      ∀ μ : Measure (Chain (Bead γ)), GoodLaw γ e μ →
        ∀ᵐ q ∂μ.prod (For.forestLaw γ e), ∀ r, plainBeads γ r = q.1 → sideList γ e r q.2 = G q := by
  intro γ hγ e
  obtain ⟨R, hR, hR'⟩ := exists_perim γ
  obtain ⟨E, hE, hE'⟩ := exists_list γ e
  obtain ⟨hfit, G, hG, hG'⟩ := exists_circles (γ := γ) (e := e) hR
  refine ⟨fun q => G q.2 + beadPart R (E q.1) q.2, ?_, fun μ hμ => ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.add_apply]
    exact ((Measure.measurable_coe hB).comp (hG.comp measurable_snd)).add ((Measure.measurable_coe hB).comp (measurable_beadPart hR hE))
  have hP := hμ.1
  have h1 : ∀ᵐ F ∂forestLaw γ e, Fit R F := (ae_map_iff (MoT.Pf.S27_L1.aemeasurable_toForest hγ) hfit).2 (ae_fit hγ e hR')
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hμ.2, Measure.quasiMeasurePreserving_snd.ae h1] with q h2 h3 r hr
  obtain ⟨ε, hε⟩ := hE' q.1 h2 r hr
  rw [hG' q.2 h3, beadPart_eq, sideList]
  congr 1
  ext B hB
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← ε.tsum_eq]
  refine tsum_congr fun i => ?_
  obtain ⟨h4, h5⟩ := hε i
  have h6 := (h2 r hr).bead i i.2
  have h7 : R (RDisk.mk γ (fieldAt r i)) = rootLen γ (fieldAt r i) univ := hR' _ fun a b ha => GoodBead.perim_chart h6 a b ha
  rw [pt3, ite_eq_left (show q.2 ∈ cad γ e from h3.1), obD_occ, ← h4, h5, h7]
  rfl

end MoT.S33P3A
