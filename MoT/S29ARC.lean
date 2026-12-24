import MoT.S29ARB
import MoT.S29ARDef

/-!
# Lemma 29.2, part C: the count by areas is read from the lists of the two sides, on one sample

* `bub_area`: the area of the disk `U` in the field `h` is the area of its rooted disk in the list.
* `list_count`: the list of side `e` has as many entries of area above `δ` up to the time `N q` as there are disks of side `e` with these properties.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29AR

open MoT.For MoT.Zip MoT.S33J1

variable {γ : ℝ} {x : HField × Curve} {e : Side} {U : Set ℂ} {b : Sweep}

/-- **The area of a disk in the field is the area of its rooted disk.** -/
theorem bub_area (hA : AreaReadings γ x.1) (hb : IsBubble (capOf x.2) e U b) :
    S29N1.affArea γ (RDisk.mk γ (bubbleField γ x.1 b)).rep = qArea γ x.1 U := by
  obtain ⟨-, f2, f3⟩ := S13C0.chart_fin (bub_chart hb) no_pole
  have hpre : pt ⁻¹' (pt '' U) = U := preimage_image_eq U fun _ _ h => S33P4.pt_inj h
  rw [hpre] at f3
  have hU : U ⊆ IGBlueprint.H := by
    obtain ⟨z, -, e⟩ := hb.comp; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hconf : Conf (localCoord b.F) hWin hWin := ⟨f2, f3.injOn, fun z hz => hU (f3.mapsTo hz)⟩
  rw [S29N1.affArea_eqv (Quot.eqvGen_exact (RDisk.mk_rep (RDisk.mk γ (bubbleField γ x.1 b))))]
  unfold bubbleField
  rw [S29N1.affArea_eq (S13P1.areaReadings_conf hA hconf), S13P1.area_conf hA hconf MeasurableSet.univ, univ_inter]
  exact congrArg _ f3.image_eq

/-- The disks of one side with area above `δ`, disconnected by the time `q`. -/
def sideSet (γ : ℝ) (x : HField × Curve) (e : Side) (q : ℝ≥0) (δ : ℝ) : Set (Set ℂ) :=
  {U | (∃ b, IsBubble (capOf x.2) e U b) ∧ closeCap (capOf x.2) U ≤ q ∧ ENNReal.ofReal δ < qArea γ x.1 U}

/-- **The count of one side is a count of the list.** -/
theorem list_count (hA : AreaReadings γ x.1) (hN : StrictMono (natClock γ x)) (q : ℝ≥0) (δ : ℝ) :
    cutList γ x e (Iic (natClock γ x q) ×ˢ bigArea γ δ) = ((sideSet γ x e q δ).encard : ℝ≥0∞) := by
  have hB : MeasurableSet (Iic (natClock γ x q) ×ˢ bigArea γ δ) := measurableSet_Iic.prod (meas_big γ δ)
  rw [cutList, Measure.sum_apply _ hB, ← ENNReal.tsum_set_one,
    tsum_subtype (sideSet γ x e q δ) (fun _ => (1 : ℝ≥0∞))]
  have h1 : ∀ U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b},
      Measure.dirac (entry γ x U.1 U.2.choose) (Iic (natClock γ x q) ×ˢ bigArea γ δ) = (sideSet γ x e q δ).indicator (fun _ => (1 : ℝ≥0∞)) U.1 := by
    rintro ⟨U, hU⟩
    have hb := hU.choose_spec
    rw [Measure.dirac_apply' _ hB]
    have hiff : entry γ x U hU.choose ∈ Iic (natClock γ x q) ×ˢ bigArea γ δ ↔ U ∈ sideSet γ x e q δ := by
      show (closeNat γ x U ≤ natClock γ x q ∧ ENNReal.ofReal δ < S29N1.affArea γ (RDisk.mk γ (bubbleField γ x.1 hU.choose)).rep) ↔ _
      rw [bub_area hA hb]
      exact ⟨fun h => ⟨hU, hN.le_iff_le.1 h.1, h.2⟩, fun h => ⟨hN.monotone h.2.1, h.2.2⟩⟩
    by_cases h : U ∈ sideSet γ x e q δ
    · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]; rfl
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (hiff.1 h')]
  rw [tsum_congr h1]
  exact tsum_subtype_eq_of_support_subset (f := (sideSet γ x e q δ).indicator fun _ => (1 : ℝ≥0∞))
    (s := {U : Set ℂ | ∃ b, IsBubble (capOf x.2) e U b}) fun U hU => (mem_of_indicator_ne_zero hU).1

/-- **Both sides together.** -/
theorem area_split (hU : ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → ∃! e, ∃ b, IsBubble (capOf x.2) e U b) {q : ℝ≥0} {δ : ℝ}
    (hf : ∀ e, (sideSet γ x e q δ).Finite) :
    (areaSet γ x q δ).Finite ∧ areaCount γ x q δ = (sideSet γ x .left q δ).ncard + (sideSet γ x .right q δ).ncard := by
  have h1 : areaSet γ x q δ = sideSet γ x .left q δ ∪ sideSet γ x .right q δ := by
    ext U
    constructor
    · rintro ⟨h, h'⟩
      obtain ⟨e, he, -⟩ := hU U h
      cases e
      · exact .inl ⟨he, h'⟩
      · exact .inr ⟨he, h'⟩
    · rintro (⟨⟨b, hb⟩, h'⟩ | ⟨⟨b, hb⟩, h'⟩) <;> exact ⟨hb.comp, h'⟩
  have hd : Disjoint (sideSet γ x .left q δ) (sideSet γ x .right q δ) := disjoint_left.2 fun U h h' => by
    obtain ⟨b, hb⟩ := h.1
    cases (hU U hb.comp).unique h.1 h'.1
  exact ⟨h1 ▸ (hf .left).union (hf .right), by rw [areaCount, h1, ncard_union_eq hd (hf .left) (hf .right)]⟩

end MoT.S29AR
