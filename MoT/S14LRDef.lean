import MoT.S13XE
import MoT.S35S4BB

/-!
# DMS 1.14, "left and right decorations are related by reflection": words

The reflection is `z ↦ -z̄`, which maps the half-plane to itself, keeps `0` and `∞` and exchanges the two banks. `Anc.flip h` is the field `h` composed with
it. The mirrored chain of beads is `S13X.cF`.

* `Beaded.reflect A`: the mirror image of a beaded surface: the SAME space with the same initial point, and the reflected charts and fields.
* `RDisk.reflect`, `Forest.reflect`: the mirrored disk with its root; the forested line with the same path and mirrored disks, on the other side.
* `IsReflection γ x y`: the forested surface `y` is the mirror image of `x`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.S13X

variable {γ : ℝ} {s : Side}

/-- **The mirror image of a beaded surface**: the same space and the same initial point; each open disk has the chart `z ↦ φ(-z̄)` in place of `φ`, and the
field `h(-z̄)` in place of `h`. The new charts are orientation reversing as maps to the old surface, so in general this is not the same surface. -/
def Beaded.reflect (A : Beaded) : Beaded where
  X := A.X
  top := A.top
  ι := A.ι
  chart i z := A.chart i (-star z)
  field i := Anc.flip (A.field i)
  mark := A.mark

theorem mC_aff (a b : ℝ) : mC (affChart a b) = affChart a (-b) := by
  funext z
  apply Complex.ext <;> simp [mC, sg, affChart, add_comm]

/-- The mirrored field in an affine chart. -/
theorem flip_aff {a : ℝ} (b : ℝ) (ha : 0 < a) (h : HField) :
    Anc.flip (chg γ hWin (affChart a b) h) = chg γ hWin (affChart a (-b)) (Anc.flip h) := by
  refine Mir.ext mi_half (mir_flip _) ?_
  have h1 := Mir.chg (γ := γ) mi_half mi_half (mir_flip h) (S35S4B.confOnto_aff (-b) ha).conf
  rwa [mC_aff, neg_neg] at h1

/-- **The mirrored disk**, with its root at `∞`. -/
def RDisk.reflect (γ : ℝ) : RDisk γ → RDisk γ := Quot.lift (fun h => RDisk.mk γ (Anc.flip h)) fun h _ => by
  rintro ⟨a, b, ha, rfl⟩
  exact Quot.sound ⟨a, -b, ha, flip_aff b ha h⟩

theorem RDisk.reflect_mk (h : HField) : RDisk.reflect γ (RDisk.mk γ h) = RDisk.mk γ (Anc.flip h) := rfl

theorem RDisk.measurable_reflect : Measurable (RDisk.reflect γ) :=
  measurable_iff_le_map.2 fun _ hs => ((RDisk.measurable_mk γ).comp measurable_flip) hs

theorem flip_zero : Anc.flip (0 : HField) = 0 := S03S2.fext fun φ => by
  obtain ⟨φ', e⟩ := exists_mT mi_half φ
  exact mir_flip 0 φ φ' e

theorem RDisk.reflect_default : RDisk.reflect γ default = default := by
  show RDisk.mk γ (Anc.flip 0) = RDisk.mk γ 0
  rw [flip_zero]

/-- **The mirrored forested line**: the same path, so the same line, order and times; each disk is mirrored; the forest lies on the other side. -/
def Forest.reflect (F : Forest γ s) : Forest γ s.opp where
  path := F.path
  disk v := RDisk.reflect γ (F.disk v)
  off v hv := by rw [F.off v hv, RDisk.reflect_default]

/-- **The mirrored record of a forested wedge**: each bead of the background is mirrored (`cF`), and the forest is mirrored and goes to the other bank. -/
def mirrorRec (γ : ℝ) (s : Side) (q : Chain (Bead γ) × Forest γ s) : Chain (Bead γ) × Forest γ s.opp := (cF γ q.1, Forest.reflect q.2)

/-- **`y` is the mirror image of `x`**: `x` and `y` are the surfaces of well-formed records, and the mirror image of the glued space of the first record is,
as a beaded surface, the glued space of the second one. -/
def IsReflection (γ : ℝ) (x y : FSurf γ) : Prop :=
  ∃ R R' : Rec γ, WellFormed R ∧ WellFormed R' ∧ FSurf.mk R = x ∧ FSurf.mk R' = y ∧
    ∃ r r' : RawChain HField, plainBeads γ r = R.1 ∧ plainBeads γ r' = R'.1 ∧
      SameBeaded γ (Beaded.reflect (glued γ r R.2)) (glued γ r' R'.2)

/-! ## The reflection of beaded surfaces is an involution, and respects equality -/

theorem Beaded.reflect_reflect (A : Beaded) : Beaded.reflect (Beaded.reflect A) = A := by
  obtain ⟨X, ι, c, f, m⟩ := A
  simp only [Beaded.reflect, star_neg, star_star, neg_neg, S13X.flip_flip]
  rfl

theorem confOnto_mC {ψ : ℂ → ℂ} (h : ConfOnto ψ hWin hWin) : ConfOnto (mC ψ) hWin hWin := by
  have h1 := mC_conf mi_half mi_half h.conf
  refine ⟨h1.diff, h1.maps, h1.inj, fun w hw => ?_⟩
  obtain ⟨z, hz, e⟩ := h.2.surjOn ((mi_half w).1 hw)
  refine ⟨sg z, (mi_half _).2 (by rwa [sg_sg]), ?_⟩
  show sg (ψ (sg (sg z))) = w
  rw [sg_sg, e, sg_sg]

/-- Equal surfaces have equal mirror images. -/
theorem SameBeaded.reflect {A B : Beaded} (h : SameBeaded γ A B) : SameBeaded γ (Beaded.reflect A) (Beaded.reflect B) := by
  obtain ⟨Φ, e, hm, h⟩ := h
  refine ⟨Φ, e, hm, fun i => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h i
  refine ⟨mC ψ, confOnto_mC h1, ?_, fun z hz => ?_⟩
  · refine Mir.ext mi_half (mir_flip _) ?_
    have h4 := Mir.chg (γ := γ) mi_half mi_half (mir_flip (B.field (e i))) (confOnto_mC h1).conf
    have e5 : mC (mC ψ) = ψ := by funext z; simp only [mC, sg_sg]
    rw [e5, ← h2] at h4
    exact h4
  · show Φ (A.chart i (sg z)) = B.chart (e i) (sg (sg (ψ (sg z))))
    rw [sg_sg]
    exact h3 _ ((mi_half z).1 hz)

end MoT.S14LR
