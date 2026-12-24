import MoT.Pf.S19_N19_8c
import IGBlueprint.Lib.N10_7Later
import MoT.Pf.S18_main

/-!
# Node 19.N19.8, the clause (N)

`n19_8_banks_of`: every interval of each ray of a chord chart of a block of a half at time `0` has a point with one
preimage which is not a limit of the rest of the half. Premises from 19.N19.1: `BlocksArePieces` and `PiecesApart`. The
facts on the two root walks are those of 18.1 at the time `0`, and the two halves are the closures of their interiors by
17.N17.3.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1

variable {Ω : Type} [MeasurableSpace Ω]

/-- 19.N19.1: every component of a half is the set of a piece of the plane cut along the two root walks. -/
def PiecesOfBlocks (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ (e : Side) (V : Region), IsComp (onSphere (win (halfImage η 0 e))) V →
      ∃ p : Piece, IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p ∧ p.U = V

/-- 19.N19.1: the pieces of different components of a half run along disjoint intervals of each root walk. -/
def PiecesApart (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ e : Side, Apart (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) (onSphere (win (halfImage η 0 e)))

/-- The walks at the time `0` are good. -/
lemma ae_good_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  have h1 := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun _ => 0) 0).1
  filter_upwards [h1] with x hx
  obtain ⟨s, hs⟩ := hx.exists
  exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), hs⟩

lemma realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half :=
  IGBlueprint.Lib.N4_5.pt_mem_closure_half (z := (x : ℂ)) (by simp)

/-- The clause (N) of 19.N19.8 for one curve. -/
lemma banks_det {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (hG : GoodWalks γ h c S) (h0 : (0 : ℝ) ∈ S)
    (hshape : MoT.ContourFacts c) (e : Side)
    (hpieces : ∀ V : Region, IsComp (onSphere (win (halfImage c 0 e))) V →
      ∃ p : Piece, IsPiece planeRegion (fun s => walk (γ ^ 2) c 0 (e.select s.opp s)) p ∧ p.U = V)
    (hapart : Apart (fun s => walk (γ ^ 2) c 0 (e.select s.opp s)) (onSphere (win (halfImage c 0 e))))
    {V : Region} {f : SphereMap} {y z : Sph} (hV : IsComp (onSphere (win (halfImage c 0 e))) V)
    (hf : ChordChart f V y z) (τ : Side) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    ∃ r ∈ Ioo r₁ r₂, (∀ w ∈ closure half, f w = f (realPt (τ.sign * r)) → w = realPt (τ.sign * r)) ∧
      f (realPt (τ.sign * r)) ∉ closure (pt '' halfImage c 0 e \ closure V) := by
  obtain ⟨p, hp, rfl⟩ := hpieces V hV
  set σ : Side → Side := fun s => e.select s.opp s with hσdef
  set W : Side → Curve := fun i => walk (γ ^ 2) c 0 i with hW
  change IsPiece planeRegion (fun s => W (σ s)) p at hp
  have hσ : ∀ s, σ (σ s) = s := fun s => by cases e <;> cases s <;> rfl
  have hsep : Separated W := separated_walks hG h0 (fun s => s) (fun _ => rfl)
  have hpole : pole ∉ p.U := by
    intro hmem
    obtain ⟨w, -, hU⟩ := hV
    obtain ⟨v, -, hv⟩ := connectedComponentIn_subset _ _ (hU ▸ hmem)
    exact OnePoint.coe_ne_infty v hv
  obtain ⟨χ⟩ := exists_change hpole hf (hp.2 .left).1
  obtain ⟨j, s₁, s₂, y₁, y₂, hs1, hs12, hs2, hy1, hy12, hray⟩ := χ.ray τ h1 h12
  have hy2 : 0 < y₂ := hy1.trans hy12
  have hmono : StrictMonoOn (p.u j) (Ioi 0) := (hp.2 j).2.2.2.2.2.1
  have hcont : ContinuousOn (p.u j) (Ioi 0) := (hp.2 j).2.2.2.2.1
  have hu1 := (piece_run hp j hy1).2
  have hu2 := (piece_run hp j hy2).2
  have hab := piece_a_lt hp j
  obtain ⟨v, hv, hl⟩ := exists_lone hsep (σ j) (hab.1.trans hu1.1.le) (hmono hy1 hy2 hy12) (hu2.2.le.trans hab.2.2)
  obtain ⟨y', hy', huy⟩ := intermediate_value_Ioo hy12.le
    (hcont.mono fun t (ht : t ∈ Icc y₁ y₂) => show (0 : ℝ) < t from hy1.trans_le ht.1) hv
  have hy0 : 0 < y' := hy1.trans hy'.1
  obtain ⟨r, hr, hMr⟩ := hray y' hy'
  have hfr : f (realPt (τ.sign * r)) = p.F (realPt (j.sign * y')) := by
    rw [χ.eq (realPt_mem_closure_half _), Function.comp_apply, hMr]
  have hvj : v ∈ Ioo (p.a j) (p.b j) := huy ▸ (piece_run hp j hy0).2
  refine ⟨r, ⟨hs1.trans_lt hr.1, hr.2.trans_le hs2⟩, fun w hw he => ?_, ?_⟩
  · rw [hfr, χ.eq hw, Function.comp_apply] at he
    have h3 := unique_preimage hσ hp j hy0 (by rw [huy]; exact hl) (χ.maps hw) he
    exact χ.M.injective (h3.trans hMr.symm)
  · rw [hfr, (piece_run hp j hy0).1, huy]
    have hne : (W (σ j)).run v ≠ pole := by
      intro hp'
      have hv1 : v < 1 := hvj.2.trans_le hab.2.2
      have h3 : v ∈ (W (σ j)).times pole := ⟨⟨hab.1.trans hvj.1.le, hv1.le⟩, hp'⟩
      rw [(hG.ends 0 h0 (σ j)).2.2] at h3
      exact hv1.ne h3
    have hreg : halfImage c 0 e = closure (interior (halfImage c 0 e)) := by
      cases e
      · exact hshape.past_regular 0
      · exact hshape.future_regular 0
    exact notMem_closure_rest hσ hp hreg hV hpieces hapart j hvj hl hne

/-- **19.N19.8 (N)**, with the two facts of 19.N19.1 as premises. -/
theorem n19_8_banks_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (hA : PiecesOfBlocks γ P h ξ) (hB : PiecesApart γ P h ξ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (y z : Sph), IsComp (onSphere (win (halfImage η 0 e))) V →
        ChordChart f V y z → ∀ (σ : Side) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
          ∃ r ∈ Ioo r₁ r₂, (∀ w ∈ closure half, f w = f (realPt (σ.sign * r)) → w = realPt (σ.sign * r)) ∧
            f (realPt (σ.sign * r)) ∉ closure (pt '' halfImage η 0 e \ closure V) := by
  filter_upwards [hA, hB, ae_good_zero γ hγ P h ξ hC, MoT.Pf.S17_N17_3.n17_3_area γ hγ P h ξ hC]
    with x ha hb hg harea
  intro η e V f y z hV hf τ r₁ r₂ h1 h12
  obtain ⟨S, h0, hG⟩ := hg
  exact banks_det hG h0 harea.2.1 e (ha e) (hb e) hV hf τ h1 h12

end MoT.Pf.S19_N19_8
