import MoT.FullEJ
import MoT.FullZD

/-!
# Section 1 of "Liouville quantum gravity as a mating of trees": two clauses for every embedding

* `halves_any`: the last sentence of the theorem behind Item 1.11, "each intrinsic half is a function of its own increment path", for every
embedding of the cone. It follows from `Full.thm23_3`, which has the normal embedding. * `places_any`: the clause of Item 1.18 which says
that the disks and contact points keep their places under the cut, for every embedding of the wedge. It follows from `Zip.thm35_2_unzip`,
which has the normal embedding.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

/-! ## Item 1.11: the halves -/

section Halves

open MoT.Sfc MoT.Full

local notation "I" => unitInterval

/-- A half in the chart multiplied by `m` is a half in the old chart, with the same decorated beads. -/
theorem half_back {γ : ℝ} {m : ℂ} (hm : m ≠ 0) {h : PlaneField} {η : Contour} (hη : η.proper) {a : ℝ} {e : Side} {r : RawChain (Dec hWin 1)}
    (hr : IsHalf γ (chg γ ⊤ (fun z => m⁻¹ * z) h) (dilate m η) a e r) : ∃ r₀, IsHalf γ h η a e r₀ ∧ beads γ r₀ = beads γ r := by
  have k := isHalf_rl (proper_dilate hη hm) (inv_ne_zero hm) hr
  have e1 : chg γ ⊤ (fun z => m⁻¹⁻¹ * z) (chg γ ⊤ (fun z => m⁻¹ * z) h) = h := by
    show chg γ ⊤ (mulChart m⁻¹⁻¹) (chg γ ⊤ (mulChart m⁻¹) h) = h
    rw [chg_chg γ (inv_ne_zero hm) (inv_ne_zero (inv_ne_zero hm)), mul_inv_cancel₀ (inv_ne_zero hm)]
    exact chg_one γ h
  rw [e1, dilate_inv hm] at k
  exact ⟨_, k⟩

/-- **Each half is a function of its own increments**, for every embedding of the cone. -/
theorem halves_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (a : ℝ) (e : Side) :
    ∃ G : (ℝ → ℝ × ℝ) → Chain (DBead γ 1), Measurable G ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), AnyCoupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ᵐ x ∂P, (∃ r, IsHalf γ (h x) (η x) a e r) ∧
          ∀ r, IsHalf γ (h x) (η x) a e r → beads γ r = G (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := by
  obtain ⟨G, hG, B⟩ := (Full.thm23_3 γ hγ).2.2 a e
  refine ⟨G, hG, fun {Ω} _ P h ξ hC => ?_⟩
  have := hC.prob
  obtain ⟨h₀, ξ₀, hC₀, H⟩ := exists_moved hγ hC
  obtain ⟨r₁, -, hr₁, -⟩ := MoT.SkB.prop19_1 γ hγ _ h₀ ξ₀ hC₀ a
  refine ae_strip (ν := (volume : Measure I)) ?_
  filter_upwards [H, ae_pair hγ hC hC₀ H, B _ h₀ ξ₀ hC₀, hr₁] with q ⟨m, X⟩ g1 g2 g3
  refine ⟨by rw [X.curve, X.field]; exact ⟨_, (isHalf_rl X.proper X.ne (g3 e)).1⟩, fun r hr => ?_⟩
  rw [g1.2]
  rw [X.curve, X.field] at hr
  obtain ⟨r₀, k1, k2⟩ := half_back X.ne X.proper hr
  exact k2.symm.trans (g2 r₀ k1)

end Halves

/-! ## Item 1.18: the places of the disks -/

section Places

open MoT.Zip MoT.Full MoT.Sk35 MoT.S35J3

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp}

/-- One side after the cut, with exterior `ch'` and forests `X'`, `G'`, is the old side, with exterior `ch` and forests `X`, `G`, and the tip
has moved by `u`. -/
def Places (γ : ℝ) {e : Side} (ch ch' : RawChain HField) (X X' : For.Forest γ e) (G G' : For.Forest γ e.opp) (u : ℝ) : Prop :=
  ∃ Φ : sideSpace γ ch' X' G' ≃ₜ sideSpace γ ch X G,
    (∀ t, (Φ ⟨_, skel_mem ch' X' G' t⟩ : For.Pos) = skel γ ch X G (u + t)) ∧
    ∀ r φ' g', DiskAt γ ch' X' G' r φ' g' → ∃ φ g ψ, DiskAt γ ch X G (u + r) φ g ∧ ConfOnto ψ hWin hWin ∧ g' = chg γ hWin ψ g ∧
      ∀ z ∈ IGBlueprint.H, ∀ hm : φ' (pt z) ∈ sideSpace γ ch' X' G', (Φ ⟨_, hm⟩ : For.Pos) = φ (pt (ψ z))

/-- A list of the exterior beads goes over to every other embedding of the surface, with the same fields. -/
theorem list_over {x x' : HField × Curve} (H : Fine γ x) (hx : deco γ x' = deco γ x) {e : Side} {d : CutData} (hd : IsExtList γ x e d) :
    ∃ d', IsExtList γ x' e d' ∧ d'.out = d.out := by
  obtain ⟨s, hs, rfl⟩ := exists_dl hx
  obtain ⟨φ, hφ⟩ := of_dl hs (moves_ext (γ := γ) hs H.walled e)
  exact ⟨_, hφ d hd, rfl⟩

/-- **The disks and contact points keep their places under the cut**, for every embedding of the wedge. -/
theorem places_any (hγ : Range γ) (H : SurfFull γ P h c F) (u : ℝ≥0) :
    ∀ᵐ ω ∂P, let x := (h ω, c ω)
      let x' := cutNat γ x u
      let F' := lower ((codeOf γ x (fun e => F e ω)).shift u)
      ∀ e, (∃ d, IsExtList γ x e d) ∧ (∃ d', IsExtList γ x' e d') ∧ ∀ d d', IsExtList γ x e d → IsExtList γ x' e d' →
        Places γ d.out d'.out (forestOf γ x e) (forestOf γ x' e) (F e ω) (F' e) u := by
  obtain ⟨h₀, c₀, H₀, hS⟩ := H.same hγ
  obtain ⟨⟨R, hR⟩, -⟩ := MoT.S35Z2A.reads_figure hγ
  have H₂ := slid_full hγ hR H₀ u
  filter_upwards [hS, MoT.Sk35.thm35_2_unzip hγ H₀ u, ae_fine hγ H₀.setting (S34J1.chord_nice hγ H₀.setting), ae_fine hγ H₂.setting (S34J1.chord_nice hγ H₂.setting),
    (MoT.S35Z2B.shifted_code hγ hR H₀).1 u, S35Z2A.ae_ext hγ H₀.setting, S35Z2A.ae_ext hγ H₂.setting] with ω ⟨a1, a2⟩ a3 f₀ f₂ a5 l₀ l₂
  intro x x' F' e
  have hx' : deco γ x' = deco γ ((slid R h₀ c₀ F u ω).1.1, (slid R h₀ c₀ F u ω).1.2) := (a2.cut u).trans a5.symm
  have w := (f₀.words x a1).1 e
  have w' := (f₂.words x' hx').1 e
  have w₀' := (f₂.words (cutNat γ (h₀ ω, c₀ ω) u) a5.symm).1 e
  refine ⟨?_, ?_, fun d d' hd hd' => ?_⟩
  · obtain ⟨d, hd⟩ := (l₀ e).1
    obtain ⟨d', h1, -⟩ := list_over f₀ a1 hd
    exact ⟨d', h1⟩
  · obtain ⟨d, hd⟩ := (l₂ e).1
    obtain ⟨d', h1, -⟩ := list_over f₂ hx' hd
    exact ⟨d', h1⟩
  obtain ⟨d₀, k1, k2⟩ := w.2.2.2 d hd
  obtain ⟨d₂, k3, k4⟩ := w'.2.2.2 d' hd'
  obtain ⟨d₀', k5, k6⟩ := list_over f₂ (x' := cutNat γ (h₀ ω, c₀ ω) u) a5.symm k3
  have key : Places γ d₀.out d₀'.out (forestOf γ (h₀ ω, c₀ ω) e) (forestOf γ (cutNat γ (h₀ ω, c₀ ω) u) e) (F e ω)
      (lower ((codeOf γ (h₀ ω, c₀ ω) (fun e => F e ω)).shift u) e) u := a3.2 e d₀ d₀' k1 k5
  rw [k2, k6, k4, ← w.1, w₀'.1, ← w'.1, ← a2.code] at key
  exact key

end Places

end MoT.Items
