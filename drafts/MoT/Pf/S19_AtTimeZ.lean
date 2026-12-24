import MoT.Pf.S19_AtTime
import MoT.Pf.S19_N7
import MoT.Pf.S18_main

/-!
# From time `t` to time `0`: the pair of length processes

Not in S19_AtTime.lean, because the proof takes the continuous pair from Theorem 19.3, and 19.N19.5, which lies below
that theorem, uses S19_AtTime.lean.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint OnePoint
open MoT.Sfc
open scoped unitInterval Topology

namespace MoT.Pf.S19_AtTime
open MoT MoT.Pf.S18_N4

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h h' : Ω → PlaneField} {ξ ξ' : Ω → Contour}
variable {a : Ω → ℝ} {t : ℝ}

/-- **(3)** The pair of length processes of the moved field and curve is that of the first ones from time `t` on. -/
theorem lengthPair_moved (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hC' : Coupled γ P h' ξ')
    (M : ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x)) :
    ∀ᵐ x ∂P, ∀ s : ℝ, lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) s =
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (t + s) -
        lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t := by
  obtain ⟨_, r, -, -, H⟩ := MoT.Pf.S19_N7.thm19_3 γ hγ
  obtain ⟨-, hpair, hfix, -⟩ := H P h ξ hC
  obtain ⟨-, hpair', -, -⟩ := H P h' ξ' hC'
  have hg := (MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun k => if k = 0 then 0 else t) 1).1
  have hg' := (MoT.Pf.S18_main.lemma18_1 γ hγ P h' ξ' hC' (fun _ => 0) (fun _ => 0) 1).1
  have fu : ∀ p : (Fin 1 → ℝ) → Prop, (∀ᵐ u : Fin 1 → ℝ, p u) → ∀ᵐ u : ℝ, p fun _ => u := by
    intro p hp
    have := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae hp
    filter_upwards [this] with u hu
    have e1 : ((MeasurableEquiv.funUnique (Fin 1) ℝ).symm u) = fun _ => u := by
      funext i
      rw [Subsingleton.elim i default]
      rfl
    rwa [e1] at hu
  filter_upwards [M, hpair, hpair', hfix t, hg, hg', walk_ae hγ hC hC' M, walk_fixed hγ hC hC' M 0]
    with x m hp hp' hf g g' w w0
  set η := quantumCurve γ (h x) (ξ x) with hη
  set η' := quantumCurve γ (h' x) (ξ' x) with hη'
  set Z := lengthPair γ (h x) η with hZ
  set Z' := lengthPair γ (h' x) η' with hZ'
  have hZp : IsPair γ (h x) η Z := hp
  have hZp' : IsPair γ (h' x) η' Z' := hp'
  have h1 := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae hZp.2
  have h2 := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae (fu _ g)
  have key : ∀ᵐ s : ℝ, Z' s = Z (t + s) - Z t := by
    filter_upwards [hZp'.2, h1, h2, fu _ g', w] with s e1 e2 G G' ws
    refine coord_ext fun i => ?_
    have h0S : (0 : ℝ) ∈ markTimes η (fun _ => 0) ∪ range (fun k : ℕ => if k = 0 then (0 : ℝ) else t) ∪
        range (fun _ : Fin 1 => t + s) := Or.inl (Or.inr ⟨0, by simp⟩)
    have htS : t ∈ markTimes η (fun _ => 0) ∪ range (fun k : ℕ => if k = 0 then (0 : ℝ) else t) ∪
        range (fun _ : Fin 1 => t + s) := Or.inl (Or.inr ⟨1, by simp⟩)
    have huS : t + s ∈ markTimes η (fun _ => 0) ∪ range (fun k : ℕ => if k = 0 then (0 : ℝ) else t) ∪
        range (fun _ : Fin 1 => t + s) := Or.inr ⟨0, rfl⟩
    have h0S' : (0 : ℝ) ∈ markTimes η' (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => s) :=
      Or.inl (Or.inr ⟨0, rfl⟩)
    have hsS' : s ∈ markTimes η' (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => s) :=
      Or.inr ⟨0, rfl⟩
    have hadd := MoT.Pf.S19_N5a.increment_add G h0S htS huS i
    have hinc : increment γ (h x) η i t (t + s) = increment γ (h' x) η' i 0 s := by
      have W0 : ∀ j, walk (γ ^ 2) η (t + 0) j = (walk (γ ^ 2) η' 0 j).map (moveMap (a x) (η.η t)) := w0
      have L : ∀ u ∈ markTimes η' (fun _ => 0) ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun _ : Fin 1 => s),
          (∀ j, walk (γ ^ 2) η (t + u) j = (walk (γ ^ 2) η' u j).map (moveMap (a x) (η.η t))) →
          LenAt γ (h x) (h' x) η η' t (a x) u := fun u hu W =>
        lenAt_of m W fun j => ⟨(G'.ends u hu j).1, (G'.ends u hu j).2.1, (G'.common u hu j).1⟩
      obtain ⟨es, Hs, -, ls⟩ := L s hsS' ws i
      obtain ⟨e0, H0, -, l0⟩ := L 0 h0S' W0 i
      have hw0 := W0 i
      rw [add_zero] at hw0
      rw [ws i] at ls
      rw [add_zero, hw0] at l0
      unfold increment
      rw [ws i, hw0]
      refine netLen_move Hs H0 ls l0 fun hne => ?_
      have hs0 : s ≠ 0 := fun h => hne (by rw [h])
      exact G'.merge s hsS' 0 h0S' hs0 i
    have c1 : coord i (Z' s) = increment γ (h' x) η' i 0 s := e1 i
    have c2 : coord i (Z (t + s)) = increment γ (h x) η i 0 (t + s) := e2 i
    have c3 : coord i (Z t) = increment γ (h x) η i 0 t := hf i
    have hsub : coord i (Z (t + s) - Z t) = coord i (Z (t + s)) - coord i (Z t) := by
      cases i <;> rfl
    rw [hsub, c1, c2, c3, hadd, ← hinc]
    ring
  have hcont : Continuous fun s => Z (t + s) - Z t :=
    (hZp.1.comp (continuous_const.add continuous_id)).sub continuous_const
  exact fun s => congrFun ((Continuous.ae_eq_iff_eq volume hZp'.1 hcont).1 key) s

end MoT.Pf.S19_AtTime
