/-
The contacts of two directed walks at the marks, at fixed times and at almost every tuple of times, from the property of one
time.
-/
import MoT.Pf.S18_N5sb
import MoT.Pf.S18_N4

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter IGBlueprint MoT MoT.Sfc
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N5s

open MoT.Pf.S18_N5

/-- What is used of the walks from points: they are thin, and two of them of one side merge. -/
def Points (γ : ℝ) (c : Contour) : Prop :=
  (∀ᵐ w : ℂ, ∀ j, Thin (pwalk γ c w j)) ∧
    ∀ j, ∀ᵐ w : ℂ, ∀ᵐ w' : ℂ, ((pwalk γ c w j).tailPairs (pwalk γ c w' j)).Nonempty

/-- What is used of the two walks from the time `u`: their ends and their lengths. -/
def Based (γ : ℝ) (h : PlaneField) (c : Contour) (u : ℝ) : Prop :=
  ∀ i, let A := walk (γ ^ 2) c u i
    A.start = pt (c.η u) ∧ Ended A ∧ IsCommonLength γ h A (wallLen γ h A) ∧ ∀ a, wallLen γ h A {a} = 0

lemma start_notMem {γ : ℝ} {h : PlaneField} {c : Contour} {u t : ℝ} {i j : Side} (Bu : Based γ h c u)
    (Ct : CutAt γ c t) (Su : SingleAt c u) (hut : u ≠ t) :
    (walk (γ ^ 2) c u i).start ∉ (walk (γ ^ 2) c t j).trace := by
  intro hm
  rw [(Bu i).1] at hm
  have hc : c.η u ∈ MoT.Sfc.cut c t := Ct j hm
  obtain ⟨⟨s, hs, es⟩, s', hs', es'⟩ := hc
  have h1 : s = u := by
    have : s ∈ c.η ⁻¹' {c.η u} := es
    rwa [Su] at this
  have h2 : s' = u := by
    have : s' ∈ c.η ⁻¹' {c.η u} := es'
    rwa [Su] at this
  rw [h1] at hs
  rw [h2] at hs'
  exact hut (le_antisymm hs hs')

/-- Two walks of one side from two good times merge. -/
lemma tails_nonempty {γ : ℝ} {c : Contour} {u t : ℝ} {i : Side} (Pc : Points γ c)
    (Du : DenseAt γ c u) (Dt : DenseAt γ c t) (Tu : ThinAt γ c u) (Tt : ThinAt γ c t) :
    ((walk (γ ^ 2) c u i).tailPairs (walk (γ ^ 2) c t i)).Nonempty := by
  set good : ℂ → Prop := fun w => (∀ j, Thin (pwalk γ c w j)) ∧
    ∀ᵐ w' : ℂ, ((pwalk γ c w i).tailPairs (pwalk γ c w' i)).Nonempty with hgood
  have hG : ∀ᵐ w : ℂ, good w := Pc.1.and (Pc.2 i)
  have pick : ∀ (s : ℝ), DenseAt γ c s → ∀ good' : ℂ → Prop, (∀ᵐ w : ℂ, good' w) →
      ∃ w, good' w ∧ ((walk (γ ^ 2) c s i).tailPairs (pwalk γ c w i)).Nonempty := by
    intro s Ds good' hg
    by_contra hne
    refine Ds i 1 one_pos (measure_mono_null (fun w hw => ?_) (ae_iff.1 hg))
    obtain ⟨p, hp, -⟩ := hw
    exact fun hg' => hne ⟨w, hg', p, hp⟩
  obtain ⟨w, hw, hAw⟩ := pick u Du good hG
  obtain ⟨w', ⟨hw', hww'⟩, hBw'⟩ := pick t Dt (fun w' => good w' ∧
    ((pwalk γ c w i).tailPairs (pwalk γ c w' i)).Nonempty) (hG.and hw.2)
  have hAw' := tail_trans ((thinAt_iff.1 Tu) i) (hw.1 i) (hw'.1 i) hAw hww'
  have hw'B : ((pwalk γ c w' i).tailPairs (walk (γ ^ 2) c t i)).Nonempty := by
    obtain ⟨⟨p, q⟩, hpq⟩ := hBw'
    exact ⟨(q, p), tail_swap hpq⟩
  exact tail_trans ((thinAt_iff.1 Tu) i) (hw'.1 i) ((thinAt_iff.1 Tt) i) hAw' hw'B

/-- The contacts of the walks from two good times. -/
theorem at_pair {γ : ℝ} {h : PlaneField} {c : Contour} {u t : ℝ} (Pc : Points γ c) (Bu : Based γ h c u)
    (Bt : Based γ h c t) (Gu : GoodAt γ h c u) (Gt : GoodAt γ h c t) :
    (∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
      wallLen γ h A {a ∈ Ioo (0 : ℝ) 1 | A.run a ∈ B.trace} = 0) ∧
    (u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
      IsLeast (A.tailPairs B) (A.merger B) ∧
      wallLen γ h A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0 ∧
      SideNull γ h A {a ∈ Ioo (A.merger B).1 1 | A.run a ∈ B.run '' Ico 0 (A.merger B).2}) := by
  obtain ⟨Nu, Du, Tu, Cu, Su⟩ := Gu
  obtain ⟨-, Dt, Tt, Ct, St⟩ := Gt
  have hThin : ∀ j, ∀ i : Side, ∀ᵐ w : ℂ, Thin (pwalk γ c w j) ∧
      wallLen γ h (walk (γ ^ 2) c u i)
        (contacts (walk (γ ^ 2) c u i) (pwalk γ c w j) (j = i)) = 0 := by
    intro j i
    filter_upwards [Pc.1, Nu] with w hw hn
    exact ⟨hw j, hn i j⟩
  constructor
  · intro i
    refine null_opp (W := fun w => pwalk γ c w i.opp) ((thinAt_iff.1 Tu) i) ((thinAt_iff.1 Tt) i.opp)
      (Bu i).2.1 (Bt i.opp).2.1 (Bu i).2.2.2 ?_ (Dt i.opp)
    have e : (i.opp = i) = False := by cases i <;> simp [Side.opp]
    filter_upwards [hThin i.opp i] with w hw
    rw [e] at hw
    exact hw
  · intro hut i
    set A := walk (γ ^ 2) c u i with hA
    set B := walk (γ ^ 2) c t i with hB
    have hne : (A.tailPairs B).Nonempty := tails_nonempty Pc Du Dt Tu Tt
    have hm : IsLeast (A.tailPairs B) (A.merger B) :=
      isLeast_merger ((thinAt_iff.1 Tu) i) ((thinAt_iff.1 Tt) i) (Bu i).2.1 (Bt i).2.1
        (start_notMem Bu Ct Su hut) (start_notMem Bt Cu St hut.symm) hne
    have hW : ∀ᵐ w : ℂ, Thin (pwalk γ c w i) ∧ wallLen γ h A (contacts A (pwalk γ c w i) True) = 0 := by
      filter_upwards [hThin i i] with w hw
      rwa [show (i = i) = True from eq_self_iff_true i |> propext] at hw
    have key := null_same (W := fun w => pwalk γ c w i) (ν := wallLen γ h A) ((thinAt_iff.1 Tu) i)
      ((thinAt_iff.1 Tt) i) (Bu i).2.1 (Bt i).2.1 (Bu i).2.2.2 hW (Dt i)
    refine ⟨hm, key _ fun a ha => ?_, sideNull_of_null (Bu i).2.2.1 (key _ fun a ha => ?_)⟩
    · have h1 : (A.merger B).1 < 1 := hm.1.1.2
      have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1.1, ha.1.2.trans h1⟩
      obtain ⟨b, hb, e⟩ := ha.2
      refine ⟨ha1, b, hb, e.symm, fun hmem => ?_⟩
      exact (not_le.2 ha.1.2) (hm.2 hmem).1
    · have h0 : 0 < (A.merger B).1 := hm.1.1.1
      have h2 : (A.merger B).2 < 1 := hm.1.2.1.2
      have ha1 : a ∈ Ioo (0 : ℝ) 1 := ⟨h0.trans ha.1.1, ha.1.2⟩
      obtain ⟨b, hb, e⟩ := ha.2
      refine ⟨ha1, b, ⟨hb.1, (hb.2.trans h2).le⟩, e.symm, fun hmem => ?_⟩
      exact (not_le.2 hb.2) (hm.2 hmem).2

/-- The ends and lengths at the marks, at fixed times and at almost every time (18.N18.4). -/
theorem based_all {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) :
    ∀ᵐ x ∂P, let c := quantumCurve γ (h x) (ξ x)
      (∀ t ∈ markTimes c z ∪ range T, Based γ (h x) c t) ∧ ∀ᵐ t : ℝ, Based γ (h x) c t := by
  filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC z T] with x hx
  refine ⟨fun t ht i => ?_, hx.2.mono fun t ht i => ?_⟩
  · have H := hx.1 t ht i
    exact ⟨H.1.1, ⟨H.1.2.1, H.1.2.2⟩, H.2.1.1, H.2.1.2.1⟩
  · have H := ht i
    exact ⟨H.1.1, ⟨H.1.2.1, H.1.2.2⟩, H.2.1.1, H.2.1.2.1⟩

/-- The contacts and tails from the property of every time of the list and of almost every time. -/
theorem contacts_of {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ)
    (HP : ∀ᵐ x ∂P, Points γ (quantumCurve γ (h x) (ξ x)))
    (HG : ∀ᵐ x ∂P, let c := quantumCurve γ (h x) (ξ x)
      (∀ t ∈ markTimes c z ∪ range T, GoodAt γ (h x) c t) ∧ ∀ᵐ t : ℝ, GoodAt γ (h x) c t) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range T ∪ range s
      ∀ u ∈ S, ∀ t ∈ S,
        (∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i.opp
          wallLen γ (h x) A {a ∈ Ioo (0 : ℝ) 1 | A.run a ∈ B.trace} = 0) ∧
        (u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
          IsLeast (A.tailPairs B) (A.merger B) ∧
          wallLen γ (h x) A {a ∈ Ioo 0 (A.merger B).1 | A.run a ∈ B.trace} = 0 ∧
          SideNull γ (h x) A {a ∈ Ioo (A.merger B).1 1 | A.run a ∈ B.run '' Ico 0 (A.merger B).2}) := by
  filter_upwards [HP, HG, based_all γ hγ P h ξ hC z T] with x hp hg hb
  have key := ae_times (n := n) (S := markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T)
    (p := fun t => GoodAt γ (h x) (quantumCurve γ (h x) (ξ x)) t ∧ Based γ (h x) (quantumCurve γ (h x) (ξ x)) t)
    (fun t ht => ⟨hg.1 t ht, hb.1 t ht⟩) (hg.2.and hb.2)
  filter_upwards [key] with s hs
  intro c S u hu t ht
  exact at_pair hp (hs u hu).2 (hs t ht).2 (hs u hu).1 (hs t ht).1

end MoT.Pf.S18_N5s
