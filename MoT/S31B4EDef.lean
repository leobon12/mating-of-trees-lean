import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.S28C4

/-! # Definitions and lemmas for `S31B4E` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B4

open MoT.For MoT.S28C1 MoT.Sk28 MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem qnt_time {x : HField × Curve} (ht : ContourTime γ x (cTime γ x)) (hN : natClock γ x = cClock γ x) : qnt γ x = cTime γ x := by
  have hs : Function.Surjective (cTime γ x) := fun y => by
    obtain ⟨b, hb⟩ := (ht.top.eventually_ge_atTop y).exists
    obtain ⟨z, -, hz⟩ := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ b) ht.cont.continuousOn ⟨by rw [ht.zero]; exact zero_le, hb⟩
    exact ⟨z, hz⟩
  have h1 : ∀ u, cClock γ x (cTime γ x u) = u := Function.leftInverse_invFun ht.mono.injective
  funext u
  have h2 : {t | u < cClock γ x t} = Ioi (cTime γ x u) := by
    ext t
    obtain ⟨v, rfl⟩ := hs t
    show u < cClock γ x (cTime γ x v) ↔ cTime γ x u < cTime γ x v
    rw [h1, ht.mono.lt_iff_lt]
  unfold qnt Lev.invR
  rw [hN, h2]
  exact csInf_Ioi

theorem range_two (hγ : Range γ) : γ ∈ Ioo 0 2 := ⟨(sq_range hγ).1, hγ.2⟩

theorem crit_le (hγ : Range γ) : crit (dual (γ ^ 2)) ≤ 0 := by
  have h1 : dual (γ ^ 2) < 8 := (ctr_range hγ).2
  unfold crit; linarith

theorem ae_walls (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, WallShape (c ω) ∧ ∀ s, Anc.LocRem IGBlueprint.H (wall (c ω) s).finiteTrace := by
  obtain ⟨h0, h1, h2⟩ := sq_range hγ
  have hk : flowing (γ ^ 2) := ⟨by linarith, h2⟩
  have hW : 0 < sideW γ 0 := by unfold sideW; linarith
  have hw : 0 < midW γ := by unfold midW; linarith
  obtain ⟨hL, hR, -⟩ := S28C2.walls_outward γ 0 0 (range_two hγ) (crit_le hγ) (crit_le hγ)
  have rem : ∀ {a b : ℝ} {s : Side}, -2 < a → -2 < b →
      HasLawOn (adjLaw (dual (γ ^ 2)) 0 0) (fun c => wall c s) (adjLaw (γ ^ 2) a b) →
      ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) 0 0, Anc.LocRem IGBlueprint.H (wall c s).finiteTrace := fun ha hb hl =>
    HasLawOn.ae hl ((S12R3.chord_removable hk ha hb).mono fun _ h => h.2)
  have h3 : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) 0 0, WallShape c ∧ ∀ s, Anc.LocRem IGBlueprint.H (wall c s).finiteTrace := by
    filter_upwards [(S28C1.walls γ 0 0 (range_two hγ) (crit_le hγ) (crit_le hγ)).1,
      rem (by linarith) (by linarith) (hL hW), rem (by linarith) (by linarith) (hR hW)] with c g1 g2 g3
    exact ⟨g1, fun s => by cases s; exacts [g2, g3]⟩
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h4 : ∀ᵐ x ∂((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)), WallShape x.2 ∧
      ∀ s, Anc.LocRem IGBlueprint.H (wall x.2 s).finiteTrace := 
    Measure.quasiMeasurePreserving_snd.ae (show ∀ᵐ c ∂adjLaw (ctr γ) 0 0, WallShape c ∧
      ∀ s, Anc.LocRem IGBlueprint.H (wall c s).finiteTrace from h3)
  exact HasLawOn.ae H.law h4

theorem ae_finite (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ d : CutData, d.Of γ half midWalls (one (h ω, c ω)) → ∀ s n y, (d.out n).isSome → 0 < y → bankPos γ d.out s n y < ⊤ := by
  obtain ⟨-, h2, h3, -⟩ := MoT.S28C4.n28_C4 γ 0 0 (range_two hγ) (crit_le hγ) (crit_le hγ)
  refine HasLawOn.ae (one_law hγ H) (p := fun r => ∀ d : CutData, d.Of γ half midWalls r → ∀ s n y, (d.out n).isSome → 0 < y →
    bankPos γ d.out s n y < ⊤) ?_
  filter_upwards [h2, h3] with r g2 g3 d hd s n y hn hy
  choose e he using fun s => (g2.2.2 s).1
  exact (g3 e d he hd s).2.1 n y hn hy

end MoT.S31B4
