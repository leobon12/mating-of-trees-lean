/-
19.N19.5: a bead is read in its chart.  Clause 1 (the areas) is proved in `S19_N5ra`.  Clause 2 (the increment formula at
almost every time) is proved here from `S19_N5arc`, `S19_N5l` and the statement of `S19_N5ro`: the point of the filling at the time `q` is read
off the area filled by then (`S19_N5rb`), and the two lengths of the increment are read from the bead at this point.
-/
import MoT.Pf.S19_N5rb
import MoT.Pf.S19_N5ro
import MoT.Pf.S19_N5arc
import MoT.Pf.S19_N5l
import MoT.Pf.S19_N5c
import MoT.Pf.S19_N5d
import MoT.Pf.S17_N17_3

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5r

open MoT MoT.Sfc MoT.Anc MoT.S19

theorem n19_5_reading (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∃ F : Side → Side → DBead γ 1 × ℝ → ℝ,
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ (a : ℝ) (e : Side),
          (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
            ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ (h x) (outward η a e) V p →
              planeArea γ (h x) (pt ⁻¹' V) = qArea γ p.1 univ) ∧
          (∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
            ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
              IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
              IsBlock γ (h x) (outward η a e) V p →
              ∀ i : Side, ∀ᵐ q : ℝ, 0 < q → pt (η.η (a + e.sign * q)) ∈ V →
                increment γ (h x) η i a (a + e.sign * q) =
                  F e i (DBead.mk γ p, filledIn γ (h x) η a e V q) -
                    (prefixLen γ (forget r) (e.select i.opp i) n).toReal) := by
  obtain ⟨A, hA⟩ := MoT.Pf.S19_N5arc.n19_5_arco γ hγ
  obtain ⟨Λ, hΛ⟩ := MoT.Pf.S19_N5l.n19_5_lengtho γ hγ
  -- a parameter of the filling up to which the area is `v`
  let u : Dec hWin 1 → ℝ → ℝ := fun p v =>
    Classical.epsilon fun s => s ∈ unitInterval ∧ (qArea γ p.1 (pt ⁻¹' ((p.2 0).run '' Icc 0 s))).toReal = v
  let Ψ : Side → Side → Dec hWin 1 → ℝ → ℝ := fun e i p v =>
    (Λ p.1 (A (chartSide e i) (p.2 0, u p v))).toReal
      - (bankLen γ p.1 (chartSide e i) (Ioc 0 (axisEnd (p.2 0) (u p v) (chartSide e i)))).toReal
  refine ⟨fun e i d => Ψ e i (Quot.out d.1) d.2, ?_⟩
  intro Ω _ P h ξ hC a e
  refine ⟨MoT.Pf.S19_N5ra.areas γ hγ P h ξ hC a e, ?_⟩
  have := hC.prob
  have hr : ∀ᵐ x ∂P, AreaRule γ ⊤ (h x) := by
    have hc := MoT.Pf.S23_I1r.cone_rule hγ
    rw [← hC.field.2] at hc
    exact ae_of_ae_map hC.field.1 hc
  filter_upwards [hr, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hA P h ξ hC a, hΛ P h ξ hC a,
    MoT.Pf.S19_N5ro.n19_5_banko γ hγ P h ξ hC a e] with x hrx hq hAx hΛx hBx
  intro η r hr' n l p V hrn hV hl hb i
  obtain ⟨hm, hprop, -⟩ := hq
  have hpole := MoT.Pf.S19_N5ra.pole_notMem hV
  -- the representative of the bead is another chart of the same block
  set p₀ := Quot.out (DBead.mk γ p) with hp₀
  have hsd : SameDisk γ p p₀ := (DBead.mk_eq_iff γ p p₀).1 (Quot.out_eq _).symm
  obtain ⟨t, ht⟩ := (MoT.Pf.S19_N5c.sameDisk_iff γ p p₀).1 hsd
  have hb₀ : IsBlock γ (h x) (outward η a e) V p₀ :=
    ht ▸ MoT.Pf.S19_N5d.isBlock_mulDec hpole hb (Real.exp_pos t)
  obtain ⟨f, y, z, hf, hp1, hstart, hfin, htrace, hmap⟩ := hb₀
  have hbc : BlockChart (outward η a e) V f (p₀.2 0) := ⟨⟨y, z, hf⟩, hstart, hfin, htrace, hmap⟩
  filter_upwards [hAx e V f (p₀.2 0) hV hbc i, hΛx e V f (p₀.2 0) hV hbc i,
    hBx r hr' n l p V hrn hV hl f (p₀.2 0) hbc i] with q hAq hΛq hBq
  intro hq0 hqV
  obtain ⟨u₁, hu₁, hz, hfz, harea, huniq⟩ :=
    MoT.Pf.S19_N5rb.fill hm hprop hrx.readings hpole hf htrace hmap hq0 hqV
  rw [← hp1] at harea huniq
  set v := filledIn γ (h x) η a e V q with hv
  have hu : u p₀ v ∈ unitInterval ∧ (qArea γ p₀.1 (pt ⁻¹' ((p₀.2 0).run '' Icc 0 (u p₀ v)))).toReal = v :=
    Classical.epsilon_spec (p := fun s => s ∈ unitInterval ∧
      (qArea γ p₀.1 (pt ⁻¹' ((p₀.2 0).run '' Icc 0 s))).toReal = v) ⟨u₁, hu₁, harea⟩
  have hz' : (p₀.2 0).run (u p₀ v) = (p₀.2 0).run u₁ := huniq _ hu.1 hu.2
  obtain ⟨α, hαA, hαt, hαm⟩ := hAq hq0 hqV _ hu.1 _ hz hz' hfz
  have hlen := hΛq hq0 hqV α hαt hαm
  obtain ⟨hne, hpre, hown, hbank⟩ := hBq hq0 hqV _ hu.1 _ hz hz' hfz
  rw [← hp1] at hlen hown hbank
  show netLen γ (h x) (walk (γ ^ 2) η (a + e.sign * q) i) (walk (γ ^ 2) η a i)
    = Ψ e i p₀ v - (prefixLen γ (forget r) (chartSide e i) n).toReal
  unfold netLen
  rw [if_neg hne, hlen, hbank, ENNReal.toReal_add hpre hown, hαA]
  show _ = (Λ p₀.1 (A (chartSide e i) (p₀.2 0, u p₀ v))).toReal
    - (bankLen γ p₀.1 (chartSide e i) (Ioc 0 (axisEnd (p₀.2 0) (u p₀ v) (chartSide e i)))).toReal
    - (prefixLen γ (forget r) (chartSide e i) n).toReal
  ring

end MoT.Pf.S19_N5r
