import MoT.S13T2E
import MoT.ZipCut

/-!
# Piece 35.Z2a, part B: a Borel choice of the chart

`exists_section`: if a Borel set `A` of fields contains at most one chart of each surface, then the pair `(h, c)` with `h ∈ A` is a Borel
function of its path-decorated surface.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35Z2A

variable {γ : ℝ}

/-- The dilation `z ↦ e^S z` of a decorated field. -/
def dex (γ : ℝ) (S : ℝ) (p : Dec hWin 1) : Dec hWin 1 := mulDec γ ((Real.exp S : ℝ) : ℂ) p

theorem dex_dex (S T : ℝ) (p : Dec hWin 1) : dex γ T (dex γ S p) = dex γ (S + T) p := by
  unfold dex
  rw [mulDec_mul γ (Complex.ofReal_ne_zero.2 (Real.exp_pos S).ne') (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')
    (conf_mul_half (Real.exp_pos S)) (conf_mul_half (Real.exp_pos T)), Real.exp_add, Complex.ofReal_mul]

theorem dex_zero (p : Dec hWin 1) : dex γ 0 p = p := by
  unfold dex; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]

/-- The field part alone. -/
def dfl (γ : ℝ) (S : ℝ) (h : HField) : HField := chg γ hWin (mulChart (Real.exp S)) h

theorem dex_fst (S : ℝ) (p : Dec hWin 1) : (dex γ S p).1 = dfl γ S p.1 := rfl

theorem dfl_dfl (S T : ℝ) (h : HField) : dfl γ T (dfl γ S h) = dfl γ (S + T) h :=
  congrArg Prod.fst (dex_dex (γ := γ) S T (h, fun _ => default))

theorem dfl_zero (h : HField) : dfl γ 0 h = h := congrArg Prod.fst (dex_zero (γ := γ) (h, fun _ => default))

theorem dex_log {t : ℝ} (ht : 0 < t) (p : Dec hWin 1) : mulDec γ (t : ℂ) p = dex γ (Real.log t) p := by
  unfold dex; rw [Real.exp_log ht]

theorem measurable_dex (γ : ℝ) : Measurable fun q : Dec hWin 1 × ℝ => dex γ q.2 q.1 := S13T2.measurable_mulDec γ 1

theorem dfl_chg (S : ℝ) (h : HField) : chg γ hWin (mulChart (Real.exp S)) h = dfl γ S h := rfl

attribute [local irreducible] dex dfl

/-- The chart of `p` which is reached after the time `σ`, on the set `M`. -/
def pull (γ : ℝ) (σ : HField → ℝ) (M : Set HField) (p : Dec hWin 1) : HField × Curve :=
  if p.1 ∈ M then ((dex γ (-σ p.1) p).1, (dex γ (-σ p.1) p).2 0) else (0, default)

theorem measurable_pull {σ : HField → ℝ} (mσ : Measurable σ) {M : Set HField} (mM : MeasurableSet M) : Measurable (pull γ σ M) := by
  have h0 : Measurable fun p : Dec hWin 1 => (p, -σ p.1) := measurable_id.prodMk (mσ.comp measurable_fst).neg
  have h1 : Measurable fun p : Dec hWin 1 => dex γ (-σ p.1) p := (measurable_dex γ).comp h0
  have h2 : Measurable fun q : Dec hWin 1 => (q.1, q.2 0) := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
  exact Measurable.ite (measurable_fst mM) (h2.comp h1) measurable_const

theorem exists_section {A : Set HField} (mA : MeasurableSet A)
    (hone : ∀ h ∈ A, ∀ S : ℝ, chg γ hWin (mulChart (Real.exp S)) h ∈ A → S = 0) :
    ∃ Z : DBead γ 1 → HField × Curve, Measurable Z ∧ ∀ h ∈ A, ∀ c, Z (Zip.deco γ (h, c)) = (h, c) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace A := mA.standardBorel
  let Ψ : A × ℝ → HField := fun q => dfl γ q.2 q.1
  have mΨ : Measurable Ψ := by
    have h1 : Measurable fun q : A × ℝ => (((q.1 : HField), fun _ : Fin 1 => (default : Curve)), q.2) :=
      ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_const).prodMk measurable_snd
    have h2 := measurable_fst.comp ((measurable_dex γ).comp h1)
    have e : Ψ = Prod.fst ∘ (fun q : Dec hWin 1 × ℝ => dex γ q.2 q.1) ∘ fun q : A × ℝ => (((q.1 : HField), fun _ : Fin 1 => (default : Curve)), q.2) :=
      funext fun q => (dex_fst q.2 ((q.1 : HField), fun _ : Fin 1 => (default : Curve))).symm
    rw [e]; exact h2
  have hinj : Function.Injective Ψ := by
    rintro ⟨a, S⟩ ⟨a', S'⟩ e
    have e : dfl γ S a = dfl γ S' a' := e
    have e1 : dfl γ (S + -S') a = a' := by
      rw [← dfl_dfl, e, dfl_dfl, add_neg_cancel, dfl_zero]
    have h1 : S + -S' = 0 := hone a a.2 _ (by rw [dfl_chg]; have := a'.2; rw [← e1] at this; exact this)
    rw [h1, dfl_zero] at e1
    exact Prod.ext (Subtype.ext e1) (by show S = S'; linarith)
  have hemb := mΨ.measurableEmbedding hinj
  obtain ⟨σ, mσ, hσ⟩ := hemb.exists_measurable_extend (g := fun q : A × ℝ => q.2) measurable_snd fun _ => ⟨0⟩
  have hσ' : ∀ (a : A) (S : ℝ), σ (dfl γ S a) = S := fun a S => congrFun hσ (a, S)
  have hmove : ∀ (h : HField) (s : ℝ), h ∈ range Ψ → dfl γ s h ∈ range Ψ := by
    rintro _ s ⟨⟨a, S⟩, rfl⟩
    exact ⟨(a, S + s), (dfl_dfl S s _).symm⟩
  have mf : Measurable (pull γ σ (range Ψ)) := measurable_pull mσ hemb.measurableSet_range
  have hf : ∀ (p : Dec hWin 1) (t : ℝ), 0 < t → pull γ σ (range Ψ) (mulDec γ (t : ℂ) p) = pull γ σ (range Ψ) p := by
    intro p t ht
    rw [dex_log ht]
    generalize Real.log t = s
    unfold pull
    by_cases hp : p.1 ∈ range Ψ
    · rw [ite_eq_left hp, ite_eq_left (by rw [dex_fst]; exact hmove _ s hp)]
      obtain ⟨⟨a, S⟩, e⟩ := hp
      have e : dfl γ S a = p.1 := e
      have e1 : σ (dex γ s p).1 = S + s := by rw [dex_fst, ← e, dfl_dfl, hσ']
      have e2 : σ p.1 = S := by rw [← e, hσ']
      rw [e1, e2, dex_dex, show s + -(S + s) = -S by ring]
    · rw [ite_eq_right hp, ite_eq_right fun h => hp ?_]
      rw [dex_fst] at h
      have := hmove _ (-s) h
      rwa [dfl_dfl, add_neg_cancel, dfl_zero] at this
  refine ⟨S13T2.lift _ hf, S13T2.measurable_lift mf hf, fun h hh c => ?_⟩
  show pull γ σ (range Ψ) (h, fun _ => c) = (h, c)
  have hm : h ∈ range Ψ := ⟨(⟨h, hh⟩, 0), dfl_zero h⟩
  have e2 : σ h = 0 := by have := hσ' ⟨h, hh⟩ 0; rwa [dfl_zero] at this
  unfold pull
  rw [ite_eq_left hm, e2, neg_zero, dex_zero]

end MoT.S35Z2A
