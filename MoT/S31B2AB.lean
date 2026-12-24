import MoT.S31B2AA
import MoT.S05M5B
import MoT.S06P1BO2L
import MoT.S06P8AA
import MoT.S08L
import MoT.S09B1A
import MoT.ZipItemsDef

/-!
# 31.B2a, part B: field and chord are a Borel function of their surface

In the first-hit chart the radial path is negative before `0` and zero at `0`. A dilation translates the radial path, so of all pairs `(h, c)` which are one surface
just one is in this chart. By part A the chart is a Borel function of the surface (`exists_chart`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2A

open Anc6 S06P8A

variable {γ : ℝ}

/-- A field in the first-hit chart. -/
def FirstHit (γ : ℝ) (f : HField) : Prop :=
  ∃ (X : ℝ → ℝ) (Y : HField), S06O2.GoodPath X ∧ GoodLat Y ∧ f = radField γ X Y ∧ X 0 = 0 ∧ ∀ x < 0, X x < 0

/-- Two charts of one surface with the first hit at the unit half-circle are the same. -/
theorem firstHit_rigid {f : HField} {t : ℝ} (h : FirstHit γ f) (h' : FirstHit γ (chg γ hWin (mulChart (Real.exp t)) f)) : t = 0 := by
  obtain ⟨X, Y, a1, a2, rfl, a4, a5⟩ := h
  obtain ⟨X', Y', b1, b2, b3, b4, b5⟩ := h'
  have key : ∀ {X : ℝ → ℝ} {Y : HField}, S06O2.GoodPath X → GoodLat Y → mode 0 (toStrip γ (radField γ X Y)) = X := fun hX hY =>
    (S06O3.mode_eq (mode_rad γ hX hY).1 0).trans (mode_rad γ hX hY).2
  have e : ∀ x, X' x = X (x + t) := fun x => by
    have h1 := congrFun (key b1 b2) x
    rw [← b3, S08L.toStrip_dil (Real.exp_pos t), Real.log_exp, S06O3.mode_slide, key a1 a2] at h1
    exact h1.symm
  rcases lt_trichotomy t 0 with ht | ht | ht
  · have h1 := a5 t ht
    have h2 := e 0
    rw [b4, zero_add] at h2
    linarith
  · exact ht
  · have h1 := b5 (-t) (by linarith)
    rw [e, neg_add_cancel, a4] at h1
    exact absurd h1 (lt_irrefl _)

theorem ae_firstHit {W : ℝ} (hγ' : γ ∈ Ioo 0 2) (hW : γ ^ 2 / 2 ≤ W) : ∀ᵐ f ∂thickField γ W, FirstHit γ f := by
  have hd : 0 ≤ wedgeDrift γ W := div_nonneg (sub_nonneg.2 hW) hγ'.1.le
  have hm := SRO3.aemeasurable_thick hγ' hW
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have h1 : ∀ᵐ p ∂fieldSample hWin latH, FirstHit γ (radField γ (firstHit 2 (wedgeDrift γ W) p.1) p.2) := by
    have g1 : ∀ᵐ p ∂fieldSample hWin latH, S06O2.GoodTwo p.1 := Measure.quasiMeasurePreserving_fst.ae S06O2.ae_goodTwo
    have g2 : ∀ᵐ p ∂fieldSample hWin latH, GoodLat p.2 := Measure.quasiMeasurePreserving_snd.ae (S06O2.ae_lateral.and S06P1B.lateral_mode_zero)
    have g3 : ∀ᵐ p ∂fieldSample hWin latH, S09B1.GoodTwo 2 (wedgeDrift γ W) p.1 :=
      Measure.quasiMeasurePreserving_fst.ae (S09B1.ae_goodTwo two_pos hd)
    filter_upwards [g1, g2, g3] with p k1 k2 k3
    refine ⟨_, _, S06O2.firstHit_good _ k1, k2, rfl, ?_, fun x hx => ?_⟩
    · unfold firstHit; simp [k3.zero.1]
    · unfold firstHit
      rw [ite_eq_right (not_le.2 hx)]
      exact neg_neg_of_pos (k3.pos _ (Real.toNNReal_pos.2 (by linarith)))
  unfold thickField
  rw [Measure.map_congr hm.ae_eq_mk]
  refine Lib.AeFactor.ae_map_of_ae hm.measurable_mk ?_
  filter_upwards [h1, hm.ae_eq_mk] with p k1 k2
  rw [← k2]; exact k1

/-- **The surface gives back the field and the chord in the first-hit chart**, by one Borel map. -/
theorem exists_chart (hγ : Zip.Range γ) : ∃ r : DBead γ 1 → HField × Curve, Measurable r ∧
    ∀ᵐ x ∂(thickField γ (Zip.topW γ)).prod (adjLaw (Zip.ctr γ) 0 0), r (Zip.deco γ x) = x := by
  obtain ⟨h0, h1, h2⟩ := Zip.sq_range hγ
  have hP := Zip.isProb_chord (show 0 < Zip.ctr γ by linarith [(Zip.ctr_range hγ).1])
  have := S05M5.std_dec (n := 1)
  obtain ⟨A, a1, a2, a3⟩ := ae_iff_exists_measurableSet_conull (ae_firstHit (γ := γ) (W := Zip.topW γ) ⟨h0, hγ.2⟩ (by unfold Zip.topW; linarith))
  set S : Set (Dec hWin 1) := Prod.fst ⁻¹' A with hS
  have hSm : MeasurableSet S := measurable_fst a2
  have hT : Measurable fun q : ℝ × Dec hWin 1 => S05M5.act γ q.1 q.2 := S05M5.measurable_act measurable_fst measurable_snd
  have act0 : ∀ p : Dec hWin 1, S05M5.act γ 0 p = p := fun p => by
    unfold S05M5.act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  have rig : ∀ p ∈ S, ∀ t, S05M5.act γ t p ∈ S → t = 0 := fun p hp t ht => firstHit_rigid (a1 _ hp) (a1 _ ht)
  obtain ⟨-, r, hr, hr'⟩ := exists_section (mk := DBead.mk γ (n := 1)) (S := S) (fun _ h => h) hT
    (fun x y => ⟨S05M5.mk_eq_act, by rintro ⟨g, rfl⟩; exact (S05M5.mk_act g x).symm⟩) hSm
    (by
      rintro ⟨t, p⟩ ⟨-, hp⟩ ⟨t', p'⟩ ⟨-, hp'⟩ h
      have h3 : S05M5.act γ t p = S05M5.act γ t' p' := h
      have h4 : S05M5.act γ (t + -t') p = p' := by rw [← S05M5.act_act, h3, S05M5.act_act, add_neg_cancel, act0]
      have h5 := rig p hp (t + -t') (h4 ▸ hp')
      rw [h5, act0] at h4
      exact Prod.ext (by show t = t'; linarith) h4)
    (fun x hx y hy h => by
      obtain ⟨t, rfl⟩ := S05M5.mk_eq_act h
      rw [rig x hx t hy, act0])
  refine ⟨fun b => ((r b).1, (r b).2 0), (measurable_fst.comp hr).prodMk ((measurable_pi_apply 0).comp (measurable_snd.comp hr)), ?_⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae a3] with x hx
  have : r (Zip.deco γ x) = (x.1, fun _ => x.2) := hr' _ hx
  rw [this]

end MoT.S31B2A
