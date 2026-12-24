import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.S26TRAB
import MoT.SkBDef

/-!
# 26.Tr1, part C: records and walks under a similarity (deterministic)

* `rec_dilate`, `recAt_dilate`: the record of an interval does not see a similarity.
* `walk_dilate`: if the curve `η` with the clock multiplied by `κ` is `s η'`, and both are good at the time `t` (`Eqv`), its walks at `t` are the dilated
  walks of `η'`.
* `increment_dilate`: then the increments of length are the same.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRA

open MoT.Sfc IGBlueprint.Lib MoT.Sec23

/-! ### Records -/

theorem isChart_mul {a : ℂ} (ha : a ≠ 0) {U : Set ℂ} {x y : ℂ} {φ : ℂ → ℂ} (h : IsChart U x y φ) :
    IsChart ((fun z => a * z) '' U) (a * x) (a * y) (fun z => a * φ z) := by
  obtain ⟨h1, h2, h3, h4, s, h5, h6, h7⟩ := h
  refine ⟨h1.const_mul a, fun z hz w hw h => h2 hz hw (mul_left_cancel₀ ha h), ?_, ?_, s, h5, h6, ?_⟩
  · rw [← h3, image_image]
  · show a * φ 0 = _; rw [h4]
  · show a * φ s = _; rw [h7]

theorem recValue_mul {a : ℂ} (ha : a ≠ 0) (U : Set ℂ) (x y z : ℂ) :
    recValue ((fun z => a * z) '' U) (a * x) (a * y) (a * z) = recValue U x y z := by
  have hinj : Function.Injective fun z : ℂ => a * z := mul_right_injective₀ ha
  by_cases h : z ∈ U ∧ ∃ φ, IsChart U x y φ
  · obtain ⟨hz, φ, hφ⟩ := h
    rw [recValue_of_chart hφ hz, recValue_of_chart (isChart_mul ha hφ) (mem_image_of_mem _ hz)]
    have h1 : ∃ w ∈ Metric.ball (0 : ℂ) 1, φ w = z := by rw [← hφ.2.2.1] at hz; exact hz
    have h2 : ∃ w ∈ Metric.ball (0 : ℂ) 1, a * φ w = a * z := by
      obtain ⟨w, hw, h⟩ := h1; exact ⟨w, hw, by rw [h]⟩
    refine congrArg _ (hφ.2.1 (Function.invFunOn_mem h2) (Function.invFunOn_mem h1) ?_)
    rw [Function.invFunOn_eq h1]
    exact mul_left_cancel₀ ha (Function.invFunOn_eq h2)
  · have h' : ¬ (a * z ∈ (fun z => a * z) '' U ∧ ∃ φ, IsChart ((fun z => a * z) '' U) (a * x) (a * y) φ) := by
      rintro ⟨h1, φ, hφ⟩
      refine h ⟨hinj.mem_set_image.1 h1, fun z => a⁻¹ * φ z, ?_⟩
      have h2 := isChart_mul (inv_ne_zero ha) hφ
      have h3 : (fun z => a⁻¹ * z) '' ((fun z => a * z) '' U) = U := by
        rw [image_image]; simp only [inv_mul_cancel_left₀ ha, image_id']
      rwa [h3, inv_mul_cancel_left₀ ha, inv_mul_cancel_left₀ ha] at h2
    rw [recValue, recValue, dite_eq_right h, dite_eq_right h']

theorem rec_dilate {ι : Type*} (q : ι → ℝ) (a b : ℝ) {m : ℂ} (hm : m ≠ 0) (η : ℝ → ℂ) :
    intervalRec q a b (fun t => m * η t) = intervalRec q a b η := by
  funext t
  unfold intervalRec
  split_ifs with h
  · set S := η '' Icc a b with hS
    have h1 : (fun t => m * η t) '' Icc a b = (fun z => m * z) '' S := by rw [hS, image_image]
    let g : ℂ ≃ₜ ℂ := Homeomorph.mulLeft₀ m hm
    have h2 : interior ((fun z => m * z) '' S) = (fun z => m * z) '' interior S := (g.image_interior S).symm
    have hx : η (q t.1) ∈ interior S ∨ η (q t.1) ∉ interior S := em _
    have h3 : connectedComponentIn ((fun z => m * z) '' interior S) (m * η (q t.1)) =
        (fun z => m * z) '' connectedComponentIn (interior S) (η (q t.1)) := by
      rcases hx with hx | hx
      · exact (g.image_connectedComponentIn hx).symm
      · rw [connectedComponentIn_eq_empty hx, image_empty]
        exact connectedComponentIn_eq_empty fun h => hx ((mul_right_injective₀ hm).mem_set_image.1 h)
    rw [h1, h2, h3]
    exact recValue_mul hm _ _ _ _
  · rfl

theorem recAt_dilate (s d : ℝ) {m : ℂ} (hm : m ≠ 0) (c : Contour) : SkB.recAt s d (dilate m c).η = SkB.recAt s d c.η :=
  rec_dilate _ _ _ hm c.η

/-! ### Walks -/

/-- A change of clock of a curve in area time. -/
def Clockable (c : Contour) : Prop := ∃ (a : Contour) (σ : ℝ ≃o ℝ), a.areaTime ∧ σ 0 = 0 ∧ c = retime a σ

theorem clocked_of {c a : Contour} {σ : ℝ ≃o ℝ} (ha : a.areaTime) (h0 : σ 0 = 0) (h : c = retime a σ) : clocked volume c = a :=
  clocked_unique (μ := volume) ha σ h0 h

theorem clockable_reroot {c ξ : Contour} (hξ : ξ.areaTime) (τ : ℝ ≃o ℝ) (h : ξ = retime c τ) (u : ℝ) : Clockable (reroot c u) := by
  have h1 : c = retime ξ τ.symm := by
    subst h
    cases c
    refine congrArg Contour.mk (funext fun t => ?_)
    show _ = _
    simp [retime]
  obtain ⟨τ', h2, h3⟩ := reroot_retime ξ τ.symm u
  exact ⟨_, τ', areaTime_reroot hξ _, h2, by rw [← h3, ← h1]⟩

/-- The two walks at `t` are the dilated ones. -/
theorem walk_dilate {k κ s t : ℝ} {c c' : Contour} (hκ : 0 < κ) (hs : 0 < s) (h : retime c (fun t => κ * t) = dilate s c')
    (h1 : Clockable (reroot c (κ * t))) (h2 : Clockable (reroot c' t)) (g1 : Eqv k (clocked volume (reroot c (κ * t))))
    (g2 : Eqv k (clocked volume (reroot c' t))) (i : Side) :
    walk k (retime c fun t => κ * t) t i = (walk k c' t i).map (dl s) := by
  have hs0 := ne_of hs
  obtain ⟨A, ρ, hA, hρ, eA⟩ := h1
  obtain ⟨B, σ, hB, hσ, eB⟩ := h2
  rw [clocked_of hA hρ eA] at g1
  rw [clocked_of hB hσ eB] at g2
  let m : ℝ ≃o ℝ := OrderIso.mulLeft₀ κ hκ
  have hm : ∀ t, m t = κ * t := fun _ => rfl
  have e1 : reroot (retime c fun t => κ * t) t = retime A (m.trans ρ) := by
    have : reroot (retime c fun t => κ * t) t = retime (reroot c (κ * t)) m := by
      refine congrArg Contour.mk (funext fun u => ?_)
      show c.η (κ * (t + u)) - c.η (κ * t) = c.η (κ * t + κ * u) - c.η (κ * t)
      rw [mul_add]
    rw [this, eA]; rfl
  have e2 : clocked volume (reroot (retime c fun t => κ * t) t) = A :=
    clocked_of hA (by show ρ (m 0) = 0; rw [hm, mul_zero, hρ]) e1
  have e3 : A = clocked volume (dilate s B) := by
    refine (clocked_of (σ := σ.symm.trans (m.trans ρ)) hA ?_ ?_).symm
    · show ρ (m (σ.symm 0)) = 0
      rw [(OrderIso.symm_apply_eq σ).2 hσ.symm, hm, mul_zero, hρ]
    · have e4 : dilate s (reroot c' t) = retime A (m.trans ρ) := by
        rw [← e1, h]
        refine congrArg Contour.mk (funext fun u => ?_)
        exact mul_sub _ _ _
      rw [eB] at e4
      refine congrArg Contour.mk (funext fun u => ?_)
      have e5 := congrFun (congrArg Contour.η e4) (σ.symm u)
      have e6 : (s : ℂ) * B.η (σ (σ.symm u)) = A.η (ρ (m (σ.symm u))) := e5
      rw [σ.apply_symm_apply] at e6
      exact e6
  have e7 := walks_of_eqv g1 g2 hs e3
  have e8 : (retime c fun t => κ * t).η t = s * c'.η t := congrFun (congrArg Contour.η h) t
  have e9 : clocked volume (reroot c' t) = B := clocked_of hB hσ eB
  have e10 : i.select (rootWalks k A).1 (rootWalks k A).2 = (i.select (rootWalks k B).1 (rootWalks k B).2).map (dl s) := by
    rw [e7]; cases i <;> rfl
  have ct : ∀ w, Continuous (translate w) := fun w => N30_2Trace.continuous_translate w
  unfold walk
  dsimp only
  rw [e2, e9, e8, e10, N61_1.map_comp_curve (dl_cont hs0) (ct _), N61_1.map_comp_curve (ct _) (dl_cont hs0)]
  congr 1
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (mul_add _ _ _).symm

/-! ### Increments -/

variable {γ : ℝ}

/-- A curve whose intervals have positive length, with null repetitions, is constant on no interval. -/
theorem nonconst {X : Curve} {ν : Measure ℝ} (h1 : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b))
    (h2 : ν {a ∈ unitInterval | X.run a ∈ X.multiple} = 0) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ∃ c ∈ Icc a b, X.run c ≠ X.run a := by
  by_contra hn
  push Not at hn
  refine (h1 a b ha hab hb).ne' (measure_mono_null (fun t ht => ?_) h2)
  have hin : ∀ {c}, c ∈ Icc a b → c ∈ unitInterval := fun hc => ⟨ha.trans hc.1, hc.2.trans hb⟩
  refine ⟨hin ⟨ht.1.le, ht.2.le⟩, ?_⟩
  show 1 < (X.times _).encard
  refine Set.one_lt_encard_iff.2 ⟨a, b, ⟨hin ⟨le_rfl, hab.le⟩, ?_⟩, ⟨hin ⟨hab.le, le_rfl⟩, ?_⟩, hab.ne⟩
  · exact (hn t ⟨ht.1.le, ht.2.le⟩).symm
  · rw [hn b ⟨hab.le, le_rfl⟩, hn t ⟨ht.1.le, ht.2.le⟩]

/-- The increments of length from `0` to `t` of `(s⁻¹-moved field, s η')` are those of `(h', η')`. -/
theorem increment_dilate {κ s t : ℝ} {c c' : Contour} {h' : PlaneField} {S : Set ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (h : retime c (fun t => κ * t) = dilate s c') (hG : GoodWalks γ h' c' S) (h0S : (0 : ℝ) ∈ S) (htS : t ∈ S) (ht : t ≠ 0)
    (h1 : ∀ u, Clockable (reroot c u)) (h2 : ∀ u, Clockable (reroot c' u))
    (g0 : Eqv (γ ^ 2) (clocked volume (reroot c 0))) (g0' : Eqv (γ ^ 2) (clocked volume (reroot c' 0)))
    (g1 : Eqv (γ ^ 2) (clocked volume (reroot c (κ * t)))) (g2 : Eqv (γ ^ 2) (clocked volume (reroot c' t))) (i : Side) :
    increment γ (chg γ ⊤ (fun z => (s : ℂ)⁻¹ * z) h') (retime c fun t => κ * t) i 0 t = increment γ h' c' i 0 t := by
  unfold increment
  rw [walk_dilate hκ hs h (h1 _) (h2 _) g1 g2, walk_dilate hκ hs h (h1 _) (h2 _) (by rwa [mul_zero]) g0']
  have pl : ∀ u ∈ S, pole ∈ (walk (γ ^ 2) c' u i).trace := fun u hu =>
    ⟨1, ⟨zero_le_one, le_rfl⟩, (hG.ends u hu i).2.1⟩
  have nc : ∀ u ∈ S, _ := fun u hu => nonconst (hG.common u hu i).2.2.1 (hG.simple u hu i)
  exact netLen_dl hs h' (pl t htS) (pl 0 h0S) (nc t htS) (nc 0 h0S) (hG.common t htS i).1 (hG.common 0 h0S i).1 (hG.merge t htS 0 h0S ht i)

end MoT.S26TRA
