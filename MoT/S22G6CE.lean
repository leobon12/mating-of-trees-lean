import MoT.S22G6CD
import MoT.S13C0D
import MoT.S03S2A

/-!
# 22.G6c, part E: the field, and the boundary points

`field_rest`: the field of the half at `0` off the hull is the field of the half at `1` in the chart `r φ`. `off_hull`: a real point is off the closed hull exactly
when it is not visited up to the quantum time `1`. `link_real`: a boundary point visited after the time `1` goes to its image under the reflected centred map.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal
open MoT.Sfc MoT.S22G6B
open IGBlueprint.Lib.N33_1FinHo (Full gm gm_zero)
open MoT.S29N0 (rest)

local notation "𝓗" => QuantumZipper.H

namespace MoT.S22G6C

variable {γ : ℝ} {h₀ : HField} {a : Stage} {c : Contour} {F₀ F₁ : SphereMap} {f₀ f₁ : ℂ → ℂ} {b₀ b₁ : ℝ → Sph} {s : ℝ≥0}

/-- **The field at time one.** -/
theorem field_rest {g : PlaneField} {h₀' h₁ : HField} {r : ℝ} (H₀ : HalfChart c 0 F₀ f₀ b₀) (H₁ : HalfChart c 1 F₁ f₁ b₁) (h : Full a)
    (hB : BijOn f₀ (rest a s) (interior (future c 1))) (hr : ∀ z ∈ rest a s, trans f₀ f₁ z = r * a.toDrive.centered s z)
    (e₀ : h₀' = chg γ hWin f₀ g) (e₁ : h₁ = chg γ hWin f₁ g) (hc : SupercriticalConformalCovariance.IsConformalBijection (trans f₀ f₁) (rest a s) 𝓗) :
    restrictField (win (rest a s)) h₀' = chg γ (win (rest a s)) (fun z => r * a.toDrive.centered s z) h₁ := by
  have ho : IsOpen (rest a s) := S29N0.rest_open (drives h.nice) s
  have hp : points (win (rest a s)) = rest a s := ho.interior_eq
  have hle : win (rest a s) ≤ hWin := fun z hz => by
    have hz : z ∈ points (win (rest a s)) := hz
    rw [hp] at hz; exact hz.1
  have hcf : ∀ {f : ℂ → ℂ} {U : Set ℂ}, SupercriticalConformalCovariance.IsConformalBijection f 𝓗 U → Conf f hWin ⊤ := fun hf =>
    ⟨hf.1, hf.2.injOn, fun _ _ => trivial⟩
  have hct : Conf (trans f₀ f₁) (win (rest a s)) hWin := ⟨by rw [hp]; exact hc.1, by rw [hp]; exact hc.2.injOn, by rw [hp]; exact hc.2.mapsTo⟩
  rw [← S13C0.chg_congr h₁ (f := trans f₀ f₁) (fun z hz => hr z (hp ▸ hz)), ← S03S2.chg_incl γ hle, e₀, e₁,
    chg_comp γ (hcf H₀.conf) (S03S2.conf_incl hle), chg_comp γ (hcf H₁.conf) hct]
  refine S13C0.chg_congr g fun z hz => ?_
  have hz : z ∈ rest a s := hp ▸ hz
  exact (Function.invFunOn_eq (H₁.conf.2.surjOn (hB.mapsTo hz))).symm

/-- **A real point is off the closed hull exactly when it is not visited.** -/
theorem off_hull (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) (hs0 : 0 < s) {y : ℝ} (hy : y ≠ 0) :
    (y : ℂ) ∉ closure (a.toDrive.hull s) ↔ realPt y ∉ b₀ '' Icc 0 1 := by
  have hc := N33_1Fin.real_cont h.nice
  have h0 := N33_1Fin.real_zero h.nice
  have hg := gm_cont h.nice
  have hsp : (0 : ℝ) < s := NNReal.coe_pos.2 hs0
  rw [hs, show (realPt y ∈ pt '' (gm a '' Icc 0 (s : ℝ)) ↔ _) from OnePoint.coe_injective.mem_set_image]
  constructor
  · rintro hn ⟨r, hr, he⟩
    have hr0 : 0 < r := by
      refine lt_of_le_of_ne hr.1 fun e => hy ?_
      rw [← e, gm_zero h.nice] at he
      exact_mod_cast he.symm
    refine hn ?_
    rw [← he]
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (hg.continuousAt.preimage_mem_nhds hU)
    obtain ⟨v, hv, h2, -⟩ := fresh h.nice (le_max_left 0 (r - ε / 2)) (max_lt hr0 (by linarith : r - ε / 2 < r))
    have hv0 : 0 ≤ v := (le_max_left _ _).trans hv.1.le
    refine ⟨gm a v, hb ?_, (h.hull_iff s.2 h2).2 ⟨v, ⟨hv0, hv.2.le.trans hr.2⟩, rfl⟩⟩
    have := (le_max_right 0 (r - ε / 2)).trans_lt hv.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.2]
  · intro hn
    have h1 := (alive_iff h hy s).2 hn
    exact ((Pf.S22_G1l.loewner_hull hc h0 hsp).2.2.2.2 y hy (by rwa [ENNReal.ofReal_coe_nnreal])).1

/-- **Boundary points after time one.** -/
theorem link_real (T : Timed γ h₀ a b₀) (h : Full a) (hs : b₀ '' Icc 0 1 = pt '' (gm a '' Icc 0 (s : ℝ))) (H₀ : HalfChart c 0 F₀ f₀ b₀)
    (H₁ : HalfChart c 1 F₁ f₁ b₁) (hc : ContourFacts c) {r : ℝ} (hr : ∀ z ∈ rest a s, trans f₀ f₁ z = r * a.toDrive.centered s z)
    {G : ℂ → ℂ} (hG : EqOn G (a.toDrive.centered s) (rest a s)) {x : ℝ} (hx : (x : ℂ) ∉ closure (a.toDrive.hull s)) (hGc : ContinuousAt G x)
    {v : ℝ} (hv : 1 < v) (e : b₀ v = pt x) : b₁ (v - 1) = pt (r * G x) := by
  have hv0 : 0 < v := one_pos.trans hv
  set S : Set ℝ := {u | 0 ≤ u ∧ c.η (0 + u) ∈ interior (future c 0)} with hS
  have hne : (𝓝[S] v).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (H₀.dense hv0.le)
  have hb0 : Tendsto b₀ (𝓝[S] v) (𝓝 (pt x)) := by
    rw [← e]; exact ((H₀.cont v hv0.le).mono fun u hu => hu.1)
  have hz : ∀ᶠ u in 𝓝[S] v, ∃ z : ℂ, z ∈ 𝓗 ∧ b₀ u = pt z := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    obtain ⟨z, hz, ez⟩ := H₀.inner u hu.1 hu.2
    exact ⟨z, hz, ez.symm⟩
  have hval : Tendsto (fun u => value (b₀ u)) (𝓝[S] v) (𝓝 (x : ℂ)) := by
    refine (OnePoint.isOpenEmbedding_coe (X := ℂ)).isInducing.tendsto_nhds_iff.2 (hb0.congr' ?_)
    filter_upwards [hz] with u ⟨z, _, ez⟩
    show b₀ u = pt (value (b₀ u))
    rw [ez]; rfl
  have hoff : ∀ᶠ u in 𝓝[S] v, value (b₀ u) ∈ (closure (a.toDrive.hull s))ᶜ := hval (isClosed_closure.isOpen_compl.mem_nhds hx)
  have hlate : ∀ᶠ u in 𝓝[S] v, 1 < u := nhdsWithin_le_nhds (Ioi_mem_nhds hv)
  have key : ∀ᶠ u in 𝓝[S] v, pt (r * G (value (b₀ u))) = b₁ (u - 1) := by
    filter_upwards [hz, hoff, hlate] with u ⟨z, hzH, ez⟩ h2 h3
    have e1 : value (b₀ u) = z := by rw [ez]; rfl
    rw [e1] at h2 ⊢
    have hzr : z ∈ rest a s := ⟨hzH, fun hA => h2 (subset_closure hA)⟩
    rw [link T h hs H₀ H₁ hc h3.le hzr ez, hr z hzr, hG hzr]
  have l1 : Tendsto (fun u => pt (r * G (value (b₀ u)))) (𝓝[S] v) (𝓝 (pt (r * G x))) :=
    (OnePoint.continuous_coe.tendsto _).comp ((hGc.tendsto.comp hval).const_mul _)
  have l2 : Tendsto (fun u => b₁ (u - 1)) (𝓝[S] v) (𝓝 (b₁ (v - 1))) := by
    have h1 : ContinuousAt b₁ (v - 1) := H₁.cont.continuousAt (Ici_mem_nhds (by linarith))
    refine (h1.tendsto.comp ?_).mono_left nhdsWithin_le_nhds
    exact (continuous_id.sub continuous_const).tendsto v
  exact tendsto_nhds_unique l2 (l1.congr' key)

end MoT.S22G6C
