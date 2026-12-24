import MoT.S21BSB
import MoT.S19BRB

/-!
# S21BS, 23.T8 at an independent time

By 17.N17.6 (`S17BR.n17_6`) the pair of field and curve, re-rooted at the independent time `τ`, is `s` times
the pair of a new coupling, `s > 0` random. The record on `[τ, τ + d]` with relative labels is the record on `[0, d]` of the re-rooted curve; translations and
similarities do not change it. The path of the new coupling is `Z(τ + ·) - Z(τ)` (`path_reroot`). So 23.T8 on `[0, d]`, for the new coupling, is the claim.

`path_reroot`: `S19BRB.n19_7_reroot` gives the path of the re-rooted pair; that the random factor `s` does not change the path is shown as there.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc MoT.Sec23

namespace MoT.S21BS

open MoT.S19BRB MoT.S26TRA

variable {Ω : Type} [MeasurableSpace Ω]

/-- **The path of the new coupling.** If the pair re-rooted at `τ` is `s` times the pair of a coupling, then the path of this coupling is `Z(τ + ·) - Z(τ)`. -/
theorem path_reroot (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P) (h' : Ω → PlaneField) (ξ' : Ω → Contour) (s : Ω → ℝ)
    (hC' : Coupled γ P h' ξ') (hs : ∀ x, 0 < s x)
    (H : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      (rerootField γ (h x) η (τ x), reroot η (τ x)) = similar γ (s x : ℂ) (h' x, quantumCurve γ (h' x) (ξ' x))) :
    ∀ᵐ x ∂P, lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) =
      fun u => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (τ x + u) - lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) (τ x) := by
  have := hC.prob
  have hE := ae_eqv hγ
  filter_upwards [H, n19_7_reroot γ hγ P h ξ hC τ hτ hi 0, ae_clockable hγ hC, ae_clockable hγ hC', ae_path hγ hC', ae_good2 hγ hC', ae_time hγ hC hτ hi hE,
    ae_time0 hγ hC' hE, MoT.S17BR.n17_6_curve γ hγ P h ξ hC τ hτ hi _ hE, ae_fix hγ hC' 0 hE] with x h0 hR c1 c2 p2 g2 e1 e1' z1 z1'
  dsimp only at h0 hR
  refine Eq.trans ?_ hR.2
  set η := quantumCurve γ (h x) (ξ x) with hη
  set η' := quantumCurve γ (h' x) (ξ' x) with hη'
  set a := τ x with ha
  have hs0 := ne_of (hs x)
  have hf : rerootField γ (h x) η a = chg γ ⊤ (fun z => (s x : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst h0
  have hc : reroot η a = dilate (s x) η' := congrArg Prod.snd h0
  have hf0 : rerootField γ (h x) η a = chg γ ⊤ (fn (s x : ℂ)⁻¹ (ib (s x) 0)) (h' x) := by
    rw [hf]; congr 1; funext z; simp [fn, ib]
  have w1 : ∀ u, Eqv (γ ^ 2) (clocked volume (reroot η (a + u))) → Eqv (γ ^ 2) (clocked volume (reroot η' u)) → ∀ i,
      walk (γ ^ 2) (reroot η a) u i = (walk (γ ^ 2) η' u i).map (af (s x) 0) := fun u k1 k2 i => by
    have hr1 : (retime (reroot η a) fun t => 1 * t) = reroot η a := by
      refine congrArg Contour.mk (funext fun v => ?_)
      show (reroot η a).η (1 * v) = (reroot η a).η v
      rw [one_mul]
    have q := walk_dilate (k := γ ^ 2) (κ := 1) (t := u) (c := reroot η a) (c' := η') one_pos (hs x) (hr1.trans hc)
      (by rw [one_mul, reroot_reroot]; exact c1 _) (c2 u) (by rw [one_mul, reroot_reroot]; exact k1) k2 i
    rw [hr1, dl_af] at q
    exact q
  have z0 : Eqv (γ ^ 2) (clocked volume (reroot η (a + 0))) := by rw [add_zero]; exact z1
  refine (lengthPair_eq ⟨p2.1.1, ?_⟩).symm
  filter_upwards [p2.1.2, g2, e1, e1'] with u k1 k2 k3 k4 i
  obtain ⟨-, S, h0S, huS, -, hG⟩ := k2.exists
  rw [k1 i, hf0]
  exact (increment_af hs0 hG h0S huS i (w1 0 z0 z1' i) (w1 u k3 k4 i)).symm

/-- The record with relative labels is the record on `[0, d]` of the re-rooted curve. -/
theorem recAt_reroot (d t : ℝ) (c : Contour) : SkB.recAt t d c.η = intervalRec (fun q : ℚ => (q : ℝ)) 0 d (reroot c t).η := by
  have h1 : SkB.recAt t d c.η = intervalRec (fun q : ℚ => (q : ℝ)) 0 d fun u => c.η (t + u) := by
    have himg : (fun u => c.η (t + u)) '' Icc 0 d = c.η '' Icc t (t + d) := by
      rw [← image_image c.η (fun u => t + u), image_const_add_Icc, add_zero]
    have hmem : ∀ x : ℝ, t + x ∈ Ioo t (t + d) ↔ x ∈ Ioo 0 d := fun x => by
      simp only [mem_Ioo, lt_add_iff_pos_right, add_lt_add_iff_left]
    funext k
    simp only [SkB.recAt, intervalRec, himg, hmem]
  rw [h1]
  exact (MoT.Pf.S23_T8a.intervalRec_image (fun q : ℚ => (q : ℝ)) 0 d (Homeomorph.subRight (c.η t)) (differentiable_id.sub_const _)
    (differentiable_id.add_const _) _).symm

/-- A similarity does not change the record. -/
theorem intervalRec_dilate {ι : Type} (q : ι → ℝ) (a b : ℝ) {m : ℂ} (hm : m ≠ 0) (c : Contour) :
    intervalRec q a b (dilate m c).η = intervalRec q a b c.η :=
  MoT.Pf.S23_T8a.intervalRec_image q a b (Homeomorph.mulLeft₀ m hm) (differentiable_id.const_mul m) (differentiable_id.const_mul m⁻¹) _

theorem n23_T8_at (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (d : ℝ) (hd : 0 < d) :
    ∃ Φ : C(ℝ, ℝ × ℝ) → (ℚ × ℚ × ℚ → OnePoint ℂ), Measurable Φ ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        ∀ τ : Ω → ℝ, AEMeasurable τ P → IndepFun τ (fun x => (h x, ξ x)) P → ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          ∀ z : C(ℝ, ℝ × ℝ), ⇑z = lengthPair γ (h x) η → SkB.recAt (τ x) d η.η = Φ (SkB.incAt (τ x) d z) := by
  obtain ⟨Φ, hΦ, H⟩ := n23_T8 γ hγ (fun q : ℚ => (q : ℝ)) (Rat.denseRange_cast (𝕜 := ℝ)) 0 d hd
  refine ⟨Φ, hΦ, fun P h ξ hC τ hτ hi => ?_⟩
  obtain ⟨h', ξ', s, hC', -, hs, -, hsim⟩ := MoT.S17BR.n17_6 γ hγ P h ξ hC τ hτ hi
  filter_upwards [hsim, path_reroot γ hγ P h ξ hC τ hτ hi h' ξ' s hC' hs hsim, H P h' ξ' hC'] with x h1 h2 h3
  dsimp only at h1 h3 ⊢
  intro z hz
  have hc : reroot (quantumCurve γ (h x) (ξ x)) (τ x) = dilate (s x) (quantumCurve γ (h' x) (ξ' x)) := congrArg Prod.snd h1
  rw [recAt_reroot, hc, intervalRec_dilate _ _ _ (ne_of (hs x))]
  -- the path of the new coupling as a continuous function
  let w : C(ℝ, ℝ × ℝ) := ⟨fun u => z (τ x + u) - z (τ x), by fun_prop⟩
  have hw : ⇑w = lengthPair γ (h' x) (quantumCurve γ (h' x) (ξ' x)) := by
    rw [h2, ← hz]; rfl
  rw [h3 w hw]
  congr 1
  ext1 u
  show (z (τ x + max 0 (min u d)) - z (τ x)) - (z (τ x + 0) - z (τ x)) = z (τ x + max 0 (min u d)) - z (τ x + 0)
  rw [add_zero, sub_self, sub_zero]

end MoT.S21BS
