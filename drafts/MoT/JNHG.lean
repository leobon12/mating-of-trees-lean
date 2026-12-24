import MoT.S28C5J
import MoT.S16ON
import MoT.Pf.S19_N19_2a
import MoT.Pf.S23_I3a

/-!
# Joining, part G: the two walks from the origin are the pair of rays of 16.C2

* `root_law`: under the law of the curve the pair (right walk, left walk) has the law `rayPair γ (4 - γ²)`.
* `wallLaw_ray`: this law has the properties `S28C5.WallLaw` with the weights `2 - γ²/2`, `2 - γ²/2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT.Anc MoT.Sk16
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin
open IGBlueprint.Lib.N32_3Fin (ae_pull id_law ctr measurable_ctr)
open IGBlueprint.Lib.N77_1Fin (curveAt curveAt_eq canonical_eq)
open MoT.S28K1 MoT.S28C5 MoT.S16C3A

/-- The field turned by an angle, reduced, is the raised field. -/
theorem nf_raise (r c : ℝ) (y : WPField r) : nf r 0 c y.rep = y.raise c := by
  show reduceField r (moveField ⊤ 0 c y.rep) = reduceField r (shift y.rep c)
  congr 1
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply (maps_top 0)]
  have : bk 0 (maps_top 0) φ = φ := by ext w; rw [bk_apply, sub_zero]
  rw [this]; exact (N21_2.shift_apply _ _ _).symm

/-- The walk along a sample of the ray of angle `θ` is the path of the normalized ray of the turned field. -/
theorem branch_eq {p : Seed} (hp : p.good) (hq : p.q < 4) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {θ : ℝ}
    {h : Ω → PlaneField} {L : Ω → Ray} (hs : RaySample (.plane p.r) p P 0 θ h L) :
    ∀ᵐ x ∂P, planeBranch 0 (L x) = (planeVersion p (nf p.r 0 (θ * p.σ) (h x))).path := by
  obtain ⟨-, -, hs⟩ := hs
  simp only [show (Background.plane p.r).U = ⊤ from rfl, ite_true] at hs
  obtain ⟨e, he, hal⟩ := hs
  have h1 : ∀ᵐ y ∂entrance p, Nice y.1 ∧ y.1.generated ∧ planeVersion p y.2 = y.1 := by
    have h2 := (N24_5.planeLaw_rayLaw hp).2.1
    rw [← N24_5.map_fst_entrance hp] at h2
    filter_upwards [ae_nice hp hq, ae_of_ae_map measurable_fst.aemeasurable h2, (N40_2Rep.planeVersion_spec hp hq).2]
      with y y1 y2 y3 using ⟨y1, y2.1, y3⟩
  filter_upwards [ae_pull he h1, hal] with x hx hx'
  obtain ⟨i, -, hi⟩ := hx'
  have hgen : (e x).generated := hx.2.1
  have h3 := N28_4.limitPath_sequence hgen (N24_5Ray.continuous_eta hgen) hx.1.top i 0
  have h4 : planeBranch 0 (L x) = (e x).path := by
    rw [hi, planeBranch, h3, N24_5Ray.path_eq]
    congr 1
    funext t
    have : IGBlueprint.translate 0 = id := by
      ext z; induction z using OnePoint.rec <;> simp [IGBlueprint.translate, atInfinity]
    rw [this]; rfl
  rw [h4]; exact congrArg PlaneRay.path hx.2.2.symm

variable {γ : ℝ}

/-- The seed of the pair of rays at the weight `4 - γ²` is the seed of the flow lines. -/
theorem seed_flow (hγ : γ ∈ Ioo 0 2) :
    (PairParameters.mk (γ ^ 2) ((4 - γ ^ 2) * lam (γ ^ 2)) ((4 - γ ^ 2) * lam (γ ^ 2) / 2)).seed 0 = sd (γ ^ 2) ∧
      (4 - γ ^ 2) * lam (γ ^ 2) / 2 / (sd (γ ^ 2)).σ = π := by
  have h0 : 0 < γ := hγ.1
  have h4 : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hl : lam (γ ^ 2) = π / γ := by
    unfold lam InteractingSLE.sleLambda; rw [Real.sqrt_sq h0.le]
  constructor
  · have hl0 : lam (γ ^ 2) ≠ 0 := by rw [hl]; positivity
    show (⟨γ ^ 2, _, 0⟩ : Seed) = Seed.flow (γ ^ 2) 0 0
    simp only [Seed.flow]
    congr 1
    show ((4 - γ ^ 2) * lam (γ ^ 2) - (4 - γ ^ 2) * lam (γ ^ 2) / 2) / lam (γ ^ 2) - 2 + ((4 - γ ^ 2) * lam (γ ^ 2) / 2 / lam (γ ^ 2) - 2) + 2 = _
    field_simp
    ring
  · rw [sd_σ, hl]
    unfold chi QuantumZipper.chiC
    rw [Real.sqrt_sq h0.le]
    have : 2 / γ - γ / 2 ≠ 0 := by
      have : 2 / γ - γ / 2 = (4 - γ ^ 2) / (2 * γ) := by field_simp; ring
      rw [this]; positivity
    have h5 : (2:ℝ) ^ 2 - γ ^ 2 ≠ 0 := by norm_num; exact h4.ne'
    field_simp
    norm_num

/-- **The two walks from the origin have the law of the pair of rays.** -/
theorem root_law (hγ : γ ∈ Ioo 0 2) :
    HasLawOn (Sfc.curveLaw γ) (fun c => ((rootWalks (γ ^ 2) c).2, (rootWalks (γ ^ 2) c).1)) (S16ON.rayPair γ (4 - γ ^ 2)) := by
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  obtain ⟨hs, hd⟩ := seed_flow hγ
  set p := sd (γ ^ 2) with hpd
  have hp : p.good := good hk
  have hq : p.q < 4 := hk.2
  have hr : 0 < p.r := N21_2.seed_r_pos hp
  have hm : Measurable fun c => ((rootWalks (γ ^ 2) c).2, (rootWalks (γ ^ 2) c).1) := measurable_swap.comp (Pf.S19_N19_2.rootWalks_spec hk).1
  refine ⟨hm.aemeasurable, ?_⟩
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L₀, -, hL, -⟩ := exists_sample hp hF 0 (π / 2)
  obtain ⟨R₀, -, hR, -⟩ := exists_sample hp hF 0 (-π / 2)
  have hP := isProb_plaw hp
  have hb : (Background.plane p.r).fits p := fits_plane hk
  have hl₀ : ordinarySample (plaw p) (.plane (period (γ ^ 2))) (γ ^ 2) 0 (π / 2) id L₀ := by
    have : ordinarySample (plaw p) (.plane p.r) (γ ^ 2) 0 (π / 2) id L₀ := ⟨hb, id_law (γ ^ 2), hL⟩
    rwa [sd_r hk] at this
  have hr₀ : ordinarySample (plaw p) (.plane (period (γ ^ 2))) (γ ^ 2) 0 (-π / 2) id R₀ := by
    have : ordinarySample (plaw p) (.plane p.r) (γ ^ 2) 0 (-π / 2) id R₀ := ⟨hb, id_law (γ ^ 2), hR⟩
    rwa [sd_r hk] at this
  have key : ∀ᵐ h ∂plaw p, ((rootWalks (γ ^ 2) (ctr (γ ^ 2) h)).2, (rootWalks (γ ^ 2) (ctr (γ ^ 2) h)).1) =
      ((planeVersion p (nf p.r 0 (-π / 2 * p.σ) h)).path, (planeVersion p (nf p.r 0 (π / 2 * p.σ) h)).path) := by
    filter_upwards [(Pf.S19_N19_2.rootWalks_spec hk).2 (plaw p) id L₀ R₀ hP hl₀ hr₀, branch_eq hp hq hL, branch_eq hp hq hR] with h h1 h2 h3
    have h1' : rootWalks (γ ^ 2) (ctr (γ ^ 2) h) = (planeBranch 0 (L₀ h), planeBranch 0 (R₀ h)) := h1
    rw [h1']; exact Prod.ext h3 h2
  have hpl : plaw p = (wpField p.r).map ModField.rep := by unfold plaw; exact N28_3.plane_background_law hp
  have mrep := N21_2.measurable_rep hr
  rw [show Sfc.curveLaw γ = (plaw p).map (ctr (γ ^ 2)) from (Pf.S19_N19_2.law_ctr hk).symm, Measure.map_map hm (measurable_ctr hk)]
  rw [hpl] at key
  rw [hpl, Measure.map_map (hm.comp (measurable_ctr hk)) mrep]
  show _ = canonicalPair _ 0
  rw [canonical_eq, hs]
  show _ = (wpField p.r).map fun h => (curveAt p 0 h.rep, curveAt p ((4 - γ ^ 2) * lam (γ ^ 2) / 2 / p.σ) h.rep)
  rw [hd]
  have hM := N29_1.measurable_modField_raise hr (-π / 2 * p.σ)
  have hw := N29_1.wpField_map_raise hp (-π / 2 * p.σ)
  have hG : AEMeasurable (fun x : WPField p.r => ((curveAt p 0 x.rep, curveAt p π x.rep) : DirectedPair)) (wpField p.r) :=
    (N74_0Fin.curve_law hp hq _).1.prodMk (N74_0Fin.curve_law hp hq _).1
  conv_rhs => rw [← hw]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [hw]; exact hG) hM.aemeasurable]
  refine Measure.map_congr ?_
  have b0 := curveAt_eq hp hq 0
  have b1 := curveAt_eq hp hq π
  rw [← hw] at b0 b1
  filter_upwards [ae_of_ae_map mrep.aemeasurable key, ae_of_ae_map hM.aemeasurable b0, ae_of_ae_map hM.aemeasurable b1] with x a0 a1 a2
  refine Eq.trans a0 (Prod.ext ?_ ?_)
  · show _ = curveAt p 0 (x.raise _).rep
    rw [a1, nf_raise, N74_3Fin.raise_raise hr, show -π / 2 * p.σ + 0 * p.σ = -π / 2 * p.σ by ring]
  · show (planeVersion p (nf p.r 0 (π / 2 * p.σ) x.rep)).path = curveAt p π (x.raise _).rep
    rw [a2, nf_raise, N74_3Fin.raise_raise hr, show -π / 2 * p.σ + π * p.σ = π / 2 * p.σ by ring]

/-- **The pair of rays has the properties `WallLaw`.** -/
theorem wallLaw_ray (hγ : γ ∈ Ioo 0 2) : WallLaw γ (2 - γ ^ 2 / 2) (2 - γ ^ 2 / 2) (S16ON.rayPair γ (4 - γ ^ 2)) := by
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hk0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  obtain ⟨pM, m1, m2, ho, k1, -⟩ := S16ON.pair_of_rays_on hγ hW
  have hO : ∀ᵐ c ∂outLaw γ (4 - γ ^ 2), S13C0.OnceDense c := S08S1.ae_onceDense hk0 (by linarith) hW
  have o1 : ∀ᵐ x ∂S16ON.rayPair γ (4 - γ ^ 2), S13C0.OnceDense x.1 := ae_of_ae_map measurable_fst.aemeasurable (by rw [m1]; exact hO)
  have o2 : ∀ᵐ x ∂S16ON.rayPair γ (4 - γ ^ 2), S13C0.OnceDense x.2 := ae_of_ae_map measurable_snd.aemeasurable (by rw [m2]; exact hO)
  have key : ∀ᵐ x ∂S16ON.rayPair γ (4 - γ ^ 2), ∃ a b : Passage, Mid a b ∧ pj a = x.1 ∧ pj b = x.2 :=
    ho.mono fun x ⟨a, b, h⟩ => ⟨a, b, mid_of h, h.1.2, h.2.1.2⟩
  have eR : ∀ {a b : Passage}, AB .right (pj a) (pj b) = wal a b := fun {a b} => by funext s; cases s <;> rfl
  have eL : ∀ {a b : Passage}, Mid a b → AB .left (pj a) (pj b) = wal b (a.translate 1) := fun {a b} M => by
    rw [← wal_next M.ab]; funext s; cases s <;> rfl
  have e1 : (4 - γ ^ 2) / 2 - 2 = 2 - γ ^ 2 / 2 - 2 := by ring
  refine ⟨by rw [m1]; congr 1; ring, ?_, ?_, ?_, ?_⟩
  · have := k1
    unfold S16ON.midLaw at this
    rwa [e1] at this
  · filter_upwards [key, o1, o2] with x ⟨a, b, M, h1, h2⟩ a1 a2
    rw [← h1] at a1 ⊢
    rw [← h2] at a2 ⊢
    exact two_of M.ab M.ba a1 a2
  · filter_upwards [key] with x ⟨a, b, M, h1, h2⟩ s
    rw [← h1, ← h2]
    cases s
    · rw [eL M]; exact wal_zero M.ba _
    · rw [eR]; exact wal_zero M.ab _
  · filter_upwards [key] with x ⟨a, b, M, h1, h2⟩ s p p' hp hp' hl
    rw [← h1, ← h2] at hp hp'
    cases s
    · exact hl
    · rw [eR] at hp hp'
      exact (sec_order ⟨M.ab, .inl M.ba⟩ hp hp').2 hl

end MoT.JNH
