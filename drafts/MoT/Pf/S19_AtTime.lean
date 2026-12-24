import MoT.Pf.S19_AtTimea
import MoT.Pf.S19_N19_3i

/-!
# From time `t` to time `0`

The field and the curve re-rooted at `t` and dilated by `a⁻¹` are again a coupling `(h', ξ')` (`exists_moved`). So a
fact which holds for almost every sample of every coupling at time `0` holds for `(h', ξ')`, and the dictionary below
reads it at time `t` of `(h, ξ)`. Here `Φ = moveMap a (η t)` is `z ↦ a z + η(t)`, `η` and `η'` are the two curves.

* points, field: `Moved.point`, `Moved.field_eq` (`h' = chg γ ⊤ Φ h`);
* halves, windows, outward curves: `Moved.halfImage`, `Moved.onSphere`, `Moved.outward`;
* components, blocks and pieces: `isComp_move`, `blockChart_move`, `isPiece_move`, with `exists_timed` for the time of
  `A.map Φ`; `Timed.inBlock` for the block of a curve in a region;
* walks: `walk_fixed` (every `s`, almost every sample) and `walk_ae` (almost every sample, almost every `s`);
* lengths of walks: `wallLen_move`, `wallLen_fixed`, `wallLen_ae`;
* the pair of length processes: `lengthPair_moved`, in S19_AtTimeZ.lean, because it rests on Theorem 19.3;
* filled halves: `MoT.Pf.S19_N19_3.isHalf_reroot` has them, with the same chains of surfaces, so that `bankLen`, which
  reads only the fields of a chain, does not change.
-/

set_option autoImplicit false
noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Topology IGBlueprint OnePoint
open MoT.Sfc
open scoped unitInterval Topology

namespace MoT.Pf.S19_AtTime
open MoT MoT.Pf.S18_N4

/-- `(h', c')` is `(h, c)` re-rooted at the time `t` and dilated by `a⁻¹`. -/
structure Moved (γ : ℝ) (h h' : PlaneField) (c c' : Contour) (t a : ℝ) : Prop where
  pos : 0 < a
  field : h' = MoT.chg γ ⊤ (fun z => (a : ℂ) * z) (rerootField γ h c t)
  curve : c' = dilate ((a : ℂ)⁻¹) (reroot c t)

/-- `z ↦ a z + v`, on the sphere. -/
def moveMap (a : ℝ) (v : ℂ) : Sph ≃ₜ Sph :=
  if h : (a : ℂ) ≠ 0 then aff (a : ℂ) v h else Homeomorph.refl Sph

theorem moveMap_eq {a : ℝ} (ha : 0 < a) (v : ℂ) :
    moveMap a v = aff (a : ℂ) v (Complex.ofReal_ne_zero.2 ha.ne') := dif_pos _

theorem moveMap_pt {a : ℝ} (ha : 0 < a) (v z : ℂ) : moveMap a v (pt z) = pt ((a : ℂ) * z + v) := by
  rw [moveMap_eq ha]
  rfl

theorem moveMap_pole {a : ℝ} (ha : 0 < a) (v : ℂ) : moveMap a v pole = pole := by
  rw [moveMap_eq ha]
  rfl

theorem moveMap_affS {a : ℝ} (ha : 0 < a) (v : ℂ) : moveMap a v = MoT.Pf.S19_N19_3.affS a ha v := by
  refine Homeomorph.ext fun x => ?_
  induction x using OnePoint.rec with
  | infty => exact (moveMap_pole ha v).trans (MoT.Pf.S19_N19_3.affS_pole a ha v).symm
  | coe z => exact (moveMap_pt ha v z).trans (MoT.Pf.S19_N19_3.affS_pt a ha v z).symm

namespace Moved

variable {γ : ℝ} {h h' : PlaneField} {c c' : Contour} {t a : ℝ}

theorem point (M : Moved γ h h' c c' t a) (s : ℝ) : (a : ℂ) * c'.η s + c.η t = c.η (t + s) := by
  rw [M.curve]
  exact MoT.Pf.S19_N19_3.aff_dilate_reroot M.pos c t s

theorem field_eq (M : Moved γ h h' c c' t a) : h' = MoT.chg γ ⊤ (fun z => (a : ℂ) * z + c.η t) h := by
  have ha : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 M.pos.ne'
  have h1 : Conf (fun z => z + c.η t) ⊤ ⊤ := by
    have e : (fun z : ℂ => z + c.η t) = fun z => 1 * z + c.η t := by
      funext z
      rw [one_mul]
    rw [e]
    exact conf_affine one_ne_zero _
  have h2 : Conf (fun z => (a : ℂ) * z) ⊤ ⊤ := by
    have e : (fun z : ℂ => (a : ℂ) * z) = fun z => (a : ℂ) * z + 0 := by
      funext z
      rw [add_zero]
    rw [e]
    exact conf_affine ha _
  rw [M.field]
  unfold rerootField
  rw [MoT.chg_comp γ h1 h2]
  rfl

theorem proper (M : Moved γ h h' c c' t a) (hc : c.proper) : c'.proper := by
  rw [M.curve]
  exact MoT.Pf.S19_N19_3.proper_dilate_reroot hc M.pos t

theorem halfImage (M : Moved γ h h' c c' t a) (e : Side) :
    MoT.Sfc.halfImage c t e = (fun z => (a : ℂ) * z + c.η t) '' MoT.Sfc.halfImage c' 0 e := by
  rw [M.curve]
  exact MoT.Pf.S19_N19_3.halfImage_aff M.pos t e

theorem onSphere (M : Moved γ h h' c c' t a) (e : Side) :
    IGBlueprint.onSphere (win (MoT.Sfc.halfImage c t e)) =
      moveMap a (c.η t) '' IGBlueprint.onSphere (win (MoT.Sfc.halfImage c' 0 e)) := by
  rw [M.curve, moveMap_affS M.pos]
  exact MoT.Pf.S19_N19_3.onSphere_aff M.pos t e

theorem outward (M : Moved γ h h' c c' t a) (hc : c.proper) (e : Side) :
    MoT.Sfc.outward c t e = (MoT.Sfc.outward c' 0 e).map (moveMap a (c.η t)) := by
  have hc' := MoT.Pf.S19_N19_3.proper_dilate_reroot hc M.pos t
  rw [M.curve, moveMap_affS M.pos, MoT.Pf.S19_N19_3.outward_eq hc t e, MoT.Pf.S19_N19_3.outward_eq hc' 0 e,
    MoT.Pf.S19_N19_3.map_univ]
  exact congrArg Curve.ofRaw (DFunLike.ext _ _ fun u => MoT.Pf.S19_N19_3.outRaw_aff hc M.pos t e u)

end Moved

/-! ### The coupling -/

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h h' : Ω → PlaneField} {ξ ξ' : Ω → Contour}

/-- **The field and the curve seen from time `t` are again a coupling.** A fact which holds almost surely at time `0`
for every coupling therefore holds for `(h', ξ')`. -/
theorem exists_moved (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∃ (h' : Ω → PlaneField) (ξ' : Ω → Contour) (a : Ω → ℝ), Coupled γ P h' ξ' ∧
      AEMeasurable (fun x => quantumCurve γ (h' x) (ξ' x)) P ∧
      ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x) := by
  have harea : ∀ᵐ c ∂curveLaw γ, c.atArea := (MoT.Pf.S17_N1.n17_1 γ hγ).mono fun _ h => h.1
  obtain ⟨h', ξ', a, hC', hm, hae⟩ := MoT.Pf.S19_N19_3.coupled_reroot_meas hC (MoT.Pf.S17_N17_3c.inputs hγ).meas
    harea (MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC) t (MoT.Pf.S17_N17_6.n17_6_pair γ hγ P h ξ hC t)
  exact ⟨h', ξ', a, hC', hm, hae.mono fun x hx => ⟨hx.1, hx.2.1, hx.2.2⟩⟩

/-! ### Walks -/

/-- `c` is an area-time contour run with another clock which keeps the time `0`. -/
def Nice (c : Contour) : Prop :=
  ∃ (e : Contour) (τ : ℝ ≃o ℝ), τ 0 = 0 ∧ c = retime e τ ∧ e.areaTime ∧ Continuous e.η ∧ e.η 0 = 0

theorem ae_nice (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) : ∀ᵐ x ∂P, Nice (quantumCurve γ (h x) (ξ x)) := by
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (flowing_sq hγ)
  have h1 : ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md := by
    rw [← hC.curve.2] at hmd
    exact ae_of_ae_map hC.curve.1 hmd
  filter_upwards [h1, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hm hq
  obtain ⟨-, -, -, -, -, τ, -, h0, hx⟩ := hq
  refine ⟨ξ x, τ.symm, (τ.symm_apply_eq).2 h0.symm, ?_, MoT.Pf.S17_N17_2.area_of_md hm, hm.1.1.1.1, hm.1.2.1⟩
  refine congrArg Contour.mk (funext fun s => ?_)
  have := congrArg (fun c : Contour => c.η (τ.symm s)) hx
  simp only [retime, Function.comp_apply, τ.apply_symm_apply] at this
  exact this.symm

/-- The property of an area-time contour which the walks need: see `MoT.Pf.S18_N4.ae_wit`. -/
def Walked (γ : ℝ) (d : Contour) : Prop := ∀ i, Wit γ i d (rootWalk (γ ^ 2) i d)

theorem walk_move {c c' : Contour} {t a s : ℝ} (ha : 0 < a) (hc' : c' = dilate ((a : ℂ)⁻¹) (reroot c t))
    (hc : Nice c) (W : Walked γ (clocked volume (reroot c (t + s))))
    (W' : Walked γ (clocked volume (reroot c' s))) (i : Side) :
    walk (γ ^ 2) c (t + s) i = (walk (γ ^ 2) c' s i).map (moveMap a (c.η t)) := by
  obtain ⟨e₁, τ, h0, hη, hA, hcont, h00⟩ := hc
  set e₀ := reroot e₁ (τ (t + s)) with he₀
  have he₀c : Continuous e₀.η := (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
  have he₀A : e₀.areaTime := areaTime_reroot hA _
  have he₀0 : e₀.η 0 = 0 := by simp [he₀, reroot]
  obtain ⟨τ', h0', hre⟩ := reroot_retime e₁ τ (t + s)
  rw [← hη] at hre
  have hcl : clocked volume (reroot c (t + s)) = e₀ := by
    rw [hre]
    exact clocked_unique he₀A τ' h0' rfl
  have hac : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hrs : reroot c' s = dilate ((a : ℂ)⁻¹) (reroot c (t + s)) := by
    rw [hc']
    refine congrArg Contour.mk (funext fun u => ?_)
    show (a : ℂ)⁻¹ * (c.η (t + (s + u)) - c.η t) - (a : ℂ)⁻¹ * (c.η (t + s) - c.η t) =
      (a : ℂ)⁻¹ * (c.η (t + s + u) - c.η (t + s))
    rw [add_assoc]
    ring
  have hb2 : (0 : ℝ) < (a⁻¹) ^ 2 := pow_pos (inv_pos.2 ha) 2
  have hHA : (Hb a⁻¹ e₀).areaTime := by
    have hl : (((a⁻¹) ^ 2)⁻¹ : ℝ) = ‖(a : ℂ)‖ ^ 2 := by
      rw [inv_pow, inv_inv, Complex.norm_real, Real.norm_of_nonneg ha.le]
    have := MoT.Pf.S23_P1.areaTime_moved he₀A (a := (a : ℂ)) hac (l := ((a⁻¹) ^ 2)⁻¹) (z₀ := 0) (t₀ := 0) hl he₀0
    rw [reroot_zero he₀0] at this
    have e : Hb a⁻¹ e₀ = retime (dilate (a : ℂ)⁻¹ e₀) fun s => ((a⁻¹) ^ 2)⁻¹ * s := by
      refine congrArg Contour.mk (funext fun v => ?_)
      show ((a⁻¹ : ℝ) : ℂ) * e₀.η (((a⁻¹) ^ 2)⁻¹ * v) = (a : ℂ)⁻¹ * e₀.η (((a⁻¹) ^ 2)⁻¹ * v)
      rw [Complex.ofReal_inv]
    rw [e]
    exact this
  have hcl' : clocked volume (reroot c' s) = Hb a⁻¹ e₀ := by
    have hdil : reroot c' s = retime (Hb a⁻¹ e₀) (τ'.trans (OrderIso.mulLeft₀ _ hb2)) := by
      rw [hrs, hre]
      refine congrArg Contour.mk (funext fun u => ?_)
      simp only [dilate, retime, Hb, Function.comp_apply, OrderIso.trans_apply, OrderIso.mulLeft₀_apply,
        inv_mul_cancel_left₀ hb2.ne', Complex.ofReal_inv]
      rfl
    rw [hdil]
    refine clocked_unique hHA _ ?_ rfl
    show (a⁻¹) ^ 2 * τ' 0 = 0
    rw [h0', mul_zero]
  set β := Real.log a with hβ
  have hbe : Real.exp β = a := Real.exp_log ha
  rw [hcl] at W
  rw [hcl'] at W'
  have hB : rootWalk (γ ^ 2) i e₀ = (rootWalk (γ ^ 2) i (Hb a⁻¹ e₀)).map (dil β) := by
    refine wit_unique (W i) ?_
    have h1 := (measurePreserving_add_right volume β).quasiMeasurePreserving.ae (W' i)
    refine h1.mono fun r hr => ?_
    have e1 : Hb (Real.exp (r + β)) (Hb a⁻¹ e₀) = Hb (Real.exp r) e₀ := by
      rw [Hb_Hb, Real.exp_add, hbe, mul_inv_cancel_right₀ ha.ne']
    rw [e1] at hr
    rw [← hr, map_dil]
    congr 2
    ring
  have w1 : walk (γ ^ 2) c (t + s) i =
      (rootWalk (γ ^ 2) i e₀).map (IGBlueprint.translate (c.η (t + s))) := by
    unfold walk rootWalk
    rw [hcl]
  have w2 : walk (γ ^ 2) c' s i = (rootWalk (γ ^ 2) i (Hb a⁻¹ e₀)).map (IGBlueprint.translate (c'.η s)) := by
    unfold walk rootWalk
    rw [hcl']
  have htr : ∀ v : ℂ, IGBlueprint.translate v = (aff 1 v one_ne_zero : Sph → Sph) := fun v => by
    funext y
    induction y using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show IGBlueprint.translate v (pt z) = aff 1 v one_ne_zero (pt z)
      rw [aff_pt, one_mul]
      rfl
  have hdl : dil β = (aff (a : ℂ) 0 hac : Sph → Sph) := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z =>
      show dil β (pt z) = aff (a : ℂ) 0 hac (pt z)
      rw [aff_pt, dil_pt, hbe, add_zero]
  have key : ∀ (A : Curve) (Φ Ψ : Sph ≃ₜ Sph), (A.map Φ).map Ψ = A.map (Ψ ∘ Φ) := fun A Φ Ψ =>
    IGBlueprint.Lib.N67_1Fin.map_map' Φ.continuous.continuousOn Ψ.continuous.continuousOn
  rw [w1, w2, hB, hdl, htr, htr, moveMap_eq ha, key, key]
  congr 1
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z =>
    show pt (1 * ((a : ℂ) * z + 0) + c.η (t + s)) = pt ((a : ℂ) * (1 * z + c'.η s) + c.η t)
    have hp : (a : ℂ) * c'.η s + c.η t = c.η (t + s) := by
      rw [hc']
      exact MoT.Pf.S19_N19_3.aff_dilate_reroot ha c t s
    rw [← hp]
    congr 1
    ring

theorem walked_fixed (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (t : ℝ) :
    ∀ᵐ x ∂P, Walked γ (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
  haveI : IsProbabilityMeasure (curveLaw γ) := by
    haveI := hC.prob
    rw [← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  exact reroot_ac γ hγ P h ξ hC t (Walked γ) (ae_wit hγ)

theorem walked_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, Walked γ (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
  haveI := hC.prob
  haveI : IsProbabilityMeasure (curveLaw γ) := by
    rw [← hC.curve.2]
    exact (Measure.isProbabilityMeasure_map_iff hC.curve.1).2 inferInstance
  set η := fun x => quantumCurve γ (h x) (ξ x) with hηdef
  have hηm : AEMeasurable η P := measurable_snd.comp_aemeasurable (MoT.Pf.S17_N17_6.n17_6_pair γ hγ P h ξ hC 0).1
  set ηm := hηm.mk η with hηmk
  have hmm : Measurable ηm := hηm.measurable_mk
  obtain ⟨E, hE, hEw, hEae⟩ := full_inside (ae_wit (γ := γ) hγ)
  obtain ⟨Et, hEt, hEiff⟩ := read_set (X := Unit) (S := {q | q.2 ∈ E}) (measurable_snd hE)
  have nice : ∀ᵐ x ∂P, η x = ηm x ∧ Nice (η x) := hηm.ae_eq_mk.and (ae_nice hγ hC)
  have hread : ∀ x t, Nice (η x) → ∃ d : Contour, clocked volume (reroot (η x) t) = d ∧ Continuous d.η ∧
      areaRead (rr t (η x)) = d.η := by
    rintro x t ⟨e₁, τ, h0, hη, hA, hcont, h00⟩
    have he₀c : Continuous (reroot e₁ (τ t)).η :=
      (hcont.comp (continuous_const.add continuous_id)).sub continuous_const
    have he₀A : (reroot e₁ (τ t)).areaTime := areaTime_reroot hA _
    have hηc : Continuous (η x).η := by
      rw [hη]
      exact hcont.comp τ.continuous
    obtain ⟨τ', h0', hre⟩ := reroot_retime e₁ τ t
    rw [← hη] at hre
    refine ⟨reroot e₁ (τ t), ?_, he₀c, ?_⟩
    · rw [hre]
      exact clocked_unique he₀A τ' h0' rfl
    · rw [rr_eq hηc, hre]
      exact areaRead_retime he₀c he₀A τ' h0'
  have hEtP : ∀ t : ℝ, ∀ᵐ x ∂P, ((), areaRead (rr t (ηm x))) ∈ Et := fun t => by
    filter_upwards [reroot_ac γ hγ P h ξ hC t (fun d => d ∈ E) hEae, nice] with x hx hn
    obtain ⟨d, h1, h2, h3⟩ := hread x t hn.2
    rw [← hn.1, h3]
    change clocked volume (reroot (η x) t) ∈ E at hx
    rw [h1] at hx
    exact (hEiff () d h2).1 hx
  have hmeas : MeasurableSet {w : ℝ × Ω | ((), areaRead (rr w.1 (ηm w.2))) ∈ Et} := by
    have h1 : Measurable fun w : ℝ × Ω => rr w.1 (ηm w.2) :=
      measurable_rr.comp (g := fun q : ℝ × Contour => rr q.1 q.2) (f := fun w : ℝ × Ω => (w.1, ηm w.2))
        (measurable_fst.prodMk (hmm.comp measurable_snd))
    exact (measurable_const.prodMk (measurable_areaRead.comp h1)) hEt
  have h4 := (Measure.ae_prod_iff_ae_ae (μ := volume) (ν := P) hmeas).2 (Eventually.of_forall hEtP)
  have h5 := (Measure.measurePreserving_swap (μ := P) (ν := volume)).quasiMeasurePreserving.ae h4
  filter_upwards [Measure.ae_ae_of_ae_prod h5, nice] with x hx hn
  refine hx.mono fun t ht => ?_
  obtain ⟨d, h1, h2, h3⟩ := hread x t hn.2
  change ((), areaRead (rr t (ηm x))) ∈ Et at ht
  rw [← hn.1, h3] at ht
  rw [h1]
  exact hEw d ((hEiff () d h2).2 ht)

variable {a : Ω → ℝ} {t : ℝ}

/-- **(1)** The walk at time `t + s` is the walk of the moved curve at time `s`, moved back. -/
theorem walk_fixed (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hC' : Coupled γ P h' ξ')
    (M : ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x))
    (s : ℝ) :
    ∀ᵐ x ∂P, ∀ i, walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) (t + s) i =
      (walk (γ ^ 2) (quantumCurve γ (h' x) (ξ' x)) s i).map
        (moveMap (a x) ((quantumCurve γ (h x) (ξ x)).η t)) := by
  filter_upwards [M, ae_nice hγ hC, walked_fixed hγ hC (t + s), walked_fixed hγ hC' s] with x m n w w' i
  exact walk_move m.pos m.curve n w w' i

theorem walk_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hC' : Coupled γ P h' ξ')
    (M : ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x)) :
    ∀ᵐ x ∂P, ∀ᵐ s : ℝ, ∀ i, walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) (t + s) i =
      (walk (γ ^ 2) (quantumCurve γ (h' x) (ξ' x)) s i).map
        (moveMap (a x) ((quantumCurve γ (h x) (ξ x)).η t)) := by
  filter_upwards [M, ae_nice hγ hC, walked_ae hγ hC, walked_ae hγ hC'] with x m n w w'
  have h1 := (measurePreserving_add_left volume t).quasiMeasurePreserving.ae w
  filter_upwards [h1, w'] with s hs hs' i
  exact walk_move m.pos m.curve n hs hs' i

/-! ### Lengths -/

/-- The length of a directed curve moves with the plane. -/
theorem wallLen_move {g g' : PlaneField} {A' : Curve} {b v : ℂ} (hb : b ≠ 0)
    (hg : g' = MoT.chg γ ⊤ (fun z => b * z + v) g) {Φ : Sph ≃ₜ Sph} (hΦ : ∀ z, Φ (pt z) = pt (b * z + v))
    (hpole : Φ pole = pole) (hs : A'.start ≠ pole) (hf : A'.finish = pole)
    (hL : IsCommonLength γ g' A' (wallLen γ g' A')) :
    ∃ e : ℝ ≃o ℝ, Timed A' Φ e ∧ IsCommonLength γ g (A'.map Φ) ((wallLen γ g' A').map e) ∧
      wallLen γ g (A'.map Φ) = (wallLen γ g' A').map e := by
  obtain ⟨e, H⟩ := exists_timed (A := A') (by rw [hf]; exact hs) Φ
  set ν := wallLen γ g' A' with hν
  set A := A'.map Φ with hA
  have hfin : A.finish = pole := by
    have := H.run 1
    rw [H.one] at this
    show A.run 1 = pole
    rw [this, show A'.run 1 = pole from hf, hpole]
  have hback : ∀ t, A'.run (e.symm t) = Φ.symm (A.run t) := fun t => by
    have := H.run (e.symm t)
    rw [e.apply_symm_apply] at this
    rw [this, Φ.symm_apply_apply]
  have hsymm : ∀ z, Φ.symm (pt z) = pt (b⁻¹ * z + -(b⁻¹ * v)) := fun z => by
    rw [Φ.symm_apply_eq, hΦ]
    congr 1
    field_simp
    ring
  have hsymmpole : Φ.symm pole = pole := by rw [Φ.symm_apply_eq, hpole]
  have es0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, H.zero]
  have es1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, H.one]
  set m : Measure ℝ := ν.map e with hm
  have hem : Measurable e := e.continuous.measurable
  have hmap : ∀ s, MeasurableSet s → m s = ν (e ⁻¹' s) := fun s hs => Measure.map_apply hem hs
  have hpre : ∀ s : Set ℝ, e ⁻¹' s = e.symm '' s := fun s => by
    ext t
    constructor
    · exact fun ht => ⟨e t, ht, e.symm_apply_apply t⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, e.apply_symm_apply]
  have hcommon : IsCommonLength γ g A m := by
    intro i
    constructor
    · have hsub : e ⁻¹' (seen A i)ᶜ ⊆ (seen A' i)ᶜ := by
        intro t ht hmem
        obtain ⟨F, J, u, hc, x, hx, rfl⟩ := hmem
        exact ht ⟨_, J, _, chart_move H.zero H.one H.run hΦ hpole hc, x, hx, rfl⟩
      have hms : MeasurableSet (seen A i) := by
        have : seen A i = ⋃ p : {p : SphereMap × Set ℝ × (ℝ → ℝ) // ShoreChart A i p.1 p.2.1 p.2.2},
            p.1.2.2 '' p.1.2.1 := by
          ext t
          simp only [seen, mem_ofPred_eq, mem_iUnion]
          exact ⟨fun ⟨F, J, u, q1, q2⟩ => ⟨⟨(F, J, u), q1⟩, q2⟩, fun ⟨p, hp⟩ => ⟨_, _, _, p.2, hp⟩⟩
        rw [this]
        exact (isOpen_iUnion fun p => p.2.isOpen_image).measurableSet
      rw [hmap _ hms.compl]
      exact measure_mono_null hsub (hL i).1
    · intro F J u hc
      have hc' : ShoreChart A' i (Φ.symm ∘ F) J (e.symm ∘ u) :=
        chart_move es0 es1 hback hsymm hsymmpole hc
      have key := (hL i).2 _ _ _ hc'
      have hcf := conf_chart (hf) hc'
      have hcF := conf_chart hfin hc
      have heq : EqOn ((fun z => b * z + v) ∘ localCoord (Φ.symm ∘ F)) (localCoord F) (points hWin) := by
        intro z hz
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hcF.2 z hz)
        show b * value (Φ.symm (F (pt z))) + v = value (F (pt z))
        rw [← hw]
        show b * value (Φ.symm (pt w)) + v = value (pt w)
        rw [hsymm]
        show b * (b⁻¹ * w + -(b⁻¹ * v)) + v = w
        field_simp
        ring
      have hchg : MoT.chg γ hWin (localCoord (Φ.symm ∘ F)) g' = MoT.chg γ hWin (localCoord F) g := by
        rw [hg, MoT.chg_comp γ (conf_affine hb v) hcf.1]
        refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window g heq fun z hz => ?_
        have hd := heq.deriv hWin.isOpen hz
        simp only [corr, hd]
      rw [hchg] at key
      have hJ : MeasurableSet J := hc.isOpen.measurableSet
      have hmJ : MeasurableSet (u '' J) := (hc.isOpen_image).measurableSet
      have hae : AEMeasurable (e.symm ∘ u) ((qLenOn γ J (MoT.chg γ hWin (localCoord F) g)).restrict J) :=
        e.symm.continuous.measurable.comp_aemeasurable (hc.cont.aemeasurable hJ)
      rw [hm, Measure.restrict_map hem hmJ, hpre, ← image_comp, key,
        AEMeasurable.map_map_of_aemeasurable hem.aemeasurable hae]
      congr 1
      funext x
      exact e.apply_symm_apply (u x)
  exact ⟨e, H, hcommon, wallLen_eq hcommon⟩

/-- **(2)** The length of the walk at time `t + s` is the length of the walk of the moved curve at time `s`, with the
change of time `e` of the curve. -/
def LenAt (γ : ℝ) (g g' : PlaneField) (c c' : Contour) (t a s : ℝ) : Prop :=
  ∀ i, ∃ e : ℝ ≃o ℝ, Timed (walk (γ ^ 2) c' s i) (moveMap a (c.η t)) e ∧
    IsCommonLength γ g (walk (γ ^ 2) c (t + s) i) ((wallLen γ g' (walk (γ ^ 2) c' s i)).map e) ∧
    wallLen γ g (walk (γ ^ 2) c (t + s) i) = (wallLen γ g' (walk (γ ^ 2) c' s i)).map e

theorem lenAt_of {g g' : PlaneField} {c c' : Contour} {t a s : ℝ} (M : Moved γ g g' c c' t a)
    (W : ∀ i, walk (γ ^ 2) c (t + s) i = (walk (γ ^ 2) c' s i).map (moveMap a (c.η t)))
    (E : ∀ i, (walk (γ ^ 2) c' s i).start = pt (c'.η s) ∧ (walk (γ ^ 2) c' s i).finish = pole ∧
      IsCommonLength γ g' (walk (γ ^ 2) c' s i) (wallLen γ g' (walk (γ ^ 2) c' s i))) :
    LenAt γ g g' c c' t a s := by
  intro i
  rw [W i]
  exact wallLen_move (Complex.ofReal_ne_zero.2 M.pos.ne') M.field_eq (moveMap_pt M.pos _) (moveMap_pole M.pos _)
    (by rw [(E i).1]; exact OnePoint.coe_ne_infty _) (E i).2.1 (E i).2.2

theorem wallLen_fixed (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hC' : Coupled γ P h' ξ')
    (M : ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x))
    (s : ℝ) :
    ∀ᵐ x ∂P, LenAt γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x) s := by
  filter_upwards [M, walk_fixed hγ hC hC' M s, (atTime_all γ hγ P h' ξ' hC').1 s] with x m w l
  exact lenAt_of m w fun i => ⟨(l i).1.1.1, (l i).1.1.2.1, (l i).1.2.1.1⟩

theorem wallLen_ae (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hC' : Coupled γ P h' ξ')
    (M : ∀ᵐ x ∂P, Moved γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x)) :
    ∀ᵐ x ∂P, ∀ᵐ s : ℝ,
      LenAt γ (h x) (h' x) (quantumCurve γ (h x) (ξ x)) (quantumCurve γ (h' x) (ξ' x)) t (a x) s := by
  haveI := hC'.prob
  have h5 := (Measure.measurePreserving_swap (μ := P) (ν := volume)).quasiMeasurePreserving.ae
    (atTime_all γ hγ P h' ξ' hC').2
  filter_upwards [M, walk_ae hγ hC hC' M, Measure.ae_ae_of_ae_prod h5] with x m w l
  filter_upwards [w, l] with s hw hl
  exact lenAt_of m hw fun i => ⟨(hl i).1.1.1, (hl i).1.1.2.1, (hl i).1.2.1.1⟩

/-! ### The pair of length processes -/

/-- (19.1) is the same for the moved curves. -/
theorem netLen_move {g g' : PlaneField} {A B : Curve} {Φ : Sph ≃ₜ Sph} {eA eB : ℝ ≃o ℝ} (HA : Timed A Φ eA)
    (HB : Timed B Φ eB) (hA : wallLen γ g (A.map Φ) = (wallLen γ g' A).map eA)
    (hB : wallLen γ g (B.map Φ) = (wallLen γ g' B).map eB)
    (hm : A ≠ B → IsLeast (A.tailPairs B) (A.merger B)) :
    netLen γ g (A.map Φ) (B.map Φ) = netLen γ g' A B := by
  unfold netLen
  by_cases h : A = B
  · rw [if_pos h, if_pos (by rw [h])]
  rw [if_neg h, if_neg (fun h' => h (map_cancel Φ h')), merger_move HA HB (hm h), hA, hB]
  have key : ∀ (ν : Measure ℝ) (e : ℝ ≃o ℝ), e 0 = 0 → ∀ p, (ν.map e) (Icc 0 (e p)) = ν (Icc 0 p) :=
    fun ν e h0 p => by
      have h1 : e.symm 0 = 0 := by rw [e.symm_apply_eq, h0]
      rw [Measure.map_apply e.continuous.measurable measurableSet_Icc, e.preimage_Icc, h1, e.symm_apply_apply]
  dsimp only
  rw [key _ _ HA.zero, key _ _ HB.zero]

end MoT.Pf.S19_AtTime
