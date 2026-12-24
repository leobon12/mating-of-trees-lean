import MoT.SfcLength
import MoT.SrfGroup
import IGBlueprint.Lib.N62_7FinCrv
import IGBlueprint.Lib.N47_2FinPasClk
import IGBlueprint.Lib.N30_1ExteriorNormalization
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N61_1

/-!
# 19.N19.7, part A: the net length of two walks under `z ↦ a z + b`, `a ≠ 0` complex

The same for `b = 0`, `a > 0` is `S26TRAB`; here both the re-rooting (translations) and a similarity with a complex factor are needed. `Sim a b e A A'`:
the curve `A'` is `a A + b`, with the change `e` of the normalized clock. `netLen_af`: the net length does not change. All is deterministic.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRB

open MoT.Sfc IGBlueprint.Lib

/-! ### The affine maps -/

/-- `z ↦ a z + b`. -/
def fn (a b : ℂ) : ℂ → ℂ := fun z => a * z + b

/-- The same on the sphere. -/
def af (a b : ℂ) : SphereMap := atInfinity (fn a b)

/-- The constant of the inverse map `fn a⁻¹ (ib a b)`. -/
def ib (a b : ℂ) : ℂ := -(a⁻¹ * b)

def ah (a b : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight b)).onePointCongr

theorem ah_coe (a b : ℂ) (ha : a ≠ 0) : (ah a b ha : Sph → Sph) = af a b := rfl

variable {a b : ℂ}

theorem af_cont (ha : a ≠ 0) : Continuous (af a b) := (ah a b ha).continuous

theorem af_inj (ha : a ≠ 0) : Function.Injective (af a b) := (ah a b ha).injective

theorem fn_fn (a b c d : ℂ) : fn a b ∘ fn c d = fn (a * c) (a * d + b) := by
  funext z; simp only [fn, Function.comp]; ring

theorem af_af (a b c d : ℂ) : af a b ∘ af c d = af (a * c) (a * d + b) := by
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (congrFun (fn_fn a b c d) z)

theorem af_one : af 1 0 = id := by
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (by simp [fn])

theorem inv_af (ha : a ≠ 0) : af a⁻¹ (ib a b) ∘ af a b = id := by
  rw [af_af, inv_mul_cancel₀ ha, ib, add_neg_cancel, af_one]

theorem af_inv (ha : a ≠ 0) : af a b ∘ af a⁻¹ (ib a b) = id := by
  rw [af_af, mul_inv_cancel₀ ha, ib, mul_neg, mul_inv_cancel_left₀ ha, neg_add_cancel, af_one]

theorem ib_ib (ha : a ≠ 0) : ib a⁻¹ (ib a b) = b := by
  rw [ib, ib, inv_inv, mul_neg, neg_neg, mul_inv_cancel_left₀ ha]

theorem fn_inv (ha : a ≠ 0) (z : ℂ) : fn a⁻¹ (ib a b) (fn a b z) = z := by
  simp only [fn, ib]; field_simp; ring

theorem map_af {c d : ℂ} (ha : a ≠ 0) (hc : c ≠ 0) (X : Curve) : (X.map (af c d)).map (af a b) = X.map (af (a * c) (a * d + b)) := by
  rw [N61_1.map_comp_curve (af_cont hc) (af_cont ha), af_af]

theorem map_id' (Z : Curve) : Z.map id = Z := N62_7Fin.ofFun_run Z

theorem map_af_inj (ha : a ≠ 0) {X Y : Curve} (h : X.map (af a b) = Y.map (af a b)) : X = Y := by
  have h1 := congrArg (fun Z : Curve => Z.map (af a⁻¹ (ib a b))) h
  simpa only [N61_1.map_comp_curve (af_cont ha) (af_cont (inv_ne_zero ha)), inv_af ha, map_id'] using h1

theorem af_pole {x : Sph} : af a b x = pole ↔ x = pole := by
  cases x using OnePoint.rec with
  | infty => exact iff_of_true rfl rfl
  | coe w => exact iff_of_false (OnePoint.coe_ne_infty _) (OnePoint.coe_ne_infty _)

theorem conf_fn (ha : a ≠ 0) : Conf (fn a b) ⊤ ⊤ where
  diff := ((differentiable_id.const_mul a).add_const b).differentiableOn
  inj := fun _ _ _ _ h => mul_left_cancel₀ ha (add_right_cancel h)
  maps _ _ := trivial

/-! ### Curves -/

/-- The curve `A'` is `a A + b`, with the change of clock `e`. -/
structure Sim (a b : ℂ) (e : ℝ ≃o ℝ) (A A' : Curve) : Prop where
  ne : a ≠ 0
  zero : e 0 = 0
  one : e 1 = 1
  run : ∀ t ∈ Icc (0 : ℝ) 1, A'.run (e t) = af a b (A.run t)

variable {e : ℝ ≃o ℝ} {A A' : Curve} {γ : ℝ}

theorem Sim.mem (H : Sim a b e A A') {t : ℝ} : e t ∈ Icc (0 : ℝ) 1 ↔ t ∈ Icc (0 : ℝ) 1 := by
  have h0 := e.le_iff_le (x := 0) (y := t)
  have h1 := e.le_iff_le (x := t) (y := 1)
  rw [H.zero] at h0; rw [H.one] at h1
  exact and_congr h0 h1

theorem Sim.memo (H : Sim a b e A A') {t : ℝ} : e t ∈ Ioo (0 : ℝ) 1 ↔ t ∈ Ioo (0 : ℝ) 1 := by
  have h0 := e.lt_iff_lt (x := 0) (y := t)
  have h1 := e.lt_iff_lt (x := t) (y := 1)
  rw [H.zero] at h0; rw [H.one] at h1
  exact and_congr h0 h1

theorem Sim.symm (H : Sim a b e A A') : Sim a⁻¹ (ib a b) e.symm A' A where
  ne := inv_ne_zero H.ne
  zero := by rw [OrderIso.symm_apply_eq, H.zero]
  one := by rw [OrderIso.symm_apply_eq, H.one]
  run t ht := by
    have h1 : e.symm t ∈ Icc (0 : ℝ) 1 := H.mem.1 (by rwa [e.apply_symm_apply])
    have h2 := H.run _ h1
    rw [e.apply_symm_apply] at h2
    rw [h2]
    exact (congrFun (inv_af H.ne) _).symm

/-- A curve which is constant on no interval has such a change of clock to its image. -/
theorem exists_sim (ha : a ≠ 0) (hn : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c ∈ Icc u v, A.run c ≠ A.run u) :
    ∃ e, Sim a b e A (A.map (af a b)) := by
  have hc := af_cont (b := b) ha
  obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (F := af a b ∘ A.run) (hc.comp (N60_4Fin.run_cont A)).continuousOn
  have hm : StrictMonoOn φ (Icc 0 1) := hφ.strict fun u v h0 h1 h2 => by
    obtain ⟨c, h3, h4⟩ := hn u v h0 h1 h2
    exact ⟨c, h3, fun h5 => h4 (af_inj ha h5)⟩
  set f : ℝ → ℝ := fun t => if t ∈ Icc (0 : ℝ) 1 then φ t else t with hf
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, f t = φ t := fun t ht => ite_eq_left ht
  have hout : ∀ t ∉ Icc (0 : ℝ) 1, f t = t := fun t ht => ite_eq_right ht
  have hfm : StrictMono f := fun u v hab => by
    by_cases ha : u ∈ Icc (0 : ℝ) 1 <;> by_cases hb : v ∈ Icc (0 : ℝ) 1
    · rw [hin u ha, hin v hb]; exact hm ha hb hab
    · rw [hin u ha, hout v hb]
      exact (hφ.maps ha).2.trans_lt (not_le.1 fun h => hb ⟨ha.1.trans hab.le, h⟩)
    · rw [hout u ha, hin v hb]
      exact (not_le.1 fun h => ha ⟨h, hab.le.trans hb.2⟩).trans_le (hφ.maps hb).1
    · rwa [hout u ha, hout v hb]
  have hfs : Function.Surjective f := fun t => by
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · obtain ⟨u, hu, rfl⟩ := hφ.surj ht
      exact ⟨u, hin u hu⟩
    · exact ⟨t, hout t ht⟩
  refine ⟨hfm.orderIsoOfSurjective f hfs, ha, ?_, ?_, fun t ht => ?_⟩
  · exact (hin 0 ⟨le_rfl, zero_le_one⟩).trans hφ.toClk.zero
  · exact (hin 1 ⟨zero_le_one, le_rfl⟩).trans hφ.toClk.one
  · show (Curve.ofFun (af a b ∘ A.run)).run (f t) = _
    rw [hin t ht, hφ.run t ht]; rfl

theorem Sim.trace (H : Sim a b e A A') : A'.trace = af a b '' A.trace := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    have h1 : e.symm t ∈ Icc (0 : ℝ) 1 := H.mem.1 (by rwa [e.apply_symm_apply])
    exact ⟨_, ⟨_, h1, rfl⟩, by rw [← H.run _ h1, e.apply_symm_apply]⟩
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨e t, H.mem.2 ht, H.run t ht⟩

/-! ### Charts -/

/-- Off the poles the coordinate moves as it should. -/
theorem coord_af {F : SphereMap} {z : ℂ} (hz : F (pt z) ≠ pole) : localCoord (af a b ∘ F) z = fn a b (localCoord F z) := by
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hz
  show value (af a b (F (pt z))) = fn a b (value (F (pt z)))
  rw [← hw]; rfl

theorem extended_af (ha : a ≠ 0) {F : SphereMap} {U V : Region} (h : Extended F U V) : Extended (af a b ∘ F) U (af a b '' V) := by
  obtain ⟨⟨hU, hV, hb, hc, hd⟩, hcl⟩ := h
  have hcont := af_cont (b := b) ha
  refine ⟨⟨hU, ⟨(ah a b ha).isOpenMap V hV.1, hV.2.image _ hcont.continuousOn⟩,
    ((af_inj ha).injOn.bijOn_image).comp hb, hcont.comp_continuousOn hc, fun z hz hne => ?_⟩, hcont.comp_continuousOn hcl⟩
  have hz0 : F (pt z) ≠ pole := fun h => hne (af_pole.2 h)
  have h1 : ContinuousAt (fun z : ℂ => F (pt z)) z :=
    ContinuousAt.comp (f := fun z : ℂ => pt z) (hc.continuousAt (hU.1.mem_nhds hz)) OnePoint.continuous_coe.continuousAt
  have h2 : ∀ᶠ w in 𝓝 z, F (pt w) ≠ pole := h1.eventually_ne hz0
  refine (((hd z hz hz0).const_mul a).add_const b).congr_of_eventuallyEq ?_
  filter_upwards [h2] with w hw using coord_af hw

/-- The components of the complement go to the components of the complement. -/
theorem Sim.comps (H : Sim a b e A A') {U : Set Sph} (hU : U ∈ componentsOf A.traceᶜ) : af a b '' U ∈ componentsOf A'.traceᶜ := by
  have h1 : IsComp (af a b '' A.traceᶜ) (af a b '' U) :=
    N30_1ExteriorNormalization.isComp_image_equiv (e := (ah a b H.ne).toEquiv) hU
      (ah a b H.ne).continuous.continuousOn (ah a b H.ne).symm.continuous.continuousOn
  have h2 : af a b '' A.traceᶜ = A'.traceᶜ := by
    rw [H.trace]; exact image_compl_eq (ah a b H.ne).bijective
  rw [h2] at h1
  exact h1

/-- The shore charts of `A` give shore charts of `A'`. -/
theorem Sim.chart (H : Sim a b e A A') {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    ShoreChart A' i (af a b ∘ F) J (e ∘ u) where
  comp := by
    obtain ⟨U, hU, hF⟩ := h.comp
    exact ⟨_, H.comps hU, extended_af H.ne hF⟩
  isOpen := h.isOpen
  conn := h.conn
  cont := e.continuous.comp_continuousOn h.cont
  mono := by
    have hm := h.mono
    cases i
    · have hm : StrictMonoOn u J := by simpa [Side.select] using hm
      have : StrictMonoOn (e ∘ u) J := e.strictMono.comp_strictMonoOn hm
      simpa [Side.select] using this
    · have hm : StrictAntiOn u J := by simpa [Side.select] using hm
      have : StrictAntiOn (e ∘ u) J := e.strictMono.comp_strictAntiOn hm
      simpa [Side.select] using this
  maps x hx := H.memo.2 (h.maps hx)
  value x hx := by
    have h1 := h.maps hx
    show af a b (F (realPt x)) = A'.run (e (u x))
    rw [H.run _ ⟨h1.1.le, h1.2.le⟩, h.value x hx]

theorem Sim.seen (H : Sim a b e A A') {i : Side} {t : ℝ} (h : t ∈ Sfc.seen A i) : e t ∈ Sfc.seen A' i := by
  obtain ⟨F, J, u, h1, x, hx, rfl⟩ := h
  exact ⟨_, J, _, H.chart h1, x, hx, rfl⟩

/-- The field in a chart does not see the affine map, if the curve goes to `∞`. -/
theorem chg_af (ha : a ≠ 0) (h : PlaneField) (hA : pole ∈ A.trace) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (hF : ShoreChart A i F J u) :
    chg γ hWin (localCoord (af a b ∘ F)) (chg γ ⊤ (fn a⁻¹ (ib a b)) h) = chg γ hWin (localCoord F) h := by
  obtain ⟨U, hU, ⟨⟨-, -, hb, -, hd⟩, -⟩⟩ := hF.comp
  have hUp : pole ∉ U := by
    obtain ⟨z, hz, rfl⟩ := hU
    exact fun h => connectedComponentIn_subset _ _ h hA
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz h => hUp (h ▸ hb.mapsTo (hH z hz))
  have hval : ∀ z ∈ points hWin, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    show _ = pt (value (F (pt z)))
    rw [← hw]; rfl
  have hc : Conf (localCoord F) hWin ⊤ := by
    refine ⟨fun z hz => (hd z (hH z hz) (hfin z hz)).differentiableWithinAt, fun z hz w hw hzw => ?_, fun _ _ => trivial⟩
    have h1 : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw]; exact congrArg pt hzw
    exact OnePoint.coe_injective (hb.injOn (hH z hz) (hH w hw) h1)
  have hc' : Conf (fn a b ∘ localCoord F) hWin ⊤ :=
    ⟨(hc.diff.const_mul _).add_const b, fun z hz w hw h => hc.inj hz hw (mul_left_cancel₀ ha (add_right_cancel h)), fun _ _ => trivial⟩
  have he : EqOn (localCoord (af a b ∘ F)) (fn a b ∘ localCoord F) (points hWin) := fun z hz => coord_af (hfin z hz)
  have e1 : ∀ g : PlaneField, chg γ hWin (localCoord (af a b ∘ F)) g = chg γ hWin (fn a b ∘ localCoord F) g := fun g =>
    N21_2Fin.pullAdd_congr_window g he fun z hz => by
      show Q γ * Real.log ‖deriv _ z‖ = Q γ * Real.log ‖deriv _ z‖
      rw [he.deriv hWin.isOpen hz]
  rw [e1]
  refine (chg_comp γ (conf_fn (inv_ne_zero ha)) hc' h).trans ?_
  congr 1
  funext z
  exact fn_inv ha _

/-- **The length of a walk under an affine map.** -/
theorem Sim.common (H : Sim a b e A A') (hA : pole ∈ A.trace) {h : PlaneField} {ν : Measure ℝ} (hν : IsCommonLength γ h A ν) :
    IsCommonLength γ (chg γ ⊤ (fn a⁻¹ (ib a b)) h) A' (ν.map e) := by
  have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  intro i
  refine ⟨?_, fun F J u hF => ?_⟩
  · rw [hem.map_apply]
    exact measure_mono_null (fun t ht h1 => ht (H.seen h1)) (hν i).1
  · have h1 := H.symm.chart hF
    have h2 := (hν i).2 _ _ _ h1
    have hu : e ∘ (e.symm ∘ u) = u := funext fun x => e.apply_symm_apply _
    have h3 : (e ⁻¹' (u '' J)) = (e.symm ∘ u) '' J := by
      ext t
      constructor
      · rintro ⟨x, hx, h⟩
        exact ⟨x, hx, by show e.symm (u x) = t; rw [h, e.symm_apply_apply]⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x, hx, (e.apply_symm_apply _).symm⟩
    have h4 : af a b ∘ (af a⁻¹ (ib a b) ∘ F) = F := by rw [← Function.comp_assoc, af_inv H.ne]; rfl
    have h5 := chg_af (γ := γ) (b := b) H.ne h hA h1
    rw [h4] at h5
    rw [hem.restrict_map, h3, h2, h5]
    have h6 : AEMeasurable (e.symm ∘ u) ((qLenOn γ J (chg γ hWin (localCoord (af a⁻¹ (ib a b) ∘ F)) h)).restrict J) :=
      (h1.cont).aemeasurable hF.isOpen.measurableSet
    rw [AEMeasurable.map_map_of_aemeasurable hem.measurable.aemeasurable h6, hu]

/-! ### Mergers -/

theorem Sim.part (H : Sim a b e A A') {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : A'.part (e u) 1 = (A.part u 1).map (af a b) := by
  have hc := af_cont (b := b) H.ne
  rw [N60_4Fin.part_map hu.1.le hu.2.le le_rfl hc.continuousOn]
  have h1 := N47_2Fin.part_of (d := A') (G := af a b ∘ A.run) (σ := e) hu.2.le e.continuous.continuousOn
    (e.monotone.monotoneOn _) fun t ht => H.run t ⟨hu.1.le.trans ht.1, ht.2⟩
  rw [H.one] at h1
  exact h1

theorem tails {B B' : Curve} {f : ℝ ≃o ℝ} (H : Sim a b e A A') (H' : Sim a b f B B') (p : ℝ × ℝ) :
    (e p.1, f p.2) ∈ A'.tailPairs B' ↔ p ∈ A.tailPairs B := by
  show (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
  dsimp only
  rw [H.memo, H'.memo]
  refine and_congr_right fun h1 => and_congr_right fun h2 => ?_
  rw [H.part h1, H'.part h2]
  exact ⟨map_af_inj H.ne, fun h => by rw [h]⟩

theorem merger_af {B B' : Curve} {f : ℝ ≃o ℝ} (H : Sim a b e A A') (H' : Sim a b f B B') (hm : IsLeast (A.tailPairs B) (A.merger B)) :
    A'.merger B' = (e (A.merger B).1, f (A.merger B).2) := by
  have h1 : IsLeast (A'.tailPairs B') (e (A.merger B).1, f (A.merger B).2) := by
    refine ⟨(tails H H' _).2 hm.1, fun q hq => ?_⟩
    have h2 : q = (e (e.symm q.1), f (f.symm q.2)) := by simp
    rw [h2] at hq ⊢
    have h3 := hm.2 ((tails H H' (e.symm q.1, f.symm q.2)).1 hq)
    exact ⟨e.monotone h3.1, f.monotone h3.2⟩
  exact (Classical.epsilon_spec ⟨_, h1⟩ : IsLeast (A'.tailPairs B') (A'.merger B')).unique h1

/-- What is used of a walk. -/
structure Wk (γ : ℝ) (h : PlaneField) (A : Curve) : Prop where
  pole : pole ∈ A.trace
  move : ∀ u v : ℝ, 0 ≤ u → u < v → v ≤ 1 → ∃ c ∈ Icc u v, A.run c ≠ A.run u
  len : IsCommonLength γ h A (wallLen γ h A)

/-- **The net length of two walks does not change** under an affine map of field and walks. -/
theorem netLen_af {B : Curve} (ha : a ≠ 0) (h : PlaneField) (hA : Wk γ h A) (hB : Wk γ h B)
    (hm : A ≠ B → IsLeast (A.tailPairs B) (A.merger B)) :
    netLen γ (chg γ ⊤ (fn a⁻¹ (ib a b)) h) (A.map (af a b)) (B.map (af a b)) = netLen γ h A B := by
  obtain ⟨e, He⟩ := exists_sim (b := b) ha hA.move
  obtain ⟨f, Hf⟩ := exists_sim (b := b) ha hB.move
  unfold netLen
  by_cases hAB : A = B
  · rw [ite_eq_left hAB, ite_eq_left (by rw [hAB])]
  rw [ite_eq_right hAB, ite_eq_right fun h => hAB (map_af_inj ha h), wallLen_eq (He.common hA.pole hA.len),
    wallLen_eq (Hf.common hB.pole hB.len), merger_af He Hf (hm hAB)]
  have key : ∀ {e : ℝ ≃o ℝ} {X : Curve}, Sim a b e X (X.map (af a b)) → ∀ (ν : Measure ℝ) (x : ℝ), ν.map e (Icc 0 (e x)) = ν (Icc 0 x) := by
    intro e X H ν x
    have hem : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
    rw [hem.map_apply]
    congr 1
    ext t
    have h0 := e.le_iff_le (x := 0) (y := t)
    rw [H.zero] at h0
    exact and_congr h0 e.le_iff_le
  dsimp only
  rw [key He, key Hf]

end MoT.S19BRB
