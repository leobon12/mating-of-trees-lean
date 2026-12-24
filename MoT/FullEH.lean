import MoT.FullEG
import MoT.Sk11JoinC
import MoT.FullEE
import MoT.S19BRBC

/-!
# Items for every embedding, part H: the factor and the new labels are measurable

`exists_factor`: the factor between the two charts can be chosen measurable: its size is read from the radii of area one, its angle from the curves.
`rl A m t`: the time of `m A` which corresponds to the time `t` of `A`, by the total clock of prefixes; `measurable_relab`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.Pf.S17_N17_2 MoT.S19BRB IGBlueprint.Lib IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N32_2Fin

local notation "I" => unitInterval

variable {γ : ℝ}

/-- **A measurable factor.** -/
theorem exists_factor (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}
    (hC : AnyCoupled γ P h ξ) {h₀ : Ω × I → PlaneField} {ξ₀ : Ω × I → Contour} (hC₀ : Coupled γ (P.prod (volume : Measure I)) h₀ ξ₀)
    (H : ∀ᵐ q ∂P.prod (volume : Measure I), ∃ m : ℂ, Moved γ m (h₀ q) (ξ₀ q) (h q.1) (ξ q.1)) :
    ∃ M : Ω × I → ℂ, AEMeasurable M (P.prod (volume : Measure I)) ∧ ∀ᵐ q ∂P.prod (volume : Measure I), Moved γ (M q) (h₀ q) (ξ₀ q) (h q.1) (ξ q.1) := by
  have := hC.prob
  have hW : 0 < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hqm : Measure.QuasiMeasurePreserving (Prod.fst : Ω × I → Ω) (P.prod volume) P := Measure.quasiMeasurePreserving_fst
  have m1 : AEMeasurable (fun q : Ω × I => h q.1) (P.prod volume) := hC.meas.comp_quasiMeasurePreserving hqm
  have m2 : AEMeasurable (fun q : Ω × I => ξ q.1) (P.prod volume) := hC.curve.1.comp_quasiMeasurePreserving hqm
  have hc : Measurable fun q : ℝ × Contour => cur q.1 q.2 := meas_cur
  have m3 : AEMeasurable (fun q : Ω × I => ((S16RA.rad γ (h q.1) / S16RA.rad γ (h₀ q)) ^ 2)⁻¹) (P.prod volume) :=
    (((S16RA.measurable_rad.comp_aemeasurable m1).div (S16RA.measurable_rad.comp_aemeasurable hC₀.field.1)).pow_const 2).inv
  have hR : ∀ᵐ q ∂P.prod (volume : Measure I), ∀ s : ℂ, s ≠ 0 → S16RA.rad γ (chg γ ⊤ (mulChart s) (h₀ q)) = S16RA.rad γ (h₀ q) / ‖s‖ :=
    ae_of_ae_map (p := fun g => ∀ s : ℂ, s ≠ 0 → S16RA.rad γ (chg γ ⊤ (mulChart s) g) = S16RA.rad γ g / ‖s‖) hC₀.field.1
      (by rw [hC₀.field.2]; exact S16RA.ae_rad hγ hW)
  refine ⟨fun q => cur 1 (ξ q.1) / cur (((S16RA.rad γ (h q.1) / S16RA.rad γ (h₀ q)) ^ 2)⁻¹) (ξ₀ q),
    (hc.comp_aemeasurable (aemeasurable_const.prodMk m2)).div (hc.comp_aemeasurable (m3.prodMk hC₀.curve.1)), ?_⟩
  filter_upwards [H, hR, MoT.Pf.S17_N17_3.quantum_clock γ hγ _ _ _ hC₀] with q ⟨m, X⟩ h1 h2
  obtain ⟨-, -, -, hone, hz, τ, -, h0, hτ⟩ := h2
  have hn : 0 < ‖m‖ := norm_pos_iff.2 X.ne
  have hp := S16RA.rad_pos (γ := γ) (h₀ q)
  have e1 : S16RA.rad γ (h q.1) / S16RA.rad γ (h₀ q) = ‖m‖ := by
    have e : S16RA.rad γ (h q.1) = S16RA.rad γ (h₀ q) / ‖m⁻¹‖ := by rw [X.field]; exact h1 m⁻¹ (inv_ne_zero X.ne)
    rw [e, norm_inv, div_inv_eq_mul, mul_div_cancel_left₀ _ hp.ne']
  have e2 : cur 1 (ξ q.1) = m * (ξ₀ q).η ((‖m‖ ^ 2)⁻¹) := by
    rw [cur, ite_eq_left X.md.1.1]
    conv_lhs => rw [X.lebesgue, clocked_dilate X.md₀ X.ne]
    show m * (ξ₀ q).η ((‖m‖ ^ 2)⁻¹ * 1) = _
    rw [mul_one]
  have hne : (ξ₀ q).η ((‖m‖ ^ 2)⁻¹) ≠ 0 := fun hbad => by
    rw [hτ] at hbad
    have k1 : τ ((‖m‖ ^ 2)⁻¹) ∈ (quantumCurve γ (h₀ q) (ξ₀ q)).η ⁻¹' {0} := hbad
    have k2 : (0 : ℝ) ∈ (quantumCurve γ (h₀ q) (ξ₀ q)).η ⁻¹' {0} := hz
    rw [show (quantumCurve γ (h₀ q) (ξ₀ q)).η ⁻¹' {0} = _ from hone] at k1 k2
    have k3 : τ ((‖m‖ ^ 2)⁻¹) = τ 0 := by rw [h0]; exact (mem_singleton_iff.1 k1).trans (mem_singleton_iff.1 k2).symm
    have k4 : (‖m‖ ^ 2)⁻¹ = 0 := τ.injective k3
    exact (inv_ne_zero (pow_ne_zero 2 hn.ne')) k4
  have e3 : cur 1 (ξ q.1) / cur (((S16RA.rad γ (h q.1) / S16RA.rad γ (h₀ q)) ^ 2)⁻¹) (ξ₀ q) = m := by
    rw [e1, e2, cur, ite_eq_left X.md₀.1.1, mul_div_cancel_right₀ _ hne]
  rw [e3]; exact X

/-! ## Labels -/

/-- The time of `m A` which corresponds to the time `t` of `A`. -/
def rl (A : Curve) (m : ℂ) (t : ℝ) : ℝ := N1_1.Lc ((A.part 0 t).map (S26TRA.dl (S16RA.nz m))) / N1_1.Lc (A.map (S26TRA.dl (S16RA.nz m)))

theorem measurable_rl : Measurable fun q : (Curve × ℂ) × ℝ => rl q.1.1 q.1.2 q.2 := by
  have h0 : Measurable fun p : ℂ × Curve => p.2.map (S26TRA.dl (S16RA.nz p.1)) := S16RA.measurable_curveMul
  have h1 : Measurable fun q : (Curve × ℂ) × ℝ => (q.1.1, (0 : ℝ), q.2) := (measurable_fst.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  have hm : Measurable fun q : (Curve × ℂ) × ℝ => q.1.2 := measurable_snd.comp measurable_fst
  have h2 := N1_1.measurable_Lc.comp (h0.comp (hm.prodMk (CurveMeas.measurable_part.comp h1)))
  have h3 := N1_1.measurable_Lc.comp (h0.comp (hm.prodMk (measurable_fst.comp (measurable_fst (α := Curve × ℂ) (β := ℝ)))))
  exact h2.div h3

theorem rl_eq {A : Curve} {m : ℂ} {f : ℝ ≃o ℝ} (H : Sim m 0 f A (A.map (af m 0))) (hA : A.start ≠ A.finish) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    rl A m t = f t := by
  have hc := af_cont (b := 0) H.ne
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have e : (A.part 0 t).map (af m 0) = (A.map (af m 0)).part 0 (f t) := by
    rw [N60_4Fin.part_map le_rfl ht.1 ht.2 hc.continuousOn]
    have := N47_2Fin.part_of (d := A.map (af m 0)) (G := af m 0 ∘ A.run) (σ := f) ht.1 f.continuous.continuousOn (f.monotone.monotoneOn _)
      fun u hu => H.run u ⟨hu.1, hu.2.trans ht.2⟩
    rw [H.zero] at this
    exact this.symm
  have hne : (A.map (af m 0)).start ≠ (A.map (af m 0)).finish := by
    have a0 := H.run 0 h0
    have a1 := H.run 1 h1
    rw [H.zero] at a0; rw [H.one] at a1
    show (A.map (af m 0)).run 0 ≠ (A.map (af m 0)).run 1
    rw [a0, a1]
    exact fun h => hA (af_inj H.ne h)
  unfold rl
  rw [S16RA.nz_eq H.ne, dl_af, e, N1_1.Lc_part _ (H.mem.2 ht), mul_div_cancel_right₀ _ (N1_1.Lc_pos_of_ne hne).ne']

theorem exists_simC {A : Curve} (hA : A.start ≠ A.finish) {m : ℂ} (hm : m ≠ 0) : ∃ f, Sim m 0 f A (A.map (af m 0)) :=
  exists_sim hm fun u v h0 h1 h2 => N36_2Fin.rep_nc hA u ⟨h0, h1.le.trans h2⟩ v ⟨h0.trans h1.le, h2⟩ h1

theorem measurable_optmap {Z X Y : Type} [MeasurableSpace Z] [MeasurableSpace X] [Inhabited X] [MeasurableSpace Y] {o : Z → Option X} (ho : Measurable o)
    {g : Z × X → Y} (hg : Measurable g) : Measurable fun z => (o z).map fun x => g (z, x) := by
  have h1 : MeasurableSet {o : Option X | o = none} := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h2 : Measurable fun z => some (g (z, (o z).getD default)) := measurable_some.comp (hg.comp (measurable_id.prodMk ((Sk11.measurable_getD _).comp ho)))
  have h3 : Measurable fun z => if o z = none then (none : Option Y) else some (g (z, (o z).getD default)) :=
    Measurable.ite (ho h1) measurable_const h2
  convert h3 using 1
  funext z
  cases h : o z with
  | none => rw [ite_eq_left rfl]; rfl
  | some x => rw [ite_eq_right (Option.some_ne_none x)]; rfl

theorem measurable_relab {X : Type} [MeasurableSpace X] [Inhabited X] :
    Measurable fun q : (Curve × ℂ) × RawChain X => relab (rl q.1.1 q.1.2) q.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  refine measurable_optmap (Z := (Curve × ℂ) × RawChain X) (o := fun q => q.2 n) (g := fun p => (rl p.1.1.1 p.1.1.2 p.2.1, p.2.2)) ((measurable_pi_apply n).comp measurable_snd) ?_
  have h1 : Measurable fun p : ((Curve × ℂ) × RawChain X) × (ℝ × X) => (p.1.1, p.2.1) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  exact (measurable_rl.comp h1).prodMk (measurable_snd.comp measurable_snd)

theorem relab_congr {X : Type} {f g : ℝ → ℝ} {r : RawChain X} (h : ∀ n l p, r n = some (l, p) → f l = g l) : relab f r = relab g r := by
  funext n
  show (r n).map _ = (r n).map _
  cases e : r n with
  | none => rfl
  | some p => exact congrArg (fun x => some (x, p.2)) (h n p.1 p.2 e)

/-- **The half in the other chart**, with measurable labels. -/
theorem isHalf_rl {h : PlaneField} {c : Contour} (hc : c.proper) {m : ℂ} (hm : m ≠ 0) {t : ℝ} {e : Side} {r : RawChain (Dec hWin 1)}
    (hr : IsHalf γ h c t e r) :
    IsHalf γ (chg γ ⊤ (fun z => m⁻¹ * z) h) (dilate m c) t e (relab (rl (outward c t e) m) r) ∧ beads γ (relab (rl (outward c t e) m) r) = beads γ r := by
  have hA := outward_ends hc t e
  obtain ⟨f, H⟩ := exists_simC hA hm
  have e1 : relab (rl (outward c t e) m) r = relab f r := relab_congr fun n l p hn => by
    obtain ⟨V, h1, -⟩ := hr
    obtain ⟨-, h2, -⟩ := h1 n l p hn
    refine rl_eq H hA ?_
    rw [h2]
    unfold Curve.firstIn
    rcases ((outward c t e).inRegion (V n)).eq_empty_or_nonempty with e | hne
    · rw [e, Real.sInf_empty]; exact ⟨le_rfl, zero_le_one⟩
    · obtain ⟨u, hu⟩ := hne
      exact ⟨le_csInf ⟨u, hu⟩ fun _ ht => ht.1.1, (csInf_le ⟨0, fun _ ht => ht.1.1⟩ hu).trans hu.1.2⟩
  rw [e1]
  refine ⟨isHalf_mul hm ?_ hr, beads_relab f.strictMono r⟩
  rw [outward_mul hc hm]; exact H

section Out

attribute [-instance] curveTopology
attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable PathMeasurable.sph_borel

theorem meas_ofArm (e : Side) : Measurable fun c : Contour => Curve.ofRaw (rawArm 0 e c) :=
  CurveBorel.continuous_ofRaw.measurable.comp (meas_rawArm 0 e)

end Out

/-- The outward curve at time zero, as a Borel function of the curve. -/
theorem measurable_out (e : Side) : ∃ W : Contour → Curve, Measurable W ∧ ∀ c ∈ Gd, c.through 0 = 0 → outward c 0 e = W c := by
  refine ⟨fun c => Curve.ofRaw (rawArm 0 e c), meas_ofArm e, fun c hc h0 => ?_⟩
  refine N1_2.ofFun_eq_ofRaw fun u => ?_
  rw [rawArm_apply, ite_eq_left hc, arm, h0]

end MoT.Full
