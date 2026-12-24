import MoT.S31B4D
import MoT.S31B5AA
import MoT.S15O1
import MoT.S03S2A

/-!
# Piece 31.B5a, part B: one sample, deterministic

`x` is the first sample, `x'` the second, `q` a map as in 31.B3 which is conformal from `ℍ` onto `D_s` (31.B4).
`φ = f_s ∘ q` is an automorphism of `ℍ`; by the chord it is a dilation (`chord_dilation`); the curves agree (`curve_eq`), and the fields agree
off the two walls, so everywhere (`one_sample`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B5A

open MoT.S31B4 (Clock time_surj)

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {q : ℂ → ℂ}

/-- Quantum natural time is an increasing homeomorphism onto capacity time. -/
def Clock.iso (C : Clock γ x) : ℝ≥0 ≃o ℝ≥0 := C.time.mono.orderIsoOfSurjective _ (time_surj C.time)

theorem Clock.iso_apply (C : Clock γ x) (v : ℝ≥0) : Clock.iso C v = Zip.qnt γ x v := by
  rw [C.qnt]; rfl

/-- The capacity time of the continuation at the natural time `v` after the cut. -/
def after (γ : ℝ) (x : HField × Curve) (u v : ℝ≥0) : ℝ≥0 := Zip.qnt γ x (u + v) - Zip.qnt γ x u

theorem qnt_mono (C : Clock γ x) : StrictMono (Zip.qnt γ x) := by rw [C.qnt]; exact C.time.mono
theorem qnt_cont (C : Clock γ x) : Continuous (Zip.qnt γ x) := by rw [C.qnt]; exact C.time.cont
theorem qnt_zero (C : Clock γ x) : Zip.qnt γ x 0 = 0 := by rw [C.qnt]; exact C.time.zero
theorem qnt_top (C : Clock γ x) : Tendsto (Zip.qnt γ x) atTop atTop := by rw [C.qnt]; exact C.time.top

theorem qnt_after (C : Clock γ x) (u v : ℝ≥0) : Zip.qnt γ x u + after γ x u v = Zip.qnt γ x (u + v) :=
  add_tsub_cancel_of_le ((qnt_mono C).monotone le_self_add)

theorem after_mono (C : Clock γ x) (u : ℝ≥0) : StrictMono (after γ x u) := fun v w hvw => by
  have h := qnt_mono C (add_lt_add_right hvw u)
  rw [← qnt_after C, ← qnt_after C] at h
  exact lt_of_add_lt_add_left h

theorem after_surj (C : Clock γ x) (u : ℝ≥0) : Function.Surjective (after γ x u) := fun t => by
  obtain ⟨w, hw⟩ := (Clock.iso C).surjective (Zip.qnt γ x u + t)
  rw [Clock.iso_apply] at hw
  have huw : u ≤ w := (qnt_mono C).le_iff_le.1 (hw ▸ le_self_add)
  exact ⟨w - u, by unfold after; rw [add_tsub_cancel_of_le huw, hw, add_tsub_cancel_left]⟩

/-- The change of time between the two chords in capacity time. -/
def change (C : Clock γ x) (C' : Clock γ x') (u : ℝ≥0) : ℝ≥0 ≃o ℝ≥0 :=
  (Clock.iso C').symm.trans ((after_mono C u).orderIsoOfSurjective _ (after_surj C u))

theorem change_apply (C : Clock γ x) (C' : Clock γ x') (u v : ℝ≥0) : change C C' u (Zip.qnt γ x' v) = after γ x u v := by
  rw [← Clock.iso_apply C']
  show after γ x u ((Clock.iso C').symm (Clock.iso C' v)) = _
  rw [OrderIso.symm_apply_apply]

/-- **2.e, first step.** Where the chord of `x'` is in `ℍ`, the automorphism `f_s ∘ q` carries it to the continuation. -/
theorem follow (C : Clock γ x) (G : Sk31.GlueMap γ x x' u q) (hb : BijOn q IGBlueprint.H (Sk31.remains γ x u)) {v : ℝ≥0}
    (hv : (Zip.capOf x'.2).η (Zip.qnt γ x' v) ∈ IGBlueprint.H) :
    (Zip.capOf x.2).centered (Zip.qnt γ x u) (q ((Zip.capOf x'.2).η (Zip.qnt γ x' v))) =
      (S29N0.tail (Zip.capOf x.2) (Zip.qnt γ x u)).η (after γ x u v) ∧
    (S29N0.tail (Zip.capOf x.2) (Zip.qnt γ x u)).η (after γ x u v) ∈ IGBlueprint.H := by
  have h1 := G.follows v
  rw [← qnt_after C, ← S29N0.gBar_tail C.drives] at h1
  have h2 := hb.mapsTo hv
  rw [h1] at h2
  have h3 := S29N0.mem_H_of_gBar C.drives _ (S29N0.tail_eta_im C.drives _ _) h2
  rw [h1, S29N0.gBar_eq C.drives _ h3]
  exact ⟨S29N0.ctr_unzip C.drives _ h3, h3⟩

/-- In every interval of natural times the chord is in `ℍ`. -/
theorem visit (C' : Clock γ x') {v w : ℝ≥0} (hvw : v < w) : ∃ r ∈ Ioo v w, (Zip.capOf x'.2).η (Zip.qnt γ x' r) ∈ IGBlueprint.H := by
  obtain ⟨t, ht, h1⟩ := S29N0.visit C'.drives (qnt_mono C' hvw)
  obtain ⟨r, rfl⟩ := (Clock.iso C').surjective t
  rw [Clock.iso_apply] at ht h1
  exact ⟨r, ⟨(qnt_mono C').lt_iff_lt.1 ht.1, (qnt_mono C').lt_iff_lt.1 ht.2⟩, S29N0.rest_subset _ _ h1⟩

theorem eta_top {a : Stage} {c : Curve} (h : Zip.Drives a c) : Tendsto a.η atTop (Bornology.cobounded ℂ) := by
  rw [Metric.cobounded_eq_cocompact]
  exact (S29N0.tendsto_pole a.η).1 (h.gen.2.2.2 h.life)

/-- **2.e.** `f_s ∘ q` is a dilation of `ℍ`, and carries the whole chord of `x'` to the continuation. -/
theorem chord_dilation (C : Clock γ x) (C' : Clock γ x') (G : Sk31.GlueMap γ x x' u q) (hd : DifferentiableOn ℂ q IGBlueprint.H)
    (hb : BijOn q IGBlueprint.H (Sk31.remains γ x u)) : ∃ a : ℝ, 0 < a ∧
      (∀ z ∈ IGBlueprint.H, q z = (Zip.capOf x.2).unzip (Zip.qnt γ x u) (a * z)) ∧
      ∀ t, (S29N0.tail (Zip.capOf x.2) (Zip.qnt γ x u)).η (change C C' u t) = a * (Zip.capOf x'.2).η t := by
  set s := Zip.qnt γ x u with hs
  set b := Zip.capOf x.2 with hbdef
  set b' := Zip.capOf x'.2 with hb'
  have T := S29N0.drives_tail C.drives s
  have hinv : BijOn (b.centered s) (S29N0.rest b s) IGBlueprint.H :=
    BijOn.symm (f := b.unzip s) (g := b.centered s)
      ⟨fun z hz => S29N0.unzip_ctr C.drives s hz, fun z hz => S29N0.ctr_unzip C.drives s hz⟩ (S29N0.conf C.drives s).2
  have hdc : DifferentiableOn ℂ (b.centered s) (S29N0.rest b s) :=
    QuantumZipper.FwdHolo.differentiableOn_fwdMap (S29N0.drv_cont C.drives) s.coe_nonneg
  have hφb : BijOn (fun z => b.centered s (q z)) IGBlueprint.H IGBlueprint.H := hinv.comp hb
  have hφd : DifferentiableOn ℂ (fun z => b.centered s (q z)) IGBlueprint.H := hdc.comp hd hb.mapsTo
  have hτ : Continuous fun v => b'.η (Zip.qnt γ x' v) := (S29N0.eta_cont C'.drives).comp (qnt_cont C')
  have hac : Continuous (after γ x u) := ((after_mono C u).orderIsoOfSurjective _ (after_surj C u)).continuous
  have hθ : Continuous fun v => (S29N0.tail b s).η (after γ x u v) := (S29N0.eta_cont T).comp hac
  have hat : Tendsto (after γ x u) atTop atTop := ((after_mono C u).orderIsoOfSurjective _ (after_surj C u)).tendsto_atTop
  have ha0 : after γ x u 0 = 0 := by unfold after; rw [add_zero, tsub_self]
  -- times going to `0` and to `∞`
  choose v hv hvH using fun n : ℕ => visit C' (show (0 : ℝ≥0) < 1 / ((n : ℝ≥0) + 1) by positivity)
  choose w hw hwH using fun n : ℕ => visit C' (show (n : ℝ≥0) < (n : ℝ≥0) + 1 from lt_add_one _)
  have v0 : Tendsto v atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat
      (fun _ => zero_le) fun n => (hv n).2.le
  have w0 : Tendsto w atTop atTop := tendsto_atTop_mono (fun n => (hw n).1.le) tendsto_natCast_atTop_atTop
  obtain ⟨a, ha, hE⟩ := dilation_of_seq hφd hφb hvH hwH
    (by have := (hτ.tendsto 0).comp v0; rwa [qnt_zero C', S29N0.eta_zero C'.drives] at this)
    (by
      have := (hθ.tendsto 0).comp v0
      rw [ha0, S29N0.eta_zero T] at this
      exact this.congr fun n => (follow C G hb (hvH n)).1.symm)
    ((eta_top C'.drives).comp ((qnt_top C').comp w0))
    (((eta_top T).comp (hat.comp w0)).congr fun n => (follow C G hb (hwH n)).1.symm)
  have hall : (fun v => (S29N0.tail b s).η (after γ x u v)) = fun v => (a : ℂ) * b'.η (Zip.qnt γ x' v) := by
    have hD : Dense {v | b'.η (Zip.qnt γ x' v) ∈ IGBlueprint.H} := dense_of_exists_between fun v w hvw => by
      obtain ⟨r, hr, h⟩ := visit C' hvw
      exact ⟨r, h, hr.1, hr.2⟩
    exact Continuous.ext_on hD hθ (continuous_const.mul hτ) fun v hv => (follow C G hb hv).1.symm.trans (hE _ hv)
  refine ⟨a, ha, fun z hz => ?_, fun t => ?_⟩
  · rw [← hE z hz]; exact (S29N0.unzip_ctr C.drives s (hb.mapsTo hz)).symm
  · obtain ⟨r, rfl⟩ := (Clock.iso C').surjective t
    rw [Clock.iso_apply, change_apply]
    exact congrFun hall r

/-- **31.B5a for one sample.** -/
theorem one_sample (C : Clock γ x) (C' : Clock γ x') (hS : ∀ s, S15O1.IsThin hWin (For.wall x'.2 s).finiteTrace)
    (h1 : NegSobolev (1 / 8) x'.1)
    (h2 : ∀ f : ℂ → ℂ, Conf f hWin hWin → NegSobolev (1 / 8) (chg γ hWin f x.1))
    (G : Sk31.GlueMap γ x x' u q) (hd : DifferentiableOn ℂ q IGBlueprint.H)
    (hb : BijOn q IGBlueprint.H (Sk31.remains γ x u)) : Zip.deco γ (Zip.cutNat γ x u) = Zip.deco γ x' := by
  obtain ⟨a, ha, hE, hη⟩ := chord_dilation C C' G hd hb
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  set s := Zip.qnt γ x u with hs
  set g := (Zip.capOf x.2).unzip s with hg
  have hgc : Conf g hWin hWin := S29N0.unzip_conf C.drives s
  have hqc : Conf q hWin hWin := ⟨hd, hb.injOn, fun z hz => S29N0.rest_subset _ _ (hb.mapsTo hz)⟩
  have hthin : S15O1.IsThin hWin (⋃ e, (For.wall x'.2 e).finiteTrace) := S15O1.thin_iUnion hS
  have hle : win (Sk31.offWalls x'.2) ≤ hWin := fun z hz => (interior_subset hz).1
  -- the fields agree off the walls, hence everywhere
  have hf : x'.1 = chg γ hWin q x.1 := by
    refine S15O1.field_unique hthin (h2 q hqc) h1 ?_
    have h3 := G.conf.field
    have h4 : chg γ (win (Sk31.offWalls x'.2)) q x.1 = restrictField (win (Sk31.offWalls x'.2)) (chg γ hWin q x.1) := by
      have h5 : Conf id (win (Sk31.offWalls x'.2)) hWin := ⟨differentiableOn_id, injOn_id _, fun _ hz => hle hz⟩
      rw [← S03S2.chg_incl γ hle, chg_comp γ hqc h5]; rfl
    exact h3.trans h4
  have hcomp : chg γ hWin (mulChart a) (chg γ hWin g x.1) = chg γ hWin q x.1 := by
    rw [chg_comp γ hgc (conf_mul_half ha)]
    have he : EqOn (g ∘ mulChart a) q (points hWin) := fun z hz => (hE z hz).symm
    exact S03S2.chg_congr' γ he x.1
  -- the curves
  have hc : x'.2 = ((Zip.capOf x.2).liftedFuture s).map (atInfinity (mulChart (a : ℂ)⁻¹)) :=
    path_time C'.drives (S29N0.drives_tail C.drives s) (change C C' u) ha' hη
  refine (DBead.mk_eq_iff γ _ _).2 ⟨a, ha, Prod.ext ?_ (funext fun _ => hc)⟩
  exact hf.trans hcomp.symm

end MoT.S31B5A
