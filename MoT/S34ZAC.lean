import MoT.S34ZAA
import MoT.S03A4G
import MoT.Anc3Test

/-!
# Pieces 34.Z1'a, 34.Z1'c, part C: lengths before and after a cut

`x = (h, c)`, `x_u = Zip.cutAt γ x u`. If the rule of the length (`Anc.EdgeRule`, 3.1 and 3.A4) holds for the field of `x_u`, then on the part of
the real line beyond the hits through `u` the length of `x` exists and is the length of `x_u` at the image points. If it holds for
`x_u` for a sequence `u → 0`, the length of `x` exists on the whole punctured line.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0 MoT.Anc MoT.S03A2

variable {γ : ℝ} {a : Stage} {c : Curve}

/-- The rule of the length for charts, without an addition. -/
theorem rule0 {U V : Window} {I J : Set ℝ} {h : Fld U} (H : EdgeRule γ U J h) {ψ : ℂ → ℂ} {g : ℝ → ℝ} (hψ : EdgeChart ψ V U I J g) :
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (chg γ V ψ h)) (edgeLen γ I (chg γ V ψ h)) ∧
      diffuseSupport I (edgeLen γ I (chg γ V ψ h)) ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ h) B = edgeLen γ J h (g '' B) := by
  have h1 := H (fun _ => (0 : ℝ)) continuousOn_const V ψ I g hψ
  rw [regular_zero, add_zero] at h1
  refine ⟨h1.1, h1.2.1, fun B hB hBm => ?_⟩
  rw [h1.2.2 B hB hBm]; simp

/-- **The rule of the length for charts** on the punctured line: 3.1, 3.A4 without the additions. -/
def LenRule (γ : ℝ) (f : HField) : Prop :=
  ∀ (V : Window) (ψ : ℂ → ℂ) (I : Set ℝ) (g : ℝ → ℝ), EdgeChart ψ V hWin I {0}ᶜ g →
    QuantumZipper.IsVagueLimitOnR I (edgeSeq γ (chg γ V ψ f)) (edgeLen γ I (chg γ V ψ f)) ∧
      diffuseSupport I (edgeLen γ I (chg γ V ψ f)) ∧
      ∀ B ⊆ I, MeasurableSet B → edgeLen γ I (chg γ V ψ f) B = qLen γ f (g '' B)

theorem LenRule.of {f : HField} (H : EdgeRule γ hWin {0}ᶜ f) : LenRule γ f := fun V ψ I g hψ => by
  have h1 := rule0 H hψ
  rw [edgeLen_half γ {0}ᶜ f] at h1
  exact h1

/-- The remaining domain as a window. -/
def restW (h : Zip.Drives a c) (t : ℝ≥0) : Window := ⟨rest a t, rest_open h t⟩

/-- The real points beyond the hits through `t`. -/
def off (a : Stage) (t : ℝ≥0) : Set ℝ := {r | ∃ e : Side, Zip.outer a e t < e.sign * r}

theorem off_open (a : Stage) (t : ℝ≥0) : IsOpen (off a t) := by
  have : off a t = ⋃ e : Side, {r | Zip.outer a e t < e.sign * r} := by ext r; simp [off]
  rw [this]
  exact isOpen_iUnion fun e => isOpen_lt continuous_const (by fun_prop)

theorem off_ne (a : Stage) (t : ℝ≥0) : off a t ⊆ {0}ᶜ := by
  rintro r ⟨e, hr⟩ h0
  rw [mem_singleton_iff.1 h0, mul_zero] at hr
  exact absurd hr (not_lt.2 (outer_nonneg a e t))

/-- `f_t` is a chart of the remaining domain which carries the edge beyond the hits into the punctured line. -/
theorem rest_chart (h : Zip.Drives a c) (t : ℝ≥0) :
    EdgeChart (a.centered t) (restW h t) hWin (off a t) {0}ᶜ fun r => (a.centered t (r : ℂ)).re := by
  refine ⟨⟨QuantumZipper.FwdHolo.differentiableOn_fwdMap (drv_cont h) t.coe_nonneg, fun z hz w hw hzw => ?_, fun z hz => ?_⟩,
    ⟨off_open a t, ?_⟩, ?_⟩
  · rw [← unzip_ctr h t hz, ← unzip_ctr h t hw]; exact congrArg _ hzw
  · obtain ⟨w, hw, rfl⟩ := (conf h t).2.surjOn hz
    show a.centered t (a.unzip t w) ∈ IGBlueprint.H
    rw [ctr_unzip h t hw]; exact hw
  · rintro r ⟨e, hr⟩
    have h1 := half_ball h t e hr
    rwa [side_self] at h1
  · rintro r ⟨e, hr⟩
    have h1 := ctr_tendsto h t e hr
    have h2 := ((far_all h t e).1 _ hr).2.1
    have h3 := img_pos h t e hr
    rw [side_self] at h1 h2
    refine ⟨fun h0 => ?_, ?_⟩
    · have h4 : (a.centered t (r : ℂ)).re = 0 := h0
      rw [h2, Complex.ofReal_re] at h4
      have := side_self e (img a e t (e.sign * r))
      rw [h4, mul_zero] at this
      linarith
    · show Tendsto _ _ (𝓝 (((a.centered t (r : ℂ)).re : ℝ) : ℂ))
      rw [h2, Complex.ofReal_re]; exact h1

/-- The field of `x` on the remaining domain, read from the cut field. -/
theorem chg_cut (h : Zip.Drives a c) (t : ℝ≥0) (f : HField) :
    chg γ (restW h t) (a.centered t) (Zip.cutField γ f a t) = restrictField (restW h t) f := by
  unfold Zip.cutField
  rw [chg_comp γ (unzip_conf h t) (rest_chart h t).1]
  have hVU : restW h t ≤ hWin := rest_subset a t
  have he : EqOn (a.unzip t ∘ a.centered t) id (points (restW h t)) := fun z hz => unzip_ctr h t hz
  unfold chg
  rw [Lib.N21_2Fin.pullAdd_congr_window (b := fun _ => 0) f he fun z hz => by
    simp only [corr, he.deriv (restW h t).isOpen hz, deriv_id]; simp, Lib.N21_2.pullAdd_id_restrict hVU]

/-! ## Banks -/

theorem bank_apply (f : HField) (e : Side) {B : Set ℝ} (hB : B ⊆ Ioi 0) (hBm : MeasurableSet B) :
    bankLen γ f e B = qLen γ f ((fun r => e.sign * r) '' B) := by
  have hm : Measurable fun r : ℝ => e.sign * r := measurable_const_mul _
  unfold bankLen
  rw [Measure.restrict_apply hBm, inter_eq_left.2 hB, Measure.map_apply hm hBm]
  congr 1
  ext r
  exact ⟨fun hr => ⟨_, hr, side_self e r⟩, by
    rintro ⟨s, hs, rfl⟩
    show e.sign * (e.sign * s) ∈ B
    rw [side_self]; exact hs⟩

theorem bank_zero (f : HField) (e : Side) : bankLen γ f e (Iic 0) = 0 := by
  unfold bankLen
  rw [Measure.restrict_apply measurableSet_Iic]
  have : Iic (0 : ℝ) ∩ Ioi 0 = ∅ := by ext r; simp
  rw [this, measure_empty]

theorem qLen_lim {f : HField} (H : LenRule γ f) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ f) (qLen γ f) ∧ diffuseSupport {0}ᶜ (qLen γ f) := by
  have h1 := H hWin id _ _ (edgeChart_id (flatEdge_half isOpen_compl_singleton))
  rw [chg_id, edgeSeq_half, edgeLen_half] at h1
  exact ⟨h1.1, h1.2.1⟩

/-- No point of a bank has positive length. -/
theorem bank_atom {f : HField} (H : LenRule γ f) (e : Side) (r : ℝ) : bankLen γ f e {r} = 0 := by
  rcases le_or_gt r 0 with h | h
  · exact measure_mono_null (singleton_subset_iff.2 h) (bank_zero f e)
  · rw [bank_apply f e (singleton_subset_iff.2 h) (measurableSet_singleton r), image_singleton]
    exact (qLen_lim H).2.1 _

/-- Every interval of a bank has positive length. -/
theorem bank_pos {f : HField} (H : LenRule γ f) (e : Side) {r s : ℝ} (hr : 0 ≤ r) (hrs : r < s) :
    0 < bankLen γ f e (Ioc r s) := by
  refine lt_of_lt_of_le ?_ (measure_mono Ioo_subset_Ioc_self)
  have h1 : Ioo r s ⊆ Ioi 0 := fun t ht => hr.trans_lt ht.1
  rw [bank_apply f e h1 measurableSet_Ioo]
  have hs : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  refine (qLen_lim H).2.2 _ ?_ ((Homeomorph.mulLeft₀ e.sign hs).isOpenMap _ isOpen_Ioo) ((nonempty_Ioo.2 hrs).image _)
  rintro _ ⟨t, ht, rfl⟩
  exact mul_ne_zero hs (ne_of_gt (h1 ht))

/-! ## Dilations -/

/-- The rule passes to a dilation of the chart. -/
theorem LenRule.mul {f : HField} (H : LenRule γ f) {μ : ℝ} (hμ : 0 < μ) :
    LenRule γ (chg γ hWin (mulChart μ) f) ∧
      ∀ e : Side, ∀ r : ℝ, bankLen γ (chg γ hWin (mulChart μ) f) e (Ioc 0 r) = bankLen γ f e (Ioc 0 (μ * r)) := by
  have hI : (fun x : ℝ => μ * x) ⁻¹' {0}ᶜ = {0}ᶜ := by
    ext x; simp [hμ.ne']
  have h1 := edgeChart_mul hμ (isOpen_compl_singleton (x := (0 : ℝ)))
  rw [hI] at h1
  have h2 := (H _ _ _ _ h1).2.2
  rw [edgeLen_half] at h2
  refine ⟨fun V ψ I g hψ => ?_, fun e r => ?_⟩
  · have h3 : EdgeChart (mulChart μ ∘ ψ) V hWin I {0}ᶜ fun x => μ * g x := by
      refine ⟨(conf_mul_half hμ).comp hψ.1, hψ.2.1, fun x hx => ⟨?_, ?_⟩⟩
      · have := (hψ.2.2 x hx).1
        exact mul_ne_zero hμ.ne' this
      · have h4 := ((continuous_const.mul continuous_id : Continuous fun z : ℂ => (μ : ℂ) * z).tendsto _).comp (hψ.2.2 x hx).2
        rw [Complex.ofReal_mul]; exact h4
    have h5 := H _ _ _ _ h3
    rw [← chg_comp γ (conf_mul_half hμ) hψ.1] at h5
    refine ⟨h5.1, h5.2.1, fun B hB hBm => ?_⟩
    obtain ⟨hc, hi⟩ : ContinuousOn g I ∧ InjOn g I :=
      ⟨S03A4.edge_cont (flatEdge_half isOpen_compl_singleton) hψ, S03A4.edge_inj (flatEdge_half isOpen_compl_singleton) hψ⟩
    rw [h5.2.2 B hB hBm, show qLen γ (chg γ hWin (mulChart μ) f) (g '' B) = _ from
      h2 _ (by rintro _ ⟨x, hx, rfl⟩; exact (hψ.2.2 x (hB hx)).1) (hBm.image_of_continuousOn_injOn (hc.mono hB) (hi.mono hB)), image_image]
  · have h3 : Ioc (0 : ℝ) r ⊆ Ioi 0 := fun x hx => hx.1
    have hs : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
    rw [bank_apply _ e h3 measurableSet_Ioc, bank_apply _ e (fun x hx => hx.1) measurableSet_Ioc,
      show qLen γ (chg γ hWin (mulChart μ) f) ((fun r => e.sign * r) '' Ioc 0 r) = _ from
        h2 _ ?_ ((MeasurableEquiv.mulLeft₀ e.sign hs).measurableSet_image.2 measurableSet_Ioc)]
    · congr 1
      ext x
      simp only [mem_image, mem_Ioc, exists_exists_and_eq_and]
      constructor
      · rintro ⟨t, ⟨h4, h5⟩, rfl⟩
        exact ⟨μ * t, ⟨by positivity, by gcongr⟩, by ring⟩
      · rintro ⟨t, ⟨h4, h5⟩, rfl⟩
        refine ⟨t / μ, ⟨by positivity, by rw [div_le_iff₀ hμ]; linarith⟩, by field_simp⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact mul_ne_zero hs hx.1.ne'

/-! ## The length of `x` from that of the cut surface -/

section Cut
variable {x : HField × Curve}

/-- On the points beyond the hits the length of `x` exists and is that of the cut surface. -/
theorem cut_rule (hx : x.2 ∈ Chords) {u : ℝ≥0} (H : LenRule γ (Zip.cutAt γ x u).1) :
    let a := Zip.capOf x.2
    let V := restW (Zip.capOf_spec hx) u
    QuantumZipper.IsVagueLimitOnR (off a u) (edgeSeq γ (restrictField V x.1)) (edgeLen γ (off a u) (restrictField V x.1)) ∧
      ∀ B ⊆ off a u, MeasurableSet B → edgeLen γ (off a u) (restrictField V x.1) B =
        qLen γ (Zip.cutAt γ x u).1 ((fun r : ℝ => (a.centered u (r : ℂ)).re) '' B) := by
  intro a V
  have h1 := H _ _ _ _ (rest_chart (Zip.capOf_spec hx) u)
  have h2 : chg γ V (a.centered u) (Zip.cutAt γ x u).1 = restrictField V x.1 := chg_cut (Zip.capOf_spec hx) u x.1
  rw [h2] at h1
  refine ⟨h1.1, fun B hB hBm => ?_⟩
  exact h1.2.2 B hB hBm

/-- **The length exists after an exceptional cut**, on the punctured line, if the rule holds after a sequence of later cuts. -/
theorem lim_of_later (hx : x.2 ∈ Chords) {u : ℕ → ℝ≥0} (hu : ∀ δ : ℝ≥0, 0 < δ → ∃ n, u n < δ)
    (hsmall : ∀ e : Side, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0, 0 < δ ∧ ∀ v < δ, Zip.outer (Zip.capOf x.2) e v ≤ ε)
    (H : ∀ n, LenRule γ (Zip.cutAt γ x (u n)).1) :
    QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ x.1) (qLen γ x.1) := by
  have hd := Zip.capOf_spec hx
  have hJ : FlatEdge hWin {0}ᶜ := flatEdge_half isOpen_compl_singleton
  have hcov : ({0}ᶜ : Set ℝ) ⊆ ⋃ n, off (Zip.capOf x.2) (u n) := fun r hr => by
    have h0 : r ≠ 0 := hr
    obtain ⟨e, he⟩ : ∃ e : Side, 0 < e.sign * r := by
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨.left, by simpa [Side.sign] using h⟩
      · exact ⟨.right, by simpa [Side.sign] using h⟩
    obtain ⟨δ, hδ, hs⟩ := hsmall e _ (half_pos he)
    obtain ⟨n, hn⟩ := hu δ hδ
    exact mem_iUnion.2 ⟨n, e, (hs _ hn).trans_lt (by linarith)⟩
  obtain ⟨μ, hμ⟩ := Rep.glue (edgeS_fits γ hJ) (edge_rep γ x.1 {0}ᶜ) (W := fun n => restW hd (u n)) (B := fun n => off (Zip.capOf x.2) (u n))
    (fun n => rest_subset _ _) (fun n => edgeS_fits γ (rest_chart hd (u n)).2.1) hcov (fun n => edge_rep γ _ _)
    fun n => (cut_rule hx (H n)).1
  have h1 := edgeLen_spec hμ
  rw [edgeSeq_half, edgeLen_half] at h1
  exact h1

/-- **The length is the same before and after the cut**, beyond the hits. -/
theorem cut_len (hx : x.2 ∈ Chords) (hl : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ x.1) (qLen γ x.1)) {u : ℝ≥0}
    (H : LenRule γ (Zip.cutAt γ x u).1) (e : Side) {B : Set ℝ} (hB : B ⊆ Ioi (Zip.outer (Zip.capOf x.2) e u))
    (hBm : MeasurableSet B) :
    bankLen γ x.1 e B = bankLen γ (Zip.cutAt γ x u).1 e (img (Zip.capOf x.2) e u '' B) := by
  have hd := Zip.capOf_spec hx
  set a := Zip.capOf x.2
  obtain ⟨h1, h2⟩ := cut_rule hx H
  have hI := (rest_chart hd u).2.1
  have hl' : Vg {0}ᶜ (edgeSeq γ x.1) (qLen γ x.1) := by rw [edgeSeq_half]; exact hl
  have h3 := (Vg.restrict hl' (off_open a u) (off_ne a u)).congr
    (Rep.window (rest_subset a u) (edgeS_fits γ hI) (off_ne a u) (edge_rep γ x.1 _) (edge_rep γ _ _))
  have h4 : edgeLen γ (off a u) (restrictField (restW hd u) x.1) = (qLen γ x.1).restrict (off a u) := Vg.unique (off_open a u) h1 h3
  have hB0 : B ⊆ Ioi 0 := fun r hr => (outer_nonneg a e u).trans_lt (hB hr)
  have hBo : (fun r => e.sign * r) '' B ⊆ off a u := by
    rintro _ ⟨r, hr, rfl⟩; exact ⟨e, by rw [side_self]; exact hB hr⟩
  have hs : e.sign ≠ 0 := by cases e <;> simp [Side.sign]
  have hBm' : MeasurableSet ((fun r => e.sign * r) '' B) := (MeasurableEquiv.mulLeft₀ e.sign hs).measurableSet_image.2 hBm
  have himg : MeasurableSet (img a e u '' B) :=
    hBm.image_of_continuousOn_injOn ((img_cont hd u e).mono hB) ((img_mono hd u e).injOn.mono hB)
  rw [bank_apply _ e hB0 hBm, bank_apply _ e (by rintro _ ⟨r, hr, rfl⟩; exact img_pos hd u e (hB hr)) himg]
  have h5 := h2 _ hBo hBm'
  rw [h4, Measure.restrict_apply hBm', inter_eq_left.2 hBo] at h5
  rw [h5, image_image, image_image]
  congr 1
  refine image_congr fun r hr => ?_
  show (a.centered u ((e.sign * r : ℝ) : ℂ)).re = _
  rw [((far_all hd u e).1 r (hB hr)).2.1, Complex.ofReal_re]

end Cut

end MoT.S34ZA
