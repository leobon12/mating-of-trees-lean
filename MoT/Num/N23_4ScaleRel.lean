import MoT.Num.N23_4Min
import MoT.S26TRAD
import MoT.Pf.S19_AtTime
import MoT.FullEE
import MoT.Pf.S17_N17_2b
import MoT.Pf.S23_T10b

/-!
# Proposition 23.4: the two relations of the contour under a dilation

The field is pulled back together with the curve. The quantum area, the clock, the walks and their lengths are those of the
first pair, dilated, so the path of lengths does not change. The pulled back field does not have the law of the cone field; the
relation is moved to a field that does by the description of the relation through the mergers of the walks, which holds for
every good field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.N23.Dil

open MoT MoT.Sfc MoT.N23 IGBlueprint.Lib

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {u : ℂ}

/-- The multiplication by `u` on the sphere. -/
def mulS (hu : u ≠ 0) : Sph ≃ₜ Sph := (Homeomorph.mulLeft₀ u hu).onePointCongr

theorem mulS_coe (hu : u ≠ 0) : ⇑(mulS hu) = atInfinity fun z => u * z := by
  funext x
  cases x using OnePoint.rec <;> rfl

theorem mulS_pole (hu : u ≠ 0) : mulS hu pole = pole := by rw [mulS_coe hu]; rfl

/-- The dilation of the walks, for a curve `c`. -/
def WalkG (k : ℝ) (u : ℂ) (c : Contour) : Prop :=
  c ∈ MoT.Pf.S17_N17_2.Md ∧ clocked volume (dilate u c) ∈ MoT.Pf.S17_N17_2.Md ∧
    rootWalks k (clocked volume (dilate u c)) =
      ((rootWalks k c).1.map (atInfinity fun z => u * z), (rootWalks k c).2.map (atInfinity fun z => u * z))

theorem ae_walkG (hγ : γ ∈ Ioo 0 2) (hu : u ≠ 0) : ∀ᵐ c ∂curveLaw γ, WalkG (γ ^ 2) u c := by
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md (MoT.Sfc.flowing_sq hγ)
  have hL := MoT.Pf.S17_N17_2.curveLaw_dilate γ hγ u hu
  have hmd' : ∀ᵐ c ∂curveLaw γ, clocked volume (dilate u c) ∈ MoT.Pf.S17_N17_2.Md :=
    ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) hL.1 (by rw [hL.2]; exact hmd)
  filter_upwards [hmd, hmd', MoT.Pf.S17_N17_2b.walks_dilate γ hγ u hu] with c h1 h2 h3
  exact ⟨h1, h2, h3⟩

/-- The walks of `u η` at `t` are those of `η` at `t`, times `u`. -/
theorem walk_dil {k t : ℝ} {c : Contour} (hu : u ≠ 0) (h1 : MoT.S26TRA.Clockable (reroot c t))
    (g : WalkG k u (clocked volume (reroot c t))) (i : Side) :
    walk k (dilate u c) t i = (walk k c t i).map (mulS hu) := by
  obtain ⟨A, σ, hA, hσ, eA⟩ := h1
  have e1 : clocked volume (reroot c t) = A := MoT.S26TRA.clocked_of hA hσ eA
  rw [e1] at g
  obtain ⟨hmd, hmd', g⟩ := g
  have hl : (0 : ℝ) < ‖u‖ ^ 2 := pow_pos (norm_pos_iff.2 hu) 2
  set S := clocked volume (dilate u A) with hS
  have hSA : S.areaTime := MoT.Pf.S17_N17_2.area_of_md hmd'
  have hSe : S = retime (dilate u A) (fun t => (‖u‖ ^ 2)⁻¹ * t) := MoT.Pf.S17_N17_2.clocked_dilate hmd hu
  have e3 : clocked volume (reroot (dilate u c) t) = S := by
    refine MoT.S26TRA.clocked_of hSA (σ := σ.trans (OrderIso.mulLeft₀ _ hl)) ?_ ?_
    · show ‖u‖ ^ 2 * σ 0 = 0
      rw [hσ, mul_zero]
    · rw [MoT.Full.reroot_dilate, eA, hSe]
      refine congrArg Contour.mk (funext fun s => ?_)
      show u * A.η (σ s) = u * A.η ((‖u‖ ^ 2)⁻¹ * (‖u‖ ^ 2 * σ s))
      rw [inv_mul_cancel_left₀ hl.ne']
  have e4 : i.select (rootWalks k S).1 (rootWalks k S).2 =
      (i.select (rootWalks k A).1 (rootWalks k A).2).map (atInfinity fun z => u * z) := by
    rw [g]; cases i <;> rfl
  have cm : Continuous (atInfinity fun z => u * z) := by rw [← mulS_coe hu]; exact (mulS hu).continuous
  have ct : ∀ w, Continuous (IGBlueprint.translate w) := fun w => IGBlueprint.Lib.N30_2Trace.continuous_translate w
  unfold walk
  dsimp only
  rw [e3, e1, e4, mulS_coe hu, IGBlueprint.Lib.N61_1.map_comp_curve cm (ct _), IGBlueprint.Lib.N61_1.map_comp_curve (ct _) cm]
  congr 1
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (mul_add _ _ _).symm

theorem chg_back (γ : ℝ) (g : PlaneField) (hu : u ≠ 0) :
    g = chg γ ⊤ (fun z => u * z + 0) (chg γ ⊤ (mulChart u⁻¹) g) := by
  have e : (fun z : ℂ => u * z + 0) = mulChart u := funext fun z => by rw [add_zero]; rfl
  rw [e, chg_comp γ (conf_mul_plane (inv_ne_zero hu)) (conf_mul_plane hu)]
  have e' : mulChart u⁻¹ ∘ mulChart u = id := funext fun z => inv_mul_cancel_left₀ hu z
  rw [e', chg_id]

/-- A walk in the new chart: the lengths are moved by a change of time of the walk. -/
theorem wallLen_dil {g : PlaneField} {A : Curve} (hu : u ≠ 0) (hs : A.start ≠ pole) (hf : A.finish = pole)
    (hL : IsCommonLength γ g A (wallLen γ g A)) :
    ∃ e : ℝ ≃o ℝ, MoT.Pf.S19_AtTime.Timed A (mulS hu) e ∧
      wallLen γ (chg γ ⊤ (mulChart u⁻¹) g) (A.map (mulS hu)) = (wallLen γ g A).map e := by
  obtain ⟨e, H, -, hl⟩ := MoT.Pf.S19_AtTime.wallLen_move (γ := γ) (g := chg γ ⊤ (mulChart u⁻¹) g) (g' := g)
    (A' := A) (b := u) (v := 0) hu (chg_back γ g hu) (Φ := mulS hu)
    (fun z => by rw [add_zero]; rfl) (mulS_pole hu) hs hf hL
  exact ⟨e, H, hl⟩

/-- The increments of length of the dilated pair. -/
theorem increment_dil {t : ℝ} {c : Contour} {g : PlaneField} {S : Set ℝ} (hu : u ≠ 0)
    (hG : GoodWalks γ g c S) (h0S : (0 : ℝ) ∈ S) (htS : t ∈ S) (ht : t ≠ 0)
    (hw : ∀ i, walk (γ ^ 2) (dilate u c) t i = (walk (γ ^ 2) c t i).map (mulS hu))
    (hw0 : ∀ i, walk (γ ^ 2) (dilate u c) 0 i = (walk (γ ^ 2) c 0 i).map (mulS hu)) (i : Side) :
    increment γ (chg γ ⊤ (mulChart u⁻¹) g) (dilate u c) i 0 t = increment γ g c i 0 t := by
  have move : ∀ s ∈ S, ∃ e : ℝ ≃o ℝ, MoT.Pf.S19_AtTime.Timed (walk (γ ^ 2) c s i) (mulS hu) e ∧
      wallLen γ (chg γ ⊤ (mulChart u⁻¹) g) ((walk (γ ^ 2) c s i).map (mulS hu)) =
        (wallLen γ g (walk (γ ^ 2) c s i)).map e := fun s hs =>
    wallLen_dil hu (by rw [(hG.ends s hs i).1]; exact OnePoint.coe_ne_infty _) (hG.ends s hs i).2.1 (hG.common s hs i).1
  obtain ⟨et, Ht, lt⟩ := move t htS
  obtain ⟨e0, H0, l0⟩ := move 0 h0S
  unfold increment
  rw [hw i, hw0 i]
  exact MoT.Pf.S19_AtTime.netLen_move Ht H0 lt l0 fun _ => hG.merge t htS 0 h0S ht i

/-- The path of lengths of the dilated pair is that of the first one. -/
theorem lengthPair_dil (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (hu : u ≠ 0) :
    ∀ᵐ x ∂P, lengthPair γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u (quantumCurve γ (h x) (ξ x))) =
      lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) := by
  have := hC.prob
  have hGae : ∀ᵐ c ∂curveLaw γ, WalkG (γ ^ 2) u c := ae_walkG hγ hu
  have hzero : ∀ᵐ x ∂P, WalkG (γ ^ 2) u (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) 0)) :=
    MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC (fun _ => 0) aemeasurable_const (indepFun_const_left _ _) _ hGae
  have htime : ∀ᵐ x ∂P, ∀ᵐ t : ℝ, WalkG (γ ^ 2) u (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)) := by
    obtain ⟨hC1, hi⟩ := MoT.S26TRA.coupled_prod hC (gaussianReal 0 1)
    have h1 := MoT.S17BR.n17_6_curve_check γ hγ _ _ _ hC1 (fun q => q.2) measurable_snd.aemeasurable hi _ hGae
    filter_upwards [Measure.ae_ae_of_ae_prod h1] with x hx using MoT.S26TRA.ac_gauss.ae_le hx
  filter_upwards [hzero, htime, MoT.S26TRA.ae_clockable hγ hC, MoT.S26TRA.ae_goodWalks hγ hC] with x a0 a1 a2 a3
  set η := quantumCurve γ (h x) (ξ x) with hη
  have key : ∀ᵐ t : ℝ, ∀ i, increment γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u η) i 0 t =
      increment γ (h x) η i 0 t := by
    filter_upwards [a1, a3, Measure.ae_ne volume (0 : ℝ)] with t c1 c3 c4 i
    obtain ⟨S, h0S, htS, hG⟩ := c3
    exact increment_dil hu hG h0S htS c4 (walk_dil hu (a2 t) c1) (walk_dil hu (a2 0) a0) i
  have e : IsPair γ (chg γ ⊤ (mulChart u⁻¹) (h x)) (dilate u η) = IsPair γ (h x) η := by
    funext z
    refine propext (and_congr_right fun _ => ⟨fun h1 => ?_, fun h1 => ?_⟩)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i)
    · filter_upwards [h1, key] with t c1 c2 i using (c1 i).trans (c2 i).symm
  unfold lengthPair
  rw [e]

/-! ### The lengths in area time -/

theorem scale_eq_dilate {c : Contour} (hc : c ∈ MoT.Pf.S17_N17_2.Md) {a : ℝ} (ha : 0 < a) :
    clocked volume (dilate (a : ℂ) c) = scale a c := by
  rw [MoT.Pf.S17_N17_2.clocked_dilate hc (Complex.ofReal_ne_zero.2 ha.ne')]
  refine congrArg Contour.mk (funext fun t => ?_)
  show (a : ℂ) * c.η ((‖(a : ℂ)‖ ^ 2)⁻¹ * t) = (a : ℂ) * c.η (t / a ^ 2)
  rw [Complex.norm_real, Real.norm_of_nonneg ha.le, inv_mul_eq_div]

/-- The lengths of the dilated pair, in area time. -/
theorem lengthAt_dil (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ x ∂P, ∀ i t, lengthAt γ i (chg γ ⊤ (mulChart (a : ℂ)⁻¹) (h x)) (scale a (ξ x)) t =
      lengthAt γ i (h x) (ξ x) (t / a ^ 2) := by
  have hu0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have ha2 : (0 : ℝ) < a ^ 2 := pow_pos ha 2
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have harea : ∀ᵐ x ∂P, MoT.Sk03.AreaGood γ (restrictField deletedPlane (h x)) := by
    refine ae_of_ae_map (p := fun g => MoT.Sk03.AreaGood γ (restrictField deletedPlane g)) hC.field.1 ?_
    rw [hC.field.2]; exact MoT.S05M4.ae_cone hγ hW
  have hmd : ∀ᵐ x ∂P, ξ x ∈ MoT.Pf.S17_N17_2.Md := by
    refine ae_of_ae_map (p := fun c => c ∈ MoT.Pf.S17_N17_2.Md) hC.curve.1 ?_
    rw [hC.curve.2]; exact MoT.Pf.S17_N17_2.ae_md hk
  filter_upwards [harea, hmd, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, lengthPair_dil hγ hC hu0]
    with x H hξ Q L i t
  obtain ⟨hT, -, -, -, -, τ, -, h0, hτ⟩ := Q
  have e0 : chg γ ⊤ (mulChart (a : ℂ)⁻¹) (h x) = chg γ ⊤ (fun z => (a : ℂ)⁻¹ * z) (h x) := rfl
  have harea' : planeArea γ (chg γ ⊤ (mulChart (a : ℂ)⁻¹) (h x)) = (planeArea γ (h x)).map fun z => (a : ℂ) * z :=
    MoT.Full.area_mul hγ H hu0
  have hcurve : quantumCurve γ (chg γ ⊤ (mulChart (a : ℂ)⁻¹) (h x)) (scale a (ξ x)) =
      dilate (a : ℂ) (quantumCurve γ (h x) (ξ x)) := by
    have h1 := (MoT.Full.curve_mul hγ H hξ hu0 hT h0 hτ).1
    rwa [scale_eq_dilate hξ ha, ← e0] at h1
  have hint : ∀ s r : ℝ, (scale a (ξ x)).interval (a ^ 2 * s) (a ^ 2 * r) =
      (fun z => (a : ℂ) * z) '' (ξ x).interval s r := fun s r => by
    have e : (fun v : ℝ => v / a ^ 2) '' Icc (a ^ 2 * s) (a ^ 2 * r) = Icc s r := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨(le_div_iff₀' ha2).2 hw.1, (div_le_iff₀' ha2).2 hw.2⟩
      · intro hv
        exact ⟨a ^ 2 * v, ⟨mul_le_mul_of_nonneg_left hv.1 ha2.le, mul_le_mul_of_nonneg_left hv.2 ha2.le⟩,
          mul_div_cancel_left₀ _ ha2.ne'⟩
    show (fun v => (a : ℂ) * (ξ x).η (v / a ^ 2)) '' Icc (a ^ 2 * s) (a ^ 2 * r) = _ '' ((ξ x).η '' Icc s r)
    rw [← e, image_image, image_image]
  have htime : ∀ s, quantumTime γ (chg γ ⊤ (mulChart (a : ℂ)⁻¹) (h x)) (scale a (ξ x)) (a ^ 2 * s) =
      quantumTime γ (h x) (ξ x) s := by
    intro s
    have m : ∀ b b' : ℝ, planeArea γ (chg γ ⊤ (mulChart (a : ℂ)⁻¹) (h x))
        ((scale a (ξ x)).interval (a ^ 2 * b) (a ^ 2 * b')) = planeArea γ (h x) ((ξ x).interval b b') := fun b b' => by
      rw [harea', hint, (MoT.Full.mul_me hu0).map_apply, preimage_image_eq _ (mul_right_injective₀ hu0)]
    have m1 := m 0 s
    have m2 := m s 0
    rw [mul_zero] at m1 m2
    have e : (0 ≤ a ^ 2 * s) = (0 ≤ s) := propext (mul_nonneg_iff_of_pos_left ha2)
    unfold quantumTime MoT.Sfc.clock
    simp only [e, m1, m2]
  have ht : t = a ^ 2 * (t / a ^ 2) := (mul_div_cancel₀ t ha2.ne').symm
  unfold lengthAt
  rw [hcurve, L]
  conv_lhs => rw [ht, htime]

/-! ### The marks and the walks from the marked points -/

/-- The marks and the walks of the dilated curve from the dilated points. -/
theorem ae_marks (hγ : γ ∈ Ioo 0 2) (z : ℕ → ℂ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ c ∂curveLaw γ, ∀ n, mark (fun n => (a : ℂ) * z n) (scale a c) n = a ^ 2 * mark z c n ∧
      ∀ i, mwalk γ (fun n => (a : ℂ) * z n) i (scale a c) n =
        (mwalk γ z i c n).map (mulS (Complex.ofReal_ne_zero.2 ha.ne' : (a : ℂ) ≠ 0)) := by
  have hu0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have ha2 : (0 : ℝ) < a ^ 2 := pow_pos ha 2
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hL := map_scale_curveLaw γ hγ a ha
  have push : ∀ {p : Contour → Prop}, (∀ᵐ c ∂curveLaw γ, p c) → ∀ᵐ c ∂curveLaw γ, p (scale a c) := fun H =>
    ae_of_ae_map (measurable_scaleMap a).aemeasurable (by rwa [hL])
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ MoT.Pf.S17_N17_2.Md := MoT.Pf.S17_N17_2.ae_md hk
  have h1 : ∀ᵐ c ∂curveLaw γ, ∀ n, c.atMark (z n) :=
    ae_all_iff.2 fun n => MoT.Pf.S17_N1.n17_1_once γ hγ (z n)
  have h2 : ∀ᵐ c ∂curveLaw γ, ∀ n, (scale a c).atMark ((a : ℂ) * z n) :=
    ae_all_iff.2 fun n => push (MoT.Pf.S17_N1.n17_1_once γ hγ ((a : ℂ) * z n))
  have h3 : ∀ᵐ c ∂curveLaw γ, ∀ n, WalkG (γ ^ 2) (a : ℂ) (reroot c (c.through (z n))) := by
    refine ae_all_iff.2 fun n => ?_
    have H := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ (z n)
    exact ae_of_ae_map (p := fun c => WalkG (γ ^ 2) (a : ℂ) c) H.1 (by rw [H.2]; exact ae_walkG hγ hu0)
  filter_upwards [hmd, push hmd, h1, h2, h3, MoT.Pf.S18_WalkMeas.walkFrom_eq hγ,
    push (MoT.Pf.S18_WalkMeas.walkFrom_eq hγ)] with c c1 c2 c3 c4 c5 c6 c7 n
  have hz : c.η (c.through (z n)) = z n := by
    have : c.through (z n) ∈ c.η ⁻¹' {z n} := by rw [c3 n]; rfl
    exact this
  have ht : (scale a c).through ((a : ℂ) * z n) = a ^ 2 * c.through (z n) := by
    have h' : a ^ 2 * c.through (z n) ∈ (scale a c).η ⁻¹' {(a : ℂ) * z n} := by
      show (a : ℂ) * c.η (a ^ 2 * c.through (z n) / a ^ 2) = (a : ℂ) * z n
      rw [mul_div_cancel_left₀ _ ha2.ne', hz]
    rw [c4 n] at h'
    exact (show a ^ 2 * c.through (z n) = _ from h').symm
  refine ⟨ht, fun i => ?_⟩
  set A := reroot c (c.through (z n)) with hA
  have hr : reroot (scale a c) (a ^ 2 * c.through (z n)) = clocked volume (dilate (a : ℂ) A) := by
    rw [scale_eq_dilate (c5 n).1 ha]
    refine congrArg Contour.mk (funext fun s => ?_)
    show (a : ℂ) * c.η ((a ^ 2 * c.through (z n) + s) / a ^ 2) - (a : ℂ) * c.η (a ^ 2 * c.through (z n) / a ^ 2) =
      (a : ℂ) * (c.η (c.through (z n) + s / a ^ 2) - c.η (c.through (z n)))
    rw [add_div, mul_div_cancel_left₀ _ ha2.ne', mul_sub]
  have cm : Continuous (atInfinity fun w => (a : ℂ) * w) := by rw [← mulS_coe hu0]; exact (mulS hu0).continuous
  have ct : ∀ w, Continuous (IGBlueprint.translate w) := fun w => IGBlueprint.Lib.N30_2Trace.continuous_translate w
  have e4 : i.select (rootWalks (γ ^ 2) (clocked volume (dilate (a : ℂ) A))).1
        (rootWalks (γ ^ 2) (clocked volume (dilate (a : ℂ) A))).2 =
      (i.select (rootWalks (γ ^ 2) A).1 (rootWalks (γ ^ 2) A).2).map (atInfinity fun w => (a : ℂ) * w) := by
    rw [(c5 n).2.2]; cases i <;> rfl
  have w1 : mwalk γ (fun n => (a : ℂ) * z n) i (scale a c) n =
      (i.select (rootWalks (γ ^ 2) (clocked volume (dilate (a : ℂ) A))).1
        (rootWalks (γ ^ 2) (clocked volume (dilate (a : ℂ) A))).2).map (translate ((a : ℂ) * z n)) := by
    unfold mwalk
    rw [c7 ((a : ℂ) * z n) i, MoT.Pf.S18_N6.walk_mark c2, ht, hr]
  have w2 : mwalk γ z i c n = (i.select (rootWalks (γ ^ 2) A).1 (rootWalks (γ ^ 2) A).2).map (translate (z n)) := by
    unfold mwalk
    rw [c6 (z n) i, MoT.Pf.S18_N6.walk_mark c1]
  rw [w1, w2, e4, mulS_coe hu0, IGBlueprint.Lib.N61_1.map_comp_curve cm (ct _),
    IGBlueprint.Lib.N61_1.map_comp_curve (ct _) cm]
  congr 1
  funext x
  cases x using OnePoint.rec with
  | infty => rfl
  | coe w => exact congrArg pt (mul_add _ _ _).symm

/-! ### The dilated pair is good -/

/-- The dilated pair is good for the dilated marks. -/
theorem nice_dil {z : ℕ → ℂ} {i : Side} {τ : ℕ → ℕ → Contour → ℝ} {g g' : PlaneField} {c c' : Contour} {a : ℝ}
    (ha : 0 < a) (hu : (a : ℂ) ≠ 0) (hg' : g' = chg γ ⊤ (mulChart (a : ℂ)⁻¹) g) (N : Nice γ z i τ g c)
    (W : Walky γ z i g c) (hlen : ∀ t, lengthAt γ i g' c' t = lengthAt γ i g c (t / a ^ 2))
    (hm : ∀ n, mark (fun n => (a : ℂ) * z n) c' n = a ^ 2 * mark z c n)
    (hw : ∀ n, mwalk γ (fun n => (a : ℂ) * z n) i c' n = (mwalk γ z i c n).map (mulS hu)) :
    Nice γ (fun n => (a : ℂ) * z n) i (fun n m _ => a ^ 2 * τ n m c) g' c' := by
  have ha2 : (0 : ℝ) < a ^ 2 := pow_pos ha 2
  have hlen' : ∀ t, lengthAt γ i g' c' (a ^ 2 * t) = lengthAt γ i g c t := fun t => by
    rw [hlen, mul_div_cancel_left₀ _ ha2.ne']
  have move : ∀ n, ∃ e : ℝ ≃o ℝ, MoT.Pf.S19_AtTime.Timed (mwalk γ z i c n) (mulS hu) e ∧
      wallLen γ g' (mwalk γ (fun n => (a : ℂ) * z n) i c' n) = (wallLen γ g (mwalk γ z i c n)).map e := fun n => by
    rw [hw n, hg']
    exact wallLen_dil hu (W.start n) (W.finish n) (W.common n)
  choose e T l using move
  have emb : ∀ n, MeasurableEmbedding (e n) := fun n => (e n).toHomeomorph.measurableEmbedding
  have sym0 : ∀ n, (e n).symm 0 = 0 := fun n => (e n).injective (by rw [(e n).apply_symm_apply, (T n).zero])
  have sym1 : ∀ n, (e n).symm 1 = 1 := fun n => (e n).injective (by rw [(e n).apply_symm_apply, (T n).one])
  have Icc0 : ∀ n p, (wallLen γ g' (mwalk γ (fun n => (a : ℂ) * z n) i c' n)) (Icc 0 (e n p)) =
      wallLen γ g (mwalk γ z i c n) (Icc 0 p) := fun n p => by
    rw [l n, (emb n).map_apply]
    congr 1
    ext x
    show 0 ≤ e n x ∧ e n x ≤ e n p ↔ 0 ≤ x ∧ x ≤ p
    rw [(e n).le_iff_le]
    refine and_congr_left fun _ => ?_
    have := (e n).le_iff_le (x := 0) (y := x)
    rwa [(T n).zero] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show lengthAt γ i g' c' = fun t => lengthAt γ i g c (t / a ^ 2) from funext hlen]
    exact N.cont.comp (continuous_id.div_const _)
  · intro b b' hb
    obtain ⟨n, hn⟩ := N.dense (b / a ^ 2) (b' / a ^ 2) (div_lt_div_of_pos_right hb ha2)
    refine ⟨n, ?_⟩
    rw [hm n]
    exact ⟨(div_lt_iff₀' ha2).1 hn.1, (lt_div_iff₀' ha2).1 hn.2⟩
  · intro n x
    rw [l n, (emb n).map_apply]
    have : (e n) ⁻¹' {x} = {(e n).symm x} := by
      ext y
      exact ⟨fun h => by rw [mem_singleton_iff, ← show e n y = x from h, (e n).symm_apply_apply],
        fun h => by rw [show y = (e n).symm x from h]; exact (e n).apply_symm_apply x⟩
    rw [this]
    exact N.atoms n _
  · intro n x y hx hxy hy
    rw [l n, (emb n).map_apply]
    have : (e n) ⁻¹' Ioo x y = Ioo ((e n).symm x) ((e n).symm y) := (e n).preimage_Ioo x y
    rw [this]
    refine N.full n _ _ ?_ ((e n).symm.strictMono hxy) ?_
    · rw [← sym0 n]; exact (e n).symm.monotone hx
    · rw [← sym1 n]; exact (e n).symm.monotone hy
  · intro n b hb
    rw [l n, (emb n).map_apply]
    have : (e n) ⁻¹' Iic b = Iic ((e n).symm b) := (e n).preimage_Iic b
    rw [this]
    refine N.fin n _ ?_
    rw [← sym1 n]
    exact (e n).symm.strictMono hb
  · intro n m hnm
    rw [hm n, hm m] at hnm ⊢
    have h0 : mark z c n < mark z c m := lt_of_mul_lt_mul_left hnm ha2.le
    obtain ⟨hI, hmin, hM, hn', hm'⟩ := N.land n m h0
    have hA : mwalk γ z i c n ≠ mwalk γ z i c m → IsLeast ((mwalk γ z i c n).tailPairs (mwalk γ z i c m))
        ((mwalk γ z i c n).merger (mwalk γ z i c m)) := fun _ => W.merge n m h0
    have hM' : (mwalk γ (fun n => (a : ℂ) * z n) i c' n).merger (mwalk γ (fun n => (a : ℂ) * z n) i c' m) =
        (e n ((mwalk γ z i c n).merger (mwalk γ z i c m)).1, e m ((mwalk γ z i c n).merger (mwalk γ z i c m)).2) := by
      rw [hw n, hw m]
      exact MoT.Pf.S19_AtTime.merger_move (T n) (T m) (W.merge n m h0)
    have unit : ∀ k p, p ∈ Ioo (0 : ℝ) 1 → e k p ∈ Ioo (0 : ℝ) 1 := fun k p hp => by
      have h1 := (e k).strictMono hp.1
      have h2 := (e k).strictMono hp.2
      rw [(T k).zero] at h1
      rw [(T k).one] at h2
      exact ⟨h1, h2⟩
    refine ⟨⟨mul_le_mul_of_nonneg_left hI.1 ha2.le, mul_le_mul_of_nonneg_left hI.2 ha2.le⟩, fun v hv => ?_, ?_, ?_, ?_⟩
    · rw [hlen', hlen]
      exact hmin _ ⟨(le_div_iff₀' ha2).2 hv.1, (div_le_iff₀' ha2).2 hv.2⟩
    · rw [hM']
      exact ⟨unit n _ hM.1, unit m _ hM.2⟩
    · rw [hlen', hlen', hM', Icc0]
      exact hn'
    · rw [hlen', hlen', hM', Icc0]
      exact hm'

/-! ### The two relations -/

/-- **The relations of the contour under a dilation.** -/
theorem n23_4_scale_rel (hγ : γ ∈ Ioo 0 2) (A : Contour → ℝ → ℝ × ℝ)
    (hA : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Sfc.Coupled γ P h ξ → ∀ᵐ x ∂P, ∀ i, areaRel γ i (h x) (ξ x) = relOf A i (ξ x)) (a : ℝ) (ha : 0 < a) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i,
      relOf A i (scale a c) = (fun p : ℝ × ℝ => (p.1 / a ^ 2, p.2 / a ^ 2)) ⁻¹' relOf A i c := by
  have hu : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have ha2 : (0 : ℝ) < a ^ 2 := pow_pos ha 2
  have hcurve : IsProbabilityMeasure (curveLaw γ) := prob_curveLaw γ hγ
  set P := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hP
  have hC : Coupled γ P Prod.fst Prod.snd := by
    have := prob_cone γ hγ
    refine ⟨by infer_instance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩,
      indepFun_prod measurable_id measurable_id⟩
    · show P.map Prod.fst = _
      rw [hP]; simp
    · show P.map Prod.snd = _
      rw [hP]; simp
  have hC₂ : Coupled γ P Prod.fst (fun p => scale a p.2) := by
    refine ⟨hC.prob, hC.field, ⟨((measurable_scaleMap a).comp measurable_snd).aemeasurable, ?_⟩,
      hC.indep.comp measurable_id (measurable_scaleMap a)⟩
    have e := Measure.map_map (μ := P) (measurable_scaleMap a) measurable_snd
    refine e.symm.trans ?_
    rw [hC.curve.2]
    exact map_scale_curveLaw γ hγ a ha
  obtain ⟨z, hz⟩ := TopologicalSpace.exists_dense_seq ℂ
  set z' : ℕ → ℂ := fun n => (a : ℂ) * z n with hz'def
  have hz' : DenseRange z' := by
    have h1 : DenseRange fun w : ℂ => (a : ℂ) * w := (Homeomorph.mulLeft₀ (a : ℂ) hu).surjective.denseRange
    exact h1.comp hz (continuous_const_mul _)
  obtain ⟨τ, hτ⟩ := ae_nice γ hγ z hz
  obtain ⟨τ', hτ'⟩ := ae_nice γ hγ z' hz'
  have hmarks : ∀ᵐ p ∂P, ∀ n, mark z' (scale a p.2) n = a ^ 2 * mark z p.2 n ∧
      ∀ i, mwalk γ z' i (scale a p.2) n = (mwalk γ z i p.2 n).map (mulS hu) := by
    refine ae_of_ae_map (p := fun c => ∀ n, mark z' (scale a c) n = a ^ 2 * mark z c n ∧
      ∀ i, mwalk γ z' i (scale a c) n = (mwalk γ z i c n).map (mulS hu)) hC.curve.1 ?_
    rw [hC.curve.2]
    exact ae_marks hγ z ha
  have key : ∀ᵐ p ∂P, ∀ i,
      relOf A i (scale a p.2) = (fun q : ℝ × ℝ => (q.1 / a ^ 2, q.2 / a ^ 2)) ⁻¹' relOf A i p.2 := by
    filter_upwards [hA _ P _ _ hC, hA _ P _ _ hC₂, hτ _ P _ _ hC, hτ' _ P _ _ hC₂, lengthAt_dil hγ hC ha, hmarks]
      with p h1 h2 N N' L M i
    obtain ⟨hN, ⟨hqm, hqc, -⟩, -, W⟩ := N
    obtain ⟨hN', ⟨hqm', hqc', -⟩, -⟩ := N'
    have T := nice_dil ha hu rfl (hN i) (W i) (L i) (fun n => (M n).1) (fun n => (M n).2 i)
    rw [← h2 i, ← h1 i, areaRel_eq_treeRel γ i _ _ hqm' hqc', areaRel_eq_treeRel γ i _ _ hqm hqc,
      treeRel_indep (hN' i) T, show lengthAt γ i (chg γ ⊤ (mulChart (a : ℂ)⁻¹) p.1) (scale a p.2) =
        fun t => lengthAt γ i p.1 p.2 (t / a ^ 2) from funext (L i)]
    ext ⟨s, t⟩
    have himg : (fun v : ℝ => v / a ^ 2) '' uIcc s t = uIcc (s / a ^ 2) (t / a ^ 2) := by
      simp only [div_eq_mul_inv]
      exact image_mul_const_uIcc _ _ _
    simp only [treeRel, mem_setOf_eq, mem_preimage, ← himg, forall_mem_image]
  have := prob_cone γ hγ
  obtain ⟨g, hg⟩ := (Measure.ae_ae_of_ae_prod (p := fun p : PlaneField × Contour => ∀ i,
    relOf A i (scale a p.2) = (fun q : ℝ × ℝ => (q.1 / a ^ 2, q.2 / a ^ 2)) ⁻¹' relOf A i p.2) key).exists
  exact hg

end MoT.N23.Dil
