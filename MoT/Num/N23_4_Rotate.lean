import MoT.Pf.S23_P1
import MoT.Num.N23_4Pieces
import MoT.Num.N23_4_Turn

/-! # 23.4 (b): the law of the contour is invariant under rotations

The rays of the field `H(e^{-iθ} ·) + θ r / 2π` from the turned seeds are the turned rays of `H`, so the orders of the seeds agree.
The turned contour of `H` runs through the turned seeds in this order, is parametrized by area and is at `0` at time `0`; the
contour is the only such curve. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real

namespace MoT.N23.Turn

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N28_4.PolarPieces (turn rot_ne rot_neg_mul)
open MoT.Pf.S23_P1

variable {k k' α : ℝ}

/-- The turned field on plane fields. -/
def rotP (k α : ℝ) (h : PlaneField) : PlaneField := (fld (sd k) α (reduceField (sd k).r h)).rep

theorem reduce_rotP (hk : flowing k) (h : PlaneField) :
    reduceField (sd k).r (rotP k α h) = fld (sd k) α (reduceField (sd k).r h) :=
  N21_2.reduce_rep (N21_2.seed_r_pos (good hk)) _

theorem fld_law (hk : flowing k) (α : ℝ) : MeasurePreserving (fld (sd k) α) (wpField (sd k).r) (wpField (sd k).r) :=
  N24_4.scale_preserving (rot_ne (-α)) _ (N21_2.seed_r_pos (good hk))

theorem rotP_law (hk : flowing k) (α : ℝ) : MeasurePreserving (rotP k α) (plaw (sd k)) (plaw (sd k)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : MeasurePreserving (reduceField (sd k).r) (plaw (sd k)) (wpField (sd k).r) :=
    ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  have h2 : MeasurePreserving ModField.rep (wpField (sd k).r) (plaw (sd k)) :=
    ⟨N21_2.measurable_rep hr, (N28_3.plane_background_law (good hk)).symm⟩
  exact h2.comp ((fld_law hk α).comp h1)

/-- The turned field seen from the turned point is the turned field seen from the point. -/
theorem nf_rotP (hk : flowing k) (α : ℝ) (u : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r (cis α * u) c (rotP k α h) = fld (sd k) α (nf (sd k).r u c h) := by
  have hr := N21_2.seed_r_pos (good hk)
  set r := (sd k).r with hrd
  set β : ℝ := α * r / (2 * π) with hβ
  set M : PlaneField → PlaneField := pullAdd ⊤ (fun z => cis (-α) * z) (fun _ => β) with hM
  have hMs : ∀ (g : PlaneField) (m : ℝ), M (shift g m) = shift (M g) m := fun g m => by
    refine N21_2Fin.fld_ext fun φ => ?_
    simp only [hM]
    rw [N21_2.shift_apply, pull_apply, pull_apply, N21_2.shift_apply, N24_5.mass_push]
    ring
  have hfld : ∀ H : WPField (sd k).r, fld (sd k) α H = reduceField r (M H.rep) := fun H => rfl
  obtain ⟨m, hm⟩ : ∃ m : ℤ, rotP k α h = shift (M h) (m * r) := by
    obtain ⟨m₁, h1⟩ := rep_reduce_ex hr h
    obtain ⟨m₂, h2⟩ := rep_reduce_ex hr (M (reduceField r h).rep)
    refine ⟨m₁ + m₂, ?_⟩
    show (reduceField r (M (reduceField r h).rep)).rep = _
    rw [h2, h1, hMs]
    refine N21_2Fin.fld_ext fun φ => ?_
    rw [N21_2.shift_apply, N21_2.shift_apply, N21_2.shift_apply]
    push_cast; ring
  obtain ⟨m', hm'⟩ := rep_reduce_ex hr (moveField ⊤ u c h)
  have e1 : moveField (⊤ : Window) (cis α * u) c (shift (M h) (m * r)) =
      shift (moveField ⊤ (cis α * u) c (M h)) (m * r) := by
    refine N21_2Fin.fld_ext fun φ => ?_
    rw [N21_2.shift_apply, moveField_apply (maps_top _), moveField_apply (maps_top _), N21_2.shift_apply, mass_bk]
    ring
  have e2 : M (shift (moveField (⊤ : Window) u c h) (m' * r)) = shift (moveField ⊤ (cis α * u) c (M h)) (m' * r) := by
    rw [hMs]
    congr 1
    refine N21_2Fin.fld_ext fun φ => ?_
    simp only [hM]
    rw [pull_apply, moveField_apply (maps_top u), moveField_apply (maps_top _), pull_apply, N24_5.mass_push, mass_bk]
    have : bk u (maps_top u) (N24_5.push (rot_ne (-α)) φ) =
        N24_5.push (rot_ne (-α)) (bk (cis α * u) (maps_top _) φ) := by
      ext w
      rw [bk_apply, N24_5.push_apply, N24_5.push_apply, bk_apply]
      congr 2
      rw [IGBlueprint.Lib.N28_4.PolarPieces.rot_of_neg]
      have := rot_ne α
      field_simp
    rw [this]; ring
  unfold nf
  rw [hm, e1, reduce_shift_int, hfld]
  show _ = reduceField r (M (reduceField r (moveField ⊤ u c h)).rep)
  rw [hm', e2, reduce_shift_int]

variable {F : WPField (sd k).r → PlaneRay}

theorem ae_rot (hk : flowing k) (hF : PlaneVersion (sd k) F) (α : ℝ) :
    ∀ᵐ H ∂wpField (sd k).r, F (fld (sd k) α H) = turn α (F H) := by
  have h1 := turn_entrance (good hk) α
  have h2 : ∀ᵐ y ∂entrance (sd k), F (fld (sd k) α y.2) = turn α (F y.2) := by
    filter_upwards [hF.2, h1.quasiMeasurePreserving.ae hF.2] with y h3 h4
    rw [h3]; exact h4
  rw [← graph_entrance (good hk) hF] at h2
  exact ae_of_ae_map (hF.1.prodMk measurable_id).aemeasurable h2

/-- The rays of the turned field are the turned rays of the field. -/
theorem ln_rot (hk : flowing k) (hF : PlaneVersion (sd k) F) (θ α : ℝ) (u : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ t, ln F θ (cis α * u) (rotP k α h) t = cis α * ln F θ u h t := by
  have h1 := ae_rot hk hF α
  rw [← law_nf (good hk) u (θ * (sd k).σ)] at h1
  filter_upwards [ae_of_ae_map (measurable_nf _ _ _).aemeasurable h1] with h h2 t
  unfold ln ray pos
  rw [nf_rotP hk, h2]
  exact (mul_add _ _ _).symm

/-! ## The order of the seeds -/

variable {e e' g g' : ℂ → PlaneRay} {S S' : Set ℂ} {u v : ℂ}

theorem line_rot {E G : PlaneRay} (hE : Nice E) (hG : Nice G) (h : ∀ t, cis α * pos G v t = pos E (cis α * v) t) :
    ∃ n : ℤ, ∀ (m : ℤ) (z : ℂ), (z + α * Complex.I ∈ upSet (line E (m + n)) ↔ z ∈ upSet (line G m)) ∧
      (z + α * Complex.I ∈ downSet (line E (m + n)) ↔ z ∈ downSet (line G m)) := by
  obtain ⟨n, hn⟩ := lifts_differ (f := fun t : ℝ => line G 0 t + α * Complex.I) (g := fun t : ℝ => line E 0 t)
    ((properLine hG 0).cont.add continuous_const) (properLine hE 0).cont
    (fun t => by
      have h1 := exp_line (v := v) hG 0 t
      have h2 := exp_line (v := cis α * v) hE 0 t
      have h3 := h t
      rw [← h1, ← h2, mul_add] at h3
      rw [Complex.exp_add, mul_comm]
      exact add_right_cancel h3) 0
  refine ⟨n, fun m z => N29_1.sides_translate (properLine hG m) (properLine hE (m + n)) ?_ z⟩
  have h4 : ∀ t, line E (m + n) t = line G m t + α * Complex.I := fun t => by
    have h5 := hn t
    have h6 := line_turn E 0 (m + n) t
    have h7 := line_turn G 0 m t
    rw [zero_add] at h6 h7
    have h8 : N31_6Fin.turn (m + n) = N31_6Fin.turn m + N31_6Fin.turn n := by unfold N31_6Fin.turn; push_cast; ring
    rw [h6, h7, h8, add_right_comm _ (N31_6Fin.turn m), h5]; ring
  rw [← range_comp]
  exact congrArg range (funext h4)

/-- **A rotation carries the order along.** -/
theorem lt_rot (W : World k e e' S) (W' : World k' g g' S') (hS : ∀ u ∈ S', cis α * u ∈ S)
    (hu : u ∈ S') (hv : v ∈ S') (h : ∀ t, cis α * pth g v t = pth e (cis α * v) t)
    (h' : ∀ t, cis α * pth g' v t = pth e' (cis α * v) t) : Lt g u v ↔ Lt e (cis α * u) (cis α * v) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have hne : cis α * u ≠ cis α * v := (mul_right_injective₀ (rot_ne α)).ne huv
  refine and_congr (iff_of_true huv hne) ?_
  obtain ⟨m₀, hd⟩ := W'.alt v hv
  obtain ⟨n, hn⟩ := line_rot (W.nL _ (hS v hv)) (W'.nL v hv) h
  obtain ⟨n', hn'⟩ := line_rot (W.nR _ (hS v hv)) (W'.nR v hv) h'
  set w : ℂ := α * Complex.I with hw
  have hD : Alt (e (cis α * v)) (e' (cis α * v)) (m₀ + n - n') := fun m => by
    have e1 : m + (m₀ + n - n') = m - n' + m₀ + n := by ring
    have e2 : m + 1 = m - n' + 1 + n' := by ring
    obtain ⟨h1, h2⟩ := hd (m - n')
    refine ⟨fun z hz => ?_, fun z hz => ?_⟩
    · have h3 := (hn' (m - n') (z - w)).2
      rw [sub_add_cancel, sub_add_cancel] at h3
      have h4 := (hn (m - n' + m₀) (z - w)).2.2 (h1 (h3.1 hz))
      rwa [sub_add_cancel, ← e1] at h4
    · have h3 := (hn (m - n' + m₀) (z - w)).2
      rw [sub_add_cancel, ← e1] at h3
      have h4 := (hn' (m - n' + 1) (z - w)).2.2 (h2 (h3.1 hz))
      rwa [sub_add_cancel, ← e2] at h4
  have hexp : ∀ a : ℂ, Complex.exp (a + w) = cis α * Complex.exp a := fun a => by
    rw [Complex.exp_add, mul_comm]; rfl
  rw [idx_shift_iff W (hS v hv) 0 n, (region W (hS u hu) (hS v hv) hne hD n).1, (region W' hu hv huv hd 0).1,
    show n + 1 - (m₀ + n - n') = 0 + 1 - m₀ + n' by ring]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    refine ⟨a + w, ⟨?_, (hn' _ a).2.2 h2⟩, ?_⟩
    · have := (hn 0 a).1.2 h1; rwa [zero_add] at this
    · rw [hexp, ← mul_add, h3]
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    have e3 : a = a - w + w := (sub_add_cancel _ _).symm
    refine ⟨a - w, ⟨(hn 0 _).1.1 ?_, (hn' _ _).2.1 ?_⟩, ?_⟩
    · rwa [zero_add, ← e3]
    · rwa [← e3]
    · refine mul_right_injective₀ (rot_ne α) ?_
      show cis α * (Complex.exp (a - w) + v) = cis α * u
      rw [mul_add, ← hexp, sub_add_cancel]
      exact h3

/-! ## The contour of the turned field -/

/-- **The contour of the turned field is the turned contour.** -/
theorem planeContour_rotate {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (α : ℝ) :
    ∀ᵐ H ∂wpField (period (γ ^ 2)),
      planeContour (γ ^ 2) (H.inChart ⊤ (fun w => cis (-α) * w) (fun _ => α * period (γ ^ 2) / (2 * π))) =
        MoT.Sfc.rotate α (planeContour (γ ^ 2) H) := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  set k := γ ^ 2 with hkdef
  have ha : cis α ≠ 0 := rot_ne α
  have hr := N21_2.seed_r_pos (good hk)
  have hper : (sd k).r = period k := N29_11Fin.sd_r hk
  have key : ContourVersion k (planeContour k) := (IGBlueprint.n32_2 k hk).1
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  -- the seeds `q` and their images `w`
  obtain ⟨q, hqi, hq⟩ := N31_7Fin.exists_enum_inj
  obtain ⟨i₀, hi₀⟩ : (0 : ℂ) ∈ range q := by rw [hq]; exact N31_2Fin.zero_mem_dy
  set w : ℕ → ℂ := fun i => cis α * q i with hw
  have hwi : Function.Injective w := fun i j h => hqi (mul_right_injective₀ ha h)
  have hw0 : w i₀ = 0 := by rw [hw]; simp [hi₀]
  have hqd : Dense (range q) := by rw [hq]; exact N32_1Fin.dense_dy
  have hwd : Dense (range w) := by
    have hsur : Function.Surjective fun u => cis α * u := fun y => ⟨(cis α)⁻¹ * y, mul_inv_cancel_left₀ ha y⟩
    exact DenseRange.comp hsur.denseRange hqd (by fun_prop)
  have trees : ∀ z : ℕ → ℂ, Function.Injective z → Dense (range z) → ∃ L R : PlaneField → Tree,
      WholeTrees k (plaw (sd k)) z id L R ∧
      (∀ᵐ h ∂plaw (sd k), ∀ i, ∃ j : ℤ, L h i = ((ray F (π / 2) (z i) h).addIndex j).sequence) := by
    intro z hzi hzd
    choose L _ hL hL' using fun i => exists_ray_sample hk hF (π / 2) (z i)
    choose R _ hR _ using fun i => exists_ray_sample hk hF (-π / 2) (z i)
    have fam : ∀ (θ : ℝ) (A : ℕ → PlaneField → Ray),
        (∀ i, RaySample (.plane (sd k).r) (sd k) (plaw (sd k)) (z i) θ id (A i)) →
        planeSamples k θ (plaw (sd k)) z id fun h i => A i h := fun θ A hA => by
      have : SameField (.plane (sd k).r) k (plaw (sd k)) z (fun _ => θ) id fun h i => A i h :=
        ⟨hk, fits_plane hk, isProb_plaw (good hk), ⟨aemeasurable_id, Measure.map_id⟩, hA⟩
      rw [hper] at this
      exact this
    exact ⟨fun h i => L i h, fun h i => R i h, ⟨⟨hzd, hzi⟩, fam _ L hL, fam _ R hR⟩, ae_all_iff.2 hL'⟩
  obtain ⟨L, R, ht, hL⟩ := trees q hqi hqd
  obtain ⟨Lw, Rw, htw, hLw⟩ := trees w hwi hwd
  have hmove := (rotP_law hk α).quasiMeasurePreserving
  have W0 := worldStep hk hF (range w) (countable_range w)
  have W1 := worldStep hk hF (range q) (countable_range q)
  have main : ∀ᵐ h ∂plaw (sd k),
      planeContour k ((reduceField (period k) h).inChart ⊤ (fun w => cis (-α) * w) (fun _ => α * period k / (2 * π))) =
        MoT.Sfc.rotate α (planeContour k (reduceField (period k) h)) := by
    filter_upwards [key.2 (plaw (sd k)) q id L R ht, hmove.ae (key.2 (plaw (sd k)) w id Lw Rw htw), W1, hmove.ae W0,
      hL, hmove.ae hLw,
      (ae_ball_iff (countable_range q)).2 fun u _ => ln_rot hk hF (π / 2) α u,
      (ae_ball_iff (countable_range q)).2 fun u _ => ln_rot hk hF (-π / 2) α u] with h R0 R1 W' W jq jw e1 e2
    have hz : reduceField (period k) (rotP k α h) =
        (reduceField (period k) h).inChart ⊤ (fun w => cis (-α) * w) (fun _ => α * period k / (2 * π)) := by
      have h1 := reduce_rotP (α := α) hk h
      unfold fld at h1
      rw [hper] at h1
      exact h1
    rw [id_eq] at R0 R1
    rw [hz] at R1
    set c := planeContour k (reduceField (period k) h) with hc
    set c' := planeContour k ((reduceField (period k) h).inChart ⊤ (fun w => cis (-α) * w) (fun _ => α * period k / (2 * π))) with hc'
    set cc := MoT.Sfc.rotate α c with hcc
    have horder : leftOrder k w (Lw (rotP k α h)) = leftOrder k q (L h) := by
      choose J hJ using jq
      choose J' hJ' using jw
      rw [leftOrder_eq shiftStep W hwi Subset.rfl hJ', leftOrder_eq shiftStep W' hqi Subset.rfl hJ]
      funext i j
      exact propext (lt_rot W W' (α := α) (fun u hu => by
        obtain ⟨m, rfl⟩ := hu
        exact mem_range_self m) (mem_range_self i) (mem_range_self j)
        (fun t => (e1 _ (mem_range_self j) t).symm) (fun t => (e2 _ (mem_range_self j) t).symm)).symm
    obtain ⟨⟨-, -, hcarea⟩, hcen, hu, hmark, -⟩ := R0
    obtain ⟨-, hzero', hu', hmark', -⟩ := R1
    have h0 : c.η 0 = 0 := by
      have h1 := hmark i₀
      rw [hi₀] at h1
      have h2 : (0 : ℝ) ∈ c.η ⁻¹' {0} := by
        rw [h1]
        have h3 : c.through 0 = 0 := hcen
        exact h3.symm
      exact h2
    have hcc_eta : ∀ t, cc.η t = cis α * c.η t := fun t => rfl
    have hccarea : cc.areaTime := by
      have hn : ‖cis (-α)‖ = 1 := ArcNonconstancy.norm_cis _
      have h1 := areaTime_moved (a := cis (-α)) (z₀ := 0) (t₀ := 0) (l := 1) hcarea (rot_ne _) (by rw [hn, one_pow]) h0
      have h2 : (MoT.Sfc.retime (MoT.Sfc.dilate (cis (-α))⁻¹ (MoT.Sfc.reroot c 0)) fun t => 1 * t) = cc := by
        refine congrArg Contour.mk (funext fun t => ?_)
        show (cis (-α))⁻¹ * (c.η (0 + 1 * t) - c.η 0) = cis α * c.η t
        rw [zero_add, one_mul, h0, sub_zero, IGBlueprint.Lib.N28_4.PolarPieces.rot_of_neg, inv_inv]
      rwa [h2] at h1
    have hccord : cc.ordered w (leftOrder k w (Lw (rotP k α h))) := by
      obtain ⟨hcont, T, hTd, hTi, hTr, hTv⟩ := hu.1
      refine ⟨continuous_const.mul hcont, T, hTd, hTi, fun i j => ?_, fun i => ?_⟩
      · rw [horder, hTr]
      · rw [hcc_eta, hTv]
    obtain ⟨s, hs⟩ := (hu'.2.2 cc hccord).2 hccarea
    have hs0 : s = 0 := by
      have h1 := hmark' i₀
      rw [hw0] at h1
      have h2 : s ∈ c'.η ⁻¹' {0} := by
        have h3 := hs 0
        rw [zero_add, hcc_eta, h0, mul_zero] at h3
        exact h3.symm
      rw [h1] at h2
      have h4 : c'.through 0 = 0 := hzero'
      exact h2.trans h4
    have : c'.η = cc.η := funext fun t => by rw [hs t, hs0, add_zero]
    calc c' = ⟨c'.η⟩ := rfl
      _ = ⟨cc.η⟩ := by rw [this]
      _ = cc := rfl
  have hlaw : plaw (sd k) = (wpField (sd k).r).map ModField.rep := N28_3.plane_background_law (good hk)
  rw [hlaw] at main
  have h2 := ae_of_ae_map (N21_2.measurable_rep hr).aemeasurable main
  have h3 : ∀ H : WPField (sd k).r, reduceField (sd k).r H.rep = H := fun H => N21_2.reduce_rep hr H
  rw [hper] at h2 h3
  filter_upwards [h2] with H hH
  rwa [h3 H] at hH

open scoped Classical in
theorem measurable_rotate (θ : ℝ) : Measurable (MoT.Sfc.rotate θ) := by
  have hm : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  have h : ∀ c : Contour, decide (Continuous (MoT.Sfc.rotate θ c).η) = decide (Continuous c.η) := fun c => by
    refine decide_eq_decide.2 ⟨fun h => ?_, fun h => continuous_const.mul h⟩
    have h1 : Continuous fun t => (cis θ)⁻¹ * (cis θ * c.η t) := continuous_const.mul h
    simpa only [inv_mul_cancel_left₀ (rot_ne θ)] using h1
  refine measurable_comap_iff.2 ?_
  have e : (fun c : Contour => (c.η, decide (Continuous c.η))) ∘ MoT.Sfc.rotate θ =
      fun c => (fun t => cis θ * c.η t, decide (Continuous c.η)) := funext fun c => Prod.ext rfl (h c)
  rw [e]
  exact (measurable_pi_iff.2 fun t => ((measurable_pi_apply t).comp hm.fst).const_mul _).prodMk hm.snd

/-- **The law of the contour is invariant under rotations.** -/
theorem n23_4_rotate_law {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (θ : ℝ) :
    (MoT.Sfc.curveLaw γ).map (MoT.Sfc.rotate θ) = MoT.Sfc.curveLaw γ := by
  have hk : flowing (γ ^ 2) := MoT.Sfc.flowing_sq hγ
  have hper : (sd (γ ^ 2)).r = period (γ ^ 2) := N29_11Fin.sd_r hk
  have hr : 0 < period (γ ^ 2) := hper ▸ N21_2.seed_r_pos (good hk)
  have h1 := N24_4.scale_preserving (rot_ne (-θ)) (θ * period (γ ^ 2) / (2 * π)) hr
  have hm : Measurable (planeContour (γ ^ 2)) := (IGBlueprint.n32_2 _ hk).1.1
  have hrot : Measurable (MoT.Sfc.rotate θ) := measurable_rotate θ
  show ((wpField (period (γ ^ 2))).map (planeContour (γ ^ 2))).map (MoT.Sfc.rotate θ) =
    (wpField (period (γ ^ 2))).map (planeContour (γ ^ 2))
  rw [Measure.map_map hrot hm]
  have h2 : MoT.Sfc.rotate θ ∘ planeContour (γ ^ 2) =ᵐ[wpField (period (γ ^ 2))] planeContour (γ ^ 2) ∘
      fun H => H.inChart ⊤ (fun w => cis (-θ) * w) (fun _ => θ * period (γ ^ 2) / (2 * π)) :=
    (planeContour_rotate hγ θ).mono fun H hH => hH.symm
  rw [Measure.map_congr h2, ← Measure.map_map hm h1.measurable, h1.map_eq]

end MoT.N23.Turn
