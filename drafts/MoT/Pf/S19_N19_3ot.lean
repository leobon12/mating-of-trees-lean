import MoT.Pf.S19_N19_3o
import IGBlueprint.Lib.N11_1FinFinA

/-!
# 19.N19.3: the order of the blocks of a half is the order of their banks, at every quantum time

The statement at time `0` (`MoT.Pf.S19_N19_3o.n19_3_order_zero`) concerns only the curve, not the field, and it does not
depend on the clock. So it holds for almost every curve in area time, and therefore for the curve re-rooted at a fixed
quantum time `t` and put back into area time (`hrr`). The walks and the outward curves at time `t` of the quantum curve are
the translates of those of this curve at time `0`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint MoT MoT.Sfc
open scoped unitInterval

namespace MoT.Pf.S19_N19_3ot

open MoT.Pf.S19_N19_3o

/-! ### A curve and its image under an injective continuous map -/

/-- A constant stretch adds nothing to the variation. -/
theorem tv_flat (p : RawCurve) {a b : unitInterval} (hab : a ≤ b) (h : ∀ x, a ≤ x → x ≤ b → p x = p a)
    {δ : ℝ} (hδ : 0 < δ) : Curve.truncatedVariation p b δ ≤ Curve.truncatedVariation p a δ := by
  refine csSup_le (IGBlueprint.Lib.N4_3Rep.tvSet_nonempty p b δ) ?_
  rintro r ⟨n, u, hu, h0, hn, rfl⟩
  refine le_csSup (IGBlueprint.Lib.N4_3Rep.tvSet_bdd p a hδ) ?_
  have hv : ∀ i ≤ n, p (min (u i) a) = p (u i) := fun i hi => by
    rcases le_total (u i) a with h1 | h1
    · rw [min_eq_left h1]
    · rw [min_eq_right h1, h (u i) h1 (hn ▸ hu hi)]
  refine ⟨n, fun i => min (u i) a, fun i j hij => min_le_min_right _ (hu hij), ?_, ?_, ?_⟩
  · show min (u 0) a = 0
    rw [h0]; exact min_eq_left (show (0 : unitInterval) ≤ a from a.2.1)
  · show min (u n) a = a
    rw [hn]; exact min_eq_right hab
  · refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    simp only [hv i hi'.le, hv (i + 1) hi']

/-- The run of the image is the image of the run, after an increasing change of parameter. -/
theorem run_map_iso (c : Curve) {T : Sph → Sph} (hT : Continuous T) (hTi : Function.Injective T) :
    ∃ e : unitInterval ≃o unitInterval, ∀ u : unitInterval, (c.map T).run (e u) = T (c.run u) := by
  have hF : ContinuousOn (T ∘ c.run) unitInterval := hT.comp_continuousOn (MoT.Pf.S19_N19_3o.continuous_run' c).continuousOn
  have hm : c.map T = Curve.ofFun (T ∘ c.run) := rfl
  have hrep := Classical.epsilon_spec (IGBlueprint.Lib.N4_3Rep.hasRep c)
  have hrun : ∀ u : unitInterval, c.run u = c.rep u := fun u => IGBlueprint.Lib.N17_2Chart.run_coe c u
  set L := Curve.clock c.rep 1 with hL
  have hsp : ∀ t : unitInterval, Curve.clock c.rep t = (t : ℝ) * L := hrep.2
  set q : RawCurve := IGBlueprint.Lib.N5_2.rawOf (T ∘ c.run) with hq
  have hqv : ∀ v : unitInterval, q v = T (c.run v) := fun v => IGBlueprint.Lib.N1_2.ofFun_spec hF v
  rcases (IGBlueprint.Lib.N4_3Rep.clock_nonneg c.rep 1).eq_or_lt with h0 | hpos
  · have hconst : ∀ u : unitInterval, c.rep u = c.rep 0 := fun u => by
      refine (IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq _ (show (0 : unitInterval) ≤ u from u.2.1) ?_).symm
      rw [hsp, hsp, show L = 0 from h0.symm, mul_zero, mul_zero]
    have hc : ∀ u : unitInterval, c.run u = c.run 0 := fun u => by
      rw [hrun u, hconst u]; exact (hrun 0).symm
    refine ⟨OrderIso.refl _, fun u => ?_⟩
    have h1 : (c.map T).run (u : ℝ) ∈ (c.map T).trace := ⟨u, u.2, rfl⟩
    rw [hm, IGBlueprint.Lib.N5_2.trace_ofFun hF] at h1
    obtain ⟨v, hv, hve⟩ := h1
    show (c.map T).run (u : ℝ) = T (c.run u)
    rw [hm, ← hve, Function.comp_apply, hc u]
    exact congrArg T (hc ⟨v, hv⟩)
  · have hqpos : 0 < Curve.clock q 1 := by
      refine lt_of_le_of_ne (IGBlueprint.Lib.N4_3Rep.clock_nonneg _ _) fun h => ?_
      have h1 : q 0 = q 1 :=
        IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq q (show (0 : unitInterval) ≤ 1 from zero_le_one)
          (by rw [IGBlueprint.Lib.N4_3Rep.clock_zero]; exact h)
      have hcq : ∀ u : unitInterval, q u = q 0 := fun u => by
        refine (IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq q (show (0 : unitInterval) ≤ u from u.2.1) ?_).symm
        rw [IGBlueprint.Lib.N4_3Rep.clock_zero]
        refine le_antisymm (IGBlueprint.Lib.N4_3Rep.clock_nonneg _ _) ?_
        rw [h]
        exact IGBlueprint.Lib.N4_3Rep.clock_mono _ (show u ≤ (1 : unitInterval) from u.2.2)
      have hcr : ∀ u : unitInterval, c.rep u = c.rep 0 := fun u => by
        have := (hqv u).symm.trans ((hcq u).trans (hqv 0))
        rw [← hrun u, ← hrun 0]; exact hTi this
      have h2 := IGBlueprint.Lib.N1_1.clock_const hcr 1
      exact hpos.ne' h2
    have hmono : StrictMono (IGBlueprint.Lib.N4_3Rep.Phi q) := by
      intro a b hab
      refine lt_of_le_of_ne (IGBlueprint.Lib.N4_3Rep.Phi_mono q hab.le) fun he => ?_
      have hflat : ∀ x : unitInterval, a ≤ x → x ≤ b → c.rep x = c.rep a := fun x hax hxb => by
        have h1 : IGBlueprint.Lib.N4_3Rep.Phi q a = IGBlueprint.Lib.N4_3Rep.Phi q x :=
          le_antisymm (IGBlueprint.Lib.N4_3Rep.Phi_mono q hax)
            (he ▸ IGBlueprint.Lib.N4_3Rep.Phi_mono q hxb)
        have h2 := IGBlueprint.Lib.N4_3Rep.eq_of_Phi_eq q hqpos h1
        rw [hqv, hqv] at h2
        rw [← hrun x, ← hrun a]; exact (hTi h2).symm
      have h3 : Curve.clock c.rep b = Curve.clock c.rep a := by
        rw [IGBlueprint.Lib.N4_3Rep.clock_eq, IGBlueprint.Lib.N4_3Rep.clock_eq]
        refine tsum_congr fun n => ?_
        have htv : IGBlueprint.Lib.N4_3Rep.tv c.rep b n = IGBlueprint.Lib.N4_3Rep.tv c.rep a n :=
          le_antisymm (tv_flat c.rep hab.le hflat (IGBlueprint.Lib.N4_3Rep.dn_pos n))
            (IGBlueprint.Lib.N4_3Rep.tv_mono c.rep hab.le (IGBlueprint.Lib.N4_3Rep.dn_pos n))
        unfold IGBlueprint.Lib.N4_3Rep.term
        rw [htv]
      rw [hsp, hsp] at h3
      exact (mul_lt_mul_of_pos_right (show (a : ℝ) < b from hab) hpos).ne' h3
    refine ⟨hmono.orderIsoOfSurjective _ (IGBlueprint.Lib.N4_3Rep.Phi_surj q hqpos), fun u => ?_⟩
    rw [hm]
    exact IGBlueprint.Lib.N5_2.run_Phi hF hqpos u

/-! ### The change of parameter on the line -/

def ext (e : unitInterval ≃o unitInterval) (x : ℝ) : ℝ := (e (projIcc 0 1 zero_le_one x) : ℝ)

theorem ext_coe (e : unitInterval ≃o unitInterval) (u : unitInterval) : ext e u = (e u : ℝ) := by
  simp [ext, projIcc_val]

theorem ext_mono (e : unitInterval ≃o unitInterval) : Monotone (ext e) := fun _ _ h =>
  e.monotone (monotone_projIcc zero_le_one h)

theorem ext_continuous (e : unitInterval ≃o unitInterval) : Continuous (ext e) :=
  continuous_subtype_val.comp (e.continuous.comp continuous_projIcc)

theorem ext_strict (e : unitInterval ≃o unitInterval) : StrictMonoOn (ext e) unitInterval := fun a ha b hb h => by
  rw [ext_coe e ⟨a, ha⟩, ext_coe e ⟨b, hb⟩]
  exact e.strictMono (show (⟨a, ha⟩ : unitInterval) < ⟨b, hb⟩ from h)

theorem ext_zero (e : unitInterval ≃o unitInterval) : ext e 0 = 0 := by
  rw [show (0 : ℝ) = ((0 : unitInterval) : ℝ) from rfl, ext_coe, show e 0 = 0 from map_bot e]

theorem ext_one (e : unitInterval ≃o unitInterval) : ext e 1 = 1 := by
  rw [show (1 : ℝ) = ((1 : unitInterval) : ℝ) from rfl, ext_coe, show e 1 = 1 from map_top e]

theorem ext_mem (e : unitInterval ≃o unitInterval) (x : ℝ) : ext e x ∈ unitInterval := (e _).2

theorem ext_symm (e : unitInterval ≃o unitInterval) {x : ℝ} (hx : x ∈ unitInterval) : ext e (ext e.symm x) = x := by
  rw [ext_coe e.symm ⟨x, hx⟩, ext_coe, e.apply_symm_apply]

/-- First visits after the change of parameter. -/
theorem firstIn_map (c : Curve) {T : Sph → Sph} (hTi : Function.Injective T) (e : unitInterval ≃o unitInterval)
    (he : ∀ u : unitInterval, (c.map T).run (e u) = T (c.run u)) (U : Region) :
    (c.map T).firstIn (T '' U) = ext e (c.firstIn U) := by
  have himg : (c.map T).inRegion (T '' U) = ext e '' c.inRegion U := by
    refine Subset.antisymm (fun t ht => ?_) ?_
    · obtain ⟨u, hu⟩ := e.surjective ⟨t, ht.1⟩
      have h1 : (c.map T).run t = T (c.run u) := by rw [← he u, hu]
      refine ⟨u, ⟨u.2, hTi.mem_set_image.1 (h1 ▸ ht.2)⟩, ?_⟩
      rw [ext_coe, hu]
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨ext_mem e x, ?_⟩
      rw [ext_coe e ⟨x, hx.1⟩, he ⟨x, hx.1⟩]
      exact mem_image_of_mem T hx.2
  unfold Curve.firstIn
  rw [himg]
  rcases (c.inRegion U).eq_empty_or_nonempty with h | h
  · rw [h, image_empty, Real.sInf_empty, ext_zero]
  · exact ((ext_mono e).map_csInf_of_continuousAt (ext_continuous e).continuousAt h
      ⟨0, fun x hx => hx.1.1⟩).symm

theorem firstIn_mem (c : Curve) (U : Region) : c.firstIn U ∈ unitInterval := by
  unfold Curve.firstIn
  rcases (c.inRegion U).eq_empty_or_nonempty with h | h
  · rw [h, Real.sInf_empty]; exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨x, hx⟩ := h
    exact ⟨le_csInf ⟨x, hx⟩ fun y hy => hy.1.1,
      (csInf_le ⟨0, fun y (hy : y ∈ c.inRegion U) => hy.1.1⟩ hx).trans hx.1.2⟩

/-! ### Translation -/

theorem translate_neg (a : ℂ) (x : Sph) : IGBlueprint.translate (-a) (IGBlueprint.translate a x) = x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (add_neg_cancel_right z a)

theorem translate_pos (a : ℂ) (x : Sph) : IGBlueprint.translate a (IGBlueprint.translate (-a) x) = x := by
  have := translate_neg (-a) x
  rwa [neg_neg] at this

theorem translate_inj (a : ℂ) : Function.Injective (IGBlueprint.translate a) :=
  Function.LeftInverse.injective (translate_neg a)

theorem translate_zero_id : IGBlueprint.translate 0 = id := by
  funext x
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg pt (add_zero z)

def sphH (a : ℂ) : Sph ≃ₜ Sph := (Homeomorph.addRight a).onePointCongr

theorem sphH_coe (a : ℂ) : ⇑(sphH a) = IGBlueprint.translate a := rfl

theorem translate_planeRegion (a : ℂ) : IGBlueprint.translate a '' planeRegion = planeRegion := by
  unfold planeRegion
  rw [image_image]
  have : (fun z => IGBlueprint.translate a (pt z)) = pt ∘ (Homeomorph.addRight a) := rfl
  rw [this, image_comp, image_univ, (Homeomorph.addRight a).surjective.range_eq]

theorem translate_window (a : ℂ) (X : Set ℂ) :
    onSphere (win ((· + a) '' X)) = IGBlueprint.translate a '' onSphere (win X) := by
  show pt '' interior ((Homeomorph.addRight a) '' X) = IGBlueprint.translate a '' (pt '' interior X)
  rw [← (Homeomorph.addRight a).image_interior, image_image, image_image]
  rfl

theorem isComp_translate (a : ℂ) {K U : Set Sph} (h : IsComp K U) :
    IsComp (IGBlueprint.translate a '' K) (IGBlueprint.translate a '' U) := by
  obtain ⟨z, hz, rfl⟩ := h
  refine ⟨IGBlueprint.translate a z, mem_image_of_mem _ hz, ?_⟩
  exact (sphH a).image_connectedComponentIn hz

/-- A chart moved by a translation. -/
theorem chordChart_translate (a : ℂ) {F : SphereMap} {U : Region} {x y : Sph} (h : ChordChart F U x y) :
    ChordChart (IGBlueprint.translate a ∘ F) (IGBlueprint.translate a '' U) (IGBlueprint.translate a x) (IGBlueprint.translate a y) := by
  obtain ⟨⟨⟨hH, hU, hb, hc, hd⟩, hcl⟩, h0, h1⟩ := h
  have hT : Continuous (IGBlueprint.translate a) := (sphH a).continuous
  refine ⟨⟨⟨hH, ⟨(sphH a).isOpenMap _ hU.1, hU.2.image _ hT.continuousOn⟩,
    ((translate_inj a).injOn.bijOn_image).comp hb, hT.comp_continuousOn hc, ?_⟩,
    hT.comp_continuousOn hcl⟩, congrArg _ h0, congrArg _ h1⟩
  intro z hz hne
  have hne' : F (pt z) ≠ pole := fun hp => hne (by show IGBlueprint.translate a (F (pt z)) = pole; rw [hp]; rfl)
  have hca : ContinuousAt (fun w => F (pt w)) z :=
    (hc.continuousAt (hH.1.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt
  have hev : ∀ᶠ w in 𝓝 z, localCoord (IGBlueprint.translate a ∘ F) w = localCoord F w + a := by
    filter_upwards [hca.eventually_ne hne'] with w hw
    obtain ⟨v, hv⟩ := OnePoint.ne_infty_iff_exists.1 hw
    show value (IGBlueprint.translate a (F (pt w))) = value (F (pt w)) + a
    rw [← hv]
    rfl
  exact ((hd z hz hne').add_const a).congr_of_eventuallyEq hev

/-- A piece of the sector between the translated walls is the IGBlueprint.translate of a piece between the walls. -/
theorem piece_translate (a : ℂ) (A : Side → Curve) (E : Side → unitInterval ≃o unitInterval)
    (hE : ∀ s (u : unitInterval), ((A s).map (IGBlueprint.translate a)).run (E s u) = IGBlueprint.translate a ((A s).run u)) (p : Piece)
    (hp : IsPiece planeRegion (fun s => (A s).map (IGBlueprint.translate a)) p) :
    ∃ q : Piece, IsPiece planeRegion A q ∧ p.U = IGBlueprint.translate a '' q.U ∧
      ∀ s, q.a s ∈ unitInterval ∧ p.a s = ext (E s) (q.a s) := by
  set T := IGBlueprint.translate a with hT
  set S := IGBlueprint.translate (-a) with hS
  have hST : ∀ x, S (T x) = x := translate_neg a
  have hTS : ∀ x, T (S x) = x := translate_pos a
  have himg : ∀ X : Set Sph, T '' (S '' X) = X := fun X => by
    rw [image_image]; simp [hTS]
  have himg' : ∀ X : Set Sph, S '' (T '' X) = X := fun X => by
    rw [image_image]; simp [hST]
  have hrun : ∀ s (w : ℝ), w ∈ unitInterval → (A s).run (ext (E s).symm w) = S (((A s).map T).run w) := by
    intro s w hw
    have h1 := hE s ((E s).symm ⟨w, hw⟩)
    rw [(E s).apply_symm_apply] at h1
    rw [ext_coe (E s).symm ⟨w, hw⟩]
    exact ((congrArg S h1).trans (hST _)).symm
  have htrace : ∀ s, ((A s).map T).trace = T '' (A s).trace := by
    intro s
    unfold Curve.trace
    rw [image_image]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨u, hu⟩ := (E s).surjective ⟨w, hw⟩
      refine ⟨u, u.2, ?_⟩
      show T ((A s).run u) = _
      rw [← hE s u, hu]
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨E s ⟨u, hu⟩, (E s ⟨u, hu⟩).2, hE s ⟨u, hu⟩⟩
  obtain ⟨hcomp, hsides⟩ := hp
  refine ⟨⟨S '' p.U, S ∘ p.F, fun s => ext (E s).symm (p.a s), fun s => ext (E s).symm (p.b s),
    fun s x => ext (E s).symm (p.u s x)⟩, ⟨?_, fun s => ?_⟩, (himg _).symm, fun s => ?_⟩
  · have h1 := isComp_translate (-a) hcomp
    rw [← hS] at h1
    have h2 : S '' (planeRegion \ (((A .left).map T).trace ∪ ((A .right).map T).trace)) =
        planeRegion \ ((A .left).trace ∪ (A .right).trace) := by
      rw [htrace, htrace, ← image_union]
      conv_lhs => arg 2; arg 1; rw [← translate_planeRegion a, ← hT]
      rw [← image_sdiff (translate_inj a), himg']
    exact h2 ▸ h1
  · obtain ⟨hch, hra, hab, hb1, huc, hus, hui, huF⟩ := hsides s
    have haI : p.a s ∈ unitInterval := ⟨hra, hab.le.trans hb1⟩
    have hbI : p.b s ∈ unitInterval := ⟨hra.trans hab.le, hb1⟩
    have huI : ∀ x ∈ Ioi (0 : ℝ), p.u s x ∈ Ioo (p.a s) (p.b s) := fun x hx => hui ▸ mem_image_of_mem _ hx
    have huI' : ∀ x ∈ Ioi (0 : ℝ), p.u s x ∈ unitInterval := fun x hx =>
      ⟨hra.trans (huI x hx).1.le, (huI x hx).2.le.trans hb1⟩
    refine ⟨?_, (ext_mem _ _).1, ext_strict _ haI hbI hab, (ext_mem _ _).2,
      (ext_continuous _).comp_continuousOn huc,
      fun x hx y hy hxy => ext_strict _ (huI' x hx) (huI' y hy) (hus hx hy hxy), ?_, fun x hx => ?_⟩
    · have h1 := chordChart_translate (-a) hch
      rw [← hS] at h1
      show ChordChart (S ∘ p.F) (S '' p.U) ((A s).run (ext (E s).symm (p.a s))) ((A s).run (ext (E s).symm (p.b s)))
      rw [hrun s _ haI, hrun s _ hbI]
      exact h1
    · show (fun x => ext (E s).symm (p.u s x)) '' Ioi 0 = Ioo (ext (E s).symm (p.a s)) (ext (E s).symm (p.b s))
      rw [← image_image (ext (E s).symm) (p.u s), hui]
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨w, hw, rfl⟩
        have hwI : w ∈ unitInterval := ⟨hra.trans hw.1.le, hw.2.le.trans hb1⟩
        exact ⟨ext_strict _ haI hwI hw.1, ext_strict _ hwI hbI hw.2⟩
      · intro y hy
        have hyI : y ∈ unitInterval := ⟨(ext_mem _ _).1.trans hy.1.le, hy.2.le.trans (ext_mem _ _).2⟩
        have hback : ext (E s).symm (ext (E s) y) = y := by
          have := ext_symm (E s).symm hyI
          rwa [OrderIso.symm_symm] at this
        refine ⟨ext (E s) y, ⟨?_, ?_⟩, hback⟩
        · have := ext_strict (E s) (ext_mem _ _) hyI hy.1
          rwa [ext_symm _ haI] at this
        · have := ext_strict (E s) hyI (ext_mem _ _) hy.2
          rwa [ext_symm _ hbI] at this
    · show S (p.F (realPt (s.sign * x))) = (A s).run (ext (E s).symm (p.u s x))
      rw [hrun s _ (huI' x hx), huF x hx]
  · exact ⟨(ext_mem _ _), (ext_symm (E s) ⟨(hsides s).2.1, (hsides s).2.2.1.le.trans (hsides s).2.2.2.1⟩).symm⟩

/-! ### The order statement for one curve at one time -/

/-- The conclusion of the statement, for the curve `η` at the time `t`. -/
def Ordered (γ : ℝ) (η : Contour) (t : ℝ) : Prop :=
  ∀ (e : Side) (p p' : Piece),
    IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p →
    IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p' →
    IsComp (onSphere (win (halfImage η t e))) p.U → IsComp (onSphere (win (halfImage η t e))) p'.U →
    p.U ≠ p'.U →
    (p.a .left < p'.a .left ↔ (outward η t e).firstIn p.U < (outward η t e).firstIn p'.U)

/-- At time `0` the statement does not depend on the clock. -/
theorem ordered_clock (γ : ℝ) {c η : Contour} (hc : c.areaTime) (hpr : η.proper) (τ : ℝ ≃o ℝ) (h0 : τ 0 = 0)
    (hcη : c = retime η τ) (h : Ordered γ η 0) : Ordered γ c 0 := by
  have hη : η = retime c τ.symm := by
    rw [hcη]; cases η; simp [retime, Function.comp_def]
  have h0' : τ.symm 0 = 0 := by rw [OrderIso.symm_apply_eq, h0]
  have hw : ∀ i, walk (γ ^ 2) η 0 i = walk (γ ^ 2) c 0 i := fun i => by
    rw [hη, MoT.Sfc.walk_retime _ hc, h0']
  have himg : ∀ A : Set ℝ, c.η '' A = η.η '' (τ '' A) := fun A => by
    rw [hcη, image_image]; rfl
  have hhalf : ∀ e, halfImage c 0 e = halfImage η 0 e := fun e => by
    cases e
    · show c.η '' Iic 0 = η.η '' Iic 0
      rw [himg, OrderIso.image_Iic, h0]
    · show c.η '' Ici 0 = η.η '' Ici 0
      rw [himg, OrderIso.image_Ici, h0]
  have hout : ∀ e, outward c 0 e = outward η 0 e := fun e => by
    rw [hcη]; exact outward_retime hpr h0 e
  intro e p p' h1 h2 h3 h4 h5
  simp only [← hw] at h1 h2
  rw [hhalf] at h3 h4
  rw [hout]
  exact h e p p' h1 h2 h3 h4 h5

/-- The statement at time `t` for `η` from the statement at time `0` for the re-rooted curve in area time. -/
theorem ordered_reroot (γ : ℝ) {η d : Contour} {t : ℝ} (hd : d.atArea) (h0 : d.η 0 = 0)
    (hcl : clocked volume (reroot η t) = d) (τ : ℝ ≃o ℝ) (hτ : τ 0 = 0) (hr : reroot η t = retime d τ)
    (h : Ordered γ d 0) : Ordered γ η t := by
  set a := η.η t with ha
  have hroot : reroot d 0 = d := by
    unfold reroot
    simp [h0]
  have hw : ∀ i, walk (γ ^ 2) η t i = (walk (γ ^ 2) d 0 i).map (IGBlueprint.translate a) := by
    intro i
    have h1 : walk (γ ^ 2) d 0 i = i.select (rootWalks (γ ^ 2) d).1 (rootWalks (γ ^ 2) d).2 := by
      unfold walk
      rw [hroot, clocked_self (μ := volume) hd.2.2, h0, translate_zero_id]
      exact IGBlueprint.Lib.N42_1Fin.ofFun_run _
    rw [h1]
    unfold walk
    rw [hcl]
  have hηd : ∀ s, η.η (t + s) = d.η (τ s) + a := fun s => by
    have h1 : (reroot η t).η s = (retime d τ).η s := by rw [hr]
    change η.η (t + s) - η.η t = d.η (τ s) at h1
    rw [ha, ← h1, sub_add_cancel]
  have hhalf : ∀ e, halfImage η t e = (· + a) '' halfImage d 0 e := by
    have hsub : ∀ (A B : Set ℝ), (fun s => t + s) '' A = B → τ '' A = A → η.η '' B = (· + a) '' (d.η '' A) := by
      intro A B hAB hτA
      conv_rhs => rw [← hτA]
      rw [← hAB, image_image, image_image, image_image]
      exact image_congr fun s _ => hηd s
    intro e
    cases e
    · refine hsub (Iic 0) (Iic t) ?_ (by rw [OrderIso.image_Iic, hτ])
      simp
    · refine hsub (Ici 0) (Ici t) ?_ (by rw [OrderIso.image_Ici, hτ])
      simp
  have hpr : (reroot η t).proper := by
    rw [hr]; exact MoT.Pf.S19_N19_3.proper_retime hd.1 τ
  have hout : ∀ e, outward η t e = (outward d 0 e).map (IGBlueprint.translate a) := by
    intro e
    have h1 : outward d 0 e = outward (reroot η t) 0 e := by
      rw [hr, outward_retime hd.1 hτ]
    set G : ℝ → Sph := fun u => if u < 1 then pt ((reroot η t).η (0 + e.sign * u / (1 - u))) else pole with hG
    have hGc : ContinuousOn G unitInterval := by
      obtain ⟨q, -, hq1, hq2⟩ := outward_raw hpr e
      rw [continuousOn_iff_continuous_domRestrict]
      refine q.continuous.congr fun u => ?_
      show q u = G u
      simp only [hG, zero_add]
      split
      · next hu => rw [mul_div_assoc]; exact hq1 u hu
      · next hu => exact hq2 u hu
    have h2 : outward η t e = Curve.ofFun (IGBlueprint.translate a ∘ G) := by
      unfold outward
      congr 1
      funext u
      simp only [hG, Function.comp]
      split
      · show pt (η.η (t + e.sign * u / (1 - u))) = pt (η.η (t + (0 + e.sign * u / (1 - u))) - η.η t + a)
        rw [zero_add, ha, sub_add_cancel]
      · rfl
    rw [h1, h2]
    exact (IGBlueprint.Lib.N11_1FinFin.map_path hGc (sphH a).continuous.continuousOn).symm
  intro e p p' h1 h2 h3 h4 h5
  set A : Side → Curve := fun s => walk (γ ^ 2) d 0 (e.select s.opp s) with hA
  have hAw : (fun s => walk (γ ^ 2) η t (e.select s.opp s)) = fun s => (A s).map (IGBlueprint.translate a) := by
    funext s; exact hw _
  rw [hAw] at h1 h2
  choose E hE using fun s => run_map_iso (A s) (sphH a).continuous (translate_inj a)
  obtain ⟨q, hq, hqU, hqa⟩ := piece_translate a A E hE p h1
  obtain ⟨q', hq', hqU', hqa'⟩ := piece_translate a A E hE p' h2
  have hback : ∀ (V : Region), IsComp (onSphere (win (halfImage η t e))) (IGBlueprint.translate a '' V) →
      IsComp (onSphere (win (halfImage d 0 e))) V := by
    intro V hV
    have := isComp_translate (-a) hV
    rw [hhalf, translate_window] at this
    simpa [image_image, translate_neg] using this
  have hmain := h e q q' hq hq' (hback _ (hqU ▸ h3)) (hback _ (hqU' ▸ h4))
    (fun hc => h5 (by rw [hqU, hqU', hc]))
  obtain ⟨eo, heo⟩ := run_map_iso (outward d 0 e) (sphH a).continuous (translate_inj a)
  rw [sphH_coe] at heo
  rw [(hqa .left).2, (hqa' .left).2, hout, hqU, hqU', firstIn_map _ (translate_inj a) eo heo,
    firstIn_map _ (translate_inj a) eo heo,
    (ext_strict (E .left)).lt_iff_lt (hqa .left).1 (hqa' .left).1,
    (ext_strict eo).lt_iff_lt (firstIn_mem _ _) (firstIn_mem _ _)]
  exact hmain

/-! ### The statement -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- From time `0` for every coupled system to time `t`. The hypothesis `hrr` is: what holds for almost every area-time
curve holds for the curve re-rooted at the quantum time `t` and put back into area time. -/
theorem n19_3_order_of_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (hrr : ∀ (p : Contour → Prop), (∀ᵐ c ∂curveLaw γ, p c) →
      ∀ᵐ x ∂P, p (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)))
    (hclock : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        η.proper ∧ ∃ τ : ℝ ≃o ℝ, τ 0 = 0 ∧ ξ x = retime η τ)
    (hzero : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, Ordered γ (quantumCurve γ (h x) (ξ x)) 0) :
    ∀ᵐ x ∂P, Ordered γ (quantumCurve γ (h x) (ξ x)) t := by
  have := hC.prob
  have hPh : IsProbabilityMeasure (P.map h) := ⟨by rw [Measure.map_apply_of_aemeasurable hC.field.1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hPξ : IsProbabilityMeasure (P.map ξ) := ⟨by rw [Measure.map_apply_of_aemeasurable hC.curve.1 MeasurableSet.univ, preimage_univ, measure_univ]⟩
  set P₀ : Measure (PlaneField × Contour) := (P.map h).prod (P.map ξ) with hP₀
  have hC₀ : Coupled γ P₀ Prod.fst Prod.snd := by
    refine ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨measurable_snd.aemeasurable, ?_⟩, ?_⟩
    · rw [hP₀, Measure.map_fst_prod, measure_univ, one_smul]
      exact hC.field.2
    · rw [hP₀, Measure.map_snd_prod, measure_univ, one_smul]
      exact hC.curve.2
    · exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id
  have hcurve : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ Ordered γ c 0 := by
    have h1 : ∀ᵐ x ∂P₀, x.2.atArea :=
      ae_of_ae_map (p := Contour.atArea) hC₀.curve.1
        (hC₀.curve.2.symm ▸ (MoT.Sfc.curveLaw_good hγ).mono fun _ h => h.1)
    have h2 : ∀ᵐ x ∂P₀, Ordered γ x.2 0 := by
      filter_upwards [h1, hclock _ P₀ _ _ hC₀, hzero _ P₀ _ _ hC₀] with x hx hcl hz
      obtain ⟨hpr, τ, h0, hτ⟩ := hcl
      exact ordered_clock γ hx.2.2 hpr τ h0 hτ hz
    have h3 : ∀ᵐ c ∂(P.map ξ), Ordered γ c 0 := by
      rw [ae_iff] at h2 ⊢
      have : {x : PlaneField × Contour | ¬Ordered γ x.2 0} = univ ×ˢ {c | ¬Ordered γ c 0} := by
        ext x; simp
      rw [this, hP₀, Measure.prod_prod, measure_univ, one_mul] at h2
      exact h2
    rw [hC.curve.2] at h3
    exact ((MoT.Sfc.curveLaw_good hγ).mono fun _ h => h.1).and h3
  have hξ : ∀ᵐ x ∂P, (ξ x).atArea :=
    ae_of_ae_map (p := Contour.atArea) hC.curve.1
      (hC.curve.2.symm ▸ (MoT.Sfc.curveLaw_good hγ).mono fun _ h => h.1)
  filter_upwards [hrr _ hcurve, hξ, hclock _ P h ξ hC] with x hd hx hcl
  obtain ⟨hpr, d₀, h0, hd₀⟩ := hcl
  set η := quantumCurve γ (h x) (ξ x) with hη
  have hη' : η = retime (ξ x) d₀.symm := by
    rw [hd₀]; cases η; simp [retime, Function.comp_def]
  obtain ⟨τ, hτ, hr⟩ := reroot_retime (ξ x) d₀.symm t
  rw [← hη'] at hr
  set s := d₀.symm t
  have hclk : clocked volume (reroot η t) = reroot (ξ x) s :=
    clocked_unique (μ := volume) (MoT.Sfc.areaTime_reroot hx.2.2 s) τ hτ hr
  rw [hclk] at hd
  exact ordered_reroot γ hd.1 (by simp [reroot]) hclk τ hτ hr hd.2

/-- **The order of the blocks of a half is the order of their banks**, from the parts of Section 17 to 19 which the proof
uses and the fact `hrr` about re-rooting. -/
theorem n19_3_order (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (t : ℝ)
    (hrr : ∀ (p : Contour → Prop), (∀ᵐ c ∂curveLaw γ, p c) →
      ∀ᵐ x ∂P, p (clocked volume (reroot (quantumCurve γ (h x) (ξ x)) t)))
    (hfill : MoT.Pf.S19_N19_2.Fillings γ)
    (hclock : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
          ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (harea : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        planeArea γ (h x) = volume.map η.η ∧ MoT.ContourFacts η ∧
          planeArea γ (h x) {z | (η.η ⁻¹' {z}).Nontrivial} = 0 ∧ ∀ t, planeArea γ (h x) (MoT.Sfc.cut η t) = 0)
    (h171 : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      let η := fun x => quantumCurve γ (h x) (ξ x)
        let X := fun x => onSphere₁ γ (h x) (η x)
        let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) 0) (reroot (η x) 0)
        AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y)
    (h18 : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ), ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
        GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
          (markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s))
    (hwalk : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
          BlockChart (outward η 0 e) V f b → ∀ i : Side,
          let d := chartSide e i
          let B₀ := walk (γ ^ 2) η 0 i
          ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧
            (∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (d.sign * r))) ∧
            ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
              ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
                let B := walk (γ ^ 2) η (e.sign * s) i
                let m := B.merger B₀
                let X := axisEnd b u d
                BddAbove (axisSet b u d) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
                  ∃ α : Curve, α.start = z ∧ α.finish = realPt (d.sign * X) ∧
                    α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1)
    (hmarks : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
          IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
          IsComp (onSphere (win (halfImage η 0 e))) p.U → BlockChart (outward η 0 e) p.U f b →
          ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half))
    (hbanks : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ (e : Side) (V : Region) (f : SphereMap) (y z : Sph), IsComp (onSphere (win (halfImage η 0 e))) V →
          ChordChart f V y z → ∀ (d : Side) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
            ∃ r ∈ Ioo r₁ r₂, (∀ w ∈ closure half, f w = f (realPt (d.sign * r)) → w = realPt (d.sign * r)) ∧
              f (realPt (d.sign * r)) ∉ closure (pt '' halfImage η 0 e \ closure V)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p p' : Piece),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => walk (γ ^ 2) η t (e.select s.opp s)) p' →
        IsComp (onSphere (win (halfImage η t e))) p.U → IsComp (onSphere (win (halfImage η t e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (outward η t e).firstIn p.U < (outward η t e).firstIn p'.U) := by
  refine n19_3_order_of_zero γ hγ P h ξ hC t hrr ?_ ?_
  · intro Ω _ P h ξ hC
    filter_upwards [hclock Ω P h ξ hC] with x hx
    obtain ⟨-, hpr, -, -, -, τ, -, h0, hτ⟩ := hx
    exact ⟨hpr, τ, h0, hτ⟩
  · intro Ω _ P h ξ hC
    exact n19_3_order_zero γ hγ P h ξ hC hfill (hclock Ω P h ξ hC) (harea Ω P h ξ hC) (h171 Ω P h ξ hC)
      (h18 Ω P h ξ hC) (hwalk Ω P h ξ hC) (hmarks Ω P h ξ hC) (hbanks Ω P h ξ hC)
end MoT.Pf.S19_N19_3ot
