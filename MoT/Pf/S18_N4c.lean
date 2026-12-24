import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.S36Jordan
import MoT.SrfGroup
import MoT.SfcLength

/-!
# 18.N18.4, third part: the length of a walk under a similarity of the plane

A similarity `z ↦ a z + v` applied to the field and undone on the curve keeps every clause of 18.N18.4. The time of a curve is
a canonical parameter, so it changes under the map by an increasing homeomorphism of `[0,1]`, and the length with it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S18_N4

open IGBlueprint IGBlueprint.Lib MoT.Sfc

local notation "I" => unitInterval

/-! ### The canonical time of a mapped curve -/

theorem exists_time (A : Curve) (hA : A.start ≠ A.finish) (Φ : Sph ≃ₜ Sph) :
    ∃ e : ℝ ≃o ℝ, e 0 = 0 ∧ e 1 = 1 ∧ ∀ t, (A.map Φ).run (e t) = Φ (A.run t) := by
  set p : RawCurve := ⟨fun u => Φ (A.rep u), Φ.continuous.comp A.rep.continuous⟩ with hp
  have hrun : ∀ u : I, A.run u = A.rep u := fun u => by
    unfold Curve.run
    rw [dite_eq_left u.2]
  have hmap : A.map Φ = Curve.ofRaw p := by
    unfold Curve.map Curve.ofFun
    congr 1
    have h : ∃ q : RawCurve, ∀ u, q u = (Φ ∘ A.run) u := ⟨p, fun u => by simp [hp, hrun]⟩
    refine ContinuousMap.ext fun u => ?_
    rw [Classical.epsilon_spec h u]
    simp [hp, hrun]
  have hne : A.rep 0 ≠ A.rep 1 := by
    have h0 := hrun 0
    have h1 := hrun 1
    rw [Icc.coe_zero] at h0
    rw [Icc.coe_one] at h1
    rw [← h0, ← h1]
    exact hA
  have hL : 0 < Curve.clock p 1 := by
    rcases (N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      have h01 := N4_3Rep.eq_of_clock_eq p (zero_le_one : (0 : I) ≤ 1)
        (by rw [N4_3Rep.clock_zero, ← h])
      exact hne (Φ.injective h01)
  set f : I → I := N4_3Rep.Phi p with hf
  have hinj : Function.Injective f := by
    intro a b hab
    wlog h : a ≤ b generalizing a b
    · exact (this hab.symm (le_of_not_ge h)).symm
    have hc : ∀ t : I, a ≤ t → t ≤ b → A.rep t = A.rep a := fun t h1 h2 =>
      Φ.injective (N1_1.const_of_Phi_eq hL h hab ⟨h1, h2⟩)
    rcases h.lt_or_eq with hlt | heq
    · obtain ⟨t, h1, h2, hne⟩ := N1_1.rep_ne_on_interval A (N1_1.Lc_pos_of_ne hA) hlt
      exact absurd (hc t h1 h2) hne
    · exact heq
  have hmono : StrictMono f := (N4_3Rep.Phi_mono p).strictMono_of_injective hinj
  have hsurj : Function.Surjective f := N4_3Rep.Phi_surj p hL
  have hf1 : f 1 = 1 := N4_3Rep.Phi_one p hL
  have hf0 : f 0 = 0 := by
    obtain ⟨a, ha⟩ := hsurj 0
    have h' := hmono.monotone (show (0 : I) ≤ a from a.2.1)
    rw [ha] at h'
    exact le_antisymm h' (f 0).2.1
  let g : ℝ → ℝ := fun t => if h : t ∈ I then (f ⟨t, h⟩ : ℝ) else t
  have hgI : ∀ t (h : t ∈ I), g t = f ⟨t, h⟩ := fun t h => dite_eq_left h
  have hgO : ∀ t, t ∉ I → g t = t := fun t h => dite_eq_right h
  have hg : StrictMono g := by
    intro s t hst
    by_cases hs : s ∈ I <;> by_cases ht : t ∈ I
    · rw [hgI s hs, hgI t ht]
      exact hmono (show (⟨s, hs⟩ : I) < ⟨t, ht⟩ from hst)
    · rw [hgI s hs, hgO t ht]
      have : 1 < t := by
        by_contra h
        exact ht ⟨hs.1.trans hst.le, not_lt.1 h⟩
      exact lt_of_le_of_lt (f _).2.2 this
    · rw [hgO s hs, hgI t ht]
      have : s < 0 := by
        by_contra h
        exact hs ⟨not_lt.1 h, hst.le.trans ht.2⟩
      exact lt_of_lt_of_le this (f _).2.1
    · rw [hgO s hs, hgO t ht]
      exact hst
  have hgs : Function.Surjective g := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨a, ha⟩ := hsurj ⟨y, hy⟩
      exact ⟨a, by rw [hgI a a.2, Subtype.coe_eta, ha]⟩
    · exact ⟨y, hgO y hy⟩
  have h0I : (0 : ℝ) ∈ I := unitInterval.zero_mem
  have h1I : (1 : ℝ) ∈ I := unitInterval.one_mem
  have hg0 : g 0 = 0 := by
    rw [hgI 0 h0I]
    exact congrArg Subtype.val hf0
  have hg1 : g 1 = 1 := by
    rw [hgI 1 h1I]
    exact congrArg Subtype.val hf1
  refine ⟨hg.orderIsoOfSurjective g hgs, hg0, hg1, fun t => ?_⟩
  show (A.map Φ).run (g t) = Φ (A.run t)
  have hin : ∀ u : I, (A.map Φ).run (f u) = Φ (A.run u) := fun u => by
    have : (A.map Φ).run (f u) = (A.map Φ).rep (f u) := by
      unfold Curve.run
      rw [dite_eq_left (f u).2]
    rw [this, hmap, hrun]
    exact N1_1.rep_ofRaw_Phi hL u
  by_cases ht : t ∈ I
  · rw [hgI t ht]
    exact hin ⟨t, ht⟩
  · rw [hgO t ht]
    have hout : ∀ B : Curve, B.run t = B.run (if t < 0 then 0 else 1) := by
      intro B
      have h01 : B.run (if t < 0 then 0 else 1) = B.rep (if t < 0 then 0 else 1) := by
        unfold Curve.run
        split_ifs <;> simp
      rw [h01]
      unfold Curve.run
      rw [dite_eq_right ht]
      split_ifs <;> rfl
    rw [hout, hout A]
    split_ifs
    · have := hin 0
      rwa [hf0] at this
    · have := hin 1
      rwa [hf1] at this

/-! ### Shore charts under a homeomorphism of the sphere -/

/-- A homeomorphism of the sphere which is `z ↦ a z + v` in the plane. -/
def aff (a v : ℂ) (ha : a ≠ 0) : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight v)).onePointCongr

theorem aff_pt (a v : ℂ) (ha : a ≠ 0) (z : ℂ) : aff a v ha (pt z) = pt (a * z + v) := rfl

theorem aff_pole (a v : ℂ) (ha : a ≠ 0) : aff a v ha pole = pole := rfl

theorem chart_move {A B : Curve} {Φ : Sph ≃ₜ Sph} {e : ℝ ≃o ℝ} (h0 : e 0 = 0) (h1 : e 1 = 1)
    (hrun : ∀ t, B.run (e t) = Φ (A.run t)) {a v : ℂ} (hΦ : ∀ z, Φ (pt z) = pt (a * z + v)) (hpole : Φ pole = pole)
    {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (h : ShoreChart A i F J u) :
    ShoreChart B i (Φ ∘ F) J (e ∘ u) := by
  obtain ⟨⟨U, hU, ⟨⟨hh, hUr, hbij, hcF, hd⟩, hcl⟩⟩, ho, hco, hcv, hmo, hm, hv⟩ := h
  have himI : e '' unitInterval = unitInterval := by
    show e '' Icc 0 1 = Icc 0 1
    rw [e.image_Icc, h0, h1]
  have htr : B.trace = Φ '' A.trace := by
    unfold Curve.trace
    conv_lhs => rw [← himI]
    rw [image_image, image_image]
    exact image_congr fun t _ => hrun t
  refine ⟨⟨Φ '' U, ?_, ⟨⟨hh, ⟨Φ.isOpenMap _ hUr.1, hUr.2.image _ Φ.continuous.continuousOn⟩, ?_, ?_, ?_⟩,
    Φ.continuous.comp_continuousOn hcl⟩⟩, ho, hco, e.continuous.comp_continuousOn hcv, ?_, ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hU
    refine ⟨Φ z, ?_, ?_⟩
    · rw [htr, ← image_compl_eq Φ.bijective]
      exact mem_image_of_mem _ hz
    · rw [htr, ← image_compl_eq Φ.bijective]
      exact Φ.image_connectedComponentIn hz
  · exact (Φ.injective.injOn.bijOn_image).comp hbij
  · exact Φ.continuous.comp_continuousOn hcF
  · intro z hz hne
    have hne' : F (pt z) ≠ pole := fun h => hne (by rw [Function.comp_apply, h, hpole])
    have hev : ∀ᶠ w in 𝓝 z, localCoord (Φ ∘ F) w = a * localCoord F w + v := by
      have hopen : IsOpen (pt ⁻¹' (half : Set Sph)) := hh.1.preimage OnePoint.continuous_coe
      have hcont : ContinuousAt (fun w => F (pt w)) z :=
        (hcF.continuousAt (hh.1.mem_nhds hz)).comp OnePoint.continuous_coe.continuousAt
      filter_upwards [hcont.eventually_ne hne'] with w hw
      obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 hw
      show value (Φ (F (pt w))) = a * value (F (pt w)) + v
      rw [← hy]
      show value (Φ (pt y)) = a * value (pt y) + v
      rw [hΦ]
      rfl
    exact (((hd z hz hne').const_mul a).add_const v).congr_of_eventuallyEq hev
  · cases i
    · exact e.strictMono.comp_strictMonoOn (show StrictMonoOn u J from hmo)
    · exact e.strictMono.comp_strictAntiOn (show StrictAntiOn u J from hmo)
  · intro x hx
    have := hm hx
    refine ⟨?_, ?_⟩
    · show 0 < e (u x)
      rw [← h0]; exact e.strictMono this.1
    · show e (u x) < 1
      rw [← h1]; exact e.strictMono this.2
  · intro x hx
    show Φ (F (realPt x)) = B.run (e (u x))
    rw [hv x hx, hrun]

/-! ### The clauses of 18.N18.4 move with the plane -/

/-- The clauses of 18.N18.4 for one directed curve which starts at `s`. -/
def Good (γ : ℝ) (h : PlaneField) (A : Curve) (s : Sph) : Prop :=
  let ν := wallLen γ h A
  (A.start = s ∧ A.finish = pole ∧ A.times pole = {1}) ∧
  (IsCommonLength γ h A ν ∧ (∀ a, ν {a} = 0) ∧ (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) ∧
    (∀ b < 1, ν (Iic b) < ⊤) ∧ ν univ = ⊤) ∧
  ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0

/-- A shore chart of a curve which ends at `∞` is a conformal map of the half-plane into the plane. -/
theorem conf_chart {A : Curve} (hA : A.finish = pole) {i : Side} {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ}
    (h : ShoreChart A i F J u) :
    Conf (localCoord F) hWin ⊤ ∧ ∀ z ∈ points hWin, F (pt z) ≠ pole := by
  obtain ⟨U, hU, ⟨⟨hh, -, hbij, -, hd⟩, -⟩⟩ := h.comp
  have hpole : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [← hA]; rfl⟩
  have hsub : U ⊆ A.traceᶜ := by
    obtain ⟨z, hz, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hhalf : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hne : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz e => hsub (hbij.mapsTo (hhalf z hz)) (e ▸ hpole)
  refine ⟨⟨fun z hz => (hd z (hhalf z hz) (hne z hz)).differentiableWithinAt, fun z hz w hw e => ?_,
    fun _ _ => trivial⟩, hne⟩
  obtain ⟨x, hx⟩ := OnePoint.ne_infty_iff_exists.1 (hne z hz)
  obtain ⟨y, hy⟩ := OnePoint.ne_infty_iff_exists.1 (hne w hw)
  have hxy : x = y := by
    unfold localCoord at e
    simp only [Function.comp_apply, ← hx, ← hy] at e
    exact e
  have : F (pt z) = F (pt w) := by rw [← hx, ← hy, hxy]
  exact OnePoint.coe_injective (hbij.injOn (hhalf z hz) (hhalf w hw) this)

theorem conf_affine {a : ℂ} (ha : a ≠ 0) (v : ℂ) : Conf (fun z => a * z + v) ⊤ ⊤ where
  diff := ((differentiable_id.const_mul a).add_const v).differentiableOn
  inj := fun _ _ _ _ e => mul_left_cancel₀ ha (add_right_cancel e)
  maps _ _ := trivial

/-- **The clauses of 18.N18.4 for the moved field and curve give them for the field and curve before the move.** -/
theorem good_move {γ : ℝ} {h : PlaneField} {A' : Curve} {a v : ℂ} (ha : a ≠ 0)
    (hg : Good γ (chg γ ⊤ (fun z => a * z + v) h) A' (pt 0)) :
    Good γ h (A'.map (aff a v ha)) (pt v) := by
  obtain ⟨⟨hs, hf, hp⟩, ⟨hL, h1, h2, h3, h4⟩, h5⟩ := hg
  set g := chg γ ⊤ (fun z => a * z + v) h with hgdef
  set ν := wallLen γ g A' with hν
  set Φ := aff a v ha with hΦ
  have hne : A'.start ≠ A'.finish := by
    rw [hs, hf]
    exact OnePoint.coe_ne_infty 0
  obtain ⟨e, e0, e1, hrun⟩ := exists_time A' hne Φ
  set A := A'.map Φ with hA
  have hfin : A.finish = pole := by
    have := hrun 1
    rw [e1] at this
    show A.run 1 = pole
    rw [this, show A'.run 1 = pole from hf]
    rfl
  have hstart : A.start = pt v := by
    have := hrun 0
    rw [e0] at this
    show A.run 0 = pt v
    rw [this, show A'.run 0 = pt 0 from hs, hΦ, aff_pt, mul_zero, zero_add]
  have hback : ∀ t, A'.run (e.symm t) = Φ.symm (A.run t) := fun t => by
    have := hrun (e.symm t)
    rw [e.apply_symm_apply] at this
    rw [this, Φ.symm_apply_apply]
  have himI : e '' unitInterval = unitInterval := by
    show e '' Icc 0 1 = Icc 0 1
    rw [e.image_Icc, e0, e1]
  have hmemI : ∀ t, e t ∈ unitInterval ↔ t ∈ unitInterval := fun t => by
    conv_lhs => rw [← himI]
    exact e.injective.mem_set_image
  have htimes : ∀ z, A.times (Φ z) = e '' A'.times z := by
    intro z
    ext t
    constructor
    · rintro ⟨ht, hr⟩
      refine ⟨e.symm t, ⟨?_, ?_⟩, e.apply_symm_apply t⟩
      · rwa [← hmemI, e.apply_symm_apply]
      · rw [hback, hr, Φ.symm_apply_apply]
    · rintro ⟨s, ⟨hs, hr⟩, rfl⟩
      exact ⟨(hmemI s).2 hs, by rw [hrun, hr]⟩
  have hΦpole : Φ pole = pole := aff_pole a v ha
  have hsymm : ∀ z, Φ.symm (pt z) = pt (a⁻¹ * z + -(a⁻¹ * v)) := fun z => by
    rw [Φ.symm_apply_eq, hΦ, aff_pt]
    congr 1
    field_simp
    ring
  have hsymmpole : Φ.symm pole = pole := by rw [Φ.symm_apply_eq, hΦpole]
  have hback' : ∀ t, A'.run (e.symm t) = Φ.symm (A.run t) := hback
  have es0 : e.symm 0 = 0 := by rw [e.symm_apply_eq, e0]
  have es1 : e.symm 1 = 1 := by rw [e.symm_apply_eq, e1]
  set m : Measure ℝ := ν.map e with hm
  have hem : Measurable e := e.continuous.measurable
  have hmap : ∀ s, MeasurableSet s → m s = ν (e ⁻¹' s) := fun s hs => Measure.map_apply hem hs
  have hpre : ∀ s : Set ℝ, e ⁻¹' s = e.symm '' s := fun s => by
    ext t
    constructor
    · exact fun ht => ⟨e t, ht, e.symm_apply_apply t⟩
    · rintro ⟨x, hx, rfl⟩
      rwa [mem_preimage, e.apply_symm_apply]
  have hcommon : IsCommonLength γ h A m := by
    intro i
    constructor
    · have hsub : e ⁻¹' (seen A i)ᶜ ⊆ (seen A' i)ᶜ := by
        intro t ht hmem
        obtain ⟨F, J, u, hc, x, hx, rfl⟩ := hmem
        exact ht ⟨_, J, _, chart_move e0 e1 hrun (fun z => aff_pt a v ha z) hΦpole hc, x, hx, rfl⟩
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
        chart_move es0 es1 hback' hsymm hsymmpole hc
      have key := (hL i).2 _ _ _ hc'
      have hcf := conf_chart (hf) hc'
      have hcF := conf_chart hfin hc
      have heq : EqOn ((fun z => a * z + v) ∘ localCoord (Φ.symm ∘ F)) (localCoord F) (points hWin) := by
        intro z hz
        obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hcF.2 z hz)
        show a * value (Φ.symm (F (pt z))) + v = value (F (pt z))
        rw [← hw]
        show a * value (Φ.symm (pt w)) + v = value (pt w)
        rw [hsymm]
        show a * (a⁻¹ * w + -(a⁻¹ * v)) + v = w
        field_simp
        ring
      have hchg : chg γ hWin (localCoord (Φ.symm ∘ F)) g = chg γ hWin (localCoord F) h := by
        rw [hgdef, MoT.chg_comp γ (conf_affine ha v) hcf.1]
        refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
        have hd := heq.deriv hWin.isOpen hz
        simp only [corr, hd]
      rw [hchg] at key
      have hJ : MeasurableSet J := hc.isOpen.measurableSet
      have hmJ : MeasurableSet (u '' J) := (hc.isOpen_image).measurableSet
      have hae : AEMeasurable (e.symm ∘ u) ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J) :=
        e.symm.continuous.measurable.comp_aemeasurable (hc.cont.aemeasurable hJ)
      rw [hm, Measure.restrict_map hem hmJ, hpre, ← image_comp, key,
        AEMeasurable.map_map_of_aemeasurable hem.aemeasurable hae]
      congr 1
      funext x
      exact e.apply_symm_apply (u x)
  have hw : wallLen γ h A = m := wallLen_eq hcommon
  refine ⟨⟨hstart, hfin, ?_⟩, ?_, ?_⟩
  · rw [← hΦpole, htimes, hp, image_singleton, e1]
  · rw [hw]
    refine ⟨hcommon, fun x => ?_, fun x y hx hxy hy => ?_, fun b hb => ?_, ?_⟩
    · rw [hmap _ (measurableSet_singleton x), hpre, image_singleton]
      exact h1 _
    · rw [hmap _ measurableSet_Ioo, e.preimage_Ioo]
      refine h2 _ _ ?_ (e.symm.strictMono hxy) ?_
      · rw [← es0]; exact e.symm.monotone hx
      · rw [← es1]; exact e.symm.monotone hy
    · rw [hmap _ measurableSet_Iic, e.preimage_Iic]
      refine h3 _ ?_
      rw [← es1]
      exact e.symm.strictMono hb
    · rw [hmap _ MeasurableSet.univ, preimage_univ]
      exact h4
  · rw [hw]
    have hset : {t ∈ unitInterval | A.run t ∈ A.multiple} = e '' {t ∈ unitInterval | A'.run t ∈ A'.multiple} := by
      have hmul : ∀ s, A.run (e s) ∈ A.multiple ↔ A'.run s ∈ A'.multiple := fun s => by
        show 1 < (A.times (A.run (e s))).encard ↔ 1 < (A'.times (A'.run s)).encard
        rw [hrun, htimes, e.injective.encard_image]
      ext t
      constructor
      · rintro ⟨ht, hmu⟩
        refine ⟨e.symm t, ⟨?_, ?_⟩, e.apply_symm_apply t⟩
        · rwa [← hmemI, e.apply_symm_apply]
        · rw [← hmul, e.apply_symm_apply]
          exact hmu
      · rintro ⟨s, ⟨hs, hmu⟩, rfl⟩
        exact ⟨(hmemI s).2 hs, (hmul s).2 hmu⟩
    have hme : MeasurableEmbedding e := e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    rw [hm, hme.map_apply, hset, preimage_image_eq _ e.injective]
    exact h5

end MoT.Pf.S18_N4
