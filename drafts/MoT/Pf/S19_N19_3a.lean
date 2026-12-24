import IGBlueprint.Lib.N1_1Lift
import IGBlueprint.Lib.N1_2Mark
import IGBlueprint.Lib.N4_7Dim
import IGBlueprint.Lib.N6_2
import MoT.SfcSides

/-!
# No return to a component: a property of the curve without its clock

`Good p` says that on either side of its first visit of `0` the curve `p` does not leave the closure of a
component of the interior of that side between two visits of the component. It does not see the
parametrization of `p`, it is invariant under `z ↦ a z`, and it is measurable. So it is an event of the
path decorated surface, and stationarity carries it from the time `0` to every time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped unitInterval
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S19_N19_3

/-- The first time at `0`; the end `1` if there is none. -/
def firstZero (p : RawCurve) : I := sInf {u : I | p u = pt 0}

/-- The times of one side of `s`. -/
def sideSet (e : Side) (s : I) : Set I := e.select (Iic s) (Ici s)

/-- The set covered by one side. -/
def cover (p : RawCurve) (e : Side) : Set ℂ := pt ⁻¹' (p '' sideSet e (firstZero p))

def Good (p : RawCurve) : Prop :=
  ∀ e : Side, ∀ a ∈ sideSet e (firstZero p), ∀ b ∈ sideSet e (firstZero p), ∀ s ∈ uIcc a b,
    ∀ x y : ℂ, p a = pt x → p b = pt y → y ∈ connectedComponentIn (interior (cover p e)) x →
      ∀ w : ℂ, p s = pt w → w ∈ closure (connectedComponentIn (interior (cover p e)) x)

theorem isClosed_sideSet (e : Side) (s : I) : IsClosed (sideSet e s) := by
  cases e <;> simp [sideSet, Side.select, isClosed_Iic, isClosed_Ici]

theorem ordConnected_sideSet (e : Side) (s : I) : (sideSet e s).OrdConnected := by
  cases e <;> simp [sideSet, Side.select, ordConnected_Iic, ordConnected_Ici]

theorem isClosed_cover (p : RawCurve) (e : Side) : IsClosed (cover p e) :=
  (((isClosed_sideSet e _).isCompact.image p.continuous).isClosed).preimage OnePoint.continuous_coe

/-! ### Reparametrization -/

section Reparam

variable (q : RawCurve) {φ : C(I, I)}

theorem firstZero_comp (hm : Monotone φ) (hs : Function.Surjective φ) :
    φ (firstZero (q.comp φ)) = firstZero q := by
  unfold firstZero
  rcases eq_empty_or_nonempty {u : I | q u = pt 0} with h | h
  · have h' : {u : I | q.comp φ u = pt 0} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun u hu => eq_empty_iff_forall_notMem.1 h (φ u) hu
    rw [h, h', sInf_empty]
    obtain ⟨v, hv⟩ := hs ⊤
    exact le_antisymm le_top (le_of_eq_of_le hv.symm (hm (le_top : v ≤ ⊤)))
  · have hc : IsClosed {u : I | q u = pt 0} := isClosed_eq q.continuous continuous_const
    have hc' : IsClosed {u : I | q.comp φ u = pt 0} := isClosed_eq (q.comp φ).continuous continuous_const
    obtain ⟨v, hv⟩ := h
    obtain ⟨w, hw⟩ := hs v
    have h' : {u : I | q.comp φ u = pt 0}.Nonempty := ⟨w, by simpa [hw] using hv⟩
    refine le_antisymm ?_ (sInf_le (hc'.sInf_mem h'))
    obtain ⟨z, hz⟩ := hs (sInf {u : I | q u = pt 0})
    have hz' : q.comp φ z = pt 0 := by
      rw [ContinuousMap.comp_apply, hz]
      exact hc.sInf_mem ⟨v, hv⟩
    exact hz ▸ hm (sInf_le hz')

/-- A right inverse of a monotone surjection, followed by the clamp to one side of `s`. -/
theorem exists_lift (hm : Monotone φ) (hs : Function.Surjective φ) (e : Side) (s : I) :
    ∃ ψ : I → I, Monotone ψ ∧ (∀ t, ψ t ∈ sideSet e s) ∧ ∀ t ∈ sideSet e (φ s), φ (ψ t) = t := by
  set g := Function.surjInv hs with hgdef
  have hr : ∀ t, φ (g t) = t := Function.surjInv_eq hs
  have hgm : Monotone g := fun a b hab => by
    by_contra h
    have h1 := hm (not_le.1 h).le
    rw [hr, hr] at h1
    exact h (le_of_eq (congrArg g (le_antisymm hab h1)))
  cases e with
  | left =>
    refine ⟨fun t => min (g t) s, fun a b h => min_le_min_right _ (hgm h), fun t => (min_le_right (g t) s : min (g t) s ≤ s),
      fun t ht => ?_⟩
    rw [hm.map_min, hr]
    exact min_eq_left ht
  | right =>
    refine ⟨fun t => max (g t) s, fun a b h => max_le_max_right _ (hgm h), fun t => (le_max_right (g t) s : s ≤ max (g t) s),
      fun t ht => ?_⟩
    rw [hm.map_max, hr]
    exact max_eq_left ht

theorem image_sideSet (hm : Monotone φ) (hs : Function.Surjective φ) (e : Side) (s : I) :
    φ '' sideSet e s = sideSet e (φ s) := by
  refine Subset.antisymm ?_ fun t ht => ?_
  · rintro _ ⟨u, hu, rfl⟩
    cases e <;> exact hm hu
  · obtain ⟨ψ, -, h1, h2⟩ := exists_lift hm hs e s
    exact ⟨ψ t, h1 t, h2 t ht⟩

theorem cover_comp (hm : Monotone φ) (hs : Function.Surjective φ) (e : Side) :
    cover (q.comp φ) e = cover q e := by
  unfold cover
  rw [ContinuousMap.coe_comp, image_comp, image_sideSet hm hs, firstZero_comp q hm hs]

theorem good_comp (hm : Monotone φ) (hs : Function.Surjective φ) : Good (q.comp φ) ↔ Good q := by
  have hz := firstZero_comp q hm hs
  constructor
  · intro h e a ha b hb s hsab x y hx hy hxy w hw
    obtain ⟨ψ, hψm, h1, h2⟩ := exists_lift hm hs e (firstZero (q.comp φ))
    rw [hz] at h2
    have hsS : s ∈ sideSet e (firstZero q) := (ordConnected_sideSet e _).uIcc_subset ha hb hsab
    have := h e (ψ a) (h1 a) (ψ b) (h1 b) (ψ s) (hψm.image_uIcc_subset (mem_image_of_mem ψ hsab)) x y
      (by rw [ContinuousMap.comp_apply, h2 a ha, hx]) (by rw [ContinuousMap.comp_apply, h2 b hb, hy])
      (by rwa [cover_comp q hm hs]) w (by rw [ContinuousMap.comp_apply, h2 s hsS, hw])
    rwa [cover_comp q hm hs] at this
  · intro h e a ha b hb s hsab x y hx hy hxy w hw
    have key : ∀ u ∈ sideSet e (firstZero (q.comp φ)), φ u ∈ sideSet e (firstZero q) := fun u hu => by
      rw [← hz, ← image_sideSet hm hs]
      exact mem_image_of_mem _ hu
    rw [cover_comp q hm hs] at hxy ⊢
    exact h e (φ a) (key a ha) (φ b) (key b hb) (φ s) (hm.image_uIcc_subset (mem_image_of_mem φ hsab))
      x y hx hy hxy w hw

end Reparam

/-! ### The curve without its parametrization -/

theorem cover_const (p : RawCurve) (c : Sph) (hp : ∀ u, p u = c) (e : Side) : interior (cover p e) = ∅ := by
  have h : (cover p e).Subsingleton := fun x hx y hy => by
    obtain ⟨u, -, hu⟩ := hx
    obtain ⟨v, -, hv⟩ := hy
    rw [hp] at hu hv
    exact OnePoint.coe_injective (hu.symm.trans hv)
  refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
  obtain ⟨r, hr, hsub⟩ := isOpen_iff.1 isOpen_interior x hx
  have h1 : x + (r / 2 : ℝ) ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have h2 := h (interior_subset (hsub h1)) (interior_subset hx)
  rw [add_eq_left, Complex.ofReal_eq_zero] at h2
  linarith

theorem good_const (p : RawCurve) (c : Sph) (hp : ∀ u, p u = c) : Good p := by
  intro e a _ b _ s _ x y _ _ hxy
  rw [cover_const p c hp e, connectedComponentIn_eq_empty (notMem_empty x)] at hxy
  exact hxy.elim

/-! ### The visits of `0` -/

/-- The visits of `0` form one interval. -/
def OneVisit (p : RawCurve) : Prop := {u : I | p u = pt 0}.OrdConnected

theorem oneVisit_comp (q : RawCurve) {φ : C(I, I)} (hm : Monotone φ) (hs : Function.Surjective φ) :
    OneVisit (q.comp φ) ↔ OneVisit q := by
  constructor
  · intro h
    have e : {u : I | q u = pt 0} = φ '' {u : I | q.comp φ u = pt 0} :=
      (image_preimage_eq {u : I | q u = pt 0} hs).symm
    unfold OneVisit
    rw [e]
    exact isPreconnected_iff_ordConnected.1 (h.isPreconnected.image _ φ.continuous.continuousOn)
  · intro h
    exact ⟨fun a ha b hb c hc => h.out ha hb ⟨hm hc.1, hm hc.2⟩⟩

/-- The property which is carried to the time `t`. -/
def Fine (p : RawCurve) : Prop := Good p ∧ OneVisit p

/-- `Fine` passes to the constant clock representative. -/
theorem fine_rep (p : RawCurve) : Fine (Curve.ofRaw p).rep ↔ Fine p := by
  have htr : range (Curve.ofRaw p).rep = range p := by
    rw [← IGBlueprint.Lib.N4_7Dim.trace_ofRaw p]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨u, u.2, IGBlueprint.Lib.N1_2.run_eq_rep _ u⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact ⟨⟨u, hu⟩, (IGBlueprint.Lib.N1_2.run_eq_rep _ ⟨u, hu⟩).symm⟩
  rcases (IGBlueprint.Lib.N4_3Rep.clock_nonneg p 1).lt_or_eq with hL | hL
  · set φ : C(I, I) := ⟨IGBlueprint.Lib.N4_3Rep.Phi p, IGBlueprint.Lib.N4_3Rep.Phi_continuous p⟩ with hφ
    have hp : p = (Curve.ofRaw p).rep.comp φ :=
      ContinuousMap.ext fun t => (IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL t).symm
    have hm : Monotone φ := IGBlueprint.Lib.N4_3Rep.Phi_mono p
    have hs : Function.Surjective φ := IGBlueprint.Lib.N4_3Rep.Phi_surj p hL
    have e1 : Good p ↔ Good (Curve.ofRaw p).rep := by
      conv_lhs => rw [hp]
      exact good_comp _ hm hs
    have e2 : OneVisit p ↔ OneVisit (Curve.ofRaw p).rep := by
      conv_lhs => rw [hp]
      exact oneVisit_comp _ hm hs
    exact and_congr e1.symm e2.symm
  · have hc : ∀ t, p t = p 0 := IGBlueprint.Lib.N6_2.const_of_clock_one hL.symm
    have hc' : ∀ t, (Curve.ofRaw p).rep t = p 0 := fun t => by
      obtain ⟨u, hu⟩ : (Curve.ofRaw p).rep t ∈ range p := htr ▸ mem_range_self t
      rw [← hu, hc u]
    have key : ∀ r : RawCurve, (∀ t, r t = p 0) → Fine r := fun r hr =>
      ⟨good_const r _ hr, ⟨fun a ha _ _ c _ => by
        show r c = pt 0
        rw [hr c, ← hr a]
        exact ha⟩⟩
    exact ⟨fun _ => key p hc, fun _ => key _ hc'⟩

/-! ### Change of the chart -/

theorem good_image (p : RawCurve) (h : ℂ ≃ₜ ℂ) (h0 : h 0 = 0) (G : C(Sph, Sph)) (hG : ∀ z : ℂ, G (pt z) = pt (h z))
    (hinj : Function.Injective G) (hpole : G pole = pole) (hp : Good p) : Good (G.comp p) := by
  have h00 : pt (0 : ℂ) = G (pt 0) := by rw [hG, h0]
  have hz : firstZero (G.comp p) = firstZero p := by
    unfold firstZero
    congr 2
    ext u
    show G (p u) = pt 0 ↔ p u = pt 0
    conv_lhs => rw [h00]
    exact hinj.eq_iff
  have hc : ∀ e, cover (G.comp p) e = h '' cover p e := by
    intro e
    ext w
    obtain ⟨v, rfl⟩ := h.surjective w
    rw [h.injective.mem_set_image]
    unfold cover
    rw [hz, mem_preimage, mem_preimage, ← hG, ContinuousMap.coe_comp, image_comp]
    exact hinj.mem_set_image
  have back : ∀ {u : I} {x : ℂ}, G (p u) = pt x → p u = pt (h.symm x) := fun {u x} hx => by
    apply hinj
    rw [hx, hG, h.apply_symm_apply]
  intro e a ha b hb s hs x y hx hy hxy w hw
  rw [hz] at ha hb
  have hx' := back hx
  have hy' := back hy
  have hw' := back hw
  rw [hc e, ← h.image_interior] at hxy ⊢
  have hxi : h.symm x ∈ interior (cover p e) := by
    have := connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩
    obtain ⟨v, hv, rfl⟩ := this
    rwa [h.symm_apply_apply]
  have e1 := h.image_connectedComponentIn hxi
  rw [h.apply_symm_apply] at e1
  rw [← e1] at hxy ⊢
  rw [← h.image_closure]
  have hy2 : h.symm y ∈ connectedComponentIn (interior (cover p e)) (h.symm x) := by
    obtain ⟨v, hv, rfl⟩ := hxy
    rwa [h.symm_apply_apply]
  exact ⟨h.symm w, hp e a ha b hb s hs _ _ hx' hy' hy2 _ hw', h.apply_symm_apply w⟩

theorem fine_image (p : RawCurve) (G : Sph ≃ₜ Sph) (h : ℂ ≃ₜ ℂ) (h0 : h 0 = 0) (hG : ∀ z : ℂ, G (pt z) = pt (h z))
    (hpole : G pole = pole) : Fine ((G : C(Sph, Sph)).comp p) ↔ Fine p := by
  have h0' : h.symm 0 = 0 := by rw [h.symm_apply_eq, h0]
  have hG' : ∀ z : ℂ, G.symm (pt z) = pt (h.symm z) := fun z => by
    rw [G.symm_apply_eq, hG, h.apply_symm_apply]
  have hpole' : G.symm pole = pole := by rw [G.symm_apply_eq, hpole]
  have hback : (G.symm : C(Sph, Sph)).comp ((G : C(Sph, Sph)).comp p) = p :=
    ContinuousMap.ext fun u => G.symm_apply_apply _
  have hzero : {u : I | (G : C(Sph, Sph)).comp p u = pt 0} = {u : I | p u = pt 0} := by
    ext u
    show G (p u) = pt 0 ↔ p u = pt 0
    have h00 : pt (0 : ℂ) = G (pt 0) := by rw [hG, h0]
    conv_lhs => rw [h00]
    exact G.injective.eq_iff
  refine and_congr ⟨fun hp => ?_, fun hp => ?_⟩ (by unfold OneVisit; rw [hzero])
  · have := good_image _ h.symm h0' (G.symm : C(Sph, Sph)) hG' G.symm.injective hpole' hp
    rwa [hback] at this
  · exact good_image p h h0 _ hG G.injective hpole hp

end MoT.Pf.S19_N19_3
