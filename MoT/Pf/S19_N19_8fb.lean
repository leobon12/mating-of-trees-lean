import MoT.Pf.S19_N19_8fa
import MoT.Pf.S19_N19_2k

/-!
# 19.N19.8 (F): the fillings of the beads of the two halves are good

The filling in one bead has the law of a space-filling chord, independent of the field, the walks and the other
beads (19.N19.2). Hence almost surely every bead of both halves carries a good curve.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set IGBlueprint MoT MoT.Sfc IGBlueprint.Lib.N15_8Fin

namespace MoT.Pf.S19_N19_8f

/-! ### Goodness of a bead -/

theorem good_dil_iff {s : ℝ} (hs : 0 < s) (b : Curve) : Good (b.map (dilation s)) ↔ Good b := by
  refine ⟨fun h => ?_, good_dil hs⟩
  have h1 := good_dil (inv_pos.2 hs) h
  have hc : ∀ r : ℝ, 0 < r → Continuous (dilation r) := fun r hr =>
    IGBlueprint.Lib.N36_2Fin.Scl.cont_dil hr
  have e : dilation s⁻¹ ∘ dilation s = id := by
    funext z
    have h2 := IGBlueprint.Lib.PocketExist.dilation_inv (inv_pos.2 hs) z
    rwa [inv_inv] at h2
  rwa [map_comp (hc s hs) (hc _ (inv_pos.2 hs)), e, IGBlueprint.Lib.N1_1.map_id] at h1

theorem dil_mulChart (a : ℝ) : atInfinity (mulChart ((a : ℂ)⁻¹)) = dilation a⁻¹ := by
  unfold dilation
  congr 1
  funext z
  show (a : ℂ)⁻¹ * z = ((a⁻¹ : ℝ) : ℂ) * z
  rw [Complex.ofReal_inv]

/-- The curve of the bead is good: this does not depend on the representative. -/
def GoodBead (γ : ℝ) : DBead γ 1 → Prop :=
  Quot.lift (fun p => Good (p.2 0)) fun p q h => by
    obtain ⟨a, ha, rfl⟩ := h
    refine propext ?_
    change Good (p.2 0) ↔ Good ((p.2 0).map (atInfinity (mulChart ((a : ℂ)⁻¹))))
    rw [dil_mulChart]
    exact (good_dil_iff (inv_pos.2 ha) _).symm

theorem goodBead_mk (γ : ℝ) (p : Dec hWin 1) : GoodBead γ (DBead.mk γ p) = Good (p.2 0) := rfl

theorem meas_goodBead (γ : ℝ) : MeasurableSet {b : DBead γ 1 | GoodBead γ b} := by
  have h : MeasurableSet (DBead.mk γ ⁻¹' {b : DBead γ 1 | GoodBead γ b}) :=
    meas_good.preimage ((measurable_pi_apply 0).comp measurable_snd)
  exact h

/-! ### Goodness of a chain -/

/-- Every object of the raw chain is good. -/
def RawGood {X : Type} (G : X → Prop) (r : RawChain X) : Prop := ∀ n l x, r n = some (l, x) → G x

theorem rawGood_same {X : Type} {G : X → Prop} {r s : RawChain X} (h : SameChain r s)
    (hr : RawGood G r) : RawGood G s := by
  obtain ⟨e, h1, -⟩ := h
  intro n l x hn
  have hs : (s n).isSome := by rw [hn]; rfl
  set m := e.symm ⟨n, hs⟩ with hm
  have h2 := h1 m
  have h3 : e m = ⟨n, hs⟩ := e.apply_symm_apply _
  have h4 : (s (e m)).get (e m).2 = (l, x) := by
    apply Option.get_of_eq_some
    rw [h3]; exact hn
  have h5 : r m = some (((r m).get m.2).1, x) := by
    have : ((r m).get m.2).2 = x := h2.trans (congrArg Prod.snd h4)
    rw [← this]
    exact (Option.some_get m.2).symm
  exact hr _ _ _ h5

/-- Every object of the chain is good. -/
def ChainGood {X : Type} (G : X → Prop) : Chain X → Prop :=
  Quotient.lift (RawGood G) fun _ _ h => propext ⟨rawGood_same h, rawGood_same (SameChain.symm h)⟩

theorem chainGood_mk {X : Type} (G : X → Prop) (r : RawChain X) : ChainGood G (Chain.mk r) = RawGood G r := rfl

theorem meas_chainGood {X : Type} [MeasurableSpace X] {G : X → Prop} (hG : MeasurableSet {x | G x}) :
    MeasurableSet {c : Chain X | ChainGood G c} := by
  have h1 : MeasurableSet {o : Option (ℝ × X) | ∀ l x, o = some (l, x) → G x} := by
    have e : {o : Option (ℝ × X) | ∀ l x, o = some (l, x) → G x}
        = {none} ∪ some '' (Prod.snd ⁻¹' {x | G x}) := by
      ext o
      cases o with
      | none => simp
      | some q =>
        obtain ⟨l, x⟩ := q
        simp
    rw [e]
    exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).union
      (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, measurable_snd hG, rfl⟩))
  have h2 : MeasurableSet {r : RawChain X | RawGood G r} := by
    have e : {r : RawChain X | RawGood G r}
        = ⋂ n, (fun r : RawChain X => r n) ⁻¹' {o | ∀ l x, o = some (l, x) → G x} := by
      ext r
      simp only [mem_iInter, mem_preimage, mem_ofPred_eq, RawGood]
    rw [e]
    exact MeasurableSet.iInter fun n => h1.preimage (measurable_pi_apply n)
  have h3 : MeasurableSet (Chain.mk ⁻¹' {c : Chain X | ChainGood G c}) := h2
  exact h3

/-! ### The transfer -/

theorem ae_fill (γ : ℝ) (hγ : γ ∈ Ioo 0 2) : ∀ᵐ b ∂fillLaw γ, Good (b 0) := by
  have hK : 4 < dual (γ ^ 2) := by
    have h0 : 0 < γ ^ 2 := pow_pos hγ.1 2
    have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2]
    show 4 < 16 / γ ^ 2
    rw [lt_div_iff₀ h0]
    linarith
  have hm : Measurable (plainFill (dual (γ ^ 2))) := (n36_2 _ hK).1.1.1
  have h1 : ∀ᵐ b ∂chordFill γ, Good b :=
    (ae_map_iff hm.aemeasurable meas_good).2 (good_plain _ hK)
  have hm' : Measurable fun b : Curve => fun _ : Fin 1 => b := measurable_pi_iff.2 fun _ => measurable_id
  exact (ae_map_iff hm'.aemeasurable (meas_good.preimage (measurable_pi_apply 0))).2 h1

/-- **Every bead of both halves carries a good curve.** -/
theorem beads_good (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (C : Coupled γ P h ξ) (r : Side → Ω → RawChain (Dec hWin 1))
    (hZ : AEMeasurable (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) P)
    (hlaw : P.map (fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x))) =
      ((P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
          (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ)).map
        fun q => (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n))))) :
    ∀ᵐ x ∂P, ∀ e, RawGood (fun p => Good (p.2 0)) (r e x) := by
  have : IsProbabilityMeasure P := C.prob
  set L := fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => beads γ (r e x)) with hL
  set M := (P.map fun x => ((h x, rootWalks (γ ^ 2) (ξ x)), fun e => forget (r e x))).prod
    (Measure.infinitePi fun _ : Side × ℕ => fillLaw γ) with hM
  set Φ := fun q : ((PlaneField × Curve × Curve) × (Side → RawChain (Fld hWin))) × (Side × ℕ → Fin 1 → Curve) =>
    (q.1.1, fun e => beads γ (attach (q.1.2 e, fun n => q.2 (e, n)))) with hΦ
  have hΦm : AEMeasurable Φ M := by
    refine Measurable.aemeasurable ?_
    refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.2 fun e => ?_)
    refine (measurable_beads γ 1).comp (MoT.Pf.S19_N19_2.measurable_attach ?_ ?_)
    · exact (measurable_pi_apply e).comp (measurable_snd.comp measurable_fst)
    · exact measurable_pi_iff.2 fun n => (measurable_pi_apply (e, n)).comp measurable_snd
  have hS : MeasurableSet {y : (PlaneField × Curve × Curve) × (Side → Chain (DBead γ 1)) |
      ∀ e, ChainGood (GoodBead γ) (y.2 e)} := by
    have e : {y : (PlaneField × Curve × Curve) × (Side → Chain (DBead γ 1)) | ∀ e, ChainGood (GoodBead γ) (y.2 e)}
        = ⋂ e, (fun y => y.2 e) ⁻¹' {c | ChainGood (GoodBead γ) c} := by
      ext y
      simp only [mem_iInter, mem_preimage, mem_ofPred_eq]
    rw [e]
    exact MeasurableSet.iInter fun e =>
      (meas_chainGood (meas_goodBead γ)).preimage ((measurable_pi_apply e).comp measurable_snd)
  have hfill : ∀ᵐ u ∂Measure.infinitePi fun _ : Side × ℕ => fillLaw γ, ∀ i, Good (u i 0) := by
    refine ae_all_iff.2 fun i => ?_
    exact (measurePreserving_eval_infinitePi (fun _ : Side × ℕ => fillLaw γ) i).quasiMeasurePreserving.ae
      (ae_fill γ hγ)
  have hR : ∀ᵐ y ∂M.map Φ, ∀ e, ChainGood (GoodBead γ) (y.2 e) := by
    refine (ae_map_iff hΦm hS).2 ?_
    have h2 : ∀ᵐ q ∂M, ∀ i, Good (q.2 i 0) :=
      Measure.quasiMeasurePreserving_snd.ae hfill
    filter_upwards [h2] with q hq e
    intro n l b hb
    have h3 : (attach (q.1.2 e, fun n => q.2 (e, n)) n).map (fun p => (p.1, DBead.mk γ p.2))
        = some (l, b) := hb
    obtain ⟨p, hp, hpb⟩ := Option.map_eq_some_iff.1 h3
    obtain ⟨p', -, hp'⟩ := Option.map_eq_some_iff.1 hp
    obtain ⟨-, rfl⟩ := Prod.mk.inj hpb
    subst hp'
    exact hq (e, n)
  rw [← hlaw] at hR
  have h4 := (ae_map_iff hZ hS).1 hR
  filter_upwards [h4] with x hx e
  intro n l p hp
  have h5 := hx e n l (DBead.mk γ p)
  refine h5 ?_
  show (r e x n).map (fun q => (q.1, DBead.mk γ q.2)) = _
  rw [hp]; rfl

end MoT.Pf.S19_N19_8f
