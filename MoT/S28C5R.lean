import MoT.S28C5N
import MoT.Anc13Def

/-!
# Piece 28.K2, part R: a chain with independent curves, jointly with another variable

`joint_deco`: if the chain of a list is independent of `e`, then so is this chain with independent curves (13.R on conditioned laws).
The proofs are those of `S13R1E`, `S13R1F` (`inv_chord`) and `S28C4F` (`joint_deco`), repeated word for word: these files import a module which
declares the same constant as the library behind 28.K1, so they cannot be imported here.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib MoT.Anc
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5.Dc

open MoT.S13R1

/-- The law of a family of curves does not change under the dilations. -/
def Inv {n : ℕ} (μ : Measure (Fin n → Curve)) : Prop :=
  ∀ a : ℝ, 0 < a → μ.map (fun c i => (c i).map (atInfinity (mulChart (a : ℂ)))) = μ

theorem measurable_dilc {a : ℝ} (ha : 0 < a) : Measurable fun c : Curve => c.map (atInfinity (mulChart (a : ℂ))) :=
  N61_1.measurable_cmap (continuous_mulSph (Complex.ofReal_ne_zero.2 ha.ne'))

theorem measurable_dilcs {n : ℕ} {a : ℝ} (ha : 0 < a) :
    Measurable fun (c : Fin n → Curve) i => (c i).map (atInfinity (mulChart (a : ℂ))) :=
  measurable_pi_iff.2 fun i => (measurable_dilc ha).comp (measurable_pi_apply i)

theorem inv_chord {k l r : ℝ} (hk : 0 < k) : Inv (oneCurve (adjLaw k l r)) := fun a ha => by
  have h1 : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  unfold oneCurve
  rw [Measure.map_map (measurable_dilcs ha) h1]
  have h2 : (adjLaw k l r).map (fun c => c.map (atInfinity (mulChart (a : ℂ)))) = adjLaw k l r := N16_1Fin.adj_dil hk ha
  conv_rhs => rw [← h2, Measure.map_map h1 (measurable_dilc ha)]
  rfl

variable {γ : ℝ} {n : ℕ}

/-! ## The dilation of a curve is measurable in the curve and the factor -/

theorem measurable_dil_joint : Measurable fun q : Ioi (0 : ℝ) × Curve => q.2.map (atInfinity (mulChart ((q.1 : ℝ) : ℂ))) := by
  have hc : ∀ a : Ioi (0 : ℝ), Continuous (atInfinity (mulChart ((a : ℝ) : ℂ))) := fun a => continuous_mulSph (Complex.ofReal_ne_zero.2 (ne_of_gt a.2))
  have hF : Measurable fun a : Ioi (0 : ℝ) => (⟨_, hc a⟩ : C(Sph, Sph)) := by
    have : SecondCountableTopology Sph := Lib.CurveBorel.sph_secondCountable
    refine ContinuousMap.measurable_iff_eval.2 fun x => ?_
    show Measurable fun a : Ioi (0 : ℝ) => atInfinity (mulChart ((a : ℝ) : ℂ)) x
    induction x using OnePoint.rec with
    | infty => exact measurable_const
    | coe z =>
      have h1 : Continuous fun a : Ioi (0 : ℝ) => pt (((a : ℝ) : ℂ) * z) :=
        OnePoint.continuous_coe.comp ((Complex.continuous_ofReal.comp continuous_subtype_val).mul continuous_const)
      exact h1.measurable
  have e : (fun q : Ioi (0 : ℝ) × Curve => q.2.map (atInfinity (mulChart ((q.1 : ℝ) : ℂ)))) =
      fun q => Curve.ofRaw ((⟨_, hc q.1⟩ : C(Sph, Sph)).comp q.2.rep) := funext fun q => Lib.N61_1.map_eq_ofRaw (hc q.1) q.2
  rw [e]
  have h2 : Continuous fun q : C(Sph, Sph) × C(unitInterval, Sph) => q.1.comp q.2 := ContinuousMap.continuous_comp'.comp (continuous_snd.prodMk continuous_fst)
  exact Lib.N29_8Plane.measurable_ofRaw.comp (h2.measurable.comp ((hF.comp measurable_fst).prodMk
    (Lib.CurveRepMeasurable.measurable_rep.comp measurable_snd)))

/-- The bead with its curves in the chart of its gauge. -/
def nd (γ : ℝ) (p : Dec hWin n) : Dec hWin n := if 0 < sc γ p.1 then mulDec γ ((sc γ p.1 : ℝ) : ℂ) p else (0, fun _ => default)

theorem nd_fst (p : Dec hWin n) : (nd γ p).1 = nn γ p.1 := by
  unfold nd nn; split_ifs <;> rfl

theorem nd_snd {p : Dec hWin n} (h : 0 < sc γ p.1) : (nd γ p).2 = fun i => (p.2 i).map (atInfinity (mulChart (((sc γ p.1)⁻¹ : ℝ) : ℂ))) := by
  unfold nd; rw [ite_eq_left h, Complex.ofReal_inv]; rfl

theorem measurable_nd (γ : ℝ) : Measurable (nd γ (n := n)) := by
  have h1 : Measurable fun p : Dec hWin n => (nd γ p).1 := by
    simp only [nd_fst]; exact (measurable_nn γ).comp measurable_fst
  have hS : MeasurableSet {p : Dec hWin n | 0 < sc γ p.1} := measurable_fst (measurableSet_sc γ)
  refine h1.prodMk (measurable_pi_iff.2 fun i => measurable_of_restrict_of_restrict_compl hS ?_ ?_)
  · have h2 : Measurable fun p : {p : Dec hWin n | 0 < sc γ p.1} => ((⟨(sc γ p.1.1)⁻¹, mem_Ioi.2 (inv_pos.2 p.2)⟩ : Ioi (0 : ℝ)), p.1.2 i) :=
      (((measurable_sc γ).comp (measurable_fst.comp measurable_subtype_coe)).inv.subtype_mk).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_subtype_coe))
    convert measurable_dil_joint.comp h2 using 1
    funext p
    show (nd γ p.1).2 i = _
    rw [nd_snd p.2]; rfl
  · convert measurable_const (a := (default : Curve)) using 1
    funext p
    show (nd γ p.1).2 i = _
    unfold nd; rw [ite_eq_right (show ¬ 0 < sc γ p.1.1 from p.2)]

/-- **The normal form of a chain with curves.** -/
def NFd (γ : ℝ) (r : RawChain (Dec hWin n)) : RawChain (Dec hWin n) := (Ord (fun p => ar γ p.1) r).map (nd γ)

theorem measurable_nfd (γ : ℝ) : Measurable (NFd γ (n := n)) :=
  (RawChain.measurable_map (measurable_nd γ)).comp (measurable_ord ((measurable_ar γ).comp measurable_fst))

theorem good_forget (r : RawChain (Dec hWin n)) : IsGood γ (forget r) ↔ Good (fun p : Dec hWin n => ar γ p.1) r :=
  good_map (T' := ar γ) Prod.fst (fun _ => rfl) r

theorem nfd_same {r : RawChain (Dec hWin n)} (H : IsGood γ (forget r)) : beads γ (NFd γ r) = beads γ r := by
  have H' := (good_forget r).1 H
  have h1 : SameChain ((r.map (nd γ)).map (DBead.mk γ)) ((NFd γ r).map (DBead.mk γ)) := same_map _ (same_map _ (same_ord H'))
  have h2 : (r.map (nd γ)).map (DBead.mk γ) = r.map (DBead.mk γ) := by
    funext i
    unfold RawChain.map
    rcases hi : r i with _ | ⟨l, p⟩
    · rfl
    · have h3 := sc_of_good (f := Prod.fst) H' hi
      have h4 : DBead.mk γ (nd γ p) = DBead.mk γ p :=
        ((DBead.mk_eq_iff γ _ _).2 ⟨sc γ p.1, h3, by unfold nd; rw [ite_eq_left h3]⟩).symm
      simp only [Option.map_some, h4]
  rw [h2] at h1
  exact (Quotient.sound h1).symm

theorem forget_attach (p : RawChain HField × (ℕ → Fin n → Curve)) : forget (attach p) = p.1 := by
  funext i; simp [forget, attach, RawChain.map, Function.comp_def]

/-! ## Independent curves -/

/-- Families on a set of indices, extended by a constant. -/
def ext {O : ℕ → Prop} {Z : Type} [Inhabited Z] (d : {k // O k} → Z) (k : ℕ) : Z := if h : O k then d ⟨k, h⟩ else default

theorem measurable_ext {O : ℕ → Prop} {Z : Type} [Inhabited Z] [MeasurableSpace Z] : Measurable (ext : ({k // O k} → Z) → ℕ → Z) := by
  refine measurable_pi_iff.2 fun k => ?_
  by_cases h : O k
  · simp only [ext, h, dite_true]; exact measurable_pi_apply _
  · simp only [ext, h, dite_false]; exact measurable_const

theorem nd_pair {h : HField} (H : 0 < sc γ h) (c : Fin n → Curve) :
    nd γ (h, c) = (nn γ h, fun i => (c i).map (atInfinity (mulChart (((sc γ h)⁻¹ : ℝ) : ℂ)))) :=
  Prod.ext (nd_fst (h, c)) (nd_snd (p := (h, c)) H)

/-- A bead is read at the place `k`. -/
abbrev At (γ : ℝ) (r : RawChain HField) (k : ℕ) : Prop := ∃ i, Hit (ar γ) r k i

/-- The bead which is read at `k`. -/
def jt (r : RawChain HField) (k : {k // At γ r k}) : ℕ := k.2.choose

theorem jt_hit (r : RawChain HField) (k : {k // At γ r k}) : Hit (ar γ) r k.1 (jt r k) := k.2.choose_spec

theorem jt_inj (r : RawChain HField) : Function.Injective (jt (γ := γ) r) := fun k k' e =>
  Subtype.ext ((jt_hit r k).eq' (by have := jt_hit r k'; rwa [← e] at this))

/-- Its scale. -/
def st (r : RawChain HField) (k : {k // At γ r k}) : ℝ := sc γ (fieldAt r (jt r k))

theorem st_eq {r : RawChain HField} {k : {k // At γ r k}} {l : ℝ} {h : HField} (e : r (jt r k) = some (l, h)) : st r k = sc γ h := by
  unfold st fieldAt; rw [e]; rfl

theorem st_pos (r : RawChain HField) (k : {k // At γ r k}) : 0 < st r k := by
  have h1 := (jt_hit r k).1
  have h2 : 0 < sz (ar γ) r (jt r k) := by
    by_contra h0
    have := h1.1.trans h1.2
    rw [le_antisymm (not_lt.1 h0) zero_le, add_zero] at this
    exact lt_irrefl _ this
  obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 h1.isSome
  unfold sz at h2
  rw [e] at h2
  rw [st_eq e]; exact sc_of_ar h2

/-- The dilation of its curves. -/
def ph (r : RawChain HField) (k : {k // At γ r k}) (c : Fin n → Curve) (i : Fin n) : Curve :=
  (c i).map (atInfinity (mulChart (((st r k)⁻¹ : ℝ) : ℂ)))

theorem hit_attach (r : RawChain HField) (c : ℕ → Fin n → Curve) (k i : ℕ) :
    Hit (fun p : Dec hWin n => ar γ p.1) (attach (r, c)) k i ↔ Hit (ar γ) r k i := by
  have := hit_map (T := fun p : Dec hWin n => ar γ p.1) (T' := ar γ) Prod.fst (fun _ => rfl) (attach (r, c)) k i
  rw [← this, show RawChain.map Prod.fst (attach (r, c)) = r from forget_attach (r, c)]

/-- The normal form of a chain with curves: the normal form of the fields, with the curves in another order and dilated. -/
theorem nfd_attach (r : RawChain HField) (c : ℕ → Fin n → Curve) :
    NFd γ (attach (r, c)) = attach (NF γ r, ext (O := At γ r) fun k => ph r k (c (jt r k))) := by
  funext k
  show ((Ord (fun p : Dec hWin n => ar γ p.1) (attach (r, c))) k).map (fun p => (p.1, nd γ p.2)) =
    (((Ord (ar γ) r) k).map fun p => (p.1, nn γ p.2)).map _
  by_cases hk : At γ r k
  · have h1 := jt_hit r ⟨k, hk⟩
    rw [ord_hit ((hit_attach r c _ _).2 h1), ord_hit h1]
    obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 h1.1.isSome
    have h2 := st_pos r ⟨k, hk⟩
    have e2 := st_eq e
    rw [e2] at h2
    have e3 : attach (r, c) (jt r ⟨k, hk⟩) = some (l, h, c (jt r ⟨k, hk⟩)) := by simp [attach, e]
    have e4 : ext (O := At γ r) (fun k => ph r k (c (jt r k))) k = ph r ⟨k, hk⟩ (c (jt r ⟨k, hk⟩)) := dite_eq_left hk
    rw [e3, e]
    simp only [Option.map_some, nd_pair h2, e4]
    unfold ph
    rw [e2]
  · have h1 : ¬ ∃ i, Hit (fun p : Dec hWin n => ar γ p.1) (attach (r, c)) k i := fun ⟨i, hi⟩ => hk ⟨i, (hit_attach r c _ _).1 hi⟩
    rw [ord_not hk, ord_not h1]; rfl

/-- Only the curves at the places of the beads matter. -/
theorem attach_ext (r : RawChain HField) (c : ℕ → Fin n → Curve) :
    attach (NF γ r, c) = attach (NF γ r, ext (O := At γ r) fun k => id (c k.1)) := by
  funext k
  show (NF γ r k).map _ = (NF γ r k).map _
  by_cases hk : At γ r k
  · have : ext (O := At γ r) (fun k => id (c k.1)) k = c k := dite_eq_left hk
    simp only [this]
  · have : NF γ r k = none := by
      show ((Ord (ar γ) r) k).map _ = none
      rw [ord_not hk]; rfl
    rw [this]; rfl

variable {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ]

/-- For fixed fields: the normal form of the chain with independent curves has the law of the normal form with independent curves. -/
theorem fixed_law (hμ : Inv μ) (r : RawChain HField) :
    (Measure.infinitePi fun _ : ℕ => μ).map (fun c => NFd γ (attach (r, c))) =
      (Measure.infinitePi fun _ : ℕ => μ).map fun c => attach (NF γ r, c) := by
  have hφ : ∀ k : {k // At γ r k}, Measurable (ph (n := n) r k) := fun k => measurable_dilcs (inv_pos.2 (st_pos r k))
  have hA : Measurable fun d : {k // At γ r k} → Fin n → Curve => attach (NF γ r, ext (O := At γ r) d) :=
    S15O1.measurable_attach.comp (measurable_const.prodMk measurable_ext)
  have m1 : Measurable fun (c : ℕ → Fin n → Curve) (k : {k // At γ r k}) => ph r k (c (jt r k)) :=
    measurable_pi_iff.2 fun k => (hφ k).comp (measurable_pi_apply _)
  have m2 : Measurable fun (c : ℕ → Fin n → Curve) (k : {k // At γ r k}) => id (c k.1) := measurable_pi_iff.2 fun k => measurable_pi_apply _
  have a1 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => μ) hA m1
  have a2 := Measure.map_map (μ := Measure.infinitePi fun _ : ℕ => μ) hA m2
  rw [law_reindex (jt_inj r) hφ fun k => hμ _ (inv_pos.2 (st_pos r k))] at a1
  rw [law_reindex (O := {k // At γ r k}) (j := Subtype.val) (φ := fun _ => id) Subtype.val_injective (fun _ => measurable_id) fun _ => Measure.map_id] at a2
  rw [show (fun c : ℕ → Fin n → Curve => NFd γ (attach (r, c))) = _ from funext (nfd_attach r),
    show (fun c : ℕ → Fin n → Curve => attach (NF γ r, c)) = _ from funext (attach_ext r)]
  exact a1.symm.trans a2

/-- **The normal form of a chain with independent curves.** -/
theorem deco_law (hμ : Inv μ) (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] :
    (decorate ρ μ).map (NFd γ) = decorate (ρ.map (NF γ)) μ := by
  have : IsProbabilityMeasure (ρ.map (NF γ)) := (Measure.isProbabilityMeasure_map_iff (measurable_nf γ).aemeasurable).2 inferInstance
  have hat : Measurable (attach (U := hWin) (n := n)) := S15O1.measurable_attach
  have hN : Measurable fun q : RawChain HField × (ℕ → Fin n → Curve) => (NF γ q.1, q.2) := ((measurable_nf γ).comp measurable_fst).prodMk measurable_snd
  have e : (ρ.map (NF γ)).prod (Measure.infinitePi fun _ : ℕ => μ) = (ρ.prod (Measure.infinitePi fun _ : ℕ => μ)).map fun q => (NF γ q.1, q.2) := by
    have := Measure.map_prod_map ρ (Measure.infinitePi fun _ : ℕ => μ) (measurable_nf γ) measurable_id
    rw [Measure.map_id] at this
    exact this
  unfold decorate
  rw [asProb_eq μ, e, Measure.map_map (measurable_nfd γ) hat, Measure.map_map hat hN]
  ext B hB
  rw [Measure.map_apply ((measurable_nfd γ).comp hat) hB, Measure.map_apply (hat.comp hN) hB,
    Measure.prod_apply (((measurable_nfd γ).comp hat) hB), Measure.prod_apply ((hat.comp hN) hB)]
  refine lintegral_congr fun r => ?_
  have h1 := congrArg (fun m : Measure (RawChain (Dec hWin n)) => m B) (fixed_law (γ := γ) hμ r)
  have m1 : Measurable fun c : ℕ → Fin n → Curve => NFd γ (attach (r, c)) := ((measurable_nfd γ).comp hat).comp measurable_prodMk_left
  have m2 : Measurable fun c : ℕ → Fin n → Curve => attach (NF γ r, c) := hat.comp measurable_prodMk_left
  simp only [Measure.map_apply m1 hB, Measure.map_apply m2 hB] at h1
  exact h1

/-! ## Two representations -/

section two

omit [IsProbabilityMeasure μ] in
theorem map_forget (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] : (decorate ρ μ).map forget = ρ := by
  have hf : Measurable (forget : RawChain (Dec hWin n) → RawChain HField) := RawChain.measurable_map measurable_fst
  unfold decorate
  rw [Measure.map_map hf S15O1.measurable_attach, show (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → _) = Prod.fst from funext forget_attach,
    Measure.map_fst_prod, measure_univ, one_smul]

omit [IsProbabilityMeasure μ] in
/-- An almost sure property of the fields holds for the chain with curves. -/
theorem ae_forget {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] {p : RawChain HField → Prop} (h : ∀ᵐ r ∂ρ, p r) :
    ∀ᵐ r ∂decorate ρ μ, p (forget r) :=
  ae_of_ae_map (RawChain.measurable_map measurable_fst : Measurable (forget : RawChain (Dec hWin n) → RawChain HField)).aemeasurable
    ((map_forget (μ := μ) ρ).symm ▸ h)

instance (ρ : Measure (RawChain HField)) [IsProbabilityMeasure ρ] : IsProbabilityMeasure (decorate ρ μ) := by
  unfold decorate
  exact (Measure.isProbabilityMeasure_map_iff S15O1.measurable_attach.aemeasurable).2 inferInstance

variable {ρ ρ' : Measure (RawChain HField)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ρ'] (h : ρ.map (plainBeads γ) = ρ'.map (plainBeads γ))
  (hreg : ∀ᵐ r ∂ρ', IsGood γ r)
include h

theorem deco_eq (hμ : Inv μ) : (decorate ρ μ).map (NFd γ) = (decorate ρ' μ).map (NFd γ) := by
  rw [deco_law hμ, deco_law hμ, nf_law h]

end two

section joint

variable {w : ℝ} {R Y : Type} [MeasurableSpace R] [MeasurableSpace Y]

theorem deco_beads (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] (hμ : Inv μ)
    {ρ : Measure (RawChain HField)} [IsProbabilityMeasure ρ] (h : ρ.map (plainBeads γ) = wedge γ w) :
    (decorate ρ μ).map (beads γ) = (rawDecorated γ w μ).map (beads γ) := by
  have hg : ∀ᵐ r ∂rawWedge γ w, IsGood γ r := ae_good_wedge hγ hw
  have h1 := congrArg (Measure.map (beads γ)) (deco_eq (ρ := ρ) (ρ' := rawWedge γ w) h hμ)
  rw [Measure.map_map (measurable_beads γ n) (measurable_nfd γ), Measure.map_map (measurable_beads γ n) (measurable_nfd γ)] at h1
  have e1 : beads γ ∘ NFd γ =ᵐ[decorate ρ μ] beads γ :=
    (ae_forget (μ := μ) (ae_good (ρ := ρ) (ρ' := rawWedge γ w) h hg)).mono fun r hr => nfd_same hr
  have e2 : beads γ ∘ NFd γ =ᵐ[decorate (rawWedge γ w) μ] beads γ := (ae_forget (μ := μ) hg).mono fun r hr => nfd_same hr
  rw [Measure.map_congr e1, Measure.map_congr e2] at h1
  exact h1

/-- The list with its curves. -/
def dress (γ : ℝ) (out : R → RawChain HField) (q : R × (ℕ → Fin n → Curve)) : Chain (DBead γ n) := beads γ (attach (out q.1, q.2))

theorem measurable_dress {out : R → RawChain HField} (ho : Measurable out) : Measurable (dress (n := n) γ out) :=
  (measurable_beads γ n).comp (S15O1.measurable_attach.comp ((ho.comp measurable_fst).prodMk measurable_snd))

/-- **13.R with a condition.** -/
theorem joint_deco (hγ : γ ∈ Ioo 0 2) (hw : 0 < w) {μ : Measure (Fin n → Curve)} [IsProbabilityMeasure μ] (hμ : Inv μ)
    {D : Measure R} [IsProbabilityMeasure D] {out : R → RawChain HField} (ho : Measurable out) {e : R → Y} {α : Measure Y} [IsProbabilityMeasure α]
    (h : HasLawOn D (fun r => (e r, plainBeads γ (out r))) (α.prod (wedge γ w))) :
    HasLawOn (D.prod (Measure.infinitePi fun _ : ℕ => asProb μ)) (fun q => (e q.1, dress γ out q)) (α.prod ((rawDecorated γ w μ).map (beads γ))) := by
  have ha : AEMeasurable e D := measurable_fst.comp_aemeasurable h.1
  wlog he : Measurable e generalizing e
  · have h1 : e =ᵐ[D] ha.mk e := ha.ae_eq_mk
    have h2 : (fun r => (e r, plainBeads γ (out r))) =ᵐ[D] fun r => (ha.mk e r, plainBeads γ (out r)) := h1.mono fun r hr => by simp only [hr]
    have h3 := this (e := ha.mk e) ⟨h.1.congr h2, by rw [← Measure.map_congr h2]; exact h.2⟩ ha.measurable_mk.aemeasurable ha.measurable_mk
    have h4 : (fun q : R × (ℕ → Fin n → Curve) => (ha.mk e q.1, dress γ out q)) =ᵐ[D.prod (Measure.infinitePi fun _ : ℕ => asProb μ)]
        fun q => (e q.1, dress γ out q) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1] with q hq
      rw [hq]
    exact ⟨h3.1.congr h4, by rw [← Measure.map_congr h4]; exact h3.2⟩
  have hm : Measurable fun q : R × (ℕ → Fin n → Curve) => (e q.1, dress γ out q) := (he.comp measurable_fst).prodMk (measurable_dress ho)
  have hp := (measurable_plainBeads γ).comp ho
  have : IsProbabilityMeasure ((rawDecorated γ w μ).map (beads γ)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_beads γ n).aemeasurable).2 inferInstance
  refine ⟨hm.aemeasurable, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
  have h1 : ∀ C, MeasurableSet C → D (e ⁻¹' A ∩ (plainBeads γ ∘ out) ⁻¹' C) = α A * wedge γ w C := fun C hC => by
    have := congrArg (fun m : Measure (Y × Chain (Bead γ)) => m (A ×ˢ C)) h.2
    simp only [Measure.prod_prod] at this
    exact ((Measure.map_apply (f := fun r => (e r, plainBeads γ (out r))) (he.prodMk hp) (hA.prod hC)).symm.trans this)
  have h0 : D (e ⁻¹' A) = α A := by
    have := h1 univ MeasurableSet.univ
    rwa [measure_univ, mul_one, preimage_univ, inter_univ] at this
  rw [Measure.map_apply hm (hA.prod hB)]
  have hset : (fun q : R × (ℕ → Fin n → Curve) => (e q.1, dress γ out q)) ⁻¹' A ×ˢ B = ((e ⁻¹' A) ×ˢ univ) ∩ (dress γ out ⁻¹' B) := by
    ext q; simp
  by_cases h2 : α A = 0
  · rw [h2, zero_mul, hset]
    refine measure_mono_null inter_subset_left ?_
    rw [Measure.prod_prod, h0, h2, zero_mul]
  · have h2' : α A ≠ ⊤ := measure_ne_top _ _
    let D' : Measure R := (α A)⁻¹ • D.restrict (e ⁻¹' A)
    have pD : IsProbabilityMeasure D' := ⟨by
      show (α A)⁻¹ • (D.restrict (e ⁻¹' A)) univ = 1
      rw [Measure.restrict_apply_univ, h0, smul_eq_mul, ENNReal.inv_mul_cancel h2 h2']⟩
    have pρ : IsProbabilityMeasure (D'.map out) := (Measure.isProbabilityMeasure_map_iff ho.aemeasurable).2 inferInstance
    have h3 : (D'.map out).map (plainBeads γ) = wedge γ w := by
      rw [Measure.map_map (measurable_plainBeads γ) ho]
      ext C hC
      rw [Measure.map_apply hp hC]
      show (α A)⁻¹ • (D.restrict (e ⁻¹' A)) _ = _
      rw [Measure.restrict_apply (hp hC), inter_comm, h1 C hC, smul_eq_mul, ← mul_assoc, ENNReal.inv_mul_cancel h2 h2', one_mul]
    have h4 := congrArg (fun m : Measure (Chain (DBead γ n)) => m B) (deco_beads hγ hw hμ h3)
    have h5 : (decorate (D'.map out) μ).map (beads γ) = (D'.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).map (dress γ out) := by
      have := Measure.map_prod_map D' (Measure.infinitePi fun _ : ℕ => asProb μ) ho measurable_id
      rw [Measure.map_id] at this
      unfold decorate
      rw [this, Measure.map_map (measurable_beads γ n) S15O1.measurable_attach,
        Measure.map_map ((measurable_beads γ n).comp S15O1.measurable_attach) (ho.prodMap measurable_id)]
      rfl
    have h6 : D'.prod (Measure.infinitePi fun _ : ℕ => asProb μ) =
        (α A)⁻¹ • (D.prod (Measure.infinitePi fun _ : ℕ => asProb μ)).restrict ((e ⁻¹' A) ×ˢ univ) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, ← Measure.prod_smul_left]
    simp only [h5, h6] at h4
    rw [← h4, Measure.map_apply (measurable_dress ho) hB, Measure.smul_apply, Measure.restrict_apply (measurable_dress ho hB), smul_eq_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel h2 h2', one_mul, hset, inter_comm]

end joint

end MoT.S28C5.Dc
