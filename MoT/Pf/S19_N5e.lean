import IGBlueprint.S32Contour
import MoT.SrfOpen
import MoT.Pf.S19_N5c
import MoT.Sk03JoinB

/-!
# Node 19.N19.5, helper: area and bank length of a bead as measurable functions of the bead

A bead is a decorated field modulo dilations. The quantum area and the total length of a bank are dilation invariant only
for good fields, so the functions on beads are defined as essential infima over the dilations. They are exactly invariant
and measurable, and they agree with area and length for the fields whose readings behave under charts.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5e
open MoT MoT.Anc MoT.Pf.S19_N5c

/-! ### Area and length of a field are measurable -/

lemma flat0 : FlatEdge hWin {0}ᶜ :=
  ⟨isOpen_compl_singleton, fun _ _ => ⟨1, one_pos, by rw [inter_comm]; rfl⟩⟩

lemma bankTotal_eq (γ : ℝ) (h : HField) (s : Side) : bankTotal γ h s = qLen γ h {x | 0 < s.sign * x} := by
  unfold bankTotal bankLen
  rw [Measure.restrict_apply_univ, Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
  rfl

lemma measurable_bankTotal {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) :
    Measurable fun q : Dec hWin 1 => bankTotal γ q.1 s := by
  have h1 : Measurable (edgeLen γ {0}ᶜ : HField → Measure ℝ) := (MoT.Sk03.lem3_1 hγ).2.2.2.1 hWin {0}ᶜ flat0
  have h2 : (qLen γ : HField → Measure ℝ) = edgeLen γ {0}ᶜ :=
    funext fun h => (edgeLen_half γ _ h).symm
  have h3 : Measurable (qLen γ : HField → Measure ℝ) := h2 ▸ h1
  have h4 : Measurable fun h : HField => bankTotal γ h s := by
    simp only [bankTotal_eq]
    exact (Measure.measurable_coe (measurableSet_lt measurable_const (measurable_const_mul _))).comp h3
  exact Measurable.comp (g := fun h : HField => bankTotal γ h s) h4 measurable_fst

lemma measurable_area {γ : ℝ} (hγ : γ ∈ Ioo 0 2) :
    Measurable fun q : Dec hWin 1 => qArea γ q.1 univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp (((MoT.Sk03.lem3_1 hγ).2.2.1 hWin).comp measurable_fst)

/-! ### Dilations -/

/-- The dilation of a decorated field by `exp t`. -/
def dil (γ : ℝ) (t : ℝ) (q : Dec hWin 1) : Dec hWin 1 := mulDec γ (Real.exp t : ℂ) q

lemma dil_dil (γ s t : ℝ) (q : Dec hWin 1) : dil γ t (dil γ s q) = dil γ (s + t) q := by
  have h0 : ∀ u : ℝ, (Real.exp u : ℂ) ≠ 0 := fun u => Complex.ofReal_ne_zero.2 (Real.exp_pos u).ne'
  unfold dil
  rw [mulDec_mul γ (h0 s) (h0 t) (conf_mul_half (Real.exp_pos s)) (conf_mul_half (Real.exp_pos t)),
    Real.exp_add, Complex.ofReal_mul]

lemma measurable_dil (γ : ℝ) : Measurable fun x : ℝ × Dec hWin 1 => dil γ x.1 x.2 := measurable_act γ

lemma measurable_dil_swap (γ : ℝ) : Measurable fun p : Dec hWin 1 × ℝ => dil γ p.2 p.1 :=
  Measurable.comp (g := fun x : ℝ × Dec hWin 1 => dil γ x.1 x.2) (f := Prod.swap) (measurable_dil γ)
    measurable_swap

lemma sameDisk_dil (γ t : ℝ) (q : Dec hWin 1) : SameDisk γ q (dil γ t q) :=
  ⟨Real.exp t, Real.exp_pos t, rfl⟩

lemma mk_dil (γ t : ℝ) (q : Dec hWin 1) : DBead.mk γ (dil γ t q) = DBead.mk γ q :=
  (Quot.sound (sameDisk_dil γ t q)).symm

/-! ### The essential infimum over the dilations -/

lemma essInf_lt_iff_measure (g : ℝ → ℝ≥0∞) (c : ℝ≥0∞) :
    essInf g volume < c ↔ volume {t | g t < c} ≠ 0 := by
  constructor
  · intro h h0
    refine h.not_ge (le_essInf_of_ae_le c ?_)
    rw [Filter.EventuallyLE, ae_iff]
    simpa only [not_le] using h0
  · intro h
    by_contra hc
    rw [not_lt] at hc
    refine h (measure_mono_null (fun t ht => ?_) (ae_iff.1 (ae_essInf_le (f := g) (μ := volume))))
    exact fun h' => (lt_irrefl c) ((hc.trans h').trans_lt ht)

def dilInf (γ : ℝ) (f : Dec hWin 1 → ℝ≥0∞) (q : Dec hWin 1) : ℝ≥0∞ :=
  essInf (fun t : ℝ => f (dil γ t q)) volume

lemma measurable_dilInf (γ : ℝ) {f : Dec hWin 1 → ℝ≥0∞} (hf : Measurable f) : Measurable (dilInf γ f) := by
  refine measurable_of_Iio fun c => ?_
  have hS : MeasurableSet {p : Dec hWin 1 × ℝ | f (dil γ p.2 p.1) < c} :=
    measurableSet_lt (Measurable.comp (g := f) hf (measurable_dil_swap γ)) measurable_const
  have h1 : dilInf γ f ⁻¹' Iio c =
      {q | volume (Prod.mk q ⁻¹' {p : Dec hWin 1 × ℝ | f (dil γ p.2 p.1) < c}) ≠ 0} := by
    ext q
    exact essInf_lt_iff_measure _ c
  rw [h1]
  exact ((measurable_measure_prodMk_left hS) (measurableSet_singleton 0)).compl

lemma dilInf_dil (γ : ℝ) (f : Dec hWin 1 → ℝ≥0∞) (s : ℝ) (q : Dec hWin 1) :
    dilInf γ f (dil γ s q) = dilInf γ f q := by
  unfold dilInf
  simp only [dil_dil]
  have h1 : Filter.map (fun t : ℝ => s + t) (ae volume) = ae (volume : Measure ℝ) := by
    have h := (MeasurableEquiv.addLeft s).map_ae (volume : Measure ℝ)
    rw [MeasurableEquiv.coe_addLeft, map_add_left_eq_self] at h
    exact h
  show liminf ((fun t => f (dil γ t q)) ∘ fun t => s + t) (ae volume) =
    liminf (fun t => f (dil γ t q)) (ae volume)
  rw [Filter.liminf_comp, h1]

lemma dilInf_same (γ : ℝ) (f : Dec hWin 1 → ℝ≥0∞) {p q : Dec hWin 1} (h : SameDisk γ p q) :
    dilInf γ f p = dilInf γ f q := by
  obtain ⟨t, rfl⟩ := (sameDisk_iff γ p q).1 h
  exact (dilInf_dil γ f t p).symm

def liftInf (γ : ℝ) (f : Dec hWin 1 → ℝ≥0∞) : DBead γ 1 → ℝ≥0∞ :=
  Quot.lift (dilInf γ f) fun _ _ h => dilInf_same γ f h

lemma liftInf_mk (γ : ℝ) (f : Dec hWin 1 → ℝ≥0∞) (q : Dec hWin 1) : liftInf γ f (DBead.mk γ q) = dilInf γ f q := rfl

lemma measurable_liftInf (γ : ℝ) {f : Dec hWin 1 → ℝ≥0∞} (hf : Measurable f) : Measurable (liftInf γ f) := by
  intro B hB
  show MeasurableSet (Quot.mk (SameDisk γ (n := 1)) ⁻¹' (liftInf γ f ⁻¹' B))
  exact measurable_dilInf γ hf hB

lemma dilInf_const (γ : ℝ) {f : Dec hWin 1 → ℝ≥0∞} {q : Dec hWin 1} {c : ℝ≥0∞} (h : ∀ t, f (dil γ t q) = c) :
    dilInf γ f q = c := by
  unfold dilInf
  simp only [h]
  exact essInf_const c (NeZero.ne _)

/-- The area of a bead. -/
def beadArea (γ : ℝ) : DBead γ 1 → ℝ≥0∞ := liftInf γ fun q => qArea γ q.1 univ

/-- The total length of the bank `s` of a bead. -/
def beadBank (γ : ℝ) (s : Side) : DBead γ 1 → ℝ≥0∞ := liftInf γ fun q => bankTotal γ q.1 s

lemma measurable_beadArea {γ : ℝ} (hγ : γ ∈ Ioo 0 2) : Measurable (beadArea γ) :=
  measurable_liftInf γ (measurable_area hγ)

lemma measurable_beadBank {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) : Measurable (beadBank γ s) :=
  measurable_liftInf γ (measurable_bankTotal hγ s)

/-! ### Good fields: the bank length does not see dilations -/

/-- Almost every dilate of `q` has the bank length of the bead. -/
def Good (γ : ℝ) (s : Side) (q : Dec hWin 1) : Prop :=
  ∀ᵐ t : ℝ, bankTotal γ (dil γ t q).1 s = beadBank γ s (DBead.mk γ q)

lemma measurableSet_good {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) : MeasurableSet {q | Good γ s q} := by
  have hS : MeasurableSet {p : Dec hWin 1 × ℝ |
      bankTotal γ (dil γ p.2 p.1).1 s ≠ beadBank γ s (DBead.mk γ p.1)} :=
    (measurableSet_eq_fun (Measurable.comp (g := fun q : Dec hWin 1 => bankTotal γ q.1 s)
        (measurable_bankTotal hγ s) (measurable_dil_swap γ))
      (Measurable.comp (g := fun q : Dec hWin 1 => beadBank γ s (DBead.mk γ q))
        (Measurable.comp (g := beadBank γ s) (measurable_beadBank hγ s) (DBead.measurable_mk γ 1))
        measurable_fst)).compl
  have h1 : {q | Good γ s q} = {q | volume (Prod.mk q ⁻¹' {p : Dec hWin 1 × ℝ |
      bankTotal γ (dil γ p.2 p.1).1 s ≠ beadBank γ s (DBead.mk γ p.1)}) = 0} := by
    ext q
    exact ae_iff
  rw [h1]
  exact (measurable_measure_prodMk_left hS) (measurableSet_singleton 0)

lemma bankTotal_dil {γ : ℝ} {q : Dec hWin 1} (hq : LengthReadings γ q.1) (s : Side) (t : ℝ) :
    bankTotal γ (dil γ t q).1 s = bankTotal γ q.1 s := by
  set a := Real.exp t with ha
  have ha0 : 0 < a := Real.exp_pos t
  have hsign : s.sign ≠ 0 := by cases s <;> norm_num [Side.sign]
  set B : Set ℝ := {x | 0 < s.sign * x} with hB
  have hBI : B ⊆ {0}ᶜ := fun x hx h0 => by
    rw [mem_singleton_iff] at h0
    rw [hB, mem_setOf_eq, h0, mul_zero] at hx
    exact lt_irrefl _ hx
  have hBm : MeasurableSet B := measurableSet_lt measurable_const (measurable_const_mul _)
  have h1 := hq.chart (mulChart (a : ℂ)) (conf_mul_half ha0) {0}ᶜ isOpen_compl_singleton (fun x => a * x)
    (fun x hx => ⟨mul_ne_zero ha0.ne' hx, by
      have h2 : Continuous (mulChart (a : ℂ)) := continuous_const.mul continuous_id
      have h3 : mulChart (a : ℂ) x = ((a * x : ℝ) : ℂ) := by simp [mulChart]
      rw [← h3]
      exact (h2.tendsto _).mono_left nhdsWithin_le_nhds⟩) B hBI hBm
  have h4 : (fun x : ℝ => a * x) '' B = B := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      show 0 < s.sign * (a * x)
      rw [mul_left_comm]
      exact mul_pos ha0 hx
    · intro hy
      refine ⟨a⁻¹ * y, ?_, mul_inv_cancel_left₀ ha0.ne' y⟩
      show 0 < s.sign * (a⁻¹ * y)
      rw [mul_left_comm]
      exact mul_pos (inv_pos.2 ha0) hy
  rw [bankTotal_eq, bankTotal_eq]
  show qLenOn γ {0}ᶜ (chg γ hWin (mulChart (a : ℂ)) q.1) B = qLen γ q.1 B
  rw [h1, h4]

lemma beadBank_of_readings {γ : ℝ} {q : Dec hWin 1} (hq : LengthReadings γ q.1) (s : Side) :
    beadBank γ s (DBead.mk γ q) = bankTotal γ q.1 s := by
  show dilInf γ (fun q => bankTotal γ q.1 s) q = bankTotal γ q.1 s
  exact dilInf_const γ (f := fun q => bankTotal γ q.1 s) (q := q) (c := bankTotal γ q.1 s)
    fun t => bankTotal_dil hq s t

lemma good_of_readings {γ : ℝ} {q : Dec hWin 1} (hq : LengthReadings γ q.1) (s : Side) : Good γ s q :=
  Eventually.of_forall fun t => (bankTotal_dil hq s t).trans (beadBank_of_readings hq s).symm

lemma good_dil {γ : ℝ} {s : Side} {q : Dec hWin 1} (hq : Good γ s q) (u : ℝ) : Good γ s (dil γ u q) := by
  unfold Good at hq ⊢
  have h := (measurePreserving_add_left (volume : Measure ℝ) u).quasiMeasurePreserving.ae hq
  filter_upwards [h] with t ht
  rw [dil_dil, mk_dil]
  exact ht

/-! ### Measurability over an optional entry -/

lemma measurable_option_getD {Y : Type} [MeasurableSpace Y] (d : Y) : Measurable fun o : Option Y => o.getD d := by
  intro A hA
  have h1 : (fun o : Option Y => o.getD d) ⁻¹' A = some '' A ∪ (if d ∈ A then {none} else ∅) := by
    ext o
    cases o <;> by_cases hd : d ∈ A <;> simp [hd]
  rw [h1]
  refine MeasurableSet.union (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)) ?_
  split
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

lemma measurable_option_elim {Z Y W : Type} [MeasurableSpace Z] [MeasurableSpace Y] [Nonempty Y] [MeasurableSpace W]
    {f : Z → Option Y} (hf : Measurable f) {ψ : Z × Y → W} (hψ : Measurable ψ) (w0 : W) :
    Measurable fun z => (f z).elim w0 (fun y => ψ (z, y)) := by
  obtain ⟨d⟩ := ‹Nonempty Y›
  have h1 : (fun z => (f z).elim w0 (fun y => ψ (z, y))) =
      fun z => if f z ∈ ({none} : Set (Option Y)) then w0 else ψ (z, (f z).getD d) := by
    funext z
    cases h : f z <;> simp [h]
  rw [h1]
  have hn : MeasurableSet ({none} : Set (Option Y)) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  exact Measurable.ite (hf hn) measurable_const
    (hψ.comp (measurable_id.prodMk ((measurable_option_getD d).comp hf)))

end MoT.Pf.S19_N5e
