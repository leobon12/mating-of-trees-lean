import MoT.Pf.S19_N5b
import MoT.Pf.S19_N5g
import MoT.Pf.S19_N19_3
import MoT.Pf.S19_N5r
import MoT.Pf.S17_N17_3
import MoT.Pf.S19_N19_3w
import MoT.Pf.S19_mainA

/-!
# Node 19.N19.5, helper: one Borel function of a bead, for all times

Inside a bead the shifted length process agrees almost everywhere with the reading of the bead. So it is almost
everywhere the tangent of the limit of the averages of the arctangent of the reading over short intervals, which is a
function of the class of the decorated bead and of the local time; no continuity of the process is used.  A standard
Borel argument gives a Borel function at one time, and the equality of the laws of the halves at all times gives the same
function at every time.

The open inputs are the statements on the fixed time halves, on the reading of a bead, and Theorem 17.1, which the proof
of the statement on the blocks takes as a premise.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5h

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g

/-! ### Properties of all beads of a chain -/

/-- All beads of the chain have the property `P`. -/
def AllD {γ : ℝ} (P : DBead γ 1 → Prop) : Chain (DBead γ 1) → Prop :=
  Quotient.lift (fun r : RawChain (DBead γ 1) => ∀ n x, r n = some x → P x.2) fun r s h => by
    have key : ∀ r s : RawChain (DBead γ 1), SameChain r s → (∀ n x, r n = some x → P x.2) →
        ∀ n x, s n = some x → P x.2 := by
      rintro r s ⟨e, h1, -⟩ hr n x hn
      have hs : (s n).isSome := by rw [hn]; rfl
      set m := e.symm ⟨n, hs⟩ with hm
      have h3 := h1 m
      have h4 : e m = ⟨n, hs⟩ := by rw [hm, e.apply_symm_apply]
      have h5 : (s (e m)).get (e m).2 = x := by
        refine Option.get_of_eq_some _ ?_
        rw [h4]
        exact hn
      rw [h5] at h3
      rw [← h3]
      exact hr m.1 _ (Option.some_get m.2).symm
    exact propext ⟨key r s h, key s r (SameChain.symm h)⟩

lemma allD_beads {γ : ℝ} (P : DBead γ 1 → Prop) (r : RawChain (Dec hWin 1)) :
    AllD P (beads γ r) ↔ ∀ n l q, r n = some (l, q) → P (DBead.mk γ q) := by
  change (∀ n x, (r n).map (fun p => (p.1, DBead.mk γ p.2)) = some x → P x.2) ↔ _
  constructor
  · intro h n l q hn
    exact h n (l, DBead.mk γ q) (by rw [hn]; rfl)
  · intro h n x hx
    obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 hx
    exact h n p.1 p.2 hp

lemma measurableSet_allD {γ : ℝ} {P : DBead γ 1 → Prop} (hP : MeasurableSet {d | P d}) :
    MeasurableSet {c | AllD P c} := by
  change MeasurableSet {r : RawChain (DBead γ 1) | ∀ n x, r n = some x → P x.2}
  have h : {r : RawChain (DBead γ 1) | ∀ n x, r n = some x → P x.2} =
      ⋂ n, (fun r : RawChain (DBead γ 1) => r n) ⁻¹' (some '' {x : ℝ × DBead γ 1 | ¬ P x.2})ᶜ := by
    ext r
    simp only [mem_setOf_eq, mem_iInter, mem_preimage, mem_compl_iff, mem_image, not_exists, not_and]
    constructor
    · intro h n x hx hxr
      exact hx (h n x hxr.symm)
    · intro h n x hx
      by_contra hc
      exact h n x hc hx.symm
  rw [h]
  refine MeasurableSet.iInter fun n => measurable_pi_apply n (MeasurableSet.compl ?_)
  exact MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, (measurable_snd hP).compl, rfl⟩)

/-- A property of the beads, seen through the law of the chain. -/
lemma ae_allD {γ : ℝ} {P : DBead γ 1 → Prop} (hP : MeasurableSet {d | P d}) {μ : Measure Z0}
    {R : Z0 → RawChain (Dec hWin 1)} (hR : Measurable R) (hlaw : μ.map (fun z => beads γ (R z)) = halfLaw γ) :
    (∀ᵐ z ∂μ, ∀ n l q, R z n = some (l, q) → P (DBead.mk γ q)) ↔ ∀ᵐ c ∂halfLaw γ, AllD P c := by
  have hm : AEMeasurable (fun z => beads γ (R z)) μ := ((measurable_beads γ 1).comp hR).aemeasurable
  rw [← hlaw, ae_map_iff hm (measurableSet_allD hP)]
  exact eventually_congr (Eventually.of_forall fun z => (allD_beads P (R z)).symm)

/-! ### Good beads -/

lemma dil_zero' (γ : ℝ) (q : Dec hWin 1) : dil γ 0 q = q := by
  unfold dil
  rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]

/-- The bank length of the bead is read correctly at almost every dilation. -/
def GoodD (γ : ℝ) (s : Side) : DBead γ 1 → Prop :=
  Quot.lift (Good γ s) fun p q h => by
    obtain ⟨t, rfl⟩ := (MoT.Pf.S19_N5c.sameDisk_iff γ p q).1 h
    refine propext ⟨fun hp => good_dil hp t, fun hq => ?_⟩
    have h := good_dil hq (-t)
    change Good γ s (dil γ (-t) (dil γ t p)) at h
    rwa [dil_dil, add_neg_cancel, dil_zero'] at h

lemma measurableSet_goodD {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) : MeasurableSet {d | GoodD γ s d} :=
  measurableSet_good hγ s

lemma measurable_attach1 : Measurable (attach (U := hWin) (n := 1)) := by
  refine measurable_pi_iff.2 fun i => ?_
  have hs : Measurable (some : ℝ × Dec hWin 1 → Option (ℝ × Dec hWin 1)) := by
    refine measurable_generateFrom ?_
    rintro B (rfl | ⟨A, hA, rfl⟩)
    · have : (some : ℝ × Dec hWin 1 → Option (ℝ × Dec hWin 1)) ⁻¹' {none} = ∅ := by
        ext x
        simp
      rw [this]
      exact MeasurableSet.empty
    · rwa [Set.preimage_image_eq _ (Option.some_injective _)]
  have hψ : Measurable fun x : (RawChain (Fld hWin) × (ℕ → Fin 1 → Curve)) × (ℝ × Fld hWin) =>
      some ((x.2.1, x.2.2, x.1.2 i) : ℝ × Dec hWin 1) :=
    hs.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).prodMk
      ((measurable_pi_apply i).comp (measurable_snd.comp measurable_fst))))
  have h := measurable_option_elim (f := fun p : RawChain (Fld hWin) × (ℕ → Fin 1 → Curve) => p.1 i)
    ((measurable_pi_apply i).comp measurable_fst) hψ none
  have he : (fun p : RawChain (Fld hWin) × (ℕ → Fin 1 → Curve) => attach p i) =
      fun p => (p.1 i).elim none fun y => some (y.1, y.2, p.2 i) := by
    funext p
    unfold attach
    cases p.1 i <;> rfl
  rw [he]
  exact h

lemma ae_goodD {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (s : Side) : ∀ᵐ c ∂halfLaw γ, AllD (GoodD γ s) c := by
  have hW : (0 : ℝ) < 2 - γ ^ 2 / 2 := by
    have h1 := hγ.1
    have h2 := hγ.2
    nlinarith
  have hms := measurableSet_allD (measurableSet_goodD hγ s)
  unfold halfLaw
  rw [ae_map_iff (measurable_beads γ 1).aemeasurable hms]
  unfold rawDecorated
  set μ := (rawWedge γ (2 - γ ^ 2 / 2)).prod (Measure.infinitePi fun _ : ℕ => asProb (fillLaw γ)) with hμ
  have hatt : AEMeasurable (attach (U := hWin) (n := 1)) μ := measurable_attach1.aemeasurable
  have hms' : MeasurableSet {r : RawChain (Dec hWin 1) | AllD (GoodD γ s) (beads γ r)} := measurable_beads γ 1 hms
  rw [ae_map_iff hatt hms']
  have h := (Measure.quasiMeasurePreserving_fst (μ := rawWedge γ (2 - γ ^ 2 / 2))
    (ν := Measure.infinitePi fun _ : ℕ => asProb (fillLaw γ))).ae
    (ae_wedge_area_length (γ := γ) (W := 2 - γ ^ 2 / 2) hγ hW)
  filter_upwards [h] with p hp
  rw [allD_beads]
  intro n l q hn
  change (p.1 n).map (fun x => (x.1, x.2, p.2 n)) = some (l, q) at hn
  obtain ⟨x, hx, hxq⟩ := Option.map_eq_some_iff.1 hn
  obtain ⟨-, hL, -⟩ := hp n x.1 x.2 hx
  have hq : q.1 = x.2 := by
    have := congrArg (fun y : ℝ × Dec hWin 1 => y.2.1) hxq
    exact this.symm
  exact good_of_readings (q := q) (hq ▸ hL) s

/-! ### One Borel function -/

/-- The decorated bead in the entry `n`. -/
def pn (R : Z0 → RawChain (Dec hWin 1)) (n : ℕ) (z : Z0) : Dec hWin 1 := (R z n).elim (0, fun _ => default) Prod.snd

lemma pn_of {R : Z0 → RawChain (Dec hWin 1)} {n : ℕ} {z : Z0} {l : ℝ} {q : Dec hWin 1} (h : R z n = some (l, q)) :
    pn R n z = q := by
  unfold pn
  rw [h]
  rfl

lemma measurable_pn {R : Z0 → RawChain (Dec hWin 1)} (hR : Measurable R) (n : ℕ) : Measurable (pn R n) :=
  measurable_option_elim ((measurable_pi_apply n).comp hR) (ψ := fun p : Z0 × (ℝ × Dec hWin 1) => p.2.2)
    (measurable_snd.comp measurable_snd) _

/-- The local times of the present blocks. -/
def Aset (γ : ℝ) (R : Z0 → RawChain (Dec hWin 1)) (n : ℕ) : Set (Z0 × ℝ) :=
  {y | (R y.1 n).isSome ∧ 0 < y.2 ∧ ENNReal.ofReal y.2 < beadArea γ (DBead.mk γ (pn R n y.1))}

lemma measurableSet_Aset {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {R : Z0 → RawChain (Dec hWin 1)} (hR : Measurable R) (n : ℕ) :
    MeasurableSet (Aset γ R n) := by
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact ((measurable_pi_apply n).comp (hR.comp measurable_fst)) |>
      fun h => h (show MeasurableSet {o : Option (ℝ × Dec hWin 1) | o.isSome} by
        have : {o : Option (ℝ × Dec hWin 1) | o.isSome} = {none}ᶜ := by
          ext o
          simp [Option.isSome_iff_ne_none]
        rw [this]
        exact (MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)).compl)
  · exact measurableSet_lt measurable_const measurable_snd
  · exact measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
      ((measurable_beadArea hγ).comp ((DBead.measurable_mk γ 1).comp ((measurable_pn hR n).comp measurable_fst)))

/-- The measure on entries, points and local times of the blocks. -/
def mh (γ : ℝ) (R : Z0 → RawChain (Dec hWin 1)) : Measure (ℕ × (Z0 × ℝ)) :=
  Measure.sum fun n => (((m0 γ).prod volume).restrict (Aset γ R n)).map (Prod.mk n)

lemma ae_mh {γ : ℝ} {R : Z0 → RawChain (Dec hWin 1)} (hγ : γ ∈ Ioo 0 2) (hR : Measurable R)
    {Q : ℕ × (Z0 × ℝ) → Prop} (h : ∀ᵐ z ∂m0 γ, ∀ n w, (z, w) ∈ Aset γ R n → Q (n, (z, w))) :
    ∀ᵐ y ∂mh γ R, Q y := by
  rw [mh, Measure.ae_sum_iff]
  intro n
  rw [(measurableEmbedding_prodMk_left n).ae_map_iff, ae_restrict_iff' (measurableSet_Aset hγ hR n)]
  have h1 := (Measure.quasiMeasurePreserving_fst (μ := m0 γ) (ν := (volume : Measure ℝ))).ae h
  filter_upwards [h1] with y hy hmem
  exact hy n y.2 hmem

/-- The decorated bead and the local time. -/
def PU (R : Z0 → RawChain (Dec hWin 1)) (y : ℕ × (Z0 × ℝ)) : Dec hWin 1 × ℝ := (pn R y.1 y.2.1, y.2.2)

lemma measurable_PU {R : Z0 → RawChain (Dec hWin 1)} (hR : Measurable R) : Measurable (PU R) := by
  refine measurable_from_prod_countable_right fun n => ?_
  exact ((measurable_pn hR n).comp measurable_fst).prodMk measurable_snd

lemma mh_null {γ : ℝ} {R : Z0 → RawChain (Dec hWin 1)} {B : Set (Dec hWin 1 × ℝ)} (hR : Measurable R)
    (hB : MeasurableSet B) :
    mh γ R (PU R ⁻¹' B) = 0 ↔ ∀ n, ((m0 γ).prod volume) (Prod.mk n ⁻¹' (PU R ⁻¹' B) ∩ Aset γ R n) = 0 := by
  have hS := measurable_PU hR hB
  rw [mh, Measure.sum_apply _ hS, ENNReal.tsum_eq_zero]
  refine forall_congr' fun n => ?_
  rw [Measure.map_apply measurable_prodMk_left hS, Measure.restrict_apply (measurable_prodMk_left hS)]

/-- The length of the set of local times of a decorated bead which lie in `B`. -/
def phi (γ : ℝ) (B : Set (Dec hWin 1 × ℝ)) (q : Dec hWin 1) : ℝ≥0∞ :=
  volume {w : ℝ | (q, w) ∈ B ∧ 0 < w ∧ ENNReal.ofReal w < beadArea γ (DBead.mk γ q)}

lemma measurable_phi {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {B : Set (Dec hWin 1 × ℝ)} (hB : MeasurableSet B) :
    Measurable (phi γ B) := by
  have hS : MeasurableSet {p : Dec hWin 1 × ℝ | p ∈ B ∧ 0 < p.2 ∧
      ENNReal.ofReal p.2 < beadArea γ (DBead.mk γ p.1)} :=
    hB.inter ((measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
        ((measurable_beadArea hγ).comp ((DBead.measurable_mk γ 1).comp measurable_fst))))
  exact measurable_measure_prodMk_left hS

lemma mh_null_iff {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {R : Z0 → RawChain (Dec hWin 1)} (hR : Measurable R)
    {B : Set (Dec hWin 1 × ℝ)} (hB : MeasurableSet B) [SFinite (m0 γ)] :
    mh γ R (PU R ⁻¹' B) = 0 ↔ ∀ᵐ z ∂m0 γ, ∀ n l q, R z n = some (l, q) → phi γ B q = 0 := by
  have hS := measurable_PU hR hB
  rw [mh_null hR hB]
  have h1 : ∀ n, ((m0 γ).prod volume) (Prod.mk n ⁻¹' (PU R ⁻¹' B) ∩ Aset γ R n) = 0 ↔
      ∀ᵐ z ∂m0 γ, ∀ l q, R z n = some (l, q) → phi γ B q = 0 := by
    intro n
    have hm : MeasurableSet (Prod.mk n ⁻¹' (PU R ⁻¹' B) ∩ Aset γ R n) :=
      (measurable_prodMk_left hS).inter (measurableSet_Aset hγ hR n)
    rw [Measure.measure_prod_null hm]
    refine eventually_congr (Eventually.of_forall fun z => ?_)
    show volume (Prod.mk z ⁻¹' (Prod.mk n ⁻¹' (PU R ⁻¹' B) ∩ Aset γ R n)) = 0 ↔ _
    cases hz : R z n with
    | none =>
      have h : Prod.mk z ⁻¹' (Prod.mk n ⁻¹' (PU R ⁻¹' B) ∩ Aset γ R n) = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun w hw => ?_
        have := hw.2.1
        rw [hz] at this
        exact Bool.false_ne_true this
      rw [h, measure_empty]
      simp
    | some x =>
      have h : Prod.mk z ⁻¹' (Prod.mk n ⁻¹' (PU R ⁻¹' B) ∩ Aset γ R n) =
          {w : ℝ | (x.2, w) ∈ B ∧ 0 < w ∧ ENNReal.ofReal w < beadArea γ (DBead.mk γ x.2)} := by
        ext w
        have hp : pn R n z = x.2 := pn_of (l := x.1) hz
        simp only [mem_preimage, mem_inter_iff, Aset, PU, mem_setOf_eq, hp, hz, Option.isSome_some, true_and]
      rw [h]
      constructor
      · intro h0 l q hlq
        rw [Option.some.injEq] at hlq
        rw [hlq] at h0
        exact h0
      · intro h0
        exact h0 x.1 x.2 rfl
  rw [forall_congr' h1, ← ae_all_iff]

/-! ### A function of the local time, read back from its averages -/

/-- The local times of a bead. -/
def life (γ : ℝ) (d : DBead γ 1) : Set ℝ := {v | 0 < v ∧ ENNReal.ofReal v < beadArea γ d}

lemma measurableSet_life (γ : ℝ) (d : DBead γ 1) : MeasurableSet (life γ d) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- The tangent of the limit of the averages of the arctangent of `g` over short intervals, inside the bead. -/
def avgv (γ : ℝ) (d : DBead γ 1) (g : ℝ → ℝ) (w : ℝ) : ℝ :=
  Real.tan (liminf (fun k : ℕ => ⨍ v in Metric.closedBall w (1 / ((k : ℝ) + 1)),
    (life γ d).indicator (fun v => Real.arctan (g v)) v) atTop)

lemma avgv_congr {γ : ℝ} {d : DBead γ 1} {g g' : ℝ → ℝ} (h : ∀ᵐ v : ℝ, v ∈ life γ d → g v = g' v) (w : ℝ) :
    avgv γ d g w = avgv γ d g' w := by
  have he : (life γ d).indicator (fun v => Real.arctan (g v)) =ᵐ[volume]
      (life γ d).indicator (fun v => Real.arctan (g' v)) := by
    filter_upwards [h] with v hv
    by_cases hvI : v ∈ life γ d
    · simp only [indicator_of_mem hvI, hv hvI]
    · simp only [indicator_of_notMem hvI]
  unfold avgv
  simp only [average_congr (ae_restrict_of_ae he)]

lemma ae_avgv {γ : ℝ} {d : DBead γ 1} {g : ℝ → ℝ} (hg : Measurable g) :
    ∀ᵐ w : ℝ, w ∈ life γ d → avgv γ d g w = g w := by
  set G : ℝ → ℝ := (life γ d).indicator (fun v => Real.arctan (g v)) with hG
  have hGm : Measurable G := (Real.continuous_arctan.measurable.comp hg).indicator (measurableSet_life γ d)
  have hGl : LocallyIntegrable G volume := by
    refine (locallyIntegrable_const (Real.pi / 2)).mono hGm.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume) hGl 1] with w hw hmem
  have hδ : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity⟩
  have h := hw (fun _ => w) _ hδ (Eventually.of_forall fun k => Metric.mem_closedBall_self (by positivity))
  show Real.tan (liminf (fun k : ℕ => ⨍ v in Metric.closedBall w (1 / ((k : ℝ) + 1)), G v) atTop) = g w
  rw [h.liminf_eq, hG, indicator_of_mem hmem, Real.tan_arctan]

lemma measurable_avgv {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {X : Type} [MeasurableSpace X] {d : X → DBead γ 1}
    (hd : Measurable d) {g : X → ℝ → ℝ} (hg : Measurable fun p : X × ℝ => g p.1 p.2) {u : X → ℝ}
    (hu : Measurable u) : Measurable fun x => avgv γ (d x) (g x) (u x) := by
  have h1 : ∀ k : ℕ, Measurable fun x => ⨍ v in Metric.closedBall (u x) (1 / ((k : ℝ) + 1)),
      (life γ (d x)).indicator (fun v => Real.arctan (g x v)) v := by
    intro k
    set r : ℝ := 1 / ((k : ℝ) + 1) with hr
    have hS : MeasurableSet {p : X × ℝ | |p.2 - u p.1| ≤ r ∧ 0 < p.2 ∧ ENNReal.ofReal p.2 < beadArea γ (d p.1)} :=
      (measurableSet_le (measurable_snd.sub (hu.comp measurable_fst)).norm measurable_const).inter
        ((measurableSet_lt measurable_const measurable_snd).inter
          (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_snd)
            ((measurable_beadArea hγ).comp (hd.comp measurable_fst))))
    have hint : StronglyMeasurable fun x => ∫ v,
        {p : X × ℝ | |p.2 - u p.1| ≤ r ∧ 0 < p.2 ∧ ENNReal.ofReal p.2 < beadArea γ (d p.1)}.indicator
          (fun p => Real.arctan (g p.1 p.2)) (x, v) :=
      ((Real.continuous_arctan.measurable.comp hg).indicator hS).stronglyMeasurable.integral_prod_right'
    have he : (fun x => ⨍ v in Metric.closedBall (u x) r, (life γ (d x)).indicator (fun v => Real.arctan (g x v)) v) =
        fun x => (2 * r)⁻¹ * ∫ v,
          {p : X × ℝ | |p.2 - u p.1| ≤ r ∧ 0 < p.2 ∧ ENNReal.ofReal p.2 < beadArea γ (d p.1)}.indicator
            (fun p => Real.arctan (g p.1 p.2)) (x, v) := by
      funext x
      rw [setAverage_eq, Real.volume_real_closedBall (by positivity), smul_eq_mul,
        ← integral_indicator Metric.isClosed_closedBall.measurableSet]
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun v => ?_)
      have hb : v ∈ Metric.closedBall (u x) r ↔ |v - u x| ≤ r := by rw [Metric.mem_closedBall, Real.dist_eq]
      simp only [indicator_apply, hb, life, mem_setOf_eq, ite_and]
    rw [he]
    exact hint.measurable.const_mul _
  have h2 := Measurable.liminf h1
  unfold avgv
  simp only [Real.tan_eq_sin_div_cos]
  exact (Real.measurable_sin.comp h2).div (Real.measurable_cos.comp h2)

/-- **One Borel function of a bead reads the lengths at every time.** -/
theorem walk_reading (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC0 : Coupled γ (m0 γ) hZ ξZ) {zm : Z0 × ℝ → ℝ × ℝ}
    (hzm : Measurable zm)
    (hzi : ∀ a : ℝ, ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i, coord i (zm (z, t)) - coord i (zm (z, a)) =
      increment γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) i a t) :
    ∃ H : Side → Side → DBead γ 1 × ℝ → ℝ, (∀ e i, Measurable (H e i)) ∧
      ∀ (a : ℝ) (e : Side), ∃ R : Z0 → RawChain (Dec hWin 1), Measurable R ∧
        (m0 γ).map (fun z => beads γ (R z)) = halfLaw γ ∧
        ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
          IsHalf γ (hZ z) η a e (R z) ∧
          (∀ n l q V, R z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
            l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
            beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
            (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
                before γ (beadArea γ) (R z) n ≠ ⊤ ∧
                filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R z) n).toReal ∧
                  0 < v - (before γ (beadArea γ) (R z) n).toReal ∧
                  ENNReal.ofReal (v - (before γ (beadArea γ) (R z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
              ∀ᵐ v : ℝ, before γ (beadArea γ) (R z) n < ENNReal.ofReal v →
                ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q) →
                0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V) ∧
          (∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, R z n = some (l, q) ∧
            before γ (beadArea γ) (R z) n < ENNReal.ofReal v ∧
            ENNReal.ofReal v < before γ (beadArea γ) (R z) n + beadArea γ (DBead.mk γ q)) ∧
          ∀ n l q, R z n = some (l, q) → ∀ i, ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
            Dfun γ a e i zm z (R z) n w = H e i (DBead.mk γ q, w) := by
  have hprob := hC0.prob
  obtain ⟨F, hF⟩ := MoT.Pf.S19_N5r.n19_5_reading γ hγ
  have hR : ∀ (a : ℝ) (e : Side), ∃ R : Z0 → RawChain (Dec hWin 1), Measurable R ∧
      (∀ᵐ z ∂m0 γ, IsHalf γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a e (R z)) ∧
      (m0 γ).map (fun z => beads γ (R z)) = halfLaw γ := by
    intro a e
    obtain ⟨r, hr, hhalf, hlaw⟩ := MoT.Pf.S19_mainA.prop19_1 γ hγ (m0 γ) hZ ξZ hC0 a
    have hb : ∀ e', AEMeasurable (fun z => beads γ (r e' z)) (m0 γ) := fun e' =>
      (measurable_beads γ 1).comp_aemeasurable (hr e')
    have hhalfprob : IsProbabilityMeasure (halfLaw γ) := by
      unfold halfLaw
      exact (Measure.isProbabilityMeasure_map_iff (measurable_beads γ 1).aemeasurable).2 inferInstance
    have hmarg : (m0 γ).map (fun z => beads γ (r e z)) = halfLaw γ := by
      cases e
      · have h := congrArg (Measure.map Prod.fst) hlaw
        rw [Measure.map_fst_prod, measure_univ, one_smul,
          AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hb .left).prodMk (hb .right))] at h
        exact h
      · have h := congrArg (Measure.map Prod.snd) hlaw
        rw [Measure.map_snd_prod, measure_univ, one_smul,
          AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hb .left).prodMk (hb .right))] at h
        exact h
    refine ⟨(hr e).mk _, (hr e).measurable_mk, ?_, ?_⟩
    · filter_upwards [hhalf, (hr e).ae_eq_mk] with z h1 h2
      rw [← h2]
      exact h1 e
    · rw [← hmarg]
      refine Measure.map_congr ?_
      filter_upwards [(hr e).ae_eq_mk] with z h2
      rw [← h2]
  choose R hRm hRh hRl using hR
  have hgood : ∀ (a : ℝ) (e s : Side), ∀ᵐ z ∂m0 γ, ∀ n l q, R a e z n = some (l, q) → Good γ s q := by
    intro a e s
    exact (ae_allD (measurableSet_goodD hγ s) (hRm a e) (hRl a e)).2 (ae_goodD hγ s)
  -- the geometry and the reading at one time
  have hall : ∀ (a : ℝ) (e : Side), ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
      ((∀ n l q V, R a e z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
          l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
          beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
          (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
              before γ (beadArea γ) (R a e z) n ≠ ⊤ ∧
              filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R a e z) n).toReal ∧
                0 < v - (before γ (beadArea γ) (R a e z) n).toReal ∧
                ENNReal.ofReal (v - (before γ (beadArea γ) (R a e z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
            ∀ᵐ v : ℝ, before γ (beadArea γ) (R a e z) n < ENNReal.ofReal v →
              ENNReal.ofReal v < before γ (beadArea γ) (R a e z) n + beadArea γ (DBead.mk γ q) →
              0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V) ∧
        (∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, R a e z n = some (l, q) ∧
          before γ (beadArea γ) (R a e z) n < ENNReal.ofReal v ∧
          ENNReal.ofReal v < before γ (beadArea γ) (R a e z) n + beadArea γ (DBead.mk γ q))) ∧
        ∀ n l q, R a e z n = some (l, q) → ∀ i, ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
          Dfun γ a e i zm z (R a e z) n w = F e i (DBead.mk γ q, w) := by
    intro a e
    obtain ⟨h1, h2⟩ := hF (m0 γ) hZ ξZ hC0 a e
    filter_upwards [hRh a e, MoT.Pf.S17_N17_3.quantum_clock γ hγ (m0 γ) hZ ξZ hC0, MoT.Pf.S19_N19_3w.n19_3_blocks γ hγ (m0 γ) hZ ξZ hC0 a,
      h1, h2, hgood a e .left, hgood a e .right, hzi a] with z hhalf hclock hblocks harea hread hgl hgr hz
    intro η
    obtain ⟨hmt, hproper, -⟩ := hclock
    have hfr := frame hhalf hmt hproper.1 (hblocks e) harea
    refine ⟨hfr, fun n l q hn i => ?_⟩
    have hhalf' := hhalf
    obtain ⟨V, hV1, -⟩ := hhalf
    obtain ⟨hV, hl, hb⟩ := hV1 n l q hn
    refine key hhalf' hfr.1 hread ?_ ?_ hn hV hl hb
    · intro n' l' q' hn'
      cases e.select i.opp i
      · exact hgl n' l' q' hn'
      · exact hgr n' l' q' hn'
    · filter_upwards [hz] with t ht using ht i
  -- one Borel function at the time zero
  have : StandardBorelSpace (Fld hWin) := anc_5_text_spaces.1 hWin
  have : StandardBorelSpace Curve := anc_5_text_spaces.2
  have : StandardBorelSpace (Dec hWin 1) := by
    change StandardBorelSpace (Fld hWin × (Fin 1 → Curve))
    infer_instance
  have : StandardBorelSpace Z0 := standardBorel_Z0
  let F' : Side → Side → DBead γ 1 → ℝ → ℝ := fun e i d w => avgv γ d (fun v => F e i (d, v)) w
  let D : ℝ → Side → Side → ℕ × (Z0 × ℝ) → ℝ := fun a e i y => Dfun γ a e i zm y.2.1 (R a e y.2.1) y.1 y.2.2
  have hDm : ∀ a e i, Measurable (D a e i) := by
    intro a e i
    refine measurable_from_prod_countable_right fun n => ?_
    have hS : ∀ f : DBead γ 1 → ℝ≥0∞, Measurable f →
        Measurable fun y : Z0 × ℝ => (before γ f (R a e y.1) n).toReal := fun f hf =>
      ENNReal.measurable_toReal.comp ((measurable_before γ hf n).comp ((hRm a e).comp measurable_fst))
    have h1 : Measurable fun y : Z0 × ℝ => zm (y.1, a + e.sign * ((before γ (beadArea γ) (R a e y.1) n).toReal + y.2)) :=
      hzm.comp (measurable_fst.prodMk (measurable_const.add (measurable_const.mul
        ((hS _ (measurable_beadArea hγ)).add measurable_snd))))
    have h2 : Measurable fun y : Z0 × ℝ => zm (y.1, a) := hzm.comp (measurable_fst.prodMk measurable_const)
    exact (((measurable_coord i).comp h1).sub ((measurable_coord i).comp h2)).add
      (hS _ (measurable_beadBank hγ _))
  have hDF : ∀ a e i, ∀ᵐ y ∂mh γ (R a e), D a e i y = F' e i (DBead.mk γ (PU (R a e) y).1) (PU (R a e) y).2 := by
    intro a e i
    -- the same averages, taken of the lengths of the sample itself
    let E : ℕ × (Z0 × ℝ) → ℝ := fun y =>
      avgv γ (DBead.mk γ (PU (R a e) y).1) (fun v => D a e i (y.1, (y.2.1, v))) y.2.2
    have hEm : Measurable E := by
      refine measurable_avgv hγ ((DBead.measurable_mk γ 1).comp (measurable_fst.comp (measurable_PU (hRm a e))))
        ?_ (measurable_snd.comp measurable_snd)
      exact (hDm a e i).comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_fst.comp (measurable_snd.comp measurable_fst)).prodMk measurable_snd))
    have h1 : ∀ᵐ y ∂mh γ (R a e), D a e i y = E y := by
      rw [mh, Measure.ae_sum_iff]
      intro n
      rw [(measurableEmbedding_prodMk_left n).ae_map_iff, ae_restrict_iff' (measurableSet_Aset hγ (hRm a e) n),
        Measure.ae_prod_iff_ae_ae]
      · refine Eventually.of_forall fun z => ?_
        have hgm : Measurable fun v => D a e i (n, (z, v)) :=
          (hDm a e i).comp (measurable_prodMk_left.comp measurable_prodMk_left)
        filter_upwards [ae_avgv (γ := γ) (d := DBead.mk γ (pn (R a e) n z)) hgm] with w hw hmem
        exact (hw ⟨hmem.2.1, hmem.2.2⟩).symm
      · exact (measurableSet_Aset hγ (hRm a e) n).himp
          (measurableSet_eq_fun ((hDm a e i).comp measurable_prodMk_left) (hEm.comp measurable_prodMk_left))
    have h2 : ∀ᵐ y ∂mh γ (R a e), E y = F' e i (DBead.mk γ (PU (R a e) y).1) (PU (R a e) y).2 := by
      refine ae_mh hγ (hRm a e) ?_
      filter_upwards [hall a e] with z hz n w hmem
      obtain ⟨-, hread⟩ := hz
      obtain ⟨hsome, -, -⟩ := hmem
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
      have hp : pn (R a e) n z = x.2 := pn_of (l := x.1) hx
      show avgv γ (DBead.mk γ (pn (R a e) n z)) (fun v => D a e i (n, (z, v))) w =
        avgv γ (DBead.mk γ (pn (R a e) n z)) (fun v => F e i (DBead.mk γ (pn (R a e) n z), v)) w
      rw [hp]
      refine avgv_congr ?_ w
      filter_upwards [hread n x.1 x.2 hx i] with v hv hvI using hv hvI.1 hvI.2
    filter_upwards [h1, h2] with y e1 e2 using e1.trans e2
  have hH : ∀ e i, ∃ H : DBead γ 1 × ℝ → ℝ, Measurable H ∧
      ∀ᵐ y ∂mh γ (R 0 e), D 0 e i y = H (DBead.mk γ (PU (R 0 e) y).1, (PU (R 0 e) y).2) := by
    intro e i
    let μ : Measure (Dec hWin 1) := Measure.sum fun n => (2⁻¹ : ℝ≥0∞) ^ n • (m0 γ).map (pn (R 0 e) n)
    have hμ : IsFiniteMeasure μ := by
      refine ⟨?_⟩
      simp only [μ, Measure.sum_apply _ MeasurableSet.univ, Measure.smul_apply, smul_eq_mul]
      have h : ∀ n, (m0 γ).map (pn (R 0 e) n) univ = 1 := by
        intro n
        rw [Measure.map_apply (measurable_pn (hRm 0 e) n) MeasurableSet.univ, preimage_univ, measure_univ]
      simp only [h, mul_one]
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      norm_num
    have hac : (mh γ (R 0 e)).map (PU (R 0 e)) ≪ μ.prod volume := by
      refine Measure.AbsolutelyContinuous.mk fun B hB h0 => ?_
      rw [Measure.map_apply (measurable_PU (hRm 0 e)) hB, mh_null (hRm 0 e) hB]
      intro n
      have h1 : (m0 γ).map (pn (R 0 e) n) ≪ μ := by
        refine Measure.AbsolutelyContinuous.mk fun C hC h => ?_
        rw [Measure.sum_apply _ hC, ENNReal.tsum_eq_zero] at h
        have h2 := h n
        rw [Measure.smul_apply, smul_eq_mul, mul_eq_zero] at h2
        exact h2.resolve_left (pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top))
      have h2 := (h1.prod (Measure.AbsolutelyContinuous.refl (volume : Measure ℝ))) h0
      have h3 : ((m0 γ).map (pn (R 0 e) n)).prod (volume : Measure ℝ) =
          ((m0 γ).prod volume).map (Prod.map (pn (R 0 e) n) id) := by
        have := Measure.map_prod_map (m0 γ) (volume : Measure ℝ) (measurable_pn (hRm 0 e) n) measurable_id
        rwa [Measure.map_id] at this
      rw [h3, Measure.map_apply ((measurable_pn (hRm 0 e) n).prodMap measurable_id) hB] at h2
      exact measure_mono_null (fun y hy => hy.1) h2
    exact MoT.Pf.S19_N5b.borel_on_quotient (act := fun x : ℝ × Dec hWin 1 => dil γ x.1 x.2) (measurable_dil γ)
      (R := SameDisk γ) (MoT.Pf.S19_N5c.sameDisk_iff γ) (sameDisk_equivalence γ 1) μ (mh γ (R 0 e))
      (p := fun y => (PU (R 0 e) y).1) (u := fun y => (PU (R 0 e) y).2) (D := D 0 e i)
      (measurable_fst.comp (measurable_PU (hRm 0 e))) (measurable_snd.comp (measurable_PU (hRm 0 e))) (hDm 0 e i)
      hac (F := F' e i) (hDF 0 e i)
  choose H hHm hHD using hH
  refine ⟨H, hHm, fun a e => ⟨R a e, hRm a e, hRl a e, ?_⟩⟩
  -- the same function at the time `a`
  have htr : ∀ i, ∀ᵐ y ∂mh γ (R a e), D a e i y = H e i (DBead.mk γ (PU (R a e) y).1, (PU (R a e) y).2) := by
    intro i
    refine MoT.Pf.S19_N5b.transfer (act := fun x : ℝ × Dec hWin 1 => dil γ x.1 x.2) (measurable_dil γ)
      (R := SameDisk γ) (MoT.Pf.S19_N5c.sameDisk_iff γ) (sameDisk_equivalence γ 1) (mh γ (R 0 e)) (mh γ (R a e))
      (p := fun y => (PU (R 0 e) y).1) (u := fun y => (PU (R 0 e) y).2) (D := D 0 e i)
      (p' := fun y => (PU (R a e) y).1) (u' := fun y => (PU (R a e) y).2) (D' := D a e i)
      (measurable_fst.comp (measurable_PU (hRm 0 e))) (measurable_snd.comp (measurable_PU (hRm 0 e))) (hDm 0 e i)
      (measurable_fst.comp (measurable_PU (hRm a e))) (measurable_snd.comp (measurable_PU (hRm a e))) (hDm a e i)
      (F := F' e i) (hDF 0 e i) (hDF a e i) (H := H e i) (hHm e i) (hHD e i) fun B hB hinv h0 => ?_
    have h0' : mh γ (R 0 e) (PU (R 0 e) ⁻¹' B) = 0 := h0
    show mh γ (R a e) (PU (R a e) ⁻¹' B) = 0
    rw [mh_null_iff hγ (hRm _ e) hB] at h0' ⊢
    have hle : ∀ p q : Dec hWin 1, SameDisk γ p q → phi γ B p = phi γ B q := by
      intro p q h
      obtain ⟨t, rfl⟩ := (MoT.Pf.S19_N5c.sameDisk_iff γ p q).1 h
      change phi γ B p = phi γ B (dil γ t p)
      unfold phi
      rw [mk_dil]
      congr 1
      ext w
      refine and_congr_left' ⟨fun hw => hinv (p, w) t hw, fun hw => ?_⟩
      have h2 := hinv (dil γ t p, w) (-t) hw
      change (dil γ (-t) (dil γ t p), w) ∈ B at h2
      rwa [dil_dil, add_neg_cancel, dil_zero'] at h2
    let Φ : DBead γ 1 → ℝ≥0∞ := Quot.lift (phi γ B) hle
    have hΦ : MeasurableSet {d : DBead γ 1 | Φ d = 0} := measurable_phi hγ hB (measurableSet_singleton 0)
    exact (ae_allD hΦ (hRm a e) (hRl a e)).2 ((ae_allD hΦ (hRm 0 e) (hRl 0 e)).1 h0')
  have hback : ∀ i, ∀ᵐ z ∂m0 γ, ∀ n, ∀ᵐ w : ℝ, (z, w) ∈ Aset γ (R a e) n →
      D a e i (n, (z, w)) = H e i (DBead.mk γ (PU (R a e) (n, (z, w))).1, w) := by
    intro i
    rw [ae_all_iff]
    intro n
    have h := htr i
    rw [mh, Measure.ae_sum_iff] at h
    have h2 := (measurableEmbedding_prodMk_left n).ae_map_iff.1 (h n)
    rw [ae_restrict_iff' (measurableSet_Aset hγ (hRm a e) n)] at h2
    exact Measure.ae_ae_of_ae_prod h2
  filter_upwards [hRh a e, hall a e, hback .left, hback .right] with z hhalf hz hl hr
  intro η
  refine ⟨hhalf, hz.1.1, hz.1.2, fun n l q hn i => ?_⟩
  have hi : ∀ n, ∀ᵐ w : ℝ, (z, w) ∈ Aset γ (R a e) n →
      D a e i (n, (z, w)) = H e i (DBead.mk γ (PU (R a e) (n, (z, w))).1, w) := by
    cases i
    exacts [hl, hr]
  filter_upwards [hi n] with w hw hw0 hwlt
  have hp : pn (R a e) n z = q := pn_of hn
  have hmem : (z, w) ∈ Aset γ (R a e) n := by
    refine ⟨?_, hw0, ?_⟩
    · show (R a e z n).isSome
      rw [hn]
      rfl
    · show ENNReal.ofReal w < beadArea γ (DBead.mk γ (pn (R a e) n z))
      rwa [hp]
  have h := hw hmem
  change Dfun γ a e i zm z (R a e z) n w = H e i (DBead.mk γ (pn (R a e) n z), w) at h
  rwa [hp] at h

end MoT.Pf.S19_N5h
