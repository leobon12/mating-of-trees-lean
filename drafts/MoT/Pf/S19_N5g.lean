import MoT.SfcSides
import MoT.SrfOpen
import MoT.Sec19N3
import MoT.Sec19N5o
import MoT.Pf.S19_N5d
import MoT.Pf.S19_N5e
import MoT.Pf.S19_N5f

/-!
# Node 19.N19.5, helper: the walk inside one bead

The blocks of a half at a fixed time are filled one after the other, so the local time of a block is the time from the
start of the block, and the area filled in the block is that local time. Hence the pair of lengths read along a block,
shifted by the bank lengths of the earlier blocks, is a continuous function of the local time, and by the reading
statement it depends on the decorated bead alone.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5g

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f

/-! ### Sums over the earlier blocks -/

/-- The sum of `f` over the beads with a smaller label than the entry `n`. -/
def before (γ : ℝ) (f : DBead γ 1 → ℝ≥0∞) (r : RawChain (Dec hWin 1)) (n : ℕ) : ℝ≥0∞ :=
  ∑' j, if (r j).isSome ∧ lab r j < lab r n then (r j).elim 0 (fun q => f (DBead.mk γ q.2)) else 0

lemma measurableSet_isSome {X : Type} [MeasurableSpace X] (j : ℕ) :
    MeasurableSet {r : RawChain X | (r j).isSome} := by
  have h0 : MeasurableSet ({none} : Set (Option (ℝ × X))) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have h : {r : RawChain X | (r j).isSome} = ((fun r : RawChain X => r j) ⁻¹' {none})ᶜ := by
    ext r
    simp [Option.isSome_iff_ne_none]
  rw [h]
  exact ((measurable_pi_apply j) h0).compl

lemma measurable_lab {X : Type} [MeasurableSpace X] (j : ℕ) : Measurable fun r : RawChain X => lab r j :=
  (measurable_option_getD (0 : ℝ)).comp ((measurable_option_map measurable_fst).comp (measurable_pi_apply j))

lemma measurable_before (γ : ℝ) {f : DBead γ 1 → ℝ≥0∞} (hf : Measurable f) (n : ℕ) :
    Measurable fun r => before γ f r n := by
  refine Measurable.ennreal_tsum fun j => Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_isSome j).inter (measurableSet_lt (measurable_lab j) (measurable_lab n))
  · have hg : Measurable fun q : ℝ × Dec hWin 1 => f (DBead.mk γ q.2) :=
      hf.comp ((DBead.measurable_mk γ 1).comp measurable_snd)
    have h : (fun r : RawChain (Dec hWin 1) => (r j).elim 0 (fun q => f (DBead.mk γ q.2))) =
        fun r => ((r j).map fun q => f (DBead.mk γ q.2)).getD 0 := by
      funext r
      cases r j <;> rfl
    rw [h]
    exact (measurable_option_getD (0 : ℝ≥0∞)).comp ((measurable_option_map hg).comp (measurable_pi_apply j))

lemma before_eq (γ : ℝ) (f : DBead γ 1 → ℝ≥0∞) (r : RawChain (Dec hWin 1)) (n : ℕ) :
    before γ f r n = ∑' k : {j : ℕ // (r j).isSome},
      if lab r k.1 < lab r n then f (DBead.mk γ ((r k.1).get k.2).2) else 0 := by
  set g : ℕ → ℝ≥0∞ := fun k => if lab r k < lab r n then (r k).elim 0 (fun q => f (DBead.mk γ q.2)) else 0 with hg
  have h1 : before γ f r n = ∑' k, {j : ℕ | (r j).isSome}.indicator g k := by
    refine tsum_congr fun k => ?_
    by_cases hk : (r k).isSome
    · rw [indicator_of_mem (show k ∈ {j : ℕ | (r j).isSome} from hk)]
      simp only [hg, hk, true_and]
    · rw [indicator_of_notMem (show k ∉ {j : ℕ | (r j).isSome} from hk)]
      simp only [hk, Bool.false_eq_true, false_and, if_false]
  rw [h1, ← tsum_subtype]
  refine tsum_congr fun k => ?_
  have hk : (r k.1).isSome := k.2
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
  have h2 : (r k.1).get k.2 = x := Option.get_of_eq_some k.2 hx
  simp only [hg, hx, Option.elim_some, Option.get_some]

/-! ### The walk read from the start of a block -/

lemma measurable_coord (i : Side) : Measurable fun p : ℝ × ℝ => coord i p := by
  cases i
  · exact measurable_fst
  · exact measurable_snd

lemma continuous_coord (i : Side) : Continuous fun p : ℝ × ℝ => coord i p := by
  cases i
  · exact continuous_fst
  · exact continuous_snd

/-- The change of the length of colour `i`, at the local time `w` of the block in the entry `n`. -/
def Dfun (γ a : ℝ) (e i : Side) (zm : Z0 × ℝ → ℝ × ℝ) (z : Z0) (r : RawChain (Dec hWin 1)) (n : ℕ) (w : ℝ) : ℝ :=
  coord i (zm (z, a + e.sign * ((before γ (beadArea γ) r n).toReal + w))) - coord i (zm (z, a)) +
    (before γ (beadBank γ (e.select i.opp i)) r n).toReal

lemma continuous_Dfun {γ a : ℝ} {e i : Side} {zm : Z0 × ℝ → ℝ × ℝ} {z : Z0} (hc : Continuous fun t => zm (z, t))
    (r : RawChain (Dec hWin 1)) (n : ℕ) : Continuous (Dfun γ a e i zm z r n) := by
  have h : Continuous fun w : ℝ => zm (z, a + e.sign * ((before γ (beadArea γ) r n).toReal + w)) :=
    hc.comp (continuous_const.add (continuous_const.mul (continuous_const.add continuous_id)))
  exact (((continuous_coord i).comp h).sub continuous_const).add continuous_const

lemma qmp_side (a : ℝ) (e : Side) : Measure.QuasiMeasurePreserving (fun v : ℝ => a + e.sign * v) volume volume := by
  cases e
  · have h : (fun v : ℝ => a + Side.left.sign * v) = fun v => a - v := by
      funext v
      simp only [Side.sign]
      ring
    rw [h]
    exact (Measure.measurePreserving_sub_left volume a).quasiMeasurePreserving
  · have h : (fun v : ℝ => a + Side.right.sign * v) = fun v => a + v := by
      funext v
      simp only [Side.sign, one_mul]
    rw [h]
    exact (measurePreserving_add_left volume a).quasiMeasurePreserving

lemma comp_eq {X : Type} [TopologicalSpace X] {W U U' : Set X} (h : IsComp W U) (h' : IsComp W U') {x : X}
    (hx : x ∈ U) (hx' : x ∈ U') : U = U' := by
  obtain ⟨y, -, rfl⟩ := h
  obtain ⟨y', -, rfl⟩ := h'
  rw [connectedComponentIn_eq hx, connectedComponentIn_eq hx']

/-- A curve which visits an open set opens it strictly before it closes it. -/
lemma firstIn_lt_lastIn (A : Curve) {V : Set Sph} (hopen : IsOpen V) (hne : (A.inRegion V).Nonempty) :
    A.firstIn V < A.lastIn V := by
  have hsub : A.inRegion V ⊆ Icc (0 : ℝ) 1 := fun t ht => ht.1
  have hbb : BddBelow (A.inRegion V) := bddBelow_Icc.mono hsub
  have hba : BddAbove (A.inRegion V) := bddAbove_Icc.mono hsub
  obtain ⟨t, ht⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hopen.preimage (IGBlueprint.Lib.N17_2Window.continuous_run A)) t ht.2
  have key : ∀ u ∈ Icc (0 : ℝ) 1, |u - t| < ε → u ∈ A.inRegion V := fun u hu hut =>
    ⟨hu, hball (by rwa [Metric.mem_ball, Real.dist_eq])⟩
  have ht1 := (hsub ht).1
  have ht2 := (hsub ht).2
  obtain ⟨u, hu, hut⟩ : ∃ u ∈ A.inRegion V, u ≠ t := by
    set d := min (ε / 2) (1 / 2) with hd
    have he0 : 0 < d := lt_min (by linarith) (by norm_num)
    have he1 : d ≤ 1 / 2 := min_le_right _ _
    have heε : d < ε := (min_le_left _ _).trans_lt (by linarith)
    by_cases hc : t ≤ 1 / 2
    · refine ⟨t + d, key _ ⟨by linarith, by linarith⟩ ?_, by linarith⟩
      rw [add_sub_cancel_left, abs_of_pos he0]; exact heε
    · refine ⟨t - d, key _ ⟨by linarith, by linarith⟩ ?_, by linarith⟩
      rw [show t - d - t = -d by ring, abs_neg, abs_of_pos he0]; exact heε
  rcases lt_or_gt_of_ne hut with h' | h'
  · exact (csInf_le hbb hu).trans_lt (h'.trans_le (le_csSup hba ht))
  · exact (csInf_le hbb ht).trans_lt (h'.trans_le (le_csSup hba hu))

/-- **The blocks of a half fill its local time one after the other.** -/
lemma frame {γ a : ℝ} {e : Side} {h : PlaneField} {η : Contour} {r : RawChain (Dec hWin 1)}
    (hhalf : IsHalf γ h η a e r) (hclock : MeasureTime (planeArea γ h) η) (hη : Continuous η.η)
    (hblocks : let A := outward η a e; let W := onSphere (win (halfImage η a e))
      let I := fun U : Set Sph => {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ U}
      (∀ U, IsComp W U → A.singleBlock U ∧
          (∀ s₁ ∈ I U, ∀ s₂ ∈ I U, ∀ s ∈ Icc s₁ s₂, pt (η.η (a + e.sign * s)) ∈ closure U) ∧
          volume (I U) = planeArea γ h (pt ⁻¹' U)) ∧
        (∀ U U', IsComp W U → IsComp W U' → U ≠ U' →
          Disjoint (Ioo (A.firstIn U) (A.lastIn U)) (Ioo (A.firstIn U') (A.lastIn U'))) ∧
        (∀ U U', IsComp W U → IsComp W U' → A.firstIn U < A.firstIn U' → ∀ s ∈ I U, ∀ s' ∈ I U', s < s') ∧
        volume {s : ℝ | 0 < s ∧ ∀ U, IsComp W U → pt (η.η (a + e.sign * s)) ∉ U} = 0)
    (harea : ∀ V p, IsComp (onSphere (win (halfImage η a e))) V → IsBlock γ h (outward η a e) V p →
      planeArea γ h (pt ⁻¹' V) = qArea γ p.1 univ) :
    (∀ n l q V, r n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
      l = (outward η a e).firstIn V → IsBlock γ h (outward η a e) V q →
      beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
      (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
          before γ (beadArea γ) r n ≠ ⊤ ∧
          filledIn γ h η a e V v = v - (before γ (beadArea γ) r n).toReal ∧
            0 < v - (before γ (beadArea γ) r n).toReal ∧
            ENNReal.ofReal (v - (before γ (beadArea γ) r n).toReal) < beadArea γ (DBead.mk γ q)) ∧
        ∀ᵐ v : ℝ, before γ (beadArea γ) r n < ENNReal.ofReal v →
          ENNReal.ofReal v < before γ (beadArea γ) r n + beadArea γ (DBead.mk γ q) →
          0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V) ∧
    ∀ᵐ v : ℝ, 0 < v → ∃! n, ∃ l q, r n = some (l, q) ∧ before γ (beadArea γ) r n < ENNReal.ofReal v ∧
      ENNReal.ofReal v < before γ (beadArea γ) r n + beadArea γ (DBead.mk γ q) := by
  obtain ⟨V', hV1, hV2⟩ := hhalf
  let ι := {j : ℕ // (r j).isSome}
  let lb : ι → ℝ := fun j => lab r j.1
  let qq : ι → Dec hWin 1 := fun j => ((r j.1).get j.2).2
  let Vj : ι → Set Sph := fun j => V' j.1
  let I : ι → Set ℝ := fun j => {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ Vj j}
  have hent : ∀ j : ι, r j.1 = some (lb j, qq j) := by
    intro j
    have hj : (r j.1).isSome := j.2
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hj
    simp only [lb, qq, lab, hx, Option.map_some, Option.getD_some, Option.get_some]
  have hcomp : ∀ j, IsComp (onSphere (win (halfImage η a e))) (Vj j) := fun j => (hV1 _ _ _ (hent j)).1
  have hlj : ∀ j, lb j = (outward η a e).firstIn (Vj j) := fun j => (hV1 _ _ _ (hent j)).2.1
  have hblk : ∀ j, IsBlock γ h (outward η a e) (Vj j) (qq j) := fun j => (hV1 _ _ _ (hent j)).2.2
  have hinj : ∀ j k, Vj j = Vj k → j = k := by
    intro j k hjk
    obtain ⟨m, -, hm⟩ := hV2 (Vj j) (hcomp j)
    exact Subtype.ext ((hm j.1 ⟨j.2, rfl⟩).trans (hm k.1 ⟨k.2, hjk.symm⟩).symm)
  have hopenV : ∀ j, IsOpen (Vj j) := by
    intro j
    obtain ⟨f, x, y, hch, -⟩ := hblk j
    exact hch.1.1.2.1.1
  have hpole : ∀ j, pole ∉ Vj j := by
    intro j hp
    obtain ⟨z0, -, heq⟩ := hcomp j
    rw [heq] at hp
    obtain ⟨u, -, hu⟩ := connectedComponentIn_subset _ _ hp
    exact OnePoint.coe_ne_infty u hu
  have hpt : Continuous fun s : ℝ => pt (η.η (a + e.sign * s)) :=
    OnePoint.continuous_coe.comp (hη.comp (continuous_const.add (continuous_const.mul continuous_id)))
  have hopen : ∀ j, IsOpen (I j) := fun j => isOpen_Ioi.inter ((hopenV j).preimage hpt)
  have hdisj : ∀ j k, j ≠ k → Disjoint (I j) (I k) := fun j k hne =>
    Set.disjoint_left.2 fun s hs ht => hne (hinj _ _ (comp_eq (hcomp j) (hcomp k) hs.2 ht.2))
  have hvol : ∀ j, volume (I j) = planeArea γ h (pt ⁻¹' Vj j) := fun j => (hblocks.1 (Vj j) (hcomp j)).2.2
  have hfl : ∀ j, (outward η a e).firstIn (Vj j) < (outward η a e).lastIn (Vj j) := fun j =>
    firstIn_lt_lastIn _ (hopenV j) (hblocks.1 (Vj j) (hcomp j)).1.1
  have hlab : ∀ j k, j ≠ k → lb j ≠ lb k := by
    intro j k hne heq
    have hd := hblocks.2.1 (Vj j) (Vj k) (hcomp j) (hcomp k) fun h => hne (hinj _ _ h)
    have h1 := hfl j
    have h2 := hfl k
    rw [← hlj] at h1 h2 hd
    rw [← hlj, ← heq] at hd
    rw [← heq] at h2
    obtain ⟨m, hm1, hm2⟩ := exists_between (lt_min h1 h2)
    exact Set.disjoint_left.1 hd ⟨hm1, hm2.trans_le (min_le_left _ _)⟩ ⟨hm1, hm2.trans_le (min_le_right _ _)⟩
  have hord : ∀ j k, lb j < lb k → ∀ s ∈ I j, ∀ s' ∈ I k, s < s' := fun j k hjk =>
    hblocks.2.2.1 (Vj j) (Vj k) (hcomp j) (hcomp k) (by rwa [← hlj, ← hlj])
  have hnull : volume (Ioi (0 : ℝ) \ ⋃ j, I j) = 0 := by
    refine measure_mono_null ?_ hblocks.2.2.2
    rintro s ⟨hs0, hsn⟩
    refine ⟨hs0, fun U hU hmem => hsn (mem_iUnion.2 ?_)⟩
    obtain ⟨m, ⟨hm, hVm⟩, -⟩ := hV2 U hU
    refine ⟨⟨m, hm⟩, hs0, ?_⟩
    show _ ∈ V' m
    rw [hVm]
    exact hmem
  have hfill := MoT.Pf.S19_N5d.blocks_fill lb I hopen (fun j s hs => hs.1) hdisj hord
    (fun j k hne _ _ => hlab j k hne) hnull
  have hfilled := MoT.Pf.S19_N5d.area_filled hclock a e Vj I (fun _ => rfl) hopen hdisj hnull
  have hbead : ∀ j, beadArea γ (DBead.mk γ (qq j)) = volume (I j) := by
    intro j
    rw [hvol]
    show dilInf γ (fun q => qArea γ q.1 univ) (qq j) = _
    exact dilInf_const γ fun t => (harea (Vj j) (dil γ t (qq j)) (hcomp j)
      (MoT.Pf.S19_N5d.isBlock_mulDec (hpole j) (hblk j) (Real.exp_pos t))).symm
  have hS : ∀ j : ι, before γ (beadArea γ) r j.1 = ∑' k, if lb k < lb j then volume (I k) else 0 := by
    intro j
    rw [before_eq]
    refine tsum_congr fun k => ?_
    show (if lb k < lb j then beadArea γ (DBead.mk γ (qq k)) else 0) = _
    rw [hbead]
  have hmain : ∀ j : ι,
      (∀ v ∈ I j, before γ (beadArea γ) r j.1 ≠ ⊤ ∧
        filledIn γ h η a e (Vj j) v = v - (before γ (beadArea γ) r j.1).toReal ∧
          0 < v - (before γ (beadArea γ) r j.1).toReal ∧
          ENNReal.ofReal (v - (before γ (beadArea γ) r j.1).toReal) < volume (I j)) ∧
      ∀ᵐ v : ℝ, before γ (beadArea γ) r j.1 < ENNReal.ofReal v →
          ENNReal.ofReal v < before γ (beadArea γ) r j.1 + volume (I j) → v ∈ I j := by
    intro j
    constructor
    · intro v hv
      have hf := (hfill j).1 v hv
      simp only [← hS] at hf
      obtain ⟨hne, hlow, hup, heq⟩ := hf
      set S := before γ (beadArea γ) r j.1
      have hfi : filledIn γ h η a e (Vj j) v = v - S.toReal := by
        unfold filledIn
        rw [hfilled j v]
        linarith
      refine ⟨hne, hfi, by linarith, ?_⟩
      have h2 : ENNReal.ofReal v = S + ENNReal.ofReal (v - S.toReal) := by
        conv_rhs => arg 1; rw [← ENNReal.ofReal_toReal hne]
        rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg (by linarith)]
        congr 1
        ring
      rw [h2] at hup
      exact (ENNReal.add_lt_add_iff_left hne).1 hup
    · have h2 := (hfill j).2
      simp only [← hS] at h2
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h2] with v hv h3 h4
      by_contra hc
      exact hv ⟨⟨h3, h4⟩, hc⟩
  constructor
  · intro n l q V hn hV hl hb
    have hnsome : (r n).isSome := by rw [hn]; rfl
    let jn : ι := ⟨n, hnsome⟩
    have hjn : lb jn = l ∧ qq jn = q := by
      have := (hent jn).symm.trans hn
      simpa only [Option.some.injEq, Prod.mk.injEq] using this
    have hVjn : Vj jn = V := by
      obtain ⟨m, ⟨hm, hVm⟩, -⟩ := hV2 V hV
      have h1 : lb ⟨m, hm⟩ = lb jn := by
        rw [hlj ⟨m, hm⟩, hjn.1, hl]
        show (outward η a e).firstIn (V' m) = _
        rw [hVm]
      have h2 : (⟨m, hm⟩ : ι) = jn := by
        by_contra hc
        exact hlab _ _ hc h1
      rw [← h2]
      exact hVm
    have harean : beadArea γ (DBead.mk γ q) = volume (I jn) := by rw [← hjn.2, hbead]
    have hm := hmain jn
    rw [harean, ← hVjn]
    refine ⟨rfl, hm.1, ?_⟩
    filter_upwards [hm.2] with v hv h3 h4
    exact hv h3 h4
  · have hall : ∀ᵐ v : ℝ, ∀ j : ι, before γ (beadArea γ) r j.1 < ENNReal.ofReal v →
        ENNReal.ofReal v < before γ (beadArea γ) r j.1 + volume (I j) → v ∈ I j :=
      ae_all_iff.2 fun j => (hmain j).2
    filter_upwards [hall, measure_eq_zero_iff_ae_notMem.1 hnull] with v h1 h2 hv0
    have h3 : v ∈ ⋃ j, I j := by
      by_contra hc
      exact h2 ⟨hv0, hc⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 h3
    obtain ⟨hne, -, hpos, hlt⟩ := (hmain j).1 v hj
    have h4 : ENNReal.ofReal v = before γ (beadArea γ) r j.1 +
        ENNReal.ofReal (v - (before γ (beadArea γ) r j.1).toReal) := by
      conv_rhs => arg 1; rw [← ENNReal.ofReal_toReal hne]
      rw [← ENNReal.ofReal_add ENNReal.toReal_nonneg hpos.le]
      congr 1
      ring
    refine ⟨j.1, ⟨lb j, qq j, hent j, ?_, ?_⟩, ?_⟩
    · rw [h4]
      exact ENNReal.lt_add_right hne (ENNReal.ofReal_pos.2 hpos).ne'
    · rw [h4, hbead]
      exact (ENNReal.add_lt_add_iff_left hne).2 hlt
    · rintro m ⟨l, q, hm, h5, h6⟩
      have hmsome : (r m).isSome := by rw [hm]; rfl
      have hq : qq ⟨m, hmsome⟩ = q := by
        have := (hent ⟨m, hmsome⟩).symm.trans hm
        simp only [Option.some.injEq, Prod.mk.injEq] at this
        exact this.2
      have h7 := h1 ⟨m, hmsome⟩ h5 (by rwa [← hbead, hq])
      by_contra hc
      exact Set.disjoint_left.1 (hdisj ⟨m, hmsome⟩ j fun h => hc (congrArg Subtype.val h)) h7 hj

/-- **One bead at one time.** -/
lemma key {γ a : ℝ} {e i : Side} {F : Side → Side → DBead γ 1 × ℝ → ℝ} {zm : Z0 × ℝ → ℝ × ℝ} {z : Z0}
    {h : PlaneField} {η : Contour} {r : RawChain (Dec hWin 1)}
    (hhalf : IsHalf γ h η a e r)
    (hfr : ∀ n l q V, r n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
      l = (outward η a e).firstIn V → IsBlock γ h (outward η a e) V q →
      beadArea γ (DBead.mk γ q) = volume {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} ∧
      (∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
          before γ (beadArea γ) r n ≠ ⊤ ∧
          filledIn γ h η a e V v = v - (before γ (beadArea γ) r n).toReal ∧
            0 < v - (before γ (beadArea γ) r n).toReal ∧
            ENNReal.ofReal (v - (before γ (beadArea γ) r n).toReal) < beadArea γ (DBead.mk γ q)) ∧
        ∀ᵐ v : ℝ, before γ (beadArea γ) r n < ENNReal.ofReal v →
          ENNReal.ofReal v < before γ (beadArea γ) r n + beadArea γ (DBead.mk γ q) →
          0 < v ∧ pt (η.η (a + e.sign * v)) ∈ V)
    (hread : ∀ r, IsHalf γ h η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
      IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
      IsBlock γ h (outward η a e) V p →
      ∀ i : Side, ∀ᵐ q : ℝ, 0 < q → pt (η.η (a + e.sign * q)) ∈ V →
        increment γ h η i a (a + e.sign * q) =
          F e i (DBead.mk γ p, filledIn γ h η a e V q) - (prefixLen γ (forget r) (e.select i.opp i) n).toReal)
    (hgood : ∀ n l q, r n = some (l, q) → Good γ (e.select i.opp i) q)
    (hz : ∀ᵐ t : ℝ, coord i (zm (z, t)) - coord i (zm (z, a)) = increment γ h η i a t)
    {n : ℕ} {l : ℝ} {q : Dec hWin 1} {V : Set Sph} (hn : r n = some (l, q))
    (hV : IsComp (onSphere (win (halfImage η a e))) V) (hl : l = (outward η a e).firstIn V)
    (hb : IsBlock γ h (outward η a e) V q) :
    ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
      Dfun γ a e i zm z r n w = F e i (DBead.mk γ q, w) := by
  obtain ⟨harean, h1, hin⟩ := hfr n l q V hn hV hl hb
  set S := before γ (beadArea γ) r n with hSdef
  by_cases hemp : {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V}.Nonempty
  swap
  · refine Eventually.of_forall fun w _ hw => ?_
    rw [harean, Set.not_nonempty_iff_eq_empty.1 hemp, measure_empty] at hw
    exact absurd hw ENNReal.not_lt_zero
  have hSfin : S ≠ ⊤ := (h1 _ hemp.some_mem).1
  -- the list with bank lengths read at suitable dilations
  set s : Side := e.select i.opp i with hsdef
  have hT : ∀ m, ∃ t : ℝ, ∀ x, r m = some x → bankTotal γ (dil γ t x.2).1 s = beadBank γ s (DBead.mk γ x.2) := by
    intro m
    cases hm : r m with
    | none => exact ⟨0, fun x hx => by simp at hx⟩
    | some x =>
      have hg : Good γ s x.2 := hgood m x.1 x.2 hm
      obtain ⟨t, ht⟩ := Eventually.exists hg
      refine ⟨t, fun y hy => ?_⟩
      rw [Option.some.injEq] at hy
      rw [← hy]
      exact ht
  choose T hT using hT
  set r' : RawChain (Dec hWin 1) := fun m => (r m).map fun x => (x.1, mulDec γ (Real.exp (T m) : ℂ) x.2) with hr'
  have hhalf' : IsHalf γ h η a e r' :=
    MoT.Pf.S19_N5d.isHalf_mulDec hhalf (fun m => Real.exp (T m)) fun m => Real.exp_pos _
  have hn' : r' n = some (l, dil γ (T n) q) := by
    simp only [hr', hn, Option.map_some]
    rfl
  have hpoleV : pole ∉ V := by
    intro hp
    obtain ⟨z0, -, heq⟩ := hV
    rw [heq] at hp
    obtain ⟨u, -, hu⟩ := connectedComponentIn_subset _ _ hp
    exact OnePoint.coe_ne_infty u hu
  have hrd := hread r' hhalf' n l (dil γ (T n) q) V hn' hV hl
    (MoT.Pf.S19_N5d.isBlock_mulDec hpoleV hb (Real.exp_pos _)) i
  have hforget : ∀ m, forget r' m = (r m).map fun x => (x.1, (dil γ (T m) x.2).1) := by
    intro m
    show ((r' m).map fun p => (p.1, p.2.1)) = _
    simp only [hr']
    cases r m <;> rfl
  have hlabf : ∀ m, lab (forget r') m = lab r m := by
    intro m
    unfold lab
    rw [hforget]
    cases r m <;> rfl
  have hpre : prefixLen γ (forget r') s n = before γ (beadBank γ s) r n := by
    refine tsum_congr fun j => ?_
    rw [hlabf, hlabf]
    unfold fieldAt
    rw [hforget]
    cases hj : r j with
    | none => simp
    | some x => simp [hT j x hj]
  rw [mk_dil, ← hsdef, hpre] at hrd
  have hz' : ∀ᵐ v : ℝ, coord i (zm (z, a + e.sign * v)) - coord i (zm (z, a)) =
      increment γ h η i a (a + e.sign * v) := (qmp_side a e).ae hz
  have hboth : ∀ᵐ v : ℝ, v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} →
      Dfun γ a e i zm z r n (v - S.toReal) = F e i (DBead.mk γ q, v - S.toReal) := by
    filter_upwards [hrd, hz'] with v hv1 hv2 hvI
    have h3 := hv1 hvI.1 hvI.2
    rw [(h1 v hvI).2.1] at h3
    unfold Dfun
    rw [← hSdef, ← hsdef, show S.toReal + (v - S.toReal) = v by ring, hv2, h3]
    ring
  have hmp := (measurePreserving_add_left volume S.toReal).quasiMeasurePreserving
  filter_upwards [hmp.ae hin, hmp.ae hboth] with w hw1 hw2 hw0 hwlt
  have h4 : ENNReal.ofReal (S.toReal + w) = S + ENNReal.ofReal w := by
    rw [ENNReal.ofReal_add ENNReal.toReal_nonneg hw0.le, ENNReal.ofReal_toReal hSfin]
  have h5 : S.toReal + w ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V} := by
    refine hw1 ?_ ?_
    · rw [h4]
      exact ENNReal.lt_add_right hSfin (ENNReal.ofReal_pos.2 hw0).ne'
    · rw [h4]
      exact (ENNReal.add_lt_add_iff_left hSfin).2 hwlt
  have h6 := hw2 h5
  rwa [add_sub_cancel_left] at h6

end MoT.Pf.S19_N5g
