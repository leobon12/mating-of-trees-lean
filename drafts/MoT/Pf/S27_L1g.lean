import MoT.Pf.S27_L1e
import MoT.Pf.S27_L1f

/-!
The areas of the disks of the record: from the areas of the raw forest, and the fact that the area of a rooted
disk can be read off the disk. The embedding `d.rep` of a disk is a choice, so the last fact is needed: there is a
Borel set of rooted disks, charged fully by every `diskAt γ 2 l`, on which the area of the chosen embedding is a
Borel function and is the area of the field one started with.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S27_L1

open MoT.For MoT.Pf.S27_F1

/-- Almost surely the label of every entry is a jump time of the path. -/
theorem ae_label_mem {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) : ∀ᵐ r ∂rawForest γ, ∀ n j, r n = some j →
    ∃ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), j.1 = (v : ℝ) := by
  set p := 4 / γ ^ 2 with hp
  filter_upwards [ae_atoms (isPoisson_jumpPoints γ) measurable_jumpPoints one_pos (index_mem hγ),
    ae_label_nonneg γ] with r hr h0 n j hn
  obtain ⟨-, hatoms⟩ := hr
  have epath : (fun t => Phi 1 p (jumpPoints r) t) = rawPath p r := funext fun t => (rawPath_eq p r t).symm
  rw [← hp, epath] at hatoms
  set J := Lev.jumps (rawPath p r)
  set m := Lev.jump (rawPath p r)
  have hB : MeasurableSet ({labelSize j} : Set (ℝ≥0 × ℝ)) := measurableSet_singleton _
  have h1 : (1 : ℝ≥0∞) ≤ jumpPoints r {labelSize j} := by
    have h2 : (r n).elim 0 (fun j => Measure.dirac (labelSize j)) ≤ jumpPoints r :=
      Measure.le_sum (fun k => (r k).elim 0 fun j => Measure.dirac (labelSize j)) n
    have h3 := h2 {labelSize j}
    rw [hn] at h3
    change Measure.dirac (labelSize j) {labelSize j} ≤ _ at h3
    rwa [Measure.dirac_apply_of_mem (mem_singleton _)] at h3
  rw [hatoms] at h1
  unfold Lev.markMeasure at h1
  rw [Measure.sum_apply _ hB] at h1
  have h4 : ∑' v : J, Measure.dirac ((v : ℝ≥0), m v) {labelSize j} ≠ 0 :=
    fun h => by rw [h] at h1; exact not_lt.2 h1 zero_lt_one
  obtain ⟨v, hv⟩ := not_forall.1 fun h => h4 (ENNReal.tsum_eq_zero.2 h)
  rw [Measure.dirac_apply' _ hB] at hv
  have h5 := mem_of_indicator_ne_zero hv
  have h6 : (v : ℝ≥0) = j.1.toNNReal := congrArg Prod.fst (mem_singleton_iff.1 h5)
  refine ⟨v, v.2, ?_⟩
  rw [h6, Real.coe_toNNReal _ (h0 n j hn)]

theorem toForest_disk {γ : ℝ} {s : Side} {r : RawForest} (h : Nice (4 / γ ^ 2) r) {v : ℝ≥0}
    (hv : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r)) {n : ℕ} {j : ℝ × (ℝ × HField)} (hn : r n = some j)
    (hj : j.1 = (v : ℝ)) : (toForest γ s r).disk v = RDisk.mk γ j.2.2 := by
  have hex : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧ ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = v :=
    ⟨hv, j, ⟨n, hn⟩, hj⟩
  show dite _ _ _ = _
  rw [dite_eq_left hex]
  obtain ⟨⟨m, hm⟩, hq⟩ := hex.2.choose_spec
  have hmn : m = n := h.uniq v m n ⟨_, hm, hq⟩ ⟨j, hn, hj⟩
  rw [hmn, hn] at hm
  rw [← Option.some.inj hm]

/-- The marked point measure of the record is that of the entries. -/
theorem markMeasure_toForest {γ : ℝ} {s : Side} {r : RawForest} (h : Nice (4 / γ ^ 2) r)
    (hmem : ∀ n j, r n = some j → ∃ v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r), j.1 = (v : ℝ)) :
    Lev.markMeasure (Lev.jumps (toForest γ s r).path) (toForest γ s r).disk =
      Measure.sum fun n => (r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2) := by
  set J := Lev.jumps (toForest γ s r).path with hJ
  have hJr : J = Lev.jumps (rawPath (4 / γ ^ 2) r) := rfl
  refine Measure.ext fun B hB => ?_
  unfold Lev.markMeasure
  rw [Measure.sum_apply _ hB, Measure.sum_apply _ hB]
  have hdata : ∀ v : J, ∃ n j, r n = some j ∧ j.1 = ((v : ℝ≥0) : ℝ) := by
    intro v
    obtain ⟨n, j, hn, hj, -⟩ := h.mem v v.2
    exact ⟨n, j, hn, hj⟩
  choose N x hx hxa using hdata
  have hinj : Function.Injective N := by
    intro a b hab
    have h4 := hx a
    rw [hab, hx b] at h4
    have h5 : (x b).1 = (x a).1 := congrArg Prod.fst (Option.some.inj h4)
    rw [hxa, hxa, NNReal.coe_inj] at h5
    exact Subtype.ext h5.symm
  have hval : ∀ v : J, ((r (N v)).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)) B =
      Measure.dirac ((v : ℝ≥0), (toForest γ s r).disk v) B := by
    intro v
    rw [hx v]
    show Measure.dirac ((x v).1.toNNReal, RDisk.mk γ (x v).2.2) B = _
    rw [toForest_disk h (hJr ▸ v.2) (hx v) (hxa v), hxa, Real.toNNReal_coe]
  rw [← tsum_congr hval]
  refine hinj.tsum_eq (f := fun n => ((r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)) B) ?_
  intro n hn
  cases hrn : r n with
  | none =>
    refine absurd ?_ hn
    show ((r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)) B = 0
    rw [hrn]
    rfl
  | some j =>
    obtain ⟨v, hv, hjv⟩ := hmem n j hrn
    refine ⟨⟨v, hJr ▸ hv⟩, ?_⟩
    exact h.uniq v _ _ ⟨x ⟨v, hJr ▸ hv⟩, hx _, hxa _⟩ ⟨j, hrn, hjv⟩

/-- **The record is an a.e. measurable function of the raw forest**: the statement of `MoT.For.aemeasurable_toForest`. -/
theorem aemeasurable_toForest {γ : ℝ} {s : Side} (hγ : γ ∈ Ioo (√2) 2) :
    AEMeasurable (toForest γ s) (rawForest γ) := by
  set c : Forest γ s → ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × RDisk γ)) × Prop :=
    fun F => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path) with hc
  set c' : RawForest → ((ℝ≥0 → ℝ) × Measure (ℝ≥0 × RDisk γ)) × Prop := fun r =>
    ((Lev.path (fun t r => rawPath (4 / γ ^ 2) r t) r,
      Measure.sum fun n => (r n).elim 0 fun j => Measure.dirac (j.1.toNNReal, RDisk.mk γ j.2.2)), True) with hc'
  have hc'm : Measurable c' := by
    refine Measurable.prodMk (Measurable.prodMk ?_ ?_) measurable_const
    · exact measurable_pi_iff.2 fun t => (l1_path hγ).1 t
    · have hg : Measurable fun j : ℝ × (ℝ × HField) => (j.1.toNNReal, RDisk.mk γ j.2.2) :=
        measurable_fst.real_toNNReal.prodMk ((RDisk.measurable_mk γ).comp (measurable_snd.comp measurable_snd))
      exact measurable_sum_dirac hg
  have hgood : ∀ᵐ r ∂rawForest γ, c (toForest γ s r) = c' r := by
    have hcad := (l1_path hγ).2.toIsLevy.cadlag
    filter_upwards [ae_nice hγ, ae_label_mem hγ, hcad] with r h1 h2 h3
    refine Prod.ext (Prod.ext rfl ?_) (eq_true ?_)
    · exact markMeasure_toForest h1 h2
    · exact h3
  obtain ⟨N, hsub, hN, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have heq : ∀ r ∉ N, c (toForest γ s r) = c' r := fun r hr => by
    by_contra h
    exact hr (hsub h)
  set g : RawForest → Forest γ s := fun r => if r ∈ N then default else toForest γ s r with hg
  have hgm : Measurable g := by
    refine measurable_comap_iff.2 ?_
    have e : c ∘ g = fun r => if r ∈ N then c default else c' r := by
      funext r
      by_cases hr : r ∈ N
      · simp only [Function.comp_apply, hg, ite_eq_left hr]
      · simp only [Function.comp_apply, hg, ite_eq_right hr, heq r hr]
    show Measurable (c ∘ g)
    rw [e]
    exact Measurable.ite hN measurable_const hc'm
  refine ⟨g, hgm, ?_⟩
  have h0 : ∀ᵐ r ∂rawForest γ, r ∉ N := compl_mem_ae_iff.2 hN0
  filter_upwards [h0] with r hr
  simp only [hg, ite_eq_right hr]

/-- **27.L1, the areas of the record**: the statement of `MoT.For.l1_areas_record`, from the facts used for
`l1_areas_of` and the Borel reading of the area of a rooted disk. -/
theorem l1_areas_record_of (hseed : ∀ {γ : ℝ}, γ ∈ Ioo (0 : ℝ) 2 → IsProbabilityMeasure (diskSeed γ))
    (hmeas : ∀ {γ : ℝ}, γ ∈ Ioo (0 : ℝ) 2 → ∀ U : Window, Measurable (qArea γ : Fld U → Measure ℂ))
    (hmom : ∀ {γ : ℝ}, γ ∈ Ioo (√2) 2 → ∀ q ∈ Ioo (0 : ℝ) (4 / γ ^ 2), ∃ C : ℝ≥0∞, C < ⊤ ∧
      ∀ l : ℝ, 0 < l → ∫⁻ h, qArea γ h univ ^ q ∂diskAt γ 2 l ≤ C * ENNReal.ofReal (l ^ (2 * q)))
    (hrep : ∀ {γ : ℝ}, γ ∈ Ioo (√2) 2 → ∃ G : Set (RDisk γ), MeasurableSet G ∧
      (Measurable fun d : G => qArea γ (d : RDisk γ).rep univ) ∧
      ∀ l : ℝ, 0 < l → ∀ᵐ h ∂diskAt γ 2 l,
        RDisk.mk γ h ∈ G ∧ qArea γ (RDisk.mk γ h).rep univ = qArea γ h univ)
    {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) (s : Side) :
    ∀ᵐ F ∂forestLaw γ s, ∀ t : ℝ≥0,
      (∑' v : (Lev.jumps F.path ∩ Iic t : Set ℝ≥0), qArea γ (F.disk v).rep univ) < ⊤ := by
  have hγ0 : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have : IsProbabilityMeasure (diskSeed γ) := hseed hγ0
  obtain ⟨G, hG, hGm, hGae⟩ := hrep hγ
  set p := 4 / γ ^ 2 with hp
  -- the area of a rooted disk, `⊤` off the good set
  set f : RDisk γ → ℝ≥0∞ := fun d => if d ∈ G then qArea γ d.rep univ else ⊤ with hf
  have hfm : Measurable f :=
    Measurable.dite (s := G) (f := fun d : G => qArea γ (d : RDisk γ).rep univ) (g := fun _ => ⊤)
      hGm measurable_const hG
  set g : ℕ → ℝ≥0 × RDisk γ → ℝ≥0∞ := fun T x => (Iic (T : ℝ≥0)).indicator 1 x.1 * f x.2 with hg
  have hgm : ∀ T, Measurable (g T) := fun T =>
    ((measurable_one.indicator measurableSet_Iic).comp measurable_fst).mul (hfm.comp measurable_snd)
  set Q : Forest γ s → Prop := fun F =>
    ∀ T : ℕ, ∫⁻ x, g T x ∂Lev.markMeasure (Lev.jumps F.path) F.disk < ⊤ with hQ
  have hint : ∀ (J : Set ℝ≥0) (D : ℝ≥0 → RDisk γ) (T : ℕ),
      ∫⁻ x, g T x ∂Lev.markMeasure J D = ∑' v : J, g T ((v : ℝ≥0), D v) := by
    intro J D T
    unfold Lev.markMeasure
    rw [lintegral_sum_measure]
    exact tsum_congr fun v => lintegral_dirac' _ (hgm T)
  -- `Q` gives the claim
  have himp : ∀ F : Forest γ s, Q F → ∀ t : ℝ≥0,
      (∑' v : (Lev.jumps F.path ∩ Iic t : Set ℝ≥0), qArea γ (F.disk v).rep univ) < ⊤ := by
    intro F hF t
    obtain ⟨T, hT⟩ := exists_nat_ge t
    have h1 := hF T
    rw [hint] at h1
    have h2 : ∀ v : Lev.jumps F.path, f (F.disk v) < ⊤ ∨ T < (v : ℝ≥0) := by
      intro v
      by_cases hv : (v : ℝ≥0) ≤ T
      · left
        have h3 := lt_of_le_of_lt (ENNReal.le_tsum v) h1
        simp only [hg] at h3
        rwa [indicator_of_mem (mem_Iic.2 hv), Pi.one_apply, one_mul] at h3
      · exact Or.inr (not_le.1 hv)
    set ι : (Lev.jumps F.path ∩ Iic t : Set ℝ≥0) → Lev.jumps F.path := fun v => ⟨v.1, v.2.1⟩ with hι
    have hinj : Function.Injective ι := fun a b h => by
      have h' : a.1 = b.1 := congrArg (fun w : Lev.jumps F.path => (w : ℝ≥0)) h
      exact Subtype.ext h'
    refine lt_of_le_of_lt ?_ h1
    refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    have hvT : (v.1 : ℝ≥0) ≤ T := le_trans v.2.2 hT
    have hfin : f (F.disk v.1) < ⊤ := (h2 (ι v)).resolve_right (not_lt.2 hvT)
    have hmem : F.disk v.1 ∈ G := by
      by_contra hc
      simp only [hf, ite_eq_right hc, lt_self_iff_false] at hfin
    show qArea γ (F.disk v.1).rep univ ≤ (Iic (T : ℝ≥0)).indicator 1 v.1 * f (F.disk v.1)
    rw [indicator_of_mem (mem_Iic.2 hvT), Pi.one_apply, one_mul]
    simp only [hf, ite_eq_left hmem, le_refl]
  have hQm : MeasurableSet {F : Forest γ s | Q F} := by
    have hmm : Measurable fun F : Forest γ s => Lev.markMeasure (Lev.jumps F.path) F.disk :=
      measurable_snd.comp (measurable_fst.comp (comap_measurable fun F : Forest γ s =>
        ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path)))
    have e : {F : Forest γ s | Q F} =
        ⋂ T : ℕ, {F | ∫⁻ x, g T x ∂Lev.markMeasure (Lev.jumps F.path) F.disk < ⊤} := by
      ext F
      simp only [hQ, mem_ofPred_eq, mem_iInter]
    rw [e]
    exact MeasurableSet.iInter fun T =>
      measurableSet_lt ((Measure.measurable_lintegral (hgm T)).comp hmm) measurable_const
  -- the raw forests
  have hraw : ∀ᵐ r ∂rawForest γ, ∀ n x, r n = some x →
      RDisk.mk γ x.2.2 ∈ G ∧ qArea γ (RDisk.mk γ x.2.2).rep univ = qArea γ x.2.2 univ := by
    set A : HField → ℝ≥0∞ := fun h => qArea γ h univ with hAd
    have hA : Measurable A := (Measure.measurable_coe MeasurableSet.univ).comp (hmeas hγ0 _)
    have hA' : Measurable fun h : HField => f (RDisk.mk γ h) := hfm.comp (RDisk.measurable_mk γ)
    set good : Set HField := {h | f (RDisk.mk γ h) = A h ∧ RDisk.mk γ h ∈ G} with hgood
    have hgm' : MeasurableSet good :=
      (measurableSet_eq_fun hA' hA).inter (RDisk.measurable_mk γ hG)
    have hgae : ∀ l : ℝ, 0 < l → ∀ᵐ h ∂diskAt γ 2 l, h ∈ good := by
      intro l hl
      filter_upwards [hGae l hl] with h hh
      refine ⟨?_, hh.1⟩
      simp only [hf, ite_eq_left hh.1]
      exact hh.2
    set μ : Measure (ℝ × ℝ) := (volume.restrict (Ioi (0 : ℝ))).prod (jumpMeas p) with hμ
    have : SigmaFinite (jumpMeas p) := by unfold jumpMeas; infer_instance
    set Qc := poissonSeq μ with hQc
    set H : Measure (ℕ → HField) := Measure.infinitePi fun _ : ℕ => diskSeed γ with hH
    have hr : rawForest γ = (Qc.prod H).map (attachDisk γ) := by
      have e : asProb (diskSeed γ) = diskSeed γ := by
        unfold asProb
        exact ite_eq_left (inferInstance : IsProbabilityMeasure (diskSeed γ))
      unfold rawForest
      rw [e]
    have hres : ∀ l, Measurable (resize γ l) := fun l => (measurable_resize γ).comp measurable_prodMk_left
    have hpos : ∀ᵐ z ∂Qc, ∀ n x, z n = some x → 0 < x.2 := by
      have h0 : μ (univ ×ˢ Iic (0 : ℝ)) = 0 := by
        have : jumpMeas p (Iic 0) = 0 := by
          unfold jumpMeas
          refine withDensity_absolutelyContinuous _ _ ?_
          rw [Measure.restrict_apply measurableSet_Iic, Iic_inter_Ioi, Ioc_self, measure_empty]
        rw [hμ, Measure.prod_prod, this, mul_zero]
      filter_upwards [ae_entry_notMem μ (MeasurableSet.univ.prod measurableSet_Iic) h0] with z hz n x hn
      exact not_le.1 fun h => hz n x hn ⟨mem_univ _, h⟩
    rw [ae_all_iff]
    intro n
    have hmo : MeasurableSet {r : RawForest | ∀ x, r n = some x → x.2.2 ∈ good} := by
      have e : {r : RawForest | ∀ x, r n = some x → x.2.2 ∈ good} =
          (fun r : RawForest => r n) ⁻¹' (some '' {x : ℝ × (ℝ × HField) | x.2.2 ∉ good})ᶜ := by
        ext r
        simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, mem_image, not_exists, not_and]
        constructor
        · intro h x hx he
          exact hx (h x he.symm)
        · intro h x hx
          by_contra hc
          exact h x hc hx.symm
      rw [e]
      exact measurable_pi_apply n (measurableSet_some
        ((measurable_snd.comp measurable_snd) hgm').compl).compl
    have key : ∀ᵐ r ∂rawForest γ, ∀ x, r n = some x → x.2.2 ∈ good := by
      have hm2 : MeasurableSet {z : RawChain ℝ × (ℕ → HField) |
          ∀ x, attachDisk γ z n = some x → x.2.2 ∈ good} := hmo.preimage (measurable_attachDisk γ)
      rw [hr, ae_map_iff (measurable_attachDisk γ).aemeasurable hmo, Measure.ae_prod_iff_ae_ae hm2]
      filter_upwards [hpos] with z hz
      cases hzn : z n with
      | none =>
        refine ae_of_all _ fun h x hx => ?_
        have e : attachDisk γ (z, h) n = (z n).map fun j => (j.1, j.2, resize γ j.2 (h n)) := rfl
        rw [e, hzn] at hx
        exact absurd hx (by simp)
      | some y =>
        have h3 := hgae y.2 (hz n y hzn)
        rw [diskAt_eq_resize, ae_map_iff (p := fun h => h ∈ good) (hres _).aemeasurable hgm'] at h3
        have h5 := (measurePreserving_eval_infinitePi (fun _ : ℕ => diskSeed γ) n).quasiMeasurePreserving.ae h3
        filter_upwards [h5] with h hh x hx
        have e : attachDisk γ (z, h) n = some (y.1, y.2, resize γ y.2 (h n)) :=
          attach_apply γ h (k := n) (a := y.1) (l := y.2) hzn
        rw [e] at hx
        rw [← Option.some.inj hx]
        exact hh
    filter_upwards [key] with r hr' x hx
    obtain ⟨h1, h2⟩ := hr' x hx
    refine ⟨h2, ?_⟩
    have h1' : (if RDisk.mk γ x.2.2 ∈ G then qArea γ (RDisk.mk γ x.2.2).rep univ else ⊤) = A x.2.2 := h1
    rwa [ite_eq_left h2] at h1'
  have hQraw : ∀ᵐ r ∂rawForest γ, Q (toForest γ s r) := by
    filter_upwards [ae_nice hγ, l1_areas_of hseed hmeas hmom hγ, hraw] with r h1 h2 h3 T
    set F := toForest γ s r with hF
    have hpath : F.path = rawPath p r := rfl
    rw [hint]
    refine lt_of_le_of_lt ?_ (h2 (T : ℝ))
    have hdata : ∀ v : Lev.jumps F.path, ∃ n x, r n = some x ∧ x.1 = ((v : ℝ≥0) : ℝ) ∧
        F.disk (v : ℝ≥0) = RDisk.mk γ x.2.2 := by
      intro v
      have hv : (v : ℝ≥0) ∈ Lev.jumps (rawPath p r) := hpath ▸ v.2
      obtain ⟨n, j, hn, hj, -⟩ := h1.mem _ hv
      have hex : (v : ℝ≥0) ∈ Lev.jumps (rawPath (4 / γ ^ 2) r) ∧
          ∃ q : ℝ × ℝ × HField, (∃ n, r n = some q) ∧ q.1 = ((v : ℝ≥0) : ℝ) := ⟨hv, j, ⟨n, hn⟩, hj⟩
      obtain ⟨⟨m, hm⟩, hq⟩ := hex.2.choose_spec
      refine ⟨m, hex.2.choose, hm, hq, ?_⟩
      show dite _ _ _ = _
      rw [dite_eq_left hex]
    choose N x hx hxa hxd using hdata
    have hinj : Function.Injective N := by
      intro a b hab
      have h4 := hx a
      rw [hab, hx b] at h4
      have h5 : (x b).1 = (x a).1 := congrArg Prod.fst (Option.some.inj h4)
      rw [hxa, hxa, NNReal.coe_inj] at h5
      exact Subtype.ext h5.symm
    refine le_trans (ENNReal.tsum_le_tsum fun v => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
    show (Iic (T : ℝ≥0)).indicator 1 (v : ℝ≥0) * f (F.disk v) ≤
      (r (N v)).elim 0 fun y => if y.1 ≤ (T : ℝ) then qArea γ y.2.2 univ else 0
    rw [hx v]
    show _ ≤ if (x v).1 ≤ (T : ℝ) then qArea γ (x v).2.2 univ else 0
    by_cases hv : (v : ℝ≥0) ≤ (T : ℝ≥0)
    · have hv' : (x v).1 ≤ (T : ℝ) := by
        rw [hxa]
        exact_mod_cast hv
      obtain ⟨hmem, harea⟩ := h3 _ _ (hx v)
      rw [indicator_of_mem (mem_Iic.2 hv), Pi.one_apply, one_mul, ite_eq_left hv', hxd]
      simp only [hf, ite_eq_left hmem, harea, le_refl]
    · rw [indicator_of_notMem (mt mem_Iic.1 hv), zero_mul]
      exact zero_le
  show ∀ᵐ F ∂(rawForest γ).map (toForest γ s), _
  exact ((ae_map_iff (aemeasurable_toForest hγ) hQm).2 hQraw).mono himp

end MoT.Pf.S27_L1
