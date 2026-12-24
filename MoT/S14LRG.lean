import MoT.S26TR12FA
import MoT.S27FOB
import MoT.S14LRDef

/-!
# DMS 1.14, reflection, part G: the laws are exchanged

`seed_flip`: the law of the disk modulo size is invariant under the reflection. `forest_reflect`: the mirrored forest of side `s` has the law of the forest of
side `s.opp`. `wedge_reflect`: the wedge is symmetric. `record_reflect`: both together.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.S13X MoT.S27FO

variable {γ : ℝ} {s : Side}

/-! ## The disks -/

theorem weight_map {X : Type} [MeasurableSpace X] {μ : Measure X} {T : X → X} (hT : Measurable T) (h : μ.map T = μ) {f : X → ℝ} (hf : Measurable f)
    (hfT : ∀ x, f (T x) = f x) : (IGBlueprint.normalize (weight μ f)).map T = IGBlueprint.normalize (weight μ f) := by
  have h1 : (weight μ f).map T = weight μ f := by
    unfold weight
    ext B hB
    rw [Measure.map_apply hT hB, withDensity_apply _ (hT hB), withDensity_apply _ hB]
    conv_rhs => rw [← h]
    rw [setLIntegral_map hB hf.ennreal_ofReal hT]
    simp only [hfT]
  unfold IGBlueprint.normalize
  rw [Measure.map_smul _ hT.aemeasurable, h1]

theorem seed_flip (γ : ℝ) : (diskSeed γ).map Anc.flip = diskSeed γ := by
  unfold diskSeed
  refine weight_map measurable_flip ?_ ((S04C3.meas_perimeter γ).pow_const _) (fun h => by rw [S26TR12.per_flip])
  have hg : ∀ᵐ p ∂fieldSample hWin latH, S06O2.GoodTwo p.1 := Measure.quasiMeasurePreserving_fst.ae S06O2.ae_goodTwo
  have ha : AEMeasurable (fun p : TwoSided × HField => beadOf γ (wedgeDrift γ 2) 2 (p, 0)) (fieldSample hWin latH) :=
    SRO3.aemeasurable_radField (X := fun p : TwoSided × HField => fun x => 0 + hat 2 (wedgeDrift γ 2) p.1 x) γ
      (measurable_const.add ((MoT.measurable_hat 2 _).comp (measurable_fst.fst.prodMk measurable_snd))) measurable_snd
      (hg.mono fun _ h => S04C1.good_max zero_le_two _ _ h)
  have hT : Measurable (Prod.map (id : TwoSided → TwoSided) (Anc.flip : HField → HField)) := measurable_id.prodMap measurable_flip
  have h1 : (fieldSample hWin latH).map (Prod.map id Anc.flip) = fieldSample hWin latH := by
    unfold fieldSample
    rw [← Measure.map_prod_map _ _ measurable_id measurable_flip, Measure.map_id]
    exact congrArg _ S03F3.symm_half.2.1.2
  rw [AEMeasurable.map_map_of_aemeasurable measurable_flip.aemeasurable ha]
  conv_rhs => rw [← h1]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [h1]; exact ha) hT.aemeasurable]
  exact Measure.map_congr (hg.mono fun p hp => S04C1.flip_rad (S04C1.good_max zero_le_two _ _ hp) p.2)

theorem flip_resize (γ l : ℝ) (h : HField) : Anc.flip (resize γ l h) = resize γ l (Anc.flip h) := by
  unfold resize
  rw [S26TR12.per_flip]; exact S24BRB.flip_shift h _

/-! ## The list of jumps with disks -/

/-- Mirror the fields of a list. -/
def flipR (r : RawForest) : RawForest := fun n => (r n).map fun q => (q.1, q.2.1, Anc.flip q.2.2)

theorem measurable_flipR : Measurable flipR := by
  have h : Measurable fun q : ℝ × HField => (q.1, Anc.flip q.2) := measurable_fst.prodMk (measurable_flip.comp measurable_snd)
  exact RawChain.measurable_map h

theorem raw_flip (hγ : γ ∈ Ioo (√2) 2) : (rawForest γ).map flipR = rawForest γ := by
  have hp := GEN.isProb_diskSeed (γ := γ) ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have hm : Measurable fun (c : ℕ → HField) i => Anc.flip (c i) := measurable_pi_iff.2 fun i => measurable_flip.comp (measurable_pi_apply i)
  have h1 : (Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ)).map (fun c i => Anc.flip (c i)) = Measure.infinitePi fun _ : ℕ => asProb (diskSeed γ) := by
    rw [asProb_eq]
    have := Measure.infinitePi_map_pi (fun _ : ℕ => diskSeed γ) (fun _ => measurable_flip)
    rw [this]; simp only [seed_flip]
  unfold rawForest
  rw [Measure.map_map measurable_flipR (S34J1.measurable_attachDisk γ)]
  have e : flipR ∘ attachDisk γ = attachDisk γ ∘ Prod.map id fun c i => Anc.flip (c i) := by
    funext q n
    show ((q.1 n).map _).map _ = (q.1 n).map _
    rw [Option.map_map]
    congr 1; funext j
    show (j.1, j.2, Anc.flip (resize γ j.2 (q.2 n))) = _
    rw [flip_resize]; rfl
  rw [e, ← Measure.map_map (S34J1.measurable_attachDisk γ) (measurable_id.prodMap hm), ← Measure.map_prod_map _ _ measurable_id hm, Measure.map_id, h1]

theorem points_flipR (r : RawForest) : points (flipR r) = points r := by
  ext B hB
  rw [points_apply _ hB, points_apply _ hB]
  refine tsum_congr fun n => ?_
  unfold flipR; cases r n <;> rfl

theorem rawPath_flipR (p : ℝ) (r : RawForest) : rawPath p (flipR r) = rawPath p r := by rw [rawPath_eq, rawPath_eq, points_flipR]

theorem toForest_flipR {r : RawForest} (H : Reg (4 / γ ^ 2) r) (s : Side) : toForest γ s.opp (flipR r) = Forest.reflect (toForest γ s r) := by
  have H' : Reg (4 / γ ^ 2) (flipR r) := by unfold S27FO.Reg; rw [rawPath_flipR, points_flipR]; exact H
  have h1 : (toForest γ s.opp (flipR r)).path = (Forest.reflect (toForest γ s r)).path := rawPath_flipR _ r
  have h2 : (toForest γ s.opp (flipR r)).disk = (Forest.reflect (toForest γ s r)).disk := funext fun v => by
    by_cases hv : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) r)
    · have hv' : v ∈ Lev.jumps (rawPath (4 / γ ^ 2) (flipR r)) := by rwa [rawPath_flipR]
      show _ = RDisk.reflect γ ((toForest γ s r).disk v)
      obtain ⟨n, q, k1, k2, -⟩ := H.exists_entry hv
      have k3 : flipR r n = some (q.1, q.2.1, Anc.flip q.2.2) := by unfold flipR; rw [k1]; rfl
      rw [H'.toForest_disk hv', H.toForest_disk hv, RDisk.reflect_mk, H'.disk_eq k3 k2, H.disk_eq k1 k2]
    · have hv' : v ∉ Lev.jumps (rawPath (4 / γ ^ 2) (flipR r)) := by rwa [rawPath_flipR]
      rw [(toForest γ s.opp (flipR r)).off v hv', (Forest.reflect (toForest γ s r)).off v hv]
  generalize toForest γ s.opp (flipR r) = F at h1 h2
  generalize Forest.reflect (toForest γ s r) = G at h1 h2
  cases F; cases G
  subst h1 h2; rfl

/-! ## The laws -/

theorem measurable_reflect : Measurable (Forest.reflect : Forest γ s → Forest γ s.opp) := by
  refine measurable_comap_iff.2 ?_
  have e : ((fun F : Forest γ s.opp => ((F.path, Lev.markMeasure (Lev.jumps F.path) F.disk), IsCadlag F.path)) ∘ (Forest.reflect : Forest γ s → Forest γ s.opp)) =
      fun F => ((F.path, (Lev.markMeasure (Lev.jumps F.path) F.disk).map (Prod.map id (RDisk.reflect γ))), IsCadlag F.path) := by
    funext F
    rw [S32L5.map_markMeasure _ _ RDisk.measurable_reflect]; rfl
  rw [e]
  have h := S33P3A.measurable_rec (γ := γ) (e := s)
  exact ((h.fst.fst).prodMk ((Measure.measurable_map _ (measurable_id.prodMap RDisk.measurable_reflect)).comp h.fst.snd)).prodMk h.snd

/-- **The mirrored forest has the law of the forest of the other side.** -/
theorem forest_reflect (hγ : γ ∈ Ioo (√2) 2) (s : Side) : HasLawOn (forestLaw γ s) Forest.reflect (forestLaw γ s.opp) := by
  refine ⟨measurable_reflect.aemeasurable, ?_⟩
  have a1 := Pf.S27_L1.aemeasurable_toForest (s := s) hγ
  have a2 := Pf.S27_L1.aemeasurable_toForest (s := s.opp) hγ
  unfold forestLaw
  rw [AEMeasurable.map_map_of_aemeasurable measurable_reflect.aemeasurable a1]
  conv_rhs => rw [← raw_flip hγ]
  rw [AEMeasurable.map_map_of_aemeasurable (by rw [raw_flip hγ]; exact a2) measurable_flipR.aemeasurable]
  exact Measure.map_congr ((regular hγ).mono fun r hr => (toForest_flipR hr s).symm)

/-- **The wedge is symmetric**, as a law of chains. -/
theorem wedge_reflect (hγ : γ ∈ Ioo 0 2) (W : ℝ) : HasLawOn (wedge γ W) (cF γ) (wedge γ W) := by
  refine ⟨measurable_cF.aemeasurable, ?_⟩
  conv_lhs => rw [show wedge γ W = (rawWedge γ W).map (plainBeads γ) from rfl, Measure.map_map measurable_cF (measurable_plainBeads γ)]
  rw [← (rawWedge_flip hγ W).2]
  exact congrArg (fun f => (rawWedge γ W).map f) (funext fun r => cF_plain r)

theorem measurable_mirrorRec : Measurable (mirrorRec γ s) := measurable_cF.prodMap measurable_reflect

/-- **The mirrored record has the law of the record of the other side.** -/
theorem record_reflect (hγ : γ ∈ Ioo (√2) 2) (W : ℝ) (s : Side) :
    HasLawOn ((wedge γ W).prod (forestLaw γ s)) (mirrorRec γ s) ((wedge γ W).prod (forestLaw γ s.opp)) := by
  have hγ' : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  refine ⟨measurable_mirrorRec.aemeasurable, ?_⟩
  have h := Measure.map_prod_map (wedge γ W) (forestLaw γ s) (measurable_cF (γ := γ)) (measurable_reflect (γ := γ) (s := s))
  rw [(wedge_reflect hγ' W).2, (forest_reflect hγ s).2] at h
  exact h.symm

end MoT.S14LR
