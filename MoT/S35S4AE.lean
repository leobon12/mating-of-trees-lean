import MoT.S35S4AD
import MoT.S35J2

/-!
# Piece 35.S4a, part E: almost every sample satisfies the hypotheses of part D

The exterior chain has the law of the wedge of weight `k - 2`, whose two banks are good (33.P1b for both sides); the two forests have the law
`For.forestLaw`; all disks can be read in every chart (as in `S34J1F`); size and root of the disks are 35.J2 and 33.J1.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4A

open MoT.For MoT.S34J1 MoT.Sk33 MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → Forest γ e.opp}

/-- The law of the forest below the bank `e`. -/
theorem low_law (H : Full γ P h c F) (e : Side) : HasLawOn P (F e) (forestLaw γ e.opp) := by
  have := H.prob
  have hp : IsProbabilityMeasure ((thickField γ (topW γ)).prod (adjLaw (ctr γ) 0 0)) := by
    rw [← H.setting.law.2]; exact (Measure.isProbabilityMeasure_map_iff H.setting.law.1).2 this
  have h1 : HasLawOn P (fun ω => (F .left ω, F .right ω)) ((forestLaw γ Side.left.opp).prod (forestLaw γ Side.right.opp)) :=
    HasLawOn.trans' H.law ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  cases e
  · show HasLawOn P (fun ω => Prod.fst (F .left ω, F .right ω)) _
    exact HasLawOn.trans' h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · show HasLawOn P (fun ω => Prod.snd (F .left ω, F .right ω)) _
    exact HasLawOn.trans' h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

omit [MeasurableSpace Ω] in
/-- The code below zero is the path of the added forest. -/
theorem code_neg (e : Side) (ω : Ω) {t : ℝ} (ht : t < 0) :
    ((Sk35.figOf h c F ω).code e).path t = Function.leftLim (F e ω).path (-t).toNNReal := by
  cases e <;> exact ite_eq_right (not_le.2 ht)

theorem jump_below {x : ℝ≥0 → ℝ} {p : ℝ → ℝ} (hx : IsCadlag x) (hp : ∀ t < 0, p t = Function.leftLim x (-t).toNNReal) {v : ℝ≥0} (hv : 0 < v) :
    -Lev.jump p (-(v : ℝ)) = Lev.jump x v := by
  unfold Lev.jump
  rw [Zip.leftLim_leftLim hx v hp, hp _ (by simpa using hv), neg_neg, Real.toNNReal_coe]; ring

/-- A set of fields as in `S34J1F`: invariant, carries the disks of the chain and of all forests, and its fields can be read in every chart. -/
theorem ae_disks (hγ : Range γ) (H : Full γ P h c F) : ∃ (A : Set HField) (hA : ∀ a b : ℝ, 0 < a → ∀ f, chg γ hWin (affChart a b) f ∈ A ↔ f ∈ A),
    (∀ f ∈ A, Nice γ f) ∧ ∀ᵐ ω ∂P, ∀ e, (∀ r, plainBeads γ r = For.exterior γ e (one (h ω, c ω)) → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      (∀ v, diskSet γ A hA ((forestOf γ (h ω, c ω) e).disk v) ∨ (forestOf γ (h ω, c ω) e).disk v = default) ∧
      ∀ v, diskSet γ A hA ((F e ω).disk v) ∨ (F e ω).disk v = default := by
  have hγ' := Zrange hγ
  have := H.prob
  have hs : SFinite (diskSeed γ) := by have := MoT.GEN.isProb_diskSeed hγ'; infer_instance
  have hs' : SFinite (diskField γ 2) := by unfold diskField; infer_instance
  obtain ⟨A, a1, a2, a3, a4, a5⟩ := exists_full (μ := diskField γ 2 + diskSeed γ) hγ' (ae_add_measure_iff.2 ⟨field_full2 hγ, seed_full2 hγ⟩)
  obtain ⟨b1, b2⟩ := ae_add_measure_iff.1 a3
  refine ⟨A, a4, fun f hf => (a2 f hf).nice hγ', ae_all_iff.2 fun e => ?_⟩
  have h1 := HasLawOn.ae (side_law hγ H.setting e) (p := fun q => (∀ r, plainBeads γ r = q.1 → ∀ i, (r i).isSome → fieldAt r i ∈ A) ∧
      ∀ v, diskSet γ A a4 (q.2.disk v) ∨ q.2.disk v = default) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (wedge_ae hγ a1 a4 b1), Measure.quasiMeasurePreserving_snd.ae (forest_ae hγ e a1 a4 a5 b2)]
      with q hq1 hq2
    exact ⟨hq1, hq2⟩)
  filter_upwards [h1, HasLawOn.ae (low_law H e) (forest_ae hγ e.opp a1 a4 a5 b2)] with ω k1 k2
  exact ⟨k1.1, k1.2, k2⟩

/-- Both banks of the exterior, and both forests. -/
theorem ae_parts (hγ : Range γ) (H : Full γ P h c F) : ∀ᵐ ω ∂P, ∀ e,
    (∀ r, plainBeads γ r = For.exterior γ e (one (h ω, c ω)) → ∀ t, BankOK γ r t) ∧
    (Lev.IsGoodPath (forestOf γ (h ω, c ω) e).path ∧ Continuous (contourPt γ bare (forestOf γ (h ω, c ω) e))) ∧
    Lev.IsGoodPath (F e ω).path ∧ Continuous (contourPt γ bare (F e ω)) := by
  have hf : ∀ s, ∀ᵐ F ∂forestLaw γ s, Lev.IsGoodPath F.path ∧ Continuous (contourPt γ bare F) := fun s => by
    filter_upwards [ae_good (s := s) hγ, MoT.S27F6.ae_filled (s := s) hγ] with F h1 h2 using ⟨h1.1, h2.2.1⟩
  refine ae_all_iff.2 fun e => ?_
  have h1 := HasLawOn.ae (side_law hγ H.setting e) (p := fun q => ((∀ r, plainBeads γ r = q.1 → GoodExt γ .left r) ∧
      ∀ r, plainBeads γ r = q.1 → GoodExt γ .right r) ∧ Lev.IsGoodPath q.2.path ∧ Continuous (contourPt γ bare q.2)) (by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (S33P1.good_ext_aux hγ .left).2, Measure.quasiMeasurePreserving_fst.ae (S33P1.good_ext_aux hγ .right).2,
      Measure.quasiMeasurePreserving_snd.ae (hf e)] with q q1 q2 q3
    exact ⟨⟨q1, q2⟩, q3⟩)
  filter_upwards [h1, HasLawOn.ae (low_law H e) (hf e.opp)] with ω k1 k2
  refine ⟨fun r hr t => ?_, k1.2, k2⟩
  cases t
  · exact bank_ok (k1.1.2 r hr) rfl
  · exact bank_ok (k1.1.1 r hr) rfl

/-- **35.S4a.** -/
theorem side_space' (hγ : Range γ) (H : Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, IsExtList γ (h ω, c ω) e d →
      let X := forestOf γ (h ω, c ω) e
      Sk35.DiskSpace γ e ((Sk35.figOf h c F ω).code e) (sideSpace γ d.out X (F e ω)) (skel γ d.out X (F e ω)) (DiskAt γ d.out X (F e ω)) := by
  have hγ' := Zrange hγ
  obtain ⟨A, hA, hN, hae⟩ := ae_disks hγ H
  filter_upwards [hae, ae_parts hγ H, ext_list hγ H.setting, MoT.S35J2.marked_jumps hγ H, MoT.S33J1.chord_match hγ H.setting] with ω k1 k2 k3 k4 k5 e d hd
  intro X
  have hd' := (k3 e).2 d hd
  obtain ⟨p1, p2, p3⟩ := k1 e
  obtain ⟨q1, q2, q3⟩ := k2 e
  have hJ := (k4 e d hd).2
  have M := (k5 e).2.2 d hd
  -- a disk of positive perimeter is not the default one
  have pos : ∀ {g : HField}, 0 < perim γ g → RDisk.mk γ g ≠ default := fun {g} h1 h2 => by
    obtain ⟨c', rfl⟩ := (mk_default hγ'.1).1 h2
    unfold perim at h1; rw [rootLen_const hγ'.1] at h1; simp at h1
  have hsize : ∀ r φ g, DiskAt γ d.out X (F e ω) r φ g → 0 < perim γ g := fun r φ g hD => by
    obtain ⟨g1, -, g3, -⟩ := hJ r φ g hD
    rw [g3]; exact neg_pos.2 g1
  have nX : ∀ v ∈ Lev.jumps X.path, (X.disk v).rep ∈ A := fun v hv => by
    have h1 := hsize _ _ _ (.circle v hv)
    have h2 := (p2 v).resolve_right fun h2 => pos h1 ((RDisk.mk_rep _).trans h2)
    rw [← RDisk.mk_rep (X.disk v)] at h2
    exact h2
  have nG : ∀ v ∈ Lev.jumps (F e ω).path, ((F e ω).disk v).rep ∈ A := fun v hv => by
    have h1 := hsize _ _ _ (.below v hv)
    have h2 := (p3 v).resolve_right fun h2 => pos h1 ((RDisk.mk_rep _).trans h2)
    rw [← RDisk.mk_rep ((F e ω).disk v)] at h2
    exact h2
  have uX : ForOK X := by
    refine ⟨q2.1, q2.2, fun v hv => hN _ (nX v hv), fun v hv => ?_⟩
    obtain ⟨U, b, -, -, -, hmk, hp⟩ := M.circle v hv
    obtain ⟨a, b', ha, he⟩ := S35S4B.same_of_mk ((RDisk.mk_rep (X.disk v)).trans hmk.symm)
    rw [← hp, he, perim_aff (hN _ (nX v hv)) b' ha]
  have uG : ForOK (F e ω) := by
    refine ⟨q3.1, q3.2, fun v hv => hN _ (nG v hv), fun v hv => ?_⟩
    rw [(hJ _ _ _ (.below v hv)).2.2.1]
    exact jump_below q3.1.cadlag (fun t ht => code_neg e ω ht) (S33J1.jump_pos hv)
  refine disk_space ⟨uX, uG, q1 _ hd', fun k hk => ?_⟩ _ fun r φ g hD => ⟨(hJ r φ g hD).2.2.1, (hJ r φ g hD).2.2.2⟩
  cases k with
  | bead i => exact hN _ (p1 _ hd' i hk)
  | circ v => exact uX.nice v hk
  | low v => exact uG.nice v hk

end MoT.S35S4A
