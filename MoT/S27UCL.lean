import IGBlueprint.S77Ordered
import MoT.S27UCDef

/-!
# 27.U3a, part L: the fillings and the disks of one sample as sums over the components of the model (deterministic)
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.Sk27

variable {γ : ℝ}

theorem mark_sum {X ι : Type} [MeasurableSpace X] {S : Set ℝ≥0} {f : ℝ≥0 → X} {T : Set ι} {l : ι → ℝ≥0} {a : ι → ℝ≥0 × X} (hl : BijOn l T S)
    (ha : ∀ i ∈ T, a i = (l i, f (l i))) : markMeasure S f = Measure.sum fun i : T => Measure.dirac (a i) := by
  refine Measure.ext fun B hB => ?_
  rw [markMeasure, Measure.sum_apply _ hB, Measure.sum_apply _ hB, ← (BijOn.equiv l hl).tsum_eq]
  refine tsum_congr fun i => ?_
  rw [ha i i.2]; rfl

theorem relab_some {t : ℕ → ℝ} {q : RawChain HField × (ℕ → HField)} {n : ℕ} {l : ℝ} {p : Dec hWin 1} (h : relab t (modelHalf γ q) n = some (l, p)) :
    (q.1 n).isSome ∧ p = (fieldAt q.1 n, fun _ => turnEnds (pairedFill (bigK γ) (q.2 n))) := by
  unfold relab modelHalf attach at h
  rcases hq : q.1 n with _ | ⟨l', f⟩
  · simp [hq] at h
  · simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨rfl, h.2.symm.trans ?_⟩
    simp [fieldAt, hq]

theorem relab_isSome {t : ℕ → ℝ} {q : RawChain HField × (ℕ → HField)} {n : ℕ} (h : (q.1 n).isSome) :
    relab t (modelHalf γ q) n = some (t n, (fieldAt q.1 n, fun _ => turnEnds (pairedFill (bigK γ) (q.2 n)))) := by
  obtain ⟨⟨l', f⟩, hq⟩ := Option.isSome_iff_exists.1 h
  simp [relab, modelHalf, attach, fieldAt, hq]

/-- The labels of the components of the model. -/
theorem cells {h : PlaneField} {η : Contour} {m : ℝ≥0 → ℝ≥0} {q : RawChain HField × (ℕ → HField)} {t : ℕ → ℝ} {lb : ℕ → Region → ℝ≥0}
    (M : Match γ h η m (relab t (modelHalf γ q)) lb) {z : SeedList} {R : ℕ → Curve → Side × SphereMap} (hg : ∀ n, GoodN γ z R (q.2 n)) :
    ∃ l : ℕ × ℕ → ℝ≥0, BijOn l (Idx z (q.1, modelChords γ q)) (gapLabels m) ∧ ∀ i : ℕ × ℕ, (q.1 i.1).isSome →
      IsFilled γ (nfm γ (RDisk.mk γ (diskF γ R (q.1, modelChords γ q) i)))
        ((rootFill (bigK γ) (sideAt R (q.1, modelChords γ q) i) (modelComp γ q i.1 (z i.2)).unsigned).map
          (med γ (diskF γ R (q.1, modelChords γ q) i)).symm) (gapDisk γ h η m (l i)) ∧
      (gapDisk γ h η m (l i)).disk γ = RDisk.mk γ (diskF γ R (q.1, modelChords γ q) i) ∧
      ∀ j, l i ∈ jumps (halfForest γ h η m j).path ↔ j = sideAt R (q.1, modelChords γ q) i := by
  set w : RawChain HField × (ℕ → Curve) := (q.1, modelChords γ q) with hw
  -- the entry of one bead
  have hread : ∀ n, readIn (fieldAt q.1 n, fun _ : Fin 1 => turnEnds (pairedFill (bigK γ) (q.2 n))) = pairedFill (bigK γ) (q.2 n) :=
    fun n => readIn_turnEnds _ _
  have hch : ∀ n, inChord (fieldAt q.1 n, fun _ : Fin 1 => turnEnds (pairedFill (bigK γ) (q.2 n))) = w.2 n := fun n => by
    show chordOf (readIn _) = _
    rw [hread]; exact (hg n).chord
  have hface : ∀ i : ℕ × ℕ, (w.2 i.1).offCell (z i.2) ∈ (w.2 i.1).faces := fun i => by
    rw [show (w.2 i.1).faces = _ from (hg i.1).faces]; exact mem_range_self i.2
  obtain ⟨l, hl⟩ : ∃ l : ℕ × ℕ → ℝ≥0, ∀ i, l i = lb i.1 ((w.2 i.1).offCell (z i.2)) := ⟨_, fun _ => rfl⟩
  have hcell : ∀ i : ℕ × ℕ, (q.1 i.1).isSome →
      IsFilled γ (nfm γ (RDisk.mk γ (diskF γ R w i)))
        ((rootFill (bigK γ) (sideAt R w i) (modelComp γ q i.1 (z i.2)).unsigned).map (med γ (diskF γ R w i)).symm) (gapDisk γ h η m (l i)) ∧
      (gapDisk γ h η m (l i)).disk γ = RDisk.mk γ (diskF γ R w i) ∧ ∀ j, l i ∈ jumps (halfForest γ h η m j).path ↔ j = sideAt R w i := fun i hi => by
    obtain ⟨-, h1, h2, h3⟩ := (hg i.1).cell i.2
    rw [hl]
    refine M.cell i.1 _ _ _ (relab_isSome hi) (by rw [hch]; exact hface i) _ _ _ ?_ h3 ?_
    · rw [hch, hread]; exact h1
    · rw [hch]; exact h2
  have hmem : ∀ i : ℕ × ℕ, (q.1 i.1).isSome → l i ∈ gapLabels m := fun i hi => by
    rw [hl]; exact M.mem i.1 _ _ _ (relab_isSome hi) (by rw [hch]; exact hface i)
  have hbij : BijOn l (Idx z w) (gapLabels m) := by
    refine ⟨fun i hi => hmem i hi.1, fun i hi i' hi' he => ?_, fun v hv => ?_⟩
    · rw [hl, hl] at he
      obtain ⟨e1, e2⟩ := M.inj i.1 _ _ _ i'.1 _ _ _ (relab_isSome hi.1) (by rw [hch]; exact hface i) (relab_isSome hi'.1) (by rw [hch]; exact hface i') he
      refine Prod.ext e1 ?_
      have hi2 := hi'.2
      rw [← e1] at e2 hi2
      rcases lt_trichotomy i.2 i'.2 with h1 | h1 | h1
      · exact absurd e2 (hi2 _ h1)
      · exact h1
      · exact absurd e2.symm (hi.2 _ h1)
    · obtain ⟨n, l', p, V, h1, h2, h3⟩ := M.onto v hv
      obtain ⟨hn, rfl⟩ := relab_some h1
      rw [hch, show (w.2 n).faces = _ from (hg n).faces] at h2
      have hex : ∃ k, (w.2 n).offCell (z k) = V := h2
      refine ⟨(n, Nat.find hex), ⟨hn, fun k hk => ?_⟩, ?_⟩
      · rw [Nat.find_spec hex]; exact Nat.find_min hex hk
      · rw [hl]
        show lb n ((w.2 n).offCell (z (Nat.find hex))) = v
        rw [Nat.find_spec hex, h3]
  exact ⟨l, hbij, hcell⟩

theorem listB_of {A : (s : Side) → Forest γ s} {z : SeedList} {R : ℕ → Curve → Side × SphereMap} {w : RawChain HField × (ℕ → Curve)}
    {U : ℕ × ℕ → HField} {l : ℕ × ℕ → ℝ≥0} {S : Set ℝ≥0} {g : ℝ≥0 → TDisk} {T : HField × Curve → TDisk} (hl : BijOn l (Idx z w) S)
    (ha : ∀ i ∈ Idx z w, atomB T A R w i (U i) = (l i, g (l i))) : markMeasure S g = listB z T A R w U := by
  have h := mark_sum hl ha
  unfold listB
  rw [h]

theorem listM_of {A : (s : Side) → Forest γ s} {z : SeedList} {R : ℕ → Curve → Side × SphereMap} {w : RawChain HField × (ℕ → Curve)}
    {l : ℕ × ℕ → ℝ≥0} {S : Set ℝ≥0} {g : ℝ≥0 → RDisk γ} {s : Side} (hl : BijOn l {i | i ∈ Idx z w ∧ sideAt R w i = s} S)
    (ha : ∀ i ∈ {i | i ∈ Idx z w ∧ sideAt R w i = s}, (lbl A s (RDisk.mk γ (diskF γ R w i)), RDisk.mk γ (diskF γ R w i)) = (l i, g (l i))) :
    markMeasure S g = listM z A R w s := by
  have h := mark_sum (a := fun i => (lbl A s (RDisk.mk γ (diskF γ R w i)), RDisk.mk γ (diskF γ R w i))) hl ha
  unfold listM
  rw [h]

/-- The two lists from the labels. -/
theorem lists_of {h : PlaneField} {η : Contour} {m : ℝ≥0 → ℝ≥0} {z : SeedList} {R : ℕ → Curve → Side × SphereMap}
    {w : RawChain HField × (ℕ → Curve)} {U : ℕ × ℕ → HField} {l : ℕ × ℕ → ℝ≥0} (hbij : BijOn l (Idx z w) (gapLabels m))
    (hcell : ∀ i ∈ Idx z w, IsFilled γ (nfm γ (RDisk.mk γ (diskF γ R w i)))
        ((rootFill (bigK γ) (sideAt R w i) (U i)).map (med γ (diskF γ R w i)).symm) (gapDisk γ h η m (l i)) ∧
      (gapDisk γ h η m (l i)).disk γ = RDisk.mk γ (diskF γ R w i) ∧ ∀ j, l i ∈ jumps (halfForest γ h η m j).path ↔ j = sideAt R w i)
    (hd : Distinct (halfForest γ h η m)) (hj : ∀ s, jumps (halfForest γ h η m s).path ⊆ gapLabels m) {T : HField × Curve → TDisk}
    (hT : ∀ v ∈ gapLabels m, ∀ g c, IsFilled γ g c (gapDisk γ h η m v) → T (g, c) = gapDisk γ h η m v) :
    markMeasure (gapLabels m) (gapDisk γ h η m) = listB z T (halfForest γ h η m) R w U ∧
      ∀ s, markMeasure (jumps (halfForest γ h η m s).path) (halfForest γ h η m s).disk = listM z (halfForest γ h η m) R w s := by
  have hdisk : ∀ i ∈ Idx z w, (halfForest γ h η m (sideAt R w i)).disk (l i) = RDisk.mk γ (diskF γ R w i) := fun i hi => by
    have h1 := hcell i hi
    have h2 : l i ∈ jumps (halfForest γ h η m (sideAt R w i)).path := (h1.2.2 _).2 rfl
    have h3 : (halfForest γ h η m (sideAt R w i)).disk (l i) = (gapDisk γ h η m (l i)).disk γ := ite_eq_left h2
    rw [h3, h1.2.1]
  have hlbl : ∀ i ∈ Idx z w, lbl (halfForest γ h η m) (sideAt R w i) (RDisk.mk γ (diskF γ R w i)) = l i := fun i hi => by
    have h2 : l i ∈ jumps (halfForest γ h η m (sideAt R w i)).path := ((hcell i hi).2.2 _).2 rfl
    have h3 := Classical.epsilon_spec (p := fun v => v ∈ jumps (halfForest γ h η m (sideAt R w i)).path ∧
      (halfForest γ h η m (sideAt R w i)).disk v = RDisk.mk γ (diskF γ R w i)) ⟨l i, h2, hdisk i hi⟩
    exact hd _ _ h3.1 _ h2 (h3.2.trans (hdisk i hi).symm)
  refine ⟨listB_of hbij fun i hi => Prod.ext (hlbl i hi) (hT _ (hbij.mapsTo hi) _ _ (hcell i hi).1), fun s => ?_⟩
  refine listM_of (l := l) ⟨fun i hi => ((hcell i hi.1).2.2 s).2 hi.2.symm, fun i hi i' hi' he => hbij.injOn hi.1 hi'.1 he, fun v hv => ?_⟩ ?_
  · obtain ⟨i, hi, rfl⟩ := hbij.surjOn (hj s hv)
    exact ⟨i, ⟨hi, (((hcell i hi).2.2 s).1 hv).symm⟩, rfl⟩
  · rintro i ⟨hi, rfl⟩
    exact Prod.ext (hlbl i hi) (hdisk i hi).symm

end MoT.S27UC
