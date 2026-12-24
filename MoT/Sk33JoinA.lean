import MoT.Sk33b

/-!
# Section 33, the join, part 1: lists of point masses, the jump of `-f`, a chain with one bead.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk33

open MoT.Zip

/-- Two lists of point masses are equal if a bijection of the indices matches the points. -/
theorem sum_dirac_congr {ι κ S : Type*} [MeasurableSpace S] {f : ι → S} {g : κ → S} (φ : ι → κ) (hφ : Function.Bijective φ)
    (h : ∀ i, g (φ i) = f i) :
    Measure.sum (fun i => Measure.dirac (f i)) = Measure.sum fun j => Measure.dirac (g j) := by
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← (Equiv.ofBijective φ hφ).tsum_eq fun j => Measure.dirac (g j) s]
  exact tsum_congr fun i => by simp only [Equiv.ofBijective_apply, h]

theorem sum_dirac_add {ι κ S : Type*} [MeasurableSpace S] (f : ι → S) (g : κ → S) :
    Measure.sum (fun i => Measure.dirac (f i)) + Measure.sum (fun j => Measure.dirac (g j)) =
      Measure.sum fun q : ι ⊕ κ => Measure.dirac (Sum.elim f g q) := by
  ext s hs
  rw [Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl

/-! ## A chain with one bead -/

/-- The object of a list with exactly one entry. -/
def rawHead {X : Type} [Inhabited X] (r : RawChain X) : X :=
  if H : ∃! n, (r n).isSome then ((r H.choose).get H.choose_spec.1).2 else default

theorem rawHead_eq {X : Type} [Inhabited X] {r : RawChain X} {n : ℕ} (hn : (r n).isSome) (hu : ∀ m, (r m).isSome → m = n) :
    rawHead r = ((r n).get hn).2 := by
  have H : ∃! n, (r n).isSome := ⟨n, hn, hu⟩
  have e : H.choose = n := hu _ H.choose_spec.1
  unfold rawHead
  rw [dite_eq_left H]
  congr 2; simp only [e]

theorem rawHead_congr {X : Type} [Inhabited X] {r s : RawChain X} (h : SameChain r s) : rawHead r = rawHead s := by
  obtain ⟨φ, h1, -⟩ := h
  by_cases H : ∃! n, (r n).isSome
  · obtain ⟨n, hn, hu⟩ := H
    have hu' : ∀ m, (s m).isSome → m = φ ⟨n, hn⟩ := fun m hm => by
      have h2 : φ.symm ⟨m, hm⟩ = ⟨n, hn⟩ := Subtype.ext (hu _ (φ.symm ⟨m, hm⟩).2)
      rw [← h2, Equiv.apply_symm_apply]
    rw [rawHead_eq hn hu, rawHead_eq (φ ⟨n, hn⟩).2 hu']
    exact h1 ⟨n, hn⟩
  · have H' : ¬ ∃! n, (s n).isSome := by
      rintro ⟨n, hn, hu⟩
      refine H ⟨φ.symm ⟨n, hn⟩, (φ.symm ⟨n, hn⟩).2, fun m hm => ?_⟩
      have h2 : φ ⟨m, hm⟩ = ⟨n, hn⟩ := Subtype.ext (hu _ (φ ⟨m, hm⟩).2)
      rw [← h2, Equiv.symm_apply_apply]
    unfold rawHead
    rw [dite_eq_right H, dite_eq_right H']

theorem measurable_rawHead {X : Type} [MeasurableSpace X] [Inhabited X] : Measurable (rawHead : RawChain X → X) := by
  intro A hA
  have hsome : ∀ B : Set (ℝ × X), MeasurableSet B → MeasurableSet (some '' B : Set (Option (ℝ × X))) := fun B hB =>
    MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨B, hB, rfl⟩)
  have hnone : MeasurableSet ({none} : Set (Option (ℝ × X))) := MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  let T : Set X → ℕ → Set (RawChain X) := fun B n => (fun r => r n) ⁻¹' (some '' (Prod.snd ⁻¹' B)) ∩ ⋂ m, ⋂ (_ : m ≠ n), (fun r => r m) ⁻¹' {none}
  have hT : ∀ B, MeasurableSet B → ∀ n, MeasurableSet (T B n) := fun B hB n =>
    ((measurable_pi_apply n) (hsome _ (measurable_snd hB))).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => (measurable_pi_apply m) hnone)
  have hmem : ∀ B n r, r ∈ T B n ↔ ∃ hn : (r n).isSome, (∀ m, (r m).isSome → m = n) ∧ ((r n).get hn).2 ∈ B := by
    intro B n r
    constructor
    · rintro ⟨⟨q, hq, hqr⟩, h2⟩
      have hqr' : r n = some q := hqr.symm
      refine ⟨by rw [hqr']; rfl, fun m hm => ?_, by simp only [hqr']; exact hq⟩
      by_contra hne
      have : r m = none := mem_iInter₂.1 h2 m hne
      rw [this] at hm; exact absurd hm (by simp)
    · rintro ⟨hn, h2, h3⟩
      refine ⟨⟨(r n).get hn, h3, Option.some_get hn⟩, mem_iInter₂.2 fun m hne => ?_⟩
      by_contra h4
      exact hne (h2 m (Option.isSome_iff_ne_none.2 h4))
  have key : rawHead ⁻¹' A = (⋃ n, T A n) ∪ ((⋃ n, T univ n)ᶜ ∩ {_r | (default : X) ∈ A}) := by
    ext r
    simp only [mem_preimage, mem_union, mem_iUnion, mem_inter_iff, mem_compl_iff, mem_ofPred_eq, hmem]
    by_cases H : ∃! n, (r n).isSome
    · obtain ⟨n, hn, hu⟩ := H
      rw [rawHead_eq hn hu]
      constructor
      · exact fun h => Or.inl ⟨n, hn, hu, h⟩
      · rintro (⟨m, hm, hu', h⟩ | ⟨h, -⟩)
        · obtain rfl := hu m hm; exact h
        · exact absurd ⟨n, hn, hu, mem_univ _⟩ h
    · have e : rawHead r = default := by unfold rawHead; rw [dite_eq_right H]
      rw [e]
      constructor
      · exact fun h => Or.inr ⟨fun ⟨n, hn, hu, _⟩ => H ⟨n, hn, hu⟩, h⟩
      · rintro (⟨m, hm, hu', -⟩ | ⟨-, h⟩)
        · exact absurd ⟨m, hm, hu'⟩ H
        · exact h
  rw [key]
  refine (MeasurableSet.iUnion (hT A hA)).union ((MeasurableSet.iUnion (hT univ MeasurableSet.univ)).compl.inter ?_)
  exact MeasurableSet.const _

/-- The object of a chain with exactly one entry. -/
def head {X : Type} [Inhabited X] : Chain X → X := Quotient.lift rawHead fun _ _ => rawHead_congr

theorem measurable_head {X : Type} [MeasurableSpace X] [Inhabited X] : Measurable (head : Chain X → X) :=
  measurable_from_quotient.2 measurable_rawHead

/-- The path-decorated surface is read from the chain with one bead. -/
theorem head_beads (γ : ℝ) (x : HField × Curve) : head (beads γ (one x)) = deco γ x := by
  show rawHead ((one x).map (DBead.mk γ)) = _
  have h0 : ((one x).map (DBead.mk γ)) 0 = some ((0 : ℝ), deco γ x) := by simp [RawChain.map, one, RawChain.single, deco]
  have hn : (((one x).map (DBead.mk γ)) 0).isSome := by rw [h0]; rfl
  rw [rawHead_eq hn fun m hm => ?_]
  · simp only [h0, Option.get_some]
  · by_contra hne
    simp [RawChain.map, one, RawChain.single, hne] at hm

/-! ## The list of the disks and its process, on one sample -/

variable {γ : ℝ} {e : Side} {x : HField × Curve} {ch : RawChain HField} {F : For.Forest γ e}

theorem netPath_eq (γ : ℝ) (x : HField × Curve) (e : Side) : netPath γ x e = downPath γ (cutList γ x e) := rfl

/-- Two charts of one disk give the same entry (33.J1, clause 1). -/
def SameChart (γ : ℝ) (x : HField × Curve) (e : Side) : Prop :=
  ∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
    For.RDisk.mk γ (bubbleField γ x.1 b) = For.RDisk.mk γ (bubbleField γ x.1 b') ∧
    perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b') ∧ (b.op = ⊥ ↔ b'.op = ⊥) ∧ openLen γ e x.1 b = openLen γ e x.1 b'

/-- Two disks of a side are not disconnected at the same time (33.J1, clause 2). -/
def OneClose (γ : ℝ) (x : HField × Curve) (e : Side) : Prop :=
  ∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U'

/-- The time of a member of the list of a side. -/
def timeOf (ch : RawChain HField) (F : For.Forest γ e) : (Lev.jumps F.path) ⊕ {i // (ch i).isSome} → ℝ≥0 :=
  Sum.elim (fun v => Lev.circleTime F.path v 0) fun i => Lev.lineTime F.path (gluedEnd γ e ch i)

theorem timeOf_injective (hS : SideShape γ e ch F) : Function.Injective (timeOf ch F) := by
  rintro (v | i) (w | j) h
  · exact congrArg Sum.inl (Subtype.ext (hS.circle_inj v v.2 w w.2 h))
  · exact absurd h (hS.disjoint v v.2 j j.2)
  · exact absurd h.symm (hS.disjoint w w.2 i i.2)
  · exact congrArg Sum.inr (Subtype.ext (hS.bead_inj i j i.2 j.2 h))

/-- **The list of field and chord in natural time is the list of the records in contour time.** -/
theorem cutList_eq (h1 : SameChart γ x e) (h2 : OneClose γ x e) (hM : Matches γ x e ch F) (hS : SideShape γ e ch F) :
    cutList γ x e = sideList γ e ch F := by
  have key : ∀ q : (Lev.jumps F.path) ⊕ {i // (ch i).isSome}, ∃ U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b},
      closeNat γ x U.1 = timeOf ch F q ∧ entry γ x U.1 U.2.choose =
        Sum.elim (fun v : Lev.jumps F.path => (Lev.circleTime F.path v 0, Lev.jump F.path v, F.disk v))
          (fun i : {i // (ch i).isSome} =>
            (Lev.lineTime F.path (gluedEnd γ e ch i), perim γ (fieldAt ch i), For.RDisk.mk γ (fieldAt ch i))) q := by
    rintro (v | i)
    · obtain ⟨U, b, hb, -, ht, hm, hl⟩ := hM.circle v v.2
      have hU : ∃ b, IsBubble (capOf x.2) e U b := ⟨b, hb⟩
      obtain ⟨g1, g2, -⟩ := h1 U _ b hU.choose_spec hb
      exact ⟨⟨U, hU⟩, ht, Prod.ext ht (Prod.ext (g2.trans hl) (g1.trans hm))⟩
    · obtain ⟨U, b, hb, -, ht, hm, hl, -⟩ := hM.bead i i.2
      have hU : ∃ b, IsBubble (capOf x.2) e U b := ⟨b, hb⟩
      obtain ⟨g1, g2, -⟩ := h1 U _ b hU.choose_spec hb
      exact ⟨⟨U, hU⟩, ht, Prod.ext ht (Prod.ext (g2.trans hl) (g1.trans hm))⟩
  choose φ hφ hφ' using key
  unfold cutList sideList
  rw [sum_dirac_add]
  refine (sum_dirac_congr φ ⟨fun q q' h => ?_, fun U => ?_⟩ hφ').symm
  · exact timeOf_injective hS (by rw [← hφ q, ← hφ q', h])
  · obtain ⟨b, hb⟩ := U.2
    have ha := hM.all U.1 b hb
    have : ∃ q, closeNat γ x U.1 = timeOf ch F q := by
      by_cases ho : b.op = ⊥
      · obtain ⟨v, hv, h⟩ := ha.1 ho; exact ⟨.inl ⟨v, hv⟩, h⟩
      · obtain ⟨i, hi, h⟩ := ha.2 ho; exact ⟨.inr ⟨i, hi⟩, h⟩
    obtain ⟨q, hq⟩ := this
    obtain ⟨b', hb'⟩ := (φ q).2
    exact ⟨q, Subtype.ext (h2 _ _ b' b hb' hb ((hφ q).trans hq.symm))⟩

/-- **The list is the entire marked jump list of `Y`.** -/
theorem cutList_mark (h1 : SameChart γ x e) (h2 : OneClose γ x e) (hM : Matches γ x e ch F) (hS : SideShape γ e ch F) :
    cutList γ x e = Lev.markMeasure {u | Lev.jump (netPath γ x e) u < 0}
      fun u => (-Lev.jump (netPath γ x e) u, markAt γ x e u) := by
  have hY : netPath γ x e = sideProc γ e ch F := by rw [netPath_eq, cutList_eq h1 h2 hM hS]; rfl
  have key : ∀ U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b},
      Lev.jump (netPath γ x e) (closeNat γ x U.1) = -perim γ (bubbleField γ x.1 U.2.choose) ∧
        0 < perim γ (bubbleField γ x.1 U.2.choose) := by
    rintro ⟨U, hU⟩
    have ha := hM.all U _ hU.choose_spec
    rw [hY]
    by_cases ho : hU.choose.op = ⊥
    · obtain ⟨v, hv, h⟩ := ha.1 ho
      obtain ⟨U', b', hb', -, ht, -, hl⟩ := hM.circle v hv
      obtain rfl := h2 _ _ _ _ hb' hU.choose_spec (ht.trans h.symm)
      have hl' := ((h1 _ _ _ hU.choose_spec hb').2.1).trans hl
      exact ⟨by rw [h, hS.circle_jump v hv, hl'], by rw [hl']; exact hv⟩
    · obtain ⟨i, hi, h⟩ := ha.2 ho
      obtain ⟨U', b', hb', -, ht, -, hl, -⟩ := hM.bead i hi
      obtain rfl := h2 _ _ _ _ hb' hU.choose_spec (ht.trans h.symm)
      have hl' := ((h1 _ _ _ hU.choose_spec hb').2.1).trans hl
      exact ⟨by rw [h, (hS.bead_jump i hi).1, hl'], by rw [hl']; exact (hS.bead_jump i hi).2⟩
  unfold cutList Lev.markMeasure
  refine sum_dirac_congr (fun U => ⟨closeNat γ x U.1, ?_⟩) ⟨fun U U' h => ?_, fun u => ?_⟩ fun U => ?_
  · show Lev.jump (netPath γ x e) (closeNat γ x U.1) < 0
    rw [(key U).1]; exact neg_lt_zero.2 (key U).2
  · exact Subtype.ext (h2 _ _ _ _ U.2.choose_spec U'.2.choose_spec (congrArg Subtype.val h))
  · obtain ⟨u, hu⟩ := u
    have hu' : Lev.jump (sideProc γ e ch F) u ≠ 0 := by rw [← hY]; exact ne_of_lt hu
    rcases hS.only u hu' with ⟨v, hv, h⟩ | ⟨i, hi, h⟩
    · obtain ⟨U, b, hb, -, ht, -⟩ := hM.circle v hv
      exact ⟨⟨U, b, hb⟩, Subtype.ext (ht.trans h.symm)⟩
    · obtain ⟨U, b, hb, -, ht, -⟩ := hM.bead i hi
      exact ⟨⟨U, b, hb⟩, Subtype.ext (ht.trans h.symm)⟩
  · have Hq : ∃ q : Set ℂ × Sweep, IsBubble (capOf x.2) e q.1 q.2 ∧ closeNat γ x q.1 = closeNat γ x U.1 :=
      ⟨(U.1, U.2.choose), U.2.choose_spec, rfl⟩
    have hm : markAt γ x e (closeNat γ x U.1) = For.RDisk.mk γ (bubbleField γ x.1 U.2.choose) := by
      unfold markAt
      rw [dite_eq_left Hq]
      have g := Hq.choose_spec.1
      rw [h2 _ _ _ _ g U.2.choose_spec Hq.choose_spec.2] at g
      exact (h1 _ _ _ g U.2.choose_spec).1
    refine Prod.ext rfl (Prod.ext ?_ hm)
    show -Lev.jump (netPath γ x e) (closeNat γ x U.1) = _
    rw [(key U).1, neg_neg]; rfl

end MoT.Sk33
