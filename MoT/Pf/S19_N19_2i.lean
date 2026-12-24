import MoT.Pf.S19_N19_2h
import MoT.Pf.S19_N19_2b

/-!
# Node 19.N19.2, helpers: the fillings of all disks of both halves are independent

The data of one curve which are independent of the fillings are the walls, the order in which the occupied disks of each half
are visited and the two walks at the start. Given these, the fillings of the disks, with fresh variables at the empty slots,
are independent with the law of one filling.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N34_4 MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp)

namespace MoT.Pf.S19_N19_2

/-- The half of the other sheet: the half `e` of the sheet `e₀`. -/
def tw (e e₀ : Side) : Side := e₀.select (e.select .right .left) e

theorem tw_self (e : Side) : tw e e = .right := by cases e <;> rfl

theorem tw_eq_right {e e₀ : Side} (h : tw e e₀ = .right) : e = e₀ := by
  cases e <;> cases e₀ <;> first | rfl | cases h

namespace Setting

variable {k : ℝ} (s : Setting k)

theorem sh_sh (hk : flowing k) : ∀ᵐ g ∂plaw (sd k), ∀ e e₀, sh k e (sh k e₀ g) = sh k (tw e e₀) g := by
  filter_upwards [swp_swp hk] with g hg e e₀
  cases e <;> cases e₀
  · exact hg
  · rfl
  · rfl
  · rfl

theorem map_sh (hk : flowing k) (e : Side) : (plaw (sd k)).map (sh k e) = plaw (sd k) := by
  cases e
  · exact law_swp hk
  · exact Measure.map_id

/-- The data of a curve which are independent of the fillings. -/
abbrev Inv : Type := Walls × (Side → ℕ → ℕ → Bool) × (Curve × Curve)

variable (D : s.Data)

def XX (g : PlaneField) : Inv :=
  (D.wm g, fun e m m' => decide (sw e (D.wm g) ∈ D.oc m ∧ sw e (D.wm g) ∈ D.oc m' ∧ Bef (ctr k (sh k e g)) (s.d m) (s.d m')),
    D.rm g)

def OO (v : Inv) (i : Side × ℕ) : Prop := sw i.1 v.1 ∈ D.oc i.2

def bb (i : Side × ℕ) (g : PlaneField) : Fin 1 → Curve := fun _ => D.fm i.2 (sh k i.1 g)

theorem measurable_XX : Measurable (s.XX D) := by
  have hk := s.flow
  refine D.hwm.prodMk (Measurable.prodMk ?_ D.hrm)
  refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun m' => ?_
  have h1 : ∀ n, MeasurableSet {g : PlaneField | sw e (D.wm g) ∈ D.oc n} := fun n =>
    ((measurable_sw e).comp D.hwm) (D.hoc n)
  have h2 : MeasurableSet {g : PlaneField | Bef (ctr k (sh k e g)) (s.d m) (s.d m')} :=
    ((IGBlueprint.Lib.N32_3Fin.measurable_ctr hk).comp (measurable_sh hk e)) (measurableSet_bef (s.d m) (s.d m'))
  refine measurable_to_bool ?_
  have e1 : (fun g => decide (sw e (D.wm g) ∈ D.oc m ∧ sw e (D.wm g) ∈ D.oc m' ∧ Bef (ctr k (sh k e g)) (s.d m) (s.d m')))
      ⁻¹' {true} = {g | sw e (D.wm g) ∈ D.oc m} ∩ ({g | sw e (D.wm g) ∈ D.oc m'}
        ∩ {g | Bef (ctr k (sh k e g)) (s.d m) (s.d m')}) := by
    ext g
    simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_inter_iff, mem_ofPred_eq]
  rw [e1]
  exact (h1 m).inter ((h1 m').inter h2)

theorem measurableSet_OO (i : Side × ℕ) : MeasurableSet {v : Inv | s.OO D v i} :=
  ((measurable_sw i.1).comp measurable_fst) (D.hoc i.2)

theorem measurable_bb (i : Side × ℕ) : Measurable (s.bb D i) :=
  measurable_pi_iff.2 fun _ => (D.hfm i.2).comp (measurable_sh s.flow i.1)

/-- The law of one filling, as the decoration of a bead. -/
def nu (k : ℝ) : Measure (Fin 1 → Curve) := (mu k).map fun c _ => c

theorem measurable_one : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id

/-- **One slot.** The filling of one disk is independent of the data and of the other fillings. -/
theorem step (S : Finset (Side × ℕ)) (i : Side × ℕ) (hi : i ∉ S) (A : Set Inv) (B : Side × ℕ → Set (Fin 1 → Curve))
    (hA : MeasurableSet A) (hB : ∀ j, MeasurableSet (B j)) :
    plaw (sd k) {x | s.XX D x ∈ A ∧ (∀ j ∈ insert i S, s.OO D (s.XX D x) j) ∧ ∀ j ∈ insert i S, s.bb D j x ∈ B j} =
      plaw (sd k) {x | s.XX D x ∈ A ∧ (∀ j ∈ insert i S, s.OO D (s.XX D x) j) ∧ ∀ j ∈ S, s.bb D j x ∈ B j}
        * nu k (B i) := by
  have hk := s.flow
  obtain ⟨e₀, n₀⟩ := i
  have hXm := s.measurable_XX D
  have hOm : ∀ j, MeasurableSet {x | s.OO D (s.XX D x) j} := fun j => hXm (s.measurableSet_OO D j)
  have hbm : ∀ j, MeasurableSet {x | s.bb D j x ∈ B j} := fun j => s.measurable_bb D j (hB j)
  have hset : ∀ T : Finset (Side × ℕ), MeasurableSet
      {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j) ∧ ∀ j ∈ T, s.bb D j x ∈ B j} := by
    intro T
    refine (hXm hA).inter (MeasurableSet.inter ?_ ?_)
    · show MeasurableSet {x : PlaneField | ∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j}
      rw [show {x | ∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j}
          = ⋂ j ∈ insert (e₀, n₀) S, {x | s.OO D (s.XX D x) j} by ext x; simp only [mem_iInter, mem_ofPred_eq]]
      exact Finset.measurableSet_biInter _ fun j _ => hOm j
    · show MeasurableSet {x : PlaneField | ∀ j ∈ T, s.bb D j x ∈ B j}
      rw [show {x | ∀ j ∈ T, s.bb D j x ∈ B j} = ⋂ j ∈ T, {x | s.bb D j x ∈ B j} by
          ext x; simp only [mem_iInter, mem_ofPred_eq]]
      exact Finset.measurableSet_biInter _ fun j _ => hbm j
  have hmp : ∀ C : Set PlaneField, MeasurableSet C → plaw (sd k) C = plaw (sd k) (sh k e₀ ⁻¹' C) := by
    intro C hC
    conv_lhs => rw [← map_sh hk e₀]
    exact Measure.map_apply (measurable_sh hk e₀) hC
  -- the other fillings and the order, read from the data off the disk `n₀`
  choose F hFm hF using fun (f : Side) (m : ℕ) (h : (f, m) ≠ (Side.right, n₀)) => s.exists_read n₀ m f h
  have hord := fun m m' : ℕ => IGBlueprint.Lib.N36_2Fin.Fie.ord_read (s.base n₀) s.version
    ((s.base n₀).geo.mono fun _ hg => chainStep_of_grow growStep _ _ _ _ _ _ hk (s.base n₀).sites hg) s.j0
    (s.d_mem m) (s.d_mem m')
  choose hordm fo hfo hfoe using hord
  set G : Side × ℕ → Walls × Curve × Patch → Curve := fun j y =>
    if h : (tw j.1 e₀, j.2) ≠ (Side.right, n₀) then F (tw j.1 e₀) j.2 h (y.1, y.2.2) else default with hG
  have hGm : ∀ j, Measurable (G j) := by
    intro j
    by_cases h : (tw j.1 e₀, j.2) ≠ (Side.right, n₀)
    · have e : G j = fun y => F (tw j.1 e₀) j.2 h (y.1, y.2.2) := funext fun y => dif_pos h
      rw [e]
      exact (hFm _ _ h).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
    · have e : G j = fun _ => default := funext fun y => dif_neg h
      rw [e]
      exact measurable_const
  set Rel : Side → ℕ → ℕ → Walls × Curve × Patch → Prop := fun f m m' y =>
    f.select (fo m' m y = true)
      (if m = m' then False else if m = n₀ then ¬ fo m' n₀ y = true else fo m m' y = true) with hRel
  have hfom : ∀ m m', MeasurableSet {y : Walls × Curve × Patch | fo m m' y = true} := fun m m' =>
    hfo m m' (measurableSet_singleton true)
  have hRm : ∀ f m m', MeasurableSet {y | Rel f m m' y} := by
    intro f m m'
    cases f
    · exact hfom m' m
    · by_cases h1 : m = m'
      · have e : {y | Rel .right m m' y} = ∅ := by
          ext y
          show (if m = m' then False else _) ↔ _
          rw [ite_eq_left h1]
          rfl
        rw [e]
        exact MeasurableSet.empty
      · by_cases h2 : m = n₀
        · have e : {y | Rel .right m m' y} = {y | fo m' n₀ y = true}ᶜ := by
            ext y
            show (if m = m' then False else if m = n₀ then ¬ fo m' n₀ y = true else fo m m' y = true) ↔ _
            rw [ite_eq_right h1, ite_eq_left h2]
            rfl
          rw [e]
          exact (hfom _ _).compl
        · have e : {y | Rel .right m m' y} = {y | fo m m' y = true} := by
            ext y
            show (if m = m' then False else if m = n₀ then ¬ fo m' n₀ y = true else fo m m' y = true) ↔ _
            rw [ite_eq_right h1, ite_eq_right h2]
            rfl
          rw [e]
          exact hfom _ _
  set Ψ : Walls × Curve × Patch → Inv := fun y =>
    (sw e₀ y.1, fun e m m' => decide (sw (tw e e₀) y.1 ∈ D.oc m ∧ sw (tw e e₀) y.1 ∈ D.oc m' ∧ Rel (tw e e₀) m m' y),
      e₀.select (D.fr y.2.1).swap (D.fr y.2.1)) with hΨ
  have hocm : ∀ (f : Side) (n : ℕ), MeasurableSet {y : Walls × Curve × Patch | sw f y.1 ∈ D.oc n} := fun f n =>
    ((measurable_sw f).comp measurable_fst) (D.hoc n)
  have hΨm : Measurable Ψ := by
    refine ((measurable_sw e₀).comp measurable_fst).prodMk (Measurable.prodMk ?_ ?_)
    · refine measurable_pi_iff.2 fun e => measurable_pi_iff.2 fun m => measurable_pi_iff.2 fun m' =>
        measurable_to_bool ?_
      have e1 : (fun y : Walls × Curve × Patch => decide (sw (tw e e₀) y.1 ∈ D.oc m ∧ sw (tw e e₀) y.1 ∈ D.oc m'
          ∧ Rel (tw e e₀) m m' y)) ⁻¹' {true} = {y | sw (tw e e₀) y.1 ∈ D.oc m} ∩ ({y | sw (tw e e₀) y.1 ∈ D.oc m'}
          ∩ {y | Rel (tw e e₀) m m' y}) := by
        ext y
        simp only [mem_preimage, mem_singleton_iff, decide_eq_true_eq, mem_inter_iff, mem_ofPred_eq]
      rw [e1]
      exact (hocm _ _).inter ((hocm _ _).inter (hRm _ _ _))
    · have h1 : Measurable fun y : Walls × Curve × Patch => D.fr y.2.1 := D.hfr.comp (measurable_fst.comp measurable_snd)
      cases e₀
      · exact measurable_swap.comp h1
      · exact h1
  set A' : Set (Walls × Curve × Patch) := {y | y.1 ∈ D.oc n₀ ∧ Ψ y ∈ A
      ∧ (∀ j ∈ insert (e₀, n₀) S, sw (tw j.1 e₀) y.1 ∈ D.oc j.2) ∧ ∀ j ∈ S, (fun _ : Fin 1 => G j y) ∈ B j} with hA'
  have hA'm : MeasurableSet A' := by
    refine (measurable_fst (D.hoc n₀)).inter ((hΨm hA).inter (MeasurableSet.inter ?_ ?_))
    · show MeasurableSet {y : Walls × Curve × Patch | ∀ j ∈ insert (e₀, n₀) S, sw (tw j.1 e₀) y.1 ∈ D.oc j.2}
      rw [show {y : Walls × Curve × Patch | ∀ j ∈ insert (e₀, n₀) S, sw (tw j.1 e₀) y.1 ∈ D.oc j.2}
          = ⋂ j ∈ insert (e₀, n₀) S, {y | sw (tw j.1 e₀) y.1 ∈ D.oc j.2} by ext y; simp only [mem_iInter, mem_ofPred_eq]]
      exact Finset.measurableSet_biInter _ fun j _ => hocm _ _
    · show MeasurableSet {y : Walls × Curve × Patch | ∀ j ∈ S, (fun _ : Fin 1 => G j y) ∈ B j}
      rw [show {y : Walls × Curve × Patch | ∀ j ∈ S, (fun _ : Fin 1 => G j y) ∈ B j}
          = ⋂ j ∈ S, {y | (fun _ : Fin 1 => G j y) ∈ B j} by ext y; simp only [mem_iInter, mem_ofPred_eq]]
      exact Finset.measurableSet_biInter _ fun j _ => (measurable_one.comp (hGm j)) (hB j)
  set Bi' : Set Curve := (fun (c : Curve) (_ : Fin 1) => c) ⁻¹' B (e₀, n₀) with hBi'
  have hBi'm : MeasurableSet Bi' := measurable_one (hB _)
  -- the almost sure identities
  have hfut : NullMeasurableSet (s.fut n₀) (plaw (sd k)) := IGBlueprint.Lib.N34_5Fin.null_act (s.base n₀) s.j0
  have hfoe' : ∀ᵐ g ∂plaw (sd k), g ∈ s.fut n₀ → ∀ m m', fo m m' (s.bas n₀ g)
      = decide (g ∈ IGBlueprint.Lib.N36_2Fin.Fie.ordE k (s.d n₀) s.q s.L s.R s.j0 (s.d m) (s.d m')) := by
    have h : ∀ᵐ g ∂plaw (sd k), ∀ m m', g ∈ s.fut n₀ → fo m m' (s.bas n₀ g)
        = decide (g ∈ IGBlueprint.Lib.N36_2Fin.Fie.ordE k (s.d n₀) s.q s.L s.R s.j0 (s.d m) (s.d m')) :=
      ae_all_iff.2 fun m => ae_all_iff.2 fun m' => (ae_restrict_iff'₀ hfut).1 (hfoe m m')
    filter_upwards [h] with g hg hm m m' using hg m m' hm
  have hFe : ∀ᵐ g ∂plaw (sd k), ∀ (f : Side) (m : ℕ) (h : (f, m) ≠ (Side.right, n₀)), s.occ n₀ g → s.occ m (sh k f g) →
      F f m h (s.Wa g, s.offp n₀ g) = s.fil m (sh k f g) :=
    ae_all_iff.2 fun f => ae_all_iff.2 fun m => ae_all_iff.2 fun h => hF f m h
  have hfm : ∀ᵐ g ∂plaw (sd k), ∀ (f : Side) (m : ℕ), s.occ m (sh k f g) → D.fm m (sh k f g) = s.fil m (sh k f g) :=
    ae_all_iff.2 fun f => ae_all_iff.2 fun m => ae_sh hk f (D.fm_ae m)
  have hocc : ∀ᵐ g ∂plaw (sd k), ∀ (f : Side) (m : ℕ), (s.Wa (sh k f g) ∈ D.oc m ↔ s.occ m (sh k f g)) :=
    ae_all_iff.2 fun f => ae_all_iff.2 fun m => ae_sh hk f (D.occ_ae m)
  have htyp : ∀ᵐ g ∂plaw (sd k), ∀ f, s.Typ (sh k f g) := ae_all_iff.2 fun f => ae_sh hk f s.typ_ae
  have key : ∀ᵐ g ∂plaw (sd k), (∀ e, sw e (D.wm (sh k e₀ g)) = sw (tw e e₀) (s.Wa g)) ∧ (s.occ n₀ g →
      s.XX D (sh k e₀ g) = Ψ (s.bas n₀ g)
      ∧ (∀ j ∈ S, s.OO D (s.XX D (sh k e₀ g)) j → s.bb D j (sh k e₀ g) = fun _ => G j (s.bas n₀ g))
      ∧ s.bb D (e₀, n₀) (sh k e₀ g) = fun _ => s.fil n₀ g) := by
    filter_upwards [s.sheet_ae, ae_sh hk e₀ s.sheet_ae, sh_sh hk, ae_sh hk e₀ D.wm_ae, ae_sh hk e₀ D.rm_ae,
      D.fr_ae, walls_swp hk, hfoe', hFe, hfm, hocc, htyp, s.disjoint_disks, swp_order hk]
      with g hsh hsh' hss hwm hrm hfr hwsw hfo' hF' hfm' hocc' htyp' hdis hswo
    have hsheet : ∀ f, s.Wa (sh k f g) = sw f (s.Wa g) := fun f => (hsh f).1
    have hsw : ∀ e, sw e (D.wm (sh k e₀ g)) = sw (tw e e₀) (s.Wa g) := by
      intro e
      rw [hwm, ← (hsh' e).1, hss, hsheet]
    refine ⟨hsw, fun h0 => ?_⟩
    have hgf : g ∈ s.fut n₀ := h0.1
    have hoc : ∀ (f : Side) (m : ℕ), sw f (s.Wa g) ∈ D.oc m ↔ s.occ m (sh k f g) := fun f m => by
      rw [← hsheet f]
      exact hocc' f m
    have hy1 : (s.bas n₀ g).1 = s.Wa g := rfl
    have T : s.Typ g := htyp' .right
    -- the points of the other disks are off the disk
    have hoff : ∀ (f : Side) (m : ℕ), s.occ m (sh k f g) → (f, m) ≠ (Side.right, n₀) →
        s.d m ∉ points (IGBlueprint.Lib.N34_5FinPrj.dsk k (s.d n₀) s.q s.L s.R s.j0 g) := by
      intro f m hm hne hmem
      have h1 : s.d m ∈ points (s.win m (s.Wa (sh k f g))) := (disk (htyp' f) hm.1).1
      have h2 : s.d m ∈ points (s.win n₀ (s.Wa g)) := hmem
      exact disjoint_left.1 (hdis n₀ m f h0 hm hne) h1 h2
    have hRe : ∀ (f : Side) (m m' : ℕ), s.occ m (sh k f g) → s.occ m' (sh k f g) →
        (Bef (ctr k (sh k f g)) (s.d m) (s.d m') ↔ Rel f m m' (s.bas n₀ g)) := by
      intro f m m' hm hm'
      rw [bef_iff (htyp' f).area]
      cases f
      · have h1 := hswo (s.d m) (s.d_mem m) (s.d m') (s.d_mem m')
        refine h1.trans ?_
        show _ ↔ fo m' m (s.bas n₀ g) = true
        rw [hfo' hgf, decide_eq_true_iff]
        have o1 : s.d m' ∉ points (IGBlueprint.Lib.N34_5FinPrj.dsk k (s.d n₀) s.q s.L s.R s.j0 g) :=
          hoff .left m' hm' (by simp)
        have o2 : s.d m ∉ points (IGBlueprint.Lib.N34_5FinPrj.dsk k (s.d n₀) s.q s.L s.R s.j0 g) :=
          hoff .left m hm (by simp)
        exact ⟨fun h => ⟨h, hgf, o1, Or.inl o2⟩, fun h => h.1⟩
      · change s.occ m g at hm
        change s.occ m' g at hm'
        change (ctr k g).through (s.d m) < (ctr k g).through (s.d m') ↔
          (if m = m' then False else if m = n₀ then ¬ fo m' n₀ (s.bas n₀ g) = true else fo m m' (s.bas n₀ g) = true)
        by_cases h1 : m = m'
        · rw [ite_eq_left h1, h1]
          exact ⟨lt_irrefl _, False.elim⟩
        rw [ite_eq_right h1]
        have hoffr : ∀ n, s.occ n g → n ≠ n₀ →
            s.d n ∉ points (IGBlueprint.Lib.N34_5FinPrj.dsk k (s.d n₀) s.q s.L s.R s.j0 g) :=
          fun n hn hne => hoff .right n hn (fun h => hne (Prod.mk.inj h).2)
        by_cases h2 : m = n₀
        · rw [ite_eq_left h2, hfo' hgf, decide_eq_true_iff]
          have h3 : m' ≠ n₀ := fun h => h1 (h2.trans h.symm)
          have h4 : (ctr k g).through (s.d m') ≠ (ctr k g).through (s.d n₀) :=
            through_ne T.area fun h => h3 (s.d_inj h)
          rw [h2]
          constructor
          · intro h h'
            exact lt_asymm h h'.1
          · intro h
            rcases lt_or_gt_of_ne h4 with h5 | h5
            · exact (h ⟨h5, hgf, hoffr m' hm' h3, Or.inr rfl⟩).elim
            · exact h5
        · rw [ite_eq_right h2, hfo' hgf, decide_eq_true_iff]
          refine ⟨fun h => ⟨h, hgf, hoffr m hm h2, ?_⟩, fun h => h.1⟩
          by_cases h3 : m' = n₀
          · exact Or.inr (by rw [h3])
          · exact Or.inl (hoffr m' hm' h3)
    refine ⟨?_, ?_, ?_⟩
    · refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · show D.wm (sh k e₀ g) = sw e₀ (s.Wa g)
        rw [hwm, hsheet]
      · funext e m m'
        show decide _ = decide _
        refine decide_eq_decide.2 ?_
        rw [hsw, hy1, hss]
        refine and_congr_right fun c1 => and_congr_right fun c2 => ?_
        exact hRe _ m m' ((hoc _ _).1 c1) ((hoc _ _).1 c2)
      · show D.rm (sh k e₀ g) = e₀.select (D.fr (pst k s.q s.j0 g)).swap (D.fr (pst k s.q s.j0 g))
        rw [hrm, hfr]
        cases e₀
        · exact hwsw
        · rfl
    · intro j hj hO
      have hne : (tw j.1 e₀, j.2) ≠ (Side.right, n₀) := by
        intro h
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        exact hi (by rw [← tw_eq_right h1, ← h2]; exact hj)
      have hm : s.occ j.2 (sh k (tw j.1 e₀) g) := by
        refine (hoc _ _).1 ?_
        have : sw j.1 (D.wm (sh k e₀ g)) ∈ D.oc j.2 := hO
        rwa [hsw] at this
      funext _
      show D.fm j.2 (sh k j.1 (sh k e₀ g)) = G j (s.bas n₀ g)
      rw [hss, hfm' _ _ hm, hG]
      simp only [dif_pos hne]
      exact (hF' _ _ hne h0 hm).symm
    · funext _
      show D.fm n₀ (sh k e₀ (sh k e₀ g)) = s.fil n₀ g
      rw [hss, tw_self]
      exact hfm' .right n₀ h0
  have hoc0 : ∀ᵐ g ∂plaw (sd k), (s.Wa g ∈ D.oc n₀ ↔ s.occ n₀ g) := D.occ_ae n₀
  have hmain : ∀ᵐ g ∂plaw (sd k),
      (sh k e₀ g ∈ {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j) ∧ ∀ j ∈ S, s.bb D j x ∈ B j}
        ↔ g ∈ s.fut n₀ ∧ s.bas n₀ g ∈ A')
      ∧ (sh k e₀ g ∈ {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j)
          ∧ ∀ j ∈ insert (e₀, n₀) S, s.bb D j x ∈ B j}
        ↔ g ∈ s.fut n₀ ∧ s.bas n₀ g ∈ A' ∧ s.fil n₀ g ∈ Bi') := by
    filter_upwards [key, hoc0] with g ⟨hsw, hkey⟩ h0c
    have hO : ∀ j : Side × ℕ, s.OO D (s.XX D (sh k e₀ g)) j ↔ sw (tw j.1 e₀) (s.Wa g) ∈ D.oc j.2 := by
      intro j
      show sw j.1 (D.wm (sh k e₀ g)) ∈ D.oc j.2 ↔ _
      rw [hsw]
    have hy1 : (s.bas n₀ g).1 = s.Wa g := rfl
    have hself : sw (tw e₀ e₀) (s.Wa g) = s.Wa g := by rw [tw_self]; rfl
    have h1 : (sh k e₀ g ∈ {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j)
          ∧ ∀ j ∈ S, s.bb D j x ∈ B j}) ↔ g ∈ s.fut n₀ ∧ s.bas n₀ g ∈ A' := by
      constructor
      · rintro ⟨c1, c2, c3⟩
        have h0 : s.occ n₀ g := by
          have := (hO _).1 (c2 (e₀, n₀) (Finset.mem_insert_self _ _))
          rw [hself] at this
          exact h0c.1 this
        obtain ⟨k1, k2, -⟩ := hkey h0
        refine ⟨h0.1, h0c.2 h0, k1 ▸ c1, fun j hj => (hO j).1 (c2 j hj), fun j hj => ?_⟩
        rw [← k2 j hj (c2 j (Finset.mem_insert_of_mem hj))]
        exact c3 j hj
      · rintro ⟨-, c0, c1, c2, c3⟩
        have h0 : s.occ n₀ g := h0c.1 c0
        obtain ⟨k1, k2, -⟩ := hkey h0
        refine ⟨k1.symm ▸ c1, fun j hj => (hO j).2 (c2 j hj), fun j hj => ?_⟩
        rw [k2 j hj ((hO j).2 (c2 j (Finset.mem_insert_of_mem hj)))]
        exact c3 j hj
    refine ⟨h1, ?_⟩
    have h2 : (sh k e₀ g ∈ {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j)
          ∧ ∀ j ∈ insert (e₀, n₀) S, s.bb D j x ∈ B j}) ↔
        (sh k e₀ g ∈ {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j)
          ∧ ∀ j ∈ S, s.bb D j x ∈ B j}) ∧ s.bb D (e₀, n₀) (sh k e₀ g) ∈ B (e₀, n₀) := by
      simp only [mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    refine Iff.trans h2 ?_
    rw [h1, and_assoc]
    refine and_congr_right fun _ => and_congr_right fun c => ?_
    obtain ⟨-, -, k3⟩ := hkey (h0c.1 c.1)
    rw [k3]
    rfl
  have e1 : plaw (sd k) (sh k e₀ ⁻¹' {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j)
        ∧ ∀ j ∈ S, s.bb D j x ∈ B j}) = plaw (sd k) {g | g ∈ s.fut n₀ ∧ s.bas n₀ g ∈ A'} :=
    measure_congr (hmain.mono fun g h => propext h.1)
  have e2 : plaw (sd k) (sh k e₀ ⁻¹' {x | s.XX D x ∈ A ∧ (∀ j ∈ insert (e₀, n₀) S, s.OO D (s.XX D x) j)
        ∧ ∀ j ∈ insert (e₀, n₀) S, s.bb D j x ∈ B j}) = plaw (sd k) {g | g ∈ s.fut n₀ ∧ s.bas n₀ g ∈ A' ∧ s.fil n₀ g ∈ Bi'} :=
    measure_congr (hmain.mono fun g h => propext h.2)
  rw [hmp _ (hset _), hmp _ (hset S), e1, e2, s.cell_fil n₀ hA'm hBi'm]
  congr 1
  exact (Measure.map_apply measurable_one (hB _)).symm

/-- **The fillings are independent of the data**, with the law of one filling at each slot. -/
theorem map_fill : (((plaw (sd k)).prod (Measure.infinitePi fun _ : Side × ℕ => nu k)).map
      fun q => (s.XX D q.1, padded (s.XX D) (s.OO D) (s.bb D) q))
    = ((plaw (sd k)).map (s.XX D)).prod (Measure.infinitePi fun _ : Side × ℕ => nu k) := by
  have hk := s.flow
  have hP := isProb_plaw (good hk)
  have hmu := prob_mu hk
  have hnu : IsProbabilityMeasure (nu k) := ⟨by
    rw [nu, Measure.map_apply measurable_one .univ, preimage_univ]
    exact measure_univ⟩
  refine map_padded (plaw (sd k)) (nu k) (s.XX D) (s.measurable_XX D) (s.OO D) (s.measurableSet_OO D) (s.bb D)
    (s.measurable_bb D) fun S A B hA hB => ?_
  exact rect_of_step (plaw (sd k)) (nu k) (s.XX D) (s.OO D) (s.bb D)
    (fun S i hi A B hA hB => by convert s.step D S i hi A B hA hB) S A B hA (s.measurableSet_OO D) hB

end Setting

end MoT.Pf.S19_N19_2
