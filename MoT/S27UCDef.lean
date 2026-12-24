import MoT.S26TR7F
import MoT.S26DAJ
import MoT.S27CBD
import MoT.S26TR7C

/-!
# 27.U3a: words. The centred field of a rooted disk; the area-timed filling of a field and an untimed curve

`Cl`: a field with the rule of 3.A4 for its area, which has a median chart. The centred field `S26TR7.cen` does not see the affine chart (`cen_aff`).
`nfm`: the value which `cen` gives in almost all affine charts; it is exactly invariant and Borel, so it is a Borel function of the rooted disk.
`centre_unique`: the affine map from a field in `Cl` to a centred one is given by the medians.
`IsFilled g c q`: `q` is the field `g` with the curve `c`, read backwards and timed by the area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UC

open MoT.For MoT.S26TR7 MoT.S34J1 IGBlueprint.Lib
open MoT.Pf.S24_N10 (chart medIm medRe IsHalfArea IsBalanced)

variable {γ : ℝ}

/-- The area is good and has a median chart. -/
structure Cl (γ : ℝ) (g : HField) : Prop where
  good : Sk03.AreaGood γ g
  half : IsHalfArea (qArea γ g)

theorem scl_eq {m : Measure ℂ} (h : IsHalfArea m) : scl m = medIm m := Real.exp_log (Pf.S24_N10.medIm_pos h)

theorem Cl.aff (hγ : γ ∈ Ioo 0 2) {g : HField} (h : Cl γ g) {a : ℝ} (t : ℝ) (ha : 0 < a) : Cl γ (chg γ hWin (chart a t) g) := by
  refine ⟨(S03A4.area_chart hγ h.good (S26B.conf_chart t ha)).1, ?_⟩
  rw [S26B.area_aff hγ h.good t ha]
  exact Pf.S24_N10.isHalfArea_map h.half (inv_pos.2 ha)

/-- The centred field does not depend on the affine chart. -/
theorem cen_aff (hγ : γ ∈ Ioo 0 2) {g : HField} (h : Cl γ g) {a : ℝ} (t : ℝ) (ha : 0 < a) : cen γ (chg γ hWin (chart a t) g) = cen γ g := by
  have h' := h.aff hγ t ha
  have hm := h.half
  have hd := Pf.S24_N10.medIm_pos hm
  unfold cen
  rw [scl_eq h'.half, scl_eq hm, S26B.area_aff hγ h.good t ha, Pf.S24_N10.medIm_map hm (inv_pos.2 ha),
    Pf.S24_N10.medRe_map hm (inv_pos.2 ha)]
  refine (chg_aff_aff t _ ha (mul_pos (inv_pos.2 ha) hd) g).trans ?_
  rw [mul_inv_cancel_left₀ ha.ne', show a * (a⁻¹ * medRe (qArea γ g) + -t / a) + t = medRe (qArea γ g) by field_simp; ring]
  rfl

/-- The affine map to a centred field is given by the medians. -/
theorem centre_unique (hγ : γ ∈ Ioo 0 2) {g : HField} (h : Cl γ g) {a : ℝ} {t : ℝ} (ha : 0 < a)
    (hb : IsBalanced (qArea γ (chg γ hWin (chart a t) g))) : a = medIm (qArea γ g) ∧ t = medRe (qArea γ g) := by
  rw [S26B.area_aff hγ h.good t ha] at hb
  obtain ⟨h0, -, h2⟩ := Pf.S24_N10.existsUnique_chart _ h.half
  obtain ⟨e1, e2⟩ := h2 _ _ (inv_pos.2 ha) hb
  have e : a = medIm (qArea γ g) := inv_injective e1
  refine ⟨e, ?_⟩
  rw [← e, neg_div, neg_div, neg_inj, div_left_inj' ha.ne'] at e2
  exact e2

/-! ## Averages over the affine charts -/

/-- The affine chart `z ↦ e^r z + t`. -/
def act (γ : ℝ) (p : ℝ × ℝ) (g : HField) : HField := chg γ hWin (chart (Real.exp p.1) p.2) g

theorem act_act (p p' : ℝ × ℝ) (g : HField) : act γ p' (act γ p g) = act γ (p.1 + p'.1, Real.exp p.1 * p'.2 + p.2) g := by
  refine (chg_aff_aff p.2 p'.2 (Real.exp_pos p.1) (Real.exp_pos p'.1) g).trans ?_
  unfold act
  rw [Real.exp_add]; rfl

/-- A probability measure with the null sets of the plane. -/
def nuA : Measure (ℝ × ℝ) := (volume : Measure (ℝ × ℝ)).toFinite

instance : IsProbabilityMeasure nuA := by unfold nuA; infer_instance

theorem ae_nuA {p : ℝ × ℝ → Prop} : (∀ᵐ x ∂nuA, p x) ↔ ∀ᵐ x, p x := by unfold nuA; rw [ae_toFinite]

theorem std_hfield : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

/-- The choice of the point of a point mass. -/
def pickH : Measure HField → HField := have := std_hfield; (S03A11.exists_pick HField).choose

theorem measurable_pickH : Measurable pickH := have := std_hfield; (S03A11.exists_pick HField).choose_spec.1

theorem pickH_eq (ν : Measure HField) [IsProbabilityMeasure ν] (y : HField) (h : ∀ᵐ z ∂ν, z = y) : pickH ν = y :=
  have := std_hfield; (S03A11.exists_pick HField).choose_spec.2 ν y h

theorem measurable_cenAct (γ : ℝ) : Measurable fun q : HField × (ℝ × ℝ) => cen γ (act γ q.2 q.1) :=
  (measurable_cen γ).comp (S05M6.measurable_chg_family γ (U := hWin) (V := hWin) (F := fun p : ℝ × ℝ => chart (Real.exp p.1) p.2)
    (fun p => S26B.conf_chart p.2 (Real.exp_pos _)) fun z _ => by unfold chart; fun_prop)

/-- The law of the centred field in a random affine chart. -/
def lawA (γ : ℝ) (g : HField) : Measure HField := nuA.map fun p => cen γ (act γ p g)

theorem measurable_lawA (γ : ℝ) : Measurable (lawA γ) := by
  have hm := measurable_cenAct γ
  generalize hf : (fun q : HField × (ℝ × ℝ) => cen γ (act γ q.2 q.1)) = f at hm
  have h : lawA γ = fun g => (nuA.map (Prod.mk g)).map f := by
    funext g
    rw [Measure.map_map hm measurable_prodMk_left, ← hf]; rfl
  rw [h]
  have h1 : Measurable fun g : HField => nuA.map (Prod.mk g) := Measurable.map_prodMk_left
  exact (Measure.measurable_map _ hm).comp h1

/-- The centred field which almost all affine charts give. -/
def avgA (γ : ℝ) (g : HField) : HField := pickH (lawA γ g)

theorem measurable_avgA (γ : ℝ) : Measurable (avgA γ) := measurable_pickH.comp (measurable_lawA γ)

theorem meas_left {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {f : A × B → C} (hf : Measurable f) (a : A) :
    Measurable fun b => f (a, b) := hf.comp measurable_prodMk_left

theorem pick_map {f : ℝ × ℝ → HField} (hf : Measurable f) {y : HField} (h : ∀ᵐ p, f p = y) : pickH (nuA.map f) = y := by
  have := std_hfield
  have : IsProbabilityMeasure (nuA.map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  exact pickH_eq _ _ ((ae_map_iff hf.aemeasurable (measurableSet_singleton y)).2 (ae_nuA.2 h))

theorem avgA_eq {g y : HField} (h : ∀ᵐ p : ℝ × ℝ, cen γ (act γ p g) = y) : avgA γ g = y :=
  pick_map (meas_left (f := fun q : HField × (ℝ × ℝ) => cen γ (act γ q.2 q.1)) (measurable_cenAct γ) g) h

/-- Almost all affine charts give the same centred field. -/
def EvenA (γ : ℝ) (g : HField) : Prop := ∀ᵐ p : ℝ × ℝ, cen γ (act γ p g) = avgA γ g

theorem measurableSet_evenA (γ : ℝ) : MeasurableSet {g : HField | EvenA γ g} := by
  have := std_hfield
  have hE : MeasurableSet {q : HField × (ℝ × ℝ) | cen γ (act γ q.2 q.1) = avgA γ q.1} :=
    measurableSet_eq_fun (measurable_cenAct γ) ((measurable_avgA γ).comp measurable_fst)
  have h := measurable_measure_prodMk_left (ν := nuA) hE.compl
  convert h (measurableSet_singleton 0) using 1
  ext g
  exact (ae_nuA (p := fun x => cen γ (act γ x g) = avgA γ g)).symm

theorem quasi_prod {f g : ℝ → ℝ} (hf : Measure.QuasiMeasurePreserving f volume volume) (hg : Measure.QuasiMeasurePreserving g volume volume) :
    Measure.QuasiMeasurePreserving (fun x : ℝ × ℝ => (f x.1, g x.2)) volume volume := by
  refine ⟨(hf.measurable.comp measurable_fst).prodMk (hg.measurable.comp measurable_snd), ?_⟩
  show ((volume : Measure ℝ).prod (volume : Measure ℝ)).map (Prod.map f g) ≪ (volume : Measure ℝ).prod volume
  have : SFinite ((volume : Measure ℝ).map f) := inferInstance
  have : SFinite ((volume : Measure ℝ).map g) := inferInstance
  rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable]
  exact hf.absolutelyContinuous.prod hg.absolutelyContinuous

theorem even_act {g : HField} (h : EvenA γ g) (p : ℝ × ℝ) : EvenA γ (act γ p g) ∧ avgA γ (act γ p g) = avgA γ g := by
  have h1 : ∀ᵐ x : ℝ × ℝ, cen γ (act γ x (act γ p g)) = avgA γ g := by
    have q1 : Measure.QuasiMeasurePreserving (fun r : ℝ => p.1 + r) := (measurePreserving_add_left volume p.1).quasiMeasurePreserving
    have q2 : Measure.QuasiMeasurePreserving (fun t : ℝ => Real.exp p.1 * t + p.2) :=
      (measurePreserving_add_right volume p.2).quasiMeasurePreserving.comp
        ⟨measurable_const_mul _, by
          rw [Real.map_volume_mul_left (Real.exp_pos p.1).ne']
          exact Measure.smul_absolutelyContinuous⟩
    have := (quasi_prod q1 q2).ae h
    filter_upwards [this] with x hx
    rw [act_act]; exact hx
  have h2 := avgA_eq h1
  exact ⟨by unfold EvenA; rw [h2]; exact h1, h2⟩

theorem act_eq {a : ℝ} (t : ℝ) (ha : 0 < a) (g : HField) : chg γ hWin (affChart a t) g = act γ (Real.log a, t) g := by
  unfold act; rw [Real.exp_log ha]; rfl

theorem even_iff (g : HField) {a : ℝ} (t : ℝ) (ha : 0 < a) : EvenA γ (chg γ hWin (affChart a t) g) ↔ EvenA γ g := by
  refine ⟨fun h => ?_, fun h => act_eq (γ := γ) t ha g ▸ (even_act h _).1⟩
  have e : chg γ hWin (affChart a⁻¹ (-t / a)) (chg γ hWin (affChart a t) g) = g := by
    rw [chg_aff_aff t (-t / a) ha (inv_pos.2 ha) g, mul_inv_cancel₀ ha.ne', show a * (-t / a) + t = 0 by field_simp; ring]
    exact chg_aff_one g
  have h1 := (even_act h (Real.log a⁻¹, -t / a)).1
  rwa [← act_eq _ (inv_pos.2 ha), e] at h1

/-- **The centred field of a rooted disk.** -/
def nfm (γ : ℝ) : RDisk γ → HField := Quot.lift (fun g => if EvenA γ g then avgA γ g else 0) fun g g' ⟨a, b, ha, e⟩ => by
  subst e
  by_cases h : EvenA γ g
  · simp only [h, (even_iff g b ha).2 h, ite_true]
    rw [act_eq b ha]; exact (even_act h _).2.symm
  · simp only [h, mt (even_iff g b ha).1 h, ite_false]

theorem measurable_nfm (γ : ℝ) : Measurable (nfm γ) := fun _ hB =>
  (Measurable.ite (measurableSet_evenA γ) (measurable_avgA γ) measurable_const) hB

theorem nfm_mk (hγ : γ ∈ Ioo 0 2) {g : HField} (h : Cl γ g) : nfm γ (RDisk.mk γ g) = cen γ g := by
  have h1 : ∀ᵐ p : ℝ × ℝ, cen γ (act γ p g) = cen γ g := ae_of_all _ fun p => cen_aff hγ h p.2 (Real.exp_pos _)
  have h2 := avgA_eq h1
  have h3 : EvenA γ g := by unfold EvenA; rw [h2]; exact h1
  exact (ite_eq_left h3).trans h2

/-- The affine map of the medians of the area: it moves the centred chart to the chart of the field. -/
def med (γ : ℝ) (g : HField) : Sph ≃ₜ Sph :=
  if h : 0 < medIm (qArea γ g) then S27CB.aff (medIm (qArea γ g)) (medRe (qArea γ g)) h else Homeomorph.refl _

/-- The field of a bead, given in the outward chart, read in the chart `φ` of a component of the inward chart. -/
def cellF (γ : ℝ) (φ : SphereMap) (f : HField) : HField := chg γ hWin (localCoord φ) (chg γ hWin S26DA.turn f)

/-! ## The area-timed filling -/

/-- The whole area. -/
def tot (γ : ℝ) (g : HField) : ℝ≥0 := (qArea γ g univ).toNNReal

/-- The timed curve on `[0,ζ]` read backwards on `[0,1]`. -/
def backRun (ζ : ℝ≥0) (β : ℝ≥0 → Sph) (s : ℝ) : Sph := β (ζ * (1 - s).toNNReal)

/-- The timed curve on `[0,ζ]` read backwards, without its clock. -/
def backCurve (ζ : ℝ≥0) (β : ℝ≥0 → Sph) : Curve := Curve.ofFun (backRun ζ β)

/-- `q` is the field `g` with the curve `c` read backwards, timed by the area of `g`; almost every time is the only visit of its point. -/
structure IsFilled (γ : ℝ) (g : HField) (c : Curve) (q : Sk26.TDisk) : Prop where
  field : q.1 = g
  pos : 0 < tot γ g
  curve : backCurve (tot γ g) q.2 = c
  occ : ∀ s, occ (tot γ g) q.2 (AeFactor.piGen ℂ s) = qArea γ g (AeFactor.piGen ℂ s)
  once : Lev.leb {t | t ≤ tot γ g ∧ ((((0, tot γ g) : S02C9.Mk), q.2), t) ∈ Mult} = 0
  stop : ∀ u, tot γ g ≤ u → q.2 u = pole

/-! ## The gaps and the components -/

/-- The gaps of the clock `m` are matched by the labels `lb` with the components `V` of the inward chords of the list `r`. In the gap of a component with
closed chart `φ`, side `s` and filling `rootFill K s u` the timed disk is the centred field of the component with this filling, moved by the medians, and
`s` is the colour of the jump. -/
structure Match (γ : ℝ) (h : PlaneField) (η : Contour) (m : ℝ≥0 → ℝ≥0) (r : RawChain (Dec hWin 1)) (lb : ℕ → Region → ℝ≥0) : Prop where
  mem : ∀ i l p V, r i = some (l, p) → V ∈ (Sk25.inChord p).faces → lb i V ∈ Lev.gapLabels m
  onto : ∀ v ∈ Lev.gapLabels m, ∃ i l p V, r i = some (l, p) ∧ V ∈ (Sk25.inChord p).faces ∧ lb i V = v
  inj : ∀ i l p V i' l' p' V', r i = some (l, p) → V ∈ (Sk25.inChord p).faces → r i' = some (l', p') → V' ∈ (Sk25.inChord p').faces →
    lb i V = lb i' V' → i = i' ∧ V = V'
  cell : ∀ i l p V, r i = some (l, p) → V ∈ (Sk25.inChord p).faces → ∀ s φ u,
    Sk25.IsSwallowed (Sk25.bigK γ) (Sk25.inChord p) (Sk25.readIn p) V s φ u → (rootFill (Sk25.bigK γ) s u).trace ⊆ closure half →
    Sk25.GoesAs s (Sk25.inChord p) V φ →
      IsFilled γ (nfm γ (RDisk.mk γ (cellF γ φ p.1))) ((rootFill (Sk25.bigK γ) s u).map (med γ (cellF γ φ p.1)).symm)
        (Sk27.gapDisk γ h η m (lb i V)) ∧
      (Sk27.gapDisk γ h η m (lb i V)).disk γ = RDisk.mk γ (cellF γ φ p.1) ∧
      ∀ j, lb i V ∈ Lev.jumps (Sk27.halfForest γ h η m j).path ↔ j = s

/-! ## The lists in the model

`w` is a chain of fields with one inward chord for each bead; `R k c` are side and closed chart of the component of the point `z k` of the chord `c`. -/

/-- The components of all beads, each named by its bead and the first point of the list `z` in it. -/
def Idx (z : SeedList) (w : RawChain HField × (ℕ → Curve)) : Set (ℕ × ℕ) :=
  {i | (w.1 i.1).isSome ∧ ∀ k < i.2, (w.2 i.1).offCell (z k) ≠ (w.2 i.1).offCell (z i.2)}

/-- The side of a component. -/
def sideAt (R : ℕ → Curve → Side × SphereMap) (w : RawChain HField × (ℕ → Curve)) (i : ℕ × ℕ) : Side := (R i.2 (w.2 i.1)).1

/-- The field of a component in its chart. -/
def diskF (γ : ℝ) (R : ℕ → Curve → Side × SphereMap) (w : RawChain HField × (ℕ → Curve)) (i : ℕ × ℕ) : HField :=
  cellF γ (R i.2 (w.2 i.1)).2 (fieldAt w.1 i.1)

/-- The label at which the forest `A s` has the disk `d`. -/
def lbl {γ : ℝ} (A : (s : Side) → Forest γ s) (s : Side) (d : RDisk γ) : ℝ≥0 :=
  Classical.epsilon fun v => v ∈ Lev.jumps (A s).path ∧ (A s).disk v = d

/-- Different jumps of one side have different disks. -/
def Distinct {γ : ℝ} (A : (s : Side) → Forest γ s) : Prop :=
  ∀ s, ∀ v ∈ Lev.jumps (A s).path, ∀ v' ∈ Lev.jumps (A s).path, (A s).disk v = (A s).disk v' → v = v'

/-- Label and timed disk of a component, when its filling is the rooted filling of `u`; `T` puts the clock on a field with an untimed curve. -/
def atomB {γ : ℝ} (T : HField × Curve → Sk26.TDisk) (A : (s : Side) → Forest γ s) (R : ℕ → Curve → Side × SphereMap)
    (w : RawChain HField × (ℕ → Curve)) (i : ℕ × ℕ) (u : HField) : ℝ≥0 × Sk26.TDisk :=
  (lbl A (sideAt R w i) (RDisk.mk γ (diskF γ R w i)),
    T (nfm γ (RDisk.mk γ (diskF γ R w i)), (rootFill (Sk25.bigK γ) (sideAt R w i) u).map (med γ (diskF γ R w i)).symm))

/-- The fillings of all components. -/
def listB {γ : ℝ} (z : SeedList) (T : HField × Curve → Sk26.TDisk) (A : (s : Side) → Forest γ s) (R : ℕ → Curve → Side × SphereMap)
    (w : RawChain HField × (ℕ → Curve)) (U : ℕ × ℕ → HField) : Measure (ℝ≥0 × Sk26.TDisk) :=
  Measure.sum fun i : Idx z w => Measure.dirac (atomB T A R w i (U i))

/-- The disks of all components of one side. -/
def listM {γ : ℝ} (z : SeedList) (A : (s : Side) → Forest γ s) (R : ℕ → Curve → Side × SphereMap) (w : RawChain HField × (ℕ → Curve)) (s : Side) :
    Measure (ℝ≥0 × RDisk γ) :=
  Measure.sum fun i : ({i | i ∈ Idx z w ∧ sideAt R w i = s} : Set (ℕ × ℕ)) => Measure.dirac (lbl A s (RDisk.mk γ (diskF γ R w i)), RDisk.mk γ (diskF γ R w i))

/-- What is used of the auxiliary field `g` of one bead: the critical chord is the projection of the filling, its components are those of the points
`z k`, and each of them carries the rooted filling of its own field, with side and chart read from the chord. -/
structure GoodN (γ : ℝ) (z : SeedList) (R : ℕ → Curve → Side × SphereMap) (g : HField) : Prop where
  chord : Sk25.chordOf (pairedFill (Sk25.bigK γ) g) = graphPath (Sk25.bigK γ) (criticalPair (Sk25.bigK γ)) g
  faces : (graphPath (Sk25.bigK γ) (criticalPair (Sk25.bigK γ)) g).faces =
    range fun k => (graphPath (Sk25.bigK γ) (criticalPair (Sk25.bigK γ)) g).offCell (z k)
  cell : ∀ k, let c := graphPath (Sk25.bigK γ) (criticalPair (Sk25.bigK γ)) g
    let d := fusedAt (Sk25.bigK γ) (criticalPair (Sk25.bigK γ)) g (z k)
    d.side = (R k c).1 ∧ Sk25.IsSwallowed (Sk25.bigK γ) c (pairedFill (Sk25.bigK γ) g) (c.offCell (z k)) (R k c).1 (R k c).2 d.unsigned ∧
      Sk25.GoesAs (R k c).1 c (c.offCell (z k)) (R k c).2 ∧ (rootFill (Sk25.bigK γ) (R k c).1 d.unsigned).trace ⊆ closure half

/-- The list `r` with other labels. -/
def relab (t : ℕ → ℝ) (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := fun n => (r n).map fun q => (t n, q.2)

/-- `-log` of the mean of `e^{-F}` over the filling of a disk `d` with label `v` on the side `s`, when the filling is the rooted filling of a fresh field. -/
def hat {γ : ℝ} (T : HField × Curve → Sk26.TDisk) (F : ℝ≥0 × Sk26.TDisk → ℝ≥0∞) (s : Side) (d : ℝ≥0 × RDisk γ) : ℝ≥0∞ :=
  POIA.nlog (∫⁻ u, POIA.nexp (F (d.1, T (nfm γ d.2, rootFill (Sk25.bigK γ) s u))) ∂s.rootLaw (Sk25.bigK γ))

/-! ## Words of the parts E, M, N, Q, R -/

section Words

open MoT.Lev MoT.Sfc MoT.Sk25 MoT.Sk26 MoT.POIA

/-- The piece of the curve visited after the time `ζ(1-s)`, as a set of the open half-plane. -/
def tailSet (ζ : ℝ≥0) (β : ℝ≥0 → Sph) (s : ℝ) : Set ℂ := points hWin ∩ pt ⁻¹' (backRun ζ β '' Icc 0 s)

/-- The curve with its lifetime, as a point of the space `Pt`. -/
def toPt (γ : ℝ) (p : (HField × Curve) × TDisk) : Pt := ((0, tot γ p.1.1), p.2.2)

/-- Field and untimed curve of a timed disk. -/
def bare (γ : ℝ) (q : TDisk) : HField × Curve := (q.1, backCurve (tot γ q.1) q.2)

/-- Different jumps of one forest have different disks. -/
def One {s : Side} (F : Forest γ s) : Prop := ∀ v ∈ jumps F.path, ∀ v' ∈ jumps F.path, F.disk v = F.disk v' → v = v'

/-- The contour of a continuous function. -/
def ct (f : C(ℝ, ℂ)) : Contour := ⟨f⟩

/-- A continuous contour as a continuous function. -/
def toF (c : Contour) : C(ℝ, ℂ) := if h : Continuous c.η then ⟨c.η, h⟩ else 0

/-- Wedge and chords. -/
abbrev wc (γ : ℝ) (q : RawChain HField × (ℕ → HField)) : RawChain HField × (ℕ → Curve) := (q.1, modelChords γ q)

/-- The two lists of disks. -/
abbrev Two (γ : ℝ) : Type := Measure (ℝ≥0 × RDisk γ) × Measure (ℝ≥0 × RDisk γ)

/-- The function of the two lists. -/
def ker (T : HField × Curve → TDisk) (F : ℝ≥0 × TDisk → ℝ≥0∞) (m : Two γ) : ℝ≥0∞ := nexp (∫⁻ d, hat T F .left d ∂m.1 + ∫⁻ d, hat T F .right d ∂m.2)

/-- The two lists of disks of two forests. -/
def twoOf (A : Forest γ .left × Forest γ .right) : Two γ := (markMeasure (jumps A.1.path) A.1.disk, markMeasure (jumps A.2.path) A.2.disk)

/-- The chain of the wedge with inward chords. -/
def chainOf (γ : ℝ) (w : RawChain HField × (ℕ → Curve)) : Chain (DBead γ 1) := beads γ (attach (w.1, fun n _ => (w.2 n).map exchange))

end Words

end MoT.S27UC
