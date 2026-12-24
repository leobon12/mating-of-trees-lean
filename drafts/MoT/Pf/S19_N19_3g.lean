import MoT.Pf.S19_N19_3c
import IGBlueprint.Lib.N22_1CurveParts
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# A filled half carried by a map of the sphere

The labels of a filled half are times in the normalized parameter of the outward curve, which changes under a
map of the sphere. The new labels are a measurable function of the two raw curves and of the old labels, and they
keep the order, so the chain of surfaces does not change.
-/

open Set MeasureTheory Filter Topology IGBlueprint
open IGBlueprint.Lib.N4_3Rep IGBlueprint.Lib.StrongMarkov MoT.Sfc
open scoped unitInterval

namespace MoT.Pf.S19_N19_3

/-! ### The change of labels -/

/-- The new label of the old label `l`: the infimum of the new parameter over the points whose old parameter
is larger than `l`. -/
noncomputable def theta (p p' : RawCurve) (l : ℝ) : ℝ := ⨅ q : ℚ, if l < phr p' q then phr p q else 1

theorem phr_coe (p : RawCurve) (u : I) : phr p u = (Phi p u : ℝ) := by
  unfold phr
  rw [projIcc_val]

theorem theta_eq {p p' : RawCurve} {s : I} (h1 : (s : ℝ) < 1) (hstr : ∀ u : I, s < u → Phi p' s < Phi p' u) :
    theta p p' (phr p' s) = phr p s := by
  have hiff : ∀ q : ℚ, phr p' s < phr p' q ↔ (s : ℝ) < q := by
    intro q
    constructor
    · intro h
      by_contra hc
      exact (not_lt.2 (monotone_phr p' (not_lt.1 hc))) h
    · intro h
      rw [phr_coe]
      refine hstr (projIcc 0 1 zero_le_one (q : ℝ)) ?_
      show (s : ℝ) < (projIcc (0 : ℝ) 1 zero_le_one (q : ℝ) : ℝ)
      rw [coe_projIcc]
      exact lt_of_lt_of_le (lt_min h1 h) (le_max_right _ _)
  unfold theta
  simp only [hiff]
  have hle : ∀ q : ℚ, phr p s ≤ (if (s : ℝ) < q then phr p q else 1) := by
    intro q
    split_ifs with h
    · exact monotone_phr p h.le
    · exact (phr_mem p _).2
  have hbdd : BddBelow (range fun q : ℚ => if (s : ℝ) < q then phr p q else (1 : ℝ)) :=
    ⟨phr p s, by rintro _ ⟨q, rfl⟩; exact hle q⟩
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (le_ciInf hle)
  have hc : ∀ᶠ x in 𝓝 (s : ℝ), phr p x < phr p s + ε :=
    (continuous_phr p).continuousAt.eventually_lt_const (lt_add_of_pos_right _ hε)
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 hc
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (lt_add_of_pos_right (s : ℝ) hδ)
  refine (ciInf_le hbdd q).trans ?_
  rw [if_pos hq1]
  refine (hb ?_).le
  rw [Real.dist_eq, abs_of_pos (sub_pos.2 hq1)]
  linarith

theorem measurable_phr (q : ℝ) : Measurable fun p : RawCurve => phr p q := by
  unfold phr Phi
  exact measurable_subtype_coe.comp (continuous_projIcc.measurable.comp
    ((IGBlueprint.Lib.CurveRepMeasurable.measurable_clock _).div
      (IGBlueprint.Lib.CurveRepMeasurable.measurable_clock _)))

theorem measurable_theta : Measurable fun x : (RawCurve × RawCurve) × ℝ => theta x.1.1 x.1.2 x.2 := by
  unfold theta
  refine Measurable.iInf fun q => Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_lt measurable_snd ((measurable_phr _).comp (measurable_snd.comp measurable_fst))
  · exact (measurable_phr _).comp (measurable_fst.comp measurable_fst)

/-! ### Relabelled chains -/

/-- The chain with the labels changed by `f`. -/
def relabel {X : Type} (f : ℝ → ℝ) (r : RawChain X) : RawChain X :=
  fun n => (r n).map fun q => (f q.1, q.2)

theorem measurable_parMap {W X Y : Type} [MeasurableSpace W] [MeasurableSpace X] [MeasurableSpace Y] [Nonempty X]
    {f : W × X → Y} (hf : Measurable f) :
    Measurable fun x : W × Option X => x.2.map fun z => f (x.1, z) := by
  classical
  obtain ⟨d⟩ := ‹Nonempty X›
  have hsome : Measurable (some : Y → Option Y) := by
    refine measurable_generateFrom ?_
    rintro B (rfl | ⟨A, hA, rfl⟩)
    · have : (some : Y → Option Y) ⁻¹' {none} = ∅ := by ext; simp
      rw [this]; exact MeasurableSet.empty
    · rwa [preimage_image_eq _ (Option.some_injective Y)]
  have hnone : MeasurableSet ({none} : Set (Option X)) :=
    MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  have hget : Measurable fun o : Option X => o.getD d := by
    intro A hA
    have : (fun o : Option X => o.getD d) ⁻¹' A = some '' A ∪ (if d ∈ A then {none} else ∅) := by
      ext o; cases o <;> split_ifs <;> simp [*]
    rw [this]
    refine (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨A, hA, rfl⟩)).union ?_
    split_ifs
    · exact hnone
    · exact MeasurableSet.empty
  have e : (fun x : W × Option X => x.2.map fun z => f (x.1, z))
      = fun x => if x.2 = none then none else some (f (x.1, x.2.getD d)) := by
    funext x
    rcases x with ⟨w, _ | z⟩ <;> simp
  rw [e]
  exact Measurable.ite (measurable_snd hnone) measurable_const
    (hsome.comp (hf.comp (measurable_fst.prodMk (hget.comp measurable_snd))))

theorem measurable_relabel {W X : Type} [MeasurableSpace W] [MeasurableSpace X] [Nonempty X] {g : W → ℝ → ℝ}
    (hg : Measurable fun x : W × ℝ => g x.1 x.2) : Measurable fun y : W × RawChain X => relabel (g y.1) y.2 := by
  refine measurable_pi_iff.2 fun n => ?_
  have hf : Measurable fun z : W × (ℝ × X) => (g z.1 z.2.1, z.2.2) :=
    (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk (measurable_snd.comp measurable_snd)
  have h2 : Measurable fun y : W × RawChain X => (y.1, y.2 n) :=
    measurable_fst.prodMk ((measurable_pi_apply n).comp measurable_snd)
  exact (measurable_parMap (f := fun z : W × (ℝ × X) => (g z.1 z.2.1, z.2.2)) hf).comp h2

attribute [local irreducible] theta in
theorem aemeasurable_relabel {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [Nonempty X] {P : Measure Ω}
    {p p' : Ω → RawCurve} (hp : AEMeasurable p P) (hp' : AEMeasurable p' P) {r : Ω → RawChain X}
    (hr : AEMeasurable r P) : AEMeasurable (fun x => relabel (theta (p x) (p' x)) (r x)) P :=
  (measurable_relabel (W := RawCurve × RawCurve) (X := X) (g := fun w l => theta w.1 w.2 l)
    measurable_theta).comp_aemeasurable ((hp.prodMk hp').prodMk hr)

theorem sameChain_relabel {X : Type} {f : ℝ → ℝ} {r : RawChain X}
    (hf : ∀ n m l p l' p', r n = some (l, p) → r m = some (l', p') → (l < l' ↔ f l < f l')) :
    SameChain r (relabel f r) := by
  have hs : ∀ n, (r n).isSome ↔ (relabel f r n).isSome := fun n => by simp [relabel]
  have hg : ∀ (n : ℕ) (hn : (r n).isSome), (relabel f r n).get ((hs n).1 hn) = (f ((r n).get hn).1, ((r n).get hn).2) := by
    intro n hn
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 hn
    simp [relabel, hv]
  refine ⟨Equiv.subtypeEquivRight hs, fun n => ?_, fun n m => ?_⟩
  · exact (congrArg Prod.snd (hg n.1 n.2)).symm
  · have h1 := hg n.1 n.2
    have h2 := hg m.1 m.2
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 n.2
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 m.2
    have := hf n.1 m.1 v.1 v.2 w.1 w.2 hv hw
    change _ ↔ ((relabel f r n.1).get ((hs _).1 n.2)).1 < ((relabel f r m.1).get ((hs _).1 m.2)).1
    rw [h1, h2]
    simpa [hv, hw] using this

theorem relabel_map {X Y : Type} (g : X → Y) (f : ℝ → ℝ) (r : RawChain X) :
    (relabel f r).map g = relabel f (r.map g) := by
  funext n
  cases h : r n <;> simp [relabel, RawChain.map, h]

theorem beads_relabel {γ : ℝ} {m : ℕ} {f : ℝ → ℝ} {r : RawChain (Dec hWin m)}
    (hf : ∀ n n' l p l' p', r n = some (l, p) → r n' = some (l', p') → (l < l' ↔ f l < f l')) :
    beads γ (relabel f r) = beads γ r := by
  unfold beads
  rw [relabel_map]
  refine (Quotient.sound (sameChain_relabel fun n n' l p l' p' h h' => ?_)).symm
  simp only [RawChain.map, Option.map_eq_some_iff] at h h'
  obtain ⟨⟨a, b⟩, ha, he⟩ := h
  obtain ⟨⟨a', b'⟩, ha', he'⟩ := h'
  obtain ⟨rfl, -⟩ := Prod.ext_iff.1 he
  obtain ⟨rfl, -⟩ := Prod.ext_iff.1 he'
  exact hf n n' _ b _ b' ha ha'

/-! ### The first visit of a region -/

/-- The first time the raw curve is in `U`. -/
noncomputable def hit (p : RawCurve) (U : Set Sph) : ℝ := sInf (Subtype.val '' {u : I | p u ∈ U})

/-- The last time. -/
noncomputable def lst (p : RawCurve) (U : Set Sph) : ℝ := sSup (Subtype.val '' {u : I | p u ∈ U})

structure Visit (p : RawCurve) (U : Set Sph) : Prop where
  isOpen : IsOpen U
  ne : {u : I | p u ∈ U}.Nonempty
  zero : p 0 ∉ U

theorem bdd_vis (p : RawCurve) (U : Set Sph) :
    BddBelow (Subtype.val '' {u : I | p u ∈ U}) ∧ BddAbove (Subtype.val '' {u : I | p u ∈ U}) :=
  ⟨⟨0, by rintro _ ⟨u, -, rfl⟩; exact u.2.1⟩, ⟨1, by rintro _ ⟨u, -, rfl⟩; exact u.2.2⟩⟩

theorem hit_mem {p : RawCurve} {U : Set Sph} (h : Visit p U) : hit p U ∈ I ∧ lst p U ∈ I ∧ hit p U ≤ lst p U := by
  obtain ⟨u, hu⟩ := h.ne
  have hm : (u : ℝ) ∈ Subtype.val '' {u : I | p u ∈ U} := mem_image_of_mem _ hu
  have h1 : hit p U ≤ u := csInf_le (bdd_vis p U).1 hm
  have h2 : (u : ℝ) ≤ lst p U := le_csSup (bdd_vis p U).2 hm
  have h3 : 0 ≤ hit p U := le_csInf ⟨_, hm⟩ (by rintro _ ⟨v, -, rfl⟩; exact v.2.1)
  have h4 : lst p U ≤ 1 := csSup_le ⟨_, hm⟩ (by rintro _ ⟨v, -, rfl⟩; exact v.2.2)
  exact ⟨⟨h3, h1.trans u.2.2⟩, ⟨u.2.1.trans h2, h4⟩, h1.trans h2⟩

/-- After the first visit the normalized clock has moved. -/
theorem hit_strict {p : RawCurve} (hL : 0 < Curve.clock p 1) {U : Set Sph} (h : Visit p U) :
    hit p U < 1 ∧ ∀ u : I, hit p U < u → Phi p ⟨hit p U, (hit_mem h).1⟩ < Phi p u := by
  set s : I := ⟨hit p U, (hit_mem h).1⟩ with hs
  have hsU : p s ∉ U := by
    intro hc
    have h0 : (0 : ℝ) < hit p U := by
      refine lt_of_le_of_ne (hit_mem h).1.1 fun he => h.zero ?_
      have : s = 0 := Subtype.ext he.symm
      rwa [this] at hc
    obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.1 (h.isOpen.preimage p.continuous) s hc
    set v : ℝ := max 0 (hit p U - δ / 2) with hv
    have hv1 : v < hit p U := max_lt h0 (by linarith)
    have hvI : v ∈ I := ⟨le_max_left _ _, hv1.le.trans (hit_mem h).1.2⟩
    have hvU : p ⟨v, hvI⟩ ∈ U := by
      refine hb ?_
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_sub_lt_iff]
      have : hit p U - δ / 2 ≤ v := le_max_right _ _
      constructor <;> show _ < δ
      · show v - hit p U < δ
        linarith
      · show hit p U - v < δ
        linarith
    exact absurd (csInf_le (bdd_vis p U).1 ⟨⟨v, hvI⟩, hvU, rfl⟩ : hit p U ≤ v) (not_le.2 hv1)
  have hlt : ∀ u : I, hit p U < u → Phi p s < Phi p u := by
    intro u hu
    obtain ⟨_, ⟨v, hv, rfl⟩, hvu⟩ := exists_lt_of_csInf_lt (h.ne.image _) hu
    have hsv : s ≤ v := (csInf_le (bdd_vis p U).1 (mem_image_of_mem _ hv) : hit p U ≤ v)
    refine lt_of_lt_of_le (lt_of_le_of_ne (Phi_mono p hsv) fun he => ?_) (Phi_mono p (show v ≤ u from hvu.le))
    exact hsU (by rw [eq_of_Phi_eq p hL he]; exact hv)
  refine ⟨?_, hlt⟩
  obtain ⟨u, hu⟩ := h.ne
  have h1 : hit p U ≤ u := csInf_le (bdd_vis p U).1 (mem_image_of_mem _ hu)
  rcases h1.lt_or_eq with h2 | h2
  · exact h2.trans_le u.2.2
  · have : s = u := Subtype.ext h2
    exact absurd (this ▸ hu) hsU

theorem inRegion_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) (U : Set Sph) :
    (Curve.ofRaw p).inRegion U = phr p '' (Subtype.val '' {u : I | p u ∈ U}) := by
  ext t
  constructor
  · rintro ⟨ht, htU⟩
    obtain ⟨u, hu⟩ := Phi_surj p hL ⟨t, ht⟩
    have e : phr p u = t := by rw [phr_coe, hu]
    refine ⟨u, ⟨u, ?_, rfl⟩, e⟩
    rw [← e, run_phr hL, projIcc_val] at htU
    exact htU
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    refine ⟨phr_mem p _, ?_⟩
    show (Curve.ofRaw p).run (phr p u) ∈ U
    rw [run_phr hL, projIcc_val]
    exact hu

theorem firstIn_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {U : Set Sph} (h : Visit p U) :
    (Curve.ofRaw p).firstIn U = phr p (hit p U) ∧ (Curve.ofRaw p).lastIn U = phr p (lst p U) := by
  unfold Curve.firstIn Curve.lastIn hit lst
  rw [inRegion_ofRaw hL]
  exact ⟨((monotone_phr p).map_csInf_of_continuousAt (continuous_phr p).continuousAt (h.ne.image _)
      (bdd_vis p U).1).symm,
    ((monotone_phr p).map_csSup_of_continuousAt (continuous_phr p).continuousAt (h.ne.image _)
      (bdd_vis p U).2).symm⟩

theorem inBlock_ofRaw {p : RawCurve} (hL : 0 < Curve.clock p 1) {U : Set Sph} (h : Visit p U) :
    (Curve.ofRaw p).inBlock U =
      Curve.ofFun fun x => p (projIcc 0 1 zero_le_one (hit p U + (lst p U - hit p U) * x)) := by
  unfold Curve.inBlock
  rw [(firstIn_ofRaw hL h).1, (firstIn_ofRaw hL h).2]
  exact part_ofRaw hL (hit_mem h).1 (hit_mem h).2.1 (hit_mem h).2.2

/-! ### A map of the sphere -/

theorem map_univ (p : RawCurve) (Φ : Sph ≃ₜ Sph) :
    (Curve.ofRaw p).map Φ = Curve.ofRaw ⟨Φ ∘ p, Φ.continuous.comp p.continuous⟩ := by
  rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw (K := univ) isCompact_univ (fun _ => mem_univ _)
    Φ.continuous.continuousOn]
  rfl

theorem ofFun_map (p : RawCurve) (Φ : Sph ≃ₜ Sph) (g : ℝ → I) (hg : Continuous g) :
    (Curve.ofFun fun x => p (g x)).map Φ = Curve.ofFun fun x => Φ (p (g x)) := by
  let q : RawCurve := ⟨fun u => p (g u), p.continuous.comp (hg.comp continuous_subtype_val)⟩
  let q' : RawCurve := ⟨fun u => Φ (p (g u)), Φ.continuous.comp q.continuous⟩
  rw [IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw (q := q) fun _ => rfl,
    IGBlueprint.Lib.N1_2.ofFun_eq_ofRaw (q := q') fun _ => rfl, map_univ]
  rfl

section Carry

variable {p p' : RawCurve} {Φ : Sph ≃ₜ Sph} (hp : ∀ u, p u = Φ (p' u))
include hp

theorem vis_image (U : Set Sph) : {u : I | p u ∈ Φ '' U} = {u : I | p' u ∈ U} := by
  ext u
  show p u ∈ Φ '' U ↔ p' u ∈ U
  rw [hp, Φ.injective.mem_set_image]

theorem visit_image {U : Set Sph} (h : Visit p' U) : Visit p (Φ '' U) := by
  refine ⟨Φ.isOpenMap _ h.isOpen, by rw [vis_image hp]; exact h.ne, ?_⟩
  rw [hp, Φ.injective.mem_set_image]
  exact h.zero

theorem hit_image (U : Set Sph) : hit p (Φ '' U) = hit p' U ∧ lst p (Φ '' U) = lst p' U := by
  unfold hit lst
  rw [vis_image hp]
  exact ⟨rfl, rfl⟩

theorem inBlock_image (hL : 0 < Curve.clock p 1) (hL' : 0 < Curve.clock p' 1) {U : Set Sph} (h : Visit p' U) :
    ((Curve.ofRaw p').inBlock U).map Φ = (Curve.ofRaw p).inBlock (Φ '' U) := by
  rw [inBlock_ofRaw hL' h, inBlock_ofRaw hL (visit_image hp h), (hit_image hp U).1, (hit_image hp U).2,
    ofFun_map p' Φ (fun x => projIcc 0 1 zero_le_one (hit p' U + (lst p' U - hit p' U) * x))
      (continuous_projIcc.comp (by fun_prop))]
  exact congrArg Curve.ofFun (funext fun x => (hp _).symm)

theorem theta_firstIn (hL : 0 < Curve.clock p 1) (hL' : 0 < Curve.clock p' 1) {U : Set Sph} (h : Visit p' U) :
    theta p p' ((Curve.ofRaw p').firstIn U) = (Curve.ofRaw p).firstIn (Φ '' U) := by
  rw [(firstIn_ofRaw hL' h).1, (firstIn_ofRaw hL (visit_image hp h)).1, (hit_image hp U).1]
  exact theta_eq (s := ⟨hit p' U, (hit_mem h).1⟩) (hit_strict hL' h).1 (hit_strict hL' h).2

theorem firstIn_lt (hL : 0 < Curve.clock p 1) (hL' : 0 < Curve.clock p' 1) {U U₂ : Set Sph} (h : Visit p' U)
    (h₂ : Visit p' U₂) :
    (Curve.ofRaw p').firstIn U < (Curve.ofRaw p').firstIn U₂ ↔
      (Curve.ofRaw p).firstIn (Φ '' U) < (Curve.ofRaw p).firstIn (Φ '' U₂) := by
  have key : ∀ (q : RawCurve), 0 < Curve.clock q 1 → ∀ V V₂ : Set Sph, Visit q V → Visit q V₂ →
      ((Curve.ofRaw q).firstIn V < (Curve.ofRaw q).firstIn V₂ ↔ hit q V < hit q V₂) := by
    intro q hq V V₂ hV hV₂
    rw [(firstIn_ofRaw hq hV).1, (firstIn_ofRaw hq hV₂).1]
    constructor
    · intro hlt
      by_contra hc
      exact (not_lt.2 (monotone_phr q (not_lt.1 hc))) hlt
    · intro hlt
      have := (hit_strict hq hV).2 ⟨hit q V₂, (hit_mem hV₂).1⟩ hlt
      change phr q ((⟨hit q V, (hit_mem hV).1⟩ : I) : ℝ) < phr q ((⟨hit q V₂, (hit_mem hV₂).1⟩ : I) : ℝ)
      rw [phr_coe, phr_coe]
      exact this
  rw [key p' hL' U U₂ h h₂, key p hL _ _ (visit_image hp h) (visit_image hp h₂), (hit_image hp U).1,
    (hit_image hp U₂).1]

end Carry

/-- **A filled half is carried by a map of the sphere** which takes the outward curve, the open half and the
blocks to those of the other. The labels change by `theta`. -/
theorem isHalf_carry {γ : ℝ} {h h' : PlaneField} {c c' : Contour} (hc : c.proper) (hc' : c'.proper) {t t' : ℝ}
    {e e' : Side} {Φ : Sph ≃ₜ Sph} (hp : ∀ u, outRaw c hc t e u = Φ (outRaw c' hc' t' e' u))
    (hW : onSphere (win (halfImage c t e)) = Φ '' onSphere (win (halfImage c' t' e')))
    (hvis : ∀ U, IsComp (onSphere (win (halfImage c' t' e'))) U → Visit (outRaw c' hc' t' e') U)
    (hblock : ∀ U p, IsComp (onSphere (win (halfImage c' t' e'))) U → IsBlock γ h' (outward c' t' e') U p →
      (outward c t e).inBlock (Φ '' U) = ((outward c' t' e').inBlock U).map Φ → IsBlock γ h (outward c t e) (Φ '' U) p)
    {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h' c' t' e' r) :
    IsHalf γ h c t e (relabel (theta (outRaw c hc t e) (outRaw c' hc' t' e')) r) ∧
      beads γ (relabel (theta (outRaw c hc t e) (outRaw c' hc' t' e')) r) = beads γ r := by
  obtain ⟨V, h1, h2⟩ := hr
  set p := outRaw c hc t e with hpdef
  set p' := outRaw c' hc' t' e' with hpdef'
  have hL : 0 < Curve.clock p 1 := clock_outRaw hc t e
  have hL' : 0 < Curve.clock p' 1 := clock_outRaw hc' t' e'
  have hA : outward c t e = Curve.ofRaw p := outward_eq hc t e
  have hA' : outward c' t' e' = Curve.ofRaw p' := outward_eq hc' t' e'
  have hcomp : ∀ U, IsComp (onSphere (win (halfImage c' t' e'))) U →
      IsComp (onSphere (win (halfImage c t e))) (Φ '' U) := by
    rintro U ⟨z, hz, rfl⟩
    rw [hW]
    exact ⟨Φ z, mem_image_of_mem _ hz, Φ.image_connectedComponentIn hz⟩
  have hcomp' : ∀ U, IsComp (onSphere (win (halfImage c t e))) U →
      ∃ U', IsComp (onSphere (win (halfImage c' t' e'))) U' ∧ U = Φ '' U' := by
    rintro U ⟨z, hz, rfl⟩
    rw [hW] at hz ⊢
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨_, ⟨w, hw, rfl⟩, (Φ.image_connectedComponentIn hw).symm⟩
  constructor
  · refine ⟨fun n => Φ '' V n, fun n l q hn => ?_, fun U hU => ?_⟩
    · simp only [relabel, Option.map_eq_some_iff] at hn
      obtain ⟨⟨l', q'⟩, hn', he⟩ := hn
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hU, hl, hb⟩ := h1 n l' q' hn'
      refine ⟨hcomp _ hU, ?_, hblock _ _ hU hb ?_⟩
      · rw [hl, hA, hA']
        exact theta_firstIn hp hL hL' (hvis _ hU)
      · rw [hA, hA']
        exact (inBlock_image hp hL hL' (hvis _ hU)).symm
    · obtain ⟨U', hU', rfl⟩ := hcomp' U hU
      obtain ⟨n, ⟨hn, hVn⟩, huniq⟩ := h2 U' hU'
      refine ⟨n, ⟨by simpa [relabel] using hn, congrArg (fun W : Set Sph => Φ '' W) hVn⟩, fun m hm => huniq m ⟨by simpa [relabel] using hm.1, ?_⟩⟩
      exact Φ.injective.image_injective hm.2
  · refine beads_relabel fun n n' l q l₂ q₂ hn hn' => ?_
    obtain ⟨hU, hl, -⟩ := h1 n l q hn
    obtain ⟨hU₂, hl₂, -⟩ := h1 n' l₂ q₂ hn'
    rw [hl, hl₂, hA', theta_firstIn hp hL hL' (hvis _ hU), theta_firstIn hp hL hL' (hvis _ hU₂)]
    exact firstIn_lt hp hL hL' (hvis _ hU) (hvis _ hU₂)

end MoT.Pf.S19_N19_3
