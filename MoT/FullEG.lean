import IGBlueprint.Lib.N9_3_OneLaunch
import IGBlueprint.S17Reversal
import IGBlueprint.S36Jordan
import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import LQGMetric
import MoT.Pf.S19_N19_U
import MoT.S19BRBA

/-!
# Items for every embedding, part G: the half at a time under a complex factor

`isHalf_mul`: a list of the half of `(h, c)` is, with the labels moved by the change of clock of the outward curve, a list of the half of the pair in the chart
multiplied by `m`; the blocks are the same. `beads_relab`: the chain does not change.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Sfc MoT.S19BRB IGBlueprint.Lib

variable {γ : ℝ}

/-! ## New labels -/

/-- The list with the labels `f l`. -/
def relab {X : Type} (f : ℝ → ℝ) (r : RawChain X) : RawChain X := fun n => (r n).map fun p => (f p.1, p.2)

theorem relab_some {X : Type} {f : ℝ → ℝ} {r : RawChain X} {n : ℕ} {l : ℝ} {p : X} (h : relab f r n = some (l, p)) :
    ∃ l₀, r n = some (l₀, p) ∧ l = f l₀ := by
  obtain ⟨⟨a, b⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h2
  exact ⟨a, by rw [h1]; exact congrArg (fun x => some (a, x)) h4, h3.symm⟩

theorem relab_isSome {X : Type} (f : ℝ → ℝ) (r : RawChain X) (n : ℕ) : (relab f r n).isSome = (r n).isSome := Option.isSome_map

theorem beads_relab {k : ℕ} {f : ℝ → ℝ} (hf : StrictMono f) (r : RawChain (Dec hWin k)) : beads γ (relab f r) = beads γ r := by
  refine Quotient.sound (SameChain.symm ?_)
  have key : ∀ n, (relab f r).map (DBead.mk γ) n = ((r.map (DBead.mk γ)) n).map fun p => (f p.1, p.2) := fun n => by
    show ((r n).map _).map _ = ((r n).map _).map _
    rw [Option.map_map, Option.map_map]; rfl
  have hs : ∀ n, ((r.map (DBead.mk γ)) n).isSome ↔ ((relab f r).map (DBead.mk γ) n).isSome := fun n => by rw [key, Option.isSome_map]
  have hg : ∀ n (h : ((r.map (DBead.mk γ)) n).isSome), (((relab f r).map (DBead.mk γ) n).get ((hs n).1 h)) =
      (f (((r.map (DBead.mk γ)) n).get h).1, (((r.map (DBead.mk γ)) n).get h).2) := fun n h => by
    simp only [key]; rw [Option.get_map]
  refine ⟨Equiv.subtypeEquivRight hs, fun n => ?_, fun n m => ?_⟩
  · show _ = (((relab f r).map (DBead.mk γ) n).get _).2
    rw [hg n n.2]
  · show _ ↔ (((relab f r).map (DBead.mk γ) n).get _).1 < (((relab f r).map (DBead.mk γ) m).get _).1
    rw [hg n n.2, hg m m.2]
    exact hf.lt_iff_lt.symm

/-! ## The curve of the half -/

theorem outward_mul {c : Contour} (hc : c.proper) {m : ℂ} (hm : m ≠ 0) (t : ℝ) (e : Side) :
    outward (dilate m c) t e = (outward c t e).map (af m 0) := by
  have h1 : ContinuousOn (fun u : ℝ => if u < 1 then pt (c.η (t + e.sign * u / (1 - u))) else pole) unitInterval := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact Pf.S19_N19_U.continuous_outFun hc t e
  unfold outward
  rw [N79_1StubAfter.map_ofFun_on h1 isCompact_univ (fun _ _ => mem_univ _) (af_cont hm).continuousOn]
  refine congrArg Curve.ofFun (funext fun u => ?_)
  rw [Function.comp_apply]
  split_ifs
  · show pt (m * _) = pt (m * _ + 0)
    rw [add_zero]
  · rfl

theorem outward_ends {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) : (outward c t e).start ≠ (outward c t e).finish := by
  have h1 : Curve.ofFun (fun u : ℝ => if u < 1 then pt (c.η (t + e.sign * u / (1 - u))) else pole) =
      Curve.ofRaw ⟨fun u => Pf.S19_N19_U.outFun c t e u, Pf.S19_N19_U.continuous_outFun hc t e⟩ := N17_2Chart.ofFun_eq fun _ => rfl
  have h2 : (outward c t e).start = pt (c.η (t + e.sign * 0 / (1 - 0))) ∧ (outward c t e).finish = pole := by
    show (Curve.ofFun _).start = _ ∧ (Curve.ofFun _).finish = _
    rw [h1]
    refine ⟨(N4_3Rep.start_ofRaw _).trans ?_, (N4_3Rep.finish_ofRaw _).trans ?_⟩
    · exact ite_eq_left zero_lt_one
    · exact ite_eq_right (lt_irrefl _)
  rw [h2.1, h2.2]
  exact OnePoint.coe_ne_infty _

variable {a : ℂ} {f : ℝ ≃o ℝ} {A A' : Curve}

theorem inRegion_af (H : Sim a 0 f A A') (V : Region) : A'.inRegion (af a 0 '' V) = f '' A.inRegion V := by
  ext t
  constructor
  · rintro ⟨ht, hV⟩
    have h1 : f.symm t ∈ Icc (0 : ℝ) 1 := H.mem.1 (by rwa [f.apply_symm_apply])
    have h2 := H.run _ h1
    rw [f.apply_symm_apply] at h2
    rw [h2] at hV
    exact ⟨f.symm t, ⟨h1, (af_inj H.ne).mem_set_image.1 hV⟩, f.apply_symm_apply t⟩
  · rintro ⟨r, ⟨hr, hV⟩, rfl⟩
    exact ⟨H.mem.2 hr, by rw [H.run r hr]; exact mem_image_of_mem _ hV⟩

theorem firstIn_af (H : Sim a 0 f A A') (V : Region) : A'.firstIn (af a 0 '' V) = f (A.firstIn V) := by
  unfold Curve.firstIn
  rw [inRegion_af H]
  rcases (A.inRegion V).eq_empty_or_nonempty with e | hne
  · rw [e, image_empty, Real.sInf_empty, H.zero]
  · exact (f.map_csInf' hne ⟨0, fun _ ht => ht.1.1⟩).symm

theorem lastIn_af (H : Sim a 0 f A A') (V : Region) : A'.lastIn (af a 0 '' V) = f (A.lastIn V) := by
  unfold Curve.lastIn
  rw [inRegion_af H]
  rcases (A.inRegion V).eq_empty_or_nonempty with e | hne
  · rw [e, image_empty, Real.sSup_empty, H.zero]
  · exact (f.map_csSup' hne ⟨1, fun _ ht => ht.1.2⟩).symm

theorem inBlock_af (H : Sim a 0 f A A') (V : Region) : A'.inBlock (af a 0 '' V) = (A.inBlock V).map (af a 0) := by
  have hc := af_cont (b := 0) H.ne
  have hI : 0 ≤ A.firstIn V ∧ A.firstIn V ≤ A.lastIn V ∧ A.lastIn V ≤ 1 := by
    unfold Curve.firstIn Curve.lastIn
    rcases (A.inRegion V).eq_empty_or_nonempty with e | hne
    · rw [e, Real.sInf_empty, Real.sSup_empty]; exact ⟨le_rfl, le_rfl, zero_le_one⟩
    · have hb : BddBelow (A.inRegion V) := ⟨0, fun _ ht => ht.1.1⟩
      have ha : BddAbove (A.inRegion V) := ⟨1, fun _ ht => ht.1.2⟩
      exact ⟨le_csInf hne fun _ ht => ht.1.1, csInf_le_csSup hne hb ha, csSup_le hne fun _ ht => ht.1.2⟩
  unfold Curve.inBlock
  rw [firstIn_af H, lastIn_af H, N60_4Fin.part_map hI.1 hI.2.1 hI.2.2 hc.continuousOn]
  exact N47_2Fin.part_of (d := A') (G := af a 0 ∘ A.run) (σ := f) hI.2.1 f.continuous.continuousOn (f.monotone.monotoneOn _)
    fun t ht => H.run t ⟨hI.1.trans ht.1, ht.2.trans hI.2.2⟩

/-! ## The blocks -/

/-- The field in a chart does not see the factor. -/
theorem chg_ext (ha : a ≠ 0) (h : PlaneField) {F : SphereMap} {U : Region} (hF : Extended F half U) (hUp : pole ∉ U) :
    chg γ hWin (localCoord (af a 0 ∘ F)) (chg γ ⊤ (fun z => a⁻¹ * z) h) = chg γ hWin (localCoord F) h := by
  obtain ⟨⟨-, -, hb, -, hd⟩, -⟩ := hF
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => ⟨z, hz, rfl⟩
  have hfin : ∀ z ∈ points hWin, F (pt z) ≠ pole := fun z hz h => hUp (h ▸ hb.mapsTo (hH z hz))
  have hval : ∀ z ∈ points hWin, F (pt z) = pt (localCoord F z) := fun z hz => by
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 (hfin z hz)
    show _ = pt (value (F (pt z)))
    rw [← hw]; rfl
  have hc : Conf (localCoord F) hWin ⊤ := by
    refine ⟨fun z hz => (hd z (hH z hz) (hfin z hz)).differentiableWithinAt, fun z hz w hw hzw => ?_, fun _ _ => trivial⟩
    have h1 : F (pt z) = F (pt w) := by rw [hval z hz, hval w hw]; exact congrArg pt hzw
    exact OnePoint.coe_injective (hb.injOn (hH z hz) (hH w hw) h1)
  have hc' : Conf (fn a 0 ∘ localCoord F) hWin ⊤ :=
    ⟨(hc.diff.const_mul _).add_const 0, fun z hz w hw h => hc.inj hz hw (mul_left_cancel₀ ha (add_right_cancel h)), fun _ _ => trivial⟩
  have he : EqOn (localCoord (af a 0 ∘ F)) (fn a 0 ∘ localCoord F) (points hWin) := fun z hz => coord_af (hfin z hz)
  have e1 : ∀ g : PlaneField, chg γ hWin (localCoord (af a 0 ∘ F)) g = chg γ hWin (fn a 0 ∘ localCoord F) g := fun g =>
    N21_2Fin.pullAdd_congr_window g he fun z hz => by
      show Q γ * Real.log ‖deriv _ z‖ = Q γ * Real.log ‖deriv _ z‖
      rw [he.deriv hWin.isOpen hz]
  rw [e1]
  refine (chg_comp γ (conf_mul_plane (inv_ne_zero ha)) hc' h).trans ?_
  congr 1; funext z
  show a⁻¹ * (a * localCoord F z + 0) = _
  rw [add_zero, inv_mul_cancel_left₀ ha]

theorem isBlock_mul (H : Sim a 0 f A A') {h : PlaneField} {V : Region} (hV : pole ∉ V) {p : Dec hWin 1} (hp : IsBlock γ h A V p) :
    IsBlock γ (chg γ ⊤ (fun z => a⁻¹ * z) h) A' (af a 0 '' V) p := by
  obtain ⟨F, x, y, ⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := hp
  refine ⟨af a 0 ∘ F, af a 0 x, af a 0 y, ⟨extended_af H.ne h1, congrArg _ h2, congrArg _ h3⟩, ?_, h5, h6, h7, ?_⟩
  · rw [chg_ext H.ne h h1 hV, h4]
  · rw [inBlock_af H, ← h8]
    refine (N60_4Fin.map_comp ?_ ?_).symm
    · rw [h7]; exact h1.2
    · exact (af_cont H.ne).continuousOn

theorem halfImage_mul (c : Contour) (t : ℝ) (e : Side) : halfImage (dilate a c) t e = (fun z => a * z) '' halfImage c t e := by
  cases e
  · show (fun u => a * c.η u) '' Iic t = _ '' (c.η '' Iic t)
    rw [image_image]
  · show (fun u => a * c.η u) '' Ici t = _ '' (c.η '' Ici t)
    rw [image_image]

theorem open_mul (ha : a ≠ 0) (S : Set ℂ) : onSphere (win ((fun z => a * z) '' S)) = af a 0 '' onSphere (win S) := by
  show pt '' interior ((fun z => a * z) '' S) = af a 0 '' (pt '' interior S)
  rw [show interior ((fun z => a * z) '' S) = (fun z => a * z) '' interior S from ((Homeomorph.mulLeft₀ a ha).image_interior S).symm, image_image, image_image]
  refine image_congr fun z _ => ?_
  show pt (a * z) = pt (a * z + 0)
  rw [add_zero]

theorem comp_af (ha : a ≠ 0) {b : ℂ} {W U : Set Sph} (h : IsComp W U) : IsComp (af a b '' W) (af a b '' U) :=
  N30_1ExteriorNormalization.isComp_image_equiv (e := (ah a b ha).toEquiv) h (ah a b ha).continuous.continuousOn (ah a b ha).symm.continuous.continuousOn

/-- **The half in the chart multiplied by `a`.** -/
theorem isHalf_mul {h : PlaneField} {c : Contour} (ha : a ≠ 0) {t : ℝ} {e : Side}
    (H : Sim a 0 f (outward c t e) (outward (dilate a c) t e)) {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h c t e r) :
    IsHalf γ (chg γ ⊤ (fun z => a⁻¹ * z) h) (dilate a c) t e (relab f r) := by
  obtain ⟨V, h1, h2⟩ := hr
  have hW : onSphere (win (halfImage (dilate a c) t e)) = af a 0 '' onSphere (win (halfImage c t e)) := by rw [halfImage_mul, open_mul ha]
  refine ⟨fun n => af a 0 '' V n, fun n l p hn => ?_, fun U hU => ?_⟩
  · obtain ⟨l₀, h3, rfl⟩ := relab_some hn
    obtain ⟨h4, h5, h6⟩ := h1 n l₀ p h3
    have hp : pole ∉ V n := by
      obtain ⟨z, -, hz⟩ := h4
      intro hmem
      rw [hz] at hmem
      obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
      exact OnePoint.coe_ne_infty w hw
    exact ⟨by rw [hW]; exact comp_af ha h4, by rw [firstIn_af H, h5], isBlock_mul H hp h6⟩
  · have hb : ∀ X : Set Sph, af a⁻¹ (ib a 0) '' (af a 0 '' X) = X := fun X => by rw [← image_comp, inv_af ha, image_id]
    have hU' := comp_af (inv_ne_zero ha) (b := ib a 0) (hW ▸ hU)
    rw [hb] at hU'
    obtain ⟨n, ⟨h3, h4⟩, h5⟩ := h2 _ hU'
    have hx : af a 0 '' (af a⁻¹ (ib a 0) '' U) = U := by rw [← image_comp, af_inv ha, image_id]
    refine ⟨n, ⟨by rw [relab_isSome]; exact h3, (congrArg _ h4).trans hx⟩, fun k ⟨h6, h7⟩ => h5 k ⟨by rwa [relab_isSome] at h6, ?_⟩⟩
    rw [← h7]; exact (hb _).symm

end MoT.Full
