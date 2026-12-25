import MoT.Num.N24_9Records
import MoT.Num.N24_9Measurable
import MoT.Num.N24_9Joining

/-!
# 24.9: a local interval test

`paper/proof.tex`, lines 12439 to 12562 (label `l:captest`). The proof is not the one of the text: it uses the comparison of the arms from the proof of 24.8, but no conditional laws and no approximation of
the seeds; 24.7 is not used.

The image between two seeds is the closure of the seeds of a dense list which are visited between them, and whether a seed is visited between them is read off the turns of the arms of the two seeds. If the image is in `V`, then for each
colour the two arms stay in `V` or have a common tail from before their exits from `V` on, so by 24.8 any two samples with the same restriction, of the same disk or of two disks, have the same image; a closed
set which is constant on the fibres of the restriction is a measurable function of it.

The sentence on the joining arcs: they are in the image itself, for every disk and every pair of seeds (`arcs_ae` in `N24_9Joining`).

Here: `hits`, the events "the record meets `U`" in terms of the times of the visits; `one_host`, the rule for one disk; `record_text`, the record with the condition on the arcs; and the theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num

namespace N24_9

open N24_8

attribute [local instance] LQGMetric.standardBorelSpace_distOn

variable {K : ℝ} {V V' : Set ℂ} {ζ z : ℕ → ℂ} {E : DiskHost} {c : ℂ} {r : ℝ}

/-- The event "the record meets `U`" for the cap with centre `c` and radius `r`, read off the times of the visits: all seeds between the two are in a smaller disk, and one of them is in `U`. -/
def Hit (K : ℝ) (E : DiskHost) (ζ : ℕ → ℂ) (c : ℂ) (r : ℝ) (i j : ℕ) (U : Set ℂ) : Set HField :=
  {g | (∃ q : ℚ, (q : ℝ) < r ∧ ∀ l, Btw K (fun j => E.back (ζ j)) g i j l → ζ l ∈ Metric.closedBall c q) ∧ ∃ l, Btw K (fun j => E.back (ζ j)) g i j l ∧ ζ l ∈ U}

/-- This event is measurable. -/
theorem hit_meas (hK : 4 < K) (i j : ℕ) (U : Set ℂ) : MeasurableSet (Hit K E ζ c r i j U) := by
  have hm : ∀ l, Measurable fun g => tm K (E.back (ζ l)) g := fun l => (N2_9.measurable_firstTime isClosed_singleton).comp (n36_2 K hK).1.1.1
  have hb : ∀ l, MeasurableSet {g | Btw K (fun j => E.back (ζ j)) g i j l} := fun l =>
    (measurableSet_lt ((hm i).min (hm j)) (hm l)).inter (measurableSet_lt (hm l) ((hm i).max (hm j)))
  have e : Hit K E ζ c r i j U = (⋃ q : ℚ, {_g | (q : ℝ) < r} ∩ ⋂ l, ({g | Btw K (fun j => E.back (ζ j)) g i j l}ᶜ ∪ {_g | ζ l ∈ Metric.closedBall c (q : ℝ)})) ∩
      ⋃ l, ({g | Btw K (fun j => E.back (ζ j)) g i j l} ∩ {_g | ζ l ∈ U}) := by
    ext g; simp only [Hit, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_iInter, mem_union, mem_compl_iff, imp_iff_not_or]
  rw [e]
  exact (MeasurableSet.iUnion fun q => (MeasurableSet.const _).inter (MeasurableSet.iInter fun l => (hb l).compl.union (MeasurableSet.const _))).inter
    (MeasurableSet.iUnion fun l => (hb l).inter (MeasurableSet.const _))

/-- **The image is the closure of the seeds visited between the two seeds.** -/
theorem image_cl (hE : E.Valid) (hζ : denseList dWin ζ) {g : HField} (W : Smp K (fun j => E.back (ζ j)) g) {i j : ℕ} (hij : i ≠ j) :
    E.image K (ζ i) (ζ j) g = closure (ζ '' {l | Btw K (fun j => E.back (ζ j)) g i j l}) := by
  have v := viewB hE
  have hd : ∀ j, ζ j ∈ points dWin := fun j => hζ.1 (mem_range_self j)
  have h1 := (image_pt hE hζ W i j).trans (W.img_eq v.ext.2 hij)
  have h2 : (fun l => E.f (pt (E.back (ζ l)))) '' {l | Btw K (fun j => E.back (ζ j)) g i j l} = pt '' (ζ '' {l | Btw K (fun j => E.back (ζ j)) g i j l}) := by
    rw [image_image]; exact image_congr fun l _ => v.up (hd l)
  have h3 : E.image K (ζ i) (ζ j) g = pt ⁻¹' closure (pt '' (ζ '' {l | Btw K (fun j => E.back (ζ j)) g i j l})) := by
    rw [← h2]
    exact (preimage_image_eq _ OnePoint.coe_injective).symm.trans (congrArg (fun S : Set Sph => pt ⁻¹' S) h1)
  exact h3.trans (OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image _).symm

/-- The image is compact and in the closed disk. -/
theorem image_compact (hE : E.Valid) (hζ : denseList dWin ζ) {g : HField} (W : Smp K (fun j => E.back (ζ j)) g) {i j : ℕ} (hij : i ≠ j) :
    IsCompact (E.image K (ζ i) (ζ j) g) ∧ E.image K (ζ i) (ζ j) g ⊆ Metric.closedBall 0 1 := by
  have h : E.image K (ζ i) (ζ j) g ⊆ Metric.closedBall 0 1 := by
    rw [image_cl hE hζ W hij]
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rintro _ ⟨l, -, rfl⟩
    have := hζ.1 (mem_range_self l); rw [dpts] at this; exact Metric.ball_subset_closedBall this
  refine ⟨(isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset ?_ h, h⟩
  rw [image_cl hE hζ W hij]; exact isClosed_closure

/-- **The events of the record** are the events `Hit`. -/
theorem hits (hE : E.Valid) (hζ : denseList dWin ζ) {g : HField} (W : Smp K (fun j => E.back (ζ j)) g) {i j : ℕ} (hij : i ≠ j) (hr : 0 < r)
    (hV : V = Metric.ball c r ∩ Metric.closedBall 0 1) {U : Set ℂ} (hU : IsOpen U) : (E.record K V (ζ i) (ζ j) g ∩ U).Nonempty ↔ g ∈ Hit K E ζ c r i j U := by
  obtain ⟨hc, hs⟩ := image_compact hE hζ W hij
  have e := image_cl hE hζ W hij
  have h1 : E.image K (ζ i) (ζ j) g ⊆ V ↔ ∃ q : ℚ, (q : ℝ) < r ∧ ∀ l, Btw K (fun j => E.back (ζ j)) g i j l → ζ l ∈ Metric.closedBall c q := by
    constructor
    · intro h
      obtain ⟨q', hq', h2⟩ : ∃ q' < r, E.image K (ζ i) (ζ j) g ⊆ Metric.closedBall c q' := by
        rcases (E.image K (ζ i) (ζ j) g).eq_empty_or_nonempty with h0 | h0
        · exact ⟨0, hr, h0 ▸ empty_subset _⟩
        · obtain ⟨x, hx, hmax⟩ := hc.exists_isMaxOn h0 (f := fun y => dist y c) (by fun_prop)
          exact ⟨dist x c, (hV ▸ h hx).1, fun y hy => hmax hy⟩
      obtain ⟨q, a, b⟩ := exists_rat_btwn hq'
      exact ⟨q, b, fun l hl => Metric.closedBall_subset_closedBall a.le (h2 (e ▸ subset_closure ⟨l, hl, rfl⟩))⟩
    · rintro ⟨q, hq, h⟩
      rw [hV]
      refine subset_inter (Subset.trans ?_ (Metric.closedBall_subset_ball hq)) hs
      rw [e]; refine closure_minimal ?_ Metric.isClosed_closedBall
      rintro _ ⟨l, hl, rfl⟩; exact h l hl
  have h2 : (E.image K (ζ i) (ζ j) g ∩ U).Nonempty ↔ ∃ l, Btw K (fun j => E.back (ζ j)) g i j l ∧ ζ l ∈ U := by
    rw [e, closure_inter_open_nonempty_iff hU]
    exact ⟨fun ⟨_, ⟨l, hl, rfl⟩, h⟩ => ⟨l, hl, h⟩, fun ⟨l, hl, h⟩ => ⟨_, ⟨l, hl, rfl⟩, h⟩⟩
  show _ ↔ _ ∧ _
  rw [← h1, ← h2]
  unfold DiskHost.record
  by_cases h : E.image K (ζ i) (ζ j) g ⊆ V
  · rw [ite_eq_left h]; exact ⟨fun a => ⟨h, a⟩, fun a => a.2⟩
  · rw [ite_eq_right h, empty_inter]; exact ⟨fun a => (not_nonempty_empty a).elim, fun a => (h a.1).elim⟩

/-- The record is closed. -/
theorem record_closed (hE : E.Valid) (hζ : denseList dWin ζ) {g : HField} (W : Smp K (fun j => E.back (ζ j)) g) {i j : ℕ} (hij : i ≠ j) :
    IsClosed (E.record K V (ζ i) (ζ j) g) := by
  unfold DiskHost.record
  split_ifs
  · exact (image_compact hE hζ W hij).1.isClosed
  · exact isClosed_empty

/-- A host has the same bank as itself. -/
theorem bank_self (hE : EndsOff E V') : SameBank E E V' := fun w hw => by
  have v := viewB hE.1
  refine ⟨?_, by simpa using tendsto_const_nhds⟩
  obtain ⟨q, hq, e⟩ : ∃ q ∈ closure half, E.f q = pt w := by
    have h1 : IsClosed (E.f '' closure half) := (half_compact.image_of_continuousOn v.ext.2).isClosed
    have h2 : closure (onSphere dWin) ⊆ E.f '' closure half := closure_minimal (by rw [← v.ext.1.2.2.1.image_eq]; exact image_mono subset_closure) h1
    refine h2 (image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, ?_, rfl⟩)
    rw [dpts, closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall hw.2
  rcases N7_3Fin.closed_cases hq with h3 | h3 | ⟨y, h3⟩
  · obtain ⟨p, hp, e1⟩ := v.ext.1.2.2.1.mapsTo h3
    rw [e] at e1
    rw [show p = w from OnePoint.coe_injective e1, dpts] at hp
    have h4 := mem_ball_zero_iff.1 hp
    rw [mem_sphere_zero_iff_norm.1 hw.2] at h4; exact (lt_irrefl _ h4).elim
  · rw [h3, hE.1.chart.1.2.2] at e
    exact (hE.2.2 (subset_closure ((OnePoint.coe_injective e : E.b = w) ▸ hw.1))).elim
  · have hy : y ≠ 0 := by
      rintro rfl
      rw [h3, ← pt_zero_eq, hE.1.chart.1.2.1] at e
      exact hE.2.1 (subset_closure ((OnePoint.coe_injective e : E.a = w) ▸ hw.1))
    rcases hy.lt_or_gt with h | h
    · exact ⟨.left, ⟨q, ⟨y, by show 0 < Side.left.sign * y; simp only [Side.sign]; linarith, h3.symm⟩, e⟩, ⟨q, ⟨y, by show 0 < Side.left.sign * y; simp only [Side.sign]; linarith, h3.symm⟩, e⟩⟩
    · exact ⟨.right, ⟨q, ⟨y, by show 0 < Side.right.sign * y; simp only [Side.sign]; linarith, h3.symm⟩, e⟩, ⟨q, ⟨y, by show 0 < Side.right.sign * y; simp only [Side.sign]; linarith, h3.symm⟩, e⟩⟩

/-- **One host**: the records are measurable from the restriction. -/
theorem one_host (hK : K ∈ Ioo (4 : ℝ) 8) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V') (hz : ∀ i, z i ∈ V ∩ Metric.ball 0 1) (hE : EndsOff E V') :
    ∃ T, ReadsRecords K V V' E z T := by
  have hP : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K .bare
  obtain ⟨ζ, hζ, hi, hζz⟩ := exists_list fun i => (hz i).2
  choose a ha using hζz
  obtain ⟨S₁, S₂, m1, m2, H⟩ := records_same hK hV hV' hVV hE hE (bank_self hE) ⟨z 0, hz 0⟩ hζ hi (Measure.AbsolutelyContinuous.refl (E.restrLaw K V')) (Measure.AbsolutelyContinuous.refl _)
  have mF := restr_meas (K := K) hE.1 hV'
  obtain ⟨C, hC, -⟩ := N59_1Fin.exists_loaded (N47_2Fin.dual_flowing hK.1).1
  have W := whole_ae hC hK hE.1 hζ hi
  obtain ⟨c, r, hr, eV⟩ := hV
  have H' := ae_of_ae_map mF.aemeasurable H
  have one : ∀ i j, ∃ T : Fld (win V') → Set ℂ, (∀ U, IsOpen U → MeasurableSet {x | (T x ∩ U).Nonempty}) ∧
      ∀ᵐ g ∂Word.bare.field K, z i ≠ z j → E.record K V (z i) (z j) g = T (E.restr K V' g) := fun i j => by
    by_cases hij : z i = z j
    · exact ⟨fun _ => ∅, fun U _ => by simp, ae_of_all _ fun g h => (h hij).elim⟩
    have hab : a i ≠ a j := fun h => hij (by rw [← ha i, ← ha j, h])
    obtain ⟨T, t1, t2⟩ := read mF (r := fun g => E.record K V (ζ (a i)) (ζ (a j)) g) (((m1.and m2).and W).and H') (M := Hit K E ζ c r (a i) (a j)) (fun U _ => hit_meas hK.1 _ _ U)
      (fun g hg U hU => hits hE.1 hζ hg.1.2.smp hab hr eV hU) (fun g hg => record_closed hE.1 hζ hg.1.2.smp hab)
      fun g hg g' hg' e => hg.2 g hg.1.1.1 g' hg'.1.1.2 rfl e.symm _ _ hab (by rw [ha]; exact (hz i).1) (by rw [ha]; exact (hz j).1)
    exact ⟨T, t1, t2.mono fun g h _ => by rw [← ha i, ← ha j]; exact h⟩
  choose T t1 t2 using one
  exact ⟨T, t1, ae_all_iff.2 fun i => ae_all_iff.2 fun j => t2 i j⟩

/-- **The record of the text**, with the condition on the arcs, is almost surely the record `DiskHost.record`. -/
theorem record_text (hK : K ∈ Ioo (4 : ℝ) 8) (hE : E.Valid) (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1) :
    ∀ᵐ g ∂Word.bare.field K, ∀ i j, E.record K V (z i) (z j) g =
      if E.image K (z i) (z j) g ⊆ V ∧ ∀ s : Side, joinArc E K s (z i) (z j) g ⊆ pt '' V then E.image K (z i) (z j) g else ∅ := by
  filter_upwards [arcs_ae hK hE hz] with g hg i j
  unfold DiskHost.record
  exact if_congr ⟨fun h => ⟨h, fun s => (hg i j s).trans (image_mono h)⟩, fun h => h.1⟩ rfl rfl

end N24_9

open N24_8 N24_9

/-- **24.9.** `K = 16/γ² ∈ (4, 8)`; caps, disks with two ends and seeds as in 24.8. The record of two seeds is the closed image of the filling between their visits if this image is in `V`, and the cemetery
symbol otherwise. (1) For each choice of the ends the records of all pairs of distinct seeds are measurable from the field on `V' ∩ 𝔻`, up to null sets. (2) For two disks with the same bank on `V'` the rules
agree at almost every restriction, for every law absolutely continuous with respect to both restriction laws, jointly for all pairs. (3) "The arc condition is automatic if `I ⊂ V`": almost surely, for all
pairs of distinct seeds, if the closed image `I` is in `V`, then the two joining arcs (`joinArc`, one for each colour), with the pieces of the matching walls between them, are in `V`. The text asks this of the
arcs for the record; by (3) the record without this condition, `DiskHost.record`, is almost surely the record of the text (`N24_9.record_text`). -/
theorem n24_9 (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (V V' : Set ℂ) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V') (z : ℕ → ℂ)
    (hz : ∀ i, z i ∈ V ∩ Metric.ball 0 1) :
    (∀ E : DiskHost, EndsOff E V' → ∃ T, ReadsRecords K V V' E z T) ∧
    (∀ E₁ E₂ : DiskHost, EndsOff E₁ V' → EndsOff E₂ V' → SameBank E₁ E₂ V' → ∀ T₁ T₂, ReadsRecords K V V' E₁ z T₁ → ReadsRecords K V V' E₂ z T₂ →
      ∀ ν : Measure (Fld (win V')), ν ≪ E₁.restrLaw K V' → ν ≪ E₂.restrLaw K V' → ∀ᵐ x ∂ν, ∀ i j, z i ≠ z j → T₁ i j x = T₂ i j x) ∧
    ∀ E : DiskHost, EndsOff E V' → ∀ᵐ g ∂Word.bare.field K, ∀ i j, z i ≠ z j → E.image K (z i) (z j) g ⊆ V → ∀ s : Side, joinArc E K s (z i) (z j) g ⊆ pt '' V := by
  refine ⟨fun E hE => one_host hK hV hV' hVV hz hE, fun E₁ E₂ h₁ h₂ hE T₁ T₂ R₁ R₂ ν hν₁ hν₂ => ?_, fun E hE => ?_⟩
  swap
  · filter_upwards [arcs_ae hK hE.1 fun i => (hz i).2] with g hg i j _ h s
    exact (hg i j s).trans (image_mono h)
  have hP : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K .bare
  obtain ⟨ζ, hζ, hi, hζz⟩ := exists_list fun i => (hz i).2
  choose a ha using hζz
  obtain ⟨S₁, S₂, m1, m2, H⟩ := records_same hK hV hV' hVV h₁ h₂ hE ⟨z 0, hz 0⟩ hζ hi hν₁ hν₂
  filter_upwards [H, hν₁.ae_le (pick (restr_meas h₁.1 hV') (m1.and R₁.2)), hν₂.ae_le (pick (restr_meas h₂.1 hV') (m2.and R₂.2))] with x hx ⟨g₁, b₁, e₁⟩ ⟨g₂, b₂, e₂⟩ i j hij
  have hab : a i ≠ a j := fun h => hij (by rw [← ha i, ← ha j, h])
  have h := hx g₁ b₁.1 g₂ b₂.1 e₁ e₂ _ _ hab (by rw [ha]; exact (hz i).1) (by rw [ha]; exact (hz j).1)
  rw [ha, ha, b₁.2 i j hij, b₂.2 i j hij, e₁, e₂] at h
  exact h

end MoT.Num
