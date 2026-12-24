import MoT.S31B2BB
import MoT.S31B2BC
import MoT.S33J1K
import MoT.S33P4FDef

/-!
# Piece 31.B2b, part D: what holds on almost every sample

`Data`: the records of one side of a sample with all that is used of them. `ae_data`: almost every sample has them.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B2B

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk33 MoT.Sk31
open MoT.Pf.S27_F1 (Phi)

variable {γ : ℝ}

/-- The path of a forest is the compensated sum of its jumps. -/
theorem forest_reg (hγ : Range γ) (e : Side) : ∀ᵐ F ∂forestLaw γ e, Fin (proj (encList F)) ∧ (∀ t, Conv (pIdx γ) (proj (encList F)) t) ∧
    ∀ t, F.path t = Phi 1 (pIdx γ) (proj (encList F)) t := by
  have hp : 1 < pIdx γ ∧ pIdx γ < 2 := index_range hγ
  have hX : Lev.IsPosStable (pIdx γ) 1 (fun t (F : Forest γ e) => F.path t) (forestLaw γ e) := MoT.S27FO.path_isPosStable hγ
  obtain ⟨N, hNm, hN, h⟩ := MoT.Pf.S27_F1.stable_jumps hX hp one_pos
  filter_upwards [h, MoT.Pf.S27_F1.ae_fin hN hNm one_pos hp, MoT.Pf.S27_F1.ae_uniform hN hNm one_pos hp] with F h1 h2 h3
  have e1 : proj (encList F) = N F := by
    rw [h1.2.2.2]; unfold encList Lev.markMeasure; exact proj_sum _
  rw [e1]
  exact ⟨h2.1, fun t => ⟨_, (h3 t).tendsto_at (mem_Iic.2 le_rfl)⟩, fun t => congrFun h1.2.2.1 t⟩

/-- The compensated sums of the list of a side converge at the times `u + q`: the list has the law of the jumps of a forest (33.P3a, 33.P3b). -/
theorem list_reg (hγ : Range γ) (e : Side) (u : ℝ≥0) : ∀ᵐ q ∂(wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e), ∀ r, plainBeads γ r = q.1 →
    proj (sideList γ e r q.2) ∈ Reg (pIdx γ) u := by
  obtain ⟨G, hG, h1⟩ := MoT.S33P3A.side_list hγ e
  have hw := MoT.S33P1.good_ext_aux hγ e
  have hP : IsProbabilityMeasure (wedge γ (γ ^ 2 - 2)) := hw.1
  have hr : IsProbabilityMeasure (rawWedge γ (γ ^ 2 - 2)) := by
    refine ⟨?_⟩
    have := hP.measure_univ
    rwa [wedge, Measure.map_apply (measurable_plainBeads γ) .univ, preimage_univ] at this
  have h2 := h1 _ hw
  have hm : Measurable (Prod.map (plainBeads γ) (id : Forest γ e → Forest γ e)) := (measurable_plainBeads γ).prodMap measurable_id
  have e1 : (wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e) =
      ((rawWedge γ (γ ^ 2 - 2)).prod (forestLaw γ e)).map (Prod.map (plainBeads γ) id) := by
    unfold wedge
    rw [← Measure.map_prod_map _ _ (measurable_plainBeads γ) measurable_id, Measure.map_id]
  have hB : MeasurableSet {N : Measure (ℝ≥0 × ℝ × RDisk γ) | proj N ∈ Reg (pIdx γ) u} := measurable_proj (measurableSet_reg _ _)
  have h3 := (MoT.S33P3B.side_law hγ e).symm.ae_snd (p := fun N => proj N ∈ Reg (pIdx γ) u) hB
    ((forest_reg hγ e).mono fun F hF => ⟨hF.1, fun q => hF.2.1 _⟩)
  have h4 := ae_of_ae_map hm.aemeasurable (e1 ▸ h2)
  have h5 : ∀ᵐ q ∂(wedge γ (γ ^ 2 - 2)).prod (forestLaw γ e), proj (G q) ∈ Reg (pIdx γ) u := by
    rw [e1]
    refine (ae_map_iff hm.aemeasurable (hG hB)).2 ?_
    filter_upwards [h3, h4] with q k3 k4
    have := k4 q.1 rfl
    simp only [Prod.map_snd, id] at this
    rw [← this]; exact k3
  filter_upwards [h2, h5] with q k2 k5 r hr
  rw [k2 r hr]; exact k5

/-! ## The list of the chord -/

/-- The entries of a side with an index. -/
def ent (γ : ℝ) (e : Side) (r : RawChain HField) (F : Forest γ e) : (Lev.jumps F.path) ⊕ {i // (r i).isSome} → ℝ≥0 × ℝ × RDisk γ :=
  Sum.elim (fun v => (Lev.circleTime F.path v 0, Lev.jump F.path v, F.disk v))
    fun i => (Lev.lineTime F.path (gluedEnd γ e r i), perim γ (fieldAt r i), RDisk.mk γ (fieldAt r i))

theorem sideList_eq (e : Side) (r : RawChain HField) (F : Forest γ e) : sideList γ e r F = Measure.sum fun q => Measure.dirac (ent γ e r F q) :=
  S33P4.sum_dirac_add _ _

theorem entry_iff {e : Side} {r : RawChain HField} {F : Forest γ e} {T : ℝ≥0} {q : ℝ × RDisk γ} :
    Entry r F T q ↔ ∃ j, ent γ e r F j = (T, q) := by
  constructor
  · rintro (⟨v, hv, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact ⟨.inl ⟨v, hv⟩, rfl⟩
    · exact ⟨.inr ⟨i, hi⟩, rfl⟩
  · rintro ⟨v | i, h⟩
    · exact .inl ⟨v, v.2, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩
    · exact .inr ⟨i, i.2, (Prod.mk.inj h).1, (Prod.mk.inj h).2⟩

/-- The list read from field and chord is the list of the two records. -/
theorem list_eq {e : Side} {x : HField × Curve} {ch : RawChain HField} {F : Forest γ e}
    (h1 : ∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
      RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b') ∧ perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b'))
    (h2 : ∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U')
    (hM : Matches γ x e ch F) (hS : SideShape γ e ch F) : cutList γ x e = sideList γ e ch F := by
  have hτ : Function.Injective fun q => (ent γ e ch F q).1 := by
    rintro (v | i) (w | j) h
    · exact congrArg Sum.inl (Subtype.ext (hS.circle_inj v v.2 w w.2 h))
    · exact absurd h (hS.disjoint v v.2 j j.2)
    · exact absurd h.symm (hS.disjoint w w.2 i i.2)
    · exact congrArg Sum.inr (Subtype.ext (hS.bead_inj i j i.2 j.2 h))
  have key : ∀ q, ∃ U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b},
      closeNat γ x U.1 = (ent γ e ch F q).1 ∧ Zip.entry γ x U.1 U.2.choose = ent γ e ch F q := by
    rintro (v | i)
    · obtain ⟨U, b, hb, -, ht, hm, hl⟩ := hM.circle v v.2
      have hU : ∃ b, IsBubble (capOf x.2) e U b := ⟨b, hb⟩
      obtain ⟨g1, g2⟩ := h1 U _ b hU.choose_spec hb
      exact ⟨⟨U, hU⟩, ht, Prod.ext ht (Prod.ext (g2.trans hl) (g1.trans hm))⟩
    · obtain ⟨U, b, hb, -, ht, hm, hl, -⟩ := hM.bead i i.2
      have hU : ∃ b, IsBubble (capOf x.2) e U b := ⟨b, hb⟩
      obtain ⟨g1, g2⟩ := h1 U _ b hU.choose_spec hb
      exact ⟨⟨U, hU⟩, ht, Prod.ext ht (Prod.ext (g2.trans hl) (g1.trans hm))⟩
  choose φ hφ hφ' using key
  rw [sideList_eq]
  refine (S33P4.sum_dirac_congr φ ⟨fun q q' h => hτ ?_, fun U => ?_⟩ hφ').symm
  · show (ent γ e ch F q).1 = (ent γ e ch F q').1
    rw [← hφ q, ← hφ q', h]
  obtain ⟨b, hb⟩ := U.2
  have : ∃ q, closeNat γ x U.1 = (ent γ e ch F q).1 := by
    by_cases ho : b.op = ⊥
    · obtain ⟨v, hv, h⟩ := (hM.all U.1 b hb).1 ho; exact ⟨.inl ⟨v, hv⟩, h⟩
    · obtain ⟨i, hi, h⟩ := (hM.all U.1 b hb).2 ho; exact ⟨.inr ⟨i, hi⟩, h⟩
  obtain ⟨q, hq⟩ := this
  obtain ⟨b', hb'⟩ := (φ q).2
  exact ⟨q, Subtype.ext (h2 _ _ b' b hb' hb ((hφ q).trans hq.symm))⟩

/-! ## The records of one side -/

/-- The records of the side `e` of the sample `x`, with an exterior list `r`. -/
structure Data (γ : ℝ) (x : HField × Curve) (e : Side) (u : ℝ≥0) (r : RawChain HField) : Prop where
  S : SideShape γ e r (forestOf γ x e)
  ext : GoodExt γ e r
  mat : Matches γ x e r (forestOf γ x e)
  chart : ∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
    RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b') ∧ openLen γ e x.1 b = openLen γ e x.1 b'
  close : ∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U'
  list : cutList γ x e = sideList γ e r (forestOf γ x e)
  good : Lev.IsGoodPath (forestOf γ x e).path
  fin : Fin (proj (encList (forestOf γ x e)))
  conv : ∀ t, Conv (pIdx γ) (proj (encList (forestOf γ x e))) t
  path : ∀ t, (forestOf γ x e).path t = Phi 1 (pIdx γ) (proj (encList (forestOf γ x e))) t
  reg : proj (sideList γ e r (forestOf γ x e)) ∈ Reg (pIdx γ) u
  disk : ∀ q, MeasurableSet ({(ent γ e r (forestOf γ x e) q).2.2} : Set (RDisk γ))

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem ae_data (hγ : Range γ) (H : Setting γ P h c) (u : ℝ≥0) : ∀ᵐ ω ∂P, ∀ e, ∃ r, Data γ (h ω, c ω) e u r := by
  have hg := S33P4.range_mem hγ
  have hcr := S33P4.crit_nonpos hγ
  obtain ⟨-, k2, -⟩ := MoT.S28C4.n28_C4 γ 0 0 hg hcr hcr
  have a1 : ∀ᵐ ω ∂P, ∀ e, (∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → SideShape γ e r (forestOf γ (h ω, c ω) e) ∧ GoodExt γ e r) ∧
      ∀ r, plainBeads γ r = exterior γ e (one (h ω, c ω)) → proj (sideList γ e r (forestOf γ (h ω, c ω) e)) ∈ Reg (pIdx γ) u :=
    ae_all_iff.2 fun e => (S33P4.side_facts hγ H e).and (HasLawOn.ae (S33J1.side_law hγ H e) (list_reg hγ e u))
  have a2 : ∀ᵐ ω ∂P, ∀ e, Lev.IsGoodPath (forestOf γ (h ω, c ω) e).path ∧ Fin (proj (encList (forestOf γ (h ω, c ω) e))) ∧
      (∀ t, Conv (pIdx γ) (proj (encList (forestOf γ (h ω, c ω) e))) t) ∧
      ∀ t, (forestOf γ (h ω, c ω) e).path t = Phi 1 (pIdx γ) (proj (encList (forestOf γ (h ω, c ω) e))) t := by
    refine ae_all_iff.2 fun e => ?_
    have := (MoT.S33P1.good_ext_aux hγ e).1
    exact HasLawOn.ae (S33J1.side_law hγ H e) (Measure.quasiMeasurePreserving_snd.ae ((MoT.S27F4.ae_isGoodPath (index_range hγ) one_pos (MoT.S27FO.path_isPosStable hγ)).and (forest_reg hγ e)))
  filter_upwards [a1, a2, S33J1.chord_match hγ H, S33J1.ae_nice hγ H, HasLawOn.ae (one_law hγ H) k2] with ω h1 h2 h3 h4 h5 e
  obtain ⟨⟨d, hd⟩, hd'⟩ := h5.2.2 e
  have hr := (hd' d hd).symm
  obtain ⟨g1, g2⟩ := (h1 e).1 d.out hr
  obtain ⟨j1, j2, j3⟩ := h3 e
  have hM := j3 d hd
  refine ⟨d.out, g1, g2, hM, fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.2.2⟩, j2,
    list_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 hM g1, (h2 e).1, (h2 e).2.1, (h2 e).2.2.1, (h2 e).2.2.2,
    (h1 e).2 d.out hr, ?_⟩
  rintro (v | i)
  · obtain ⟨U, b, hb, -, -, hm, hl⟩ := hM.circle v v.2
    have h6 : S34J1.Nice γ (bubbleField γ (h ω) b) := h4.1 e v _ hm (by rw [hl]; exact v.2)
    show MeasurableSet ({(forestOf γ (h ω, c ω) e).disk v} : Set (RDisk γ))
    rw [← hm]
    exact disk_single h6
  · exact disk_single ((h4.2 e d.out hr i i.2).nice hg)

end MoT.S31B2B
