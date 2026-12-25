import MoT.Num.N23_5e_Def
import MoT.Num.N23_5_lenA
import MoT.S31B2AB
import MoT.S11C3O
import MoT.S29N0F
import MoT.S35J3A

/-! # 23.5, step e: the laws on the wedge with an independent chord

* `ae_fine`: almost every pair is fine.
* `exists_section`: the pair is a Borel function of its surface, the class modulo dilations. The chart chosen is the one in which the field
  passes a fixed level first at the radius one.
* `law_shift`: adding a constant to the field of the wedge of weight four keeps the law of the surface with its chord.
* `exists_lift`: so a map of pairs which keeps the law of the surface can be followed by dilations such that it keeps the law of the pair
  itself. After that, every almost sure fact holds at the image as well, also one which is not measurable. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.ChordChaos

variable {γ : ℝ}

theorem wedgeChord_eq (γ : ℝ) : wedgeChord γ = (thickField γ 4).prod (adjLaw (γ ^ 2) 0 0) := by unfold wedgeChord Sk11.cutLaw; norm_num

theorem prob_chord (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) :=
  S12N.prob_adj (S13F.flowing_sq hγ) (by norm_num) (by norm_num)

/-- **A surface with a chord gives back its pair** in the first-hit chart, in a Borel way. -/
theorem exists_section (hγ : γ ∈ Ioo 0 2) :
    ∃ r : DBead γ 1 → HField × Curve, Measurable r ∧ (∀ᵐ x ∂wedgeChord γ, r (Zip.deco γ x) = x) ∧
      ∀ᵐ b ∂(wedgeChord γ).map (Zip.deco γ), Zip.deco γ (r b) = b := by
  have hP := prob_chord hγ
  have h4 : γ ^ 2 / 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
  have := S05M5.std_dec (n := 1)
  obtain ⟨A, a1, a2, a3⟩ := ae_iff_exists_measurableSet_conull (S31B2A.ae_firstHit (γ := γ) (W := 4) hγ h4)
  set S : Set (Dec hWin 1) := Prod.fst ⁻¹' A with hS
  have hSm : MeasurableSet S := measurable_fst a2
  have hT : Measurable fun q : ℝ × Dec hWin 1 => S05M5.act γ q.1 q.2 := S05M5.measurable_act measurable_fst measurable_snd
  have act0 : ∀ p : Dec hWin 1, S05M5.act γ 0 p = p := fun p => by
    unfold S05M5.act; rw [Real.exp_zero, Complex.ofReal_one, mulDec_one]
  have rig : ∀ p ∈ S, ∀ t, S05M5.act γ t p ∈ S → t = 0 := fun p hp t ht => S31B2A.firstHit_rigid (a1 _ hp) (a1 _ ht)
  obtain ⟨hI, r, hr, hr'⟩ := S31B2A.exists_section (mk := DBead.mk γ (n := 1)) (S := S) (fun _ h => h) hT
    (fun x y => ⟨S05M5.mk_eq_act, by rintro ⟨g, rfl⟩; exact (S05M5.mk_act g x).symm⟩) hSm
    (by
      rintro ⟨t, p⟩ ⟨-, hp⟩ ⟨t', p'⟩ ⟨-, hp'⟩ h
      have h3 : S05M5.act γ t p = S05M5.act γ t' p' := h
      have h4 : S05M5.act γ (t + -t') p = p' := by rw [← S05M5.act_act, h3, S05M5.act_act, add_neg_cancel, act0]
      have h5 := rig p hp (t + -t') (h4 ▸ hp')
      rw [h5, act0] at h4
      exact Prod.ext (by show t = t'; linarith) h4)
    (fun x hx y hy h => by
      obtain ⟨t, rfl⟩ := S05M5.mk_eq_act h
      rw [rig x hx t hy, act0])
  have hA : ∀ᵐ x ∂wedgeChord γ, x.1 ∈ A := by rw [wedgeChord_eq]; exact Measure.quasiMeasurePreserving_fst.ae a3
  refine ⟨fun b => ((r b).1, (r b).2 0), (measurable_fst.comp hr).prodMk ((measurable_pi_apply 0).comp (measurable_snd.comp hr)), ?_, ?_⟩
  · filter_upwards [hA] with x hx
    have : r (Zip.deco γ x) = (x.1, fun _ => x.2) := hr' _ hx
    rw [this]
  · have h1 : ∀ᵐ b ∂(wedgeChord γ).map (Zip.deco γ), b ∈ DBead.mk γ (n := 1) '' S :=
      (ae_map_iff (Zip.measurable_deco γ).aemeasurable hI).2 (hA.mono fun x hx => ⟨(x.1, fun _ => x.2), hx, rfl⟩)
    filter_upwards [h1] with b hb
    obtain ⟨p, hp, rfl⟩ := hb
    show DBead.mk γ ((r (DBead.mk γ p)).1, fun _ => (r (DBead.mk γ p)).2 0) = _
    rw [hr' p hp]
    congr 1
    exact Prod.ext rfl (funext fun i => by rw [Subsingleton.elim i 0])

/-- Almost every chord has a capacity time, for every `K > 0`. -/
theorem ae_drives {K : ℝ} (hK : 0 < K) : ∀ᵐ c ∂adjLaw K 0 0, ∃ a, Zip.Drives a c := by
  have hw : Word.bare.legal := Lib.N36_2Fin.bare_legal
  have h1 : ∀ᵐ a ∂stageLaw K .bare, a.generated ∧ Continuous a.W ∧ a.W 0 = 0 := by
    have h1 : ∀ᵐ a ∂(coupled K .bare).map Prod.fst, a ∈ Lib.N4_6Gen.Gen :=
      (ae_map_iff measurable_fst.aemeasurable Lib.N4_6Gen.measurableSet_gen).2 (Lib.N4_6Gen.ae_gen_of_coupled (Lib.N37_3.coupled_spec hK hw.1))
    rw [Lib.N15_6.coupled_fst hK hw.1] at h1
    exact h1.mono fun a ha => ⟨Lib.N4_6Gen.generated_of_mem ha, ha.1.1.1, ha.1.2.1⟩
  have h2 : ∀ᵐ a ∂stageLaw K .bare, ∃ b, Zip.Drives b a.path := by
    filter_upwards [h1, Lib.N61_1.ae_life_top hK hw] with a ⟨a1, a2, a3⟩ a4 using ⟨a, a1, a4, a2, a3, rfl⟩
  rw [Lib.N14_2.zero_pair hK]
  unfold chordal
  have hm := Lib.PathMeasurable.aemeasurable_path hK hw.1
  exact (ae_map_iff hm S29N0.measurableSet_chords).2 h2

/-- Almost every pair is fine. -/
theorem ae_fine (hγ : γ ∈ Ioo 0 2) : ∀ᵐ x ∂wedgeChord γ, Fine γ x := by
  have h22 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hk := S13F.flowing_sq hγ
  have hP := prob_chord hγ
  have hnice : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, S13K.Nice c := by
    filter_upwards [(S12G.chord_geometry hk (by norm_num : (-2 : ℝ) < 0) (by norm_num : (-2 : ℝ) < 0)).1] with c hc
    refine S13K.nice_of_geom hc fun s => ?_
    have h4 : γ ^ 2 ≤ 4 := by nlinarith [hγ.1, hγ.2]
    have : avoid (γ ^ 2) ≤ 0 := by unfold avoid; linarith
    cases s <;> simpa [Side.select] using this
  have h1 : ∀ᵐ p ∂wedgeChord γ, S13K.Nice p.2 ∧ ∃ a, Zip.Drives a p.2 := by
    rw [wedgeChord_eq]; exact Measure.quasiMeasurePreserving_snd.ae (hnice.and (ae_drives hk.1))
  filter_upwards [h1, (S11C3.first_cut_aux hγ h22).rules, Piece.ae_piece_good γ hγ] with p a b c using ⟨a.1, a.2, b, c⟩

section shift
open Anc S04L4 S11ZA2

/-- The wedge of weight `4` plus a constant, in its unit chart. -/
theorem unit_shift (hγ : γ ∈ Ioo 0 2) (b : ℝ) :
    (thickField γ 4).map (fun h => unitChart γ (.len .left) (shift h b)) = unitWedge γ 4 (.len .left) := by
  set d := wedgeDrift γ 4 with hd'
  have hd : 0 ≤ d := div_nonneg (by nlinarith [hγ.1, hγ.2]) hγ.1.le
  have e4 : wt γ d = 4 := by rw [hd']; unfold wt wedgeDrift; have := hγ.1.ne'; field_simp; ring
  have hF := measurable_fieldOf (U := hWin) γ
  have hU := measurable_unit γ .left
  have hUb : Measurable fun h : HField => unitChart γ (.len .left) (shift h b) := hU.comp (measurable_shift b)
  have hs : MeasurePreserving (fun q : C(ℝ, ℝ) × HField => (rec (-b) q.1, dil hWin (tau (-b) q.1) q.2)) (muF d) (muF d) :=
    mp_skew .strip (mp_rec two_pos hd (-b)) (measurable_tau (-b))
  unfold unitWedge
  rw [← e4, thick_eq hγ, Measure.map_map hUb hF, Measure.map_map hU hF]
  conv_rhs => rw [← hs.map_eq, Measure.map_map (hU.comp hF) hs.measurable]
  refine Measure.map_congr ?_
  filter_upwards [ae_goodF hγ hd, Measure.quasiMeasurePreserving_fst.ae (ae_tme_F zero_le_two d)] with q hq ht
  show unitChart γ (.len .left) (shift (fieldOf γ q) b) =
    unitChart γ (.len .left) (fieldOf γ (shR (tau (-b) q.1, -b, q.1), dil hWin (tau (-b) q.1) q.2))
  rw [← fieldOf_chart γ .strip ht, neg_neg]
  exact (unit_dil hγ (hq.shift b) (Real.exp_pos _) .left).symm

/-- The pair in the unit chart of its field is the same surface. -/
theorem deco_unit (γ : ℝ) (x : HField × Curve) : Zip.deco γ (S11C3.toUnit γ x) = Zip.deco γ x := by
  have h0 := S11C3.usc_pos γ x.1
  refine ((DBead.mk_eq_iff γ (x.1, fun _ => x.2) ((S11C3.toUnit γ x).1, fun _ => (S11C3.toUnit γ x).2)).2
    ⟨S11C3.usc γ x.1, h0, Prod.ext ?_ (funext fun _ => ?_)⟩).symm
  · exact S11C3.shift_zero' _
  · show x.2.map (atInfinity (mulChart (((S11C3.usc γ x.1)⁻¹ : ℝ) : ℂ))) = x.2.map (atInfinity (mulChart ((S11C3.usc γ x.1 : ℝ) : ℂ)⁻¹))
    rw [Complex.ofReal_inv]

/-- **A constant added to the field** keeps the law of the surface with its chord. -/
theorem law_shift (hγ : γ ∈ Ioo 0 2) (a : ℝ) : HasLawOn (wedgeChord γ) (fun x => Zip.deco γ (shift x.1 a, x.2)) ((wedgeChord γ).map (Zip.deco γ)) := by
  have hk : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hP := prob_chord hγ
  have key : ∀ b : ℝ, MeasurePreserving (fun x : HField × Curve => S11C3.toUnit γ (shift x.1 b, x.2)) (wedgeChord γ)
      ((unitWedge γ 4 (.len .left)).prod (adjLaw (γ ^ 2) 0 0)) := fun b => by
    rw [wedgeChord_eq]
    have h1 : MeasurePreserving (fun h : HField => unitChart γ (.len .left) (shift h b)) (thickField γ 4) (unitWedge γ 4 (.len .left)) :=
      ⟨(measurable_unit γ .left).comp (measurable_shift b), unit_shift hγ b⟩
    refine h1.skew_product (g := fun (h : HField) (c : Curve) => c.map (dilation (S11C3.usc γ (shift h b))⁻¹)) ?_
      (ae_of_all _ fun h => Lib.N16_1Fin.adj_dil hk (inv_pos.2 (S11C3.usc_pos γ _)))
    have h2 : Measurable fun p : HField × Curve =>
        ((⟨(S11C3.usc γ (shift p.1 b))⁻¹, mem_Ioi.2 (inv_pos.2 (S11C3.usc_pos γ _))⟩ : Ioi (0 : ℝ)), p.2) :=
      (((S11C3.measurable_usc γ).comp ((measurable_shift b).comp measurable_fst)).inv.subtype_mk).prodMk measurable_snd
    exact S11C3.measurable_dil2.comp h2
  have h3 : ∀ b : ℝ, (wedgeChord γ).map (fun x => Zip.deco γ (shift x.1 b, x.2)) =
      ((unitWedge γ 4 (.len .left)).prod (adjLaw (γ ^ 2) 0 0)).map (Zip.deco γ) := fun b => by
    rw [← (key b).map_eq, Measure.map_map (Zip.measurable_deco γ) (key b).measurable]
    exact Measure.map_congr (ae_of_all _ fun x => (deco_unit γ (shift x.1 b, x.2)).symm)
  have hm : Measurable fun x : HField × Curve => Zip.deco γ (shift x.1 a, x.2) :=
    (Zip.measurable_deco γ).comp (((measurable_shift a).comp measurable_fst).prodMk measurable_snd)
  refine ⟨hm.aemeasurable, ?_⟩
  have h0 := h3 0
  simp only [S11C3.shift_zero'] at h0
  rw [h3 a, ← h0]

end shift

/-- A map which keeps the law of the surface keeps, in the first-hit chart, the law of the pair. -/
theorem exists_lift (hγ : γ ∈ Ioo 0 2) {F : HField × Curve → HField × Curve}
    (hF : HasLawOn (wedgeChord γ) (fun x => Zip.deco γ (F x)) ((wedgeChord γ).map (Zip.deco γ))) :
    ∃ θ : HField × Curve → HField × Curve, AEMeasurable θ (wedgeChord γ) ∧ (wedgeChord γ).map θ = wedgeChord γ ∧
      ∀ᵐ x ∂wedgeChord γ, ∃ k : ℝ≥0, 0 < k ∧ θ x = S35J3.dl γ k (F x) := by
  obtain ⟨r, hr, h1, h2⟩ := exists_section hγ
  refine ⟨fun x => r (Zip.deco γ (F x)), hr.comp_aemeasurable hF.1, ?_, ?_⟩
  · have e := AEMeasurable.map_map_of_aemeasurable (g := r) hr.aemeasurable hF.1
    rw [hF.2, Measure.map_map hr (Zip.measurable_deco γ)] at e
    refine e.symm.trans ((Measure.map_congr ?_).trans Measure.map_id)
    exact h1
  · rw [← hF.2] at h2
    exact (ae_of_ae_map hF.1 h2).mono fun x hx => S35J3.exists_dl hx

end MoT.N23.ChordChaos
