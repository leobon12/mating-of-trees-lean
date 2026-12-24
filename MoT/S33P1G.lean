import MoT.S33P1F

/-!
# 33.P1, part G: 24.5 for one perimeter, in coordinates

`rooted_open`: the banks, the disk with two marks and the rooted disk of a sample from `diskAt γ 2 l`, by the rooted disk and a uniform coordinate
`d ∈ (0,l)` of the opening mark. `tri_swap`: the change of variables `(a,d) ↦ (a+d,d)`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P1

open MoT.Anc MoT.S03A2 MoT.S03A1B For MoT.Sk33

variable {γ l d : ℝ} {h : HField} {e : Side}

theorem Nice.mem_fin (H : Nice γ h) (hl : rootLen γ h univ = ENNReal.ofReal l) : h ∈ Fin γ l := by
  have h1 := (edge_loc le_rfl (flat_half open_zero) (subset_univ _) H.ev).1
  rw [Lib.N21_2.restrictField_self] at h1
  exact ⟨h1, by rw [← H.whole, hl]⟩

theorem mk_at0 (h : HField) (c : ℝ) : RDisk.mk γ (at0 γ h c) = RDisk.mk γ h :=
  (Quot.sound ⟨1, c, one_pos, rfl⟩ : Quot.mk (SameRooted γ) h = Quot.mk _ (at0 γ h c)).symm

theorem mk_dil (h : HField) {a : ℝ} (ha : 0 < a) : RDisk.mk γ (chg γ hWin (affChart a 0) h) = RDisk.mk γ h :=
  (Quot.sound ⟨a, 0, ha, rfl⟩ : Quot.mk (SameRooted γ) h = Quot.mk _ (chg γ hWin (affChart a 0) h)).symm

theorem bank_dil (hγ : γ ∈ Ioo 0 2) (H : h ∈ Fin γ l) {a : ℝ} (ha : 0 < a) (s : Side) :
    bankTotal γ (chg γ hWin (affChart a 0) h) s = bankTotal γ h s := by
  rw [bankTotal_eq, bankTotal_eq, (event_dil hγ H.1 ha).2, Measure.map_apply (by fun_prop) (measurable_ray s)]
  congr 1
  ext x
  simp only [Side.ray, mem_preimage, mem_ofPred_eq, ← mul_div_assoc]
  exact div_pos_iff_of_pos_right ha

theorem measurable_bankTotal (γ : ℝ) (s : Side) : Measurable fun h => bankTotal γ h s := by
  simp only [bankTotal_eq]
  exact (Measure.measurable_coe (measurable_ray s)).comp (measurable_qLen γ)

/-- The record of a bead of side `e` as in the statement of 33.P1. -/
def recB (γ : ℝ) (e : Side) (g : HField) : ℝ × ℝ × Bead γ × RDisk γ := (bankA γ e g, bankD γ e g, Bead.of γ g, RDisk.mk γ g)

theorem measurable_recB (γ : ℝ) (e : Side) : Measurable (recB γ e) :=
  (measurable_bankTotal γ e.opp).ennreal_toReal.prodMk ((measurable_bankTotal γ e).ennreal_toReal.prodMk
    ((Bead.measurable_of γ).prodMk (RDisk.measurable_mk γ)))

/-- The record of the rooted disk `h` of perimeter `l` with opening mark at `d`. -/
def recO (γ : ℝ) (e : Side) (q : (ℝ × ℝ) × HField) : ℝ × ℝ × Bead γ × RDisk γ :=
  (q.1.1 - q.1.2, q.1.2, Bead.of γ (at0 γ q.2 (openPosM γ e (q.2, q.1.2))), RDisk.mk γ q.2)

theorem measurable_recO (γ : ℝ) (e : Side) : Measurable (recO γ e) :=
  (measurable_fst.fst.sub measurable_fst.snd).prodMk (measurable_fst.snd.prodMk
    (((Bead.measurable_of γ).comp ((measurable_at0 γ).comp (measurable_snd.prodMk
      ((measurable_openPosM γ e).comp (measurable_snd.prodMk measurable_fst.snd))))).prodMk ((RDisk.measurable_mk γ).comp measurable_snd)))

/-- At the point with coordinate `d` the two records agree. -/
theorem recB_open (hγ : γ ∈ Ioo 0 2) (H : Nice γ h) (hl : rootLen γ h univ = ENNReal.ofReal l) (hd : d ∈ Ioo 0 l) :
    recB γ e (at0 γ h (openPos γ e h d)) = recO γ e ((l, d), h) := by
  obtain ⟨h1, h2⟩ := banks_open (e := e) hγ H hl hd
  unfold recB recO
  rw [h1, h2, openPosM_eq hl hd, mk_at0]

/-- **24.5 in coordinates**, for one perimeter. -/
theorem rooted_open (hγ : Zip.Range γ) (hl : 0 < l) (hR : Reg γ l) (e : Side) {f : ℝ × ℝ × Bead γ × RDisk γ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ g, f (recB γ e g) ∂diskAt γ 2 l = (ENNReal.ofReal l)⁻¹ * ∫⁻ d in Ioo 0 l, ∫⁻ h, f (recO γ e ((l, d), h)) ∂diskAt γ 2 l := by
  have hγ' := range_mem hγ
  have := hR.prob
  set G : HField → ℝ≥0∞ := (Fin γ l).indicator fun g => f (recB γ e g) with hG
  have mG : Measurable G := (hf.comp (measurable_recB γ e)).indicator measurable_fin
  have iG : ∀ h, ∀ a : ℝ, 0 < a → G (chg γ hWin (affChart a 0) h) = G h := fun h a ha => by
    by_cases H : h ∈ Fin γ l
    · rw [hG, indicator_of_mem H, indicator_of_mem ((fin_dil hγ' h ha).2 H)]
      simp only [recB, bankA, bankD, bank_dil hγ' H ha, bead_dil h ha, mk_dil h ha]
    · rw [hG, indicator_of_notMem H, indicator_of_notMem fun h' => H ((fin_dil hγ' h ha).1 h')]
  have h1 : ∫⁻ g, f (recB γ e g) ∂diskAt γ 2 l = ∫⁻ g, G g ∂diskAt γ 2 l := by
    refine lintegral_congr_ae ?_
    filter_upwards [hR.good] with g hg
    rw [hG, indicator_of_mem hg.2.1]
  have h2 : ∫⁻ h, (ENNReal.ofReal l)⁻¹ * ∫⁻ c, G (at0 γ h c) ∂qLen γ h ∂diskAt γ 2 l =
      ∫⁻ h, (ENNReal.ofReal l)⁻¹ * (∫⁻ d in Ioo 0 l, f (recO γ e ((l, d), h))) ∂diskAt γ 2 l := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_nice hγ hl hR] with h hh
    rw [lintegral_open hh.1 hh.2 e (F := fun c => G (at0 γ h c)) (mG.comp ((measurable_at0 γ).comp measurable_prodMk_left))]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun d hd => ?_
    have h3 : at0 γ h (openPos γ e h d) ∈ Fin γ l := by
      refine (hh.1.aff hγ' _ one_pos).mem_fin ?_
      rw [(root_aff hγ' hh.1.ev _ one_pos).2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, hh.2]
    show G (at0 γ h (openPos γ e h d)) = _
    rw [hG, indicator_of_mem h3, recB_open hγ' hh.1 hh.2 hd]
  have mO : Measurable fun q : HField × ℝ => f (recO γ e ((l, q.2), q.1)) :=
    hf.comp ((measurable_recO γ e).comp ((measurable_const.prodMk measurable_snd).prodMk measurable_fst))
  rw [h1, rooted hγ hl hR mG iG, h2, lintegral_const_mul _ (Measurable.lintegral_prod_right' mO)]
  congr 1
  exact lintegral_lintegral_swap mO.aemeasurable

/-- The change of variables `(a,d) ↦ (a+d,d)`. -/
theorem tri_swap {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ l in Ioi (0 : ℝ), ∫⁻ d in Ioo 0 l, F (l, d) = ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), F (a + d, d) := by
  have hT : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} :=
    (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd measurable_fst)
  set K : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator F with hK
  have mK : Measurable K := hF.indicator hT
  have h1 : ∫⁻ l in Ioi (0 : ℝ), ∫⁻ d in Ioo 0 l, F (l, d) = ∫⁻ l, ∫⁻ d, K (l, d) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun l => ?_
    by_cases hl : 0 < l
    · rw [indicator_of_mem (show l ∈ Ioi (0 : ℝ) from hl), ← lintegral_indicator measurableSet_Ioo]
      rfl
    · rw [indicator_of_notMem (show l ∉ Ioi (0 : ℝ) from hl)]
      refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun d => ?_)).symm
      show K (l, d) = 0
      rw [hK]
      exact indicator_of_notMem (fun h => hl (h.1.trans h.2)) F
  have h2 : ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), F (a + d, d) = ∫⁻ a, ∫⁻ d, K (a + d, d) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun a => ?_
    by_cases ha : 0 < a
    · rw [indicator_of_mem (show a ∈ Ioi (0 : ℝ) from ha), ← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun d => ?_
      by_cases hd : 0 < d
      · rw [indicator_of_mem (show d ∈ Ioi (0 : ℝ) from hd), hK,
          indicator_of_mem (show (a + d, d) ∈ {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} from ⟨hd, by show d < a + d; linarith⟩)]
      · rw [indicator_of_notMem (show d ∉ Ioi (0 : ℝ) from hd), hK, indicator_of_notMem fun h => hd h.1]
    · rw [indicator_of_notMem (show a ∉ Ioi (0 : ℝ) from ha)]
      refine (lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun d => ?_)).symm
      show K (a + d, d) = 0
      rw [hK]
      refine indicator_of_notMem (fun h => ha ?_) F
      have : d < a + d := h.2
      linarith
  have mK' : Measurable fun q : ℝ × ℝ => K (q.1 + q.2, q.2) := mK.comp ((measurable_fst.add measurable_snd).prodMk measurable_snd)
  rw [h1, h2, lintegral_lintegral_swap (f := fun l d => K (l, d)) mK.aemeasurable,
    lintegral_lintegral_swap (f := fun a d => K (a + d, d)) mK'.aemeasurable]
  exact lintegral_congr fun d => (lintegral_add_right_eq_self (fun l => K (l, d)) d).symm

end MoT.S33P1
