import MoT.S26TR7F
import MoT.GENF
import MoT.S26TR12DB
import MoT.S26TR12EB

/-!
# 26.Tr12, part FA: from the area to the rooted disk

`disk_law`: the disk field with perimeter larger than one, as (perimeter, rooted disk), has the law of the statement; `disk_flip`: so has its mirror image.
`rec_disk`: the field in the median chart is read from the centred area.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR12

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For MoT.Pf.S24_N10 MoT.S26TR11
open MoT.S02C9 (Mk)
open MoT.S26TR7 (Full Rcv cen scl)

variable {γ σ : ℝ}

theorem mk_aff (h : HField) {a : ℝ} (t : ℝ) (ha : 0 < a) : RDisk.mk γ (chg γ hWin (chart a t) h) = RDisk.mk γ h :=
  (Quot.sound ⟨a, t, ha, rfl⟩ : Quot.mk (SameRooted γ) h = Quot.mk (SameRooted γ) (chg γ hWin (affChart a t) h)).symm

theorem mk_cen (h : HField) : RDisk.mk γ (cen γ h) = RDisk.mk γ h := mk_aff h _ (S26TR7.scl_pos _)

theorem flip_cen (h : HField) : RDisk.mk γ (Anc.flip (cen γ h)) = RDisk.mk γ (Anc.flip h) := by
  have e : Anc.flip (cen γ h) = chg γ hWin (chart (scl (qArea γ h)) (-medRe (qArea γ h))) (Anc.flip h) :=
    S24N9A.flip_aff (γ := γ) (medRe (qArea γ h)) (S26TR7.scl_pos _) h
  rw [e]; exact mk_aff _ _ (S26TR7.scl_pos _)

theorem per_flip (h : HField) : perimeter γ (Anc.flip h) = perimeter γ h := by
  have h1 : bankTotal γ (Anc.flip h) .right = bankTotal γ h .left := S04C1.bank_flip γ h
  have h2 : bankTotal γ (Anc.flip h) .left = bankTotal γ h .right := by
    have := S04C1.bank_flip γ (Anc.flip h)
    rw [← this]
    congr 1
    exact S13X.flip_flip h
  show (bankTotal γ (Anc.flip h) .left + bankTotal γ (Anc.flip h) .right).toReal = (bankTotal γ h .left + bankTotal γ h .right).toReal
  rw [h1, h2, add_comm]

/-- The mirror image of the disk has the same law. -/
theorem disk_flip : (bigDisk γ).map Anc.flip = bigDisk γ := by
  have hA : MeasurableSet {h | 1 < perimeter γ h} := measurableSet_lt measurable_const (Lim.measurable_perimeter γ)
  have h1 : (diskField γ 2).map Anc.flip = diskField γ 2 := S13X.bead_flip γ _
  have h2 := Lim.map_cond (μ := diskField γ 2) (f := Anc.flip) S13X.measurable_flip.aemeasurable hA
  have e : Anc.flip ⁻¹' {h | 1 < perimeter γ h} = {h | 1 < perimeter γ h} := by ext h; show 1 < perimeter γ (Anc.flip h) ↔ _; rw [per_flip]; rfl
  rw [e, h1] at h2
  exact h2

theorem measurable_resize (γ : ℝ) : Measurable fun q : ℝ × HField => resize γ q.1 q.2 := by
  refine S08I.measurable_shiftBy measurable_snd ?_
  exact measurable_const.mul (Real.measurable_log.comp (measurable_fst.div ((Lim.measurable_perimeter γ).comp measurable_snd)))

/-- **Perimeter and rooted disk.** -/
theorem disk_law (hγ : γ ∈ Ioo 0 2) : (bigDisk γ).map (fun D => (perimeter γ D, RDisk.mk γ D)) =
    (Sk24.sizeLaw (4 / γ ^ 2)).bind fun l => (rootedAt γ l).map fun d => (l, d) := by
  have := GEN.isProb_diskSeed hγ
  have h1 := measurable_resize γ
  have hr : ∀ l, Measurable (resize γ l) := fun l => h1.comp (measurable_prodMk_left (x := l))
  have h2 : Measurable fun q : ℝ × HField => (q.1, RDisk.mk γ (resize γ q.1 q.2)) := measurable_fst.prodMk ((RDisk.measurable_mk γ).comp h1)
  have hg : Measurable fun D : HField => (perimeter γ D, RDisk.mk γ D) := (Lim.measurable_perimeter γ).prodMk (RDisk.measurable_mk γ)
  have e : ∀ l, (rootedAt γ l).map (fun d => (l, d)) = (diskSeed γ).map fun g => (l, RDisk.mk γ (resize γ l g)) := fun l => by
    rw [rootedAt, diskAt_eq_resize, Measure.map_map measurable_prodMk_left (RDisk.measurable_mk γ),
      Measure.map_map (measurable_prodMk_left.comp (RDisk.measurable_mk γ)) (hr l)]
    rfl
  have m1 : Measurable fun l => diskAt γ 2 l := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h3 : (fun l => diskAt γ 2 l A) = fun l => diskSeed γ (Prod.mk l ⁻¹' ((fun q : ℝ × HField => resize γ q.1 q.2) ⁻¹' A)) :=
      funext fun l => by rw [diskAt_eq_resize, Measure.map_apply (hr l) hA]; rfl
    rw [h3]; exact measurable_measure_prodMk_left (h1 hA)
  have m2 : Measurable fun l : ℝ => (rootedAt γ l).map fun d => (l, d) := by
    rw [funext e]
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have h3 : (fun l => ((diskSeed γ).map fun g => (l, RDisk.mk γ (resize γ l g))) A) =
        fun l => diskSeed γ (Prod.mk l ⁻¹' ((fun q : ℝ × HField => (q.1, RDisk.mk γ (resize γ q.1 q.2))) ⁻¹' A)) :=
      funext fun l => Measure.map_apply (μ := diskSeed γ) (f := fun g => (l, RDisk.mk γ (resize γ l g))) (h2.comp (measurable_prodMk_left (x := l))) hA
    rw [h3]; exact measurable_measure_prodMk_left (h2 hA)
  ext A hA
  rw [Measure.map_apply hg hA, bigDisk, (Lim.per_cond hγ).2.2, Measure.bind_apply (hg hA) m1.aemeasurable, Measure.bind_apply hA m2.aemeasurable]
  have hpos : ∀ᵐ l ∂Sk24.sizeLaw (4 / γ ^ 2), (1 : ℝ) < l := (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  have h0 : 0 < γ ^ 2 := by have := hγ.1; positivity
  have hsmall1 : γ ^ 2 / 2 < 2 := by nlinarith [hγ.1, hγ.2]
  have hsmall2 : (2 : ℝ) < 2 + γ ^ 2 / 2 := by linarith
  refine lintegral_congr_ae (hpos.mono fun l hl => ?_)
  have h4 : ∀ᵐ D ∂diskAt γ 2 l, perimeter γ D = l :=
    (GEN.diskAt_spec hγ hsmall1 hsmall2 (one_pos.trans hl)).2
  show diskAt γ 2 l _ = ((rootedAt γ l).map fun d => (l, d)) A
  rw [rootedAt, Measure.map_map measurable_prodMk_left (RDisk.measurable_mk γ), Measure.map_apply (measurable_prodMk_left.comp (RDisk.measurable_mk γ)) hA]
  refine measure_congr (h4.mono fun D hD => ?_)
  show ((perimeter γ D, RDisk.mk γ D) ∈ A) = ((l, RDisk.mk γ D) ∈ A)
  rw [hD]

/-- The field of the disk in its median chart is read from the centred area. -/
theorem rec_disk (hγ : γ ∈ Ioo 0 2) {Rec : Measure ℂ → HField} (hA : Full (Rcv γ Rec ∩ S26DA.Fine γ)) :
    ∀ᵐ D ∂bigDisk γ, Rec (centred (qArea γ D)) = cen γ D := by
  refine cond_absolutelyContinuous.ae_le ?_
  filter_upwards [hA.2 _ (S03S2.bead γ _).1, ae_disk hγ] with D h1 h2
  obtain ⟨p1, -, -⟩ := existsUnique_chart _ h2.2
  have e1 : scl (qArea γ D) = medIm (qArea γ D) := Real.exp_log p1
  have e2 : qArea γ (cen γ D) = centred (qArea γ D) := by
    unfold cen
    rw [e1, S26B.area_aff hγ h2.1.good _ p1]; rfl
  have h3 : Rec (qArea γ (cen γ D)) = cen γ D := h1.1
  rwa [e2] at h3

/-- Two equal laws, pushed by one map. -/
theorem push {A B C V : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace V] {N : Measure A} {D : Measure B} {X : A → C}
    {Y : B → C} (h : N.map X = D.map Y) (hX : AEMeasurable X N) (hY : AEMeasurable Y D) {G : C → V} (hG : Measurable G) {f : A → V} {g : B → V}
    (hf : ∀ᵐ x ∂N, f x = G (X x)) (hg : ∀ᵐ y ∂D, G (Y y) = g y) : N.map f = D.map g := by
  have h2 := congrArg (Measure.map G) h
  rw [AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hX, AEMeasurable.map_map_of_aemeasurable hG.aemeasurable hY] at h2
  exact (Measure.map_congr hf).trans (h2.trans (Measure.map_congr hg))

theorem meas_centred_disk (hγ : γ ∈ Ioo 0 2) : AEMeasurable (fun D => (centred (qArea γ D), perimeter γ D)) (bigDisk γ) := by
  obtain ⟨c, hc, hce⟩ := exists_centred
  have hq : Measurable (qArea γ : HField → Measure ℂ) := S08K.area_meas γ hWin
  refine ⟨fun D => (c (qArea γ D), perimeter γ D), (hc.comp hq).prodMk (Lim.measurable_perimeter γ), ?_⟩
  filter_upwards [cond_absolutelyContinuous.ae_le (ae_disk hγ)] with D hD
  show _ = (c (qArea γ D), perimeter γ D)
  rw [hce _ hD.2]

end MoT.S26TR12
