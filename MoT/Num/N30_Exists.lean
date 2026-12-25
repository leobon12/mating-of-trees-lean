import MoT.Num.N30_Wedge
import MoT.Num.N30_Origin
import MoT.Num.N30_Stationary

/-!
# The clock of `H = G_σ + b log|z|` exists

The wedge of Lemma 29.2 and `H` have the same lateral field, up to a continuous function of `|z|`. So the clock of the wedge gives a clock of `H` for all windows
which start after the time zero (`ae_start`). The law of the shifted pair is that of the pair, and this gives the clock from the time zero on (`ae_nice`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

variable {γ CA : ℝ} {ρ : ℂ → ℝ}

theorem chord_prob (hγ : Zip.Range γ) : IsProbabilityMeasure (chord γ) := by
  have hK := (Zip.ctr_range hγ).1
  show IsProbabilityMeasure (adjLaw _ 0 0)
  rw [Lib.N14_2.zero_pair (by linarith)]
  exact Lib.StageLaw.isProbabilityMeasure_chordal (by linarith) Lib.N4_6.ready_bare.1

theorem lawH_prob (γ : ℝ) (ρ : ℂ → ℝ) : IsProbabilityMeasure (lawH γ ρ) := by
  unfold lawH; exact (Measure.isProbabilityMeasure_map_iff (measurable_addlg γ).aemeasurable).2 inferInstance

theorem pair_prob (hγ : Zip.Range γ) (ρ : ℂ → ℝ) : IsProbabilityMeasure (pairLaw γ ρ) := by
  have := chord_prob hγ
  have := lawH_prob γ ρ
  exact inferInstanceAs (IsProbabilityMeasure ((lawH γ ρ).prod (chord γ)))

/-- The property which passes through all continuous changes off the origin. -/
def Start (γ CA : ℝ) (x : HField × Curve) : Prop := ∀ φ : ℂ → ℝ, ContinuousOn φ ({0}ᶜ : Set ℂ) →
  Good γ (addF x φ) ∧ ∃ m, Clk (Ioi 0) γ CA (addF x φ) m

theorem sub_nz : IGBlueprint.H ⊆ ({0}ᶜ : Set ℂ) := fun _ hz => S03S2.half_nz hz

theorem addF_addF (x : HField × Curve) {φ ψ : ℂ → ℝ} (hφ : ContinuousOn φ IGBlueprint.H) (hψ : ContinuousOn ψ IGBlueprint.H) :
    addF (addF x φ) ψ = addF x fun z => φ z + ψ z := by
  unfold addF
  rw [S03S2.reg_add (S03S2.loc_cont hφ) (S03S2.loc_cont hψ), add_assoc]

theorem addF_zero (x : HField × Curve) : addF x (fun _ => 0) = x := by
  unfold addF
  have : regular hWin (fun _ => (0 : ℝ)) = 0 := by
    refine S03S2.fext fun φ => ?_
    rw [S03S2.reg_apply (S03S2.loc_cont continuousOn_const)]
    simp
  rw [this, add_zero]

theorem Start.add {x : HField × Curve} (h : Start γ CA x) {ψ : ℂ → ℝ} (hψ : ContinuousOn ψ {0}ᶜ) : Start γ CA (addF x ψ) := fun φ hφ => by
  rw [addF_addF x (hψ.mono sub_nz) (hφ.mono sub_nz)]; exact h _ (hψ.add hφ)

theorem Start.of {x : HField × Curve} (hγ : Zip.Range γ) (hCA : 0 < CA) (G : Good γ x) {m : Measure ℝ≥0} (H : Clk univ γ CA x m)
    (ho : ∀ t : ℝ≥0, 0 < t → tip x.2 t ≠ 0) : Start γ CA x := fun φ hφ =>
  ⟨good_add hγ G (hφ.mono sub_nz), _, clk_add hγ hCA G (H.mono (subset_univ _)) (fun _ hs _ h => lt_of_lt_of_le hs h) sub_nz hφ fun u hu => ho u hu⟩

/-- The wedge of 29.2. -/
theorem ae_wedge (hγ : Zip.Range γ) (hCA : 0 < CA) : ∀ᵐ x ∂(thickField γ (Zip.topW γ)).prod (chord γ), Start γ CA x := by
  obtain ⟨h0, h2, -⟩ := rng hγ
  obtain ⟨C, hC, hm⟩ := S29AR.lemma29_2 hγ
  have hK := Zip.ctr_range hγ
  have p1 : IsProbabilityMeasure (thickField γ (Zip.topW γ)) := (Measure.isProbabilityMeasure_map_iff (S04L4.firstHit_law γ .strip (wedgeDrift γ (Zip.topW γ))).1).2 inferInstance
  have p2 := chord_prob hγ
  have S : Zip.Setting γ ((thickField γ (Zip.topW γ)).prod (chord γ)) Prod.fst Prod.snd :=
    ⟨inferInstance, aemeasurable_id, Measure.map_id⟩
  have hd : ∀ᵐ x ∂(thickField γ (Zip.topW γ)).prod (chord γ), Sk03.AreaGood γ x.1 ∧ diffuseSupport (points hWin) (qArea γ x.1) :=
by
    have e1 := Sk03.A2a_of ⟨h0, h2⟩ (S03S2.thick γ (Zip.topW γ)).1
    have e2 := (S03A5.diffuse_support ⟨h0, h2⟩).1 _ _ (S03S2.thick γ (Zip.topW γ)).1
    have e3 : ∀ᵐ h ∂thickField γ (Zip.topW γ), Sk03.AreaGood γ h ∧ diffuseSupport (points hWin) (qArea γ h) := by
      filter_upwards [e1, e2] with h H1 H2 using ⟨H1.1, H2⟩
    exact Measure.quasiMeasurePreserving_fst.ae e3
  have hoff := (Measure.quasiMeasurePreserving_snd (μ := thickField γ (Zip.topW γ))).ae (ae_off (show 0 < Zip.ctr γ by linarith [hK.1]))
  filter_upwards [hm S, S34J1.ae_tame hγ S, hd, hoff] with x hx ht h3 h4
  obtain ⟨m, m1, m2, m3, -, -, ⟨m4, m5⟩, m6⟩ := hx
  have hdr : Zip.Drives (Zip.capOf x.2) x.2 := Zip.capOf_spec ht.chord
  have G : Good γ x := ⟨h3.1, h3.2, ht.chord, fun U hU => by
    obtain ⟨e, b, hb⟩ := ht.bubble U hU
    exact S34J1.bubble_closes hb⟩
  have hf : ∀ t, m (Iic t) < ⊤ := fun t => by rw [m1]; exact ENNReal.coe_lt_top
  obtain ⟨a1, a2⟩ := inv_facts hf m4 m5
  exact Start.of hγ hCA G (clk_of_nat hC hCA G hf m2 (fun t => (tendstoLocallyUniformlyOn_univ.2 m3).tendsto_at (mem_univ t)) a1 a2 m6)
    fun t ht => h4 _ hdr t ht

/-- The lateral field. -/
theorem ae_lat (hγ : Zip.Range γ) (hCA : 0 < CA) : ∀ᵐ x ∂(gaussField hWin latH).prod (chord γ), Start γ CA x := by
  have p1 : IsProbabilityMeasure (gaussField hWin latH) := inferInstance
  have p2 := chord_prob hγ
  have hs : gaussField hWin latH = (fieldSample hWin latH).map Prod.snd := by
    unfold fieldSample; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have h1 := ae_wedge hγ hCA
  unfold thickField at h1
  have h2 := ae_pull (S04L4.firstHit_law γ .strip (wedgeDrift γ (Zip.topW γ))).1 h1
  rw [hs]
  refine ae_push measurable_snd ?_
  filter_upwards [h2, Measure.quasiMeasurePreserving_fst.ae (S04L4.ae_sample (U := hWin) (G := latH) (S04B1.ae_zero 2 (wedgeDrift γ (Zip.topW γ))))] with p h3 h4
  have hX := S04B1.continuous_firstHit h4
  have hlog : ContinuousOn (fun z : ℂ => Real.log ‖z‖) ({0}ᶜ : Set ℂ) := S03S2.log_cont ⟨id, continuous_id⟩
  have hφ : ContinuousOn (fun z : ℂ => firstHit 2 (wedgeDrift γ (Zip.topW γ)) p.1.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) ({0}ᶜ : Set ℂ) :=
    (S03S2.log_cont ⟨_, hX⟩).sub (continuousOn_const.mul hlog)
  have h5 := h3.add hφ.neg
  have h6 : (p.1.2, p.2) = addF (radField γ (firstHit 2 (wedgeDrift γ (Zip.topW γ)) p.1.1) p.1.2, p.2)
      (-fun z : ℂ => firstHit 2 (wedgeDrift γ (Zip.topW γ)) p.1.1 (Real.log ‖z‖) - Q γ * Real.log ‖z‖) := by
    show _ = addF (addF (p.1.2, p.2) _) _
    rw [addF_addF _ (hφ.mono sub_nz) (hφ.mono sub_nz).neg]
    simp only [Pi.neg_apply, add_neg_cancel]
    exact (addF_zero _).symm
  rw [h6]; exact h5

/-- The field `H`, windows after zero. -/
theorem ae_start (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : ∀ᵐ x ∂pairLaw γ ρ, Start γ CA x := by
  have p2 := chord_prob hγ
  obtain ⟨R, mR, hR⟩ := S03S2.lat_half
  have h1 := ae_lat hγ hCA
  have hfree := (S03S2.free_pinned .half S03F1.semi_pin.1).1
  have p1 := hfree.prob
  have p0 : IsProbabilityMeasure (gaussField hWin latH) := inferInstance
  have hm : AEMeasurable (fun k : HField => k + regular hWin fun z => -(R k (Real.log ‖z‖))) (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)) := by
    exact S03S2.aem_add aemeasurable_id (fun z => (S03S2.meas_path mR _).neg) fun k => ((S03S2.log_cont (R k)).mono sub_nz).neg
  rw [hR] at h1
  have h2 : ∀ᵐ x ∂(gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).prod (chord γ), Start γ CA x := by
    filter_upwards [ae_pull hm h1] with x hx
    have hc : ContinuousOn (fun z : ℂ => R x.1 (Real.log ‖z‖)) ({0}ᶜ : Set ℂ) := S03S2.log_cont _
    have h3 := hx.add hc
    have h4 : x = addF (x.1 + regular hWin fun z => -(R x.1 (Real.log ‖z‖)), x.2) fun z => R x.1 (Real.log ‖z‖) := by
      show _ = addF (addF x _) _
      rw [addF_addF x (φ := fun z => -(R x.1 (Real.log ‖z‖))) (hc.mono sub_nz).neg (hc.mono sub_nz)]
      simp only [neg_add_cancel]
      exact (addF_zero _).symm
    rw [h4]; exact h3
  obtain ⟨-, h3⟩ := pinned_law hρ (S03S2.free_pinned .half S03F1.semi_pin.1).2
  have hF : Measurable fun k : HField => pn ρ k + lg γ := (measurable_addlg γ).comp (measurable_pn ρ)
  have h4 : lawH γ ρ = (gaussField hWin (S03F1.pinKer S03F1.kerH S03F1.semi)).map fun k => pn ρ k + lg γ := by
    unfold lawH
    rw [← h3]
    exact Measure.map_map (measurable_addlg γ) (measurable_pn ρ)
  unfold pairLaw
  rw [h4]
  refine ae_push hF ?_
  filter_upwards [h2] with x hx
  have hlog : ContinuousOn (fun z : ℂ => bN γ * Real.log ‖z‖) ({0}ᶜ : Set ℂ) := continuousOn_const.mul (S03S2.log_cont ⟨id, continuous_id⟩)
  exact (hx.add (ψ := fun _ => -(x.1 (rhoT ρ))) continuousOn_const).add hlog

/-- **The clock exists.** -/
theorem ae_nice (hγ : Zip.Range γ) (hρ : IsSigma ρ) (hCA : 0 < CA) : ∀ᵐ x ∂pairLaw γ ρ, Nice γ CA x := by
  have p2 := chord_prob hγ
  obtain ⟨h1, h2⟩ := theta_law hγ hρ (t := 1) one_pos
  have h3 : ∀ᵐ x ∂pairLaw γ ρ, Nice γ CA (h1.mk _ x) := by
    filter_upwards [ae_start hγ hρ hCA, h1.ae_eq_mk] with x hx he
    rw [← he]
    obtain ⟨G, m, H⟩ := hx (fun _ => 0) continuousOn_const
    rw [addF_zero] at G H
    exact nice_of hCA (good_theta hγ G ρ 1) (clk_theta hγ hCA G H ρ one_pos)
  rw [← h2, Measure.map_congr h1.ae_eq_mk]
  have p3 : IsProbabilityMeasure (pairLaw γ ρ) := pair_prob hγ ρ
  exact Lib.AeFactor.ae_map_of_ae h1.measurable_mk h3

end MoT.N30
