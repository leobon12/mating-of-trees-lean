import MoT.Num.N23_5e_Chord
import MoT.Num.N23_5e_Laws
import MoT.Num.N23_5_energy
import MoT.Num.N23_5_length
import MoT.Pf.S18_N7ma
import MoT.S03A2MA

/-! # 23.5, step e: the chaos over the content of the chord is a Borel function of the pair

The content of the chord in the plane is finite on compact parts of `ℍ` only almost surely. `cutK` replaces a Borel family of measures by zero
where this fails; the result is an s-finite kernel, so that Fubini applies to the approximations of the chaos (`meas_wdK`). A vague limit
of measures which depend on a parameter in a Borel way has a Borel choice (`chaos_choice`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.S03A2

namespace MoT.N23.ChordChaos

open ChartAux in
theorem iUnion_exh : ⋃ n, exh n = IGBlueprint.H := by
  refine Subset.antisymm (iUnion_subset exh_sub) fun z hz => ?_
  obtain ⟨n, hn⟩ := exh_cover (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
  exact mem_iUnion.2 ⟨n, hn rfl⟩

/-- Concentrated on `ℍ` and finite on its compact parts. -/
def Loc (ρ : Measure ℂ) : Prop := ρ IGBlueprint.Hᶜ = 0 ∧ ∀ n, ρ (ChartAux.exh n) < ⊤

theorem Loc.fin {ρ : Measure ℂ} (h : Loc ρ) {K : Set ℂ} (hK : IsCompact K) (hKH : K ⊆ IGBlueprint.H) : ρ K < ⊤ := by
  obtain ⟨n, hn⟩ := ChartAux.exh_cover hK hKH
  exact (measure_mono hn).trans_lt (h.2 n)

section cut
variable {A : Type}

/-- The measures of a Borel family where they are local, zero elsewhere: an s-finite kernel. -/
def cutK (ρ : A → Measure ℂ) (a : A) : Measure ℂ := if Loc (ρ a) then ρ a else 0

theorem loc_cutK (ρ : A → Measure ℂ) (a : A) : Loc (cutK ρ a) := by
  unfold cutK
  split_ifs with h
  · exact h
  · exact ⟨rfl, fun _ => ENNReal.zero_lt_top⟩

theorem measurableSet_H : MeasurableSet IGBlueprint.H := (show IsOpen IGBlueprint.H from hWin.isOpen).measurableSet

variable [MeasurableSpace A]

theorem meas_cutK {ρ : A → Measure ℂ} (hρ : Measurable ρ) : Measurable (cutK ρ) := by
  have h1 : MeasurableSet {a | Loc (ρ a)} := by
    have e : {a | Loc (ρ a)} = {a | ρ a IGBlueprint.Hᶜ = 0} ∩ ⋂ n, {a | ρ a (ChartAux.exh n) < ⊤} := by
      ext a; simp [Loc]
    rw [e]
    refine ((Measure.measurable_coe measurableSet_H.compl).comp hρ (measurableSet_singleton 0)).inter (MeasurableSet.iInter fun n => ?_)
    exact measurableSet_lt ((Measure.measurable_coe (ChartAux.exh_compact n).measurableSet).comp hρ) measurable_const
  exact Measurable.ite h1 hρ measurable_const

theorem sfin_cutK {ρ : A → Measure ℂ} (hρ : Measurable ρ) : IsSFiniteKernel (⟨cutK ρ, meas_cutK hρ⟩ : Kernel A ℂ) :=
  Pf.S18_N7m.sfinite_of_cover _ (meas_cutK hρ) ChartAux.exh (fun n => (ChartAux.exh_compact n).measurableSet) (fun a n => (loc_cutK ρ a).2 n)
    fun a => by rw [iUnion_exh]; exact (loc_cutK ρ a).1

end cut

section dens
variable {A : Type} [MeasurableSpace A] (κ : Kernel A ℂ) [IsSFiniteKernel κ] {g : A × ℂ → ℝ}

theorem meas_wdK (hg : Measurable g) : Measurable fun a => (κ a).withDensity fun x => ENNReal.ofReal (g (a, x)) := by
  refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
  simp only [withDensity_apply _ hB]
  have h := Measurable.lintegral_kernel_prod_right' (κ := κ.restrict hB) hg.ennreal_ofReal
  simpa only [Kernel.restrict_apply] using h

theorem meas_wdK_int (hg : Measurable g) {f : ℂ → ℝ} (hf : Continuous f) :
    Measurable fun a => ∫ x, f x ∂(κ a).withDensity fun x => ENNReal.ofReal (g (a, x)) := by
  have e : (fun a => ∫ x, f x ∂(κ a).withDensity fun x => ENNReal.ofReal (g (a, x))) =
      fun a => ∫ x, (ENNReal.ofReal (g (a, x))).toReal • f x ∂κ a := funext fun a =>
    integral_withDensity_eq_integral_toReal_smul (hg.comp measurable_prodMk_left).ennreal_ofReal
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top) f
  rw [e]
  have h1 : Measurable fun p : A × ℂ => (ENNReal.ofReal (g p)).toReal • f p.2 :=
    hg.ennreal_ofReal.ennreal_toReal.smul (hf.measurable.comp measurable_snd)
  exact (StronglyMeasurable.integral_kernel_prod_right' (κ := κ) h1.stronglyMeasurable).measurable

end dens

section choice
variable {B : Type} [MeasurableSpace B] {U : Window}

theorem meas_mid {A C : Type} [MeasurableSpace A] [MeasurableSpace C] {F : A × C → ℝ} (hF : Measurable F) :
    Measurable fun p : (A × B) × C => F (p.1.1, p.2) := hF.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)

theorem meas_den (γ : ℝ) (n : ℕ) : Measurable fun p : (Fld U × B) × ℂ => (areaS (γ / 2)).den p.1.1 n p.2 :=
  meas_mid (F := fun p : Fld U × ℂ => (areaS (γ / 2)).den p.1 n p.2) ((areaS (γ / 2)).meas_den2 U n)

/-- The approximations over an s-finite kernel with locally finite measures have a Borel choice of the limit. -/
theorem chaos_choice (γ : ℝ) (κ : Kernel (Fld U × B) ℂ) [IsSFiniteKernel κ] (hl : ∀ x K, IsCompact K → K ⊆ points U → κ x K < ⊤) :
    ∃ 𝓜 : Fld U × B → Measure ℂ, Measurable 𝓜 ∧ ∀ x M, Vg (points U) (chaosOn γ x.1 (κ x)) M → 𝓜 x = M := by
  let G : ℕ → (Fld U × B) × ℂ → ℝ := fun j p => (areaS (γ / 2)).den p.1.1 (2 ^ j) p.2
  have hg : ∀ j : ℕ, Measurable (G j) := fun j => meas_den γ (2 ^ j)
  have hmm : ∀ j (x : Fld U × B), chaosOn γ x.1 (κ x) j = (κ x).withDensity fun z => ENNReal.ofReal (G j (x, z)) := fun j x => by
    show _ = (κ x).withDensity fun z => ENNReal.ofReal ((areaS (γ / 2)).den x.1 (2 ^ j) z)
    unfold chaosOn Sch.den
    simp only [areaS_D]
  clear_value G
  have h1 : ∀ j, Measurable fun x : Fld U × B => chaosOn γ x.1 (κ x) j := fun j => by
    simp only [hmm]; exact meas_wdK κ (g := G j) (hg j)
  have h2 : ∀ f : ℂ → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ points U →
      ∀ j, Measurable fun x : Fld U × B => ∫ z, f z ∂chaosOn γ x.1 (κ x) j :=
    fun f hf _ _ j => by simp only [hmm]; exact meas_wdK_int κ (g := G j) (hg j) hf
  refine ⟨_, Lib.N76_1VagueReader.measurable_measure_choice U.isOpen h1 h2, fun x M hV => ?_⟩
  have hfin : LocFin (points U) (chaosOn γ x.1 (κ x)) := ChartAux.locFin (γ := γ) (h := x.1) (hl x)
  have hE : ∃ μ, Lib.N76_1VagueLocal.LocalVague (points U) (fun j => chaosOn γ x.1 (κ x) j) μ := ⟨M, (S03A2M.vg_iff hfin M).1 hV⟩
  refine (dite_eq_left hE).trans ?_
  exact Vg.unique U.isOpen ((S03A2M.vg_iff hfin _).2 hE.choose_spec) hV

end choice

/-- The image of the content measure in the plane is local. -/
theorem loc_image {γ : ℝ} {c : Curve} {m : Measure ℝ} (h2 : HasFiniteEnergy (m.map (point c)) 1) (h3 : OpenChord c)
    (h4 : IsContentMeasure (dim γ) c m) : Loc (m.map (point c)) := by
  refine ⟨?_, fun n => MoT.N23.Chaos.fin_of_energy _ 1 one_pos h2 _ (ChartAux.exh_compact n) (ChartAux.exh_sub n)⟩
  have hpt := measurable_point c
  rw [Measure.map_apply hpt measurableSet_H.compl]
  refine measure_mono_null (t := (Ioo 0 1)ᶜ) (fun t ht => ?_) h4.supp
  refine fun hI => ht ?_
  have h7 : c.run t ∈ half := h3.inside ⟨t, hI, rfl⟩
  have h9 : pt (point c t) = c.run t := Piece.pt_value fun h => Piece.pole_notMem_half' (h ▸ h7)
  exact S13C0.pt_mem.1 (h9 ▸ h7)

/-- **The chaos is a Borel function of the pair**, wherever it exists. -/
theorem exists_measurable_chaos {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {m : Curve → Measure ℝ} (hm : IsChordContent γ m) :
    ∃ 𝓜 : HField × Curve → Measure ℂ, Measurable 𝓜 ∧ ∀ᵐ x ∂wedgeChord γ, ∀ M : Measure ℂ,
      QuantumZipper.IsVagueLimitOn IGBlueprint.H (chaosOn γ x.1 ((m x.2).map (point x.2))) M → 𝓜 x = M := by
  have hP := prob_chord hγ
  obtain ⟨ρ, hρ, hρm⟩ := Piece.measurable_content_image γ m hm.1 hm.2.1
  have hloc : ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, cutK ρ c = (m c).map (point c) := by
    have hd : (1 : ℝ) < dim γ := by unfold dim; have := pow_pos hγ.1 2; linarith
    filter_upwards [hρm, Piece.n23_5_energy γ hγ m hm, Piece.ae_openChord γ hγ, hm.2.1] with c h1 h2 h3 h4
    have hL : Loc (ρ c) := h1 ▸ loc_image (h2 1 one_pos hd) h3 h4
    exact (ite_eq_left hL).trans h1
  have hs := sfin_cutK hρ
  obtain ⟨𝓜, h𝓜, hu⟩ := chaos_choice (U := hWin) γ ((⟨cutK ρ, meas_cutK hρ⟩ : Kernel Curve ℂ).comap Prod.snd measurable_snd)
    fun x K hK hKH => (loc_cutK ρ x.2).fin hK hKH
  refine ⟨𝓜, h𝓜, ?_⟩
  have h3 : ∀ᵐ x ∂wedgeChord γ, cutK ρ x.2 = (m x.2).map (point x.2) := by
    rw [wedgeChord_eq]; exact Measure.quasiMeasurePreserving_snd.ae hloc
  filter_upwards [h3] with x hx M hM
  refine hu x M ?_
  show Vg (points hWin) (chaosOn γ x.1 (cutK ρ x.2)) M
  rw [hx]; exact hM

end MoT.N23.ChordChaos
