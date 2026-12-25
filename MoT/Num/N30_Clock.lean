import MoT.Num.N30_Windows

/-!
# From the windows to the area clock

`mono_unif`: nondecreasing functions which converge at every point to a continuous function converge locally uniformly. So a clock of all windows is the area
clock of (eq:areaclock) (`isArea`), and there is only one (`area_unique`). `Nice`: a good pair with its clock. `Nice.add` is the Weyl rule (29.3), for all
continuous functions at once, `Nice.theta` the clock of the shifted pair.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

theorem mono_unif {ι : Type*} {l : Filter ι} {f : ι → ℝ≥0 → ℝ} {F : ℝ≥0 → ℝ} (hf : ∀ᶠ i in l, Monotone (f i)) (hF : Continuous F)
    (h : ∀ t, Tendsto (fun i => f i t) l (𝓝 (F t))) : TendstoLocallyUniformly f F l := by
  rw [Metric.tendstoLocallyUniformly_iff]
  intro ε hε t
  have h1 : F ⁻¹' Metric.ball (F t) (ε / 4) ∈ 𝓝 t := hF.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity))
  obtain ⟨a, b, hab, h2, h3⟩ := exists_Icc_mem_subset_of_mem_nhds h1
  have ha : F a ∈ Metric.ball (F t) (ε / 4) := h3 ⟨le_rfl, hab.1.trans hab.2⟩
  have hb : F b ∈ Metric.ball (F t) (ε / 4) := h3 ⟨hab.1.trans hab.2, le_rfl⟩
  refine ⟨Icc a b, h2, ?_⟩
  filter_upwards [hf, Metric.tendsto_nhds.1 (h a) (ε / 4) (by positivity), Metric.tendsto_nhds.1 (h b) (ε / 4) (by positivity)] with i h4 h5 h6 y hy
  have h7 : F y ∈ Metric.ball (F t) (ε / 4) := h3 hy
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ha hb h7
  rw [Real.dist_eq, abs_lt] at h5 h6
  rw [Real.dist_eq, abs_lt]
  have h8 := h4 hy.1
  have h9 := h4 hy.2
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, h7.1, h7.2, h5.1, h5.2, h6.1, h6.2]

theorem cont_Iic {m : Measure ℝ≥0} (h1 : ∀ t, m (Iic t) < ⊤) (h2 : ∀ t, m {t} = 0) : Continuous fun t => (m (Iic t)).toReal := by
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hd : ∀ u, u ≤ t + 1 → (m (Iic u)).toReal = ∫ r in Iic (t + 1), (Iic u).indicator (fun _ => (1 : ℝ)) r ∂m := fun u hu => by
    rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, inter_eq_left.2 (Iic_subset_Iic.2 hu)]
    simp [Measure.real]
  have ht : ∀ᶠ u in 𝓝 t, u ≤ t + 1 := (eventually_lt_nhds (lt_add_one t)).mono fun u h => h.le
  have hfin : IsFiniteMeasure (m.restrict (Iic (t + 1))) := ⟨by rw [Measure.restrict_apply_univ]; exact h1 _⟩
  refine ContinuousAt.congr ?_ (ht.mono fun u hu => (hd u hu).symm)
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1) (Eventually.of_forall fun u =>
    (measurable_const.indicator measurableSet_Iic).aestronglyMeasurable) (Eventually.of_forall fun u => ae_of_all _ fun r => ?_) (integrable_const _) ?_
  · unfold indicator; split_ifs <;> simp
  · refine ae_restrict_of_ae ?_
    have : ∀ᵐ r ∂m, r ≠ t := by rw [ae_iff]; simpa using h2 t
    filter_upwards [this] with r hr
    refine tendsto_const_nhds.congr' ?_
    rcases lt_or_gt_of_ne hr with h | h
    · filter_upwards [lt_mem_nhds h] with u hu
      have hu' : r < u := hu
      rw [indicator_of_mem (show r ∈ Iic t from h.le), indicator_of_mem (show r ∈ Iic u from hu'.le)]
    · filter_upwards [gt_mem_nhds h] with u hu
      have hu' : u < r := hu
      rw [indicator_of_notMem (show r ∉ Iic t from not_le.2 h), indicator_of_notMem (show r ∉ Iic u from not_le.2 hu')]

variable {γ CA : ℝ} {x : HField × Curve} {m : Measure ℝ≥0}

theorem big_eq (G : Good γ x) (t : ℝ≥0) (ε : ℝ) : bigDisks γ x t ε = dsel γ x 0 t ε := by
  ext U
  exact ⟨fun h => ⟨h.1, (G.cls U h.1).1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩⟩

theorem app_eq (G : Good γ x) (t : ℝ≥0) (ε : ℝ) : areaCountApp γ CA x t ε = dcnt γ CA x 0 t ε := by
  unfold areaCountApp dcnt ncnt; rw [big_eq G]

theorem Iic_zero_eq (t : ℝ≥0) : (Iic t : Set ℝ≥0) = Icc 0 t := by ext u; simp

theorem Iic_Ioc (h2 : ∀ t, m {t} = 0) (t : ℝ≥0) : m (Iic t) = m (Ioc 0 t) := by
  rw [Iic_zero_eq]
  refine le_antisymm ?_ (measure_mono Ioc_subset_Icc_self)
  have : Icc (0 : ℝ≥0) t ⊆ {0} ∪ Ioc 0 t := fun u hu => by
    rcases hu.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, hu.2⟩
  refine (measure_mono this).trans ((measure_union_le _ _).trans ?_)
  rw [h2, zero_add]

theorem isArea (hCA : 0 < CA) (G : Good γ x) (H : Clk univ γ CA x m) : IsAreaClock γ CA x m := by
  have h1 : ∀ t, m (Iic t) < ⊤ := fun t => by rw [Iic_zero_eq]; exact H.fin 0 (mem_univ _) t
  have hf : ∀ (t : ℝ≥0) (ε : ℝ), 0 < ε → (bigDisks γ x t ε).Finite := fun t ε hε => by rw [big_eq G]; exact H.cnt 0 (mem_univ _) t ε hε
  refine ⟨h1, hf, mono_unif ?_ (cont_Iic h1 H.atom) fun t => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε hε s t hst
    have h0 : 0 < ε := hε
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.2 (ncard_le_ncard (fun U hU => ⟨hU.1, hU.2.1.trans hst, hU.2.2⟩) (hf t ε h0))) ?_
    positivity
  · rw [Iic_Ioc H.atom]
    exact (H.lim 0 (mem_univ _) t (zero_le)).congr fun ε => (app_eq G t ε).symm

theorem area_unique {m m' : Measure ℝ≥0} (h : IsAreaClock γ CA x m) (h' : IsAreaClock γ CA x m') : m = m' := by
  have he : ∀ t, m (Iic t) = m' (Iic t) := fun t => by
    have h1 := (tendstoLocallyUniformlyOn_univ.2 h.lim).tendsto_at (mem_univ t)
    have h2 := (tendstoLocallyUniformlyOn_univ.2 h'.lim).tendsto_at (mem_univ t)
    exact (ENNReal.toReal_eq_toReal_iff' (h.fin t).ne (h'.fin t).ne).1 (tendsto_nhds_unique h1 h2)
  refine Measure.ext_of_generateFrom_of_iUnion (range Iic) (fun n : ℕ => Iic (n : ℝ≥0)) ?_ isPiSystem_Iic ?_ (fun n => mem_range_self _)
    (fun n => (h.fin _).ne) ?_
  · exact borel_eq_generateFrom_Iic ℝ≥0 ▸ (BorelSpace.measurable_eq)
  · exact eq_univ_of_forall fun t => mem_iUnion.2 (exists_nat_ge t)
  · rintro _ ⟨t, rfl⟩; exact he t

theorem area_eq (h : IsAreaClock γ CA x m) : areaClock γ CA x = m := by
  have h1 : ∃ m, IsAreaClock γ CA x m := ⟨m, h⟩
  unfold N30.areaClock
  rw [dite_eq_left h1]
  exact area_unique h1.choose_spec h

theorem Clk.mono {W W' : Set ℝ≥0} (H : Clk W γ CA x m) (h : W' ⊆ W) : Clk W' γ CA x m :=
  ⟨fun s hs => H.fin s (h hs), fun s hs => H.cnt s (h hs), fun s hs => H.lim s (h hs), H.atom, fun s hs => H.pos s (h hs), H.once⟩

/-- A pair with its clock. -/
def Nice (γ CA : ℝ) (x : HField × Curve) : Prop := Good γ x ∧ Clk univ γ CA x (areaClock γ CA x)

theorem nice_of (hCA : 0 < CA) (G : Good γ x) (H : Clk univ γ CA x m) : Nice γ CA x := ⟨G, by rw [area_eq (isArea hCA G H)]; exact H⟩

theorem Nice.isArea (hCA : 0 < CA) (h : Nice γ CA x) : IsAreaClock γ CA x (areaClock γ CA x) := N30.isArea hCA h.1 h.2

/-- **The Weyl rule (29.3).** -/
theorem Nice.add (hγ : Zip.Range γ) (hCA : 0 < CA) (h : Nice γ CA x) {φ : ℂ → ℝ} (hφ : ContinuousOn φ {z | 0 ≤ z.im}) :
    Nice γ CA (addF x φ) ∧ areaClock γ CA (addF x φ) = dens γ x.2 φ (areaClock γ CA x) := by
  have hD : IGBlueprint.H ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz => le_of_lt (show 0 < z.im from hz)
  have h1 := clk_add hγ hCA h.1 h.2 (fun _ _ _ _ => mem_univ _) hD hφ fun u _ => eta_im h.1.drv u
  have h2 := good_add hγ h.1 (hφ.mono hD)
  exact ⟨nice_of hCA h2 h1, area_eq (N30.isArea hCA h2 h1)⟩

/-- **The cocycle of the clock**: the clock of `θ_s x`. -/
theorem Nice.theta (hγ : Zip.Range γ) (hCA : 0 < CA) (h : Nice γ CA x) (ρ : ℂ → ℝ) {s : ℝ≥0} (hs : 0 < s) :
    Nice γ CA (theta γ ρ s x) ∧ areaClock γ CA (theta γ ρ s x) =
      ENNReal.ofReal (Real.exp (-(cN γ * capC γ ρ x s))) • shiftM (areaClock γ CA x) s := by
  have h0 := h.2.mono (subset_univ (Ioi 0))
  have h1 := clk_theta hγ hCA h.1 h0 ρ hs
  have h2 := good_theta hγ h.1 ρ s
  refine ⟨nice_of hCA h2 h1, (area_eq (N30.isArea hCA h2 h1)).trans ?_⟩
  unfold dens
  rw [withDensity_const, mul_neg]

end MoT.N30
