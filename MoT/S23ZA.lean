import MoT.S03F3G
import MoT.S03A10BC
import MoT.S10Cd
import QuantumZipper.Proofs.Zipper.D3PlusN2LipMain
import QuantumZipper.Proofs.Zipper.D3PlusN2FMVarMain
import QuantumZipper.Proofs.Zipper.D3PlusN2OscEquiv

/-!
# The regularized sample gives back the distribution on all tests at once

For a free field `G` on the half-plane and its sample `smp ∘ G`: almost surely, for ALL tests `φ` at once, the regularized pairing with
`φ dz` is the value of the distribution (`ae_all`, `ae_all_nonneg`). The smoothed pairings converge for all Lipschitz functions at once by
the modulus of the zipper library; their limit is a distribution (`lim_fld`), and it agrees with `G` on a countable separating family.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open IGBlueprint hiding H
open QuantumZipper (IsAdmissibleH Hbar H FieldSample IsFreeGFFModConstH pairRaw evalReg avgReg radius IsRegularWith radius_pos
  H_subset_Hbar)
open MoT.S03F1 (kerH IsFree)
open MoT.S10 (smp dens)
open scoped NNReal ENNReal Real Distributions

namespace MoT.S23Z

/-- A pointwise limit of fields is a field. -/
theorem lim_fld {U : Window} {g : ℕ → Fld U} {f : Test U → ℝ} (h : ∀ φ, Tendsto (fun s => g s φ) atTop (𝓝 (f φ))) :
    ∃ T : Fld U, ∀ φ, T φ = f φ := by
  refine ⟨TestFunction.mkCLM ℝ f (fun φ ψ => ?_) (fun c φ => ?_) (fun K hK => ?_), fun φ => rfl⟩
  · refine tendsto_nhds_unique (h (φ + ψ)) ?_
    simp only [map_add]
    exact (h φ).add (h ψ)
  · refine tendsto_nhds_unique (h (c • φ)) ?_
    simp only [map_smul]
    exact (h φ).const_smul c
  · let G : ℕ → (ContDiffMapSupportedIn ℂ ℝ ⊤ K →L[ℝ] ℝ) := fun s =>
      ContinuousLinearMap.comp (g s) (TestFunction.ofSupportedInCLM ℝ hK)
    have hG : Tendsto (fun s x => G s x) atTop (𝓝 (f ∘ TestFunction.ofSupportedIn hK)) :=
      tendsto_pi_nhds.2 fun x => h (TestFunction.ofSupportedIn hK x)
    exact (continuousLinearMapOfTendsto G hG).continuous

/-- The modulus of the smoothed pairings, for all Lipschitz functions on a compact set at once. -/
def Mod (F : ℂ × ℝ → ℝ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → K ⊆ H → ∃ C δ : ℝ, 0 < δ ∧ ∀ (L : ℝ≥0) (f : ℂ → ℝ), LipschitzWith L f → (∀ z ∉ K, f z = 0) →
    ∀ t ∈ Ioo 0 δ, ∀ s ∈ Ioo 0 δ, |∫ u, (F (u, t) - F (u, s)) * f u| ≤ C * L * Real.sqrt (max t s)

section Det
variable {x : FieldSample} {F : ℂ × ℝ → ℝ} {f : ℂ → ℝ} {K : Set ℂ} {L : ℝ≥0}

theorem int_slice (hF : ContinuousOn F (Hbar ×ˢ Ioi 0)) {r : ℝ} (hr : 0 < r) (hf : Continuous f) (hK : IsCompact K) (hKH : K ⊆ H)
    (h0 : ∀ z ∉ K, f z = 0) : Integrable fun u => F (u, r) * f u := by
  have h1 : ContinuousOn (fun u => F (u, r) * f u) K :=
    (hF.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨H_subset_Hbar (hKH hz), hr⟩).mul hf.continuousOn
  refine (integrableOn_iff_integrable_of_support_subset fun z hz => ?_).1 (h1.integrableOn_compact hK)
  by_contra h
  exact hz (by simp [h0 z h])

theorem exists_lim (hF : ContinuousOn F (Hbar ×ˢ Ioi 0)) (hM : Mod F) (hf : LipschitzWith L f) (hK : IsCompact K) (hKH : K ⊆ H)
    (h0 : ∀ z ∉ K, f z = 0) : ∃ l, Tendsto (fun s => ∫ u, F (u, s) * f u) (𝓝[>] 0) (𝓝 l) := by
  obtain ⟨C, δ, hδ, hb⟩ := hM K hK hKH
  refine cauchy_map_iff_exists_tendsto.1 ?_
  refine Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩
  have h1 : Tendsto (fun s : ℝ => C * L * Real.sqrt s) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun s : ℝ => C * L * Real.sqrt s := by fun_prop
    simpa using h.tendsto 0
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually (gt_mem_nhds hε))
  refine ⟨(fun s => ∫ u, F (u, s) * f u) '' Ioo 0 (min η δ), image_mem_map (Ioo_mem_nhdsGT (lt_min hη hδ)), ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩
  have ht' : t ∈ Ioo 0 δ := ⟨ht.1, ht.2.trans_le (min_le_right _ _)⟩
  have hs' : s ∈ Ioo 0 δ := ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩
  have h3 := hb L f hf h0 t ht' s hs'
  have h4 : ∫ u, (F (u, t) - F (u, s)) * f u = (∫ u, F (u, t) * f u) - ∫ u, F (u, s) * f u := by
    rw [← integral_sub (int_slice hF ht.1 hf.continuous hK hKH h0) (int_slice hF hs.1 hf.continuous hK hKH h0)]
    exact integral_congr_ae (ae_of_all _ fun u => sub_mul _ _ _)
  rw [h4] at h3
  rw [Real.dist_eq]
  refine h3.trans_lt (h2 ?_)
  rw [Real.dist_eq, sub_zero, abs_of_pos (lt_max_of_lt_left ht.1)]
  exact max_lt (ht.2.trans_le (min_le_left _ _)) (hs.2.trans_le (min_le_left _ _))

/-- The regularized value at the positive part of a Lipschitz density is the limit of the smoothed pairings. -/
theorem lim_dens (hx : IsRegularWith x F) (hM : Mod F) (hf : LipschitzWith L f) (hK : IsCompact K) (hKH : K ⊆ H)
    (h0 : ∀ z ∉ K, f z = 0) :
    Tendsto (fun s => ∫ u, F (u, s) * max (f u) 0) (𝓝[>] 0) (𝓝 (evalReg x (dens f))) := by
  have hK0 : ∀ z ∉ K, max (f z) 0 = 0 := fun z hz => by rw [h0 z hz, max_self]
  obtain ⟨l, hl⟩ := exists_lim hx.1 hM (hf.max_const 0) hK hKH hK0
  have h1 : ∀ k, ∫ w, avgReg x k w ∂(dens f) = ∫ u, F (u, radius k) * max (f u) 0 := fun k => by
    have h2 := QuantumZipper.D3Plus.integral_withDensity_ofReal_eq (g := avgReg x k) hf.continuous
    refine h2.trans (integral_congr_ae (ae_of_all _ fun u => ?_))
    by_cases hu : u ∈ K
    · have h3 : avgReg x k u = F (u, radius k) := (hx.2.1 k u (H_subset_Hbar (hKH hu))).limUnder_eq
      simp only [h3]
    · simp only [hK0 u hu, mul_zero]
  have h4 : Tendsto (fun k => ∫ w, avgReg x k w ∂(dens f)) atTop (𝓝 l) := by
    simp only [h1]
    exact hl.comp QuantumZipper.RegClosure.tendsto_radius_nhdsGT
  have h5 : evalReg x (dens f) = l := h4.limUnder_eq
  rwa [h5]

theorem test_lip {U : Window} (φ : Test U) : ∃ L : ℝ≥0, LipschitzWith L φ :=
  (φ.contDiff.of_le (show (1 : WithTop ℕ∞) ≤ _ by norm_cast)).lipschitzWith_of_hasCompactSupport φ.hasCompactSupport one_ne_zero

/-- For all tests at once, the smoothed pairings converge to the regularized pairing. -/
theorem lim_test (hx : IsRegularWith x F) (hM : Mod F) (φ : HTest) :
    Tendsto (fun s => ∫ u, F (u, s) * φ u) (𝓝[>] 0) (𝓝 (evalReg x (dens φ) - evalReg x (dens (-φ : HTest)))) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hKH : tsupport φ ⊆ H := φ.tsupport_subset
  have h0 : ∀ z ∉ tsupport φ, φ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have h0' : ∀ z ∉ tsupport φ, (-φ : HTest) z = 0 := fun z hz => by
    show -(φ z) = 0
    rw [h0 z hz, neg_zero]
  obtain ⟨L, hL⟩ := test_lip φ
  obtain ⟨L', hL'⟩ := test_lip (-φ : HTest)
  refine ((lim_dens hx hM hL hK hKH h0).sub (lim_dens hx hM hL' hK hKH h0')).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← integral_sub (int_slice hx.1 hs (hL.continuous.max continuous_const) hK hKH fun z hz => by rw [h0 z hz, max_self])
    (int_slice hx.1 hs (hL'.continuous.max continuous_const) hK hKH fun z hz => by rw [h0' z hz, max_self])]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  show F (u, s) * max (φ u) 0 - F (u, s) * max (-(φ u)) 0 = F (u, s) * φ u
  rw [← mul_sub, max_zero_sub_max_neg_zero_eq_self]

/-- Agreement on a separating family gives agreement on all tests. -/
theorem all_of_sep (hx : IsRegularWith x F) (hM : Mod F) {h : HField} {e : ℕ × ℕ → HTest}
    (hsep : ∀ f g : HField, (∀ i, f (e i) = g (e i)) → f = g)
    (he : ∀ i, evalReg x (dens (e i)) - evalReg x (dens (-(e i) : HTest)) = h (e i)) (φ : HTest) :
    evalReg x (dens φ) - evalReg x (dens (-φ : HTest)) = h φ := by
  have hloc : ∀ k, LocallyIntegrableOn (fun u => F (u, radius k)) (points hWin) := fun k =>
    ((hx.1.comp (continuousOn_id.prodMk continuousOn_const) fun z hz => ⟨H_subset_Hbar hz, radius_pos k⟩ :
      ContinuousOn (fun u => F (u, radius k)) H)).locallyIntegrableOn QuantumZipper.isOpen_H.measurableSet
  obtain ⟨T, hT⟩ := lim_fld (g := fun k => regular hWin fun u => F (u, radius k))
    (f := fun φ : HTest => evalReg x (dens φ) - evalReg x (dens (-φ : HTest))) fun φ => by
      have h1 := (lim_test hx hM φ).comp QuantumZipper.RegClosure.tendsto_radius_nhdsGT
      refine h1.congr fun k => ?_
      exact (Lib.N25_2.regular_apply (hloc k) φ).symm
  have h2 : T = h := hsep T h fun i => (hT _).trans (he i)
  rw [← hT φ, h2]

theorem evalReg_zero (x : FieldSample) : evalReg x 0 = 0 := by
  unfold QuantumZipper.evalReg
  simp only [integral_zero_measure]
  exact tendsto_const_nhds.limUnder_eq

end Det

/-! ## The free field -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → HField}

/-- For one test the regularized value is the raw value. -/
theorem ae_one [IsProbabilityMeasure P] {X : Ω → FieldSample} (hX : IsFreeGFFModConstH X P) (φ : HTest) :
    ∀ᵐ ω ∂P, evalReg (X ω) (dens φ) = X ω (dens φ) := by
  have hK : IsCompact (tsupport φ) := φ.hasCompactSupport
  have hKH : tsupport φ ⊆ H := φ.tsupport_subset
  obtain ⟨δ, hδ, h1⟩ : ∃ δ : ℝ, 0 < δ ∧ tsupport φ ⊆ {z | δ < z.im} := by
    rcases (tsupport φ).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by rw [h]; exact empty_subset _⟩
    · obtain ⟨w, hw, hm⟩ := hK.exists_isMinOn h Complex.continuous_im.continuousOn
      have hw0 : 0 < w.im := hKH hw
      refine ⟨w.im / 2, half_pos hw0, fun z hz => ?_⟩
      have h2 : w.im ≤ z.im := hm hz
      show w.im / 2 < z.im
      linarith
  obtain ⟨M, -, hM⟩ := S03F1.exists_bdd φ
  refine QuantumZipper.ae_evalReg_eq_withDensity hX (M := M.toNNReal) (fun z => ?_) hK hδ h1 fun z hz => ?_
  · exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hM z))
  · rw [image_eq_zero_of_notMem_tsupport hz, ENNReal.ofReal_zero]

/-- **All tests at once.** Almost surely the sample is regular, with the modulus, and its regularized pairing with every test is the value
of the distribution. -/
theorem ae_all (hG : IsFree hWin kerH P G) (hm : Measurable G) :
    ∀ᵐ ω ∂P, ∃ F, IsRegularWith (smp (G ω)) F ∧ Mod F ∧
      ∀ φ : HTest, evalReg (smp (G ω)) (dens φ) - evalReg (smp (G ω)) (dens (-φ : HTest)) = G ω φ := by
  have := hG.prob
  have hX := S10.smp_free hG hm
  obtain ⟨F, hF, hmod⟩ := QuantumZipper.D3Plus.n2ZPairLip_of_firstMode QuantumZipper.D3Plus.n2ZFirstModeStmt_holds P _ hX
  obtain ⟨e, he⟩ := S03A10B.exists_sep hWin
  have h1 : ∀ᵐ ω ∂P, ∀ i, evalReg (smp (G ω)) (dens (e i)) - evalReg (smp (G ω)) (dens (-(e i) : HTest)) = G ω (e i) := by
    refine ae_all_iff.2 fun i => ?_
    filter_upwards [ae_one hX (e i), ae_one hX (-(e i) : HTest), S10.smp_pairRaw hG (e i)] with ω a b c
    rw [a, b, ← c]
    rfl
  filter_upwards [hF.reg, hmod, h1] with ω a b c
  have hM : Mod (F ω) := fun K hK hKH => by
    obtain ⟨C, δ, hδ, h2⟩ := b 1 one_pos K hK hKH
    refine ⟨C, δ, hδ, fun L f hf h0 t ht s hs => ?_⟩
    have h3 := h2 L f hf h0 t ht s hs
    simpa only [Complex.ofReal_one, one_mul] using h3
  exact ⟨F ω, a, hM, all_of_sep a hM he c⟩

/-- For all tests `φ ≥ 0` at once the regularized value at `φ dz` is the value of the distribution. -/
theorem ae_all_nonneg (hG : IsFree hWin kerH P G) (hm : Measurable G) :
    ∀ᵐ ω ∂P, ∀ φ : HTest, (∀ z, 0 ≤ φ z) → evalReg (smp (G ω)) (dens φ) = G ω φ := by
  filter_upwards [ae_all hG hm] with ω h φ hφ
  obtain ⟨F, -, -, h1⟩ := h
  have h2 := h1 φ
  rwa [S10.dens_neg hφ, evalReg_zero, sub_zero] at h2

end MoT.S23Z
