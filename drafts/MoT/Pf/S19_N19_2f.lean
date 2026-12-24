import MoT.SrfBase
import IGBlueprint.Lib.N34_4RoomField
import IGBlueprint.Lib.N21_2

/-!
# Node 19.N19.2, helpers: measurable readers of fields in the charts of the disks

The field in the chart of a lens is a measurable function of a code of the chart and of the field on any patch which contains
the window of the lens; the same for the change of coordinates of another field into the chart.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical Distributions
open TopologicalSpace (Opens Compacts)
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N34_4 MoT
open LQGMetric InteractingSLE.GFF SupercriticalConformalCovariance SupercriticalConformalCovariance.ZBConformal

namespace MoT.Pf.S19_N19_2

local instance (K : Compacts ℂ) : MeasurableSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := borel _
local instance (K : Compacts ℂ) : BorelSpace 𝓓^{⊤}_{K}(ℂ, ℝ) := ⟨rfl⟩

/-- A field on a patch, read at a test which depends measurably on a parameter. -/
theorem measurable_patchRead {D : Type} [MeasurableSpace D] (K : Compacts ℂ) (τ : D → 𝓓^{⊤}_{K}(ℂ, ℝ)) (hτ : Measurable τ) :
    Measurable fun x : D × Patch => if (K : Set ℂ) ⊆ points x.2.dom then x.2.read (planeTest K (τ x.1)) else 0 := by
  have hcode : Measurable fun p : Patch => (p.dom, p.read) := comap_measurable _
  have hsub : MeasurableSet {p : Patch | (K : Set ℂ) ⊆ points p.dom} := by
    have h := measurableSet_image_contains (f := id) IsOpenMap.id K.isCompact
    simp only [image_id] at h
    exact (measurable_fst.comp hcode) h
  have h : Measurable (Function.uncurry fun (ψ : 𝓓^{⊤}_{K}(ℂ, ℝ)) (p : Patch) =>
      if (K : Set ℂ) ⊆ points p.dom then p.read (planeTest K ψ) else 0) := by
    refine measurable_uncurry_of_continuous_of_measurable (fun p => ?_) (fun ψ => ?_)
    · by_cases hp : (K : Set ℂ) ⊆ points p.dom
      · have e : (fun ψ : 𝓓^{⊤}_{K}(ℂ, ℝ) => if (K : Set ℂ) ⊆ points p.dom then p.read (planeTest K ψ) else 0)
            = fun ψ => p.h (TestFunction.ofSupportedIn (Ω := p.dom) hp ψ) := by
          funext ψ
          have hs : tsupport (planeTest K ψ) ⊆ points p.dom := (show tsupport ψ ⊆ (K : Set ℂ) from ψ.tsupport_subset).trans hp
          rw [ite_eq_left hp, Patch.read, ite_eq_left hs]
          congr 1
          ext w
          rw [IGBlueprint.Lib.N2_3.coe_asTest _ hs]
          rfl
        rw [e]
        exact p.h.continuous.comp (TestFunction.continuous_ofSupportedIn hp)
      · simp only [ite_eq_right hp]; exact continuous_const
    · have hr : Measurable fun p : Patch => p.read (planeTest K ψ) :=
        (measurable_pi_apply (X := fun _ : PlaneTest => ℝ) (planeTest K ψ)).comp (measurable_snd.comp hcode)
      exact Measurable.ite hsub hr measurable_const
  exact h.comp ((hτ.comp measurable_fst).prodMk measurable_snd)

/-- A measurable code of the charts of a family of lenses. -/
structure Code (D : Type) [MeasurableSpace D] where
  Φ : D → ℂ → ℂ
  a : D → ℝ
  δ : D → Window
  hΦ : ∀ y, Measurable fun d => Φ d y
  ha : Measurable a
  hδ : Measurable δ

/-- The code is that of the lens. -/
structure Code.Of {D : Type} [MeasurableSpace D] (C : Code D) (d : D) (l : Lens) (z : ℂ) : Prop where
  valid : l.valid
  inj : InjOn (fun u => Complex.exp u + z) (points l.dom)
  dom : C.δ d = l.dom
  lift : EqOn (C.Φ d) l.liftMap (closure H \ {0})
  arg : C.a d = l.argument Complex.I

section Reader
variable {D : Type} [MeasurableSpace D] (C : Code D) (z : ℂ) (φ : HTest)

/-- The pushed test, read measurably from the code. -/
theorem exists_push : ∃ (K : ℕ → Compacts ℂ) (E : ℕ → Set D) (τ : ∀ n, D → 𝓓^{⊤}_{K n}(ℂ, ℝ)),
    (∀ n, MeasurableSet (E n)) ∧ (∀ n, Measurable (τ n)) ∧
    (∀ d l, C.Of d l z → ∃ n, d ∈ E n) ∧
    ∀ n d l (h : C.Of d l z), d ∈ E n → (K n : Set ℂ) ⊆ points (l.window z) ∧
      planeTest (K n) (τ n d) = asTest ⊤ (confPushTest (lens_conformal h.valid z h.inj) φ) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  set K : ℕ → Compacts ℂ := fun n => ⟨IGBlueprint.Lib.N2_3.kSet (e n), IGBlueprint.Lib.N2_3.isCompact_kSet (e n)⟩ with hK
  choose τ hτm hτ using fun n => exists_pushTau C.Φ z φ C.hΦ (K n)
  refine ⟨K, fun n => pushSet C.Φ C.δ z φ (K n), τ,
    fun n => measurableSet_pushSet C.Φ C.δ z φ C.hΦ C.hδ (K n), hτm, fun d l h => ?_, fun n d l h hd => ?_⟩
  · obtain ⟨s, hs⟩ := exists_pushSet C.Φ C.δ z φ h.valid h.inj h.lift h.dom
    obtain ⟨n, hn⟩ := he s
    subst hn
    exact ⟨n, hs⟩
  · refine ⟨?_, pushSet_read C.Φ z φ h.valid h.inj h.lift (K n) hd.1 (τ n d) (hτ n d)⟩
    rw [points_window_lens, ← h.dom]
    exact hd.2

/-- **The field in the chart is read from the code and the field on a patch**, with a constant added. -/
theorem reader_off (c : D → ℝ) (hc : Measurable c) (k : ℝ) :
    ∃ g : D × Patch → ℝ, Measurable g ∧ ∀ (d : D) (p : Patch) (l : Lens), C.Of d l z → ∀ T : PlaneField,
      points (l.window z) ⊆ points p.dom →
      (∀ ψ : PlaneTest, tsupport ψ ⊆ points (l.window z) → p.read ψ + c d * shift (0 : PlaneField) 1 ψ = T ψ) →
      g (d, p) = l.unsigned k z T φ := by
  obtain ⟨K, E, τ, hE, hτ, hcov, hread⟩ := exists_push C z φ
  have htot : ∀ d : D, ∃ n, d ∈ E n ∨ ((∀ m, d ∉ E m) ∧ n = 0) := by
    intro d
    by_cases h : ∃ n, d ∈ E n
    · exact h.imp fun n hn => Or.inl hn
    · exact ⟨0, Or.inr ⟨fun m hm => h ⟨m, hm⟩, rfl⟩⟩
  set Ξ : D × Patch → ℝ := fun q =>
    (if (K (Nat.find (htot q.1)) : Set ℂ) ⊆ points q.2.dom then
        q.2.read (planeTest (K (Nat.find (htot q.1))) (τ (Nat.find (htot q.1)) q.1)) else 0)
      + c q.1 * shift (0 : PlaneField) 1 (planeTest (K (Nat.find (htot q.1))) (τ (Nat.find (htot q.1)) q.1))
      + driftRead C.Φ C.a k φ q.1 with hΞ
  refine ⟨Ξ, ?_, fun d p l h T hsub hT => ?_⟩
  · exact Measurable.find
      (f := fun n (q : D × Patch) =>
        (if (K n : Set ℂ) ⊆ points q.2.dom then q.2.read (planeTest (K n) (τ n q.1)) else 0)
          + c q.1 * shift (0 : PlaneField) 1 (planeTest (K n) (τ n q.1)) + driftRead C.Φ C.a k φ q.1)
      (p := fun n (q : D × Patch) => q.1 ∈ E n ∨ ((∀ m, q.1 ∉ E m) ∧ n = 0))
      (fun n => ((measurable_patchRead (K n) (τ n) (hτ n)).add ((hc.comp measurable_fst).mul
          (measurable_eval_planeTest (K n) (fun _ : D × Patch => shift (0 : PlaneField) 1) measurable_const
            (fun q => τ n q.1) ((hτ n).comp measurable_fst)))).add
        ((measurable_driftRead C.Φ C.a C.hΦ C.ha k φ).comp measurable_fst))
      (fun n => by
        have h1 : MeasurableSet {d : D | d ∈ E n ∨ ((∀ m, d ∉ E m) ∧ n = 0)} := by
          have h2 : MeasurableSet {d : D | ∀ m, d ∉ E m} := by
            rw [ofPred_forall]
            exact MeasurableSet.iInter fun m => (hE m).compl
          exact (hE n).union (h2.inter (MeasurableSet.const (n = 0)))
        exact measurable_fst h1)
      (fun q => htot q.1)
  · have hmem : d ∈ E (Nat.find (htot d)) := by
      rcases Nat.find_spec (htot d) with h1 | ⟨hno, -⟩
      · exact h1
      · obtain ⟨n, hn⟩ := hcov d l h
        exact absurd hn (hno n)
    obtain ⟨hKw, htest⟩ := hread _ d l h hmem
    set n := Nat.find (htot d) with hn
    have hs : tsupport (planeTest (K n) (τ n d)) ⊆ points (l.window z) :=
      (show tsupport (τ n d) ⊆ (K n : Set ℂ) from (τ n d).tsupport_subset).trans hKw
    show (if (K n : Set ℂ) ⊆ points p.dom then p.read (planeTest (K n) (τ n d)) else 0)
      + c d * shift (0 : PlaneField) 1 (planeTest (K n) (τ n d)) + driftRead C.Φ C.a k φ d = _
    rw [ite_eq_left (hKw.trans hsub), hT _ hs, lens_unsigned_apply h.valid k z h.inj T φ,
      driftRead_eq h.valid h.lift h.arg k φ, htest]

/-- The logarithm of the derivative of the projected chart, read from the code. -/
def logRead (C : Code D) (d : D) (u : ℂ) : ℝ :=
  Real.log ‖Complex.exp (gridLim C.Φ d u) *
    limUnder atTop (fun n : ℕ => ((n : ℂ) + 1) * (gridLim C.Φ d (u + ((n : ℂ) + 1)⁻¹) - gridLim C.Φ d u))‖

theorem measurable_logRead : Measurable fun p : D × ℂ => logRead C p.1 p.2 := by
  have h1 := (measurable_gridLim C.hΦ).measurable
  refine Real.measurable_log.comp (Measurable.norm ?_)
  refine (Complex.continuous_exp.measurable.comp h1).mul ?_
  refine (StronglyMeasurable.limUnder fun n => Measurable.stronglyMeasurable ?_).measurable
  exact measurable_const.mul ((h1.comp (measurable_fst.prodMk (measurable_snd.add_const _))).sub h1)

theorem logRead_eq {d : D} {l : Lens} (h : C.Of d l z) {u : ℂ} (hu : u ∈ H) :
    logRead C d u = Real.log ‖deriv (fun v => l.project v + z) u‖ := by
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_im
  have hsub : H ⊆ closure H \ {0} := fun v hv => ⟨subset_closure hv, fun h0 => by
    rw [mem_singleton_iff] at h0
    rw [h0] at hv
    change 0 < (0 : ℂ).im at hv
    exact lt_irrefl (0 : ℝ) (by simpa using hv)⟩
  have hbij := lens_conformal h.valid z h.inj
  have hpw : points hWin = H := rfl
  have hdiff : DifferentiableAt ℂ (fun v => l.project v + z) u :=
    (hbij.1.differentiableAt (by rw [hpw]; exact hH.mem_nhds hu))
  have hdl : ∀ v ∈ H, DifferentiableAt ℂ l.liftMap v := fun v hv =>
    h.valid.1.2.2.2.2 v (mem_image_of_mem pt hv) (OnePoint.coe_ne_infty _)
  have hlift : DifferentiableAt ℂ l.liftMap u := hdl u hu
  have hg : ∀ v ∈ H, gridLim C.Φ d v = l.liftMap v := fun v hv => by
    have hc : ContinuousOn (C.Φ d) H :=
      (show ContinuousOn l.liftMap H from fun w hw => (hdl w hw).continuousAt.continuousWithinAt).congr
        (h.lift.mono hsub)
    rw [gridLim_eq hH hc hv]
    exact h.lift (hsub hv)
  have hseq : Tendsto (fun n : ℕ => ((n : ℂ) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    simpa only [one_div] using this
  have hne : ∀ n : ℕ, ((n : ℂ) + 1)⁻¹ ≠ 0 := fun n => inv_ne_zero (Nat.cast_add_one_ne_zero n)
  have hlim : Tendsto (fun n : ℕ => ((n : ℂ) + 1) * (gridLim C.Φ d (u + ((n : ℂ) + 1)⁻¹) - gridLim C.Φ d u))
      atTop (𝓝 (deriv l.liftMap u)) := by
    have h1 := (hlift.hasDerivAt.tendsto_slope_zero).comp
      (tendsto_nhdsWithin_iff.2 ⟨hseq, Eventually.of_forall hne⟩)
    refine h1.congr' ?_
    have h2 : ∀ᶠ n : ℕ in atTop, u + ((n : ℂ) + 1)⁻¹ ∈ H := by
      have h3 : Tendsto (fun n : ℕ => u + ((n : ℂ) + 1)⁻¹) atTop (𝓝 u) := by
        simpa using hseq.const_add u
      exact h3.eventually_mem (hH.mem_nhds hu)
    filter_upwards [h2] with n hn
    rw [Function.comp_apply, hg _ hn, hg _ hu, smul_eq_mul, inv_inv]
  have hd : deriv (fun v => l.project v + z) u = Complex.exp (l.liftMap u) * deriv l.liftMap u := by
    rw [deriv_add_const]
    exact hlift.hasDerivAt.cexp.deriv
  unfold logRead
  rw [hlim.limUnder_eq, hg u hu, hd]

end Reader

end MoT.Pf.S19_N19_2
