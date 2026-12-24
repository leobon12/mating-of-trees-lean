import MoT.Sec02

/-!
# Lifting path valued random variables to càdlàg paths

`CadPath E` carries the σ-algebra of the evaluations, and `toD` is not measurable on all functions, since the càdlàg
functions are no measurable set.  For a random function `Y` which is almost surely càdlàg this does not matter:
`toD ∘ Y` is almost everywhere measurable, and laws and independence pass from `Y` to `toD ∘ Y`, also with a second
component beside the path.

The statements `*_lift` are the general form: the σ-algebra of the new variable is the comap of the old one under a
map `ι`, and `ι (T ω) = Y ω` almost surely.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev
open scoped NNReal ENNReal

namespace MoT.Pf.S02_CadLift

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'}

/-! ### The general form -/

theorem preimage_ae {α β : Type*} {ι : α → β} {T : Ω → α} {Y : Ω → β} (h : ∀ᵐ ω ∂P, ι (T ω) = Y ω) (B : Set β) :
    T ⁻¹' (ι ⁻¹' B) =ᵐ[P] Y ⁻¹' B :=
  h.mono fun ω e => by
    change (ι (T ω) ∈ B) = (Y ω ∈ B)
    rw [e]

theorem identDistrib_lift {α β : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β] {ι : α → β}
    (hι : mα = mβ.comap ι) {T : Ω → α} {T' : Ω' → α} {Y : Ω → β} {Y' : Ω' → β}
    (hT : AEMeasurable T P) (hT' : AEMeasurable T' P') (h : ∀ᵐ ω ∂P, ι (T ω) = Y ω)
    (h' : ∀ᵐ ω ∂P', ι (T' ω) = Y' ω) (hid : IdentDistrib Y Y' P P') : IdentDistrib T T' P P' := by
  refine ⟨hT, hT', Measure.ext fun A hA => ?_⟩
  have hA' := hA
  rw [hι] at hA'
  obtain ⟨B, hB, e⟩ := hA'
  rw [Measure.map_apply_of_aemeasurable hT hA, Measure.map_apply_of_aemeasurable hT' hA, ← e,
    measure_congr (preimage_ae h B), measure_congr (preimage_ae h' B)]
  exact hid.measure_mem_eq hB

theorem indepFun_lift {α β γ δ : Type*} [mα : MeasurableSpace α] [mβ : MeasurableSpace β] [mγ : MeasurableSpace γ]
    [mδ : MeasurableSpace δ] {ι : α → β} {κ : γ → δ} (hι : mα = mβ.comap ι) (hκ : mγ = mδ.comap κ)
    {T : Ω → α} {U : Ω → γ} {Y : Ω → β} {Z : Ω → δ} (h : ∀ᵐ ω ∂P, ι (T ω) = Y ω)
    (h' : ∀ᵐ ω ∂P, κ (U ω) = Z ω) (hi : IndepFun Y Z P) : IndepFun T U P := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  rw [hι] at hs
  rw [hκ] at ht
  obtain ⟨B, hB, rfl⟩ := hs
  obtain ⟨C, hC, rfl⟩ := ht
  rw [measure_congr ((preimage_ae h B).inter (preimage_ae h' C)), measure_congr (preimage_ae h B),
    measure_congr (preimage_ae h' C)]
  exact hi.measure_inter_preimage_eq_mul B C hB hC

theorem iIndepFun_lift {J : Type*} {α β : J → Type*} [mα : ∀ i, MeasurableSpace (α i)]
    [mβ : ∀ i, MeasurableSpace (β i)] {ι : ∀ i, α i → β i} (hι : ∀ i, mα i = (mβ i).comap (ι i))
    {T : ∀ i, Ω → α i} {Y : ∀ i, Ω → β i} (h : ∀ i, ∀ᵐ ω ∂P, ι i (T i ω) = Y i ω) (hi : iIndepFun Y P) :
    iIndepFun T P := by
  classical
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S s hs
  have hs' : ∀ i, ∃ B : Set (β i), i ∈ S → MeasurableSet B ∧ ι i ⁻¹' B = s i := by
    intro i
    by_cases hiS : i ∈ S
    · have h1 := hs i hiS
      rw [hι i] at h1
      obtain ⟨B, hB⟩ := h1
      exact ⟨B, fun _ => hB⟩
    · exact ⟨∅, fun h1 => absurd h1 hiS⟩
  choose B hB using hs'
  have h1 : ∀ i ∈ S, T i ⁻¹' s i =ᵐ[P] Y i ⁻¹' B i := fun i hiS => by
    rw [← (hB i hiS).2]
    exact preimage_ae (h i) (B i)
  have h2 : (⋂ i ∈ S, T i ⁻¹' s i) =ᵐ[P] ⋂ i ∈ S, Y i ⁻¹' B i := by
    have h3 : ∀ᵐ ω ∂P, ∀ i ∈ S, (ω ∈ T i ⁻¹' s i ↔ ω ∈ Y i ⁻¹' B i) :=
      (eventually_all_finset S).2 fun i hiS => (h1 i hiS).mem_iff
    refine eventuallyEqSet_iff.2 (h3.mono fun ω hω => ?_)
    simp only [mem_iInter]
    exact forall₂_congr hω
  rw [measure_congr h2, Finset.prod_congr rfl fun i hiS => measure_congr (h1 i hiS)]
  exact (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hi) S fun i hiS => (hB i hiS).1

/-! ### Càdlàg paths -/

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

omit [MeasurableSpace E] in
theorem val_toD {f : ℝ≥0 → E} (hf : IsCadlag f) : (toD f).1 = f := by
  rw [toD, dite_eq_left hf]

omit [MeasurableSpace E] in
theorem val_toD_ae {Y : Ω → ℝ≥0 → E} (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) : ∀ᵐ ω ∂P, (toD (Y ω)).1 = Y ω :=
  hc.mono fun _ h => val_toD h

theorem aemeasurable_toD {Y : Ω → ℝ≥0 → E} (hY : AEMeasurable Y P) (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) :
    AEMeasurable (fun ω => toD (Y ω)) P := by
  classical
  have hgood : ∀ᵐ ω ∂P, Y ω = hY.mk Y ω ∧ IsCadlag (Y ω) := hY.ae_eq_mk.and hc
  set S : Set Ω := (toMeasurable P {ω | ¬(Y ω = hY.mk Y ω ∧ IsCadlag (Y ω))})ᶜ with hS
  have hSm : MeasurableSet S := (measurableSet_toMeasurable _ _).compl
  have hSP : ∀ᵐ ω ∂P, ω ∈ S := by
    refine compl_mem_ae_iff.2 ?_
    rw [measure_toMeasurable]
    exact ae_iff.1 hgood
  have hmem : ∀ ω ∈ S, Y ω = hY.mk Y ω ∧ IsCadlag (Y ω) := fun ω hω => by
    by_contra h
    exact hω (subset_toMeasurable _ _ h)
  let Z : Ω → ℝ≥0 → E := S.piecewise (hY.mk Y) fun _ _ => 0
  have hZm : Measurable Z := Measurable.piecewise hSm hY.measurable_mk measurable_const
  have hZc : ∀ ω, IsCadlag (Z ω) := by
    intro ω
    by_cases hω : ω ∈ S
    · have e : Z ω = Y ω := by
        rw [show Z ω = hY.mk Y ω from piecewise_eq_of_mem _ _ _ hω, (hmem ω hω).1]
      rw [e]
      exact (hmem ω hω).2
    · rw [show Z ω = fun _ => 0 from piecewise_eq_of_notMem _ _ _ hω]
      exact continuous_const.isCadlag
  refine ⟨fun ω => (⟨Z ω, hZc ω⟩ : CadPath E), hZm.subtype_mk, ?_⟩
  filter_upwards [hSP] with ω hω
  refine Subtype.ext ?_
  rw [val_toD (hmem ω hω).2]
  change Y ω = Z ω
  rw [show Z ω = hY.mk Y ω from piecewise_eq_of_mem _ _ _ hω]
  exact (hmem ω hω).1

/-! ### One path -/

theorem identDistrib_toD {Y : Ω → ℝ≥0 → E} {Y' : Ω' → ℝ≥0 → E} (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω))
    (hc' : ∀ᵐ ω ∂P', IsCadlag (Y' ω)) (h : IdentDistrib Y Y' P P') :
    IdentDistrib (fun ω => toD (Y ω)) (fun ω => toD (Y' ω)) P P' :=
  identDistrib_lift (ι := Subtype.val) rfl (aemeasurable_toD h.aemeasurable_fst hc)
    (aemeasurable_toD h.aemeasurable_snd hc') (val_toD_ae hc) (val_toD_ae hc') h

theorem indepFun_toD {γ : Type*} [MeasurableSpace γ] {Y : Ω → ℝ≥0 → E} {W : Ω → γ}
    (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) (h : IndepFun Y W P) : IndepFun (fun ω => toD (Y ω)) W P :=
  indepFun_lift (ι := Subtype.val) (κ := id) rfl MeasurableSpace.comap_id.symm (val_toD_ae hc)
    (ae_of_all _ fun _ => rfl) h

theorem indepFun_toD_toD {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] {Y : Ω → ℝ≥0 → E}
    {Z : Ω → ℝ≥0 → F} (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) (hc' : ∀ᵐ ω ∂P, IsCadlag (Z ω)) (h : IndepFun Y Z P) :
    IndepFun (fun ω => toD (Y ω)) (fun ω => toD (Z ω)) P :=
  indepFun_lift (ι := Subtype.val) (κ := Subtype.val) rfl rfl (val_toD_ae hc) (val_toD_ae hc') h

theorem iIndepFun_toD {J : Type*} {F : J → Type*} [∀ i, NormedAddCommGroup (F i)] [∀ i, MeasurableSpace (F i)]
    {Y : ∀ i, Ω → ℝ≥0 → F i} (hc : ∀ i, ∀ᵐ ω ∂P, IsCadlag (Y i ω)) (h : iIndepFun Y P) :
    iIndepFun (fun i ω => toD (Y i ω)) P :=
  iIndepFun_lift (ι := fun _ => Subtype.val) (fun _ => rfl) (fun i => val_toD_ae (hc i)) h

/-! ### A path with a second component -/

theorem comap_pair {γ : Type*} [mγ : MeasurableSpace γ] :
    (Prod.instMeasurableSpace : MeasurableSpace (CadPath E × γ)) =
      (Prod.instMeasurableSpace : MeasurableSpace ((ℝ≥0 → E) × γ)).comap (Prod.map Subtype.val id) := by
  refine Eq.trans ?_ (MeasurableSpace.comap_prodMap _ _).symm
  rw [MeasurableSpace.comap_id]
  rfl

omit [MeasurableSpace E] in
theorem val_pair_ae {γ : Type*} {Y : Ω → ℝ≥0 → E} {Z : Ω → γ} (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) :
    ∀ᵐ ω ∂P, Prod.map Subtype.val id (toD (Y ω), Z ω) = (Y ω, Z ω) :=
  hc.mono fun _ h => Prod.ext (val_toD h) rfl

theorem aemeasurable_toD_prod {γ : Type*} [MeasurableSpace γ] {Y : Ω → ℝ≥0 → E} {Z : Ω → γ}
    (h : AEMeasurable (fun ω => (Y ω, Z ω)) P) (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) :
    AEMeasurable (fun ω => (toD (Y ω), Z ω)) P :=
  (aemeasurable_toD h.fst hc).prodMk h.snd

theorem identDistrib_toD_prod {γ : Type*} [MeasurableSpace γ] {Y : Ω → ℝ≥0 → E} {Y' : Ω' → ℝ≥0 → E}
    {Z : Ω → γ} {Z' : Ω' → γ} (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) (hc' : ∀ᵐ ω ∂P', IsCadlag (Y' ω))
    (h : IdentDistrib (fun ω => (Y ω, Z ω)) (fun ω => (Y' ω, Z' ω)) P P') :
    IdentDistrib (fun ω => (toD (Y ω), Z ω)) (fun ω => (toD (Y' ω), Z' ω)) P P' :=
  identDistrib_lift comap_pair (aemeasurable_toD_prod h.aemeasurable_fst hc)
    (aemeasurable_toD_prod h.aemeasurable_snd hc') (val_pair_ae hc) (val_pair_ae hc') h

theorem indepFun_toD_prod {γ δ : Type*} [MeasurableSpace γ] [MeasurableSpace δ] {Y : Ω → ℝ≥0 → E} {Z : Ω → γ}
    {W : Ω → δ} (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) (h : IndepFun (fun ω => (Y ω, Z ω)) W P) :
    IndepFun (fun ω => (toD (Y ω), Z ω)) W P :=
  indepFun_lift (κ := id) comap_pair MeasurableSpace.comap_id.symm (val_pair_ae hc) (ae_of_all _ fun _ => rfl) h

theorem indepFun_toD_prod_toD_prod {F γ δ : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [MeasurableSpace γ]
    [MeasurableSpace δ] {Y : Ω → ℝ≥0 → E} {Z : Ω → γ} {V : Ω → ℝ≥0 → F} {W : Ω → δ}
    (hc : ∀ᵐ ω ∂P, IsCadlag (Y ω)) (hc' : ∀ᵐ ω ∂P, IsCadlag (V ω))
    (h : IndepFun (fun ω => (Y ω, Z ω)) (fun ω => (V ω, W ω)) P) :
    IndepFun (fun ω => (toD (Y ω), Z ω)) (fun ω => (toD (V ω), W ω)) P :=
  indepFun_lift comap_pair comap_pair (val_pair_ae hc) (val_pair_ae hc') h

theorem iIndepFun_toD_prod {J : Type*} {F γ : J → Type*} [∀ i, NormedAddCommGroup (F i)]
    [∀ i, MeasurableSpace (F i)] [∀ i, MeasurableSpace (γ i)] {Y : ∀ i, Ω → ℝ≥0 → F i} {Z : ∀ i, Ω → γ i}
    (hc : ∀ i, ∀ᵐ ω ∂P, IsCadlag (Y i ω)) (h : iIndepFun (fun i ω => (Y i ω, Z i ω)) P) :
    iIndepFun (fun i ω => (toD (Y i ω), Z i ω)) P :=
  iIndepFun_lift (ι := fun _ => Prod.map Subtype.val id) (fun _ => comap_pair) (fun i => val_pair_ae (hc i)) h

end MoT.Pf.S02_CadLift
