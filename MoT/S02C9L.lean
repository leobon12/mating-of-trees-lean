import MoT.S02C9K
import MoT.Pf.S27_F1a
import MoT.Pf.S27_F1d

/-!
# 2.C9, part L: the gaps are the jumps of the sampled path; path and point measure determine each other
-/

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Sec2 MoT.Pf.S02_C0 MoT.Pf.S27_F1 MoT.Pf.S02_B6b
open scoped NNReal ENNReal

namespace MoT.S02C9

universe u
variable {Ω : Type u} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ β : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}
  {𝓕 : Filtration ℝ≥0 mΩ} {ℓ : ℝ≥0 → Ω → ℝ≥0} {n : Measure Mk}

/-- `T_u → T_{v-}` as `u ↑ v`. -/
lemma tendsto_invR_left {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} (h : IsClock F l) (v : ℝ≥0) :
    Tendsto (invR l) (𝓝[<] v) (𝓝 (invL l v)) := by
  refine tendsto_order.2 ⟨fun t ht => ?_, fun t ht => ?_⟩
  · have h1 : l t < v := not_le.1 fun hle => not_le.2 ht ((invL_le_iff h _ _).2 hle)
    filter_upwards [Ioo_mem_nhdsLT h1] with u hu
    exact h.mono.reflect_lt (by rw [l_invR h]; exact hu.1)
  · filter_upwards [self_mem_nhdsWithin] with u hu
    refine lt_of_le_of_lt ?_ ht
    refine (h.mono.reflect_lt ?_).le
    rw [l_invR h, l_invL h]; exact hu

lemma jump_smp {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} (h : IsClock F l) (hz : Continuous z) (h0 : invR l 0 = 0) (v : ℝ≥0) :
    jump (fun u => z (invR l u)) v = sampledJump l z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · have hL : invL l 0 = 0 := le_antisymm ((invL_le_iff h _ _).2 zero_le) zero_le
    rw [jump, leftLim_eq_of_eq_bot, sampledJump, hL, h0]
    rw [show Iio (0 : ℝ≥0) = ∅ from Iio_bot, nhdsWithin_empty]
  · have hv' : 0 < v := pos_iff_ne_zero.2 hv
    have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv'⟩
    have hl : Function.leftLim (fun u => z (invR l u)) v = z (invL l v) :=
      leftLim_eq_of_tendsto ((hz.tendsto _).comp (tendsto_invR_left h v))
    rw [jump, hl, sampledJump]

lemma invR_zero (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∀ᵐ ω ∂P, invR (path ℓ ω) 0 = 0 :=
  h.hℓ.sub.zero.mono fun _ hω => NNReal.coe_eq_zero.1 hω

theorem jumps (h : Sett σ ρ β Z 𝓕 ℓ n P) : ∀ᵐ ω ∂P, ∀ v, jump (fun u => Z (invR (path ℓ ω) u) ω) v = sampledJump (path ℓ ω) (path Z ω) v ∧
    (v ∈ gapLabels (path ℓ ω) → sampledJump (path ℓ ω) (path Z ω) v ∈ axes) ∧
    (v ∉ gapLabels (path ℓ ω) → sampledJump (path ℓ ω) (path Z ω) v = 0) := by
  filter_upwards [h.good, marks_good h, invR_zero h] with ω a1 a2 a3 v
  refine ⟨jump_smp a1.2.1 a1.1 a3 v, fun hv => ?_, fun hv => ?_⟩
  · rw [← mark_endp a1.1 a1.2.1]; exact (a2 v hv).2.2
  · have : invR (path ℓ ω) v = invL (path ℓ ω) v := le_antisymm (not_lt.1 hv) (invL_le_invR a1.2.1 v)
    rw [sampledJump, this, sub_self]

/-! ## The point measure of (label, jump) -/

/-- The point measure of (label, `J`). -/
def jmp (z : ℝ≥0 → ℝ × ℝ) (l : ℝ≥0 → ℝ≥0) : Measure (ℝ≥0 × (ℝ × ℝ)) := markMeasure (gapLabels l) (sampledJump l z)

lemma jmp_eq {F : Set ℝ≥0} {l : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} (h : IsClock F l) (hz : Continuous z) :
    jmp z l = (pts z l).map (Prod.map id endp) := by
  rw [pts, S32L5.map_markMeasure _ _ measurable_endp, jmp]
  exact congrArg _ (funext fun v => (mark_endp hz h v).symm)

/-- The vectors on the open axis `b`. -/
def axR (b : Bool) : Set (ℝ≥0 × (ℝ × ℝ)) := {x | 0 < cr b x.2 ∧ cr (!b) x.2 = 0}

lemma measurableSet_axR (b : Bool) : MeasurableSet (axR b) :=
  (measurableSet_lt measurable_const ((cr b).measurable.comp measurable_snd)).inter
    (((cr (!b)).measurable.comp measurable_snd) (measurableSet_singleton 0))

lemma measurable_side (b : Bool) : Measurable fun x : ℝ≥0 × (ℝ × ℝ) => (x.1, cr b x.2) :=
  measurable_fst.prodMk ((cr b).measurable.comp measurable_snd)

/-- The part of the point measure on the axis `b`. -/
def part (b : Bool) (μ : Measure (ℝ≥0 × (ℝ × ℝ))) : Measure (ℝ≥0 × ℝ) := (μ.restrict (axR b)).map fun x => (x.1, cr b x.2)

lemma measurable_part (b : Bool) : Measurable (part b) :=
  (Measure.measurable_map _ (measurable_side b)).comp (Measure.measurable_of_measurable_coe _ fun s hs => by
    simp only [Measure.restrict_apply hs]
    exact Measure.measurable_coe (hs.inter (measurableSet_axR b)))

lemma part_map (b : Bool) (ν : Measure (ℝ≥0 × Mk)) : part b (ν.map (Prod.map id endp)) = axM b ν := by
  have hE : Measurable (Prod.map (id : ℝ≥0 → ℝ≥0) endp) := measurable_id.prodMap measurable_endp
  rw [part, Measure.restrict_map hE (measurableSet_axR b), Measure.map_map (measurable_side b) hE, axM]
  have : Prod.map (id : ℝ≥0 → ℝ≥0) endp ⁻¹' axR b = univ ×ˢ Ax b := by ext x; simp [axR, Ax]
  rw [this]
  rfl

/-- A size on the axis `b` as a vector. -/
def inj (b : Bool) (x : ℝ≥0 × ℝ) : ℝ≥0 × (ℝ × ℝ) := (x.1, bif b then (x.2, 0) else (0, x.2))

lemma measurable_inj (b : Bool) : Measurable (inj b) := by
  cases b
  · exact measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
  · exact measurable_fst.prodMk (measurable_snd.prodMk measurable_const)

/-- The point measure is the sum of its parts on the two axes. -/
lemma sum_parts {μ : Measure (ℝ≥0 × (ℝ × ℝ))} (hμ : ∀ᵐ x ∂μ, x.2 ∈ axes) :
    (part true μ).map (inj true) + (part false μ).map (inj false) = μ := by
  have h1 : ∀ b, (part b μ).map (inj b) = μ.restrict (axR b) := fun b => by
    rw [part, Measure.map_map (measurable_inj b) (measurable_side b)]
    refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
    refine (ae_restrict_iff' (measurableSet_axR b)).2 (Eventually.of_forall fun x hx => ?_)
    cases b
    · exact Prod.ext rfl (Prod.ext hx.2.symm rfl)
    · exact Prod.ext rfl (Prod.ext rfl hx.2.symm)
  have hd : Disjoint (axR true) (axR false) := disjoint_left.2 fun x h1 h2 => h1.1.ne' h2.2
  rw [h1, h1, ← Measure.restrict_union hd (measurableSet_axR false)]
  refine Measure.restrict_eq_self_of_ae_mem (hμ.mono fun x hx => ?_)
  rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h2, h1⟩

variable {c : ℝ}

/-- **2.C9 (c)**: path and point measure are measurable functions of each other. -/
theorem same [SigmaFinite n] (h : Sett σ ρ β Z 𝓕 ℓ n P) (hc0 : 0 < c)
    (hc : ∀ b, (n.restrict (Ax b)).map (fun q => cr b (endp q)) = PiSt c (expo ρ)) :
    ∃ (Φ : Measure (ℝ≥0 × (ℝ × ℝ)) → ℝ≥0 → ℝ × ℝ) (Ψ : (ℝ≥0 → ℝ × ℝ) → Measure (ℝ≥0 × (ℝ × ℝ))), Measurable Φ ∧ Measurable Ψ ∧
      ∀ᵐ ω ∂P, (fun v => smp Z ℓ v ω) = Φ (jmp (path Z ω) (path ℓ ω)) ∧ jmp (path Z ω) (path ℓ ω) = Ψ (fun v => smp Z ℓ v ω) := by
  refine ⟨fun μ v => (Phi c (expo ρ) (part true μ) v, Phi c (expo ρ) (part false μ) v),
    fun x => (Pf.S27_F1.Psi fun v => cr true (x v)).map (inj true) + (Pf.S27_F1.Psi fun v => cr false (x v)).map (inj false), ?_, ?_, ?_⟩
  · exact measurable_pi_iff.2 fun v => ((measurable_Phi c (expo ρ) v).comp (measurable_part true)).prodMk
      ((measurable_Phi c (expo ρ) v).comp (measurable_part false))
  · have h1 : ∀ b, Measurable fun x : ℝ≥0 → ℝ × ℝ => (Pf.S27_F1.Psi fun v => cr b (x v)).map (inj b) := fun b =>
      (Measure.measurable_map _ (measurable_inj b)).comp (measurable_Psi.comp
        (measurable_pi_iff.2 fun v => (cr b).measurable.comp (measurable_pi_apply v)))
    refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
    simp only [Measure.add_apply]
    exact ((Measure.measurable_coe hs).comp (h1 true)).add ((Measure.measurable_coe hs).comp (h1 false))
  · obtain ⟨N, hNm, -, hN, hb⟩ := exists_version h hc
    have hat : ∀ b, ∀ᵐ ω ∂P, (Pf.S27_F1.Psi fun v => cr b (smp Z ℓ v ω)) = axM b (pts (path Z ω) (path ℓ ω)) := fun b => by
      filter_upwards [path_eq h hc0 hc b, hN, cadlag_smp h b, ae_atoms (hb b) ((measurable_axM b).comp hNm) hc0 h.hp] with ω a1 a2 a3 a4
      rw [a1, a2] at *
      rw [Psi_eq a3]
      exact a4.2.symm
    filter_upwards [path_eq h hc0 hc true, path_eq h hc0 hc false, hat true, hat false, h.good, pts_axes h]
      with ω a1 a2 a3 a4 a5 a6
    have e := jmp_eq (z := path Z ω) a5.2.1 a5.1
    constructor
    · funext v
      rw [e, part_map, part_map]
      exact Prod.ext (congrFun a1 v) (congrFun a2 v)
    · rw [a3, a4, ← part_map true, ← part_map false, ← e]
      refine (sum_parts ?_).symm
      rw [e]
      exact (ae_map_iff (measurable_id.prodMap measurable_endp).aemeasurable (measurable_snd measurableSet_axes)).2 a6

/-- From measurable functions to σ-algebras up to null sets. -/
theorem sigma_same {S T : Type*} [MeasurableSpace S] [MeasurableSpace T] {X : Ω → S} {Y : Ω → T} {Φ : T → S}
    (hΦ : Measurable Φ) (h : ∀ᵐ ω ∂P, X ω = Φ (Y ω)) {A : Set Ω} (hA : MeasurableSet[MeasurableSpace.comap X inferInstance] A) :
    ∃ B, MeasurableSet[MeasurableSpace.comap Y inferInstance] B ∧ A =ᵐ[P] B := by
  obtain ⟨A', hA', rfl⟩ := hA
  refine ⟨Y ⁻¹' (Φ ⁻¹' A'), ⟨_, hΦ hA', rfl⟩, h.mono fun ω hω => propext ?_⟩
  change X ω ∈ A' ↔ Φ (Y ω) ∈ A'
  rw [hω]

lemma iSup_comap_eq {E : Type*} [mE : MeasurableSpace E] (X : ℝ≥0 → Ω → E) :
    (⨆ v, MeasurableSpace.comap (X v) mE) = MeasurableSpace.comap (fun ω v => X v ω) MeasurableSpace.pi := by
  rw [MeasurableSpace.pi, MeasurableSpace.comap_iSup]
  exact iSup_congr fun v => (MeasurableSpace.comap_comp (g := fun ω v => X v ω) (f := fun b : ℝ≥0 → E => b v)).symm

end MoT.S02C9
