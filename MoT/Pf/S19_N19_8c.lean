import IGBlueprint.Lib.N11_4Push
import IGBlueprint.Lib.N13_1FinPull
import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N60_1FinNst
import IGBlueprint.Lib.N60_4FinSuf
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.Lib.N77_4Narrow
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.S36Jordan
import IGBlueprint.S76WeldingData

/-!
# Node 19.N19.8, the bank points in every chord chart

Two chord charts of one block differ by a real Möbius map of the half plane, so the good points of the chart of the piece
give good points of every interval of each ray of every chord chart. `n19_8_banks_of` is the clause (N), with two facts of
19.N19.1 as premises: every component of a half is the set of a piece of the root walls, and the pieces of different
components run along disjoint intervals of each wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT QuantumZipper.CA

/-! ## Möbius maps on the sphere -/

/-- A real Möbius map with positive determinant, on the sphere. -/
lemma exists_sphereMobius {a b c d : ℝ} (hdet : 0 < a * d - b * c) :
    ∃ M : Sph ≃ₜ Sph, (∀ z : ℂ, (c : ℂ) * z + d ≠ 0 → M (pt z) = pt (realMobius a b c d z)) ∧
      ((c = 0 ∧ M pole = pole) ∨
        (c ≠ 0 ∧ M pole = pt ((a / c : ℝ) : ℂ) ∧ M (pt ((-(d / c) : ℝ) : ℂ)) = pole)) := by
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by
      rintro rfl
      simp at hdet
    have had : ((a / d : ℝ) : ℂ) ≠ 0 := by
      refine Complex.ofReal_ne_zero.2 (div_ne_zero ?_ hd)
      rintro rfl
      simp at hdet
    set M : Sph ≃ₜ Sph := ((Homeomorph.mulLeft₀ _ had).onePointCongr).trans
      (IGBlueprint.Lib.SphereRiemann.shiftH ((b / d : ℝ) : ℂ)) with hM
    refine ⟨M, fun z _ => ?_, Or.inl ⟨rfl, rfl⟩⟩
    show pt (((a / d : ℝ) : ℂ) * z + ((b / d : ℝ) : ℂ)) = _
    congr 1
    have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hd
    simp only [realMobius, Complex.ofReal_zero, zero_mul, zero_add]
    push_cast
    field_simp
  · have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
    have hk : ((-(a * d - b * c) / c ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_ne_zero (neg_ne_zero.2 hdet.ne') (pow_ne_zero 2 hc))
    set M : Sph ≃ₜ Sph := (IGBlueprint.Lib.SphereTopology.toPole ((-(d / c) : ℝ) : ℂ)).trans
      (((Homeomorph.mulLeft₀ _ hk).onePointCongr).trans
        (IGBlueprint.Lib.SphereRiemann.shiftH ((a / c : ℝ) : ℂ))) with hM
    have hap : ∀ x : Sph, M x = IGBlueprint.Lib.SphereRiemann.shiftH ((a / c : ℝ) : ℂ)
        ((Homeomorph.mulLeft₀ _ hk).onePointCongr
          (IGBlueprint.Lib.SphereTopology.toPole ((-(d / c) : ℝ) : ℂ) x)) := fun _ => rfl
    have hpole : M pole = pt ((a / c : ℝ) : ℂ) := by
      rw [hap, IGBlueprint.Lib.SphereRiemann.toPole_pole]
      show pt (((-(a * d - b * c) / c ^ 2 : ℝ) : ℂ) * 0 + ((a / c : ℝ) : ℂ)) = _
      rw [mul_zero, zero_add]
    have hself : M (pt ((-(d / c) : ℝ) : ℂ)) = pole := by
      rw [hap, IGBlueprint.Lib.SphereTopology.toPole_self]
      rfl
    refine ⟨M, fun z hz => ?_, Or.inr ⟨hc, hpole, hself⟩⟩
    have hz' : z - ((-(d / c) : ℝ) : ℂ) ≠ 0 := by
      intro h0
      apply hz
      rw [sub_eq_zero] at h0
      rw [h0]
      push_cast
      field_simp
      ring
    rw [hap, IGBlueprint.Lib.SphereTopology.toPole_apply_pt, IGBlueprint.Lib.SphereTopology.invert_pt_of_ne hz']
    show pt (((-(a * d - b * c) / c ^ 2 : ℝ) : ℂ) * (z - ((-(d / c) : ℝ) : ℂ))⁻¹ + ((a / c : ℝ) : ℂ)) = _
    congr 1
    have e1 : z - ((-(d / c) : ℝ) : ℂ) = ((c : ℂ) * z + d) / c := by
      push_cast
      field_simp
      ring
    rw [e1, inv_div]
    unfold realMobius
    push_cast
    field_simp
    ring

/-- The change of chart between two chord charts of one region. -/
structure Change (f g : SphereMap) where
  M : Sph ≃ₜ Sph
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  det : 0 < a * d - b * c
  apply : ∀ z : ℂ, (c : ℂ) * z + d ≠ 0 → M (pt z) = pt (realMobius a b c d z)
  pole_case : (c = 0 ∧ M pole = pole) ∨
    (c ≠ 0 ∧ M pole = pt ((a / c : ℝ) : ℂ) ∧ M (pt ((-(d / c) : ℝ) : ℂ)) = pole)
  maps : MapsTo M (closure half) (closure half)
  eq : EqOn f (g ∘ M) (closure half)

lemma exists_change {f g : SphereMap} {U : Set Sph} {x y x' y' : Sph} (hU : pole ∉ U) (hf : ChordChart f U x y)
    (hg : ChordChart g U x' y') : Nonempty (Change f g) := by
  have h1 := IGBlueprint.Lib.N13_1Fin.cc_conformal hU hf
  have h2 := IGBlueprint.Lib.N13_1Fin.cc_conformal hU hg
  set D : Set ℂ := {w | pt w ∈ U} with hD
  set ψ : ℂ → ℂ := Function.invFunOn (localCoord g) QuantumZipper.H with hψ
  -- the inverse of a chart is holomorphic
  have hDo : IsOpen D := hg.1.1.2.1.1.preimage OnePoint.continuous_coe
  have hψbij : BijOn ψ D QuantumZipper.H := h2.2.invOn_invFunOn.symm.bijOn h2.2.surjOn.mapsTo_invFunOn h2.2.mapsTo
  have hHo : IsOpen QuantumZipper.H := isOpen_lt continuous_const Complex.continuous_im
  have hψd : DifferentiableOn ℂ ψ D := by
    intro w hw
    obtain ⟨z, hz, rfl⟩ := h2.2.surjOn hw
    exact (QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hHo h2.1 h2.2.injOn
      hz).differentiableAt.differentiableWithinAt
  obtain ⟨a, b, c, d, hdet, heq⟩ := exists_realMobius_of_bijOn_H (f := ψ ∘ localCoord f)
    (hψd.comp h1.1 h1.2.mapsTo) (hψbij.comp h1.2)
  obtain ⟨M, hM, hpole⟩ := exists_sphereMobius hdet
  have hden : ∀ z ∈ QuantumZipper.H, (c : ℂ) * z + d ≠ 0 := by
    intro z hz h0
    have him : c * z.im = 0 := by
      have := congrArg Complex.im h0
      simpa using this
    have hc : c = 0 := (mul_eq_zero.1 him).resolve_right (ne_of_gt hz)
    have hd : d = 0 := by
      have := congrArg Complex.re h0
      simpa [hc] using this
    rw [hc, hd] at hdet
    simp at hdet
  have hon : EqOn f (g ∘ M) half := by
    rintro _ ⟨z, hz, rfl⟩
    have hzH : z ∈ QuantumZipper.H := hz
    have hw : localCoord f z ∈ D := h1.2.mapsTo hzH
    have e1 : localCoord g (realMobius a b c d z) = localCoord f z := by
      rw [← heq hzH]
      exact Function.invFunOn_eq (h2.2.surjOn hw)
    have hm : realMobius a b c d z ∈ QuantumZipper.H := by
      rw [← heq hzH]
      exact hψbij.mapsTo hw
    have e2 : M (pt z) = pt (realMobius a b c d z) := hM z (hden z hzH)
    show f (pt z) = g (M (pt z))
    rw [e2, IGBlueprint.Lib.N13_1Fin.cc_pt hU hg hm, e1, ← IGBlueprint.Lib.N13_1Fin.cc_pt hU hf hzH]
  have hmaps : MapsTo M half half := by
    rintro _ ⟨z, hz, rfl⟩
    have hzH : z ∈ QuantumZipper.H := hz
    rw [hM z (hden z hzH)]
    have hm : realMobius a b c d z ∈ QuantumZipper.H := by
      rw [← heq hzH]
      exact hψbij.mapsTo (h1.2.mapsTo hzH)
    exact mem_image_of_mem _ hm
  have hmapsc : MapsTo M (closure half) (closure half) := hmaps.closure M.continuous
  refine ⟨⟨M, a, b, c, d, hdet, hM, hpole, hmapsc, ?_⟩⟩
  exact hon.of_subset_closure hf.1.2 (hg.1.2.comp M.continuous.continuousOn hmapsc) subset_closure le_rfl

/-! ## A ray of one chart in a ray of the other -/

lemma Change.ray {f g : SphereMap} (χ : Change f g) (σ : Side) {r₁ r₂ : ℝ} (h1 : 0 ≤ r₁) (h12 : r₁ < r₂) :
    ∃ (j : Side) (s₁ s₂ y₁ y₂ : ℝ), r₁ ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ r₂ ∧ 0 < y₁ ∧ y₁ < y₂ ∧
      ∀ y ∈ Ioo y₁ y₂, ∃ r ∈ Ioo s₁ s₂, χ.M (realPt (σ.sign * r)) = realPt (j.sign * y) := by
  have hsign : σ.sign ≠ 0 := by cases σ <;> simp [Side.sign]
  -- an interval without the zero and the pole
  have avoid : ∀ (p q : ℝ), (p ≠ 0 ∨ q ≠ 0) → ∀ l u : ℝ, l < u →
      ∃ l' u', l ≤ l' ∧ l' < u' ∧ u' ≤ u ∧ ∀ r ∈ Ioo l' u', p * (σ.sign * r) + q ≠ 0 := by
    intro p q hpq l u hlu
    by_cases hp : p = 0
    · subst hp
      refine ⟨l, u, le_rfl, hlu, le_rfl, fun r _ => ?_⟩
      rw [zero_mul, zero_add]
      exact hpq.resolve_left (fun h => h rfl)
    set r0 : ℝ := -q / p / σ.sign with hr0
    have key : ∀ r, p * (σ.sign * r) + q = 0 → r = r0 := by
      intro r h
      rw [hr0]
      field_simp
      linear_combination h
    by_cases h : r0 ≤ (l + u) / 2
    · refine ⟨(l + u) / 2, u, by linarith, by linarith, le_rfl, fun r hr h0 => ?_⟩
      have := key r h0
      linarith [hr.1]
    · refine ⟨l, (l + u) / 2, le_rfl, by linarith, by linarith, fun r hr h0 => ?_⟩
      have := key r h0
      linarith [hr.2, not_le.1 h]
  have hcd : χ.c ≠ 0 ∨ χ.d ≠ 0 := by
    by_contra h
    push Not at h
    have := χ.det
    rw [h.1, h.2] at this
    simp at this
  have hab : χ.a ≠ 0 ∨ χ.b ≠ 0 := by
    by_contra h
    push Not at h
    have := χ.det
    rw [h.1, h.2] at this
    simp at this
  obtain ⟨l, u, hl, hlu, hu, hden⟩ := avoid _ _ hcd r₁ r₂ h12
  obtain ⟨l', u', hl', hlu', hu', hnum⟩ := avoid _ _ hab l u hlu
  set m : ℝ → ℝ := fun r => (χ.a * (σ.sign * r) + χ.b) / (χ.c * (σ.sign * r) + χ.d) with hm
  have hden' : ∀ r ∈ Ioo l' u', χ.c * (σ.sign * r) + χ.d ≠ 0 := fun r hr => hden r ⟨hl'.trans_lt hr.1, hr.2.trans_le hu'⟩
  have hmne : ∀ r ∈ Ioo l' u', m r ≠ 0 := fun r hr => div_ne_zero (hnum r hr) (hden' r hr)
  have hmc : ContinuousOn m (Ioo l' u') := by
    refine ContinuousOn.div ?_ ?_ hden' <;> fun_prop
  have hM : ∀ r ∈ Ioo l' u', χ.M (realPt (σ.sign * r)) = realPt (m r) := by
    intro r hr
    have hz : (χ.c : ℂ) * ((σ.sign * r : ℝ) : ℂ) + χ.d ≠ 0 := by exact_mod_cast hden' r hr
    show χ.M (pt _) = pt _
    rw [χ.apply _ hz]
    congr 1
    simp only [realMobius, hm]
    push_cast
    ring
  -- two points with different values
  set p : ℝ := l' + (u' - l') / 3 with hp
  set q : ℝ := l' + 2 * ((u' - l') / 3) with hq
  have hpI : p ∈ Ioo l' u' := ⟨by rw [hp]; linarith, by rw [hp]; linarith⟩
  have hqI : q ∈ Ioo l' u' := ⟨by rw [hq]; linarith, by rw [hq]; linarith⟩
  have hpq : p < q := by rw [hp, hq]; linarith
  have hIcc : Icc p q ⊆ Ioo l' u' := fun r hr => ⟨hpI.1.trans_le hr.1, hr.2.trans_lt hqI.2⟩
  have hmpq : m p ≠ m q := by
    intro h
    have e := h
    simp only [hm] at e
    rw [div_eq_div_iff (hden' p hpI) (hden' q hqI)] at e
    have : (χ.a * χ.d - χ.b * χ.c) * (σ.sign * (p - q)) = 0 := by linear_combination e
    rcases mul_eq_zero.1 this with h0 | h0
    · exact χ.det.ne' h0
    rcases mul_eq_zero.1 h0 with h0 | h0
    · exact hsign h0
    · exact hpq.ne (sub_eq_zero.1 h0)
  -- the sign of the values
  have hsame : ∀ r ∈ Icc p q, 0 < m p → 0 < m r := by
    intro r hr h0
    by_contra hneg
    have : (0 : ℝ) ∈ uIcc (m p) (m r) := mem_uIcc.2 (Or.inr ⟨not_lt.1 hneg, h0.le⟩)
    obtain ⟨t, ht, h⟩ := intermediate_value_uIcc (hmc.mono ((uIcc_subset_Icc (left_mem_Icc.2 hpq.le) hr).trans hIcc)) this
    exact hmne t (hIcc (uIcc_subset_Icc (left_mem_Icc.2 hpq.le) hr ht)) h
  have hsame' : ∀ r ∈ Icc p q, m p < 0 → m r < 0 := by
    intro r hr h0
    by_contra hneg
    have : (0 : ℝ) ∈ uIcc (m p) (m r) := mem_uIcc.2 (Or.inl ⟨h0.le, not_lt.1 hneg⟩)
    obtain ⟨t, ht, h⟩ := intermediate_value_uIcc (hmc.mono ((uIcc_subset_Icc (left_mem_Icc.2 hpq.le) hr).trans hIcc)) this
    exact hmne t (hIcc (uIcc_subset_Icc (left_mem_Icc.2 hpq.le) hr ht)) h
  obtain ⟨j, hj⟩ : ∃ j : Side, ∀ r ∈ Icc p q, 0 < j.sign * m r := by
    rcases lt_or_gt_of_ne (hmne p hpI) with h | h
    · exact ⟨.left, fun r hr => by
        have := hsame' r hr h
        simp only [Side.sign, neg_one_mul]
        linarith⟩
    · exact ⟨.right, fun r hr => by
        have := hsame r hr h
        simpa only [Side.sign, one_mul] using this⟩
  have hjs : j.sign * j.sign = 1 := by cases j <;> simp [Side.sign]
  set y₁ := min (j.sign * m p) (j.sign * m q) with hy1
  set y₂ := max (j.sign * m p) (j.sign * m q) with hy2
  have hlt : y₁ < y₂ := by
    refine min_lt_max.2 fun h => hmpq ?_
    have := congrArg (fun t => j.sign * t) h
    simpa only [← mul_assoc, hjs, one_mul] using this
  refine ⟨j, p, q, y₁, y₂, hl.trans (hl'.trans hpI.1.le), hpq, hqI.2.le.trans (hu'.trans hu),
    lt_min (hj p (left_mem_Icc.2 hpq.le)) (hj q (right_mem_Icc.2 hpq.le)), hlt, fun y hy => ?_⟩
  have hc : ContinuousOn (fun r => j.sign * m r) (uIcc p q) := by
    rw [uIcc_of_le hpq.le]
    exact continuousOn_const.mul (hmc.mono hIcc)
  have hy' : y ∈ uIcc (j.sign * m p) (j.sign * m q) := Ioo_subset_Icc_self hy
  obtain ⟨r, hr, hry⟩ := intermediate_value_uIcc hc hy'
  rw [uIcc_of_le hpq.le] at hr
  have hrp : r ≠ p := by
    rintro rfl
    change j.sign * m p = y at hry
    rw [← hry] at hy
    rcases le_total (j.sign * m p) (j.sign * m q) with h | h
    · rw [hy1, min_eq_left h] at hy
      exact lt_irrefl _ hy.1
    · rw [hy2, max_eq_left h] at hy
      exact lt_irrefl _ hy.2
  have hrq : r ≠ q := by
    rintro rfl
    change j.sign * m q = y at hry
    rw [← hry] at hy
    rcases le_total (j.sign * m p) (j.sign * m q) with h | h
    · rw [hy2, max_eq_right h] at hy
      exact lt_irrefl _ hy.2
    · rw [hy1, min_eq_right h] at hy
      exact lt_irrefl _ hy.1
  refine ⟨r, ⟨lt_of_le_of_ne hr.1 hrp.symm, lt_of_le_of_ne hr.2 hrq⟩, ?_⟩
  rw [hM r (hIcc hr)]
  congr 1
  change j.sign * m r = y at hry
  rw [← hry, ← mul_assoc, hjs, one_mul]

end MoT.Pf.S19_N19_8
