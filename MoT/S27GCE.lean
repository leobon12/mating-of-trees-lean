import MoT.S27GCD

/-!
# Piece 27.G4, part E: tools for the comparison

`path_eq`: a good path is determined by its jumps and by almost all passage times of its circles and of its line. `dense_jumps`: in the natural time the jumps
are dense. `mob_diff`: the order of two points under a real Möbius map. `aff_fix`: a regular disk has no affine symmetry.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GC

open MoT.For MoT.Lev MoT.S27F6 MoT.S34J1 QuantumZipper.CA

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {s : Side} {F : Forest γ s} {v : ℝ≥0} {i : ℕ} {G G' : SphereMap} {ℓ : ℝ} {c : ℝ≥0 → Pos}

/-! ## A path from its passage times -/

theorem height_le_of {x x' : ℝ≥0 → ℝ} (hx : IsGoodPath x) {r t : ℝ≥0}
    (hc : ∀ᵐ u ∂volume.restrict (Ioo 0 (jump x r)), circleTime x' r u = circleTime x r u) : height x r t ≤ height x' r t := by
  by_contra! h
  have hrt : r ≤ t := not_lt.1 fun h1 => by rw [height_before h1, height_before h1] at h; exact lt_irrefl _ h
  have hs : Ioo (height x' r t) (height x r t) ⊆ Ioo 0 (jump x r) := Ioo_subset_Ioo (height_nonneg _ _ _) (height_le hx _ _)
  obtain ⟨u, hu, he⟩ := S34J1.ex_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 (ae_restrict_of_ae_restrict_of_subset hs hc)) h
  have h1 := lt_circleTime hx hrt (Ioo_subset_Icc_self (hs hu)) hu.2
  have h2 := circleTime_le hrt hu.1
  rw [he hu] at h2
  exact h2.not_gt h1

theorem lineCoord_le_of {x x' : ℝ≥0 → ℝ} (hx' : IsGoodPath x') {t : ℝ≥0}
    (hl : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), lineTime x' y = lineTime x y) : lineCoord x t ≤ lineCoord x' t := by
  by_contra! h
  have hs : Ioo (lineCoord x' t) (lineCoord x t) ⊆ Ioi 0 := fun y hy => (lineCoord_nonneg hx' t).trans_lt hy.1
  obtain ⟨y, hy, he⟩ := S34J1.ex_of_ae ((ae_restrict_iff' measurableSet_Ioo).1 (ae_restrict_of_ae_restrict_of_subset hs hl)) h
  have h1 := lt_lineTime hx' (show (0 : ℝ) < y from hs hy).le hy.1
  rw [he hy] at h1
  exact (lineTime_le hy.2).not_gt h1

theorem path_eq {x x' : ℝ≥0 → ℝ} (hx : IsGoodPath x) (hx' : IsGoodPath x') (hj : jumps x' = jumps x) (hJ : ∀ r ∈ jumps x, jump x' r = jump x r)
    (hc : ∀ r ∈ jumps x, ∀ᵐ u ∂volume.restrict (Ioo 0 (jump x r)), circleTime x' r u = circleTime x r u)
    (hl : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), lineTime x' y = lineTime x y) : x' = x := by
  funext t
  have h1 : ∀ r ∈ jumps x, height x' r t = height x r t := fun r hr => le_antisymm
    (height_le_of hx' (by rw [hJ r hr]; exact (hc r hr).mono fun u h => h.symm)) (height_le_of hx (hc r hr))
  have h2 : lineCoord x' t = lineCoord x t := le_antisymm (lineCoord_le_of hx (hl.mono fun u h => h.symm)) (lineCoord_le_of hx' hl)
  have h3 := hx.vertical t
  have h4 := hx'.vertical t
  rw [hj] at h4
  rw [show (fun r : jumps x => height x' r t) = fun r : jumps x => height x r t from funext fun r => h1 r r.2] at h4
  have h5 := h3.unique h4
  unfold lineCoord at h2
  linarith

theorem forest_ext {F F' : Forest γ s} (h1 : F'.path = F.path) (h2 : ∀ v ∈ jumps F.path, F'.disk v = F.disk v) : F' = F := by
  have h3 : F'.disk = F.disk := funext fun v => by
    by_cases hv : v ∈ jumps F.path
    · exact h2 v hv
    · rw [F.off v hv, F'.off v (by rw [h1]; exact hv)]
  cases F; cases F'
  subst h1; subst h3; rfl

/-! ## The natural time -/

theorem dense_jumps {F : Forest γ s} (hT : F.Timed) {a b : ℝ≥0} (hab : a < b) : ∃ v ∈ jumps F.path, a < v ∧ v < b := by
  by_contra! hne
  obtain ⟨d, h1, h2⟩ := exists_between hab
  have h3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), F.count δ a = F.count δ d := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    unfold Forest.count
    congr 3
    ext r
    refine ⟨fun h => ⟨h.1.trans h1.le, h.2⟩, fun h => ⟨not_lt.1 fun h4 => ?_, h.2⟩⟩
    exact (hne r (lt_trans hδ h.2) h4).not_gt (h.1.trans_lt h2)
  have h4 := tendsto_nhds_unique ((hT a).congr' h3) (hT d)
  exact h1.ne (NNReal.coe_injective h4)

/-! ## The root -/

/-- At heights whose length is not strictly inside the boundary the circle is at the root. -/
theorem Cell.pole (K : Cell m c F v i G ℓ) {u : ℝ} (h : s.select (Lev.jump F.path v - u) u ≤ 0 ∨ ℓ ≤ s.select (Lev.jump F.path v - u) u) :
    F.onCircle v u = IGBlueprint.pole := by
  unfold Forest.onCircle
  rw [ite_eq_left K.jump, bdryPt_eq]
  refine ite_eq_right fun h1 => ?_
  rcases h with h | h
  · exact h.not_gt h1.1
  · rw [K.loop.mass] at h1
    exact (ENNReal.ofReal_le_ofReal h).not_gt h1.2

/-! ## Möbius maps on the line -/

theorem mob_diff {p q r t x y : ℝ} (hx : r * x + t ≠ 0) (hy : r * y + t ≠ 0) :
    lineMob p q r t y - lineMob p q r t x = (p * t - q * r) * (y - x) / ((r * x + t) * (r * y + t)) := by
  unfold lineMob
  rw [div_sub_div _ _ hy hx, div_eq_div_iff (mul_ne_zero hy hx) (mul_ne_zero hx hy)]; ring

theorem tend_real : Tendsto realPt atTop (𝓝 IGBlueprint.pole) := by
  have h1 : Tendsto (fun x : ℝ => (x : ℂ)) atTop (cocompact ℂ) := by
    rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
    simp only [Complex.norm_real]
    exact tendsto_norm_atTop_atTop
  have h2 : Tendsto (fun z : ℂ => (z : OnePoint ℂ)) (cocompact ℂ) (𝓝 OnePoint.infty) := by
    rw [← coclosedCompact_eq_cocompact]; exact OnePoint.tendsto_coe_infty
  exact h2.comp h1

/-- Two charts which differ by an affine map have the same root. -/
theorem aff_pole {a b : ℝ} (ha : 0 < a) (hG : ContinuousOn G (closure half)) (hG' : ContinuousOn G' (closure half))
    (h : ∀ x : ℝ, G' (realPt x) = G (realPt (a * x + b))) : G' IGBlueprint.pole = G IGBlueprint.pole := by
  have key : ∀ {G : SphereMap}, ContinuousOn G (closure half) → Tendsto (fun x => G (realPt x)) atTop (𝓝 (G IGBlueprint.pole)) := fun {G} hG =>
    (hG _ (line_mem_closure (Or.inl rfl))).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨tend_real,
      Eventually.of_forall fun x => line_mem_closure (Or.inr (mem_range_self x))⟩)
  have h1 : Tendsto (fun x : ℝ => a * x + b) atTop atTop := tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ha)
  exact tendsto_nhds_unique (key hG') (((key hG).comp h1).congr fun x => (h x).symm)

/-- A disk with regular length has no affine symmetry. -/
theorem aff_fix {f : HField} (hN : Nice γ f) (hL : Loop (rootLen γ f) ℓ) {a b : ℝ} (ha : 0 < a) (h : chg γ hWin (affChart a b) f = f) (x : ℝ) :
    a * x + b = x := by
  have h1 := hN.rule a b 0 1 (by linarith)
  rw [← aff_eq, h] at h1
  have h2 : rootLen γ f (Iic x) = (rootLen γ f).map (lineMob 1 (-b) (-0) a) (Iic x) := congrArg (fun ν : Measure ℝ => ν (Iic x)) h1
  rw [Measure.map_apply (lineMob_meas _ _ _ _) measurableSet_Iic] at h2
  have h3 : lineMob 1 (-b) (-0) a ⁻¹' Iic x = Iic (a * x + b) := by
    ext y
    show (1 * y + -b) / (-0 * y + a) ≤ x ↔ y ≤ a * x + b
    rw [show (-0 * y + a : ℝ) = a by ring, div_le_iff₀ ha]
    constructor <;> intro <;> linarith
  rw [h3] at h2
  rcases lt_trichotomy (a * x + b) x with h4 | h4 | h4
  · exact absurd h2 (hL.lt h4).ne'
  · exact h4
  · exact absurd h2 (hL.lt h4).ne

end MoT.S27GC
