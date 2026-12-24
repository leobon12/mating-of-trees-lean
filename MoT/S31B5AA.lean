import MoT.ZipCut

/-!
# Piece 31.B5a, part A: two general lemmas

* `dilation_of_seq`: an automorphism of `ℍ` which sends a sequence going to `0` to such a sequence, and a sequence going to `∞` to such a
  sequence, is a dilation.
* `path_time`: two chords in capacity time which differ by a dilation and a change of time are the same curve up to the dilation.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S31B5A

/-- An automorphism of the half-plane which fixes `0` and `∞` along sequences is a dilation. -/
theorem dilation_of_seq {φ : ℂ → ℂ} (hd : DifferentiableOn ℂ φ IGBlueprint.H) (hb : BijOn φ IGBlueprint.H IGBlueprint.H)
    {p r : ℕ → ℂ} (hp : ∀ n, p n ∈ IGBlueprint.H) (hr : ∀ n, r n ∈ IGBlueprint.H) (p0 : Tendsto p atTop (𝓝 0))
    (p1 : Tendsto (fun n => φ (p n)) atTop (𝓝 0)) (r0 : Tendsto r atTop (Bornology.cobounded ℂ))
    (r1 : Tendsto (fun n => φ (r n)) atTop (Bornology.cobounded ℂ)) :
    ∃ a : ℝ, 0 < a ∧ ∀ z ∈ IGBlueprint.H, φ z = a * z := by
  obtain ⟨a, b, c, d, hdet, hE⟩ := QuantumZipper.CA.exists_realMobius_of_bijOn_H hd hb
  have hc : c = 0 := by
    by_contra hc
    have hi : Tendsto (fun n => (r n)⁻¹) atTop (𝓝 0) := tendsto_inv₀_cobounded.comp r0
    have hq : Tendsto (fun n => ((a : ℂ) + b * (r n)⁻¹) / ((c : ℂ) + d * (r n)⁻¹)) atTop
        (𝓝 (((a : ℂ) + b * 0) / ((c : ℂ) + d * 0))) :=
      ((hi.const_mul _).const_add _).div ((hi.const_mul _).const_add _)
        (by simpa using (show (c : ℂ) ≠ 0 by exact_mod_cast hc))
    have h1 : Tendsto (fun n => φ (r n)) atTop (𝓝 (((a : ℂ) + b * 0) / ((c : ℂ) + d * 0))) := by
      refine hq.congr fun n => ?_
      have hw0 : r n ≠ 0 := fun h => by
        have : (0 : ℝ) < (r n).im := hr n
        rw [h] at this; simp at this
      have hden := QuantumZipper.CA.realMobius_denom_ne_zero hdet (hr n)
      rw [hE (hr n), QuantumZipper.CA.realMobius]
      field_simp
    exact not_tendsto_atTop_of_tendsto_nhds h1.norm (tendsto_norm_cobounded_atTop.comp r1)
  subst hc
  have had : 0 < a * d := by simpa using hdet
  have hd0 : d ≠ 0 := by rintro rfl; simp at had
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd0
  have hE' : ∀ z ∈ IGBlueprint.H, φ z = (a * z + b) / d := fun z hz => by
    rw [hE hz, QuantumZipper.CA.realMobius]; simp
  have hb0 : (b : ℂ) = 0 := by
    have h1 : Tendsto (fun n => φ (p n)) atTop (𝓝 (((a : ℂ) * 0 + b) / d)) :=
      (((p0.const_mul _).add_const _).div_const _).congr fun n => (hE' _ (hp n)).symm
    have h2 := tendsto_nhds_unique h1 p1
    rw [mul_zero, zero_add, div_eq_zero_iff] at h2
    exact h2.resolve_right hd'
  refine ⟨a / d, ?_, fun z hz => ?_⟩
  · have : a / d = a * d / (d * d) := by field_simp
    rw [this]; exact div_pos had (mul_self_pos.2 hd0)
  · rw [hE' z hz, hb0, Complex.ofReal_div]; field_simp; ring

open IGBlueprint.Lib.N36_2Fin (usr usr_mem) in
/-- Two chords in capacity time, one a dilation of the other up to a change of time, as curves. -/
theorem path_time {α β : Stage} {c d : Curve} (hα : Zip.Drives α c) (hβ : Zip.Drives β d) (ψ : ℝ≥0 ≃o ℝ≥0) {a : ℂ} (ha : a ≠ 0)
    (h : ∀ t, β.η (ψ t) = a * α.η t) : c = d.map (atInfinity (mulChart a⁻¹)) := by
  have hgc : Continuous (atInfinity (mulChart a⁻¹)) := continuous_mulSph (inv_ne_zero ha)
  have hF : ContinuousOn β.fromTime unitInterval :=
    Lib.PathMeasurable.fromTime_continuousOn_good (Lib.PathMeasurable.good_of_generated hβ.gen)
  have one : ∀ {σ : Stage}, σ.life = ⊤ → σ.fromTime 1 = pole := fun hl => by
    unfold Stage.fromTime Stage.endPoint
    rw [ite_eq_right (lt_irrefl _), ite_eq_left hl]
  rw [← hα.path, ← hβ.path]
  show Curve.ofFun α.fromTime = (Curve.ofFun β.fromTime).map _
  rw [Lib.N5_2.map_ofFun hF hgc]
  have key : ∀ x : ℝ≥0, ((usr x) / (1 - usr x)).toNNReal = x := fun x => by
    rw [Lib.N36_2Fin.usr_inv x.coe_nonneg, Real.toNNReal_coe]
  have m : ∀ x : ℝ≥0, usr x ∈ unitInterval ∧ usr x < 1 := fun x => usr_mem x.coe_nonneg
  let φ : ℝ → ℝ := fun u => if u < 1 then usr (ψ (u / (1 - u)).toNNReal) else 1
  have hφ : ∀ x : ℝ≥0, φ (usr x) = usr (ψ x) := fun x => by
    show (if usr x < 1 then usr (ψ ((usr x) / (1 - usr x)).toNNReal) else 1) = _
    rw [ite_eq_left (m x).2, key]
  have hφ1 : φ 1 = 1 := ite_eq_right (lt_irrefl _)
  have cases : ∀ u ∈ Icc (0 : ℝ) 1, u = 1 ∨ ∃ x : ℝ≥0, usr x = u := fun u hu =>
    hu.2.eq_or_lt.imp id fun h1 => Lib.N53_2Fin.usr_surj hu h1
  refine Lib.N62_7Fin.ofFun_reparam (φ := φ) (hgc.comp_continuousOn hF) ⟨fun u hu v hv huv => ?_, fun u hu => ?_, fun v hv => ?_⟩ fun u hu => ?_
  · rcases cases v hv with rfl | ⟨y, rfl⟩
    · rw [hφ1]
      rcases cases u hu with rfl | ⟨x, rfl⟩
      · exact hφ1.le
      · rw [hφ]; exact (m _).2.le
    · rcases cases u hu with rfl | ⟨x, rfl⟩
      · exact absurd huv (not_le.2 (m y).2)
      · rw [hφ, hφ]
        refine Lib.N53_2Fin.usr_le (ψ.monotone ?_)
        by_contra hlt
        exact absurd huv (not_le.2 (Lib.N36_2Fin.usr_lt y.coe_nonneg (by exact_mod_cast not_le.1 hlt)))
  · rcases cases u hu with rfl | ⟨x, rfl⟩
    · rw [hφ1]; exact ⟨zero_le_one, le_rfl⟩
    · rw [hφ]; exact (m _).1
  · rcases cases v hv with rfl | ⟨y, rfl⟩
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, hφ1⟩
    · exact ⟨usr (ψ.symm y), (m _).1, by rw [hφ, ψ.apply_symm_apply]⟩
  · rcases cases u hu with rfl | ⟨x, rfl⟩
    · rw [hφ1]
      show atInfinity _ (β.fromTime 1) = α.fromTime 1
      rw [one hβ.life, one hα.life]; rfl
    · rw [hφ]
      show atInfinity _ (β.fromTime (usr (ψ x))) = α.fromTime (usr x)
      rw [Lib.N53_2Fin.from_usr, Lib.N53_2Fin.from_usr, h]
      exact congrArg pt (inv_mul_cancel_left₀ ha _)

end MoT.S31B5A
