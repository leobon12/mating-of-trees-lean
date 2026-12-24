import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S53Dual
import IGBlueprint.S60Lap
import MoT.S14LRB
import MoT.Sec26Disk
import MoT.S14LRDef
import MoT.S27OCG

/-!
# DMS 1.14, reflection, part C: from the coordinates to the surfaces, and the boundary of a mirrored disk (deterministic)

`same_of_link`: from maps of the coordinates to equality of beaded surfaces. `bp_anti`: the boundary of a mirrored disk is run the other way round.
`rootLen_mirror`: its boundary length. Used in part E (`mirror_same`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.Lev MoT.S13X MoT.S27F6 MoT.S27OC MoT.S34J1
open QuantumZipper.CA (realMobius)

variable {γ : ℝ} {r r' : RawChain HField} {F F' : Forests γ} {s : Side}

/-! ## From the coordinates to the surfaces -/

/-- The surface with other charts and fields. -/
def tw (ρ : ℂ → ℂ) (g : HField → HField) (A : Beaded) : Beaded where
  X := A.X
  top := A.top
  ι := A.ι
  chart i z := A.chart i (ρ z)
  field i := g (A.field i)
  mark := A.mark

theorem same_of_link {e : Occ r ≃ Occ r'} {β : Occ r → Sph ≃ₜ Sph} {σ : Side → Side} {δ : Side → ℝ≥0 → Sph ≃ₜ Sph} (L : Link γ r r' F F' e β σ δ)
    {ρ : ℂ → ℂ} {g : HField → HField} (hρ : MapsTo ρ (points hWin) (points hWin))
    (hb : ∀ i, ∃ ψ, ConfOnto ψ hWin hWin ∧ g (fieldAt r i.1) = chg γ hWin ψ (fieldAt r' (e i).1) ∧ ∀ z ∈ points hWin, β i (pt (ρ z)) = pt (ψ z))
    (hd : ∀ s (G : Forest γ s) (G' : Forest γ (σ s)), F s = some G → F' (σ s) = some G' → ∀ v ∈ jumps G.path, ∃ ψ, ConfOnto ψ hWin hWin ∧
      g (G.disk v).rep = chg γ hWin ψ (G'.disk v).rep ∧ ∀ z ∈ points hWin, δ (σ s) v (pt (ρ z)) = pt (ψ z)) :
    SameBeaded γ (tw ρ g (glued γ r F)) (glued γ r' F') := by
  obtain ⟨Φ, hΦ⟩ := L.homeo
  have hq : ∀ q : Side × ℝ≥0, q.2 ∈ (F q.1).elim ∅ (fun G => jumps G.path) ↔ q.2 ∈ (F' (σ q.1)).elim ∅ fun G => jumps G.path := by
    rintro ⟨s, v⟩
    cases h : F s with
    | none =>
      have h1 := L.some s
      rw [h] at h1
      have h2 : F' (σ s) = none := Option.not_isSome_iff_eq_none.1 (by rw [h1]; simp)
      rw [show F' (σ (s, v).1) = none from h2]; rfl
    | some G =>
      obtain ⟨G', h'⟩ := L.exists_forest h
      rw [show F' (σ (s, v).1) = some G' from h']
      show v ∈ jumps G.path ↔ v ∈ jumps G'.path
      rw [(L.forest s _ G G' rfl h h').1]
  let τ : Side × ℝ≥0 ≃ Side × ℝ≥0 := (Function.Involutive.toPerm σ L.invol).prodCongr (Equiv.refl _)
  let E : Ix γ r F ≃ Ix γ r' F' := Equiv.sumCongr e (τ.subtypeEquiv hq)
  refine ⟨Φ, E, Subtype.ext ((hΦ _).trans L.origin), ?_⟩
  rintro (i | q)
  · obtain ⟨ψ, h1, h2, h3⟩ := hb i
    refine ⟨ψ, h1, h2, fun z hz => Subtype.ext ((hΦ _).trans ?_)⟩
    have k1 : (cht γ r F (.inl i) (ρ z)).1 = beadPt r i (pt (ρ z)) := chart_bead i (hρ hz)
    have k2 : (cht γ r' F' (.inl (e i)) (ψ z)).1 = beadPt r' (e i) (pt (ψ z)) := chart_bead (e i) (h1.2.mapsTo hz)
    exact (congrArg _ k1).trans ((L.beadPt i _).trans ((congrArg _ (h3 z hz)).trans k2.symm))
  · obtain ⟨G, hG, hv⟩ := jump_of q
    obtain ⟨G', hG'⟩ := L.exists_forest hG
    obtain ⟨ψ, h1, h2, h3⟩ := hd _ G G' hG hG' _ hv
    refine ⟨ψ, h1, ?_, fun z hz => Subtype.ext ((hΦ _).trans ?_)⟩
    · show g ((F q.1.1).elim 0 fun G => (G.disk q.1.2).rep) = chg γ hWin ψ ((F' (σ q.1.1)).elim 0 fun G => (G.disk q.1.2).rep)
      rw [hG, hG']; exact h2
    · have k1 : (cht γ r F (.inr q) (ρ z)).1 = diskPt γ r G q.1.2 (pt (ρ z)) := chart_disk q hG (hρ hz)
      have k2 : (cht γ r' F' (.inr (τ.subtypeEquiv hq q)) (ψ z)).1 = diskPt γ r' G' q.1.2 (pt (ψ z)) :=
        chart_disk (F := F') (τ.subtypeEquiv hq q) hG' (h1.2.mapsTo hz)
      exact (congrArg _ k1).trans ((L.diskPt hG hG' _ _).trans ((congrArg _ (h3 z hz)).trans k2.symm))

/-! ## The boundary of a mirrored disk -/

/-- `x ↦ -(x + b)/a`. -/
def anti (a b x : ℝ) : ℝ := -((x + b) / a)

/-- `z ↦ -z̄` and then `z ↦ (z - b)/a`, on the plane. -/
def antiC (a b : ℝ) (ha : 0 < a) : ℂ ≃ₜ ℂ where
  toFun z := affChart a⁻¹ (-(b / a)) (sg z)
  invFun z := sg (affChart a b z)
  left_inv z := by simp only [S35S4B.aff_inv b ha, sg_sg]
  right_inv z := by simp only [sg_sg, S35S4B.aff_inv' b ha]
  continuous_toFun := by unfold affChart; exact (continuous_const.mul sg_cont).add continuous_const
  continuous_invFun := sg_cont.comp (by unfold affChart; fun_prop)

/-- The same on the sphere. -/
def antiS (a b : ℝ) (ha : 0 < a) : Sph ≃ₜ Sph := (antiC a b ha).onePointCongr

theorem antiS_pole {a b : ℝ} (ha : 0 < a) : antiS a b ha pole = pole := rfl
theorem antiS_pt {a b : ℝ} (ha : 0 < a) (z : ℂ) : antiS a b ha (pt z) = pt (affChart a⁻¹ (-(b / a)) (sg z)) := rfl

theorem antiS_real {a b : ℝ} (ha : 0 < a) (x : ℝ) : antiS a b ha (realPt x) = realPt (anti a b x) := by
  refine (antiS_pt ha _).trans ?_
  rw [sg_real, S35S4B.aff_real]
  show pt _ = pt _
  congr 2; unfold anti; field_simp; ring

theorem half_antiS {a b : ℝ} (ha : 0 < a) : Half (antiS a b ha) ∧ Half (antiS a b ha).symm := by
  have k1 : ∀ z, (affChart a⁻¹ (-(b / a)) (sg z)).im = a⁻¹ * z.im := fun z => by rw [S35S4B.aff_im, sg_im]
  have k2 : ∀ z, (sg (affChart a b z)).im = a * z.im := fun z => by rw [sg_im, S35S4B.aff_im]
  have hi := inv_pos.2 ha
  exact ⟨⟨rfl, fun z hz => ⟨_, by rw [k1]; positivity, antiS_pt ha z⟩, fun z hz => ⟨_, by rw [k1]; positivity, antiS_pt ha z⟩⟩,
    ⟨rfl, fun z hz => ⟨sg (affChart a b z), by rw [k2]; positivity, rfl⟩, fun z hz => ⟨sg (affChart a b z), by rw [k2]; positivity, rfl⟩⟩⟩

theorem anti_le {a b x y : ℝ} (ha : 0 < a) : anti a b x ≤ anti a b y ↔ y ≤ x := by
  unfold anti; rw [neg_le_neg_iff, div_le_div_iff_of_pos_right ha, add_le_add_iff_right]

theorem anti_cont (a b : ℝ) : Continuous (anti a b) := by unfold anti; fun_prop

theorem anti_surj {a : ℝ} (b : ℝ) (ha : 0 < a) (y : ℝ) : anti a b (-(a * y) - b) = y := by unfold anti; field_simp; ring

theorem anti_loop {ν : Measure ℝ} {l a : ℝ} (H : Loop ν l) (b : ℝ) (ha : 0 < a) : Loop (ν.map (anti a b)) l := by
  have hm := (anti_cont a b).measurable
  refine ⟨H.pos, by rw [Measure.map_apply hm .univ, preimage_univ, H.mass], fun y => ?_, fun B _ ho ⟨y, hy⟩ => ?_⟩
  · rw [Measure.map_apply hm (measurableSet_singleton y)]
    refine measure_mono_null (fun x hx => ?_) (H.diffuse.1 (-(a * y) - b))
    have h1 : anti a b x = anti a b (-(a * y) - b) := (show anti a b x = y from hx).trans (anti_surj b ha y).symm
    exact le_antisymm ((anti_le ha).1 h1.ge) ((anti_le ha).1 h1.le)
  · rw [Measure.map_apply hm ho.measurableSet]
    exact H.open_pos (ho.preimage (anti_cont a b)) ⟨_, by rw [mem_preimage, anti_surj b ha]; exact hy⟩

theorem anti_cdf {ν : Measure ℝ} {l a : ℝ} (H : Loop ν l) (b : ℝ) (ha : 0 < a) (x : ℝ) : cdf (ν.map (anti a b)) (anti a b x) = l - cdf ν x := by
  have := H.finite
  have e1 : anti a b ⁻¹' Iic (anti a b x) = Ici x := by ext y; exact anti_le ha
  have e2 : ν (Iio x) = ν (Iic x) := by
    refine le_antisymm (measure_mono Iio_subset_Iic_self) ?_
    rw [← Iio_union_right]
    exact (measure_union_le _ _).trans (by rw [H.diffuse.1, add_zero])
  unfold cdf
  rw [Measure.map_apply (anti_cont a b).measurable measurableSet_Iic, e1, ← compl_Iio, measure_compl measurableSet_Iio (H.fin _), e2, H.mass,
    ENNReal.toReal_sub_of_le (by rw [← H.mass]; exact measure_mono (subset_univ _)) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal H.pos.le]

/-- **The boundary of the mirrored disk is run the other way round.** -/
theorem bp_anti {ν : Measure ℝ} {l a b : ℝ} (H : Loop ν l) (ha : 0 < a) (w : ℝ) : bp (ν.map (anti a b)) (l - w) = antiS a b ha (bp ν w) := by
  have H' := anti_loop H b ha
  by_cases h1 : w ≤ 0
  · have e1 : bp ν w = pole := ite_eq_right fun h => h1.not_gt h.1
    have e2 : bp (ν.map (anti a b)) (l - w) = pole := ite_eq_right fun h => by
      have h2 := h.2
      rw [H'.mass, ENNReal.ofReal_lt_ofReal_iff H.pos] at h2; linarith
    rw [e1, e2, antiS_pole]
  by_cases h2 : l ≤ w
  · have e1 : bp ν w = pole := ite_eq_right fun h => by
      have h2 := h.2
      rw [H.mass, ENNReal.ofReal_lt_ofReal_iff H.pos] at h2; linarith
    have e2 : bp (ν.map (anti a b)) (l - w) = pole := ite_eq_right fun h => by linarith [h.1]
    rw [e1, e2, antiS_pole]
  obtain ⟨x, hx⟩ := H.exists_cdf ⟨not_le.1 h1, not_le.1 h2⟩
  rw [← hx, ← anti_cdf H b ha, H'.bp_cdf, H.bp_cdf, antiS_real]

theorem mobius_aff (a b : ℝ) : affChart a b = realMobius a b 0 1 := by
  funext z; simp [affChart, realMobius]

/-- The length of the mirrored disk, in any chart. -/
theorem rootLen_mirror (hγ : γ ∈ Ioo 0 2) {h : HField} (H : Full2 γ h) {a : ℝ} (b : ℝ) (ha : 0 < a) :
    rootLen γ (chg γ hWin (affChart a b) (Anc.flip h)) = (rootLen γ h).map (anti a b) := by
  have h1 := (H.nice hγ).rule a (-b) 0 1 (by linarith)
  rw [← mobius_aff] at h1
  have h2 := flip_aff (γ := γ) (-b) ha h
  rw [neg_neg] at h2
  rw [← h2, Sec26Disk.rootLen_flip, h1, Measure.map_map (MeasurableEquiv.neg ℝ).measurable (lineMob_meas _ _ _ _)]
  congr 1
  funext x
  show -((1 * x + -(-b)) / (-0 * x + a)) = anti a b x
  unfold anti; simp

end MoT.S14LR
