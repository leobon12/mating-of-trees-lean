import MoT.S14LRC
import MoT.S27WFDef

/-!
# DMS 1.14, reflection, part F: the mirror image depends on the surface only (deterministic)

`same_presentation`: two lists of fields which present the same chain of beads give the same glued space. `same_of_mk`: two well-formed records with the same
class in `FSurf` have the same glued space, whatever the lists. Hence `IsReflection` is a partial function (`IsReflection.unique`) and an involution
(`IsReflection.symm`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical Pointwise

namespace MoT.S14LR

open MoT.For MoT.Lev MoT.S13X MoT.S27OC

variable {γ : ℝ} {r r' : RawChain HField} {F F' : Forests γ} {s : Side}

/-! ## Two lists of the same chain -/

/-- The dilation `z ↦ a z` of the sphere. -/
def dilS (a : ℝ) (ha : 0 < a) : Sph ≃ₜ Sph := S16RB.mulHomeo (b := (a : ℂ)) (by exact_mod_cast ha.ne')

theorem dilS_pt {a : ℝ} (ha : 0 < a) (z : ℂ) : dilS a ha (pt z) = pt ((a : ℂ) * z) := rfl
theorem dilS_pole {a : ℝ} (ha : 0 < a) : dilS a ha pole = pole := rfl
theorem dilS_real {a : ℝ} (ha : 0 < a) (x : ℝ) : dilS a ha (realPt x) = realPt (a * x) := S16RB.mul_real a x

theorem half_dilS' {a : ℝ} (ha : 0 < a) : Half (dilS a ha) :=
  ⟨rfl, fun z hz => ⟨(a : ℂ) * z, by rw [Complex.im_ofReal_mul]; exact mul_pos ha hz, rfl⟩,
    fun z hz => ⟨(a : ℂ) * z, by rw [Complex.im_ofReal_mul]; exact mul_nonneg ha.le hz, rfl⟩⟩

theorem same_presentation (H : Good γ r) (h : plainBeads γ r = plainBeads γ r') (F : Forests γ) :
    SameBeaded γ (glued γ r F) (glued γ r' F) := by
  obtain ⟨e, h1, h2⟩ := S16C3B.sameBeads h
  choose a ha hf using h1
  have hT : ∀ m t, bankTotal γ (fieldAt r' (e m)) t = bankTotal γ (fieldAt r m) t := fun m t => by
    rw [hf m, (H.bead m m.2).len.total (ha m)]
  have hB : ∀ (m : Occ r) t, S29N3B.before γ r' t (e m) = S29N3B.before γ r t m := fun m t => by
    unfold S29N3B.before
    rw [tsum_occ, tsum_occ, ← e.tsum_eq]
    refine tsum_congr fun j => ?_
    rw [hT]
    simp only [h2]
  have hP : ∀ (m : Occ r) t x, bankPos γ r' t (e m) x = bankPos γ r t m (a m * x) := fun m t x => by
    show S29N3B.before γ r' t (e m) + bankLen γ (fieldAt r' (e m)) t (Ioc 0 x) = S29N3B.before γ r t m + bankLen γ (fieldAt r m) t (Ioc 0 (a m * x))
    rw [hB, hf m, (H.bead m m.2).len.initial (ha m)]
  have hbank : ∀ t y (i : Occ r), bankVec γ r' t y (e i).1 = dilS (a i)⁻¹ (inv_pos.2 (ha i)) (bankVec γ r t y i.1) := fun t y i => by
    have ha' := inv_pos.2 (ha i)
    have hs : {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ r t i (a i * x)} = (a i)⁻¹ • {x | 0 < x ∧ ENNReal.ofReal y ≤ bankPos γ r t i x} := by
      ext x
      rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha'.ne', inv_inv, smul_eq_mul]
      exact and_congr_left fun _ => (mul_pos_iff_of_pos_left (ha i)).symm
    have hx : (∃ x > 0, ENNReal.ofReal y ≤ bankPos γ r t i (a i * x)) ↔ ∃ x > 0, ENNReal.ofReal y ≤ bankPos γ r t i x :=
      ⟨fun ⟨x, h0, h⟩ => ⟨_, mul_pos (ha i) h0, h⟩, fun ⟨x, h0, h⟩ => ⟨(a i)⁻¹ * x, mul_pos ha' h0, by rwa [mul_inv_cancel_left₀ (ha i).ne']⟩⟩
    unfold bankVec
    simp only [hP, mul_zero, (e i).2, i.2, ite_true, hx, hs, Real.sInf_smul_of_nonneg ha'.le, smul_eq_mul]
    split_ifs
    · rw [dilS_pt, mul_zero]
    · rw [dilS_real]; congr 1; ring
    · rfl
  have L : Link γ r r' F F e (fun i => dilS (a i)⁻¹ (inv_pos.2 (ha i))) id fun _ _ => Homeomorph.refl _ :=
    { half := fun i => ⟨half_dilS' _, by
        have h1 : (dilS (a i)⁻¹ (inv_pos.2 (ha i))).symm = dilS (a i) (ha i) := by
          ext1 w
          rw [Homeomorph.symm_apply_eq]
          induction w using OnePoint.rec with
          | infty => rfl
          | coe z =>
            show pt z = pt (((a i)⁻¹ : ℝ) * ((a i : ℂ) * z))
            rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (by exact_mod_cast (ha i).ne')]
        rw [h1]; exact half_dilS' _⟩
      zero := fun i => by rw [dilS_pt, mul_zero]
      ord := h2
      bank := hbank
      invol := fun _ => rfl
      opp := fun _ => rfl
      disk := fun _ _ => ⟨⟨rfl, fun z hz => ⟨z, hz, rfl⟩, fun z hz => ⟨z, hz, rfl⟩⟩, ⟨rfl, fun z hz => ⟨z, hz, rfl⟩, fun z hz => ⟨z, hz, rfl⟩⟩⟩
      some := fun _ => rfl
      forest := fun s s' G G' hs hG hG' => by
        obtain rfl : s' = s := hs
        obtain rfl := Option.some.inj (hG.symm.trans hG')
        exact ⟨rfl, fun _ _ => rfl⟩ }
  refine same_of_link (ρ := id) (g := id) L (fun z hz => hz) (fun i => ⟨affChart (a i)⁻¹ (-(0 / a i)), S35S4B.confOnto_aff _ (inv_pos.2 (ha i)), ?_, fun z _ => ?_⟩)
    fun t K K' hK hK' v _ => ⟨id, confOnto_id, ?_, fun _ _ => rfl⟩
  · refine S35S4B.same_symm (ha i) ?_
    rw [hf i]; congr 1; funext z; simp [affChart, mulChart]
  · rw [id, dilS_pt]; simp [affChart]
  · obtain rfl := Option.some.inj (hK.symm.trans hK')
    exact (chg_id γ _).symm

/-- Two lists which present the background of a well-formed record give the same glued space. -/
theorem WF_same {R : Rec γ} (hR : WellFormed R) (h : plainBeads γ r = R.1) (h' : plainBeads γ r' = R.1) : SameBeaded γ (glued γ r R.2) (glued γ r' R.2) := by
  rcases hR.chain with h0 | ⟨r₀, h1, h2⟩
  · rw [S27OA.bare_of (h.trans h0), S27OA.bare_of (h'.trans h0)]; exact .refl _ _
  · exact same_presentation ((S27WF.chain_iff.1 h2).same (h1.trans h.symm)) (h.trans h'.symm) _

/-! ## Equality in `FSurf` -/

/-- Well-formed records with the same class have the same glued space, for all lists. -/
theorem same_of_mk {R R' : Rec γ} (hR : WellFormed R) (h : FSurf.mk R = FSurf.mk R') (hr : plainBeads γ r = R.1) (hr' : plainBeads γ r' = R'.1) :
    SameBeaded γ (glued γ r R.2) (glued γ r' R'.2) := by
  have key : ∀ {R R' : Rec γ}, Relation.EqvGen (SameSurf γ) R R' → (WellFormed R ↔ WellFormed R') ∧ (WellFormed R →
      ∀ r r' : RawChain HField, plainBeads γ r = R.1 → plainBeads γ r' = R'.1 → SameBeaded γ (glued γ r R.2) (glued γ r' R'.2)) := by
    intro R R' h
    induction h with
    | rel R R' h =>
      obtain ⟨w, w', r₁, r₂, h1, h2, h3⟩ := h
      exact ⟨iff_of_true w w', fun _ r r' hr hr' => ((WF_same w hr h1).trans h3).trans (WF_same w' h2 hr')⟩
    | refl R => exact ⟨Iff.rfl, fun w r r' hr hr' => WF_same w hr hr'⟩
    | symm R R' _ ih => exact ⟨ih.1.symm, fun w r r' hr hr' => (ih.2 (ih.1.2 w) r' r hr' hr).symm⟩
    | trans R R' R'' _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun w r r' hr hr' => ?_⟩
      have w' := ih.1.1 w
      obtain ⟨r₀, h0⟩ : ∃ r₀, plainBeads γ r₀ = R'.1 := by
        rcases w'.chain with h0 | ⟨r₀, h1, -⟩
        · exact ⟨fun _ => none, h0.symm⟩
        · exact ⟨r₀, h1⟩
      exact (ih.2 w r r₀ hr h0).trans (ih'.2 w' r₀ r' h0 hr')
  exact (key (Quot.eqvGen_exact h)).2 hR r r' hr hr'

theorem mk_of_same {R R' : Rec γ} (hR : WellFormed R) (hR' : WellFormed R') (hr : plainBeads γ r = R.1) (hr' : plainBeads γ r' = R'.1)
    (h : SameBeaded γ (glued γ r R.2) (glued γ r' R'.2)) : FSurf.mk R = FSurf.mk R' := Quot.sound ⟨hR, hR', r, r', hr, hr', h⟩

/-- **The mirror image of a surface is one surface**: it does not depend on the record nor on the list of fields. -/
theorem IsReflection.unique {x y y' : FSurf γ} (h : IsReflection γ x y) (h' : IsReflection γ x y') : y = y' := by
  obtain ⟨R, S, hR, hS, rfl, rfl, r, r', h1, h2, h3⟩ := h
  obtain ⟨R', S', hR', hS', h0, rfl, p, p', k1, k2, k3⟩ := h'
  exact mk_of_same hS hS' h2 k2 ((h3.symm.trans (SameBeaded.reflect (same_of_mk hR h0.symm h1 k1))).trans k3)

/-- **Reflecting is an involution**: if `y` is the mirror image of `x`, then `x` is the mirror image of `y`. -/
theorem IsReflection.symm {x y : FSurf γ} (h : IsReflection γ x y) : IsReflection γ y x := by
  obtain ⟨R, S, hR, hS, h1, h2, r, r', h3, h4, h5⟩ := h
  refine ⟨S, R, hS, hR, h2, h1, r', r, h4, h3, ?_⟩
  have h6 := SameBeaded.reflect h5
  rw [Beaded.reflect_reflect] at h6
  exact h6.symm

end MoT.S14LR
