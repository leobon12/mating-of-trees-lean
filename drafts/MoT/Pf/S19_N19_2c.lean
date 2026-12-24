import IGBlueprint.Lib.N32_3FinAsm
import IGBlueprint.Lib.N48_1FinTurn
import IGBlueprint.Lib.N29_7FinRec

/-!
# Node 19.N19.2, helpers: the field is read from the curve, and facts on the exchange of the colors

The normalized field is one Borel function of its curve. Exchanging the two colors twice gives the field back, exchanges the two
walls, shifts the section by a constant which the walls give, and reverses the order in which the dense points are visited.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin (ctr Smp id_law good_ctr dy_sub seeds)
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp per nf_swp ray_swp full_rc rc flp)
open IGBlueprint.Lib.N48_1Fin (Turn turn_ae)

namespace MoT.Pf.S19_N19_2

variable {k : ℝ}

/-! ### The field of the law is normalized -/

/-- The representative of the class of a field. -/
def red (k : ℝ) (g : PlaneField) : PlaneField := (reduceField (sd k).r g).rep

theorem measurable_red (hk : flowing k) : Measurable (red k) :=
  (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp (N21_2.measurable_reduce _)

theorem reduce_red (hk : flowing k) (g : PlaneField) : reduceField (sd k).r (red k g) = reduceField (sd k).r g :=
  (N21_2.rep_spec (N21_2.seed_r_pos (good hk)) (reduceField (sd k).r g)).1

theorem move_zero (g : PlaneField) : moveField (⊤ : Window) 0 0 g = g := by
  refine N25_2.fld_ext fun φ => ?_
  rw [moveField_apply (maps_top 0), zero_mul, add_zero]
  congr 1
  ext w
  rw [bk_apply, sub_zero]

/-- A typical field is its own representative. -/
theorem red_ae (hk : flowing k) : ∀ᵐ g ∂plaw (sd k), red k g = g := by
  have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn (⊤ : Window)
  have h := law_rep_nf (good hk) 0 0
  have e : (fun h => (nf (sd k).r 0 0 h).rep) = red k := by
    funext g
    show (reduceField (sd k).r (moveField ⊤ 0 0 g)).rep = _
    rw [move_zero]
    rfl
  rw [e] at h
  have hm : MeasurableSet {g : PlaneField | red k g = g} :=
    measurableSet_eq_fun (measurable_red hk) measurable_id
  rw [← h, ae_map_iff (measurable_red hk).aemeasurable hm]
  refine ae_of_all _ fun g => ?_
  show red k (red k g) = red k g
  unfold red
  rw [show reduceField (sd k).r ((reduceField (sd k).r g).rep) = reduceField (sd k).r g from reduce_red hk g]

/-! ### The field is read from the curve -/

theorem exists_smp0 (hk : flowing k) (θ : ℝ) : ∃ F, PlaneVersion (sd k) F ∧ ∃ L : PlaneField → Ray, Smp k 0 θ L := by
  obtain ⟨-, ⟨F, hF⟩, -⟩ := graph28_3 IGBlueprint.n27_5 IGBlueprint.n28_2 hk
  obtain ⟨L, -, hL, -⟩ := exists_sample (good hk) hF 0 θ
  refine ⟨F, hF, L, ?_⟩
  have : ordinarySample (plaw (sd k)) (.plane (sd k).r) k 0 θ id L := ⟨fits_plane hk, id_law k, hL⟩
  rwa [sd_r hk] at this

/-- **The field is one Borel function of the curve.** -/
theorem exists_fieldOf (hk : flowing k) : ∃ Φ : Contour → PlaneField, Measurable Φ ∧ ∀ᵐ g ∂plaw (sd k), Φ (ctr k g) = g := by
  obtain ⟨F, hF, L, hL⟩ := exists_smp0 hk (π / 2)
  obtain ⟨-, -, R, hR⟩ := exists_smp0 hk (-π / 2)
  obtain ⟨-, f, hf, he⟩ := N32_3Fin.field_read hk hF hL hR N32_3Fin.pastStep
  have key : ∀ r : ℝ, r = period k → ∃ f' : Contour → ModField (⊤ : Window) r,
      Measurable f' ∧ ∀ᵐ g ∂plaw (sd k), f' (ctr k g) = reduceField r g := fun r hr => by
    subst hr
    exact ⟨f, hf, he⟩
  obtain ⟨f', hf', he'⟩ := key _ (per hk).symm
  refine ⟨fun c => (f' c).rep, (N21_2.measurable_rep (N21_2.seed_r_pos (good hk))).comp hf', ?_⟩
  filter_upwards [he', red_ae hk] with g h1 h2
  show (f' (ctr k g)).rep = g
  rw [h1]
  exact h2

/-! ### The exchange of the colors -/

/-- Exchanging the colors twice gives the field back. -/
theorem swp_swp (hk : flowing k) : ∀ᵐ g ∂plaw (sd k), swp k (swp k g) = g := by
  filter_upwards [red_ae hk] with g hg
  show (nf (sd k).r 0 ((sd k).r / 2) (swp k g)).rep = g
  rw [nf_swp hk, add_halves]
  refine Eq.trans ?_ hg
  unfold red nf
  congr 1
  have e : moveField (⊤ : Window) 0 (sd k).r g = shift g (((1 : ℤ) : ℝ) * (sd k).r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [moveField_apply (maps_top 0), N25_2Pin.shift_apply, Int.cast_one, one_mul]
    congr 2
    ext w
    rw [bk_apply, sub_zero]
  rw [e, reduce_shift_int]

/-- The walls of the exchanged field, and its section, as functions of the walls of the field. -/
def cst (k : ℝ) (w : Walls) : ℝ := π * chi k + ((w.2.groundIndex - 1 : ℤ) : ℝ) * (sd k).r

theorem swp_walls (hk : flowing k) {L R : PlaneField → Ray} (hl : Smp k 0 (π / 2) L) (hr : Smp k 0 (-π / 2) R) :
    ∀ᵐ g ∂plaw (sd k), wallData L R (swp k g) = flp (wallData L R g) ∧
      wallData L R g = flp (wallData L R (swp k g)) ∧
      wallSection k L id (swp k g) = shift (wallSection k L id g) (cst k (wallData L R g)) := by
  filter_upwards [turn_ae hk hl hr] with g t
  obtain ⟨A, B, N, nA, nB, w1, w2, sec⟩ := t.walls
  have e1 : wallData L R g = (A.sequence, (B.addIndex N).sequence) := w1
  have e2 : wallData L R (swp k g) = (B.sequence, (A.addIndex (-N - 1)).sequence) := w2
  have gi : (B.addIndex N).sequence.groundIndex = -N := N29_7Fin.groundIndex_sequence nB N
  have gi' : (A.addIndex (-N - 1)).sequence.groundIndex = -(-N - 1) := N29_7Fin.groundIndex_sequence nA _
  refine ⟨?_, ?_, ?_⟩
  · rw [e1, e2]
    refine Prod.ext (N29_7Fin.ground_sequence nB N).symm ?_
    show _ = Ray.addIndex A.sequence (Ray.groundIndex _ - 1)
    rw [gi, PlaneTurn.sequence_addIndex]
  · rw [e1, e2]
    refine Prod.ext (N29_7Fin.ground_sequence nA (-N - 1)).symm ?_
    show _ = Ray.addIndex B.sequence (Ray.groundIndex _ - 1)
    rw [gi', PlaneTurn.sequence_addIndex, show -(-N - 1) - 1 = N by ring]
  · rw [sec, e1]
    unfold cst
    rw [show (A.sequence, (B.addIndex N).sequence).2.groundIndex = -N from gi]

/-- Exchanging the colors reverses the order in which the dense points are visited. -/
theorem swp_order (hk : flowing k) : ∀ᵐ g ∂plaw (sd k), ∀ a ∈ dyadicSeeds ⊤, ∀ b ∈ dyadicSeeds ⊤,
    ((ctr k (swp k g)).through a < (ctr k (swp k g)).through b ↔ (ctr k g).through b < (ctr k g).through a) := by
  obtain ⟨F, hF, -⟩ := exists_smp0 hk (π / 2)
  have h1 := good_ctr hk hF 0
  have h2 := h1
  rw [← law_swp hk] at h2
  filter_upwards [h1, ae_of_ae_map (measurable_swp hk).aemeasurable h2] with g ⟨W, F₁⟩ ⟨W', F₂⟩
  obtain ⟨e1, e2⟩ := ray_swp (F := F) hk g
  rw [e1, e2] at W' F₂
  have F₃ := full_rc W F₁
  intro a ha b hb
  have ha' : a ∈ seeds 0 := dy_sub 0 ha
  have hb' : b ∈ seeds 0 := dy_sub 0 hb
  rw [← F₂.thru.lt a ha' b hb', F₃.thru.lt a ha' b hb']
  exact neg_lt_neg_iff

end MoT.Pf.S19_N19_2
