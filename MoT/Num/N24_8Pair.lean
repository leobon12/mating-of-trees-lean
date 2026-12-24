import MoT.Num.N24_8Ride
import MoT.Num.N24_8Turns
import MoT.Num.N24_8Seat

/-!
# 24.8: the stopped banks of two hosts, the general step

`Change`: the change of the plane between two half-planes in which one cap is seen. `pair_core`: the comparison of the stopped bank `X₁` of the first host with the image `m ∘ X₂` of the
stopped bank of the second host, from the local descriptions. The two cases in which these are known are in `N24_8Cases`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded clean)
open IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N67_1Fin (RealTurn Pic)

namespace MoT.Num.N24_8

/-- What is used of one host: the two banks at each seed of the list, and the rays of the list. -/
structure Host (C : Set Sample) (K : ℝ) (w : Word) (z : ℕ → ℂ) (g : HField) : Prop where
  seat : ∀ i, Seat C K w z (-(z i)⁻¹) g
  rays : RayGood K w z g

/-- The change of the plane in a window: `F` is the chart, `m` the map of the closed half-plane. -/
structure Change (D V : Window) (F G : ℂ → ℂ) (A : ℂ → ℝ) (m : SphereMap) (U : Set ℂ) : Prop where
  conf : Conf D V F G A
  low : D ≤ hWin
  up : V ≤ hWin
  opn : IsOpen U
  eq : ∀ z ∈ points D, m (pt z) = pt (F z)
  cont : ContinuousOn m (closure half)
  inj : InjOn m (closure half)
  maps : MapsTo m (closure half) (closure half)
  back : ∀ x ∈ closure half, m x ∈ half → m x ∈ sph U → x ∈ pt '' points D
  pole : m pole ∉ sph U

/-- All the links of the listed rays. -/
def Links (K : ℝ) (w : Word) (D V : Window) (F G : ℂ → ℂ) (z : ℕ → ℂ) (g₂ g₁ : HField) : Prop :=
  ∀ s : Side, ∀ j, z j ∈ points D → Link (dual K) s.θ (w.outerSteps K) D V F G (z j) (centeredOut (dual K) g₂) (centeredOut (dual K) g₁)

variable {C : Set Sample} {K : ℝ} {w : Word} {z : ℕ → ℂ} {g₁ g₂ g₂' : HField} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {m : SphereMap} {U : Set ℂ} {s : Side}
  {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {E : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

theorem neg_inv_neg_inv (a : ℂ) : -(-a⁻¹)⁻¹ = a := by rw [inv_neg, neg_neg, inv_inv]

theorem pair_core (hK : narrow K) (hL : Loaded (dual K) C J Q E) (T : Change D V F G A m U) (H₁ : Host C K w (fun j => F (z j)) g₁) (H₂ : Host C K w z g₂)
    (hc : ∀ y ∈ (w.outerSteps K).changes, y = 0) (hz : ∀ i, z i ∈ H) (hLk : Links K w D V F G z g₂ g₁) {j : ℕ} (hj : z j ∈ points D) {b : Steps} {q : ℝ → Prop} {τ₁ τ₂ : ℝ}
    (hs : Same U (centeredOut (dual K) g₁) (centeredOut (dual K) g₂'))
    (L₁ : Local C K w b (fun j => F (z j)) s g₁ g₁ U (outBank K w (-(F (z j))⁻¹) g₁ s)) (S₁ : Stops C K b s g₁ U q (outBank K w (-(F (z j))⁻¹) g₁ s) τ₁)
    (hτ : τ₂ ∈ Icc (0 : ℝ) 1)
    (h₂ : ∀ ψ, Pic m (outBank K w (-(z j)⁻¹) g₂ s) ψ → StrictMonoOn ψ (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ y : ℝ, ((outBank K w (-(z j)⁻¹) g₂ s).map m).run (ψ t) = realPt y → (y : ℂ) ∈ U →
        RealAt' C K b s g₂' ((outBank K w (-(z j)⁻¹) g₂ s).map m) (ψ t) y) ∧ Stops C K b s g₂' U q ((outBank K w (-(z j)⁻¹) g₂ s).map m) (ψ τ₂)) :
    ((outBank K w (-(F (z j))⁻¹) g₁ s).part 0 τ₁).through (sph U)ᶜ = (((outBank K w (-(z j)⁻¹) g₂ s).part 0 τ₂).map m).through (sph U)ᶜ := by
  have hk := N47_2Fin.dual_flowing hK.1
  have hz₁ : F (z j) ∈ H := T.up (T.conf.bij.mapsTo hj)
  set X := outBank K w (-(z j)⁻¹) g₂ s with hX
  set Y := outBank K w (-(F (z j))⁻¹) g₁ s with hY
  have LX := ((H₂.seat j).main hc s ∅).1
  have hXride : ∀ t ∈ Ioo (0 : ℝ) 1, X.run t ∈ half → Rides K w z s g₂ X t := ((H₂.seat j).sheet s).ride
  have hXfin : X.run 1 = pole := (H₂.seat j).fin s
  obtain ⟨ψ, pX, sX⟩ := pic_inj LX.len (T.cont.mono LX.sub) (T.inj.mono LX.sub)
  obtain ⟨r₂, S₂⟩ := h₂ ψ pX sX
  have I1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hsurj : ∀ r ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, ψ t = r := fun r hr => by
    obtain ⟨t, ht, e⟩ := pX.surj le_rfl zero_le_one le_rfl (x := r) (by rw [pX.zero, pX.one]; exact Ioo_subset_Icc_self hr)
    refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun h => hr.1.ne ?_, lt_of_le_of_ne ht.2 fun h => hr.2.ne ?_⟩, e⟩
    · rw [← e, ← h, pX.zero]
    · rw [← e, h, pX.one]
  have hin : ∀ t ∈ Icc (0 : ℝ) 1, X.run t ∈ closure half := fun t ht => LX.sub (mem_image_of_mem _ ht)
  have LY : Local C K w b (fun j => F (z j)) s g₁ g₂' U (X.map m) := by
    refine ⟨pX.len, ?_, ?_, fun t' ht' hh hU => ?_, fun t' ht' y hy hyU => ?_⟩
    · rw [← pX.one, pX.run 1 I1, hXfin]; exact T.pole
    · rw [N67_1Fin.trace_map' (T.cont.mono LX.sub)]
      rintro _ ⟨x, hx, rfl⟩; exact T.maps (LX.sub hx)
    · obtain ⟨t, ht, rfl⟩ := hsurj t' ht'
      have htI := Ioo_subset_Icc_self ht
      rw [pX.run t htI] at hh hU
      have hD := T.back _ (hin t htI) hh hU
      obtain ⟨p, hp, e⟩ := id hD
      exact ride_move T.conf T.up hz H₂.rays H₁.rays (hLk s) T.eq pX sX ht hD (hXride t ht (e ▸ ⟨p, T.low hp, rfl⟩))
    · obtain ⟨t, ht, rfl⟩ := hsurj t' ht'
      exact r₂ t ht y hy hyU
  obtain ⟨t₀, ht₀, t₀', ht₀', e0, hne⟩ := start_move (Y := Y) hk T.conf T.up hz H₂.rays H₁.rays hj (hLk s j hj) T.eq pX
    (by have := ((H₂.seat j).sheet s).stem; rw [neg_inv_neg_inv] at this; exact this)
    (by have := ((H₁.seat j).sheet s).stem; rw [neg_inv_neg_inv] at this; exact this)
  have h1 := core hk hL H₁.rays T.opn hs L₁ LY ht₀ ht₀' e0 hne
  have h2 := core_stop hk T.opn hs L₁.len LY.len S₁ S₂ h1
  have h3 := pX.part 0 τ₂ le_rfl hτ.1 hτ.2
  rw [pX.zero] at h3
  rw [h2, h3]

end MoT.Num.N24_8
