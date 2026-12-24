import MoT.Num.N24_8Rays
import MoT.Num.N24_8Core
import IGBlueprint.Lib.N65_4FinIStp
import IGBlueprint.Lib.N67_1FinSht

/-!
# 24.8: a bank of the second host read in the first half-plane, at interior points

`ride_move`: a bank `X` of the second plane which runs along rays is mapped by `m` to a curve which runs along rays of the first field. `start_move`: the two banks of corresponding
seeds have a common start.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N65_4Fin
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N43_1Fin
open IGBlueprint.Lib.N43_2Fin (Xr Lv)
open IGBlueprint.Lib.N28_4Fin (Germ)
open IGBlueprint.Lib.N28_2Fin (LocArc)
open IGBlueprint.Lib.N64_3Fin (Good)
open IGBlueprint.Lib.N67_1Fin (Pic)

namespace MoT.Num.N24_8

local notation "I" => unitInterval

/-- The clock of a mapped curve, for an injective map. -/
theorem pic_inj {m : SphereMap} {Y : Curve} (hY : 0 < N1_1.Lc Y) (hm : ContinuousOn m Y.trace) (hi : InjOn m Y.trace) : ∃ κ, Pic m Y κ ∧ StrictMonoOn κ (Icc 0 1) := by
  have mem : ∀ r ∈ Icc (0 : ℝ) 1, Y.run r ∈ Y.trace := fun r hr => mem_image_of_mem _ hr
  have h1 := N67_1Fin.not_flat hY le_rfl zero_lt_one le_rfl
  unfold Curve.Nontrivial at h1
  rw [N47_3Fin.trace_part Y le_rfl zero_le_one le_rfl] at h1
  obtain ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩ := h1
  obtain ⟨κ, hκ⟩ := N67_1Fin.exists_pic (c := Y) (F := m) hm ha hb fun e => hab (hi (mem a ha) (mem b hb) e)
  refine ⟨κ, hκ, fun s hs t ht hst => lt_of_le_of_ne (hκ.mono hs ht hst.le) fun e => ?_⟩
  obtain ⟨_, h2, _, h3, h4⟩ := N67_1Fin.not_flat hY hs.1 hst ht.2
  rw [N47_3Fin.trace_part Y hs.1 hst.le ht.2] at h2 h3
  obtain ⟨p, hp, rfl⟩ := h2; obtain ⟨q, hq, rfl⟩ := h3
  have J0 : ∀ r ∈ Icc s t, r ∈ Icc (0:ℝ) 1 := fun r hr => ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩
  have key : ∀ r ∈ Icc s t, m (Y.run r) = (Y.map m).run (κ s) := fun r hr => by
    rw [← hκ.run r (J0 r hr)]
    congr 1
    exact le_antisymm (e ▸ hκ.mono (J0 r hr) ht hr.2) (hκ.mono hs (J0 r hr) hr.1)
  exact h4 (hi (mem p (J0 p hp)) (mem q (J0 q hq)) ((key p hp).trans (key q hq).symm))

variable {K : ℝ} {w₁ w₂ : Word} {z : ℕ → ℂ} {s : Side} {g₁ g₂ : HField} {D V : Window} {F G : ℂ → ℂ} {A : ℂ → ℝ} {m : SphereMap} {X : Curve} {ψ : ℝ → ℝ} {t : ℝ}

/-- The germ of a mapped curve. -/
theorem germ_pic (pX : Pic m X ψ) (sX : StrictMonoOn ψ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) {D : Set ℂ} (hD : IsOpen D) (hm : ∀ z ∈ D, m (pt z) = pt (F z))
    (hin : X.run t ∈ pt '' D) : Germ (fun r => F (value (X.run r))) (fun r => value ((X.map m).run r)) t (ψ t) := by
  have h1 : ∀ᶠ r in 𝓝 t, X.run r ∈ pt '' D ∧ r ∈ Ioo (0 : ℝ) 1 :=
    ((N17_2Window.continuous_run X).continuousAt.eventually ((sph_open hD).mem_nhds hin)).and (Ioo_mem_nhds ht.1 ht.2)
  obtain ⟨ε, hε, h2⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at h2
  have h3 : Icc (t - ε) (t + ε) ⊆ Icc 0 1 := fun r hr => Ioo_subset_Icc_self (h2 hr).2
  refine ⟨ε, hε, ψ, rfl, pX.cts.mono h3, sX.mono h3, fun r hr => ?_⟩
  obtain ⟨p, hp, e⟩ := (h2 hr).1
  show value ((X.map m).run (ψ r)) = F (value (X.run r))
  rw [pX.run r (h3 hr), ← e, hm p hp]; rfl

/-- An arc in the chart is mapped to an arc. -/
theorem arc_chart (C : Conf D V F G A) {x : ℝ → ℂ} {T : ℝ} (hx : ∀ r ≤ T, x r ∈ points D) (h : ∀ r < T, LocArc x r) : ∀ r < T, LocArc (F ∘ x) r := fun r hr => by
  obtain ⟨d, hd, h1, h2⟩ := h r hr
  have hε : 0 < min d (T - r) := lt_min hd (by linarith)
  have hs : Icc (r - min d (T - r)) (r + min d (T - r)) ⊆ Icc (r - d) (r + d) :=
    Icc_subset_Icc (by linarith [min_le_left d (T - r)]) (by linarith [min_le_left d (T - r)])
  have hD : MapsTo x (Icc (r - min d (T - r)) (r + min d (T - r))) (points D) := fun q hq => hx q (by linarith [hq.2, min_le_right d (T - r)])
  exact ⟨_, hε, C.fd.continuousOn.comp (h1.mono hs) hD, C.bij.injOn.comp (h2.mono hs) hD⟩

/-- **A mapped bank runs along rays.** -/
theorem ride_move (C : Conf D V F G A) (hV : V ≤ hWin) (hz : ∀ i, z i ∈ H) (hR₂ : RayGood K w₂ z g₂) (hR₁ : RayGood K w₁ (fun j => F (z j)) g₁)
    (hL : ∀ j, z j ∈ points D → Link (dual K) s.θ (w₂.outerSteps K) D V F G (z j) (centeredOut (dual K) g₂) (centeredOut (dual K) g₁))
    (hm : ∀ z ∈ points D, m (pt z) = pt (F z)) (pX : Pic m X ψ) (sX : StrictMonoOn ψ (Icc 0 1)) (ht : t ∈ Ioo (0 : ℝ) 1) (hin : X.run t ∈ pt '' points D)
    (hX : Rides K w₂ z s g₂ X t) : Rides K w₁ (fun j => F (z j)) s g₁ (X.map m) (ψ t) := by
  have g0 := germ_symm (germ_pic pX sX ht D.isOpen hm hin)
  obtain ⟨p, hp, e⟩ := hin
  obtain ⟨i, τ, hτ, gX⟩ := hX
  have e1 : Xr (dual K) s.θ (w₂.outerSteps K) (z i) (centeredOut (dual K) g₂) τ = p := by rw [gX.pos, ← e]; rfl
  obtain ⟨j, hj, τ', hτ', h1, h2⟩ := hR₂.short i s τ hτ (points D) (by rw [e1]; exact D.isOpen.mem_nhds hp)
  have hG := hR₂.good j s
  have hG' := hR₁.good j s
  obtain ⟨q, tr⟩ := hG.tr (hz j)
  obtain ⟨c1, c2, -⟩ := tr.run hτ'
  set x₂ := Xr (dual K) s.θ (w₂.outerSteps K) (z j) (centeredOut (dual K) g₂) with hx₂
  have c4 : insert (z j) (x₂ '' Iic τ') ⊆ points D := by
    rintro _ (rfl | ⟨r, hr, rfl⟩)
    · exact hj
    · exact h1 r hr
  have hFc := C.fd.continuousOn.mono c4
  obtain ⟨T, hT, T', hT', x, x', a1, a2, -, a3⟩ := hL j hj _ hG' (F '' insert (z j) (x₂ '' Iic τ')) (c1.image_of_continuousOn hFc) (c2.image F hFc)
    (by rintro _ ⟨y, hy, rfl⟩; exact C.bij.mapsTo (c4 hy)) (mem_image_of_mem _ (mem_insert _ _))
  have hτT : τ' < T := a3 τ' fun y hy => ⟨F y, mem_image_of_mem _ hy, C.inv.1 (c4 hy)⟩
  have hl2 : ∀ r < T, LocArc x₂ r := fun r hr => locArc_fine hG r (tr.down T hT r hr.le)
  have a4 : ∀ r ≤ T, x₂ r ∈ points D := fun r hr => a1 (Or.inr ⟨r, hr, rfl⟩)
  obtain ⟨y, hy⟩ := crv_map x D.isOpen C.fd.continuousOn a1
  have hzj' : F (z j) ∈ H := hV (C.bij.mapsTo hj)
  obtain ⟨q', tr'⟩ := hG'.tr hzj'
  obtain ⟨σ, hσ, gσ⟩ := iso_trk y x' (arc_chart C a4 hl2) (fun r hr => locArc_fine hG' r (tr'.down T' hT' r hr.le)) (hy.trans a2) τ' hτT
  exact ⟨j, σ, tr'.down T' hT' σ hσ.le, g0.trans ((germ_map (gX.trans h2) F).trans gσ)⟩

/-- **The mapped bank and the bank of the image of the seed have a common start.** -/
theorem start_move {j : ℕ} {Y : Curve} (hk : flowing (dual K)) (C : Conf D V F G A) (hV : V ≤ hWin) (hz : ∀ i, z i ∈ H) (hR₂ : RayGood K w₂ z g₂)
    (hR₁ : RayGood K w₁ (fun j => F (z j)) g₁) (hj : z j ∈ points D)
    (hL : Link (dual K) s.θ (w₂.outerSteps K) D V F G (z j) (centeredOut (dual K) g₂) (centeredOut (dual K) g₁))
    (hm : ∀ z ∈ points D, m (pt z) = pt (F z)) (pX : Pic m X ψ)
    (stem₂ : X.through (frontier half) = halfPath (dual K) s.θ (w₂.outerSteps K) (z j) (centeredOut (dual K) g₂))
    (stem₁ : Y.through (frontier half) = halfPath (dual K) s.θ (w₁.outerSteps K) (F (z j)) (centeredOut (dual K) g₁)) :
    ∃ t ∈ I, ∃ t' ∈ I, Y.part 0 t = (X.map m).part 0 t' ∧ Y.run t ≠ Y.run 0 := by
  have hG := hR₂.good j s
  have hG' := hR₁.good j s
  have hzj' : F (z j) ∈ H := hV (C.bij.mapsTo hj)
  obtain ⟨T, hT, T', hT', x, x', a1, a2, a3, -⟩ := hL _ hG' {F (z j)} isCompact_singleton isConnected_singleton (singleton_subset_iff.2 (C.bij.mapsTo hj)) rfl
  obtain ⟨r, hr, e1⟩ := N57_2Fin.crv_prefix hk (N47_2Fin.outerSteps_valid K w₂) (hz j) hG hT x
  obtain ⟨r', hr', e2⟩ := N57_2Fin.crv_prefix hk (N47_2Fin.outerSteps_valid K w₁) hzj' hG' hT' x'
  have hTX := N15_4Fin.ft_mem (frontier half) X
  have hTY := N15_4Fin.ft_mem (frontier half) Y
  rw [← stem₂, through_part X _ hr] at e1
  rw [← stem₁, through_part Y _ hr'] at e2
  have b1 : X.firstTime (frontier half) * r ∈ I := ⟨mul_nonneg hTX.1 hr.1, (mul_le_of_le_one_right hTX.1 hr.2).trans hTX.2⟩
  have b2 : Y.firstTime (frontier half) * r' ∈ I := ⟨mul_nonneg hTY.1 hr'.1, (mul_le_of_le_one_right hTY.1 hr'.2).trans hTY.2⟩
  refine ⟨_, b2, ψ (X.firstTime (frontier half) * r), pX.mem b1, ?_, fun e => a3 ?_⟩
  · have h1 := pX.part 0 _ le_rfl b1.1 b1.2
    rw [pX.zero, e1] at h1
    rw [h1, e2, ← a2]
    have h2 : x.crv.trace ⊆ pt '' points D := by rw [x.trace_crv]; exact image_mono a1
    refine N17_2Chart.map_congr h2 ?_
    rintro _ ⟨y, hy, rfl⟩; exact (hm y hy).symm
  · have h2 := N43_2Fin.crv_finish x'
    rw [← e2] at h2
    have h3 : (Y.part 0 (Y.firstTime (frontier half) * r')).finish = Y.run (Y.firstTime (frontier half) * r') := N47_3Fin.run_part_one _ _ _
    have h4 : Y.run 0 = pt (F (z j)) := by
      have h5 : (Y.through (frontier half)).run 0 = Y.run 0 := N47_3Fin.run_part_zero _ _ _
      rw [← h5, stem₁]; exact (stem_clock hG').2.1
    rw [h3, e, h4] at h2
    exact (OnePoint.coe_injective h2).symm

end MoT.Num.N24_8
