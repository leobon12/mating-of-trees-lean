import MoT.S29N3AD
import MoT.S29N3AE
import MoT.S31B4EDef
import MoT.S33J1FWords

/-!
# Piece 29.N3a, part F: almost every sample

`sweeps`: on one sample as in `Pre` both assertions of 29.N3a hold. `ae_pre`: almost every sample is as in `Pre`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S29N3A

open MoT.For MoT.Zip MoT.Sk28 MoT.S33J1

variable {γ : ℝ}

section One
variable {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {U : Set ℂ} {s : Side}

/-- Every disk between the walls is the disk of a jump, with its sweep. -/
theorem exists_sweep (S : Pre γ x t N d φ) (hU : IsComp (IGBlueprint.H \ range (capOf x.2).η) U) (hO : ∀ s, ¬ Outer x.2 s (pt '' U)) :
    ∃ s v b, S33J1.Nice γ x N s v U b := by
  obtain ⟨s, v, n, l, g, b, G, I⟩ := exists_idx S.glue (S33P4.comp_sphere S.glue.drives hU) hO
  exact ⟨s, v, _, nice_of S I hU⟩

/-- The disk of a jump is a component of the complement of the chord. -/
theorem exists_disk (S : Pre γ x t N d φ) {v : ℝ≥0} (hv : v ∈ Lev.jumps (forestOf γ x s).path) : ∃ U b, S33J1.Nice γ x N s v U b := by
  obtain ⟨n, l, g, b, hn, U₀, G, hU₀, hG, hrep, hdisk⟩ := S.glue.weld.disks s v hv
  obtain ⟨hp, -⟩ := S.glue.piece hn
  have hE := (hp.2 .left).1.1
  have hsub : U₀ ⊆ half := by obtain ⟨z, -, e⟩ := hU₀; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hinj := S28C3.piece_inj S.glue.shape hp
  have e1 : half ∩ (d.piece n).F ⁻¹' ((d.piece n).F '' U₀) = U₀ := by
    refine Subset.antisymm ?_ fun q hq => ⟨hsub hq, mem_image_of_mem _ hq⟩
    rintro q ⟨hq, w, hw, e⟩
    exact hinj (subset_closure (hsub hw)) (subset_closure hq) e ▸ hw
  have h1 : (d.piece n).F '' U₀ ⊆ (d.piece n).U := by
    rintro _ ⟨q, hq, rfl⟩; exact hE.1.2.2.1.mapsTo (hsub hq)
  have h2 : IsComp (half \ x.2.trace) ((d.piece n).F '' U₀) := by
    refine (S28C3.inner S.glue.shape hp h1).2 ?_
    rw [e1, ← S.glue.trace hn]; exact hU₀
  obtain ⟨h3, h4⟩ := S33P4.comp_plane S.glue.drives h2
  have I : Idx γ x d φ ((d.piece n).F '' U₀) s v n l g b G := ⟨hv, hn, h1, by rw [e1]; exact hU₀, by rw [e1]; exact hG, hrep, hdisk⟩
  rw [← h3] at I
  exact ⟨_, _, nice_of S I h4⟩

/-- **29.N3a on one sample.** -/
theorem sweeps (S : Pre γ x t N d φ) : (∀ e, CircleSweepBy γ N x e) ∧
    ∀ U, IsComp (IGBlueprint.H \ range (capOf x.2).η) U → (∀ s, ¬ Outer x.2 s (pt '' U)) → ∃ e b, IsBubble (capOf x.2) e U b ∧ b.op = ⊥ := by
  refine ⟨fun e => ⟨fun v hv => ?_, fun U b hb ho => ?_⟩, fun U hU hO => ?_⟩
  · obtain ⟨U, b, h⟩ := exists_disk S hv
    exact ⟨U, b, h.bub, h.op, h.close, h.disk, h.per, h.ae⟩
  · obtain ⟨s, v, b', h⟩ := exists_sweep S hb.comp (circle_inner S.glue.drives hb ho)
    obtain rfl := h.side S.mono.injective hb ho
    refine ⟨v, ⟨h.jump, h.close⟩, fun v' ⟨hv', h'⟩ => ?_⟩
    by_contra hne
    have hj : (0 : ℝ) < Lev.jump (forestOf γ x s).path v := h.jump
    have hj' : (0 : ℝ) < Lev.jump (forestOf γ x s).path v' := hv'
    refine ((forest_path γ x s).disjoint h.jump ⟨le_rfl, hj.le⟩).1 v' hv' hne 0 ⟨le_rfl, hj'.le⟩ ?_
    show Lev.contour _ _ = Lev.contour _ _
    rw [← h', ← h.close]
  · obtain ⟨s, v, b, h⟩ := exists_sweep S hU hO
    exact ⟨s, b, h.bub, h.op⟩

end One

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

theorem pairOf_forests (x : HField × Curve) : pairOf (forestOf γ x .left, forestOf γ x .right) = forestOf γ x := by
  funext s; cases s <;> rfl

/-- Single visits at a dense set of times, and on the circles. -/
theorem ae_single (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, let F := forestOf γ (h ω, c ω)
    (∀ a b : ℝ≥0, a < b → ∃ q ∈ Ioo a b, OneVisit F q) ∧
    ∀ e, ∀ r ∈ Lev.jumps (F e).path, ∀ᵐ u ∂volume.restrict (Ioo 0 (Lev.jump (F e).path r)),
      OneVisit F (Lev.circleTime (F e).path r u) ∧ ∀ s', ¬ OnLine F s' (Lev.circleTime (F e).path r u) := by
  obtain ⟨h1, h2, -⟩ := MoT.S29N2.single_visits hγ
  have h3 : ∀ᵐ q ∂(forestLaw γ .left).prod (forestLaw γ .right), ∀ a : ℚ, 0 < Real.toNNReal a → OneVisit (pairOf q) (Real.toNNReal a) :=
    ae_all_iff.2 fun a => by
      by_cases ha : 0 < Real.toNNReal a
      · filter_upwards [h1 _ ha] with q hq _ using hq.1
      · exact Eventually.of_forall fun q h => absurd h ha
  have h4 := HasLawOn.ae (pair_law hγ H) (h3.and h2)
  filter_upwards [h4] with ω h5
  rw [pairOf_forests] at h5
  refine ⟨fun a b hab => ?_, h5.2⟩
  obtain ⟨q, -, hq1, hq2⟩ := (NNReal.lt_iff_exists_rat_btwn a b).1 hab
  exact ⟨_, ⟨hq1, hq2⟩, h5.1 q (lt_of_le_of_lt zero_le hq1)⟩

/-- **Almost every sample is as in `Pre`.** -/
theorem ae_pre (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∃ d φ, Pre γ (h ω, c ω) (cTime γ (h ω, c ω)) (cClock γ (h ω, c ω)) d φ := by
  have hf := ae_all_iff.2 fun e => HasLawOn.ae (forest_law hγ H e) ((ae_path hγ e).and (ae_perim hγ e))
  filter_upwards [ae_chord hγ H, clock hγ H, hf, ae_single hγ H, S31B4.ae_finite hγ H] with ω h1 h2 h3 h4 h5
  obtain ⟨d, φ, hG⟩ := exists_glue (x := (h ω, c ω)) h1.2 h1.1 h2.1
  exact ⟨d, φ, hG, h2.2.1, h2.2.2.1, S29N0.eta_cont h1.2, h4.1, h5 d hG.list, fun e => (h3 e).1.path.core, fun e => (h3 e).1.root, h4.2,
    fun e v hv => ((h3 e).2 v hv).1, fun e v hv => ((h3 e).2 v hv).2⟩

theorem ae_sweeps (hγ : Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, (∀ e, CircleSweepBy γ (cClock γ (h ω, c ω)) (h ω, c ω) e) ∧
    ∀ U, IsComp (IGBlueprint.H \ range (capOf (c ω)).η) U → (∀ s, ¬ Outer (c ω) s (pt '' U)) → ∃ e b, IsBubble (capOf (c ω)) e U b ∧ b.op = ⊥ := by
  filter_upwards [ae_pre hγ H] with ω hω
  obtain ⟨d, φ, S⟩ := hω
  exact sweeps S

end MoT.S29N3A
