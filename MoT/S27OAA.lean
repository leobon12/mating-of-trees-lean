import MoT.S27F6C
import MoT.S27F6D
import MoT.S27F6E

/-!
# Piece 27.O1, part A: homeomorphisms of looptrees which carry circles to circles (deterministic)

`Retr K ρ`: `ρ` is a continuous retraction onto `K`, locally constant off `K`, and every point `z` is joined to `K` by a connected set which meets `K`
only at `ρ z`. Then `ρ z` is in every connected set which contains `z` and meets `K`, so `ρ` is intrinsic (`Retr.equi`). The projections of a
looptree to its circles and to its line are such retractions (`prC_retr`, `prL_retr`).
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.S27F6

/-! ## Retractions -/

section Retract
variable {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M'] {K C : Set M} {K' : Set M'} {ρ : M → M} {ρ' : M' → M'}

structure Retr (K : Set M) (ρ : M → M) : Prop where
  cont : Continuous ρ
  fix : ∀ z ∈ K, ρ z = z
  loc : ∀ z, z ∉ K → ∀ᶠ z' in 𝓝 z, ρ z' = ρ z
  join : ∀ z, ∃ C, IsPreconnected C ∧ z ∈ C ∧ C ∩ K = {ρ z}

theorem Retr.mem [T1Space M] (H : Retr K ρ) {z : M} (hC : IsPreconnected C) (hz : z ∈ C) (hK : (C ∩ K).Nonempty) : ρ z ∈ C := by
  by_contra hn
  have hA : ∀ y ∈ C, ρ y = ρ z → y ∈ interior (ρ ⁻¹' {ρ z}) := fun y hy h => by
    have hyK : y ∉ K := fun h1 => hn (by rw [← h, H.fix y h1]; exact hy)
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [H.loc y hyK] with w hw using hw.trans h
  obtain ⟨k, hkC, hkK⟩ := hK
  obtain ⟨w, -, h1, h2⟩ := hC (interior (ρ ⁻¹' {ρ z})) (ρ ⁻¹' {ρ z})ᶜ isOpen_interior
    (isClosed_singleton.preimage H.cont).isOpen_compl
    (fun y hy => by
      by_cases h : ρ y = ρ z
      · exact Or.inl (hA y hy h)
      · exact Or.inr h)
    ⟨z, hz, hA z hz rfl⟩ ⟨k, hkC, fun h => hn (by rw [← show ρ k = ρ z from h, H.fix k hkK]; exact hkC)⟩
  exact h2 (interior_subset h1)

theorem Retr.equi [T1Space M'] (H : Retr K ρ) (H' : Retr K' ρ') (Θ : M ≃ₜ M') (h : Θ '' K = K') (z : M) : ρ' (Θ z) = Θ (ρ z) := by
  obtain ⟨C, hC, hz, hCK⟩ := H.join z
  have h1 : Θ '' C ∩ K' = {Θ (ρ z)} := by rw [← h, ← image_inter Θ.injective, hCK, image_singleton]
  have h2 := H'.mem (hC.image Θ Θ.continuous.continuousOn) (mem_image_of_mem Θ hz) (by rw [h1]; exact singleton_nonempty _)
  obtain ⟨C', -, -, hC'⟩ := H'.join (Θ z)
  have h3 : ρ' (Θ z) ∈ K' := (hC'.symm ▸ mem_singleton _ : ρ' (Θ z) ∈ C' ∩ K').2
  exact (h1 ▸ (⟨h2, h3⟩ : ρ' (Θ z) ∈ Θ '' C ∩ K') : ρ' (Θ z) ∈ ({Θ (ρ z)} : Set M'))

end Retract

/-! ## The projections of a looptree -/

variable {x x' : ℝ≥0 → ℝ} {r t a : ℝ≥0} {u u' : ℝ}

/-- A contour time of a point. -/
def tm (z : Looptree x) : ℝ≥0 := Function.surjInv contour_surj z

theorem contour_tm (z : Looptree x) : contour x (tm z) = z := Function.surjInv_eq contour_surj z

def circ (x : ℝ≥0 → ℝ) (r : ℝ≥0) : Set (Looptree x) := circlePt x r '' Icc 0 (jump x r)
def line (x : ℝ≥0 → ℝ) : Set (Looptree x) := linePt x '' Ici 0
def prC (x : ℝ≥0 → ℝ) (r : ℝ≥0) (z : Looptree x) : Looptree x := circlePt x r (height x r (tm z))
def prL (x : ℝ≥0 → ℝ) (z : Looptree x) : Looptree x := linePt x (lineCoord x (tm z))

theorem circlePt_eq (hx : IsGoodPath x) (hr : r ∈ jumps x) (hu : u ∈ Icc 0 (jump x r)) (hu' : u' ∈ Icc 0 (jump x r)) :
    circlePt x r u = circlePt x r u' ↔ circDist (jump x r) u u' = 0 := by
  rw [← dist_eq_zero, (core hx).circle_isom r hr u hu u' hu']

theorem linePt_eq (hx : IsGoodPath x) (hu : 0 ≤ u) (hu' : 0 ≤ u') : linePt x u = linePt x u' ↔ u = u' := by
  rw [← dist_eq_zero, (core hx).line_isom u u' hu hu', abs_eq_zero, sub_eq_zero]

theorem coord_nonneg (hx : IsGoodPath x) (t : ℝ≥0) : 0 ≤ lineCoord x t := by
  have := S27F6.inf_le hx (le_rfl : (0 : ℝ≥0) ≤ 0) (zero_le : 0 ≤ t)
  rw [hx.zero] at this; exact neg_nonneg.2 this

theorem prC_contour (hx : IsGoodPath x) (hr : r ∈ jumps x) (t : ℝ≥0) : prC x r (contour x t) = circlePt x r (height x r t) :=
  (circlePt_eq hx hr (height_mem hx r _) (height_mem hx r t)).2 (((contour_eq hx).1 (contour_tm (contour x t))).2 r hr)

theorem prL_contour (hx : IsGoodPath x) (t : ℝ≥0) : prL x (contour x t) = linePt x (lineCoord x t) := by
  rw [prL, ((contour_eq hx).1 (contour_tm (contour x t))).1]

theorem prC_retr (hx : IsGoodPath x) (hr : r ∈ jumps x) : Retr (circ x r) (prC x r) where
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
    obtain ⟨s, rfl⟩ := contour_surj z
    obtain ⟨t, rfl⟩ := contour_surj w
    rw [prC_contour hx hr, prC_contour hx hr, (core hx).circle_isom r hr _ (height_mem hx r s) _ (height_mem hx r t), NNReal.coe_one, one_mul]
    exact cd_le_dist hx hr s t
  fix := by
    rintro _ ⟨u, hu, rfl⟩
    rw [circlePt, prC_contour hx hr, (MoT.Pf.S27_F5.f5_at_circleTime hx hr hu).1]; rfl
  loc := fun z hz => by
    obtain ⟨t, rfl⟩ := contour_surj z
    filter_upwards [local_circle hx hr t fun u hu h => hz ⟨u, hu, h.symm⟩] with w hw
    obtain ⟨t', rfl⟩ := contour_surj w
    have h := hw t' rfl
    rw [prC_contour hx hr, prC_contour hx hr, circlePt_eq hx hr (height_mem hx r _) (height_mem hx r _), cd_zero (height_mem hx r _) (height_mem hx r _)]
    have h1 := height_le hx r t
    have h2 := height_le hx r t'
    unfold modLen at h
    split_ifs at h with h3 h4 h4
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, le_antisymm h1 (not_lt.1 h4)⟩)
    · exact Or.inr (Or.inr ⟨le_antisymm h2 (not_lt.1 h3), h.symm⟩)
    · exact Or.inl ((le_antisymm h2 (not_lt.1 h3)).trans (le_antisymm h1 (not_lt.1 h4)).symm)
  join := fun z => by
    obtain ⟨t, rfl⟩ := contour_surj z
    obtain ⟨C, -, h1, h2, h3⟩ := join_circle hx hr t
    exact ⟨C, h1.isPreconnected, h2, by rw [prC_contour hx hr]; exact h3⟩

theorem prL_retr (hx : IsGoodPath x) : Retr (line x) (prL x) where
  cont := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun z w => ?_).continuous
    obtain ⟨s, rfl⟩ := contour_surj z
    obtain ⟨t, rfl⟩ := contour_surj w
    rw [prL_contour hx, prL_contour hx, (core hx).line_isom _ _ (coord_nonneg hx s) (coord_nonneg hx t), NNReal.coe_one, one_mul]
    exact line_le_dist hx s t
  fix := by
    rintro _ ⟨y, hy, rfl⟩
    rw [linePt, prL_contour hx, (MoT.Pf.S27_F5.f5_at_lineTime hx y hy).1]; rfl
  loc := fun z hz => by
    obtain ⟨t, rfl⟩ := contour_surj z
    filter_upwards [local_line hx t fun y hy h => hz ⟨y, hy, h.symm⟩] with w hw
    obtain ⟨t', rfl⟩ := contour_surj w
    rw [prL_contour hx, prL_contour hx, hw t' rfl]
  join := fun z => by
    obtain ⟨t, rfl⟩ := contour_surj z
    obtain ⟨C, -, h1, h2, h3⟩ := join_line hx t
    exact ⟨C, h1.isPreconnected, h2, by rw [prL_contour hx]; exact h3⟩

/-- The line is the set of the points which are projected to the root of every circle. -/
theorem mem_line (hx : IsGoodPath x) (z : Looptree x) : z ∈ line x ↔ ∀ r ∈ jumps x, prC x r z = circlePt x r 0 := by
  have h0 : ∀ r ∈ jumps x, (0 : ℝ) ∈ Icc 0 (jump x r) := fun r hr => ⟨le_rfl, hx.up r⟩
  constructor
  · rintro ⟨y, hy, rfl⟩ r hr
    rw [linePt, prC_contour hx hr, (MoT.Pf.S27_F5.f5_at_lineTime hx y hy).2 r hr]
  · intro h
    obtain ⟨t, rfl⟩ := contour_surj z
    have hy := coord_nonneg hx t
    refine ⟨lineCoord x t, hy, (contour_eq hx).2 ⟨(MoT.Pf.S27_F5.f5_at_lineTime hx _ hy).1, fun r hr => ?_⟩⟩
    rw [(MoT.Pf.S27_F5.f5_at_lineTime hx _ hy).2 r hr, cd_symm, ← circlePt_eq hx hr (height_mem hx r t) (h0 r hr), ← prC_contour hx hr]
    exact h r hr

theorem coord_zero (hx : IsGoodPath x) : lineCoord x 0 = 0 := by rw [lineCoord, inf_self, hx.zero, neg_zero]

theorem height_zero_time (hr : r ∈ jumps x) : height x r 0 = 0 := height_before (jump_pos_time hr)

theorem line_start (hx : IsGoodPath x) : linePt x 0 = contour x 0 := by
  refine (contour_eq hx).2 ⟨by rw [(MoT.Pf.S27_F5.f5_at_lineTime hx 0 le_rfl).1, coord_zero hx], fun r hr => ?_⟩
  rw [(MoT.Pf.S27_F5.f5_at_lineTime hx 0 le_rfl).2 r hr, height_zero_time hr, cd_self (hx.up r)]

/-- The contour point of a jump is the root of its circle. -/
theorem root_eq (hx : IsGoodPath x) (hr : r ∈ jumps x) : contour x r = circlePt x r 0 := by
  have h1 : circlePt x r (jump x r) = contour x r := by
    have := descent_top hx r
    rwa [self_eq (x := x) r] at this
  rw [← h1, circlePt_eq hx hr ⟨hx.up r, le_rfl⟩ ⟨le_rfl, hx.up r⟩, cd_zero ⟨hx.up r, le_rfl⟩ ⟨le_rfl, hx.up r⟩]
  exact Or.inr (Or.inr ⟨rfl, rfl⟩)

end MoT.S27OA
