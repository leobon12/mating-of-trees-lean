import IGBlueprint.S48Reverse
import IGBlueprint.S51Boundary
import IGBlueprint.S60Lap
import MoT.S27UBC
import MoT.S27UBB

/-!
# 27.U2, part D: in a gap the increments of the path are read from the timed disk

`Good`: what holds for almost every sample. `Good.gap_same`: two good samples with the same gap and the same timed disk have the same
increments of the path in the gap.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27UB

open MoT.Srf MoT.Sfc MoT.SkB MoT.Sk26 MoT.Lev

/-- At the time `r` the past, seen from `r` up to a similarity, has a timed list which the curve reads, and in each bead the path is one
function `g` of the bead and the local time, up to a constant. -/
def Rooted (γ : ℝ) (g : DBead γ 1 × ℝ → ℝ × ℝ) (h : PlaneField) (c : Contour) (Z : ℝ → ℝ × ℝ) (r : ℝ) : Prop :=
  ∃ s h' c', Seen γ h c r s h' c' ∧ (∃ L V F b, HalfLift γ h' c' 0 .left L V F b ∧ HalfRead γ h' c' 0 .left L V b) ∧
    ∀ L V F b, HalfLift γ h' c' 0 .left L V F b → ∀ n l p, L n = some (l, p) → ∃ m : ℝ × ℝ,
      ∀ᵐ u, u ∈ beadTimes c' 0 .left (V n) → Z (r - u) = g (DBead.mk γ p, u - sInf (beadTimes c' 0 .left (V n))) - m

/-- A good sample: field `h`, curve `c`, path `Z`. -/
structure Good (γ : ℝ) (g : DBead γ 1 × ℝ → ℝ × ℝ) (h : PlaneField) (c : Contour) (Z : ℝ → ℝ × ℝ) : Prop where
  cont : Continuous Z
  /-- 27.U1 -/
  bead : ∀ a b : ℝ≥0, IsGap (ancFree fun t : ℝ≥0 => Z t) a b → ∀ s t : ℝ, a < s → s < t → t < b → ∃ q₀ < (b : ℝ), ∀ q : ℚ, q₀ < q → (q : ℝ) < b →
        let D : Region := onSphere (win (c.interval a b))
        ∃ E, IsComp (openHalf c q .left) E ∧ (∀ u ∈ Icc s t, (q : ℝ) - u ∈ interior (beadTimes c q .left E)) ∧
          beadTimes c q .left E ⊆ Icc 0 (q - a) ∧ E ⊆ D ∧ IsComp (D \ (fun u => pt (c.η u)) '' Icc (q : ℝ) b) E ∧
          ∀ᵐ u ∂volume.restrict (Icc s t), pt (c.η u) ∈ E
  /-- 26.D -/
  disk : ∀ a b : ℝ≥0, IsGap (ancFree fun t : ℝ≥0 => Z t) a b → ∃ q, IsTimedDisk γ h c a b q
  rooted : ∀ r : ℚ, Rooted γ g h c Z r

variable {γ : ℝ} {g : DBead γ 1 × ℝ → ℝ × ℝ} {h h₁ : PlaneField} {c c₁ : Contour} {Z Z₁ : ℝ → ℝ × ℝ} {a b : ℝ≥0} {q : TDisk}

/-- The bead over `[s,t]` seen from a rational time near the end of the gap. -/
theorem Good.gap_read (hthin : 2 < γ ^ 2) (G : Good γ g h c Z) (hg : IsGap (ancFree fun t : ℝ≥0 => Z t) a b) (T : IsTimedDisk γ h c a b q)
    {s t : ℝ} (h1 : a < s) (h2 : s < t) (h3 : t < b) :
    ∃ q₀ < (b : ℝ), ∀ r : ℚ, q₀ < r → (r : ℝ) < b → ∃ h' c' E p F B, ∃ m : ℝ × ℝ,
      Read γ h' c' (a - r) (b - r) 0 q E p F B ∧ (∀ u ∈ Icc s t, (r : ℝ) - u ∈ beadTimes c' 0 .left E) ∧
        (∀ᵐ u ∂volume.restrict (Icc s t), pt (c'.η (u - r)) ∈ E) ∧
        ∀ᵐ u, u ∈ beadTimes c' 0 .left E → Z (r - u) = g (DBead.mk γ p, u - sInf (beadTimes c' 0 .left E)) - m := by
  obtain ⟨q₀, hq₀, H⟩ := G.bead a b hg s t h1 h2 h3
  refine ⟨max q₀ a, max_lt hq₀ (by exact_mod_cast hg.lt), fun r hr hrb => ?_⟩
  obtain ⟨E, e1, e2, e3, -, e5, e6⟩ := H r ((le_max_left _ _).trans_lt hr) hrb
  have har : (a : ℝ) < r := (le_max_right _ _).trans_lt hr
  obtain ⟨σ, h', c', S, ⟨L, V, F, B, hL, hR⟩, hrule⟩ := G.rooted r
  set A := ah σ (c.η r) S.ne with hA
  have hE : IsComp (openHalf c' 0 .left) (A '' E) := S.openHalf ▸ comp_image A e1
  obtain ⟨n, ⟨hn, hVn⟩, -⟩ := hL.all _ hE
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨m, hm⟩ := hrule L V F B hL n l p hp
  have hbl := (hL.entry n l p hp).2
  have hpt : ∀ u, pt (c'.η (u - r)) = A (pt (c.η u)) := fun u => by
    rw [S.curve_eq, add_sub_cancel]; rfl
  refine ⟨h', c', A '' E, p, F n, B n, m, ?_, fun u hu => ?_, ?_, ?_⟩
  · refine ⟨S.timed T, by linarith, by linarith, ?_, ?_, hVn ▸ hbl, ?_, ?_, ?_, ?_⟩
    · have h4 := comp_image A e5
      rw [image_sdiff A.injective, ← S.interval, image_image] at h4
      have h5 : (fun u => pt (c'.η u)) '' Icc 0 ((b : ℝ) - r) = (fun u => A (pt (c.η u))) '' Icc (r : ℝ) b := by
        have h6 : Icc 0 ((b : ℝ) - r) = (fun u => u - (r : ℝ)) '' Icc (r : ℝ) b := by rw [image_sub_const_Icc, sub_self]
        rw [h6, image_image]
        exact image_congr fun u _ => hpt u
      rw [h5]; exact h4
    · rw [S.beadTimes]
      simpa using e3
    · obtain ⟨o, d, -, h5, h6⟩ := (hR.thin hthin).1 n hn
      exact ⟨o, d, h5, hVn ▸ h6⟩
    · intro u hu hl
      rw [← hVn] at hu hl
      exact (hR.opening n hn u hu).2 hl
    · intro u hu hl
      rw [← hVn] at hu hl
      exact (hR.closing n hn u hu).2 hl
    · obtain ⟨τ, h5, -, h7, h8⟩ := hR.untimed n l p hp
      exact ⟨τ, h5, hVn ▸ h7, h8⟩
  · rw [S.beadTimes]
    exact interior_subset (e2 u hu)
  · filter_upwards [e6] with u hu
    rw [hpt]
    exact mem_image_of_mem A hu
  · rw [← hVn]; exact hm

/-- Two times in a gap. -/
theorem Good.pair_same (hthin : 2 < γ ^ 2) (G : Good γ g h c Z) (G₁ : Good γ g h₁ c₁ Z₁) (hg : IsGap (ancFree fun t : ℝ≥0 => Z t) a b)
    (hg₁ : IsGap (ancFree fun t : ℝ≥0 => Z₁ t) a b) (T : IsTimedDisk γ h c a b q) (T₁ : IsTimedDisk γ h₁ c₁ a b q)
    {s t : ℝ} (h1 : a < s) (h2 : s < t) (h3 : t < b) : Z t - Z s = Z₁ t - Z₁ s := by
  obtain ⟨q₀, hq₀, H⟩ := G.gap_read hthin hg T h1 h2 h3
  obtain ⟨q₁, hq₁, H₁⟩ := G₁.gap_read hthin hg₁ T₁ h1 h2 h3
  obtain ⟨r, hr, hrb⟩ := exists_rat_btwn (max_lt hq₀ hq₁)
  obtain ⟨h', c', E, p, F, B, m, R, i1, i2, i3⟩ := H r ((le_max_left _ _).trans_lt hr) hrb
  obtain ⟨h'', c'', E', p', F', B', m', R', i1', i2', i3'⟩ := H₁ r ((le_max_right _ _).trans_lt hr) hrb
  have hne : (ae (volume.restrict (Icc s t))).NeBot := by
    rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]
    linarith
  obtain ⟨u, ⟨hu1, hu2⟩, hu⟩ := ((i2.and i2').and (ae_restrict_mem measurableSet_Icc)).exists
  have hw : (((u - a).toNNReal : ℝ≥0) : ℝ) = u - a := Real.coe_toNNReal _ (by linarith [hu.1])
  have e : (a : ℝ) - r + (u - a) = u - r := by ring
  obtain ⟨hJ, hp⟩ := R.unique R' (w := (u - a).toNNReal) (by rw [hw]; linarith [hu.2]) (by rw [hw, e]; exact hu1) (by rw [hw, e]; exact hu2)
  -- the difference of the two paths is constant
  have hc : ∀ᵐ v ∂volume.restrict (Icc s t), Z v - Z₁ v = m' - m := by
    have h4 : ∀ᵐ v : ℝ, ((r : ℝ) - v ∈ beadTimes c' 0 .left E → Z v - Z₁ v = m' - m) := by
      have h5 : ∀ᵐ v : ℝ, v ∈ beadTimes c' 0 .left E → Z (r - v) - Z₁ (r - v) = m' - m := by
        filter_upwards [i3, i3'] with v j j' hv
        rw [j hv, j' (hJ ▸ hv), hJ, hp]
        abel
      have h6 := (Measure.measurePreserving_sub_left (volume : Measure ℝ) (r : ℝ)).quasiMeasurePreserving.ae h5
      filter_upwards [h6] with v hv hvJ
      simpa using hv hvJ
    filter_upwards [ae_restrict_of_ae h4, ae_restrict_mem measurableSet_Icc] with v h7 h8 using h7 (i1 v h8)
  have hall : EqOn (fun v => Z v - Z₁ v) (fun _ => m' - m) (Icc s t) :=
    Measure.eqOn_Icc_of_ae_eq volume h2.ne hc (G.cont.sub G₁.cont).continuousOn continuousOn_const
  have h4 : Z s - Z₁ s = Z t - Z₁ t := (hall (left_mem_Icc.2 h2.le)).trans (hall (right_mem_Icc.2 h2.le)).symm
  rw [sub_eq_sub_iff_add_eq_add] at h4 ⊢
  rw [← h4, add_comm]

/-- **Same gap, same timed disk, same increments.** -/
theorem Good.gap_same (hthin : 2 < γ ^ 2) (G : Good γ g h c Z) (G₁ : Good γ g h₁ c₁ Z₁) (hg : IsGap (ancFree fun t : ℝ≥0 => Z t) a b)
    (hg₁ : IsGap (ancFree fun t : ℝ≥0 => Z₁ t) a b) (T : IsTimedDisk γ h c a b q) (T₁ : IsTimedDisk γ h₁ c₁ a b q)
    {t : ℝ} (h1 : a < t) (h2 : t < b) : Z t - Z a = Z₁ t - Z₁ a := by
  have hn : (𝓝[>] (a : ℝ)).NeBot := inferInstance
  have h3 : Tendsto (fun s => Z t - Z s) (𝓝[>] (a : ℝ)) (𝓝 (Z t - Z a)) :=
    ((continuous_const.sub G.cont).tendsto _).mono_left nhdsWithin_le_nhds
  have h4 : Tendsto (fun s => Z₁ t - Z₁ s) (𝓝[>] (a : ℝ)) (𝓝 (Z₁ t - Z₁ a)) :=
    ((continuous_const.sub G₁.cont).tendsto _).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique (h3.congr' ?_) h4
  filter_upwards [Ioo_mem_nhdsGT h1] with s hs using G.pair_same hthin G₁ hg hg₁ T T₁ hs.1 hs.2 h2

end MoT.S27UB
