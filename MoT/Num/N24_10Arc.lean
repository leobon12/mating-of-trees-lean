import MoT.Num.N24_10Def
import IGBlueprint.Lib.N17_3FinClock
import IGBlueprint.Lib.N62_7FinCrv

/-!
# 24.10: closed interval images of curves

`IsArc c S`: `S` is the image of a closed time interval of the curve `c`. The word does not depend on the clock of `c` (`arc_fun`), it is carried by maps
(`arc_map`) and by parts (`arc_part`). `thin_iff`: `ThinInterval` in this word.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib
open scoped Real

namespace MoT.Num.N24_10

local notation "I" => unitInterval

/-- `S` is the image of a closed time interval of `c`. -/
def IsArc (c : Curve) (S : Set Sph) : Prop := ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ S = c.run '' Icc s t

/-- Thin intervals in terms of `IsArc`. -/
theorem thin_iff {A : Curve} {δ r : ℝ} : ThinInterval A δ r ↔ ∃ S, IsArc A S ∧ δ ≤ diam (pt ⁻¹' S) ∧ ∀ z, ¬ closedBall z r ⊆ pt ⁻¹' S := by
  constructor
  · rintro ⟨s, hs, t, ht, hst, h1, h2⟩
    exact ⟨_, ⟨s, hs, t, ht, hst, rfl⟩, h1, h2⟩
  · rintro ⟨_, ⟨s, hs, t, ht, hst, rfl⟩, h1, h2⟩
    exact ⟨s, hs, t, ht, hst, h1, h2⟩

/-- A thin interval is thin for a smaller diameter and a larger radius. -/
theorem thin_mono {A : Curve} {δ δ' r r' : ℝ} (hδ : δ' ≤ δ) (hr : r ≤ r') (h : ThinInterval A δ r) : ThinInterval A δ' r' := by
  obtain ⟨s, hs, t, ht, hst, h1, h2⟩ := h
  exact ⟨s, hs, t, ht, hst, hδ.trans h1, fun z hz => h2 z ((closedBall_subset_closedBall hr).trans hz)⟩

/-- A monotone clock maps closed intervals onto closed intervals. -/
theorem image_clk {φ : ℝ → ℝ} (hm : MonotoneOn φ I) (hs : SurjOn φ I I) {s t : ℝ} (hsI : s ∈ I) (htI : t ∈ I) (hst : s ≤ t)
    (hM : MapsTo φ I I) : φ '' Icc s t = Icc (φ s) (φ t) := by
  have hsub : Icc s t ⊆ I := Icc_subset_Icc hsI.1 htI.2
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨hm hsI (hsub hu) hu.1, hm (hsub hu) htI hu.2⟩
  · obtain ⟨u, hu, rfl⟩ := hs (show y ∈ I from ⟨(hM hsI).1.trans hy.1, hy.2.trans (hM htI).2⟩)
    rcases lt_or_ge u s with h1 | h1
    · exact ⟨s, ⟨le_rfl, hst⟩, le_antisymm hy.1 (hm hu hsI h1.le)⟩
    rcases lt_or_ge t u with h2 | h2
    · exact ⟨t, ⟨hst, le_rfl⟩, le_antisymm (hm htI hu h2.le) hy.2⟩
    · exact ⟨u, ⟨h1, h2⟩, rfl⟩

/-- The closed interval images can be read from any parametrization. -/
theorem arc_fun {q : ℝ → Sph} (hq : ContinuousOn q I) {S : Set Sph} :
    IsArc (Curve.ofFun q) S ↔ ∃ s ∈ I, ∃ t ∈ I, s ≤ t ∧ S = q '' Icc s t := by
  obtain ⟨φ, hφ⟩ := N17_3Fin.clocked_fun hq
  have key : ∀ s ∈ I, ∀ t ∈ I, s ≤ t → (Curve.ofFun q).run '' Icc (φ s) (φ t) = q '' Icc s t := fun s hs t ht hst => by
    rw [← image_clk hφ.mono hφ.surj hs ht hst hφ.maps, image_image]
    exact image_congr fun u hu => hφ.run u ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  constructor
  · rintro ⟨s', hs', t', ht', hst, rfl⟩
    obtain ⟨s, hs, rfl⟩ := hφ.surj hs'
    obtain ⟨t, ht, rfl⟩ := hφ.surj ht'
    rcases le_total s t with h | h
    · exact ⟨s, hs, t, ht, h, key s hs t ht h⟩
    · refine ⟨s, hs, s, hs, le_rfl, ?_⟩
      rw [← key s hs s hs le_rfl, le_antisymm hst (hφ.mono ht hs h)]
  · rintro ⟨s, hs, t, ht, hst, rfl⟩
    exact ⟨φ s, hφ.maps hs, φ t, hφ.maps ht, hφ.mono hs ht hst, (key s hs t ht hst).symm⟩

/-- The closed interval images of the image of a curve. -/
theorem arc_map {c : Curve} {F : Sph → Sph} (hF : ContinuousOn F c.trace) {S : Set Sph} :
    IsArc (c.map F) S ↔ ∃ S', IsArc c S' ∧ S = F '' S' := by
  have hq : ContinuousOn (F ∘ c.run) I := hF.comp (N17_2Window.continuous_run c).continuousOn fun u hu => mem_image_of_mem _ hu
  rw [show c.map F = Curve.ofFun (F ∘ c.run) from rfl, arc_fun hq]
  constructor
  · rintro ⟨s, hs, t, ht, hst, rfl⟩
    exact ⟨_, ⟨s, hs, t, ht, hst, rfl⟩, image_comp _ _ _⟩
  · rintro ⟨_, ⟨s, hs, t, ht, hst, rfl⟩, rfl⟩
    exact ⟨s, hs, t, ht, hst, (image_comp _ _ _).symm⟩

/-- An interval of times in `[a, b]` is an arc of the part. -/
theorem arc_part {c : Curve} {a b s t : ℝ} (h1 : a ≤ s) (hst : s ≤ t) (h2 : t ≤ b) : IsArc (c.part a b) (c.run '' Icc s t) := by
  have hq : ContinuousOn (fun s => c.run (a + (b - a) * s)) I := ((N17_2Window.continuous_run c).comp (by fun_prop)).continuousOn
  rw [show c.part a b = Curve.ofFun fun s => c.run (a + (b - a) * s) from rfl, arc_fun hq]
  rcases (h1.trans (hst.trans h2)).eq_or_lt with h | h
  · subst h
    obtain rfl : s = a := le_antisymm (hst.trans h2) h1
    obtain rfl : t = s := le_antisymm h2 hst
    exact ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, le_rfl, by simp⟩
  · have hd : 0 < b - a := sub_pos.2 h
    refine ⟨(s - a) / (b - a), ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, (t - a) / (b - a),
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).2 (by linarith)⟩, div_le_div_of_nonneg_right (by linarith) hd.le, ?_⟩
    have e : Icc s t = (fun x => a + (b - a) * x) '' Icc ((s - a) / (b - a)) ((t - a) / (b - a)) := by
      ext x
      constructor
      · intro hx
        exact ⟨(x - a) / (b - a), ⟨div_le_div_of_nonneg_right (by linarith [hx.1]) hd.le, div_le_div_of_nonneg_right (by linarith [hx.2]) hd.le⟩,
          by field_simp; ring⟩
      · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
        rw [div_le_iff₀ hd] at hy1
        rw [le_div_iff₀ hd] at hy2
        exact ⟨by show s ≤ a + (b - a) * y; linarith, by show a + (b - a) * y ≤ t; linarith⟩
    rw [e, image_image]

theorem arc_sub {c : Curve} {S : Set Sph} (h : IsArc c S) : S ⊆ c.trace := by
  obtain ⟨s, hs, t, ht, -, rfl⟩ := h
  exact image_mono (Icc_subset_Icc hs.1 ht.2)

end MoT.Num.N24_10
