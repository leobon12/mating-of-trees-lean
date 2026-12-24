import MoT.S27OADDef
import MoT.S27OAE
import MoT.Pf.S27_F1b
import MoT.S27OAB
import MoT.S35S4BB
import MoT.SRO5A

/-! # Definitions and lemmas for `S27OAF` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.For MoT.S27F6

variable {γ p : ℝ} {s : Side} {F F' : Forest γ s} {φ φ' : Pos → Pos} {E : ℝ≥0 → ℝ≥0} {v t : ℝ≥0} {Θ : Looptree F.path ≃ₜ Looptree F'.path}

/-- The time and the path are read from the jumps. -/
def Clocked (p : ℝ) (x : ℝ≥0 → ℝ) : Prop :=
  (∀ t : ℝ≥0, Tendsto (fun δ : ℝ => p / cStable p * δ ^ p * ({r | r ≤ t ∧ δ < jump x r}.ncard : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ))) ∧
    x = fun t => Pf.S27_F1.Phi 1 p (markMeasure (jumps x) (jump x)) t

theorem mem_circ (H : Reg F) (hv : v ∈ jumps F.path) (t : ℝ≥0) : Lev.contour F.path t ∈ circ F.path v ↔ contourPt γ bare F t ∈ closedDisk F v := by
  constructor
  · rintro ⟨u, hu, h⟩
    rw [← (contourPt_inj H).2 h]
    exact ((disk_circle H hv).symm ▸ mem_image_of_mem _ hu :
      contourPt γ bare F (circleTime F.path v u) ∈ closedDisk F v ∩ range (contourPt γ bare F)).1
  · intro h
    have h1 : contourPt γ bare F t ∈ closedDisk F v ∩ range (contourPt γ bare F) := ⟨h, mem_range_self t⟩
    rw [disk_circle H hv] at h1
    obtain ⟨u, hu, h2⟩ := h1
    exact ⟨u, hu, (contourPt_inj H).1 h2⟩

theorem Iso.pre (I : Iso F F' φ φ' E) (H : Reg F) (H' : Reg F')
    (hΘ : ∀ t t', Θ (Lev.contour F.path t) = Lev.contour F'.path t' ↔ φ (contourPt γ bare F t) = contourPt γ bare F' t') : Pre F.path F'.path Θ E where
  start := (hΘ 0 0).2 (by rw [← origin_eq H, ← origin_eq H', I.start])
  bij := I.bij
  circ := fun v hv => by
    have hv' := I.bij.mapsTo hv
    obtain ⟨d1, d2⟩ := I.disk H H' hv
    apply Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨t, rfl⟩ := contour_surj z
      obtain ⟨t', ht'⟩ := contour_surj (Θ (Lev.contour F.path t))
      rw [← ht', mem_circ H' hv', ← (hΘ t t').1 ht'.symm]
      exact d1 ((mem_circ H hv t).1 hz)
    · intro w hw
      obtain ⟨z, rfl⟩ := Θ.surjective w
      obtain ⟨t, rfl⟩ := contour_surj z
      obtain ⟨t', ht'⟩ := contour_surj (Θ (Lev.contour F.path t))
      refine mem_image_of_mem Θ ((mem_circ H hv t).2 ?_)
      rw [← ht', mem_circ H' hv', ← (hΘ t t').1 ht'.symm] at hw
      have := d2 hw
      rwa [I.left _ (contour_sub H t)] at this

theorem disk_pole (H : Reg F) (hv : v ∈ jumps F.path) : diskPt γ bare F v pole = contourPt γ bare F (circleTime F.path v 0) := by
  have h0 : (0 : ℝ) ∈ Icc 0 (jump F.path v) := ⟨le_rfl, H.path.up v⟩
  have h : F.onCircle v 0 = pole := by
    unfold Forest.onCircle
    rw [ite_eq_left hv, bdryPt_eq]
    cases s
    · show bp _ (jump F.path v - 0) = pole
      rw [sub_zero]; exact (H.disk v hv).bp_end
    · exact bp_zero
  rw [← diskPt_circle H hv h0, h]

theorem Iso.affine (I : Iso F F' φ φ' E) (H : Reg F) (H' : Reg F') (P : Pre F.path F'.path Θ E)
    (hΘ : ∀ t t', Θ (Lev.contour F.path t) = Lev.contour F'.path t' ↔ φ (contourPt γ bare F t) = contourPt γ bare F' t') (hv : v ∈ jumps F.path) :
    ∃ a b : ℝ, 0 < a ∧ (F.disk v).rep = chg γ hWin (affChart a b) (F'.disk (E v)).rep ∧
      ∀ w ∈ closure (pt '' {z : ℂ | 0 < z.im}), φ (diskPt γ bare F v w) = diskPt γ bare F' (E v) (atInfinity (affChart a b) w) := by
  obtain ⟨ψ, h1, h2, h3⟩ := I.chart v hv
  have hr : φ (diskPt γ bare F v pole) = diskPt γ bare F' (E v) pole := by
    rw [disk_pole H hv, disk_pole H' (I.bij.mapsTo hv)]
    exact (hΘ _ _).1 (P.root H.path H'.path hv)
  have hp : pole ∈ closure (pt '' {z : ℂ | 0 < z.im}) := by rw [closure_half]; exact Or.inl rfl
  have hφ : ContinuousOn (fun w => φ (diskPt γ bare F v w)) (closure (pt '' {z : ℂ | 0 < z.im})) :=
    I.cont.comp (diskPt_cont F v).continuousOn fun w hw => disk_sub H hv (mem_image_of_mem _ hw)
  have hc : Continuous fun q : Pos => q.2.2 s (E v) :=
    (continuous_apply (E v)).comp ((continuous_apply s).comp (continuous_snd.comp continuous_snd))
  have hcd : ∀ w, (diskPt γ bare F' (E v) w).2.2 s (E v) = w := fun w => by rw [diskPt_eq]; simp
  have ht : Tendsto (fun n => pt (ψ (high n))) atTop (𝓝 pole) := by
    have k1 : Tendsto (fun n => pt (high n)) atTop (𝓝[closure (pt '' {z : ℂ | 0 < z.im})] pole) :=
      tendsto_nhdsWithin_iff.2 ⟨high_pole, Eventually.of_forall fun n => subset_closure (mem_image_of_mem pt (high_mem n))⟩
    have k2 := (hc.tendsto _).comp ((hφ pole hp).tendsto.comp k1)
    rw [hr, hcd] at k2
    refine k2.congr fun n => ?_
    show (φ (diskPt γ bare F v (pt (high n)))).2.2 s (E v) = _
    rw [h3 _ (high_mem n), hcd]
  obtain ⟨a, b, ha, he⟩ := affine_of_tendsto h1 ht
  refine ⟨a, b, ha, h2.trans (SRO5.chg_congr γ _ he), ?_⟩
  refine Set.EqOn.of_subset_closure (s := pt '' {z : ℂ | 0 < z.im}) ?_ hφ
    ((diskPt_cont F' _).comp (S35S4B.continuous_affSph b ha)).continuousOn subset_closure subset_rfl
  rintro _ ⟨z, hz, rfl⟩
  show φ _ = diskPt γ bare F' (E v) (pt (affChart a b z))
  rw [h3 z hz, he hz]

theorem forest_ext (h1 : F.path = F'.path) (h2 : ∀ v ∈ jumps F.path, F.disk v = F'.disk v) : F = F' := by
  have h3 : F.disk = F'.disk := funext fun v => by
    by_cases hv : v ∈ jumps F.path
    · exact h2 v hv
    · rw [F.off v hv, F'.off v (h1 ▸ hv)]
  cases F; cases F'
  cases h1; cases h3
  rfl

end MoT.S27OA
