import MoT.S33J1E

/-!
# Piece 33.J1, part G: two charts of one surrounded disk (deterministic)

The good boundary points of the sweep of 29.N3a are dense, because the disks of the forest have full support. So the Moebius map between two sweeps of
one disk has no pole on the line (an increasing function on the circle has only one place where it starts again): it is affine, and the rooted disk and
the perimeter are the same (`circle_same`). `circle_inj`: two surrounded disks of one side are not disconnected at the same time.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1

variable {γ : ℝ} {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {e e' s : Side} {v v' : ℝ≥0} {U U' : Set ℂ}
  {b b' : Sweep}

/-- The disks of the forests can be read in every chart. -/
def NiceDisks (γ : ℝ) (x : HField × Curve) : Prop :=
  ∀ e v g, RDisk.mk γ g = (forestOf γ x e).disk v → 0 < perim γ g → S34J1.Nice γ g

theorem Nice.dense (h : Nice γ x N e v U b) (hg : S34J1.Nice γ (bubbleField γ x.1 b)) {B : Set ℝ} (hB : IsOpen B) (hn : B.Nonempty) :
    ∃ y ∈ B, y ∈ good γ x N e v b := by
  by_contra hcon
  push Not at hcon
  exact (hg.diffuse.2 B (subset_univ _) hB hn).ne' (measure_mono_null (fun y hy => hcon y hy) h.ae)

/-- **The Moebius map between two sweeps has no pole on the line.** -/
theorem no_real_pole {f f' : ℝ → ℝ≥0} {m k p q : ℝ} (hdet : 0 < m * q - k * p) {S : Set ℝ}
    (hS : ∀ B : Set ℝ, IsOpen B → B.Nonempty → ∃ y ∈ B, y ∈ S)
    (h1 : ∀ y y', along e y < along e y' → f y < f y') (h2 : ∀ y y', along e y < along e y' → f' y < f' y')
    (h3 : ∀ y ∈ S, p * y + q ≠ 0 → f' (mob m k p q y) = f y) : p = 0 := by
  by_contra hp
  obtain ⟨y, hy, hyS⟩ := hS (Iio (-q / p)) isOpen_Iio ⟨-q / p - 1, by simp⟩
  obtain ⟨y', hy', hyS'⟩ := hS (Ioi (-q / p)) isOpen_Ioi ⟨-q / p + 1, by simp⟩
  have e1 : p * y + q = p * (y - -q / p) := by field_simp; ring
  have e2 : p * y' + q = p * (y' - -q / p) := by field_simp; ring
  have a1 : y - -q / p < 0 := sub_neg.2 hy
  have a2 : 0 < y' - -q / p := sub_pos.2 hy'
  have n1 : p * y + q ≠ 0 := by rw [e1]; exact mul_ne_zero hp a1.ne
  have n2 : p * y' + q ≠ 0 := by rw [e2]; exact mul_ne_zero hp a2.ne'
  have h4 : (p * y + q) * (p * y' + q) < 0 := by
    rw [e1, e2, show p * (y - -q / p) * (p * (y' - -q / p)) = p ^ 2 * ((y - -q / p) * (y' - -q / p)) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) (mul_neg_of_neg_of_pos a1 a2)
  have hlt : y < y' := lt_trans (mem_Iio.1 hy) hy'
  have h5 : mob m k p q y' < mob m k p q y := by
    rw [← sub_neg, mob_sub n1 n2]
    exact div_neg_of_pos_of_neg (mul_pos hdet (sub_pos.2 hlt)) h4
  cases e
  · have g1 := h1 y y' (by rw [along_left, along_left]; exact hlt)
    have g2 := h2 _ _ (show along .left (mob m k p q y') < along .left (mob m k p q y) by rw [along_left, along_left]; exact h5)
    rw [h3 y hyS n1, h3 y' hyS' n2] at g2
    exact lt_asymm g1 g2
  · have g1 := h1 y' y (by rw [along_right, along_right]; exact neg_lt_neg hlt)
    have g2 := h2 _ _ (show along .right (mob m k p q y) < along .right (mob m k p q y') by rw [along_right, along_right]; exact neg_lt_neg h5)
    rw [h3 y hyS n1, h3 y' hyS' n2] at g2
    exact lt_asymm g1 g2

/-- Two charts which differ by an affine map give the same rooted disk. -/
theorem same_of_affine {h : HField} (hb' : IsBubble (capOf x.2) e' U b') {α β : ℝ} (hα : 0 < α)
    (hF : ∀ z ∈ IGBlueprint.H, b.F (pt z) = b'.F (pt (α * z + β))) : bubbleField γ h b = chg γ hWin (affChart α β) (bubbleField γ h b') := by
  obtain ⟨-, f2, f3⟩ := S13C0.chart_fin (bub_chart hb') no_pole
  have hU : U ⊆ IGBlueprint.H := by
    obtain ⟨z, -, e⟩ := hb'.comp; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hconf : Conf (localCoord b'.F) hWin hWin := ⟨f2, f3.injOn, fun z hz => by
    obtain ⟨w, hw, e⟩ := f3.mapsTo hz
    exact (pt_inj e) ▸ hU hw⟩
  unfold bubbleField
  rw [chg_comp γ hconf (S35S4B.confOnto_aff β hα).conf]
  exact S13C0.chg_congr h fun z hz => congrArg value (hF z hz)

theorem nice_perim {g : HField} (hg : S34J1.Nice γ g) {α : ℝ} (β : ℝ) (hα : 0 < α) :
    perim γ (chg γ hWin (affChart α β) g) = perim γ g := by
  have h1 := hg.rule α β 0 1 (by simpa using hα)
  rw [← S34J1.aff_eq] at h1
  unfold perim
  rw [h1, Measure.map_apply (S34J1.lineMob_meas _ _ _ _) MeasurableSet.univ, preimage_univ]

/-- The good sweep of a surrounded disk, compared with any other sweep of it. -/
theorem Nice.same (h : Nice γ x N e v U b) (hg : S34J1.Nice γ (bubbleField γ x.1 b))
    (h' : IsBubble (capOf x.2) e U b') (ho : b'.op = ⊥) :
    RDisk.mk γ (bubbleField γ x.1 b') = RDisk.mk γ (bubbleField γ x.1 b) ∧ perim γ (bubbleField γ x.1 b') = perim γ (bubbleField γ x.1 b) := by
  obtain ⟨m, k, p, q, hdet, k1, -, k3⟩ := h.compare h'
  obtain rfl : p = 0 := no_real_pole hdet (S := good γ x N e v b) (fun B hB hn => h.dense hg hB hn) (fun y y' => h.mono) (fun y y' => h'.mono y y' (op_lt ho y))
    fun y hy hne => k3 y hy hne (op_lt ho _)
  rw [mul_zero, sub_zero] at hdet
  have hq : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hdet; exact lt_irrefl _ hdet
  have hα : 0 < m / q := by
    have : m / q = m * q / q ^ 2 := by field_simp
    rw [this]; exact div_pos hdet (by positivity)
  have hF : ∀ z ∈ IGBlueprint.H, b.F (pt z) = b'.F (pt (((m / q : ℝ) : ℂ) * z + ((k / q : ℝ) : ℂ))) := fun z hz => by
    rw [k1 z hz]
    congr 2
    rw [Complex.ofReal_zero, zero_mul, zero_add, add_div, mul_div_right_comm]
    push_cast
    rfl
  have h1 := S35S4B.same_symm hα (same_of_affine (γ := γ) (h := x.1) h' hα hF)
  refine ⟨?_, by rw [h1]; exact nice_perim hg _ (inv_pos.2 hα)⟩
  exact (Quot.sound ⟨_, _, inv_pos.2 hα, h1⟩ : RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b')).symm

/-- **Two sweeps of one surrounded disk give the same rooted disk, perimeter and kind.** -/
theorem circle_same (S : Smp γ x t N d φ) (D : NiceDisks γ x) (h : IsBubble (capOf x.2) e U b) (h' : IsBubble (capOf x.2) e U b') (ho : b.op = ⊥) :
    b'.op = ⊥ ∧ RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b') ∧
      perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b') := by
  have hd := S.glue.drives
  have hO := circle_inner hd h ho
  have ho' : b'.op = ⊥ := by by_contra h1; exact hO e (open_outer hd h' h1)
  obtain ⟨e₀, v, b₀, h0, -⟩ := exists_nice S h.comp hO
  obtain rfl := h0.side S.mono.injective h ho
  have hg := D _ v _ h0.disk (h0.per ▸ h0.jump)
  obtain ⟨a1, a2⟩ := h0.same hg h ho
  obtain ⟨a1', a2'⟩ := h0.same hg h' ho'
  exact ⟨ho', a1.trans a1'.symm, a2.trans a2'.symm⟩

/-- **Two surrounded disks of one side are not disconnected at the same time.** -/
theorem circle_inj (S : Smp γ x t N d φ) (h : IsBubble (capOf x.2) e U b) (h' : IsBubble (capOf x.2) e U' b') (ho : b.op = ⊥) (ho' : b'.op = ⊥)
    (ht : N (closeCap (capOf x.2) U) = N (closeCap (capOf x.2) U')) : U = U' := by
  have hd := S.glue.drives
  obtain ⟨e₀, v, b₀, h0, h1⟩ := exists_nice S h.comp (circle_inner hd h ho)
  obtain rfl := h0.side S.mono.injective h ho
  obtain ⟨e₁, v', b₁, h0', -⟩ := exists_nice S h'.comp (circle_inner hd h' ho')
  obtain rfl := h0'.side S.mono.injective h' ho'
  obtain rfl : v' = v := ((S.circ _).2 U b h ho).unique ⟨h0'.jump, ht.trans h0'.close⟩ ⟨h0.jump, h0.close⟩
  exact (h1 U' b₁ h0').symm

end MoT.S33J1
