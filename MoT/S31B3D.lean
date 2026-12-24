import MoT.S31B3Def
import MoT.S31B2BA
import MoT.S33J1G

/-!
# Piece 31.B3, part D: the process after `u`, and the times of visit of a pair of disks

`net_shift`: `Y'_t = Y_{u+t} - Y_u`. `visit_any`: 35.S3b with uniqueness of the visit, for every disk. `pair_times`: if the fields of a disk of `x'` and
of a disk of `x` agree up to an affine map, then at almost every swept point the time of `x` is `u` plus the time of `x'`; at almost every other point the
point of `x` is on the real line or was visited up to the time `u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B3

open MoT.For MoT.Zip MoT.Sk31 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {e : Side} {U U' : Set ℂ} {b b' : Sweep}

/-! ## The clock -/

theorem Ready.clock (R : Ready γ x u) : StrictMono (natClock γ x) ∧ natClock γ x 0 = 0 ∧ (∀ v, natClock γ x (Zip.qnt γ x v) = v) ∧
    ∀ t, Zip.qnt γ x (natClock γ x t) = t := by
  obtain ⟨N, T, A⟩ := R.tame
  rw [A.clock, A.qnt]
  exact ⟨A.mono, A.zero, A.left, A.right⟩

theorem Ready.drives (R : Ready γ x u) : Drives (capOf x.2) x.2 := capOf_spec R.fine.drv

theorem Ready.close_pos (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) : 0 < closeNat γ x U := by
  have h := R.clock.1 (bubble_closes hb).1
  rwa [R.clock.2.1] at h

/-! ## The lists and the process -/

theorem affine_of (h : RDisk.mk γ (bubbleField γ x'.1 b') = RDisk.mk γ (bubbleField γ x.1 b)) :
    ∃ α β : ℝ, 0 < α ∧ bubbleField γ x'.1 b' = chg γ hWin (affChart α β) (bubbleField γ x.1 b) := by
  obtain ⟨α, β, h1, h2⟩ := S35S4B.same_of_mk h.symm
  exact ⟨α, β, h1, h2⟩

theorem perim_of (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) (h : RDisk.mk γ (bubbleField γ x'.1 b') = RDisk.mk γ (bubbleField γ x.1 b)) :
    perim γ (bubbleField γ x'.1 b') = perim γ (bubbleField γ x.1 b) := by
  obtain ⟨α, β, h1, h2⟩ := affine_of h
  rw [h2]; exact S33J1.nice_perim (R.fine.nice e U b hb) β h1

theorem cut_shift (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (e : Side) :
    cutList γ x' e = shiftList u (cutList γ x e) := by
  unfold cutList
  rw [S31B2B.shift_sum]
  choose f g h1 h2 h3 h4 using fun q : {U : Set ℂ // ∃ b, IsBubble (capOf x'.2) e U b} => T.disk e q.1 _ q.2.choose_spec
  have hlt : ∀ q, u < closeNat γ x (f q) := fun q => by
    rw [h2 q]; exact lt_add_of_pos_right _ (R'.close_pos q.2.choose_spec)
  let φ : {U : Set ℂ // ∃ b, IsBubble (capOf x'.2) e U b} →
      {i : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b} // u < (entry γ x i.1 i.2.choose).1} := fun q => ⟨⟨f q, g q, h1 q⟩, hlt q⟩
  have hφ : Function.Bijective φ := by
    constructor
    · intro p q hpq
      have h5 : f p = f q := congrArg (fun i => i.1.1) hpq
      have h6 := h2 p
      rw [h5, h2 q] at h6
      exact Subtype.ext (R'.fine.one e _ _ _ _ p.2.choose_spec q.2.choose_spec (add_left_cancel h6).symm)
    · rintro ⟨⟨U, hU⟩, hu⟩
      obtain ⟨U', b', hb', hc⟩ := T.back e U _ hU.choose_spec hu
      refine ⟨⟨U', b', hb'⟩, Subtype.ext (Subtype.ext ?_)⟩
      exact R.fine.one e _ _ _ _ (h1 _) hU.choose_spec ((h2 _).trans hc.symm)
  ext A hA
  rw [Measure.sum_apply _ hA, Measure.sum_apply _ hA, ← (Equiv.ofBijective φ hφ).tsum_eq]
  refine tsum_congr fun q => ?_
  congr 2
  have hb := (φ q).1.2.choose_spec
  obtain ⟨k1, k2⟩ := R.fine.two e _ _ _ (h1 q) hb
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show closeNat γ x' q.1 = closeNat γ x (f q) - u
    rw [h2 q, add_tsub_cancel_left]
  · exact (perim_of R (h1 q) (h3 q)).trans k2
  · exact (h3 q).trans k1

theorem net_shift (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (e : Side) (t : ℝ≥0) :
    netPath γ x' e t = netPath γ x e (u + t) - netPath γ x e u := by
  unfold netPath
  rw [cut_shift R R' T, S31B5B.comp_shift (R.sides.conv e)]
  ring

/-! ## Two suprema -/

theorem sup_shift {S S' : Set ℝ≥0} (hb : BddAbove S) (hn : S'.Nonempty) (h : ∀ w, w ∈ S' ↔ u + w ∈ S) : sSup S = u + sSup S' := by
  have hb' : BddAbove S' := by
    obtain ⟨B, hB⟩ := hb
    exact ⟨B, fun w hw => le_add_self.trans (hB ((h w).1 hw))⟩
  obtain ⟨w₀, h0⟩ := hn
  refine le_antisymm (csSup_le ⟨_, (h w₀).1 h0⟩ fun v hv => ?_) ?_
  · rcases le_total u v with huv | huv
    · obtain ⟨w, rfl⟩ := exists_add_of_le huv
      exact add_le_add_right (le_csSup hb' ((h w).2 hv)) u
    · exact huv.trans le_self_add
  · have h1 : u ≤ sSup S := le_self_add.trans (le_csSup hb ((h w₀).1 h0))
    obtain ⟨m, hm⟩ := exists_add_of_le h1
    rw [hm]
    refine add_le_add_right (csSup_le ⟨w₀, h0⟩ fun w hw => ?_) u
    have := le_csSup hb ((h w).1 hw)
    rw [hm] at this
    exact le_of_add_le_add_left this

/-! ## The times of visit -/

/-- The times before the disconnection of `U` at which the process is below the level of the point at the coordinate `z`. -/
def below (γ : ℝ) (x : HField × Curve) (e : Side) (U : Set ℂ) (z : ℝ) : Set ℝ≥0 :=
  {w | w < closeNat γ x U ∧ netPath γ x e w < netPath γ x e (closeNat γ x U) + z}

theorem visit_any (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) :
    ∀ᵐ y ∂rootLen γ (bubbleField γ x.1 b),
      (((along e y : ℝ) : EReal) < b.op ∧ below γ x e U (zCoord γ e (bubbleField γ x.1 b) y) = ∅) ∨
      (b.op < (along e y : ℝ) ∧ OnceAt (capOf x.2) (b.T y) ∧
        natClock γ x (b.T y) = sSup (below γ x e U (zCoord γ e (bubbleField γ x.1 b) y))) := by
  obtain ⟨d, V, -⟩ := R.vis e
  by_cases ho : b.op = ⊥
  · obtain ⟨v, hv, ht⟩ := (V.mat.all U b hb).1 ho
    obtain ⟨U₁, b₁, hb₁, ho₁, ht₁, -, -, hy⟩ := V.circ.1 v hv
    obtain rfl : U₁ = U := V.close _ _ _ _ hb₁ hb (ht₁.trans ht.symm)
    have h1 := same_circle (R := fun y => OnceAt (capOf x.2) (b₁.T y)) (bubble_sub hb) hb hb₁ ho ho₁ (V.nice U₁ b hb) (hy.mono fun y h => ⟨h.1, h.1⟩)
    filter_upwards [visit_circle V hb ho, h1] with y h2 h5
    obtain ⟨y', h3, h4, -⟩ := h5
    exact Or.inr ⟨by rw [ho]; exact EReal.bot_lt_coe _, h4 ▸ h3, h2⟩
  · obtain ⟨-, -, A, -, -, hy⟩ := V.ext _ b hb ho
    filter_upwards [visit_bead V hb ho, hy] with y h1 h2
    refine h1.imp (fun h => ⟨h.1, eq_empty_of_forall_notMem fun w hw => (h.2 w hw.1).not_gt hw.2⟩) fun h => ⟨h.1, (h2 h.1).1, h.2⟩

/-- The two lengths of a pair of disks. -/
theorem pair_len (R : Ready γ x u) (hb : IsBubble (capOf x.2) e U b) {α β : ℝ} (hα : 0 < α)
    (hf : bubbleField γ x'.1 b' = chg γ hWin (affChart α β) (bubbleField γ x.1 b)) :
    rootLen γ (bubbleField γ x.1 b) = (rootLen γ (bubbleField γ x'.1 b')).map (fun y => α * y + β) ∧
      ∀ y, zCoord γ e (bubbleField γ x'.1 b') y = zCoord γ e (bubbleField γ x.1 b) (α * y + β) := by
  have h1 := (R.fine.nice e U b hb).rule α β 0 1 (by simpa using hα)
  rw [← S34J1.aff_eq, ← hf] at h1
  have hm : Measurable (lineMob 1 (-β) (-0) α) := lineMob_meas _ _ _ _
  have hinv : ∀ y : ℝ, lineMob 1 (-β) (-0) α y = (y - β) / α := fun y => by unfold lineMob; congr 1 <;> ring
  have ha : Measurable fun y : ℝ => α * y + β := by fun_prop
  constructor
  · rw [h1, Measure.map_map ha hm]
    have : (fun y : ℝ => α * y + β) ∘ lineMob 1 (-β) (-0) α = id := funext fun y => by
      show α * lineMob 1 (-β) (-0) α y + β = y
      rw [hinv]; field_simp; ring
    rw [this, Measure.map_id]
  · intro y
    unfold zCoord
    rw [h1, Measure.map_apply hm (measurableSet_le (along_cont e).measurable measurable_const)]
    congr 2
    ext v
    show along e (lineMob 1 (-β) (-0) α v) ≤ along e y ↔ along e v ≤ along e (α * y + β)
    rw [hinv]
    unfold along
    have h2 : -e.sign * (α * y + β) - -e.sign * v = α * (-e.sign * y - -e.sign * ((v - β) / α)) := by field_simp; ring
    constructor
    · intro h
      have := mul_nonneg hα.le (sub_nonneg.2 h)
      linarith
    · intro h
      have : 0 ≤ α * (-e.sign * y - -e.sign * ((v - β) / α)) := by rw [← h2]; linarith
      exact sub_nonneg.1 (nonneg_of_mul_nonneg_right this hα)

/-- **The times of a pair of disks.** -/
theorem pair_times (R : Ready γ x u) (R' : Ready γ x' u) (T : Triple γ x x' u) (hb : IsBubble (capOf x.2) e U b)
    (hb' : IsBubble (capOf x'.2) e U' b') (ht : closeNat γ x U = u + closeNat γ x' U') {α β : ℝ} (hα : 0 < α)
    (hf : bubbleField γ x'.1 b' = chg γ hWin (affChart α β) (bubbleField γ x.1 b)) :
    ∀ᵐ y ∂rootLen γ (bubbleField γ x'.1 b'),
      (b'.op < (along e y : ℝ) ∧ b.op < (along e (α * y + β) : ℝ) ∧ OnceAt (capOf x.2) (b.T (α * y + β)) ∧
        natClock γ x (b.T (α * y + β)) = u + natClock γ x' (b'.T y)) ∨
      (((along e y : ℝ) : EReal) < b'.op ∧ (((along e (α * y + β) : ℝ) : EReal) < b.op ∨
        (b.op < (along e (α * y + β) : ℝ) ∧ natClock γ x (b.T (α * y + β)) ≤ u))) := by
  obtain ⟨h1, h2⟩ := pair_len R hb hα hf
  have h3 := visit_any R hb
  rw [h1] at h3
  have h4 := ae_of_ae_map (by fun_prop : Measurable fun y : ℝ => α * y + β).aemeasurable h3
  have hS : ∀ z w, w ∈ below γ x' e U' z ↔ u + w ∈ below γ x e U z := fun z w => by
    show _ ∧ _ ↔ _ ∧ _
    rw [ht, net_shift R R' T, net_shift R R' T]
    refine and_congr (by rw [add_lt_add_iff_left]) ⟨fun h => by linarith, fun h => by linarith⟩
  have hB : ∀ z, BddAbove (below γ x e U z) := fun z => ⟨closeNat γ x U, fun w hw => hw.1.le⟩
  filter_upwards [visit_any R' hb', h4] with y k1 k2
  rw [← h2 y] at k2
  set z := zCoord γ e (bubbleField γ x'.1 b') y
  rcases k1 with ⟨k1, k3⟩ | ⟨k1, -, k3⟩
  · refine Or.inr ⟨k1, k2.imp (fun h => h.1) fun h => ⟨h.1, ?_⟩⟩
    rw [h.2.2]
    refine csSup_le' fun w hw => ?_
    by_contra hlt
    obtain ⟨m, rfl⟩ := exists_add_of_le (not_le.1 hlt).le
    exact eq_empty_iff_forall_notMem.1 k3 m ((hS z m).2 hw)
  · have hne : (below γ x' e U' z).Nonempty := by
      by_contra h
      rw [not_nonempty_iff_eq_empty] at h
      rw [h, csSup_empty, bot_eq_zero] at k3
      have h0 : b'.T y = 0 := R'.clock.1.injective (k3.trans R'.clock.2.1.symm)
      obtain ⟨r, hr, hr'⟩ := EReal.lt_iff_exists_real_btwn.1 k1
      obtain ⟨w, rfl⟩ := along_surj e r
      have := hb'.mono w y hr (EReal.coe_lt_coe_iff.1 hr')
      rw [h0] at this
      exact not_lt_zero this
    rcases k2 with ⟨-, k2⟩ | ⟨k2, k4, k5⟩
    · obtain ⟨w, hw⟩ := hne
      exact absurd ((hS z w).1 hw) (eq_empty_iff_forall_notMem.1 k2 _)
    · exact Or.inl ⟨k1, k2, k4, by rw [k5, k3]; exact sup_shift (hB z) hne (hS z)⟩

end MoT.S31B3
