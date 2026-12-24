import MoT.S35S4AB
import MoT.S31B4C
import MoT.S33J1A
import MoT.LevGood

/-!
# Piece 35.S4a, part C: the contour of a forest over a chain, the disks and their coordinates (deterministic)

* `contour_cont`, `circle_at`, `line_at`, `disk_real`: the contour of a good forest over any chain.
* `Lb`: the names of the disks of one side (beads, circle disks, disks below the line), each with its own coordinate `co` of the space `Pos`, its closed
  disk `chart`, its field and its time. Two points of one closed disk differ only in its own coordinate (`co_other`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35S4A

open MoT.For MoT.S34J1 MoT.Sk33 MoT.Anc MoT.Zip

variable {γ : ℝ} {ch : RawChain HField} {s e : Side} {i : ℕ}

/-- What is used of a forest. -/
structure ForOK (F : Forest γ s) : Prop where
  good : Lev.IsGoodPath F.path
  cont : Continuous (contourPt γ bare F)
  nice : ∀ v ∈ Lev.jumps F.path, Nice γ (F.disk v).rep
  size : ∀ v ∈ Lev.jumps F.path, perim γ (F.disk v).rep = Lev.jump F.path v

theorem ForOK.le {F : Forest γ s} (H : ForOK F) : ∀ v ∈ Lev.jumps F.path, rootLen γ (F.disk v).rep univ ≤ ENNReal.ofReal (Lev.jump F.path v) :=
  fun v hv => by rw [← H.size v hv, perim, ENNReal.ofReal_toReal (H.nice v hv).fin.ne]

theorem bank_chain (hi : (ch i).isSome) (t : Side) (y : ℝ) : onBank γ ch t y = (0, bankVec γ ch t y) :=
  ite_eq_right fun h => by rw [h i] at hi; exact absurd hi (by simp)

theorem contour_eq (hi : (ch i).isSome) (F : Forest γ s) (t : ℝ≥0) :
    contourPt γ ch F t = (0, bankVec γ ch s.opp (Lev.lineCoord F.path t), Function.update (fun _ _ => pole) s (F.vec t)) := by
  unfold contourPt; rw [bank_chain hi]

theorem coord_cont {F : Forest γ s} (H : ForOK F) : Continuous fun t => Lev.lineCoord F.path t := by
  have h1 := continuous_fst.comp H.cont
  have h2 : (Prod.fst ∘ contourPt γ bare F) = fun t => Lev.lineCoord F.path t := by
    funext t; show (onBank γ bare s.opp _).1 = _; rw [S33J1.bank_bare]
  rwa [h2] at h1

theorem contour_cont (hi : (ch i).isSome) {F : Forest γ s} (H : ForOK F) (hB : BankOK γ ch s.opp) : Continuous (contourPt γ ch F) := by
  have h1 : Continuous fun t => Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s (F.vec t) := (continuous_snd.comp continuous_snd).comp H.cont
  rw [show contourPt γ ch F = _ from funext (contour_eq hi F)]
  exact continuous_const.prodMk ((hB.cont.comp (coord_cont H)).prodMk h1)

/-- The contour on a circle, over any chain. -/
theorem circle_at (ch : RawChain HField) {F : Forest γ s} (hx : Lev.IsGoodPath F.path) {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) {u : ℝ}
    (hu : u ∈ Icc 0 (Lev.jump F.path v)) : contourPt γ ch F (Lev.circleTime F.path v u) = diskPt γ ch F v (F.onCircle v u) := by
  have h := S33J1.circle_contour hx.cadlag hx.core hv hu
  have h1 := congrArg Prod.fst h
  have h2 := congrArg (fun p : Pos => p.2.2) h
  have e1 : Lev.lineCoord F.path (Lev.circleTime F.path v u) = Lev.lineCoord F.path v := by
    simpa only [contourPt, diskPt, S33J1.bank_bare] using h1
  simp only [contourPt, diskPt] at h2
  unfold contourPt diskPt
  rw [e1, h2]

theorem onCircle_zero {F : Forest γ s} (H : ForOK F) (r : ℝ≥0) : F.onCircle r 0 = pole := by
  unfold Forest.onCircle
  split_ifs with hr
  · rw [sub_zero]
    unfold bdryPt
    cases s
    · exact ite_eq_right fun h => absurd (H.le r hr) (not_le.2 h.2)
    · exact ite_eq_right fun h => lt_irrefl _ h.1
  · rfl

/-- The contour on the line, over a chain with a bead. -/
theorem line_at (hi : (ch i).isSome) {F : Forest γ s} (H : ForOK F) {y : ℝ} (hy : 0 ≤ y) :
    contourPt γ ch F (Lev.lineTime F.path y) = (0, bankVec γ ch s.opp y, fun _ _ => pole) := by
  have hv : F.vec (Lev.lineTime F.path y) = fun _ => pole := by
    funext r; unfold Forest.vec; rw [S31B4.line_height H.good hy, onCircle_zero H]
  rw [contour_eq hi, hv, S31B4.line_coord H.good hy]
  simp

/-- The real points of a closed disk are on the contour. -/
theorem disk_real (ch : RawChain HField) {F : Forest γ s} (H : ForOK F) {v : ℝ≥0} (hv : v ∈ Lev.jumps F.path) (x : ℝ) :
    ∃ t, diskPt γ ch F v (realPt x) = contourPt γ ch F t := by
  obtain ⟨z, hz, hzx⟩ : realPt x ∈ bdryPt γ (F.disk v).rep '' Ioo 0 (perim γ (F.disk v).rep) := by
    rw [bdry_image (H.nice v hv)]; exact mem_range_self x
  rw [H.size v hv] at hz
  obtain ⟨u, hu, hzu⟩ : ∃ u ∈ Icc 0 (Lev.jump F.path v), s.select (Lev.jump F.path v - u) u = z := by
    cases s
    · exact ⟨Lev.jump F.path v - z, ⟨sub_nonneg.2 hz.2.le, sub_le_self _ hz.1.le⟩, sub_sub_cancel _ _⟩
    · exact ⟨z, ⟨hz.1.le, hz.2.le⟩, rfl⟩
  refine ⟨Lev.circleTime F.path v u, ?_⟩
  rw [circle_at ch H.good hv hu, Forest.onCircle, ite_eq_left hv, hzu, hzx]

/-! ## The disks by their names -/

/-- The names of the disks of one side: exterior beads, circle disks, disks below the line. -/
inductive Lb
  | bead (i : ℕ)
  | circ (v : ℝ≥0)
  | low (v : ℝ≥0)

/-- The own coordinate of a disk. -/
def co (e : Side) : Lb → Pos → Sph
  | .bead i, p => p.2.1 i
  | .circ v, p => p.2.2 e v
  | .low v, p => p.2.2 e.opp v

/-- The closed disk. -/
def chart (γ : ℝ) (ch : RawChain HField) (X : Forest γ e) (G : Forest γ e.opp) : Lb → Sph → Pos
  | .bead i => beadPt ch i
  | .circ v => diskPt γ ch X v
  | .low v => diskPt γ ch G v

def fld (ch : RawChain HField) (X : Forest γ e) (G : Forest γ e.opp) : Lb → HField
  | .bead i => fieldAt ch i
  | .circ v => (X.disk v).rep
  | .low v => (G.disk v).rep

def time (γ : ℝ) (ch : RawChain HField) (X : Forest γ e) : Lb → ℝ
  | .bead i => (Lev.lineTime X.path (gluedEnd γ e ch i) : ℝ≥0)
  | .circ v => (Lev.circleTime X.path v 0 : ℝ≥0)
  | .low v => -(v : ℝ)

def Is (ch : RawChain HField) (X : Forest γ e) (G : Forest γ e.opp) : Lb → Prop
  | .bead i => (ch i).isSome
  | .circ v => v ∈ Lev.jumps X.path
  | .low v => v ∈ Lev.jumps G.path

variable {X : Forest γ e} {G : Forest γ e.opp}

theorem disk_iff {r : ℝ} {φ : Sph → Pos} {g : HField} :
    DiskAt γ ch X G r φ g ↔ ∃ k, Is ch X G k ∧ r = time γ ch X k ∧ φ = chart γ ch X G k ∧ g = fld ch X G k := by
  constructor
  · rintro (⟨v, hv⟩ | ⟨v, hv⟩ | ⟨i, hi⟩)
    · exact ⟨.low v, hv, rfl, rfl, rfl⟩
    · exact ⟨.circ v, hv, rfl, rfl, rfl⟩
    · exact ⟨.bead i, hi, rfl, rfl, rfl⟩
  · rintro ⟨i | v | v, h, rfl, rfl, rfl⟩
    · exact .bead i h
    · exact .circle v h
    · exact .below v h

theorem opp_ne (e : Side) : e.opp ≠ e := by cases e <;> exact fun h => by cases h

theorem co_own (k : Lb) (w : Sph) : co e k (chart γ ch X G k w) = w := by
  cases k with
  | bead i => exact ite_eq_left rfl
  | circ v => simp [co, chart, diskPt]
  | low v => simp [co, chart, diskPt]

theorem co_other {k k' : Lb} (h : k' ≠ k) (w w' : Sph) : co e k' (chart γ ch X G k w) = co e k' (chart γ ch X G k w') := by
  cases k with
  | bead i =>
    cases k' with
    | bead j =>
      have hj : j ≠ i := fun hj => h (congrArg _ hj)
      show (if j = i then w else _) = if j = i then w' else _
      rw [ite_eq_right hj, ite_eq_right hj]
    | circ v => rfl
    | low v => rfl
  | circ v =>
    cases k' with
    | bead j => rfl
    | circ v' =>
      have hv : v' ≠ v := fun hv => h (congrArg _ hv)
      simp [co, chart, diskPt, hv]
    | low v' => simp [co, chart, diskPt, opp_ne]
  | low v =>
    cases k' with
    | bead j => rfl
    | low v' =>
      have hv : v' ≠ v := fun hv => h (congrArg _ hv)
      simp [co, chart, diskPt, hv]
    | circ v' => simp [co, chart, diskPt, (opp_ne e).symm]

theorem chart_fst (k : Lb) (w w' : Sph) : (chart γ ch X G k w).1 = (chart γ ch X G k w').1 := by cases k <;> rfl

theorem chart_cont (k : Lb) : Continuous (chart γ ch X G k) := by
  have hu : ∀ {s : Side} (F : Forest γ s) (v : ℝ≥0), Continuous (diskPt γ ch F v) := fun F v =>
    continuous_const.prodMk (continuous_const.prodMk (continuous_const.update _ (continuous_const.update _ continuous_id)))
  cases k with
  | bead i =>
    refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) continuous_const)
    by_cases hj : j = i
    · simp only [hj, ite_true]; exact continuous_id
    · simp only [hj, ite_false]; exact continuous_const
  | circ v => exact hu X v
  | low v => exact hu G v

/-! ## Points off the open half-plane -/

theorem real_off (x : ℝ) : realPt x ∉ half := by
  rintro ⟨z, hz, h⟩
  have h1 : z = (x : ℂ) := OnePoint.coe_injective h
  have h2 : 0 < z.im := hz
  rw [h1] at h2; simp at h2

theorem pole_off : pole ∉ half := by rintro ⟨z, -, h⟩; exact OnePoint.coe_ne_infty z h

theorem zero_off : pt 0 ∉ half := by simpa [realPt] using real_off 0

theorem bank_off (γ : ℝ) (ch : RawChain HField) (t : Side) (y : ℝ) (j : ℕ) : (onBank γ ch t y).2 j ∉ half := by
  unfold onBank
  split_ifs with h
  · exact zero_off
  · rcases S31B4.bankVec_cases (γ := γ) ch t j y with h | h | ⟨x, -, h⟩
    · show bankVec γ ch t y j ∉ half; rw [h]; exact zero_off
    · show bankVec γ ch t y j ∉ half; rw [h]; exact pole_off
    · show bankVec γ ch t y j ∉ half; rw [h]; exact real_off _

theorem vec_off (F : Forest γ s) (t v : ℝ≥0) : F.vec t v ∉ half := by
  unfold Forest.vec Forest.onCircle bdryPt
  split_ifs
  · exact real_off _
  · exact pole_off
  · exact pole_off

theorem contour_off (F : Forest γ s) (t : ℝ≥0) (e' : Side) (v : ℝ≥0) (j : ℕ) :
    (contourPt γ ch F t).2.1 j ∉ half ∧ (contourPt γ ch F t).2.2 e' v ∉ half := by
  refine ⟨bank_off _ _ _ _ _, ?_⟩
  show Function.update (fun (_ : Side) (_ : ℝ≥0) => pole) s (F.vec t) e' v ∉ half
  by_cases h : e' = s
  · subst h; rw [Function.update_self]; exact vec_off F t v
  · rw [Function.update_of_ne h]; exact pole_off

theorem skel_off (k : Lb) (t : ℝ) : co e k (skel γ ch X G t) ∉ half := by
  unfold skel
  split_ifs
  · cases k with
    | bead j => exact (contour_off X _ e 0 j).1
    | circ v => exact (contour_off X _ e v 0).2
    | low v => exact (contour_off X _ e.opp v 0).2
  · cases k with
    | bead j => exact (contour_off G _ e 0 j).1
    | circ v => exact (contour_off G _ e v 0).2
    | low v => exact (contour_off G _ e.opp v 0).2

theorem co_off {k k' : Lb} (h : k' ≠ k) (w : Sph) : co e k' (chart γ ch X G k w) ∉ half := by
  cases k with
  | bead i =>
    cases k' with
    | bead j =>
      have hj : j ≠ i := fun hj => h (congrArg _ hj)
      show (if j = i then w else if (ch j).isSome ∧ lab ch j < lab ch i then pole else pt 0) ∉ half
      rw [ite_eq_right hj]
      split_ifs
      · exact pole_off
      · exact zero_off
    | circ v => exact pole_off
    | low v => exact pole_off
  | circ v =>
    cases k' with
    | bead j => exact bank_off _ _ _ _ _
    | circ v' =>
      have hv : v' ≠ v := fun hv => h (congrArg _ hv)
      have : co e (.circ v') (chart γ ch X G (.circ v) w) = X.vec v v' := by simp [co, chart, diskPt, hv]
      rw [this]; exact vec_off _ _ _
    | low v' =>
      have : co e (.low v') (chart γ ch X G (.circ v) w) = pole := by simp [co, chart, diskPt, opp_ne]
      rw [this]; exact pole_off
  | low v =>
    cases k' with
    | bead j => exact bank_off _ _ _ _ _
    | low v' =>
      have hv : v' ≠ v := fun hv => h (congrArg _ hv)
      have : co e (.low v') (chart γ ch X G (.low v) w) = G.vec v v' := by simp [co, chart, diskPt, hv]
      rw [this]; exact vec_off _ _ _
    | circ v' =>
      have : co e (.circ v') (chart γ ch X G (.low v) w) = pole := by simp [co, chart, diskPt, (opp_ne e).symm]
      rw [this]; exact pole_off

/-- Convergence in `Pos` is convergence of the position on the line and of all own coordinates. -/
theorem tendsto_iff (e : Side) {l : Filter ℕ} {f : ℕ → Pos} {x : Pos} :
    Tendsto f l (𝓝 x) ↔ Tendsto (fun n => (f n).1) l (𝓝 x.1) ∧ ∀ k, Tendsto (fun n => co e k (f n)) l (𝓝 (co e k x)) := by
  constructor
  · intro h
    refine ⟨(continuous_fst.tendsto x).comp h, fun k => ?_⟩
    have hc : Continuous (co e k) := by cases k <;> (unfold co; fun_prop)
    exact (hc.tendsto x).comp h
  · rintro ⟨h1, h2⟩
    refine h1.prodMk_nhds (Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun j => h2 (.bead j)) (tendsto_pi_nhds.2 fun e' => tendsto_pi_nhds.2 fun v => ?_))
    rcases (by cases e <;> cases e' <;> simp [Side.opp] : e' = e ∨ e' = e.opp) with rfl | rfl
    · exact h2 (.circ v)
    · exact h2 (.low v)

/-- Different disks have different times. -/
theorem time_inj (hX : ForOK X) (hB : BankOK γ ch e.opp) {k k' : Lb} (hk : Is ch X G k) (hk' : Is ch X G k')
    (h : time γ ch X k = time γ ch X k') : k = k' := by
  have hg : ∀ i, gluedEnd γ e ch i = (endLen γ ch e.opp i).toReal := S33P1.gluedEnd_eq ch
  have hg0 : ∀ i, 0 ≤ gluedEnd γ e ch i := fun i => ENNReal.toReal_nonneg
  have low : ∀ {v : ℝ≥0} {τ : ℝ≥0}, v ∈ Lev.jumps G.path → -(v : ℝ) ≠ τ := fun {v τ} hv h => by
    have := NNReal.coe_pos.2 (S33J1.jump_pos hv)
    linarith [τ.2]
  have h0 : ∀ v ∈ Lev.jumps X.path, (0 : ℝ) ∈ Icc 0 (Lev.jump X.path v) := fun v hv => ⟨le_rfl, le_of_lt hv⟩
  have cb : ∀ v ∈ Lev.jumps X.path, ∀ i, Lev.circleTime X.path v 0 ≠ Lev.lineTime X.path (gluedEnd γ e ch i) := fun v hv i h =>
    (hX.good.disjoint hv (h0 v hv)).2 _ (hg0 i) (congrArg (Lev.contour X.path) h)
  have less : ∀ i j, (ch i).isSome → (ch j).isSome → lab ch i < lab ch j → endLen γ ch e.opp i < endLen γ ch e.opp j := fun i j hi hj hl =>
    (end_step hi hl).trans_lt (by rw [← pos_zero]; exact (hB.strict j hj 0 1 le_rfl one_pos).trans_le (pos_le 1))
  cases k with
  | bead i =>
    cases k' with
    | bead j =>
      have h1 := congrArg (Lev.lineCoord X.path) (NNReal.coe_injective h)
      rw [S31B4.line_coord hX.good (hg0 i), S31B4.line_coord hX.good (hg0 j), hg, hg] at h1
      have h2 := (ENNReal.toReal_eq_toReal_iff' (hB.fin i hk).ne (hB.fin j hk').ne).1 h1
      rcases lt_trichotomy (lab ch i) (lab ch j) with h3 | h3 | h3
      · exact absurd h2 (less i j hk hk' h3).ne
      · rw [hB.labels i j hk hk' h3]
      · exact absurd h2 (less j i hk' hk h3).ne'
    | circ v => exact absurd (NNReal.coe_injective h).symm (cb v hk' i)
    | low v => exact absurd h.symm (low hk')
  | circ v =>
    cases k' with
    | bead j => exact absurd (NNReal.coe_injective h) (cb v hk j)
    | circ v' =>
      by_contra hne
      exact (hX.good.disjoint hk (h0 v hk)).1 v' hk' (fun h' => hne (by rw [h'])) 0 (h0 v' hk') (congrArg (Lev.contour X.path) (NNReal.coe_injective h))
    | low v' => exact absurd h.symm (low hk')
  | low v =>
    cases k' with
    | bead j => exact absurd h (low hk)
    | circ v' => exact absurd h (low hk)
    | low v' => rw [NNReal.coe_injective (neg_injective h)]

end MoT.S35S4A
