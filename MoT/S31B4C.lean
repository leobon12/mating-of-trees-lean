import IGBlueprint.Lib.N72_7FinKsiFil
import IGBlueprint.Lib.N9_3_OneLaunch
import MoT.ForCut

/-!
# Piece 31.B4, part C: the bank of a piece between the walls, by the contour of the forest

* `line_pos`: the position `y` of the line of a forest is a continuous function of `y`.
* `bank_hit`: if two forests are glued to a chain with finite lengths, then almost every property of the positions `y` holds at a position
  whose bank point lies in a given interval of a given bead. (So the length has full support: the bank vector is continuous.)
* `contour_hit`: this bank point is the point of the chord at the contour time `τ_y`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B4

open MoT.For

variable {γ : ℝ}

/-- The passage of a good path at the level `-y`. -/
theorem line_time {x : ℝ≥0 → ℝ} (hx : Lev.IsGoodPath x) {y : ℝ} (hy : 0 ≤ y) :
    x (Lev.lineTime x y) = -y ∧ (∀ t < Lev.lineTime x y, -y ≤ x t) ∧ (0 < y → 0 < Lev.lineTime x y) := by
  set τ := Lev.lineTime x y with hτ
  have hne : {t | x t < -y}.Nonempty := by
    by_contra h
    refine hx.unbdd ⟨-y, ?_⟩
    rintro _ ⟨t, rfl⟩
    by_contra ht
    exact h ⟨t, not_le.1 ht⟩
  have hbefore : ∀ t < τ, -y ≤ x t := fun t ht => by
    by_contra h
    exact notMem_of_lt_csInf ht (OrderBot.bddBelow _) (not_le.1 h)
  have hright : Tendsto x (𝓝[>] τ) (𝓝 (x τ)) := hx.cadlag.isRightContinuous τ
  have hle : x τ ≤ -y := by
    by_contra h
    rw [not_le] at h
    have h1 : ∀ᶠ t in 𝓝[>] τ, -y < x t := hright.eventually (lt_mem_nhds h)
    obtain ⟨b, hb, hb'⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 h1
    obtain ⟨t, ht, htb⟩ := exists_lt_of_csInf_lt hne hb
    have ht' : x t < -y := ht
    have h3 : τ ≤ t := csInf_le (OrderBot.bddBelow _) ht
    rcases h3.lt_or_eq with h2 | h2
    · have h4 : -y < x t := hb' ⟨h2, htb⟩
      exact lt_asymm ht' h4
    · rw [h2] at h; exact lt_asymm ht' h
  have hge : -y ≤ x τ := by
    rcases eq_or_ne τ 0 with h0 | h0
    · rw [h0, hx.zero]; linarith
    · have h1 : Function.leftLim x τ ≤ x τ := sub_nonneg.1 (hx.up τ)
      refine le_trans ?_ h1
      have h2 : Tendsto x (𝓝[<] τ) (𝓝 (Function.leftLim x τ)) := hx.cadlag.tendsto_nhdsLT_leftLim τ
      have : (𝓝[<] τ).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      exact ge_of_tendsto h2 (eventually_nhdsWithin_of_forall fun t ht => hbefore t ht)
  refine ⟨le_antisymm hle hge, hbefore, fun hy' => pos_iff_ne_zero.2 fun h0 => ?_⟩
  rw [h0, hx.zero] at hle
  linarith

theorem line_coord {x : ℝ≥0 → ℝ} (hx : Lev.IsGoodPath x) {y : ℝ} (hy : 0 ≤ y) : Lev.lineCoord x (Lev.lineTime x y) = y := by
  obtain ⟨h1, h2, -⟩ := line_time hx hy
  have : IsLeast (x '' Icc 0 (Lev.lineTime x y)) (-y) := by
    refine ⟨⟨_, ⟨zero_le, le_rfl⟩, h1⟩, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.2.lt_or_eq with h | h
    · exact h2 t h
    · rw [h, h1]
  rw [Lev.lineCoord, Lev.infOn, this.csInf_eq, neg_neg]

theorem line_height {x : ℝ≥0 → ℝ} (hx : Lev.IsGoodPath x) {y : ℝ} (hy : 0 ≤ y) (r : ℝ≥0) :
    Lev.height x r (Lev.lineTime x y) = 0 := by
  obtain ⟨h1, h2, -⟩ := line_time hx hy
  set τ := Lev.lineTime x y
  unfold Lev.height
  split_ifs with h
  · rfl
  · rw [not_lt] at h
    refine max_eq_right (sub_nonpos.2 ?_)
    have hb : BddBelow (x '' Icc r τ) := by
      refine ⟨-y, ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rcases ht.2.lt_or_eq with h' | h'
      · exact h2 t h'
      · rw [h', h1]
    refine (csInf_le hb ⟨τ, ⟨h, le_rfl⟩, rfl⟩).trans ?_
    rw [h1]
    rcases eq_or_ne r 0 with h0 | h0
    · subst h0
      rw [leftLim_eq_of_eq_bot _ (by simp), hx.zero]; linarith
    · have h3 : Tendsto x (𝓝[<] r) (𝓝 (Function.leftLim x r)) := hx.cadlag.tendsto_nhdsLT_leftLim r
      have : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 h0⟩
      exact ge_of_tendsto h3 (eventually_nhdsWithin_of_forall fun t ht => h2 t (lt_of_lt_of_le ht h))

variable {s : Side}

theorem line_pos {F : Forest γ s} (hF : Lev.IsGoodPath F.path) {y : ℝ} (hy : 0 ≤ y) :
    linePos γ bare F y = (y, fun _ => pt 0, Function.update (fun _ _ => pole) s fun r => F.onCircle r 0) := by
  have hv : F.vec (Lev.lineTime F.path y) = fun r => F.onCircle r 0 := by
    funext r; unfold Forest.vec; rw [line_height hF hy]
  have hb : ∀ z, onBank γ bare s.opp z = (z, fun _ => pt 0) := fun z => ite_eq_left fun _ => rfl
  unfold linePos contourPt
  rw [hv, hb, line_coord hF hy]

theorem line_cont {F : Forest γ s} (hF : Lev.IsGoodPath F.path) : ContinuousOn (linePos γ bare F) (Ici 0) :=
  (show Continuous fun y : ℝ => ((y, fun _ => pt 0, Function.update (fun _ _ => pole) s fun r => F.onCircle r 0) : Pos) from
    continuous_id.prodMk continuous_const).continuousOn.congr fun _ hy => line_pos hF hy

theorem contour_filled (F : Forest γ s) (t : ℝ≥0) : contourPt γ bare F t ∈ filled F :=
  Or.inr (Or.inl (Or.inr ⟨s, F, t, Function.update_self .., rfl⟩))

/-! ## The bank vector -/

theorem bankPos_mono (r : RawChain HField) (t : Side) (n : ℕ) {x x' : ℝ} (h : x ≤ x') : bankPos γ r t n x ≤ bankPos γ r t n x' :=
  add_le_add le_rfl (measure_mono (Ioc_subset_Ioc_right h))

theorem bankVec_cases (r : RawChain HField) (t : Side) (n : ℕ) (y : ℝ) :
    bankVec γ r t y n = pt 0 ∨ bankVec γ r t y n = pole ∨ ∃ x, 0 ≤ x ∧ bankVec γ r t y n = realPt (t.sign * x) := by
  unfold bankVec
  split_ifs with h1 h2 h3
  · exact .inl rfl
  · exact .inr (.inr ⟨_, Real.sInf_nonneg fun x hx => hx.1.le, rfl⟩)
  · exact .inr (.inl rfl)
  · exact .inl rfl

theorem norm_side (t : Side) {x : ℝ} (hx : 0 ≤ x) : ‖((t.sign * x : ℝ) : ℂ)‖ = x := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  cases t <;> simp [Side.sign, abs_of_nonneg hx]

/-- The bank vector runs through every interval of a bead with finite lengths, if it is continuous. -/
theorem bank_hit {r : RawChain HField} {t : Side} {n : ℕ} (hn : (r n).isSome) (hf : ∀ x, 0 < x → bankPos γ r t n x < ⊤)
    (hc : ContinuousOn (fun y => bankVec γ r t y n) (Ici 0)) {x₁ x₂ : ℝ} (h1 : 0 < x₁) (h12 : x₁ < x₂) {Q : ℝ → Prop}
    (hQ : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), Q y) :
    ∃ y, 0 < y ∧ Q y ∧ ∃ x ∈ Ioo x₁ x₂, bankVec γ r t y n = realPt (t.sign * x) := by
  set f := fun y => bankVec γ r t y n with hfdef
  have hop : Topology.IsOpenEmbedding pt := OnePoint.isOpenEmbedding_coe
  set A : Set Sph := pt '' Metric.ball 0 x₂ with hA
  set B : Set Sph := (pt '' Metric.closedBall 0 x₁)ᶜ with hB
  have hAo : IsOpen A := hop.isOpenMap _ Metric.isOpen_ball
  have hBo : IsOpen B := ((isCompact_closedBall (0 : ℂ) x₁).image OnePoint.continuous_coe).isClosed.isOpen_compl
  have memA : ∀ x : ℝ, 0 ≤ x → (realPt (t.sign * x) ∈ A ↔ x < x₂) := fun x hx => by
    rw [hA, realPt, hop.injective.mem_set_image, mem_ball_zero_iff, norm_side t hx]
  have memB : ∀ x : ℝ, 0 ≤ x → (realPt (t.sign * x) ∈ B ↔ x₁ < x) := fun x hx => by
    rw [hB, mem_compl_iff, realPt, hop.injective.mem_set_image, mem_closedBall_zero_iff, norm_side t hx, not_le]
  have e0 : pt 0 = realPt (t.sign * 0) := by simp [realPt]
  have good : ∀ y, f y ∈ A ∩ B → ∃ x ∈ Ioo x₁ x₂, f y = realPt (t.sign * x) := fun y hy => by
    rcases bankVec_cases (γ := γ) r t n y with h | h | ⟨x, hx, h⟩
    · have := hy.2; rw [show f y = pt 0 from h, e0, memB 0 le_rfl] at this; exact absurd this h1.not_gt
    · have := hy.1; rw [show f y = pole from h] at this
      obtain ⟨w, -, hw⟩ := this; exact absurd hw (OnePoint.coe_ne_infty w)
    · have h2 := hy.1; have h3 := hy.2
      rw [show f y = _ from h, memA x hx] at h2
      rw [show f y = _ from h, memB x hx] at h3
      exact ⟨x, ⟨h3, h2⟩, h⟩
  have cover : ∀ y, f y ∈ A ∪ B := fun y => by
    rcases bankVec_cases (γ := γ) r t n y with h | h | ⟨x, hx, h⟩
    · left; rw [show f y = pt 0 from h, e0, memA 0 le_rfl]; exact h1.trans h12
    · right; rw [show f y = pole from h]; rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
    · rw [show f y = _ from h]
      rcases lt_or_ge x₁ x with h' | h'
      · exact .inr ((memB x hx).2 h')
      · exact .inl ((memA x hx).2 (h'.trans_lt h12))
  -- one position in the interval
  set Y : ℝ := (bankPos γ r t n x₂).toReal + 1 with hY
  have hY0 : 0 < Y := by positivity
  have hYb : bankPos γ r t n x₂ < ENNReal.ofReal Y := by
    rw [← ENNReal.ofReal_toReal (hf x₂ (h1.trans h12)).ne]
    exact (ENNReal.ofReal_lt_ofReal_iff hY0).2 (by rw [hY]; linarith)
  have f0 : f 0 ∈ A := by
    have : f 0 = pt 0 := by
      show bankVec γ r t 0 n = pt 0
      unfold bankVec
      rw [ite_eq_left hn, ite_eq_left (by simp)]
    rw [this, e0, memA 0 le_rfl]; exact h1.trans h12
  have fY : f Y ∈ B := by
    show bankVec γ r t Y n ∈ B
    unfold bankVec
    rw [ite_eq_left hn, ite_eq_right (not_le.2 ((bankPos_mono r t n (h1.trans h12).le).trans_lt hYb))]
    split_ifs with h3
    · have h4 : x₂ ≤ sInf {x | 0 < x ∧ ENNReal.ofReal Y ≤ bankPos γ r t n x} := by
        obtain ⟨x, hx, hx'⟩ := h3
        refine le_csInf ⟨x, hx, hx'⟩ fun z hz => ?_
        by_contra hlt
        exact not_le.2 hYb (hz.2.trans (bankPos_mono r t n (not_le.1 hlt).le))
      exact (memB _ ((h1.trans h12).le.trans h4)).2 (h12.trans_le h4)
    · rintro ⟨w, -, hw⟩; exact OnePoint.coe_ne_infty w hw
  obtain ⟨_, ⟨y₀, hy₀, rfl⟩, hyG⟩ := (isPreconnected_Icc.image f (hc.mono Icc_subset_Ici_self)) A B hAo hBo
    (by rintro _ ⟨y, -, rfl⟩; exact cover y) ⟨_, ⟨0, ⟨le_rfl, hY0.le⟩, rfl⟩, f0⟩ ⟨_, ⟨Y, ⟨hY0.le, le_rfl⟩, rfl⟩, fY⟩
  have hy0 : 0 < y₀ := by
    refine hy₀.1.lt_of_ne fun h => ?_
    subst h
    have h5 : f 0 = realPt (t.sign * 0) := by
      show bankVec γ r t 0 n = _
      unfold bankVec
      rw [ite_eq_left hn, ite_eq_left (by simp), e0]
    have := hyG.2
    rw [h5, memB 0 le_rfl] at this
    exact h1.not_gt this
  -- an open set of positions
  have hO : IsOpen (Ioi (0 : ℝ) ∩ f ⁻¹' (A ∩ B)) := (hc.mono Ioi_subset_Ici_self).isOpen_inter_preimage isOpen_Ioi (hAo.inter hBo)
  have hpos : 0 < volume (Ioi (0 : ℝ) ∩ f ⁻¹' (A ∩ B)) := hO.measure_pos _ ⟨y₀, hy0, hyG⟩
  rw [ae_restrict_iff' measurableSet_Ioi] at hQ
  obtain ⟨y, hy, hy'⟩ : ∃ y ∈ Ioi (0 : ℝ) ∩ f ⁻¹' (A ∩ B), y ∈ Ioi (0 : ℝ) → Q y := by
    by_contra hne
    push Not at hne
    exact hpos.ne' (measure_mono_null (fun y hy => fun h => (hne y hy).2 (h (hne y hy).1)) hQ)
  exact ⟨y, hy.1, hy' hy.1, good y hy.2⟩

/-! ## The contour on the bank -/

/-- For two forests which are glued to the chain `m`: the bank vector is continuous, and is the point of the common contour at `τ_y`. -/
theorem welded_bank {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {φ : Side → Pos → Pos} (hF : ∀ s, Lev.IsGoodPath (F s).path)
    (hW : Welding γ m F φ) (e : Side) (n : ℕ) :
    ContinuousOn (fun y => bankVec γ (forget m) e y n) (Ici 0) ∧
    ∀ y, 0 ≤ y → (φ .left (contourPt γ bare (F .left) (Lev.lineTime (F e).path y))).2.1 n = bankVec γ (forget m) e y n := by
  have h1 : ∀ y, 0 ≤ y → (φ e (linePos γ bare (F e) y)).2.1 n = bankVec γ (forget m) e y n := fun y hy => by rw [hW.line e y hy]
  refine ⟨?_, fun y hy => ?_⟩
  · have h2 : ContinuousOn (fun y => φ e (linePos γ bare (F e) y)) (Ici 0) :=
      (hW.cont e).comp (line_cont (hF e)) fun y _ => contour_filled _ _
    exact ((continuous_apply n).comp (continuous_fst.comp continuous_snd)).comp_continuousOn h2 |>.congr fun y hy => (h1 y hy).symm
  · rw [← h1 y hy]
    cases e
    · rfl
    · have := (hW.fibres (.left, contourPt γ bare (F .left) (Lev.lineTime (F .right).path y))
        (.right, contourPt γ bare (F .right) (Lev.lineTime (F .right).path y)) (contour_filled _ _) (contour_filled _ _)).2
        (.rel _ _ ⟨_, rfl, rfl⟩)
      exact congrArg (fun z : Pos => z.2.1 n) this

end MoT.S31B4
