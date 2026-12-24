import IGBlueprint.Lib.N72_7FinAcsMea
import IGBlueprint.Lib.N76_1FinRefl
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.Pf.S25_Fl2
import MoT.Sk25Def

/-!
# 25.Fl2, `_transfer` and `_read`, part A: one bead

* `exists_nice`: a Borel set `S` of curves and a Borel map `Ψ`. Every curve of `S` is the paired filling of a good field, and `Ψ` is its chord in all charts.
  In each fixed chart the paired filling is almost surely in `S` (the scale of the field, `N50_2Fin.LowY.good_ae`).
* `Smear γ S`: the beads whose filling is in `S` in almost every dilated chart. Borel, and it does not depend on the chart.
* `swap`: on this event the filling is exchanged for its chord. Borel, and it commutes with the dilations (`exists_bead_map`).

`S26DAC` has `Smear` for general events; it is not imported, because it uses `S25BRB.n25_Fl2_read`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S25BRB

open MoT.Sfc MoT.For MoT.Sk25 IGBlueprint.Lib

/-! ## Dilations of curves -/

theorem dil_dil (c : Curve) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) : (c.map (dilation s)).map (dilation t) = c.map (dilation (t * s)) := by
  rw [N73_1Fin.map_map_univ c (N17_2Rev.continuous_dilation hs) (N17_2Rev.continuous_dilation ht)]
  exact congrArg c.map (funext fun x => N73_1Fin.dilation_comp s t x)

theorem dil_one (c : Curve) : c.map (dilation 1) = c := by
  have h : dilation 1 = id := by
    funext x
    induction x using OnePoint.rec with
    | infty => rfl
    | coe z => show pt (((1 : ℝ) : ℂ) * z) = pt z; rw [Complex.ofReal_one, one_mul]
  rw [h, Curve.map, Function.id_comp]
  exact N42_1Fin.ofFun_run c

theorem ex_ex (c : Curve) : (c.map exchange).map exchange = c := by
  rw [N73_1Fin.map_map_univ c N17_2Rev.continuous_exchange N17_2Rev.continuous_exchange,
    show exchange ∘ exchange = id from funext N3_2.exchange_exchange, Curve.map, Function.id_comp]
  exact N42_1Fin.ofFun_run c

/-- The dilation of the outward chart, seen in the inward chart. -/
theorem map_turn (c : Curve) {s : ℝ} (hs : 0 < s) :
    (c.map (atInfinity (mulChart (s : ℂ)⁻¹))).map exchange = (c.map exchange).map (dilation s) := by
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
  have e : atInfinity (mulChart (s : ℂ)⁻¹) = dilation s⁻¹ := by unfold mulChart dilation; rw [Complex.ofReal_inv]
  rw [e, N73_1Fin.map_map_univ c (N17_2Rev.continuous_dilation (inv_pos.2 hs)) N17_2Rev.continuous_exchange,
    N73_1Fin.map_map_univ c N17_2Rev.continuous_exchange (N17_2Rev.continuous_dilation hs)]
  refine congrArg c.map (funext fun x => ?_)
  exact (N17_2Rev.dilation_exchange hs x).symm

theorem readIn_mul (γ : ℝ) (p : Dec hWin 1) {s : ℝ} (hs : 0 < s) : readIn (mulDec γ (s : ℂ) p) = (readIn p).map (dilation s) := by
  show ((p.2 0).map (atInfinity (mulChart (s : ℂ)⁻¹))).rev.map exchange = ((p.2 0).rev.map exchange).map (dilation s)
  have hc : Continuous (atInfinity (mulChart (s : ℂ)⁻¹)) := continuous_mulSph (inv_ne_zero (Complex.ofReal_ne_zero.2 hs.ne'))
  rw [N3_2.rev_map isCompact_univ (subset_univ _) hc.continuousOn, map_turn _ hs]

theorem meas_readIn : Measurable (readIn : Dec hWin 1 → Curve) :=
  N64_3Fin.measurable_exchange_map.comp (N12_1Fin.measurable_rev.comp ((measurable_pi_apply 0).comp measurable_snd))

/-! ## The good curves -/

/-- `S` consists of paired fillings of fields with `Q`, and on `S` the map `Ψ` is the critical chord, in all charts at once. -/
structure Nice (γ : ℝ) (Q : HField → Prop) (S : Set Curve) (Ψ : Curve → Curve) : Prop where
  meas : MeasurableSet S
  measMap : Measurable Ψ
  measFill : Measurable (pairedFill (bigK γ))
  field : ∀ A ∈ S, ∃ g, Q g ∧ A = pairedFill (bigK γ) g
  chord : ∀ A ∈ S, ∀ c : ℝ, 0 < c → chordOf (A.map (dilation c)) = (Ψ A).map (dilation c)
  full : ∀ s : ℝ, 0 < s → ∀ᵐ g ∂noise γ, (pairedFill (bigK γ) g).map (dilation s) ∈ S

theorem exists_nice (hc : (∀ (K : ℝ) (hK : narrow K),
    ∀ᵐ g ∂(criticalPair K).field K, ∀ c : ℝ, 0 < c →
      ((pairedFill K g).map (dilation c)).projectsTo half pole ((graphPath K (criticalPair K) g).map (dilation c)) ∧
      chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))) {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Q : HField → Prop} (hQ : ∀ᵐ g ∂noise γ, Q g) : ∃ S Ψ, Nice γ Q S Ψ := by
  have hK := narrow_bigK hγ
  set K := bigK γ with hKdef
  have hK0 : 0 < K := by linarith [hK.1]
  have hF : N48_3Fin.Fill K (plainFill K) := N48_3Fin.fill_dev hK.1 fun K hK => n36_2 K hK
  have hP : Measurable (pairedFill K) := N48_1Fin.meas_pairG hF.meas
  obtain ⟨-, -, -, -, -, -, f, hf, hfe⟩ := (n48_5 K hK).1
  have hΓ := (Pf.S25_Fl2.chord_law K hK).1
  set M := toMeasurable (noise γ) {g | ¬(Q g ∧ f (pairedFill K g) = g ∧ hΓ.mk _ g = graphPath K (criticalPair K) g ∧
    ∀ c : ℝ, 0 < c → chordOf ((pairedFill K g).map (dilation c)) = (graphPath K (criticalPair K) g).map (dilation c))} with hM
  have hM0 : ∀ᵐ g ∂noise γ, g ∉ M := by
    refine measure_eq_zero_iff_ae_notMem.1 ?_
    rw [hM, measure_toMeasurable]
    refine ae_iff.1 ?_
    filter_upwards [hQ, hfe, hΓ.ae_eq_mk, hc K hK] with g g1 g2 g3 g4
    exact ⟨g1, g2, g3.symm, fun c hc => (g4 c hc).2⟩
  have hMg := fun g (h : g ∉ M) => by_contra fun h' => h (subset_toMeasurable _ _ h')
  refine ⟨{A | f A ∈ Mᶜ ∧ pairedFill K (f A) = A}, fun A => hΓ.mk _ (f A),
    (hf (measurableSet_toMeasurable _ _).compl).inter (measurableSet_eq_fun (hP.comp hf) measurable_id),
    hΓ.measurable_mk.comp hf, hP, ?_, ?_, ?_⟩
  · rintro A ⟨h1, h2⟩
    exact ⟨f A, (hMg _ h1).1, h2.symm⟩
  · rintro A ⟨h1, h2⟩ c hc
    obtain ⟨-, -, h3, h4⟩ := hMg _ h1
    have h5 := h4 c hc
    rw [h2] at h5
    rw [h5, ← h3]
  · intro s hs
    filter_upwards [N50_2Fin.LowY.good_ae hF hK0 hM0 (inv_pos.2 hs)] with g hg
    obtain ⟨g1, g2⟩ := hg
    replace g2 : (pairedFill K (scaleField s⁻¹ g)).map (dilation s⁻¹) = pairedFill K g := g2
    have e : (pairedFill K g).map (dilation s) = pairedFill K (scaleField s⁻¹ g) := by
      rw [← g2, dil_dil _ (inv_pos.2 hs) hs, mul_inv_cancel₀ hs.ne', dil_one]
    have h2 : f (pairedFill K (scaleField s⁻¹ g)) = scaleField s⁻¹ g := (hMg _ g1).2.1
    rw [e]
    exact ⟨by rw [h2]; exact g1, by rw [h2]⟩

/-! ## The beads which are good in almost every chart -/

/-- The filling is in `S` in almost every dilated chart. -/
def Smear (S : Set Curve) : Set (Dec hWin 1) := {p | ∀ᵐ a : ℝ, (readIn p).map (dilation (Real.exp a)) ∈ S}

theorem meas_dil : Measurable fun q : Curve × ℝ => q.1.map (dilation (Real.exp q.2)) :=
  N72_7Fin.Acs.dil_meas measurable_fst (Real.measurable_exp.comp measurable_snd) fun _ => Real.exp_pos _

/-- "For almost every `a`" is Borel. -/
theorem meas_ae {X : Type} [MeasurableSpace X] {E : Set (X × ℝ)} (hE : MeasurableSet E) : MeasurableSet {x | ∀ᵐ a : ℝ, (x, a) ∈ E} := by
  have h : Measurable fun x : X => (volume : Measure ℝ) (Prod.mk x ⁻¹' Eᶜ) := measurable_measure_prodMk_left hE.compl
  exact h (measurableSet_singleton 0)

theorem meas_smear {S : Set Curve} (hS : MeasurableSet S) : MeasurableSet (Smear S) := by
  have h : Measurable fun q : Dec hWin 1 × ℝ => (readIn q.1).map (dilation (Real.exp q.2)) :=
    N72_7Fin.Acs.dil_meas (N := fun q : Dec hWin 1 × ℝ => readIn q.1) (meas_readIn.comp measurable_fst)
      (Real.measurable_exp.comp measurable_snd) fun _ => Real.exp_pos _
  have hE : MeasurableSet {q : Dec hWin 1 × ℝ | (readIn q.1).map (dilation (Real.exp q.2)) ∈ S} := h hS
  exact meas_ae hE

theorem smear_ae {S : Set Curve} {p : Dec hWin 1} (hp : p ∈ Smear S) : ∀ᵐ a : ℝ, (readIn p).map (dilation (Real.exp a)) ∈ S := hp

theorem smear_mul {γ : ℝ} {S : Set Curve} {p : Dec hWin 1} {c : ℝ} (hc : 0 < c) (hp : p ∈ Smear S) : mulDec γ (c : ℂ) p ∈ Smear S := by
  refine ((measurePreserving_add_left (volume : Measure ℝ) (Real.log c)).quasiMeasurePreserving.ae hp).mono fun a ha => ?_
  rw [readIn_mul γ p hc, dil_dil _ hc (Real.exp_pos a)]
  rwa [Real.exp_add, Real.exp_log hc, mul_comm] at ha

theorem smear_same {γ : ℝ} {S : Set Curve} {p q : Dec hWin 1} (h : DBead.mk γ p = DBead.mk γ q) (hq : q ∈ Smear S) : p ∈ Smear S := by
  obtain ⟨c, hc, rfl⟩ := (DBead.mk_eq_iff γ q p).1 h.symm
  exact smear_mul hc hq

variable {γ : ℝ} {Q : HField → Prop} {S : Set Curve} {Ψ : Curve → Curve}

theorem back (A : Curve) (a : ℝ) : (A.map (dilation (Real.exp a))).map (dilation (Real.exp (-a))) = A := by
  rw [dil_dil _ (Real.exp_pos _) (Real.exp_pos _), ← Real.exp_add, neg_add_cancel, Real.exp_zero, dil_one]

/-- What a chart with a good filling says of all other charts. -/
theorem Nice.at (H : Nice γ Q S Ψ) {A : Curve} {a : ℝ} (ha : A.map (dilation (Real.exp a)) ∈ S) {s : ℝ} (hs : 0 < s) :
    chordOf (A.map (dilation s)) = ((Ψ (A.map (dilation (Real.exp a)))).map (dilation (Real.exp (-a)))).map (dilation s) := by
  have h := H.chord _ ha (s * Real.exp (-a)) (mul_pos hs (Real.exp_pos _))
  rwa [← dil_dil _ (Real.exp_pos _) hs, back, ← dil_dil _ (Real.exp_pos _) hs] at h

theorem Nice.at_one (H : Nice γ Q S Ψ) {A : Curve} {a : ℝ} (ha : A.map (dilation (Real.exp a)) ∈ S) :
    chordOf A = (Ψ (A.map (dilation (Real.exp a)))).map (dilation (Real.exp (-a))) := by
  have h := H.at ha one_pos
  rwa [dil_one, dil_one] at h

theorem Nice.chord_dil (H : Nice γ Q S Ψ) {p : Dec hWin 1} (hp : p ∈ Smear S) {s : ℝ} (hs : 0 < s) :
    chordOf ((readIn p).map (dilation s)) = (chordOf (readIn p)).map (dilation s) := by
  obtain ⟨a, ha⟩ := (smear_ae hp).exists
  rw [H.at ha hs, H.at_one ha]

theorem Nice.source (H : Nice γ Q S Ψ) {p : Dec hWin 1} (hp : p ∈ Smear S) :
    ∃ c : ℝ, 0 < c ∧ ∃ g, Q g ∧ readIn p = (pairedFill (bigK γ) g).map (dilation c) := by
  obtain ⟨a, ha⟩ := (smear_ae hp).exists
  obtain ⟨g, hg, e⟩ := H.field _ ha
  exact ⟨_, Real.exp_pos (-a), g, hg, by rw [← e, back]⟩

/-! ## The filling exchanged for its chord -/

/-- One entry of `chorded`. -/
def toChord (p : Dec hWin 1) : Dec hWin 1 := (p.1, fun _ => (chordOf (readIn p)).map exchange)

/-- The filling exchanged for the chord, if the bead is good. -/
def swap (S : Set Curve) (p : Dec hWin 1) : Dec hWin 1 := if p ∈ Smear S then toChord p else p

theorem Nice.meas_swap (H : Nice γ Q S Ψ) : Measurable (swap S) := by
  have hS := meas_smear H.meas
  -- the chord on the good beads
  have h1 : Measurable fun p : Dec hWin 1 => if p ∈ Smear S then chordOf (readIn p) else default := by
    intro B hB
    have h0 : Measurable fun q : Dec hWin 1 × ℝ => (readIn q.1).map (dilation (Real.exp q.2)) :=
      N72_7Fin.Acs.dil_meas (N := fun q : Dec hWin 1 × ℝ => readIn q.1) (meas_readIn.comp measurable_fst)
        (Real.measurable_exp.comp measurable_snd) fun _ => Real.exp_pos _
    have h2 : MeasurableSet {q : Dec hWin 1 × ℝ | (Ψ ((readIn q.1).map (dilation (Real.exp q.2)))).map (dilation (Real.exp (-q.2))) ∈ B} :=
      (N72_7Fin.Acs.dil_meas (H.measMap.comp h0)
        (Real.measurable_exp.comp measurable_snd.neg) fun _ => Real.exp_pos _) hB
    have e : (fun p : Dec hWin 1 => if p ∈ Smear S then chordOf (readIn p) else default) ⁻¹' B =
        (Smear S ∩ {p | ∀ᵐ a : ℝ, (Ψ ((readIn p).map (dilation (Real.exp a)))).map (dilation (Real.exp (-a))) ∈ B}) ∪
          ((Smear S)ᶜ ∩ {_p | (default : Curve) ∈ B}) := by
      ext p
      by_cases hp : p ∈ Smear S
      · have h3 : (chordOf (readIn p) ∈ B) ↔ ∀ᵐ a : ℝ, (Ψ ((readIn p).map (dilation (Real.exp a)))).map (dilation (Real.exp (-a))) ∈ B := by
          constructor
          · intro h
            filter_upwards [hp] with a ha
            rwa [← H.at_one ha]
          · intro h
            obtain ⟨a, ha, hb⟩ := ((smear_ae hp).and h).exists
            rwa [H.at_one ha]
        simp [hp, h3]
      · simp [hp]
    rw [e]
    exact (hS.inter (meas_ae h2)).union (hS.compl.inter (MeasurableSet.const _))
  have h4 : Measurable fun p : Dec hWin 1 =>
      ((p.1, fun _ => (if p ∈ Smear S then chordOf (readIn p) else default).map exchange) : Dec hWin 1) :=
    measurable_fst.prodMk (measurable_pi_iff.2 fun _ => N64_3Fin.measurable_exchange_map.comp h1)
  have e : swap S = fun p => if p ∈ Smear S then ((p.1, fun _ => (if p ∈ Smear S then chordOf (readIn p) else default).map exchange) : Dec hWin 1) else p := by
    funext p
    by_cases hp : p ∈ Smear S
    · simp [swap, toChord, hp]
    · simp [swap, hp]
  rw [e]
  exact Measurable.ite hS h4 measurable_id

theorem Nice.swap_mul (H : Nice γ Q S Ψ) (p : Dec hWin 1) {c : ℝ} (hc : 0 < c) : swap S (mulDec γ (c : ℂ) p) = mulDec γ (c : ℂ) (swap S p) := by
  by_cases hp : p ∈ Smear S
  · rw [swap, swap, ite_eq_left hp, ite_eq_left (smear_mul hc hp), toChord, readIn_mul γ p hc, H.chord_dil hp hc]
    refine Prod.ext rfl (funext fun _ => ?_)
    have h := map_turn ((chordOf (readIn p)).map exchange) hc
    rw [ex_ex] at h
    show ((chordOf (readIn p)).map (dilation c)).map exchange = ((chordOf (readIn p)).map exchange).map (atInfinity (mulChart (c : ℂ)⁻¹))
    rw [← h, ex_ex]
  · have hp' : mulDec γ (c : ℂ) p ∉ Smear S := fun h => hp (smear_same (γ := γ) (Quot.sound ⟨c, hc, rfl⟩) h)
    rw [swap, swap, ite_eq_right hp, ite_eq_right hp']

/-- One Borel map of the beads which exchanges a good filling for its chord. -/
theorem Nice.exists_bead_map (H : Nice γ Q S Ψ) : ∃ C : DBead γ 1 → DBead γ 1, Measurable C ∧
    ∀ p ∈ Smear S, C (DBead.mk γ p) = DBead.mk γ (toChord p) := by
  refine ⟨Quot.lift (fun p => DBead.mk γ (swap S p)) ?_, ?_, ?_⟩
  · rintro p _ ⟨c, hc, rfl⟩
    show DBead.mk γ (swap S p) = DBead.mk γ (swap S (mulDec γ (c : ℂ) p))
    rw [H.swap_mul p hc]
    exact Quot.sound ⟨c, hc, rfl⟩
  · intro B hB
    have h : Measurable fun p : Dec hWin 1 => DBead.mk γ (swap S p) := (DBead.measurable_mk γ 1).comp H.meas_swap
    exact show MeasurableSet ((fun p : Dec hWin 1 => DBead.mk γ (swap S p)) ⁻¹' B) from h hB
  · intro p hp
    show DBead.mk γ (swap S p) = _
    rw [swap, ite_eq_left hp]

end MoT.S25BRB
