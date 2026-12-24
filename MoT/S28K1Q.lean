import MoT.S28K1P
import MoT.S28K1A
import MoT.S28K1N
import MoT.S28K1O

/-!
# Piece 28.K1, proof, part 16: from the fields to the law of the curve

`exists_param`: the seed of the two walls. `eta_law`: the law of the outward curve. `cond_obs`: a conditional law which depends only on an
observation of the curve. Then the clauses 1, 2, 4 and 5 of `banks_and_middle`.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Function MeasureTheory ProbabilityTheory
open scoped Real

namespace MoT.S28K1

open IGBlueprint IGBlueprint.Lib MoT.For
open IGBlueprint.Lib.N48_4Fin
open IGBlueprint.Lib.N22_1Fin (StdAe)
open IGBlueprint.Lib.N74_3Fin (crl Low Law prs prj uniqStep pairStep kerStep wall_lifts lifts_move)
open IGBlueprint.Lib.N77_1Fin (curveAt)

variable {γ W K : ℝ} {p : Seed}

/-- The law of the curve in DMS 1.17: whole-plane `SLE_K(4W/k - 2)` from `0` to `∞`. -/
abbrev curveLaw (γ W : ℝ) : Measure Curve := wpTrace (dual (γ ^ 2)) (4 * W / γ ^ 2 - 2) 0

/-- The seed of the walls: `r = W λ`, `π σ = w λ`. -/
structure Prm (γ W : ℝ) (p : Seed) : Prop where
  nar : narrow (dual (γ ^ 2))
  sec : p.sector (dual (γ ^ 2))
  q : p.q = γ ^ 2
  ρ : p.ρ = W - 2
  b : p.b = 0
  l : 0 < lam (γ ^ 2)
  r : p.r = W * lam (γ ^ 2)
  s : π * p.σ = midW γ * lam (γ ^ 2)
  e : p.r / lam (dual (γ ^ 2)) - 2 = 4 * W / γ ^ 2 - 2

theorem ar1 {k : ℝ} (hk : 0 < k) : dual k / 2 - 4 = (8 - 4 * k) / k := by unfold dual; field_simp; ring

theorem ar2 {k : ℝ} (hk : 0 < k) (W : ℝ) : 4 * W / k - 2 = (4 * W - 2 * k) / k := by field_simp

theorem ar3 {k : ℝ} (hk : 0 < k) (W l : ℝ) : 4 * W / k * (k / 4 * l) = W * l := by field_simp

theorem exists_param (hγ : γ ∈ Ioo (√2) 2) (hW : midW γ ≤ W) : ∃ p, Prm γ W p := by
  have h2 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.1, hγ.2, Real.sqrt_nonneg 2]
  have hk : 0 < γ ^ 2 := by linarith
  have hd : dual (γ ^ 2) = 16 / γ ^ 2 := rfl
  have hdd : dual (dual (γ ^ 2)) = γ ^ 2 := by unfold dual; field_simp
  have hK : 4 < dual (γ ^ 2) := by rw [hd, lt_div_iff₀ hk]; linarith
  have hK' : dual (γ ^ 2) < 8 := by rw [hd, div_lt_iff₀ hk]; linarith
  have hρ : dual (γ ^ 2) / 2 - 4 ≤ 4 * W / γ ^ 2 - 2 := by
    have h1 : 2 - γ ^ 2 / 2 ≤ W := hW
    rw [ar1 hk, ar2 hk]
    exact div_le_div_of_nonneg_right (by linarith) hk.le
  obtain ⟨p, hp, e1, e2⟩ := N74_3Fin.exists_seed 0 hK hρ
  obtain ⟨c1, c2, c3⟩ := N47_2Fin.consts hK
  rw [hdd] at c1 c2 c3
  have hq : p.q = γ ^ 2 := by rw [hp.2.1, hdd]
  have hl := N14_1.lam_pos' (show 0 < dual (γ ^ 2) by linarith)
  have hr : p.r = W * lam (γ ^ 2) := by
    have h1 : p.r / lam (dual (γ ^ 2)) = 4 * W / γ ^ 2 := by linarith
    rw [div_eq_iff hl.ne', c1] at h1
    rw [h1]; exact ar3 hk W _
  have hr' : p.r = (p.ρ + 2) * lam (γ ^ 2) := by rw [← hq]; rfl
  refine ⟨p, ⟨hK, hK'⟩, hp, hq, ?_, ?_, c3, hr, ?_, e1⟩
  · have := mul_right_cancel₀ c3.ne' (hr'.symm.trans hr)
    linarith
  · have h1 : Real.sqrt (dual (γ ^ 2)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
    have := (div_eq_zero_iff.1 e2).resolve_right h1
    linarith
  · show π * chi p.q = _
    rw [hq, c2]; rfl

theorem rev_eq (c : Curve) : invertedReverse (c.map invert) = c.rev := by
  rw [N74_3Fin.rev_inv]
  exact N53_5Fin.map_inv_inv c.rev

/-- **The law of the outward curve.** -/
theorem eta_law (H : Prm γ W p) : HasLawOn (wpField p.r) (eta (dual (γ ^ 2)) p) (curveLaw γ W) := by
  obtain ⟨t1, t2⟩ := traceLaw _ p H.sec
  have h1 := N74_3Fin.path_in H.sec
  have mr := N77_2Fin.meas_inv
  have h2 : (fun x : WPField p.r => invertedReverse ((conicalPath (dual (γ ^ 2)) p x.rep).map (invert ∘ expPacked))) =ᵐ[wpField p.r]
      eta (dual (γ ^ 2)) p := h1.mono fun x hx => by
    show invertedReverse _ = _
    rw [hx]; exact rev_eq _
  have hm : AEMeasurable (eta (dual (γ ^ 2)) p) (wpField p.r) := (mr.comp_aemeasurable t1).congr h2
  refine ⟨hm, ?_⟩
  rw [← Measure.map_congr h2]
  have h3 := AEMeasurable.map_map_of_aemeasurable mr.aemeasurable t1
  refine h3.symm.trans ?_
  have hb : -p.b / Real.sqrt (dual (γ ^ 2)) = 0 := by rw [H.b]; simp
  rw [t2, H.e, hb]
  refine (reverse76 0 H.nar.1 H.nar.2.le ?_).1
  have := N40_3Fin.sigma_facts H.sec
  have h5 : midW γ * lam (γ ^ 2) ≤ W * lam (γ ^ 2) := by rw [← H.s, ← H.r]; exact this.2
  have h6 : midW γ ≤ W := le_of_mul_le_mul_right h5 H.l
  have hk : 0 < γ ^ 2 := H.q ▸ H.sec.2.2.1.1
  have h7 : 2 - γ ^ 2 / 2 ≤ W := h6
  rw [ar1 hk, ar2 hk]
  exact div_le_div_of_nonneg_right (by linarith) hk.le

theorem measurable_sides : Measurable sides := measurable_pi_iff.2 fun s => by
  cases s <;> [exact measurable_snd; exact measurable_fst]

/-- The law of the outward curve between two walls. -/
def lowOf (K : ℝ) (A : Side → Curve) : Measure Curve := (Classical.epsilon (Low K (A .right, A .left))).map Curve.rev

/-- The code of the two rays of the walls. -/
theorem walls_code (hp : p.sector K) : ∃ (e : IGBlueprint.Walls → (ℕ → N22_1Fin.RayPath) × (ℕ → N22_1Fin.RayPath)) (d : _ → IGBlueprint.Walls),
    Measurable e ∧ Measurable d ∧ ∀ᵐ x ∂wpField p.r, d (e (N40_4Fin.walls p x)) = N40_4Fin.walls p x := by
  refine ⟨fun w => (fun n => N22_1Fin.rayCode (w.1 n), fun n => N22_1Fin.rayCode (w.2 n)),
    fun w => (fun n => N22_1Fin.rayDecode (w.1 n), fun n => N22_1Fin.rayDecode (w.2 n)), ?_, ?_, ?_⟩
  · exact (measurable_pi_iff.2 fun n => N22_1Fin.measurable_rayCode.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun n => N22_1Fin.measurable_rayCode.comp ((measurable_pi_apply n).comp measurable_snd))
  · exact (measurable_pi_iff.2 fun n => N22_1Fin.measurable_rayDecode.comp ((measurable_pi_apply n).comp measurable_fst)).prodMk
      (measurable_pi_iff.2 fun n => N22_1Fin.measurable_rayDecode.comp ((measurable_pi_apply n).comp measurable_snd))
  · filter_upwards [N40_4Fin.ae_thr_origin hp (π/2), N40_4Fin.ae_thr_origin hp (3*π/2), N40_4Fin.ae_origin_line hp (π/2),
      N40_4Fin.ae_origin_line hp (3*π/2)] with x h1 h2 h3 h4
    obtain ⟨m, hm⟩ := N40_4Fin.sector_shift p x
    have g1 : ∀ n, (originRay p (π/2) (sectorField p x)).sequence n ∈ N22_1Fin.Good := fun n => by
      rw [hm, (h3.2 m).1]; exact N22_1Fin.good_absolute (N26_1Fin.good_addIndex h1.st.1 m) _
    have g2 : ∀ n, (originRay p (3*π/2) (sectorField p x)).sequence n ∈ N22_1Fin.Good := fun n => by
      rw [hm, (h4.2 m).1]; exact N22_1Fin.good_absolute (N26_1Fin.good_addIndex h2.st.1 m) _
    exact Prod.ext (funext fun n => N22_1Fin.rayDecode_rayCode (g1 n)) (funext fun n => N22_1Fin.rayDecode_rayCode (g2 n))

/-- **A conditional law which depends only on an observation of the curve** is the conditional law given this observation. -/
theorem cond_obs {Ω X Z S : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace S] [StandardBorelSpace S] [MeasurableSpace Z] [StandardBorelSpace Z]
    [Nonempty Z] {P : Measure Ω} [IsProbabilityMeasure P] (hP : StdAe P) {F : Ω → X} {c : Ω → Curve} {κ : X → Measure Curve}
    (h : Given P F c κ) {e₀ : X → S} {d₀ : S → X} (he₀ : Measurable e₀) (hed : ∀ᵐ ω ∂P, d₀ (e₀ (F ω)) = F ω) {w : Curve → Z} {s : X → Z} (hw : ∀ᵐ ω ∂P, w (c ω) = s (F ω)) (hs : AEMeasurable (fun ω => s (F ω)) P)
    {L : Z → Measure Curve} (hL : ∀ᵐ ω ∂P, κ (F ω) = L (s (F ω))) {R : Z → Measure Curve → Prop}
    (hR : ∀ᵐ ω ∂P, R (s (F ω)) (κ (F ω))) : Conditional (P.map c) w id R := by
  obtain ⟨hF, hc, hκ, -, hK⟩ := h
  obtain ⟨S₀, _, _, code, decode, h1, h2, h3⟩ := hP
  have hP : StdAe P := ⟨S₀, _, inferInstance, code, decode, h1, h2, h3⟩
  have hwm : AEMeasurable w (P.map c) := N77_1Fin.aem_of_comp hP hc (hs.congr (hw.mono fun _ h => h.symm))
  have hsm : AEMeasurable (fun y => s (d₀ y)) (P.map fun ω => e₀ (F ω)) :=
    N77_1Fin.aem_of_comp hP (he₀.comp_aemeasurable hF) (hs.congr (hed.mono fun ω h => congrArg s h.symm))
  set c₁ := hc.mk c with hc₁
  set w₁ := hwm.mk w with hw₁
  set F₁ := hF.mk F with hF₁
  set κ₁ := hκ.mk κ with hκ₁
  set s₁ : X → Z := fun x => hsm.mk _ (e₀ x) with hs₁
  have ms : Measurable s₁ := hsm.measurable_mk.comp he₀
  have e1 : ∀ᵐ ω ∂P, c ω = c₁ ω := hc.ae_eq_mk
  have e2 : ∀ᵐ ω ∂P, F ω = F₁ ω := hF.ae_eq_mk
  have e3 : ∀ᵐ ω ∂P, κ (F ω) = κ₁ (F ω) := ae_of_ae_map hF hκ.ae_eq_mk
  have e4 : ∀ᵐ ω ∂P, s (F ω) = s₁ (F ω) := by
    filter_upwards [ae_of_ae_map (he₀.comp_aemeasurable hF) hsm.ae_eq_mk, hed] with ω a1 a2
    exact (congrArg s a2.symm).trans a1
  have e5 : ∀ᵐ ω ∂P, w (c ω) = w₁ (c ω) := ae_of_ae_map hc hwm.ae_eq_mk
  have hall : ∀ᵐ ω ∂P, w₁ (c₁ ω) = s (F ω) ∧ s (F ω) = s₁ (F ω) ∧ κ₁ (F₁ ω) = κ (F ω) := by
    filter_upwards [e1, e2, e3, e4, e5, hw] with ω a1 a2 a3 a4 a5 a6
    exact ⟨by rw [← a1, ← a5, a6], a4, by rw [← a2, ← a3]⟩
  have key : Conditional (P.map c₁) w₁ id R := by
    refine AeFactor.conditional_of_ae_code h1 h2 h3 hc.measurable_mk hwm.measurable_mk (G := id) (G' := c₁) hc.measurable_mk
      (ae_of_all _ fun _ => rfl) (Q := fun ω => κ₁ (F₁ ω)) (fun A hA => (Measure.measurable_coe hA).comp (hκ.measurable_mk.comp hF.measurable_mk))
      (L := L) ?_ (fun A₁ A hA₁ hA => ?_) ?_
    · filter_upwards [hall, hL] with ω ⟨a1, _, a3⟩ a4
      show κ₁ (F₁ ω) = L (w₁ (c₁ ω))
      rw [a3, a4, a1]
    · have g1 := hK (s₁ ⁻¹' A₁) A (ms hA₁) hA
      have g2 : {ω | w₁ (c₁ ω) ∈ A₁ ∧ c₁ ω ∈ A} =ᵐ[P] {ω | F ω ∈ s₁ ⁻¹' A₁ ∧ c ω ∈ A} := by
        filter_upwards [hall, e1] with ω ⟨a1, a2, _⟩ a4
        refine propext ?_
        show (w₁ (c₁ ω) ∈ A₁ ∧ c₁ ω ∈ A) ↔ (s₁ (F ω) ∈ A₁ ∧ c ω ∈ A)
        rw [a1, a2, a4]
      have g3 : (fun ω => w₁ (c₁ ω)) ⁻¹' A₁ =ᵐ[P] F ⁻¹' (s₁ ⁻¹' A₁) := by
        filter_upwards [hall] with ω ⟨a1, a2, _⟩
        refine propext ?_
        show w₁ (c₁ ω) ∈ A₁ ↔ s₁ (F ω) ∈ A₁
        rw [a1, a2]
      rw [measure_congr g2, g1, Measure.restrict_congr_set g3]
      refine lintegral_congr_ae (ae_restrict_of_ae ?_)
      filter_upwards [hall] with ω ⟨_, _, a3⟩
      rw [a3]
    · filter_upwards [hall, hR] with ω ⟨a1, _, a3⟩ a4
      show R (w₁ (c₁ ω)) (κ₁ (F₁ ω))
      rw [a1, a3]; exact a4
  rw [← Measure.map_congr e1] at key
  obtain ⟨κ', g1, g2⟩ := key
  exact ⟨κ', RMk.given_congr g1 hwm.ae_eq_mk.symm (EventuallyEq.refl _ _), by rwa [Measure.map_congr hwm.ae_eq_mk]⟩

/-- Every pair of lifts of the two walls stands as the walls of the field. -/
theorem lifts_sec (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, ∀ a c : Passage, a.lifts (prs p x).1 → c.lifts (prs p x).2 →
    Str a c → Sec a c := by
  filter_upwards [sec_ae hp, N48_6Fin.realStep K p hK hp] with x a1 a2 a c ha hc H
  obtain ⟨n, o, o', ea, ec⟩ := lifts_move a1.1.str H ⟨a2.shape.1, rfl⟩ ⟨a2.shape.2.1, rfl⟩ ha hc
  exact a1.1.move H ea ec

/-- The cone walls of the outward curve are the two walls of the field. -/
theorem wall_eta (hK : narrow K) (hp : p.sector K) : ∀ᵐ x ∂wpField p.r, coneWall (eta K p x) = sides (prs p x) := by
  filter_upwards [real_ae hK hp] with x ⟨T, φ, S, e, i, ec, ic, ea, ia, R⟩
  rw [R.eta_eq, coneWall_out R.dat.run]
  exact (sides_wal rfl rfl).symm

/-- **Clause 5.** -/
theorem clause5 (H : Prm γ W p) :
    Conditional (curveLaw γ W) coneWall id fun A ν => ChordsIn A (critical (dual (γ ^ 2))) ν := by
  have hp := H.sec
  have hK := H.nar
  have := N40_4Fin.prob_wp hp
  have hP : StdAe (wpField p.r) := N40_4Fin.stdAe_wp (N21_2.seed_r_pos hp.2.2.1)
  have hE := eta_law H
  have mr := N15_8Fin.measurable_rev
  have rr : ∀ c : Curve, c.rev.rev = c := N14_1.rev_rev_curve
  have hm : AEMeasurable (prj (dual (γ ^ 2)) p) (wpField p.r) := (mr.comp_aemeasurable hE.1).congr (ae_of_all _ fun x => rr _)
  obtain ⟨κ, h1, h2⟩ := kerStep _ p hp hm
  have h3 := N73_1Fin.given_map_right h1 mr
  rw [← hE.2]
  have hs : ∀ᵐ x ∂wpField p.r, sides (pj (wallLines p (N40_4Fin.walls p x)).1, pj (wallLines p (N40_4Fin.walls p x)).2) = sides (prs p x) := by
    filter_upwards [wall_lifts hp] with x hx
    rw [show pj (wallLines p (N40_4Fin.walls p x)).1 = _ from hx.1.2, show pj (wallLines p (N40_4Fin.walls p x)).2 = _ from hx.2.2]
  obtain ⟨e₀, d₀, m₀, -, hed⟩ := walls_code hp
  refine cond_obs hP h3 m₀ hed (s := fun d => sides (pj (wallLines p d).1, pj (wallLines p d).2))
    (L := lowOf (dual (γ ^ 2))) ?_ ?_ ?_ ?_
  · filter_upwards [wall_eta hK hp, hs] with x a1 a2
    rw [a2]; exact a1
  · exact (measurable_sides.comp_aemeasurable (pairStep exchange74 _ p hp).1).congr (hs.mono fun _ h => h.symm)
  · filter_upwards [hs, h2] with x a1 a2
    have a3 := a2.1 hK.2
    refine Eq.trans ?_ (congrArg (lowOf _) a1.symm)
    have a4 : Low (dual (γ ^ 2)) (prs p x) (Classical.epsilon (Low (dual (γ ^ 2)) (prs p x))) := Classical.epsilon_spec ⟨_, a3⟩
    have a5 := uniqStep _ (prs p x) _ _ hK.1 ⟨fun _ => a3, fun h => absurd hK.2 (not_lt.2 h)⟩ ⟨fun _ => a4, fun h => absurd hK.2 (not_lt.2 h)⟩
    show Measure.map _ _ = Measure.map _ (Classical.epsilon (Low (dual (γ ^ 2)) (prs p x)))
    rw [a5]
  · filter_upwards [hs, h2, lifts_sec hK hp] with x a1 a2 a3
    refine (congrArg (fun A => ChordsIn A (critical (dual (γ ^ 2))) ((κ (N40_4Fin.walls p x)).map Curve.rev)) a1).mpr ?_
    exact low_chords hK (a2.1 hK.2) a3

/-- **Clause 1.** -/
theorem clause1 (H : Prm γ W p) : ∀ᵐ c ∂curveLaw γ W, ConeCut c := by
  have := N40_4Fin.prob_wp H.sec
  have hE := eta_law H
  rw [← hE.2]
  refine N26_1Fin.ae_push (N40_4Fin.stdAe_wp (N21_2.seed_r_pos H.sec.2.2.1)) hE.1 ?_
  filter_upwards [real_ae H.nar H.sec] with x ⟨T, φ, S, e, i, ec, ic, ea, ia, R⟩
  rw [R.eta_eq]; exact R.dat.coneCut

/-- **Clause 2.** -/
theorem clause2 (H : Prm γ W p) (s : Side) : HasLawOn (curveLaw γ W) (fun c => coneWall c s) (wpTrace (γ ^ 2) (W - 2) 0) := by
  have := N40_4Fin.prob_wp H.sec
  have hE := eta_law H
  rw [← hE.2]
  refine N77_1Fin.law_of_comp (N40_4Fin.stdAe_wp (N21_2.seed_r_pos H.sec.2.2.1)) hE.1 ?_
  obtain ⟨hg, hk, -⟩ := N74_3Fin.nums H.sec
  have hμ : p.μ = 0 := by show -p.b / _ = 0; rw [H.b]; simp
  have key : ∀ θ : ℝ, HasLawOn (wpField p.r) (fun x => curveAt p θ x.rep) (wpTrace (γ ^ 2) (W - 2) 0) := fun θ => by
    have := N74_0Fin.curve_law hg hk θ
    rw [H.q, H.ρ, hμ] at this
    exact this
  have h2 : (fun x => coneWall (eta (dual (γ ^ 2)) p x) s) =ᵐ[wpField p.r] fun x => sides (prs p x) s :=
    (wall_eta H.nar H.sec).mono fun x hx => congrFun hx s
  have h3 : HasLawOn (wpField p.r) (fun x => sides (prs p x) s) (wpTrace (γ ^ 2) (W - 2) 0) := by
    cases s <;> [exact key (3*π/2); exact key (π/2)]
  exact ⟨h3.1.congr h2.symm, (Measure.map_congr h2).trans h3.2⟩

end MoT.S28K1
