import MoT.S31B1I
import MoT.S31B1JDef
import MoT.Sk22Join

/-!
# Piece 31.B1, part K: the sample and its restart, seen on the space of paths

`exists_chain`: one Borel function `R` of a path gives the critical chain of the future half, for all times at once.
`Can`: what almost every path has. `Restart`: what almost every sample has at the time `T` of the local time `s` and at the dyadic times after `T`.
`restart_ae`: almost every chain comes from such a sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31B1

open MoT.Sfc MoT.For MoT.Lev MoT.Sk28 MoT.S33J1

/-- The paths of the pair of lengths. -/
abbrev Pth : Type := C(ℝ≥0, ℝ × ℝ)

variable {γ : ℝ}

/-- A path as a function on the line, zero on the negative half. -/
def ext (w : Pth) (u : ℝ) : ℝ × ℝ := if 0 ≤ u then w u.toNNReal else 0

theorem measurable_ext : Measurable ext := measurable_pi_iff.2 fun u => by
  unfold ext
  by_cases h : 0 ≤ u
  · simp only [h, ite_true]; exact (ContinuousMap.measurable_eval _)
  · simp only [h, ite_false]; exact measurable_const

/-- What almost every path has, for the chain `R w`. -/
structure Can (γ β : ℝ) (κ : ℝ≥0) (B : FSurf γ × FSurf γ → Chain (DBead γ 1)) (R : Pth → Chain (DBead γ 1)) (w : Pth) : Prop where
  zero : w 0 = 0
  neat : R w ∈ S05M5.Neat γ 1
  mid : ∀ m, beads γ m = R w → Mid γ B m
  acc : ∀ ε : ℝ≥0, 0 < ε → ∃ u ∈ simMin w, 0 < u ∧ u < ε
  clock : ∃ ℓ, IsClock (ancFree w) ℓ ∧ GapClock β (ancFree w) ℓ ∧ ∀ m, beads γ m = R w →
    (∀ s v, (forestsOf γ m s).path v = coord s (w (invR ℓ (κ * v)))) ∧
    ∃ φ, Welding γ m (forestsOf γ m) φ ∧
      (∀ k, (m k).isSome → ∃ g d, BeadOf γ w (fun v => invR ℓ (κ * v)) m φ k g d) ∧
      ∀ g d, IsGap (simMin w) g d → ∃ k, (m k).isSome ∧ BeadOf γ w (fun v => invR ℓ (κ * v)) m φ k g d

/-- The interval of the bead `k` of the record of the chain `R w` on the left bank contains the rational number `n`. -/
def Hold (γ : ℝ) (R : Pth → Chain (DBead γ 1)) (n : ℕ) (w : Pth) (k : ℕ) : Prop :=
  ((S05M5.Psi γ (R w)) k).isSome ∧ Anc.prefixLen γ (forget (S05M5.Psi γ (R w))) .left k < ENNReal.ofReal (Anc.ratSeq n) ∧
    ENNReal.ofReal (Anc.ratSeq n) < Anc.endLen γ (forget (S05M5.Psi γ (R w))) .left k

/-- The object of the entry `k`. -/
def obj (r : RawChain (Dec hWin 1)) (k : ℕ) : Dec hWin 1 := ((r k).map Prod.snd).getD default

/-- The normal form of the bead of the chain `R w` at the rational number `n` of the left bank. -/
def look (γ : ℝ) (R : Pth → Chain (DBead γ 1)) (n : ℕ) (w : Pth) : Dec hWin 1 :=
  if h : ∃ k, Hold γ R n w k then S05M5.nf γ (DBead.mk γ (obj (S05M5.Psi γ (R w)) (Nat.find h))) else default

theorem measurable_look {R : Pth → Chain (DBead γ 1)} (hR : Measurable R) (n : ℕ) : Measurable (look γ R n) := by
  have hP : Measurable fun w => S05M5.Psi γ (R w) := S05M5.measurable_psi.comp hR
  have hS : ∀ k, MeasurableSet {w | Hold γ R n w k} := fun k => by
    have h2 := (S05M5.prefix_measurable γ .left k).comp ((RawChain.measurable_map (measurable_fst (α := HField) (β := Fin 1 → Curve))).comp hP)
    refine MeasurableSet.inter (hP (S13S2.measurableSet_isSome k)) (.inter ?_ ?_)
    · exact measurableSet_lt h2.fst measurable_const
    · exact measurableSet_lt measurable_const h2.snd
  have ho : ∀ k, Measurable fun w => obj (S05M5.Psi γ (R w)) k := fun k =>
    (S13S2.measurable_getD (X := Dec hWin 1) default).comp ((measurable_option_map (measurable_snd (α := ℝ))).comp ((measurable_pi_apply k).comp hP))
  let p : ℕ → Pth → Prop := fun k w => Hold γ R n w k ∨ ∀ j, ¬ Hold γ R n w j
  have hp : ∀ w, ∃ k, p k w := fun w => by
    by_cases h : ∃ k, Hold γ R n w k
    · exact h.imp fun k hk => .inl hk
    · exact ⟨0, .inr fun j hj => h ⟨j, hj⟩⟩
  have hN : MeasurableSet {w | ∀ j, ¬ Hold γ R n w j} := by
    rw [show {w | ∀ j, ¬ Hold γ R n w j} = ⋂ j, {w | Hold γ R n w j}ᶜ from by ext; simp]
    exact .iInter fun j => (hS j).compl
  have hpm : ∀ k, MeasurableSet {w | p k w} := fun k => (hS k).union hN
  have hf := Measurable.find (f := fun k w => S05M5.nf γ (DBead.mk γ (obj (S05M5.Psi γ (R w)) k)))
    (fun k => S05M5.measurable_nf.comp ((DBead.measurable_mk γ 1).comp (ho k))) hpm hp
  have hE : MeasurableSet {w | ∃ k, Hold γ R n w k} := by
    rw [show {w | ∃ k, Hold γ R n w k} = ⋃ j, {w | Hold γ R n w j} from by ext; simp]
    exact .iUnion hS
  have key : Measurable fun w => if ∃ k, Hold γ R n w k then S05M5.nf γ (DBead.mk γ (obj (S05M5.Psi γ (R w)) (Nat.find (hp w)))) else default :=
    Measurable.ite hE hf measurable_const
  refine (congrArg Measurable (?_ : look γ R n = _)).mpr key
  funext w
  unfold look
  by_cases h : ∃ k, Hold γ R n w k
  · have e : Nat.find h = Nat.find (hp w) :=
      Nat.find_congr' fun {k} => ⟨fun h' => Or.inl h', fun h' => Or.elim h' id fun h'' => absurd h.choose_spec (h'' _)⟩
    rw [dite_eq_left h, ite_eq_left h, e]
  · rw [dite_eq_right h, ite_eq_right h]

/-- One sample: the path `z` of the lengths after the time zero, its clock `ℓ`, the time `T` at which the clock is `κ u`, and the chains after the
times `0`, `T` and `dy n T`. -/
structure Restart (γ β : ℝ) (κ : ℝ≥0) (B : FSurf γ × FSurf γ → Chain (DBead γ 1)) (R : Pth → Chain (DBead γ 1)) (u : ℝ≥0) (h : PlaneField) (η : ℝ → ℂ)
    (block : ℝ → ℝ → Dec hWin 1) (emb : ℝ → ℝ → ℂ → ℂ) (mark : Side → ℝ → ℝ → RDisk γ) (z : Pth) (ℓ : ℝ≥0 → ℝ≥0) (T : ℝ≥0) : Prop where
  can : Can γ β κ B R z
  clock : IsClock (ancFree z) ℓ
  gaps : GapClock β (ancFree z) ℓ
  time : T = invR ℓ (κ * u)
  canT : Can γ β κ B R (afterC T z)
  canN : ∀ n, Can γ β κ B R (afterC (dy n T) z)
  half : ∀ a : ℝ≥0, (a = 0 ∨ ∃ n, a = dy n T) → ∀ l, IsClock (ancFree (after z a)) l → GapClock β (ancFree (after z a)) l →
    ∀ m, beads γ m = R (afterC a z) → CritHalf γ κ h η a (after z a) l block emb mark m
  lim : ∀ n κ', (∀ᶠ N in atTop, look γ R n (afterC (dy N T) z) = κ') → look γ R n (afterC T z) = κ'

/-! ## The sample space -/

open IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N32_1Fin in
open IGBlueprint.Lib.N32_3Fin (good_ctr) in
theorem period_facts (hγ : Zip.Range γ) : 0 < period (γ ^ 2) := by
  have := N21_2.seed_r_pos (good (flowing_sq (range_mem hγ)))
  rwa [sd_r (flowing_sq (range_mem hγ))] at this

theorem exists_sample (hγ : Zip.Range γ) : ∃ (P : Measure (PlaneField × WPField (period (γ ^ 2)))) (h : PlaneField × WPField (period (γ ^ 2)) → PlaneField)
    (ξ : PlaneField × WPField (period (γ ^ 2)) → Contour), Coupled γ P h ξ ∧ N22_1Fin.StdAe P := by
  have hr := period_facts hγ
  have hw : IsProbabilityMeasure (wpField (period (γ ^ 2))) := (N22_1Fin.isWPField_wpField hr).1
  have hm : Measurable (planeContour (γ ^ 2)) := (n32_2 _ (flowing_sq (range_mem hγ))).1.1
  refine ⟨(coneField γ (4 - γ ^ 2)).prod (wpField (period (γ ^ 2))), Prod.fst, fun x => planeContour (γ ^ 2) x.2,
    ⟨inferInstance, ⟨measurable_fst.aemeasurable, ?_⟩, ⟨(hm.comp measurable_snd).aemeasurable, ?_⟩, ?_⟩, ?_⟩
  · simp [Measure.map_fst_prod]
  · show Measure.map (planeContour (γ ^ 2) ∘ Prod.snd) _ = _
    rw [← Measure.map_map hm measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]; rfl
  · exact indepFun_prod measurable_id hm
  · have : StandardBorelSpace PlaneField := LQGMetric.standardBorelSpace_distOn ⊤
    refine ⟨PlaneField × PlaneField, inferInstance, inferInstance, fun x => (x.1, x.2.rep), fun x => (x.1, reduceField _ x.2), ?_, ?_, ae_of_all _ fun x => ?_⟩
    · exact measurable_fst.prodMk ((N21_2.measurable_rep hr).comp measurable_snd)
    · exact measurable_fst.prodMk ((N21_2.measurable_reduce _).comp measurable_snd)
    · exact Prod.ext rfl (N21_2.reduce_rep hr x.2)

/-- The pair of lengths is a planar Brownian motion with positive correlation. -/
theorem exists_pair (hγ : Zip.Range γ) : ∃ σ ρ : ℝ, 0 < σ ∧ (0 < ρ ∧ ρ < 1) ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour), Coupled γ P h ξ →
      BrownianPair σ ρ (fun t x => lengthPair γ (h x) (quantumCurve γ (h x) (ξ x)) t) P := by
  obtain ⟨v, hv, H⟩ := MoT.Sk22.join1_10 γ (range_mem hγ)
  obtain ⟨h0, h1, h2⟩ := Zip.sq_range hγ
  refine ⟨1 * √v⁻¹, -Real.cos (4 * π / kappa' γ), by positivity, ⟨?_, ?_⟩, fun P h ξ hC => ?_⟩
  rotate_left 2
  · have h3 := (H P h ξ hC).1.rescale (v := v⁻¹) (by positivity)
    simpa only [mul_inv_cancel_left₀ hv.ne'] using h3
  all_goals
    have h4 : 4 * π / kappa' γ = π * (γ ^ 2 / 4) := by unfold kappa'; field_simp; ring
    rw [h4]
  · have := Real.cos_neg_of_pi_div_two_lt_of_lt (x := π * (γ ^ 2 / 4)) (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    linarith
  · have h5 := Real.cos_lt_cos_of_nonneg_of_le_pi (x := π * (γ ^ 2 / 4)) (y := π) (by positivity) le_rfl (by nlinarith [Real.pi_pos])
    rw [Real.cos_pi] at h5; linarith

end MoT.S31B1
