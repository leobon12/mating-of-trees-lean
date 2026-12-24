import IGBlueprint.Lib.N11_4Rdm2Fms
import IGBlueprint.Lib.N49_2FinOrd
import IGBlueprint.Lib.N60_3FinWor
import IGBlueprint.Lib.N76_1FinRefl
import IGBlueprint.Lib.N79_1Transfer
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S28C4A
import MoT.S13FE

/-!
# Piece 28.C4, part B: the two walls as a fan, for all weights

A side weight may be zero; then its wall is the ray, and the text says "for a zero side simply omit its cut". `Frame` collects what the
four cases have in common: a fan `v` with positive weights, its curves `f c` as Borel functions of the counterflow line `c`, the sector
`i` which is the middle, and the sectors `j s` which are the exteriors of positive weight. `exists_frame`: there is one in each case.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ}

/-- The weight of the side `s`. -/
def sw (γ ρ₁ ρ₂ : ℝ) (s : Side) : ℝ := s.select (sideW γ ρ₁) (sideW γ ρ₂)

/-- The left exterior, the middle and the right exterior among the sectors of a fan. -/
def triple (γ ρ₁ ρ₂ : ℝ) (i : Fin (n + 1)) (j : Side → Fin (n + 1)) (x : Fin (n + 1) → Chain (Bead γ)) :
    Chain (Bead γ) × Chain (Bead γ) × Chain (Bead γ) :=
  (if sw γ ρ₁ ρ₂ .left = 0 then default else x (j .left), x i, if sw γ ρ₁ ρ₂ .right = 0 then default else x (j .right))

/-- **The walls as a fan.** -/
structure Frame (γ ρ₁ ρ₂ : ℝ) (v : Fin (n + 1) → ℝ) (f : Curve → Fin n → Curve) (i : Fin (n + 1)) (j : Side → Fin (n + 1)) : Prop where
  pos : ∀ i, 0 < v i
  sum : ∑ i, v i = sideW γ ρ₁ + midW γ + sideW γ ρ₂
  mid : v i = midW γ
  meas : Measurable f
  law : (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map f = fanLaw γ v
  walls : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, MoT.walls i (f c) = wall c
  back : ∃ g : Curve × Curve → Fin n → Curve, Measurable g ∧ ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, f c = g (bothWalls c)
  side : ∀ s, 0 < sw γ ρ₁ ρ₂ s → ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, MoT.walls (j s) (f c) = extWalls s fun _ => c
  zero : ∀ s, sw γ ρ₁ ρ₂ s = 0 → ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, wall c s = rayCurve s
  nonneg : ∀ s, 0 ≤ sw γ ρ₁ ρ₂ s
  left : 0 < sw γ ρ₁ ρ₂ .left → ∃ a : Fin n, j .left = a.castSucc ∧ i = a.succ
  right : 0 < sw γ ρ₁ ρ₂ .right → ∃ a : Fin n, i = a.castSucc ∧ j .right = a.succ
  tri : HasLawOn (Measure.pi fun i => wedge γ (v i)) (triple γ ρ₁ ρ₂ i j)
    ((wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂))))

theorem sideW_eq (hγ : 0 < γ) (ρ : ℝ) : sideW γ ρ = γ ^ 2 / 4 * (ρ - crit (dual (γ ^ 2))) := by
  have := hγ.ne'
  simp only [sideW, crit, dual]; field_simp; ring

theorem sideW_nonneg (hγ : 0 < γ) {ρ : ℝ} (h : crit (dual (γ ^ 2)) ≤ ρ) : 0 ≤ sideW γ ρ := by
  rw [sideW_eq hγ]; exact mul_nonneg (by positivity) (sub_nonneg.2 h)

theorem crit_of_zero (hγ : 0 < γ) {ρ : ℝ} (h : sideW γ ρ = 0) : ρ = crit (dual (γ ^ 2)) := by
  rw [sideW_eq hγ] at h
  exact sub_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by positivity))

theorem midW_pos (hγ : γ ∈ Ioo 0 2) : 0 < midW γ := by
  unfold midW; nlinarith [hγ.1, hγ.2]

theorem prob_line (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    IsProbabilityMeasure (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) := by
  have hk : 0 < γ ^ 2 := pow_pos hγ.1 2
  have hK : 0 < dual (γ ^ 2) := by unfold dual; positivity
  have hc : -2 < crit (dual (γ ^ 2)) := by have := four_lt hγ; unfold crit; linarith
  exact StageLaw.isProbabilityMeasure_chordal hK (N7_1.legal_adj (hc.trans_le h₁) (hc.trans_le h₂)).1

/-! ## Independent coordinates -/

theorem law3 {Ω A B C : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {P : Measure Ω}
    [IsProbabilityMeasure P] {a : Ω → A} {b : Ω → B} {c : Ω → C} (ha : Measurable a) (hb : Measurable b) (hc : Measurable c)
    (h1 : IndepFun a (fun ω => (b ω, c ω)) P) (h2 : IndepFun b c P) :
    P.map (fun ω => (a ω, b ω, c ω)) = (P.map a).prod ((P.map b).prod (P.map c)) := by
  rw [(indepFun_iff_map_prod_eq_prod_map_map ha.aemeasurable (hb.prodMk hc).aemeasurable).1 h1,
    (indepFun_iff_map_prod_eq_prod_map_map hb.aemeasurable hc.aemeasurable).1 h2]

section pi

variable {m : ℕ} {X : Type} [MeasurableSpace X] (μ : Fin m → Measure X) [∀ i, IsProbabilityMeasure (μ i)]

theorem pi_coord (i : Fin m) : (Measure.pi μ).map (fun x => x i) = μ i := (measurePreserving_eval μ i).map_eq

theorem pi_indep : iIndepFun (fun (i : Fin m) (x : Fin m → X) => x i) (Measure.pi μ) :=
  iIndepFun_pi (X := fun _ x => x) fun _ => aemeasurable_id

end pi

/-- A probability law on a type with at most one point. -/
theorem prob_subsingleton {X : Type} [MeasurableSpace X] [Subsingleton X] (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    μ = ν := by
  refine Measure.ext fun A _ => ?_
  rcases A.eq_empty_or_nonempty with rfl | h
  · simp
  · rw [Subsingleton.eq_univ_of_nonempty h, measure_univ, measure_univ]

/-- **The common part of the four cases**: only the reading `g` of the pair of walls, the law, and the places of the sectors are left. -/
theorem frame_of (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {g : Curve × Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (hv : ∀ i, 0 < v i)
    (hsum : ∑ i, v i = sideW γ ρ₁ + midW γ + sideW γ ρ₂) (hmid : v i = midW γ) (hg : Measurable g)
    (hlaw : ((adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map bothWalls).map g = fanLaw γ v)
    (hw : ∀ q : Curve × Curve, (∀ s, sw γ ρ₁ ρ₂ s = 0 → pair q s = rayCurve s) → MoT.walls i (g q) = pair q)
    (hs : ∀ s, 0 < sw γ ρ₁ ρ₂ s → ∀ q : Curve × Curve, MoT.walls (j s) (g q) = fun t => if t = s then rayCurve s else pair q s)
    (hl : 0 < sw γ ρ₁ ρ₂ .left → ∃ a : Fin n, j .left = a.castSucc ∧ i = a.succ)
    (hr : 0 < sw γ ρ₁ ρ₂ .right → ∃ a : Fin n, i = a.castSucc ∧ j .right = a.succ)
    (htri : (Measure.pi fun i => wedge γ (v i)).map (triple γ ρ₁ ρ₂ i j) =
      (wedge₀ γ (sideW γ ρ₁)).prod ((wedge γ (midW γ)).prod (wedge₀ γ (sideW γ ρ₂)))) :
    ∃ f, Frame γ ρ₁ ρ₂ v f i j := by
  obtain ⟨-, a2, a3, a4, -⟩ := S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂
  have hb : AEMeasurable bothWalls (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) := (a2 .left).prodMk (a2 .right)
  have hz : ∀ s, sw γ ρ₁ ρ₂ s = 0 → ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, wall c s = rayCurve s := by
    intro s e
    cases s
    · exact a3 (crit_of_zero hγ.1 e)
    · exact a4 (crit_of_zero hγ.1 e)
  have hp : ∀ c s, pair (bothWalls c) s = wall c s := fun c s => by cases s <;> rfl
  have hz' : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ s, sw γ ρ₁ ρ₂ s = 0 → pair (bothWalls c) s = rayCurve s := by
    have h : ∀ s, ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, sw γ ρ₁ ρ₂ s = 0 → pair (bothWalls c) s = rayCurve s := fun s => by
      by_cases e : sw γ ρ₁ ρ₂ s = 0
      · exact (hz s e).mono fun c hc _ => (hp c s).trans hc
      · exact ae_of_all _ fun c h => absurd h e
    filter_upwards [h .left, h .right] with c k1 k2 s
    cases s; exacts [k1, k2]
  have he := hb.ae_eq_mk
  refine ⟨fun c => g (hb.mk _ c), hv, hsum, hmid, hg.comp hb.measurable_mk, ?_, ?_, ⟨g, hg, ?_⟩, fun s h => ?_, hz, fun s => ?_, hl, hr, ⟨?_, htri⟩⟩
  · rw [← hlaw, Measure.map_congr he, Measure.map_map hg hb.measurable_mk]; rfl
  · filter_upwards [he, hz'] with c e k
    rw [← e, hw _ k]; exact funext (hp c)
  · filter_upwards [he] with c e
    rw [e]
  · filter_upwards [he] with c e
    rw [← e, hs s h]
    funext t
    show (if t = s then _ else _) = if t = s then _ else _
    rw [hp]
  · cases s
    exacts [sideW_nonneg hγ.1 h₁, sideW_nonneg hγ.1 h₂]
  · refine (Measurable.prodMk ?_ ((measurable_pi_apply i).prodMk ?_)).aemeasurable
    · by_cases e : sw γ ρ₁ ρ₂ .left = 0
      · simp only [e, ite_true]; exact measurable_const
      · simp only [e, ite_false]; exact measurable_pi_apply _
    · by_cases e : sw γ ρ₁ ρ₂ .right = 0
      · simp only [e, ite_true]; exact measurable_const
      · simp only [e, ite_false]; exact measurable_pi_apply _

theorem wedge₀_pos {W : ℝ} (h : 0 < W) : wedge₀ γ W = wedge γ W := by unfold wedge₀; rw [ite_eq_right h.ne']

/-- **There is a frame, for all weights.** -/
theorem exists_frame (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∃ (n : ℕ) (v : Fin (n + 1) → ℝ) (f : Curve → Fin n → Curve) (i : Fin (n + 1)) (j : Side → Fin (n + 1)), Frame γ ρ₁ ρ₂ v f i j := by
  have hP := prob_line hγ h₁ h₂
  have hw := midW_pos hγ
  obtain ⟨-, a2, -⟩ := S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂
  have hb : AEMeasurable bothWalls (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) := (a2 .left).prodMk (a2 .right)
  obtain ⟨b1, b2, -⟩ := S28C2.walls_outward γ ρ₁ ρ₂ hγ h₁ h₂
  have one : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id
  rcases (sideW_nonneg hγ.1 h₁).eq_or_lt with e1 | e1 <;> rcases (sideW_nonneg hγ.1 h₂).eq_or_lt with e2 | e2
  · -- no cut
    have s1 : sw γ ρ₁ ρ₂ .left = 0 := e1.symm
    have s2 : sw γ ρ₁ ρ₂ .right = 0 := e2.symm
    have hv : ∀ i, 0 < (fun _ : Fin 1 => midW γ) i := fun _ => hw
    have := (S13F.fanLaw_spec hγ _ hv).2.1
    have hg : Measurable fun (_ : Curve × Curve) (k : Fin 0) => (k.elim0 : Curve) := measurable_pi_iff.2 fun k => k.elim0
    have pb := (Measure.isProbabilityMeasure_map_iff hb).2 hP
    have pg := (Measure.isProbabilityMeasure_map_iff (μ := (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map bothWalls) hg.aemeasurable).2 pb
    refine ⟨0, fun _ => midW γ, _, 0, fun _ => 0, (frame_of (g := fun _ k => k.elim0) hγ h₁ h₂ hv ?_ rfl hg (prob_subsingleton _ _) (fun q hq => ?_)
      (fun s hs => ?_) (fun h => absurd s1 h.ne') (fun h => absurd s2 h.ne') ?_).choose_spec⟩
    · simp [← e1, ← e2]
    · funext s; cases s
      · exact (hq .left s1).symm
      · exact (hq .right s2).symm
    · cases s
      · exact absurd s1 hs.ne'
      · exact absurd s2 hs.ne'
    · unfold triple
      simp only [s1, s2, ite_true]
      have h := law3 (P := Measure.pi fun _ : Fin 1 => wedge γ (midW γ)) (a := fun _ => (default : Chain (Bead γ))) (b := fun x => x 0)
        (c := fun _ => (default : Chain (Bead γ))) measurable_const (measurable_pi_apply _) measurable_const (indepFun_const_left _ _)
        (indepFun_const_right _ _)
      rw [pi_coord, Measure.map_const, measure_univ, one_smul] at h
      rw [← e1, ← e2, wedge₀_zero]; exact h
  · -- only the right cut
    have s1 : sw γ ρ₁ ρ₂ .left = 0 := e1.symm
    have s2 : sw γ ρ₁ ρ₂ .right ≠ 0 := e2.ne'
    have hv : ∀ i, 0 < (![midW γ, sideW γ ρ₂] : Fin 2 → ℝ) i := by intro i; fin_cases i; exacts [hw, e2]
    refine ⟨1, ![midW γ, sideW γ ρ₂], _, 0, fun _ => 1, (frame_of (g := fun q _ => q.2) hγ h₁ h₂ hv ?_ rfl (one.comp measurable_snd) ?_ (fun q hq => ?_)
      (fun s hs q => ?_) (fun h => absurd s1 h.ne') (fun h => ⟨0, rfl, rfl⟩) ?_).choose_spec⟩
    · simp [← e1]
    · rw [S13F.fanLaw_one hγ hw e2, oneCurve]
      have h := (b2 e2).2
      rw [← e1, zero_add] at h
      have k1 := AEMeasurable.map_map_of_aemeasurable (one.comp measurable_snd).aemeasurable hb
      have k2 := AEMeasurable.map_map_of_aemeasurable one.aemeasurable (a2 .right)
      rw [← h]
      exact k1.trans k2.symm
    · funext s; cases s
      · exact (hq .left s1).symm
      · rfl
    · cases s
      · exact absurd s1 hs.ne'
      · funext t; cases t <;> rfl
    · unfold triple
      simp only [s1, s2, ite_true, ite_false]
      have hI := pi_indep fun i => wedge γ ((![midW γ, sideW γ ρ₂] : Fin 2 → ℝ) i)
      have h := law3 (P := Measure.pi fun i => wedge γ ((![midW γ, sideW γ ρ₂] : Fin 2 → ℝ) i)) (a := fun _ => (default : Chain (Bead γ)))
        (b := fun x => x 0) (c := fun x => x 1) measurable_const (measurable_pi_apply _) (measurable_pi_apply _) (indepFun_const_left _ _)
        (hI.indepFun (by decide))
      rw [pi_coord, pi_coord, Measure.map_const, measure_univ, one_smul] at h
      rw [← e1, wedge₀_zero, wedge₀_pos e2]; exact h
  · -- only the left cut
    have s1 : sw γ ρ₁ ρ₂ .left ≠ 0 := e1.ne'
    have s2 : sw γ ρ₁ ρ₂ .right = 0 := e2.symm
    have hv : ∀ i, 0 < (![sideW γ ρ₁, midW γ] : Fin 2 → ℝ) i := by intro i; fin_cases i; exacts [e1, hw]
    refine ⟨1, ![sideW γ ρ₁, midW γ], _, 1, fun _ => 0, (frame_of (g := fun q _ => q.1) hγ h₁ h₂ hv ?_ rfl (one.comp measurable_fst) ?_ (fun q hq => ?_)
      (fun s hs q => ?_) (fun h => ⟨0, rfl, rfl⟩) (fun h => absurd s2 h.ne') ?_).choose_spec⟩
    · simp [← e2]
    · rw [S13F.fanLaw_one hγ e1 hw, oneCurve]
      have h := (b1 e1).2
      rw [← e2, add_zero] at h
      have k1 := AEMeasurable.map_map_of_aemeasurable (one.comp measurable_fst).aemeasurable hb
      have k2 := AEMeasurable.map_map_of_aemeasurable one.aemeasurable (a2 .left)
      rw [← h]
      exact k1.trans k2.symm
    · funext s; cases s
      · rfl
      · exact (hq .right s2).symm
    · cases s
      · funext t; cases t <;> rfl
      · exact absurd s2 hs.ne'
    · unfold triple
      simp only [s1, s2, ite_true, ite_false]
      have hI := pi_indep fun i => wedge γ ((![sideW γ ρ₁, midW γ] : Fin 2 → ℝ) i)
      have h3 : IndepFun (fun x : Fin 2 → Chain (Bead γ) => x 0) (fun x => (x 1, (default : Chain (Bead γ))))
          (Measure.pi fun i => wedge γ ((![sideW γ ρ₁, midW γ] : Fin 2 → ℝ) i)) :=
        (hI.indepFun (by decide)).comp measurable_id (measurable_id.prodMk measurable_const)
      have h := law3 (measurable_pi_apply _) (measurable_pi_apply _) measurable_const h3 (indepFun_const_right _ _)
      rw [pi_coord, pi_coord, Measure.map_const, measure_univ, one_smul] at h
      rw [← e2, wedge₀_zero, wedge₀_pos e1]; exact h
  · -- both cuts
    have s1 : sw γ ρ₁ ρ₂ .left ≠ 0 := e1.ne'
    have s2 : sw γ ρ₁ ρ₂ .right ≠ 0 := e2.ne'
    have hv : ∀ i, 0 < (![sideW γ ρ₁, midW γ, sideW γ ρ₂] : Fin 3 → ℝ) i := by intro i; fin_cases i; exacts [e1, hw, e2]
    have hsum : ∑ i, (![sideW γ ρ₁, midW γ, sideW γ ρ₂] : Fin 3 → ℝ) i = sideW γ ρ₁ + midW γ + sideW γ ρ₂ := by
      simp [Fin.sum_univ_three]
    have hg : Measurable fun q : Curve × Curve => (![q.1, q.2] : Fin 2 → Curve) :=
      measurable_pi_iff.2 fun k => by fin_cases k; exacts [measurable_fst, measurable_snd]
    refine ⟨2, ![sideW γ ρ₁, midW γ, sideW γ ρ₂], _, 1, fun s => s.select 0 2, (frame_of (g := fun q => ![q.1, q.2]) hγ h₁ h₂ hv hsum rfl hg ?_
      (fun q hq => ?_) (fun s hs q => ?_) (fun h => ⟨0, rfl, rfl⟩) (fun h => ⟨1, rfl, rfl⟩) ?_).choose_spec⟩
    · have hT : ∀ y ∈ Ioo 0 (sideW γ ρ₁ + midW γ + sideW γ ρ₂), Measurable (S13F.ray γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂) y) := fun y hy =>
        S13F.measurable_ray hγ hy
      have m1 := hT (sideW γ ρ₁) ⟨e1, by linarith⟩
      have m2 := hT (sideW γ ρ₁ + midW γ) ⟨by linarith, by linarith⟩
      rw [pair_law hγ h₁ h₂ e1 e2 hw, Measure.map_map hg (m1.prodMk m2), S13F.fanLaw_eq, hsum, S13F.raysLaw]
      have p0 : S13F.pos (![sideW γ ρ₁, midW γ, sideW γ ρ₂] : Fin 3 → ℝ) (0 : Fin 2) = sideW γ ρ₁ := by
        unfold S13F.pos; rw [show Finset.Iic ((0 : Fin 2).castSucc) = {0} by decide]; simp
      have p1 : S13F.pos (![sideW γ ρ₁, midW γ, sideW γ ρ₂] : Fin 3 → ℝ) (1 : Fin 2) = sideW γ ρ₁ + midW γ := by
        unfold S13F.pos; rw [show Finset.Iic ((1 : Fin 2).castSucc) = {0, 1} by decide]; simp
      congr 1
      funext h k
      fin_cases k
      · exact (congrArg (fun y => S13F.ray γ _ y h) p0).symm
      · exact (congrArg (fun y => S13F.ray γ _ y h) p1).symm
    · funext s; cases s <;> rfl
    · cases s <;> funext t <;> cases t <;> rfl
    · unfold triple
      simp only [s1, s2, ite_false]
      have hI := pi_indep fun i => wedge γ ((![sideW γ ρ₁, midW γ, sideW γ ρ₂] : Fin 3 → ℝ) i)
      have h3 := (hI.indepFun_prodMk (fun i => measurable_pi_apply i) 1 2 0 (by decide) (by decide)).symm
      have h := law3 (measurable_pi_apply _) (measurable_pi_apply _) (measurable_pi_apply _) h3 (hI.indepFun (by decide : (1 : Fin 3) ≠ 2))
      rw [pi_coord, pi_coord, pi_coord] at h
      rw [wedge₀_pos e1, wedge₀_pos e2]; exact h

end MoT.S28C4
