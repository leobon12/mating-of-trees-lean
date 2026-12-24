import MoT.S28C5C
import MoT.S28C4B
import MoT.Sk15Join

/-!
# Piece 28.C5, part D: the walls as a fan, and the Borel map

* `ae_beads`: what holds for almost every curve holds for the curves in all beads.
* `walls_law`: the wedge with the walls of its counterflow lines is the wedge with a fan (28.C4, `Frame`), for all weights.
* `all_sectors`: the sectors of this fan are the middle and the exteriors of positive weight, and nothing else.
* `recovers_of_law`: 28.C5, from the law of the three chains (clause 1 of 28.C4).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.For MoT.Sk28 MoT.S28C1 MoT.S28C3 MoT.S28C4 MoT.S13C0

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ} {v : Fin (n + 1) → ℝ} {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)}

theorem measurable_one : Measurable fun (c : Curve) (_ : Fin 1) => c := measurable_pi_iff.2 fun _ => measurable_id

theorem prob_one (ν : Measure Curve) [IsProbabilityMeasure ν] : IsProbabilityMeasure (oneCurve ν) :=
  (Measure.isProbabilityMeasure_map_iff measurable_one.aemeasurable).2 inferInstance

/-- What holds for almost every curve holds, almost surely, for the curves in all beads. -/
theorem ae_beads {W : ℝ} {ν : Measure Curve} [IsProbabilityMeasure ν] {Q : Curve → Prop} (h : ∀ᵐ c ∂ν, Q c) :
    ∀ᵐ r ∂rawDecorated γ W (oneCurve ν), ∀ k l h c, r k = some (l, h, c) → Q (c 0) := by
  have := prob_one ν
  obtain ⟨G, hG, hGm, hGQ⟩ := h.exists_measurable_mem
  have h1 := S15O1.ae_oneCurve hGm hG
  filter_upwards [S13R1.ae_curves (hGm.preimage (measurable_pi_apply (0 : Fin 1))) h1 (rawWedge γ W)] with r hr k l h c e
  exact hGQ _ (hr k l h c e)

theorem measurable_onWalls (hf : Measurable f) : Measurable (onWalls f) :=
  RawChain.measurable_map (measurable_fst.prodMk (hf.comp ((measurable_pi_apply 0).comp measurable_snd)))

/-- **The wedge with the walls as curves is the wedge with a fan.** -/
theorem walls_law {W : ℝ} {ν : Measure Curve} [IsProbabilityMeasure ν] (hf : Measurable f) :
    (rawDecorated γ W (oneCurve ν)).map (onWalls f) = rawDecorated γ W (ν.map f) := by
  have := prob_one ν
  have := (Measure.isProbabilityMeasure_map_iff (μ := ν) hf.aemeasurable).2 inferInstance
  have hf' : Measurable fun c : Fin 1 → Curve => f (c 0) := hf.comp (measurable_pi_apply 0)
  have e : onWalls f ∘ (attach : RawChain HField × (ℕ → Fin 1 → Curve) → _) = attach ∘ Prod.map id (fun c k => f (c k 0)) := by
    funext ⟨r, c⟩ k
    simp [onWalls, attach, RawChain.map, onCurves, Option.map_map, Function.comp_def]
  have hg : Measurable fun (c : ℕ → Fin 1 → Curve) k => f (c k 0) := measurable_pi_iff.2 fun k => hf'.comp (measurable_pi_apply k)
  unfold rawDecorated
  rw [asProb_eq, asProb_eq, Measure.map_map (measurable_onWalls hf) S15O1.measurable_attach, e,
    ← Measure.map_map S15O1.measurable_attach (measurable_id.prodMap hg), ← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id,
    Measure.infinitePi_map_pi (μ := fun _ : ℕ => oneCurve ν) (fun _ => hf')]
  congr 3
  funext _
  exact Measure.map_map hf' measurable_one

/-! ## The sectors of the frame -/

/-- The curves of a fan are not the rays. -/
theorem fan_not_ray (hγ : γ ∈ Ioo 0 2) (hv : ∀ i, 0 < v i) : ∀ᵐ c ∂fanLaw γ v, ∀ k s, c k ≠ rayCurve s := by
  have := S13F.prob_fan hγ (∑ i, v i)
  have hx := S13F.pos_mem hv
  have hF : Measurable fun (h : HField) (j : Fin n) => S13F.ray γ (∑ i, v i) (S13F.pos v j) h :=
    measurable_pi_iff.2 fun j => S13F.measurable_ray hγ (hx j)
  have h1 : ∀ s : Side, ∃ x : ℚ, (x : ℝ) ∈ s.ray ∧ realPt x ∈ (rayCurve s).trace := fun s => by
    obtain ⟨φ, hφ⟩ := N62_7Fin.exists_clocked (N14_1.continuousOn_rayFun s)
    have h2 : realPt (s.sign * 1) ∈ (rayCurve s).trace := by
      rw [S13C0.rayCurve_ofFun, hφ.trace]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      simp only [N14_1.rayFun]
      rw [ite_eq_left (by norm_num)]
      congr 1; ring
    cases s
    · exact ⟨-1, by simp [Side.ray, Side.sign], by simpa [Side.sign] using h2⟩
    · exact ⟨1, by simp [Side.ray, Side.sign], by simpa [Side.sign] using h2⟩
  rw [S13F.fanLaw_eq, S13F.raysLaw]
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun s => ?_
  refine ae_of_ae_map (f := fun c : Fin n → Curve => c k) (p := fun c => c ≠ rayCurve s) (measurable_pi_apply k).aemeasurable ?_
  rw [Measure.map_map (measurable_pi_apply k) hF]
  show ∀ᵐ c ∂(fanData γ (∑ i, v i)).law.map (S13F.ray γ (∑ i, v i) (S13F.pos v k)), c ≠ rayCurve s
  rw [(S13F.ray_law hγ (hx k)).2]
  filter_upwards [N5_3.ae_ordinary_holder (S13F.ordinary_sq hγ) (S13F.rayWord_legal (hx k)) s] with c hc e
  obtain ⟨x, hx1, hx2⟩ := h1 s
  exact hc.2 x hx1 (e ▸ hx2)

/-- **The sectors of the frame** are the middle and the exteriors of positive weight. -/
theorem all_sectors (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) (F : Frame γ ρ₁ ρ₂ v f i j)
    (i' : Fin (n + 1)) : i' = i ∨ ∃ s, 0 < sw γ ρ₁ ρ₂ s ∧ i' = j s := by
  have := prob_line hγ h₁ h₂
  have h1 := fan_not_ray hγ F.pos
  rw [← F.law] at h1
  have h2 := ae_of_ae_map F.meas.aemeasurable h1
  have h3 : ∀ s, ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, (sw γ ρ₁ ρ₂ s = 0 → wall c s = rayCurve s) ∧
      (0 < sw γ ρ₁ ρ₂ s → MoT.walls (j s) (f c) = extWalls s fun _ => c) := fun s => by
    rcases (F.nonneg s).eq_or_lt with h | h
    · exact (F.zero s h.symm).mono fun c hc => ⟨fun _ => hc, fun h' => absurd h h'.ne⟩
    · exact (F.side s h).mono fun c hc => ⟨fun h' => absurd h' h.ne', fun _ => hc⟩
  obtain ⟨c, c1, c2, c3, c4⟩ := (h2.and (F.walls.and ((h3 .left).and (h3 .right)))).exists
  have L : ∀ k : Fin (n + 1), MoT.walls k (f c) .left = rayCurve .left → k.1 = 0 := fun k hk => by
    by_contra h0
    have : MoT.walls k (f c) .left = f c ⟨k.1 - 1, by omega⟩ := by
      show (if h : 0 < k.1 then _ else rayCurve .left) = _
      rw [dite_eq_left (Nat.pos_of_ne_zero h0)]
    exact c1 _ _ (this.symm.trans hk)
  have R : ∀ k : Fin (n + 1), MoT.walls k (f c) .right = rayCurve .right → k.1 = n := fun k hk => by
    by_contra h0
    have hk' : k.1 < n := by omega
    have : MoT.walls k (f c) .right = f c ⟨k.1, hk'⟩ := by
      show (if h : k.1 < n then _ else rayCurve .right) = _
      rw [dite_eq_left hk']
    exact c1 _ _ (this.symm.trans hk)
  rcases lt_trichotomy i'.1 i.1 with h | h | h
  · right
    have hl : 0 < sw γ ρ₁ ρ₂ .left := (F.nonneg .left).lt_of_ne fun h0 => by
      have := L i (by rw [c2]; exact c3.1 h0.symm)
      omega
    obtain ⟨a, e1, e2⟩ := F.left hl
    have h4 := L (j .left) (by rw [c3.2 hl]; simp [extWalls])
    rw [e1] at h4
    refine ⟨.left, hl, Fin.ext ?_⟩
    rw [e1, h4]; rw [e2] at h
    simp only [Fin.val_succ, Fin.val_castSucc] at h h4; omega
  · exact Or.inl (Fin.ext h)
  · right
    have hr : 0 < sw γ ρ₁ ρ₂ .right := (F.nonneg .right).lt_of_ne fun h0 => by
      have := R i (by rw [c2]; exact c4.1 h0.symm)
      omega
    obtain ⟨a, e1, e2⟩ := F.right hr
    have h4 := R (j .right) (by rw [c4.2 hr]; simp [extWalls])
    refine ⟨.right, hr, Fin.ext ?_⟩
    rw [h4]; rw [e1] at h; rw [e2] at h4
    simp only [Fin.val_succ, Fin.val_castSucc] at h h4; omega

/-! ## The Borel map -/

/-- The three chains of surfaces of 28.C5. -/
def three (γ : ℝ) (r : RawChain (Dec hWin 1)) : Chain (Bead γ) × Chain (DBead γ 1) × Chain (Bead γ) :=
  (exterior γ .left r, beads γ (mid γ r), exterior γ .right r)

/-- The undecorated chain can be read off the decorated one. -/
theorem forget_congr {s t : RawChain (Dec hWin n)} (h : beads γ s = beads γ t) : plainBeads γ (forget s) = plainBeads γ (forget t) := by
  have e : ∀ u : RawChain (Dec hWin n), ((u.map (DBead.mk γ)).map (undress γ)) = (forget u).map (Bead.of γ) := fun u => by
    unfold forget; rw [S13R1.map_map, S13R1.map_map]; rfl
  have h1 := S13R1.same_map (undress γ) (Quotient.exact h : SameChain (s.map (DBead.mk γ)) (t.map (DBead.mk γ)))
  rw [e, e] at h1
  exact Quotient.sound h1

/-- What is used of one wedge with its counterflow lines. -/
structure Fits (γ : ℝ) (f : Curve → Fin n → Curve) (i : Fin (n + 1)) (j : Side → Fin (n + 1)) (w : Side → ℝ)
    (g : (Fin (n + 1) → Chain (Bead γ)) → Chain (DBead γ n)) (r : RawChain (Dec hWin 1)) : Prop where
  neat : ∀ k l h c, r k = some (l, h, c) → Neatly f i (c 0) ∧ (∀ i', GoodWalls (MoT.walls i' (f (c 0)))) ∧
    ∀ s, 0 < w s → MoT.walls (j s) (f (c 0)) = extWalls s fun _ => c 0
  labels : Labelled r
  back : g (fun i' => sector γ i' (onWalls f r)) = beads γ (onWalls f r)
  good : ∀ x, plainBeads γ x = sector γ i (onWalls f r) → S13R1.IsGood γ x

section

variable {w : Side → ℝ} {g : (Fin (n + 1) → Chain (Bead γ)) → Chain (DBead γ n)} {r r' : RawChain (Dec hWin 1)}

theorem Fits.list (h : Fits γ f i j w g r) (i' : Fin (n + 1)) : (∃ d : CutData, d.Of γ half (MoT.walls i') (onWalls f r)) ∧
    ∀ d : CutData, d.Of γ half (MoT.walls i') (onWalls f r) → sector γ i' (onWalls f r) = plainBeads γ d.out := by
  refine sector_chain (fun a b ha hb e => ?_) i' fun k l z c e => ?_
  · have hs : ∀ m, (onWalls f r m).isSome → (r m).isSome := fun m hm => by simpa [onWalls, RawChain.map] using hm
    rw [show lab (onWalls f r) a = lab r a from S28C4.lab_map _ _ _, show lab (onWalls f r) b = lab r b from S28C4.lab_map _ _ _] at e
    exact h.labels a b (hs a ha) (hs b hb) e
  · obtain ⟨⟨z', c'⟩, h1, h2⟩ := map_some.1 e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    exact (h.neat _ _ _ _ h1).2.1 i'

theorem Fits.iff (h : Fits γ f i j w g r) (d : CutData) : d.Of γ half midWalls r ↔ d.Of γ half (MoT.walls i) (onWalls f r) :=
  (of_iff (fun k l z c e => (h.neat k l z c e).1.walls.symm) d).trans (of_map (fun c => f (c 0)) (MoT.walls i) r d).symm

/-- The middle exists, and as a chain of surfaces it is the sector `i` of the fan. -/
theorem Fits.mid (h : Fits γ f i j w g r) : (∃ m, IsMiddle γ half midWalls r m) ∧
    sector γ i (onWalls f r) = plainBeads γ (forget (Sk28.mid γ r)) := by
  obtain ⟨⟨d, hd⟩, h1⟩ := h.list i
  have h2 := middle_exists (fun k l z c e => (h.neat k l z c e).1.shape) ((h.iff d).2 hd)
  obtain ⟨d', hd', e, -⟩ := middle_spec h2
  exact ⟨h2, by rw [e]; exact h1 d' ((h.iff d').1 hd')⟩

theorem Fits.ext (h : Fits γ f i j w g r) {s : Side} (hs : 0 < w s) : sector γ (j s) (onWalls f r) = exterior γ s r := by
  refine cut_eq_of fun d => (of_map (fun c => f (c 0)) (MoT.walls (j s)) r d).trans (of_iff (fun k l z c e => ?_) d)
  exact (h.neat k l z c e).2.2 s hs

/-- **The three chains determine the decorated wedge**, on the event `Fits`. -/
theorem Fits.inj (h : Fits γ f i j w g r) (h' : Fits γ f i j w g r') (hj : ∀ i', i' = i ∨ ∃ s, 0 < w s ∧ i' = j s)
    (e : three γ r = three γ r') : beads γ r = beads γ r' := by
  simp only [three, Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3⟩ := e
  have hs : ∀ i', sector γ i' (onWalls f r) = sector γ i' (onWalls f r') := fun i' => by
    rcases hj i' with rfl | ⟨s, hs, rfl⟩
    · rw [h.mid.2, h'.mid.2, forget_congr e2]
    · rw [h.ext hs, h'.ext hs]
      cases s; exacts [e1, e3]
  refine walls_and_middle (fun k l z c e => (h.neat k l z c e).1) (fun k l z c e => (h'.neat k l z c e).1) h.mid.1 h'.mid.1
    (h.good _ h.mid.2.symm) ?_ e2
  rw [← h.back, ← h'.back]
  exact congrArg g (funext hs)

end

/-- **28.C5 from the law of the three chains.** -/
theorem recovers_of_law (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂)
    (H : HasLawOn (counterWedge γ ρ₁ ρ₂) (three γ)
      ((wedge₀ γ (sideW γ ρ₁)).prod (((critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂))))) :
    Recovers (counterWedge γ ρ₁ ρ₂) (three γ) (beads γ) := by
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  have : StandardBorelSpace (Option (ℝ × Dec hWin 1)) := N79_1Std.option_standard
  have : StandardBorelSpace (Option (ℝ × Dec hWin 0)) := N79_1Std.option_standard
  have hP := prob_line hγ h₁ h₂
  have hw := S28C4.midW_pos hγ
  have hT : 0 < sideW γ ρ₁ + midW γ + sideW γ ρ₂ := by linarith [sideW_nonneg hγ.1 h₁, sideW_nonneg hγ.1 h₂]
  obtain ⟨n, v, f, i, j, F⟩ := exists_frame hγ h₁ h₂
  obtain ⟨s1, -, -, g, -, s3⟩ := MoT.Sk15.join_15_text_fan γ hγ n v F.pos
  have hl : (counterWedge γ ρ₁ ρ₂).map (onWalls f) = rawDecorated γ (∑ i, v i) (fanLaw γ v) := by
    unfold counterWedge; rw [walls_law F.meas, F.law, F.sum]
  have hm := (measurable_onWalls F.meas).aemeasurable (μ := counterWedge γ ρ₁ ρ₂)
  rw [← hl] at s1 s3
  -- the middle is good
  have hsec : HasLawOn (counterWedge γ ρ₁ ρ₂) (fun r => sector γ i (onWalls f r)) (wedge γ (v i)) := by
    have h1 := (measurable_pi_apply i).aemeasurable.comp_aemeasurable s1.1
    refine ⟨h1.comp_aemeasurable hm, ?_⟩
    have h2 := congrArg (Measure.map fun x : Fin (n + 1) → Chain (Bead γ) => x i) s1.2
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable s1.1, pi_coord] at h2
    rw [← h2]; exact (AEMeasurable.map_map_of_aemeasurable h1 hm).symm
  have hgood := good_of_law hγ (F.pos i) hsec
  -- the curves
  have hc : ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, Neatly f i c ∧ (∀ i', GoodWalls (MoT.walls i' (f c))) ∧
      ∀ s, 0 < sw γ ρ₁ ρ₂ s → MoT.walls (j s) (f c) = extWalls s fun _ => c := by
    have k1 : ∀ᵐ c ∂fanLaw γ v, ∀ i', GoodWalls (MoT.walls i' c) := (S13C1.walls_geometry hγ v F.pos).mono fun c h => h.1
    rw [← F.law] at k1
    have k3 : ∀ s, ∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, 0 < sw γ ρ₁ ρ₂ s → MoT.walls (j s) (f c) = extWalls s fun _ => c := fun s => by
      by_cases h : 0 < sw γ ρ₁ ρ₂ s
      · exact (F.side s h).mono fun c hc _ => hc
      · exact ae_of_all _ fun _ h' => absurd h' h
    filter_upwards [ae_of_ae_map F.meas.aemeasurable k1, (S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂).1, F.walls, k3 .left, k3 .right] with c a1 a2 a3 a4 a5
    refine ⟨⟨a2, a3 ▸ a1 i, a3⟩, a1, fun s => ?_⟩
    cases s; exacts [a4, a5]
  have hlab : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, Labelled r := by
    have h1 : (counterWedge γ ρ₁ ρ₂).map forget = rawWedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂) := S15B51.forget_decorated _ _
    have h2 := S15B2.labelled_raw hγ hT
    rw [← h1] at h2
    refine (ae_of_ae_map S15B51.measurable_forget.aemeasurable h2).mono fun r hr a b ha hb e => hr a b ?_ ?_ ?_
    · simpa [forget, RawChain.map] using ha
    · simpa [forget, RawChain.map] using hb
    · rw [show lab (forget r) a = lab r a from S28C4.lab_map _ _ _, show lab (forget r) b = lab r b from S28C4.lab_map _ _ _]; exact e
  have hE : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, Fits γ f i j (sw γ ρ₁ ρ₂) g r := by
    filter_upwards [ae_beads (W := sideW γ ρ₁ + midW γ + sideW γ ρ₂) hc, hlab, ae_of_ae_map hm s3, hgood] with r a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  -- the records of the three chains
  obtain ⟨Ψ₁, g₁, m1, c1⟩ := code_wedge hγ (sideW_nonneg hγ.1 h₁)
  obtain ⟨Ψ₂, m2, c2⟩ := code_deco hγ hw (oneCurve (critical (dual (γ ^ 2))))
  obtain ⟨Ψ₃, g₃, m3, c3⟩ := code_wedge hγ (sideW_nonneg hγ.1 h₂)
  have hcode : ∀ᵐ x ∂(wedge₀ γ (sideW γ ρ₁)).prod (((critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂))),
      (g₁ (Ψ₁ x.1), beads γ (Ψ₂ x.2.1), g₃ (Ψ₃ x.2.2)) = x := by
    have q1 := Measure.quasiMeasurePreserving_fst (μ := wedge₀ γ (sideW γ ρ₁)) (ν := ((critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂)))
    have q2 := Measure.quasiMeasurePreserving_snd (μ := wedge₀ γ (sideW γ ρ₁)) (ν := ((critOut γ).map (beads γ)).prod (wedge₀ γ (sideW γ ρ₂)))
    have q3 := Measure.quasiMeasurePreserving_fst (μ := (critOut γ).map (beads γ)) (ν := wedge₀ γ (sideW γ ρ₂))
    have q4 := Measure.quasiMeasurePreserving_snd (μ := (critOut γ).map (beads γ)) (ν := wedge₀ γ (sideW γ ρ₂))
    filter_upwards [q1.ae c1, q2.ae (q3.ae c2), q2.ae (q4.ae c3)] with x e1 e2 e3
    exact Prod.ext e1 (Prod.ext e2 e3)
  rw [← H.2] at hcode
  exact recovers_of_inj H.1 (measurable_beads γ 1) (Ψ := fun x => (Ψ₁ x.1, Ψ₂ x.2.1, Ψ₃ x.2.2))
    (g := fun y => (g₁ y.1, beads γ y.2.1, g₃ y.2.2))
    ((m1.comp measurable_fst).prodMk ((m2.comp (measurable_fst.comp measurable_snd)).prodMk (m3.comp (measurable_snd.comp measurable_snd))))
    (ae_of_ae_map H.1 hcode) hE fun r hr r' hr' e => hr.inj hr' (all_sectors hγ h₁ h₂ F) e

end MoT.S28C5
