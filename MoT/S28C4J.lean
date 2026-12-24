import MoT.S28C4G
import MoT.Sk15Join

/-!
# Piece 28.C4, part J: matching along the walls, outer banks (clauses 3 and 4 of the theorem)

* `counter_map`: the wedge with other curves, Borel functions of the counterflow line.
* `ae_matched`: lengths match along both walls; a wall of weight zero has no exterior, only the finiteness of the initial lengths is left.
* `ae_outer`: outer banks and contacts of a wall of positive weight, from Theorem 15.4 for this one wall.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S13C0 MoT.Anc MoT.Sk13

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ}

theorem measurable_fam {u : Curve → Fin n → Curve} (hu : Measurable u) :
    Measurable fun r : RawChain (Dec hWin 1) => r.map (onCurves (V := hWin) (fam u)) := by
  have h1 : Measurable fun c : Fin 1 → Curve => u (c 0) := hu.comp (measurable_pi_apply 0)
  exact RawChain.measurable_map (measurable_fst.prodMk (h1.comp measurable_snd))

/-- **The wedge with other curves.** -/
theorem counter_map (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {u : Curve → Fin n → Curve} (hu : Measurable u) :
    (counterWedge γ ρ₁ ρ₂).map (fun r => r.map (onCurves (fam u))) =
      rawDecorated γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂) ((adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map u) := by
  have hP := prob_line hγ h₁ h₂
  set P := adjLaw (dual (γ ^ 2)) ρ₁ ρ₂
  have hu' : IsProbabilityMeasure (P.map u) := (Measure.isProbabilityMeasure_map_iff hu.aemeasurable).2 inferInstance
  have m1 : Measurable fun (c : ℕ → Curve) (i : ℕ) => u (c i) := measurable_pi_iff.2 fun i => hu.comp (measurable_pi_apply i)
  have h1 := Measure.map_prod_map (rawWedge γ (sideW γ ρ₁ + midW γ + sideW γ ρ₂)) (Measure.infinitePi fun _ : ℕ => P) measurable_id m1
  rw [Measure.map_id, Measure.infinitePi_map_pi (fun _ : ℕ => P) fun _ => hu] at h1
  have e : asProb (P.map u) = P.map u := by unfold asProb; exact ite_eq_left hu'
  unfold counterWedge
  rw [decorated_one, Measure.map_map (measurable_fam hu) measurable_chainOne]
  unfold rawDecorated
  rw [e, h1, Measure.map_map S15O1.measurable_attach (measurable_id.prodMap m1)]
  congr 1
  funext q k
  show ((q.1 k).map _).map _ = (q.1 k).map _
  rcases q.1 k with _ | x <;> rfl

theorem counter_frame (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (Fr : Frame γ ρ₁ ρ₂ v f i j) :
    (counterWedge γ ρ₁ ρ₂).map (fun r => r.map (onCurves (fam f))) = rawDecorated γ (∑ i, v i) (fanLaw γ v) := by
  rw [counter_map hγ h₁ h₂ Fr.meas, Fr.law, Fr.sum]

/-! ## Regular lists -/

/-- Almost every wedge is regular, in every representation. -/
theorem reg_code (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) : ∀ᵐ C ∂wedge γ W, ∀ r, plainBeads γ r = C → RegChain γ r := by
  obtain ⟨f, hf, h1⟩ := S15B51.exists_code hγ hW
  have pρ : IsProbabilityMeasure ((wedge γ W).map f) := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).2 inferInstance
  have hlaw : ((wedge γ W).map f).map (plainBeads γ) = wedge γ W := by
    rw [Measure.map_map (measurable_plainBeads γ) hf,
      Measure.map_congr (show plainBeads γ ∘ f =ᵐ[wedge γ W] id from h1.mono fun C h => h.1), Measure.map_id]
  have hR := (S13R1.same_law hγ (ρ := (wedge γ W).map f) (ρ' := rawWedge γ W) hlaw (S15B51.rep_wedge hγ hW).reg).1.1
  filter_upwards [h1, ae_of_ae_map hf.aemeasurable hR] with C a b r e
  exact S13R1.reg_congr (e.trans a.1.symm) b

theorem bankPos_fin {r : RawChain HField} (hr : RegChain γ r) {m : ℕ} (hm : (r m).isSome) (s : Side) (x : ℝ) : bankPos γ r s m x < ⊤ := by
  obtain ⟨⟨l, h⟩, e⟩ := Option.isSome_iff_exists.1 hm
  have e2 : fieldAt r m = h := by simp [fieldAt, e]
  refine ENNReal.add_lt_top.2 ⟨hr.prefix_length m s hm, ?_⟩
  rw [e2]; exact (hr.length m l h e).2 s x

/-- **Clause 3.** -/
theorem ae_matched (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ (d : Side → CutData) (e : CutData), (∀ s, (d s).Of γ half (extWalls s) r) →
      e.Of γ half midWalls r → ∀ s, Matched γ (d s) s.opp e s := by
  obtain ⟨n, v, f, i, j, Fr⟩ := exists_frame hγ h₁ h₂
  have hΦ := counter_frame hγ h₁ h₂ Fr
  have mΦ := measurable_fam Fr.meas
  obtain ⟨c1, c2, -⟩ := MoT.Sk15.join_15_text_fan γ hγ n v Fr.pos
  have h3 : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, _ := ae_of_ae_map mΦ.aemeasurable (by rw [hΦ]; exact c2)
  have h4 : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ q, plainBeads γ q = sector γ i (r.map (onCurves (fam f))) → RegChain γ q := by
    refine ae_of_ae_map mΦ.aemeasurable (p := fun R => ∀ q, plainBeads γ q = sector γ i R → RegChain γ q) ?_
    rw [hΦ]
    have a1 : Measurable fun x : Fin (n + 1) → Chain (Bead γ) => x i := measurable_pi_apply i
    refine ae_of_ae_map c1.1 (p := fun x : Fin (n + 1) → Chain (Bead γ) => ∀ q, plainBeads γ q = x i → RegChain γ q) ?_
    rw [c1.2]
    refine ae_of_ae_map a1.aemeasurable (p := fun C : Chain (Bead γ) => ∀ q, plainBeads γ q = C → RegChain γ q) ?_
    rw [pi_coord (fun i => wedge γ (v i)) i, Fr.mid]
    exact reg_code hγ (midW_pos hγ)
  filter_upwards [ae_chain hγ h₁ h₂ Fr, h3, h4] with r H ⟨⟨dd, hdd⟩, hM⟩ hR d e hd he s
  have he' := (H.of_mid e).2 he
  rcases (Fr.nonneg s).eq_or_lt with hs | hs
  · have hn := fun m => no_entry (fun k l g c hk => (H.line k l g c hk).zero s hs.symm) (hd s) m
    have hr : RegChain γ e.out := hR e.out ((H.mid_eq.trans (H.lists.2.1.trans ?_)).symm)
    · refine ⟨fun m x hm => ?_, fun m x hm _ => bankPos_fin hr hm s x, fun m m' x y hm => ?_⟩ <;> (rw [hn m] at hm; exact absurd hm (by simp))
    · rw [← H.lists.2.1]
      exact (pieces_chain (γ := γ) (A := midWalls) isOpen_half (V := hWin) Subset.rfl H.labelled fun k l g c hk => (H.shapes k l g c hk).2).2.2 e he
  · have hds := (H.of_side hs (d s)).2 (hd s)
    have hall : j s ≠ i → ∀ a, (Function.update (Function.update dd i e) (j s) (d s) a).Of γ half (MoT.walls a) (r.map (onCurves (fam f))) := by
      intro hne a
      by_cases h5 : a = j s
      · subst h5; rw [Function.update_self]; exact hds
      · rw [Function.update_of_ne h5]
        by_cases h6 : a = i
        · subst h6; rw [Function.update_self]; exact he'
        · rw [Function.update_of_ne h6]; exact hdd a
    have key : ∀ hne : j s ≠ i, ∀ a : Fin n, _ := fun hne => hM _ (hall hne)
    have u1 : Function.update (Function.update dd i e) (j s) (d s) (j s) = d s := Function.update_self _ _ _
    have u2 : j s ≠ i → Function.update (Function.update dd i e) (j s) (d s) i = e := fun hne => by
      rw [Function.update_of_ne hne.symm, Function.update_self]
    cases s
    · obtain ⟨a, ha, hi⟩ := Fr.left hs
      have hne : j .left ≠ i := by rw [ha, hi]; exact (Fin.castSucc_lt_succ).ne
      have h7 := key hne a
      rw [← ha, ← hi, u1, u2 hne] at h7
      exact h7
    · obtain ⟨a, hi, ha⟩ := Fr.right hs
      have hne : j .right ≠ i := by rw [ha, hi]; exact (Fin.castSucc_lt_succ).ne'
      have h7 := key hne a
      rw [← ha, ← hi, u1, u2 hne] at h7
      exact S13G.matched_symm h7

/-! ## Outer banks -/

/-- The wedge with the wall of side `s` alone is the wedge of Theorem 15.4. -/
theorem ae_outer_side (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) (s : Side) (hs : 0 < sw γ ρ₁ ρ₂ s) :
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ i l h c, r i = some (l, h, c) → qLen γ h (wall (c 0) s).realTrace = 0 ∧
      ∀ d : CutData, d.Of γ half (extWalls s) r → ∀ m l' g, d.out m = some (l', g) → d.idx m = i →
        ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ g s B = qLen γ h (Anc.outerImage (d.piece m).F s B) := by
  obtain ⟨n, v, f, i₀, j, Fr⟩ := exists_frame hγ h₁ h₂
  have hP := prob_line hγ h₁ h₂
  let u : Curve → Fin 1 → Curve := fun c => one1 (MoT.walls i₀ (f c) s)
  have hu0 : Measurable fun c => MoT.walls i₀ (f c) s := (S13C2.measurable_walls i₀ s).comp Fr.meas
  have hu : Measurable u := measurable_one1.comp hu0
  have hue : (fun c => MoT.walls i₀ (f c) s) =ᵐ[adjLaw (dual (γ ^ 2)) ρ₁ ρ₂] fun c => wall c s := Fr.walls.mono fun c hc => congrFun hc s
  have hw := midW_pos hγ
  have ho := S28C2.walls_outward γ ρ₁ ρ₂ hγ h₁ h₂
  have n1 := sideW_nonneg hγ.1 h₁
  have n2 := sideW_nonneg hγ.1 h₂
  have hcut : CutMatches γ ((counterWedge γ ρ₁ ρ₂).map fun r => r.map (onCurves (fam u))) := by
    rw [counter_map hγ h₁ h₂ hu]
    have e1 : (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map u = oneCurve ((adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map fun c => wall c s) := by
      rw [← Measure.map_congr hue]
      exact (Measure.map_map measurable_one1 hu0).symm
    rw [e1]
    cases s
    · rw [(ho.1 hs).2, add_assoc]
      exact (MoT.Sk15.join_15_4 γ (sideW γ ρ₁) (midW γ + sideW γ ρ₂) hγ hs (by linarith)).2.1
    · rw [(ho.2.1 hs).2]
      exact (MoT.Sk15.join_15_4 γ (sideW γ ρ₁ + midW γ) (sideW γ ρ₂) hγ (by linarith) hs).2.1
  filter_upwards [ae_chain hγ h₁ h₂ Fr, ae_of_ae_map (measurable_fam hu).aemeasurable hcut] with r H ⟨⟨d0, hd0⟩, hM⟩ i l h c hi
  have hu1 : ∀ k l g c, r k = some (l, g, c) → fam u c = one1 (wall (c 0) s) := fun k l g c hk => by
    exact congrArg (fun w : Side → Curve => one1 (w s)) (H.line k l g c hk).mid
  have hi' : r.map (onCurves (fam u)) i = some (l, h, fam u c) := map_some.2 ⟨(h, c), hi, rfl⟩
  refine ⟨?_, fun d hd m l' g hm hdi => ?_⟩
  · have h1 := ((hM d0 hd0).contact i l h _ hi').2
    rw [hu1 _ _ _ _ hi] at h1; exact h1
  · have h2 : d.Of γ half (MoT.walls (sideOf s)) (r.map (onCurves (fam u))) := by
      rw [of_map]
      refine of_congr (fun k l g c hk => ?_) hd
      rw [hu1 _ _ _ _ hk]
      have h3 := ext_walls s (c 0)
      have h4 : (extWalls s fun _ : Fin 1 => c 0) = extWalls s c := by funext t; unfold extWalls; rfl
      exact h4.symm.trans h3
    have h5 : IsCut γ (r.map (onCurves (fam u))) (Function.update d0 s d) := fun t => by
      by_cases ht : t = s
      · subst ht; rw [Function.update_self]; exact h2
      · rw [Function.update_of_ne ht]; exact hd0 t
    have h6 := (hM _ h5).outer s m l' g
    rw [Function.update_self] at h6
    exact h6 hm l h (fam u c) (by rw [hdi]; exact hi')

/-- **Clause 4.** -/
theorem ae_outer (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) :
    ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ i l h c, r i = some (l, h, c) → QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ h) (qLen γ h) ∧
      (∀ s, 0 < s.select (sideW γ ρ₁) (sideW γ ρ₂) → qLen γ h (wall (c 0) s).realTrace = 0) ∧
      ∀ (s : Side) (d : CutData), d.Of γ half (extWalls s) r → ∀ m l' g, d.out m = some (l', g) → d.idx m = i →
        ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ g s B = qLen γ h (Anc.outerImage (d.piece m).F s B) := by
  obtain ⟨n, v, f, i₀, j, Fr⟩ := exists_frame hγ h₁ h₂
  have h3 : ∀ᵐ r ∂counterWedge γ ρ₁ ρ₂, ∀ s, 0 < sw γ ρ₁ ρ₂ s → ∀ i l h c, r i = some (l, h, c) → qLen γ h (wall (c 0) s).realTrace = 0 ∧
      ∀ d : CutData, d.Of γ half (extWalls s) r → ∀ m l' g, d.out m = some (l', g) → d.idx m = i →
        ∀ B ⊆ Ioi (0 : ℝ), MeasurableSet B → bankLen γ g s B = qLen γ h (Anc.outerImage (d.piece m).F s B) := by
    refine ae_all_iff.2 fun s => ?_
    by_cases hs : 0 < sw γ ρ₁ ρ₂ s
    · exact (ae_outer_side hγ h₁ h₂ s hs).mono fun _ h _ => h
    · exact ae_of_all _ fun _ h => absurd h hs
  filter_upwards [ae_chain hγ h₁ h₂ Fr, h3] with r H h4 i l h c hi
  have hf : forget r i = some (l, h) := map_some.2 ⟨(h, c), hi, rfl⟩
  refine ⟨(H.reg.length i l h hf).1.limit, fun s hs => (h4 s hs i l h c hi).1, fun s d hd m l' g hm hdi => ?_⟩
  rcases (Fr.nonneg s).eq_or_lt with hs | hs
  · have := no_entry (fun k l g c hk => (H.line k l g c hk).zero s hs.symm) hd m
    rw [hm] at this; exact absurd this (by simp)
  · exact (h4 s hs i l h c hi).2 d hd m l' g hm hdi

end MoT.S28C4
