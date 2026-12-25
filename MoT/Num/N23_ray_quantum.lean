import MoT.Num.N23_RayDef
import MoT.JNHC
import MoT.SfcCone
import MoT.FullC
import MoT.Pf.S18_WalkTime
import MoT.Pf.S19_AtTime
import MoT.Pf.S19_Scala
import MoT.S19BRBC
import MoT.Pf.S23_I1ra
import MoT.Pf.S17_N17_2
import MoT.Pf.S21_O3
import QuantumZipper.Proofs.Zipper.AreaWinSWDoob

/-! # 23.6, "continuity including the seeds": the quantum side tends to zero

The curve is re-centred at the centre of the patch, the quantum tree of Theorem 20.1 is applied there, and the expected
distance goes to zero by dominated convergence, the bound being the supremum of the Brownian length processes on a
window of quantum times which contains the area of the disk. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23 MoT.Sfc

/-- A continuous function on `[0, T]` is bounded there by its bound on a dense sequence. -/
theorem le_of_dense_window {f : ℝ≥0 → ℝ} (hf : Continuous f) (T : ℝ≥0) {M : ℝ≥0∞}
    (h : ∀ t ∈ range (fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) T), ENNReal.ofReal |f t| ≤ M) :
    ∀ a ≤ T, ENNReal.ofReal |f a| ≤ M := by
  intro a ha
  have hcl : IsClosed {s : ℝ≥0 | ENNReal.ofReal |f (min s T)| ≤ M} :=
    isClosed_le (ENNReal.continuous_ofReal.comp (hf.comp (by fun_prop : Continuous fun s : ℝ≥0 => min s T)).abs)
      continuous_const
  have := hcl.closure_subset_iff.2 (show range (TopologicalSpace.denseSeq ℝ≥0) ⊆ _ by
    rintro _ ⟨m, rfl⟩
    exact h _ ⟨m, rfl⟩) ((TopologicalSpace.denseRange_denseSeq ℝ≥0) a)
  simpa [min_eq_left ha] using this

/-- The supremum of `exp (θ X t - t / 2)` over `D`. -/
def expSup {Ω : Type*} (X : ℝ≥0 → Ω → ℝ) (D : Set ℝ≥0) (θ : ℝ) (x : Ω) : ℝ≥0∞ :=
  ⨆ t ∈ D, ENNReal.ofReal (Real.exp (θ * X t x - θ ^ 2 / 2 * t))

theorem abs_le_expSup {Ω : Type*} {X : ℝ≥0 → Ω → ℝ} {x : Ω} (hX : Continuous fun t => X t x) (T : ℝ≥0) (c : ℝ)
    (hc : (T : ℝ) / 2 ≤ c) :
    ∀ a ≤ T, ENNReal.ofReal |X a x| ≤ ENNReal.ofReal (Real.exp c) *
      (expSup X (range (fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) T)) 1 x +
        expSup X (range (fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) T)) (-1) x) := by
  refine le_of_dense_window hX T fun t ht => ?_
  have htT : (t : ℝ) ≤ T := by
    obtain ⟨m, rfl⟩ := ht
    exact_mod_cast min_le_right _ _
  have h1 : |X t x| ≤ Real.exp c * (Real.exp (1 * X t x - 1 ^ 2 / 2 * t) + Real.exp ((-1) * X t x - (-1) ^ 2 / 2 * t)) := by
    have a1 : |X t x| ≤ Real.exp (X t x) + Real.exp (-X t x) := by
      rcases abs_cases (X t x) with h | h
      · linarith [h.1, Real.add_one_le_exp (X t x), Real.exp_pos (-X t x)]
      · linarith [h.1, Real.add_one_le_exp (-X t x), Real.exp_pos (X t x)]
    have key : ∀ v : ℝ, Real.exp v ≤ Real.exp c * Real.exp (v - 1 / 2 * t) := fun v => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    have e1 : (1 : ℝ) * X t x - 1 ^ 2 / 2 * t = X t x - 1 / 2 * t := by ring
    have e2 : (-1 : ℝ) * X t x - (-1) ^ 2 / 2 * t = -X t x - 1 / 2 * t := by ring
    rw [e1, e2, mul_add]
    exact a1.trans (add_le_add (key _) (key _))
  refine (ENNReal.ofReal_le_ofReal h1).trans ?_
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  unfold expSup
  refine mul_le_mul_right (add_le_add ?_ ?_) _
  · exact le_iSup₂ (f := fun u (_ : u ∈ range (fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) T)) =>
      ENNReal.ofReal (Real.exp (1 * X u x - 1 ^ 2 / 2 * u))) t ht
  · exact le_iSup₂ (f := fun u (_ : u ∈ range (fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) T)) =>
      ENNReal.ofReal (Real.exp ((-1) * X u x - (-1) ^ 2 / 2 * u))) t ht

/-- The length measure moved by an order isomorphism of the line which fixes `0`. -/
theorem map_Icc_zero (ν : Measure ℝ) (e : ℝ ≃o ℝ) (e0 : e 0 = 0) (b : ℝ) : (ν.map e) (Icc 0 (e b)) = ν (Icc 0 b) := by
  rw [Measure.map_apply e.continuous.measurable measurableSet_Icc, OrderIso.preimage_Icc, e.symm_apply_apply]
  congr 2
  rw [e.symm_apply_eq, e0]

/-- Moving the field and the two walks by a translation keeps the two lengths up to the merger. -/
theorem lengths_translate {γ : ℝ} {h : PlaneField} {A B : Curve} (z : ℂ)
    (hAs : A.start ≠ pole) (hAf : A.finish = pole) (hBs : B.start ≠ pole) (hBf : B.finish = pole)
    (hLA : IsCommonLength γ h A (wallLen γ h A)) (hLB : IsCommonLength γ h B (wallLen γ h B))
    (hm : IsLeast (A.tailPairs B) (A.merger B)) :
    let Φ : Sph ≃ₜ Sph := (Homeomorph.addRight z).onePointCongr
    wallLen γ (shiftField γ z h) (A.map Φ) (Icc 0 ((A.map Φ).merger (B.map Φ)).1) =
        wallLen γ h A (Icc 0 (A.merger B).1) ∧
      wallLen γ (shiftField γ z h) (B.map Φ) (Icc 0 ((A.map Φ).merger (B.map Φ)).2) =
        wallLen γ h B (Icc 0 (A.merger B).2) := by
  intro Φ
  have hg : h = MoT.chg γ ⊤ (fun w => 1 * w + z) (shiftField γ z h) := by
    have e1 : (fun w : ℂ => 1 * w + z) = fun w => w + z := by funext w; rw [one_mul]
    have e2 : (fun w : ℂ => w - z) ∘ (fun w => w + z) = id := by funext w; simp
    unfold shiftField
    rw [e1, MoT.chg_comp γ (MoT.Pf.S23_I1r.conf_sub z) (MoT.Pf.S23_I1r.conf_add z), e2, MoT.chg_id]
  have hΦ : ∀ w : ℂ, Φ (pt w) = pt (1 * w + z) := fun w => by rw [one_mul]; rfl
  have hpole : Φ pole = pole := rfl
  obtain ⟨eA, TA, -, wA⟩ := MoT.Pf.S19_AtTime.wallLen_move (A' := A) one_ne_zero hg hΦ hpole hAs hAf hLA
  obtain ⟨eB, TB, -, wB⟩ := MoT.Pf.S19_AtTime.wallLen_move (A' := B) one_ne_zero hg hΦ hpole hBs hBf hLB
  have hmv := MoT.Pf.S19_Scal.merger_move TA.zero TA.one TB.zero TB.one TA.run TB.run hm
  rw [hmv, wA, wB]
  exact ⟨map_Icc_zero _ eA TA.zero _, map_Icc_zero _ eB TB.zero _⟩

/-- The quantum distance of the two translated walks is the distance in the tree. -/
theorem qDist_le_treeDist {γ : ℝ} {h : PlaneField} {η : Contour} {S : Set ℝ} (G : GoodWalks γ h η S) (i : Side)
    (Z : ℝ → ℝ)
    (z : ℂ) (c : Contour) (s t : ℝ) {σ υ : ℝ} (hσ : σ ∈ S) (hυ : υ ∈ S)
    (htree : υ ≠ σ → let A := walk (γ ^ 2) η υ i; let B := walk (γ ^ 2) η σ i
      treeDist Z υ σ = (wallLen γ h A (Icc 0 (A.merger B).1)).toReal + (wallLen γ h B (Icc 0 (A.merger B).2)).toReal)
    (hs : walk (γ ^ 2) c s i = (walk (γ ^ 2) η σ i).map ((Homeomorph.addRight z).onePointCongr))
    (ht : walk (γ ^ 2) c t i = (walk (γ ^ 2) η υ i).map ((Homeomorph.addRight z).onePointCongr)) :
    qDist γ (shiftField γ z h) c s t i ≤ ENNReal.ofReal (treeDist Z υ σ) := by
  unfold qDist
  simp only [hs, ht]
  split_ifs with hAB
  · exact zero_le
  have hne : υ ≠ σ := fun e => hAB (by rw [e])
  have hm := G.merge υ hυ σ hσ hne i
  have eυ := G.ends υ hυ i
  have eσ := G.ends σ hσ i
  have cυ := G.common υ hυ i
  have cσ := G.common σ hσ i
  have htl := G.tails υ hυ σ hσ hne i
  dsimp only at hm eυ eσ cυ cσ htl
  have hstart : ∀ w : ℂ, (pt w : Sph) ≠ pole := fun w => OnePoint.coe_ne_infty w
  obtain ⟨l1, l2⟩ := lengths_translate z (by rw [eυ.1]; exact hstart _) eυ.2.1 (by rw [eσ.1]; exact hstart _) eσ.2.1
    cυ.1 cσ.1 hm
  have f1 := cυ.2.2.2.1 _ hm.1.1.2
  have f2 := cσ.2.2.2.1 _ hm.1.2.1.2
  have g1 := (measure_mono (Icc_subset_Iic_self (a := (0 : ℝ)))).trans_lt f1
  have g2 := (measure_mono (Icc_subset_Iic_self (a := (0 : ℝ)))).trans_lt f2
  rw [l1, l2, htree hne]
  rw [ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal g1.ne,
    ENNReal.ofReal_toReal g2.ne]

theorem treeDist_le_of_osc {Z : ℝ → ℝ} {a b M : ℝ} (h1 : ∀ v ∈ uIcc a b, Z a - Z v ≤ M) (h2 : ∀ v ∈ uIcc a b, Z b - Z v ≤ M) :
    treeDist Z a b ≤ 2 * M := by
  have ne : (Z '' uIcc a b).Nonempty := ⟨_, mem_image_of_mem _ left_mem_uIcc⟩
  have i1 : Z a - M ≤ sInf (Z '' uIcc a b) := le_csInf ne (by rintro _ ⟨v, hv, rfl⟩; linarith [h1 v hv])
  have i2 : Z b - M ≤ sInf (Z '' uIcc a b) := le_csInf ne (by rintro _ ⟨v, hv, rfl⟩; linarith [h2 v hv])
  unfold treeDist
  linarith

theorem ray_quantum (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (y : ℕ → ℂ) (w : ℂ) (n : ℕ) (A : ℝ≥0) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∀ T : ℝ,
      c.η '' Icc (min (-T) (c.through (patchCentre w))) (max T (c.through (patchCentre w))) ⊆
        Metric.ball (patchCentre w) n →
      ∀ ε : ℝ≥0, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Sfc.markTimes c y, ∀ t ∈ Sfc.markTimes c y, |s| ≤ T → |t| ≤ T → |s - t| < δ →
        c.η '' uIcc s t ⊆ Metric.ball w (1 / 10) → qMean γ w n A c s t i ≤ ε := by
  set z := patchCentre w
  -- the coupling with the curve re-centred at `z`
  have hC0 := MoT.Full.coupled_prod hγ
  set P := (coneField γ (4 - γ ^ 2)).prod (curveLaw γ) with hP
  set g : Contour → Contour := fun c => reroot c (c.through z) with hgdef
  set ξ : PlaneField × Contour → Contour := fun x => g x.2 with hξdef
  have hmark := MoT.Pf.S17_N17_2.curveLaw_mark γ hγ z
  have hgm : AEMeasurable g (P.map Prod.snd) := by rw [hC0.curve.2]; exact hmark.1
  have hC : Coupled γ P Prod.fst ξ := by
    refine ⟨hC0.prob, hC0.field, ⟨hgm.comp_aemeasurable hC0.curve.1, ?_⟩, ?_⟩
    · show P.map (g ∘ Prod.snd) = curveLaw γ
      rw [← AEMeasurable.map_map_of_aemeasurable hgm hC0.curve.1, hC0.curve.2]
      exact hmark.2
    · have hi : IndepFun (id ∘ Prod.fst) (g ∘ Prod.snd) P :=
        IndepFun.comp₀ (φ := id) (ψ := g) hC0.indep hC0.field.1 hC0.curve.1 aemeasurable_id hgm
      exact hi
  have := hC.prob
  have := MoT.Pf.S17_N17_3b.curve_prob hγ
  have : IsProbabilityMeasure (coneField γ (4 - γ ^ 2)) :=
    hC0.field.2 ▸ (Measure.isProbabilityMeasure_map_iff hC0.field.1).2 inferInstance
  -- the dense marks of the re-centred curve
  set y' : ℕ → ℂ := fun m => if m % 2 = 0 then y (m / 2) - z else TopologicalSpace.denseSeq ℂ (m / 2) with hy'
  have hy'0 : ∀ k, y' (2 * k) = y k - z := fun k => by
    simp only [hy']
    rw [ite_eq_left (by omega), show 2 * k / 2 = k by omega]
  have hdense : DenseRange y' := by
    refine (TopologicalSpace.denseRange_denseSeq ℂ).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨2 * k + 1, ?_⟩
    simp only [hy']
    rw [ite_eq_right (by omega), show (2 * k + 1) / 2 = k by omega]
  -- the length processes
  obtain ⟨σ, r, hσ, -, H⟩ := MoT.Sfc.thm19_3 γ hγ
  have B := (H P Prod.fst ξ hC).1
  set Z : PlaneField × Contour → ℝ → ℝ × ℝ :=
    fun x => lengthPair γ x.1 (quantumCurve γ x.1 (ξ x)) with hZ
  set X : Side → ℝ≥0 → PlaneField × Contour → ℝ :=
    fun i t x => σ⁻¹ * (coord i (Z x ((t : ℝ) - A)) - coord i (Z x (-A))) with hX
  have hcoord : ∀ i, Measurable (coord i) := fun i => by
    cases i
    · exact measurable_fst
    · exact measurable_snd
  have hsub : ∀ i (p q : ℝ × ℝ), coord i (p - q) = coord i p - coord i q := fun i p q => by cases i <;> rfl
  have hXm : ∀ i t, AEMeasurable (X i t) P := fun i t =>
    (((hcoord i).comp_aemeasurable (B.meas _)).sub ((hcoord i).comp_aemeasurable (B.meas _))).const_mul _
  have hpre : ∀ i, IsPreBrownianReal (X i) P := fun i => by
    refine HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t => ⟨hXm i t, ?_⟩) ?_
    · have hs : -(A : ℝ) ≤ (t : ℝ) - A := by linarith [t.coe_nonneg]
      have hv : ∀ a b : ℝ, σ ^ 2 * (a ^ 2 + 2 * r * a * b + b ^ 2) = 1 →
          (((t : ℝ) - A - -(A : ℝ)) * (σ ^ 2 * (a ^ 2 + 2 * r * a * b + b ^ 2))).toNNReal = t := fun a b e => by
        rw [e, mul_one, show (t : ℝ) - A - -(A : ℝ) = t by ring, Real.toNNReal_coe]
      cases i
      · have := B.law _ _ hs σ⁻¹ 0
        rw [hv _ _ (by field_simp; ring)] at this
        rw [← this]
        congr 1
        funext x
        simp only [hX, coord, Side.select, Prod.fst_sub, Prod.snd_sub, ↓reduceIte]
        ring
      · have := B.law _ _ hs 0 σ⁻¹
        rw [hv _ _ (by field_simp; ring)] at this
        rw [← this]
        congr 1
        funext x
        simp only [hX, coord, Side.select, Prod.fst_sub, Prod.snd_sub, reduceCtorEq, ↓reduceIte]
        ring
    · intro m t ht
      have hu : Monotone fun j => ((t j : ℝ≥0) : ℝ) - A := fun a b hab => by
        have : (t a : ℝ) ≤ t b := by exact_mod_cast ht hab
        show (t a : ℝ) - A ≤ (t b : ℝ) - A
        linarith
      have hi := (B.indep m _ hu).comp (fun _ p => σ⁻¹ * coord i p) (fun _ => (hcoord i).const_mul _)
      have e : (fun (j : Fin m) x => X i (t j.succ) x - X i (t j.castSucc) x) =
          fun j => (fun p => σ⁻¹ * coord i p) ∘ fun x => Z x ((t j.succ : ℝ) - A) - Z x ((t j.castSucc : ℝ) - A) := by
        funext j x
        simp only [hX, Function.comp, hsub]
        ring
      rw [e]
      exact hi
  set W : ℝ≥0 := 2 * A with hW
  set D : Set ℝ≥0 := range (fun m => min (TopologicalSpace.denseSeq ℝ≥0 m) W) with hD
  have hDc : D.Countable := countable_range _
  have hDW : ∀ t ∈ D, t ≤ W := by rintro _ ⟨m, rfl⟩; exact min_le_right _ _
  set K : Side → PlaneField × Contour → ℝ≥0∞ := fun i x => expSup (X i) D 1 x + expSup (X i) D (-1) x with hK
  have hsupm : ∀ i θ, AEMeasurable (expSup (X i) D θ) P := fun i θ => by
    refine AEMeasurable.biSup D hDc fun t _ => ?_
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (Real.measurable_exp.comp_aemeasurable (((hXm i t).const_mul θ).sub_const _))
  have hsupf : ∀ i θ, ∫⁻ x, expSup (X i) D θ x ∂P < ∞ := fun i θ =>
    (QuantumZipper.E6.lintegral_iSup_expMart_le (hpre i) θ W hDc hDW).trans_lt (by finiteness)
  set bd : PlaneField × Contour → ℝ≥0∞ := fun x =>
    ENNReal.ofReal (4 * σ * Real.exp A) * (K .left x + K .right x) with hbd
  have hKm : ∀ i, AEMeasurable (K i) P := fun i => (hsupm i 1).add (hsupm i (-1))
  have hbdm : AEMeasurable bd P := ((hKm .left).add (hKm .right)).const_mul _
  have hKf : ∀ i, ∫⁻ x, K i x ∂P < ∞ := fun i => by
    simp only [hK]
    rw [lintegral_add_left' (hsupm i 1)]
    exact ENNReal.add_lt_top.2 ⟨hsupf i 1, hsupf i (-1)⟩
  have hbdf : ∫⁻ x, bd x ∂P ≠ ∞ := by
    simp only [hbd]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_left' (hKm .left)]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.2 ⟨(hKf .left).ne, (hKf .right).ne⟩)
  -- what holds for almost every pair
  have good : ∀ᵐ x ∂P, ∃ τ : ℝ ≃o ℝ, (∀ u, τ u = clock (planeArea γ x.1) (ξ x) u) ∧
      (∀ i, Continuous fun v => coord i (Z x v)) ∧
      (∀ i, ∀ a b : ℝ, |a| ≤ A → |b| ≤ A →
        ENNReal.ofReal (treeDist (fun v => coord i (Z x v)) a b) ≤ bd x) ∧
      (∀ i k l, qDist γ (shiftField γ z x.1) x.2 (x.2.through (y k)) (x.2.through (y l)) i ≤
        ENNReal.ofReal (treeDist (fun v => coord i (Z x v)) (τ (x.2.through (y l) - x.2.through z))
          (τ (x.2.through (y k) - x.2.through z)))) := by
    have hgood0 : ∀ᵐ x ∂P, (x.2).atArea ∧ (x.2).centered :=
      ae_of_ae_map hC0.curve.1 (by rw [hC0.curve.2]; exact Sfc.curveLaw_good hγ)
    have hgoodξ : ∀ᵐ x ∂P, (ξ x).atArea ∧ (ξ x).centered :=
      ae_of_ae_map hC.curve.1 (by rw [hC.curve.2]; exact Sfc.curveLaw_good hγ)
    have hfrom : ∀ᵐ x ∂P, ∀ (v : ℂ) (i : Side),
        MoT.Pf.S18_WalkMeas.walkFrom (γ ^ 2) i (ξ x, v) = walk (γ ^ 2) (ξ x) ((ξ x).through v) i :=
      ae_of_ae_map hC.curve.1 (by rw [hC.curve.2]; exact MoT.Pf.S18_WalkMeas.walkFrom_eq hγ)
    filter_upwards [MoT.JNH.n20_5 γ hγ P Prod.fst ξ hC y' hdense,
      (MoT.Sfc.lemma18_1 γ hγ P Prod.fst ξ hC y' (fun _ => 0) 0).1,
      MoT.Pf.S17_N17_3.quantum_clock γ hγ P Prod.fst ξ hC,
      MoT.Pf.S18_WalkTime.walk_quantum γ hγ P Prod.fst ξ hC, hgood0, hfrom, B.cont, B.zero, hgoodξ]
      with x h205 h181 hclk hwq h0 hwf hcont hzero h0ξ
    obtain ⟨-, hprop, hsurj, -, -, τ, hτ, -, hξ⟩ := hclk
    change ξ x = retime (quantumCurve γ x.1 (ξ x)) τ at hξ
    set η := quantumCurve γ x.1 (ξ x) with hη
    set S := markTimes η y' ∪ range (fun _ : ℕ => (0 : ℝ)) ∪ range (fun j : Fin 0 => Fin.elim0 j) with hS
    have G : GoodWalks γ x.1 η S := by
      have hae : ∀ᵐ _ : Fin 0 → ℝ, GoodWalks γ x.1 η S := by
        filter_upwards [h181] with s hs
        have e : s = fun j : Fin 0 => (Fin.elim0 j : ℝ) := Subsingleton.elim _ _
        rw [e] at hs
        exact hs
      have hne : (volume : Measure (Fin 0 → ℝ)) ≠ 0 := by
        intro e
        have h1 : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
          rw [volume_pi, Measure.pi_of_empty (x := fun j : Fin 0 => (Fin.elim0 j : ℝ))]
          simp
        rw [e] at h1
        simp at h1
      have := ae_neBot.2 hne
      exact hae.exists.choose_spec
    have hsur2 : Function.Surjective (x.2).η := h0.1.2.1
    have hξu : ∀ u, (ξ x).η u = η.η (τ u) := fun u => by rw [hξ]; rfl
    have hsur1 : Function.Surjective (ξ x).η := fun v => by
      obtain ⟨a, ha⟩ := hsurj v
      exact ⟨τ.symm a, by rw [hξu, τ.apply_symm_apply]; exact ha⟩
    have hmem : ∀ m, η.through (y' m) ∈ S := fun m => Or.inl (Or.inl ⟨m, rfl⟩)
    have hηv : ∀ v, η.η (η.through v) = v := fun v => MoT.Pf.S21_O3.through_spec hprop hsurj v
    refine ⟨τ, hτ, ?_, ?_, ?_⟩
    · intro i
      cases i
      · exact continuous_fst.comp hcont
      · exact continuous_snd.comp hcont
    · intro i a b ha hb
      by_cases hK0 : K i x = ∞
      · have : K .left x + K .right x = ∞ := by
          cases i
          · rw [hK0, top_add]
          · rw [hK0, add_top]
        have e : bd x = ∞ := by
          simp only [hbd]
          rw [this, ENNReal.mul_top]
          exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
        rw [e]
        exact le_top
      have hci : Continuous fun v => coord i (Z x v) := by
        cases i
        · exact continuous_fst.comp hcont
        · exact continuous_snd.comp hcont
      have hXc : Continuous fun t : ℝ≥0 => X i t x := by
        simp only [hX]
        exact ((hci.comp (NNReal.continuous_coe.sub continuous_const)).sub continuous_const).const_mul _
      set M := Real.exp A * (K i x).toReal with hM
      have hXM : ∀ u ≤ W, |X i u x| ≤ M := fun u hu => by
        have h1 := abs_le_expSup (X := X i) hXc W A (by rw [hW]; push_cast; linarith) u hu
        have h2 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK0) h1
        rwa [ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le] at h2
      have hZX : ∀ v : ℝ, |v| ≤ A → coord i (Z x v) = σ * X i (v + A).toNNReal x + coord i (Z x (-A)) ∧
          (v + A).toNNReal ≤ W := fun v hv => by
        have h1 : (((v + A).toNNReal : ℝ≥0) : ℝ) = v + A := Real.coe_toNNReal _ (by linarith [(abs_le.1 hv).1])
        refine ⟨?_, ?_⟩
        · simp only [hX, h1, add_sub_cancel_right]
          rw [mul_inv_cancel_left₀ hσ.ne', sub_add_cancel]
        · rw [← NNReal.coe_le_coe, h1, hW]
          push_cast
          linarith [(abs_le.1 hv).2]
      have hosc : ∀ p q : ℝ, |p| ≤ A → |q| ≤ A → coord i (Z x p) - coord i (Z x q) ≤ 2 * σ * M := fun p q hp hq => by
        have e1 := abs_le.1 (hXM _ (hZX p hp).2)
        have e2 := abs_le.1 (hXM _ (hZX q hq).2)
        rw [(hZX p hp).1, (hZX q hq).1]
        nlinarith [e1.2, e2.1]
      have hI : ∀ v ∈ uIcc a b, |v| ≤ A := fun v hv =>
        abs_le.2 (uIcc_subset_Icc (abs_le.1 ha) (abs_le.1 hb) hv)
      have h1 := treeDist_le_of_osc (Z := fun v => coord i (Z x v)) (a := a) (b := b) (M := 2 * σ * M)
        (fun v hv => hosc a v ha (hI v hv)) (fun v hv => hosc b v hb (hI v hv))
      refine (ENNReal.ofReal_le_ofReal h1).trans ?_
      have e : 2 * (2 * σ * M) = 4 * σ * Real.exp A * (K i x).toReal := by rw [hM]; ring
      rw [e, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK0]
      simp only [hbd]
      refine mul_le_mul_right ?_ _
      cases i
      · exact le_self_add
      · exact le_add_self
    · intro i k l
      set c := x.2 with hc
      set τ0 := c.through z with hτ0
      have hcz : c.η τ0 = z := MoT.Pf.S21_O3.through_spec h0.1.1 hsur2 z
      have key : ∀ j, η.through (y' (2 * j)) = τ (c.through (y j) - τ0) ∧
          walk (γ ^ 2) c (c.through (y j)) i = (walk (γ ^ 2) η (η.through (y' (2 * j))) i).map
            ((Homeomorph.addRight z).onePointCongr) := fun j => by
        set σj := η.through (y' (2 * j)) with hσj
        set u := (ξ x).through (y j - z) with hu
        have hjm : σj ∈ S := hmem _
        have h1 : η.η σj = y j - z := by rw [hσj, hηv, hy'0]
        have h2 : (ξ x).η u = y j - z := MoT.Pf.S21_O3.through_spec h0ξ.1.1 hsur1 _
        have huniq : ∀ v, (ξ x).η v = y j - z → τ v = σj := fun v hv => by
          have h3 : τ v ∈ η.η ⁻¹' {η.η σj} := by
            show η.η (τ v) = η.η σj
            rw [h1, ← hξu, hv]
          rw [G.single _ hjm] at h3
          exact h3
        have h4 : c.η (c.through (y j)) = y j := MoT.Pf.S21_O3.through_spec h0.1.1 hsur2 _
        have h5 : (ξ x).η (c.through (y j) - τ0) = y j - z := by
          show c.η (τ0 + (c.through (y j) - τ0)) - c.η τ0 = y j - z
          rw [add_sub_cancel, h4, hcz]
        have h6 : c.through (y j) - τ0 = u := τ.injective ((huniq _ h5).trans (huniq _ h2).symm)
        refine ⟨by rw [h6]; exact (huniq _ h2).symm, ?_⟩
        have w1 : walk (γ ^ 2) η σj i = walk (γ ^ 2) (ξ x) u i := by
          rw [hwq σj (G.single _ hjm) i, hwf, h1]
        have eaf : (MoT.S19BRB.af 1 z : Sph → Sph) = ((Homeomorph.addRight z).onePointCongr : Sph → Sph) := by
          funext p
          induction p using OnePoint.rec with
          | infty => rfl
          | coe v =>
            show pt (1 * v + z) = pt (v + z)
            rw [one_mul]
        have w2 := MoT.S19BRB.walk_reroot (γ ^ 2) c τ0 u i
        rw [hcz, show τ0 + u = c.through (y j) by rw [← h6, add_sub_cancel]] at w2
        rw [w2, w1, eaf]
      have h1 := qDist_le_treeDist G i (fun v => coord i (Z x v)) z c (c.through (y k)) (c.through (y l))
        (hmem (2 * k)) (hmem (2 * l))
        (fun hne => (h205 i).2.2.1 _ ⟨2 * l, rfl⟩ _ ⟨2 * k, rfl⟩ hne) (key k).2 (key l).2
      rwa [(key k).1, (key l).1] at h1
  have good' : ∀ᵐ c ∂curveLaw γ, ∀ᵐ h ∂coneField γ (4 - γ ^ 2), (fun x : PlaneField × Contour => ∃ τ : ℝ ≃o ℝ,
      (∀ u, τ u = clock (planeArea γ x.1) (ξ x) u) ∧
      (∀ i, Continuous fun v => coord i (Z x v)) ∧
      (∀ i, ∀ a b : ℝ, |a| ≤ A → |b| ≤ A →
        ENNReal.ofReal (treeDist (fun v => coord i (Z x v)) a b) ≤ bd x) ∧
      (∀ i k l, qDist γ (shiftField γ z x.1) x.2 (x.2.through (y k)) (x.2.through (y l)) i ≤
        ENNReal.ofReal (treeDist (fun v => coord i (Z x v)) (τ (x.2.through (y l) - x.2.through z))
          (τ (x.2.through (y k) - x.2.through z))))) (h, c) :=
    Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := curveLaw γ)
      (ν := coneField γ (4 - γ ^ 2))).quasiMeasurePreserving.ae good) |>.mono fun c hc => hc
  have hbdc : ∀ᵐ c ∂curveLaw γ, ∫⁻ h, bd (h, c) ∂coneField γ (4 - γ ^ 2) ≠ ∞ := by
    have h1 : ∫⁻ c, ∫⁻ h, bd (h, c) ∂coneField γ (4 - γ ^ 2) ∂curveLaw γ ≠ ∞ := by
      rw [← lintegral_prod_symm bd hbdm]
      exact hbdf
    exact (ae_lt_top' hbdm.lintegral_prod_left' h1).mono fun c hc => hc.ne
  have hgc : ∀ᵐ c ∂curveLaw γ, c.atArea ∧ c.centered := Sfc.curveLaw_good hγ
  filter_upwards [good', hbdc, hgc] with c hc hfin hcg
  intro i T hwin ε hε
  by_contra hbad
  push Not at hbad
  have hsur : Function.Surjective c.η := hcg.1.2.1
  have hηc : ∀ v, c.η (c.through v) = v := fun v => MoT.Pf.S21_O3.through_spec hcg.1.1 hsur v
  have hch : ∀ m : ℕ, ∃ k l : ℕ, |c.through (y k)| ≤ T ∧ |c.through (y l)| ≤ T ∧
      |c.through (y k) - c.through (y l)| < 1 / ((m : ℝ) + 1) ∧
      (ε : ℝ≥0∞) < qMean γ w n A c (c.through (y k)) (c.through (y l)) i := fun m => by
    obtain ⟨s, ⟨k, rfl⟩, t, ⟨l, rfl⟩, h1, h2, h3, -, h4⟩ := hbad (1 / ((m : ℝ) + 1)) (by positivity)
    exact ⟨k, l, h1, h2, h3, h4⟩
  choose k l hk hl hkl hbig using hch
  set E : Set PlaneField := {h | planeArea γ h (Metric.ball 0 n) ≤ A} with hE
  have hEm : MeasurableSet E :=
    measurableSet_le ((Measure.measurable_coe measurableSet_ball).comp (MoT.Pf.S17_N7.measurable_planeArea hγ))
      measurable_const
  set μ := (coneField γ (4 - γ ^ 2)).restrict E with hμ
  have hlow : ∀ m, ∃ f : PlaneField → ℝ≥0∞, Measurable f ∧
      (f ≤ fun h => qDist γ (shiftField γ z h) c (c.through (y (k m))) (c.through (y (l m))) i) ∧
      qMean γ w n A c (c.through (y (k m))) (c.through (y (l m))) i = ∫⁻ h, f h ∂μ := fun m =>
    exists_measurable_le_lintegral_eq μ _
  choose f hfm hfle hfi using hlow
  set τ0 := c.through z with hτ0
  have window : ∀ h ∈ E, ∀ τ : ℝ ≃o ℝ, (∀ u, τ u = clock (planeArea γ h) (ξ (h, c)) u) →
      ∀ j, |c.through (y j)| ≤ T → |τ (c.through (y j) - τ0)| ≤ A := by
    intro h hhE τ hτ j hj
    set u := c.through (y j) - τ0 with hu
    have hball : ∀ v ∈ uIcc 0 u, (ξ (h, c)).η v ∈ Metric.ball (0 : ℂ) n := fun v hv => by
      have hmem : τ0 + v ∈ Icc (min (-T) τ0) (max T τ0) := by
        have hj' := abs_le.1 hj
        rcases mem_uIcc.1 hv with ⟨a, b⟩ | ⟨a, b⟩
        · exact ⟨(min_le_right _ _).trans (by linarith), le_trans (by linarith) (le_max_left T τ0)⟩
        · exact ⟨(min_le_left (-T) τ0).trans (by linarith), le_trans (by linarith) (le_max_right _ _)⟩
      have h1 := hwin ⟨_, hmem, rfl⟩
      have h2 : (ξ (h, c)).η v = c.η (τ0 + v) - z := by
        show c.η (c.through z + v) - c.η (c.through z) = c.η (τ0 + v) - z
        rw [hηc]
      rw [h2, mem_ball_zero_iff, ← dist_eq_norm]
      exact h1
    have harea : ∀ a b : ℝ, Icc a b ⊆ uIcc 0 u → (planeArea γ h ((ξ (h, c)).interval a b)).toReal ≤ A := by
      intro a b hab
      have h1 : planeArea γ h ((ξ (h, c)).interval a b) ≤ A := by
        refine (measure_mono ?_).trans hhE
        rintro _ ⟨v, hv, rfl⟩
        exact hball v (hab hv)
      have := ENNReal.toReal_mono ENNReal.coe_ne_top h1
      simpa using this
    rw [hτ]
    unfold clock
    split_ifs with h0
    · rw [abs_of_nonneg ENNReal.toReal_nonneg]
      exact harea 0 u (by rw [uIcc_of_le h0])
    · rw [abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
      exact harea u 0 (by rw [uIcc_of_ge (not_le.1 h0).le])
  have hlim : ∀ᵐ h ∂μ, Tendsto (fun m => f m h) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hEm] with h hh hhE
    obtain ⟨τ, hτ, hcont, -, hq⟩ := hh
    have hwindow := window h hhE τ hτ
    have hZu : UniformContinuousOn (fun v => coord i (Z (h, c) v)) (Icc (-(A : ℝ)) A) :=
      isCompact_Icc.uniformContinuousOn_of_continuous (hcont i).continuousOn
    have hτu : UniformContinuousOn τ (Icc (-T - τ0) (T - τ0)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous τ.continuous.continuousOn
    have htree : Tendsto (fun m => treeDist (fun v => coord i (Z (h, c) v)) (τ (c.through (y (l m)) - τ0))
        (τ (c.through (y (k m)) - τ0))) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro e he
      obtain ⟨d1, hd1, H1⟩ := Metric.uniformContinuousOn_iff.1 hZu (e / 3) (by positivity)
      obtain ⟨d2, hd2, H2⟩ := Metric.uniformContinuousOn_iff.1 hτu d1 hd1
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hd2
      refine ⟨N, fun m hm => ?_⟩
      have hmem : ∀ j, |c.through (y j)| ≤ T → c.through (y j) - τ0 ∈ Icc (-T - τ0) (T - τ0) := fun j hj =>
        ⟨by linarith [(abs_le.1 hj).1], by linarith [(abs_le.1 hj).2]⟩
      set a := τ (c.through (y (l m)) - τ0) with ha
      set b := τ (c.through (y (k m)) - τ0) with hb
      have hab : dist a b < d1 := by
        refine H2 _ (hmem _ (hl m)) _ (hmem _ (hk m)) ?_
        rw [Real.dist_eq, show c.through (y (l m)) - τ0 - (c.through (y (k m)) - τ0) =
          -(c.through (y (k m)) - c.through (y (l m))) by ring, abs_neg]
        refine (hkl m).trans (lt_of_le_of_lt ?_ hN)
        exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
      have haA : a ∈ Icc (-(A : ℝ)) A := abs_le.1 (hwindow _ (hl m))
      have hbA : b ∈ Icc (-(A : ℝ)) A := abs_le.1 (hwindow _ (hk m))
      have hosc : ∀ p ∈ uIcc a b, ∀ q ∈ uIcc a b, coord i (Z (h, c) p) - coord i (Z (h, c) q) ≤ e / 3 := by
        intro p hp q hq'
        have hsubI : uIcc a b ⊆ Icc (-(A : ℝ)) A := uIcc_subset_Icc haA hbA
        have hpq : dist p q < d1 := by
          refine lt_of_le_of_lt ?_ hab
          exact Real.dist_le_of_mem_uIcc hp hq'
        have h1 := H1 p (hsubI hp) q (hsubI hq') hpq
        rw [Real.dist_eq] at h1
        exact (le_abs_self _).trans h1.le
      have h1 := treeDist_le_of_osc (Z := fun v => coord i (Z (h, c) v)) (a := a) (b := b) (M := e / 3)
        (fun v hv => hosc a left_mem_uIcc v hv) (fun v hv => hosc b right_mem_uIcc v hv)
      have h2 : 0 ≤ treeDist (fun v => coord i (Z (h, c) v)) a b := by
        have bdd : BddBelow ((fun v => coord i (Z (h, c) v)) '' uIcc a b) :=
          (isCompact_uIcc.image (hcont i)).bddBelow
        have i1 := csInf_le bdd (mem_image_of_mem _ (left_mem_uIcc (a := a) (b := b)))
        have i2 := csInf_le bdd (mem_image_of_mem _ (right_mem_uIcc (a := a) (b := b)))
        unfold treeDist
        linarith
      rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]
      linarith
    have h0 := ENNReal.tendsto_ofReal htree
    rw [ENNReal.ofReal_zero] at h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) fun m => ?_
    exact (hfle m h).trans (hq i (k m) (l m))
  have hdom : ∀ m, f m ≤ᵐ[μ] fun h => bd (h, c) := by
    intro m
    filter_upwards [ae_restrict_of_ae hc, ae_restrict_mem hEm] with h hh hhE
    obtain ⟨τ, hτ, -, hb, hq⟩ := hh
    have hw := window h hhE τ hτ
    exact (hfle m h).trans ((hq i (k m) (l m)).trans (hb i _ _ (hw _ (hl m)) (hw _ (hk m))))
  have hDCT := tendsto_lintegral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ => 0) (fun h => bd (h, c)) hfm hdom
    (ne_top_of_le_ne_top hfin (setLIntegral_le_lintegral _ _)) hlim
  rw [lintegral_zero] at hDCT
  have := (hDCT.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ε by exact_mod_cast hε))).exists
  obtain ⟨m, hm⟩ := this
  rw [← hfi m] at hm
  exact lt_irrefl _ (hm.trans (hbig m))

end MoT.N23.Piece
