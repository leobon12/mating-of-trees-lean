import MoT.S27CBD
import MoT.S26TR13
import MoT.S27CBB

/-!
# 27.C2: the curve in one gap fills one closed component

For the label `v` of a gap: `q v` its timed disk, `T v` the affine map from
the chosen embedding of the rooted disk to the centred one, `emb v` the closed chart of the component, and `α v u = (T v)⁻¹ (q v (u - T_{v-}))`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S27CB

open MoT.For MoT.Sfc MoT.Lev MoT.Sk25 MoT.Sk26 MoT.Sec25Comp
open MoT.Sec27G1 (Linked recPath)

variable {γ : ℝ}

/-! ## Scalar facts -/

/-- The jump of the path in the clock is the increment over the gap. -/
theorem jump_eq {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {ℓ : ℝ≥0 → ℝ≥0} (h : IsClock (ancFree z) ℓ) (s : Side) (v : ℝ≥0) :
    Lev.jump (recPath (Sk27.sidePath z) ℓ s) v = coord s (z (invR ℓ v)) - coord s (z (invL ℓ v)) := by
  have hc : Continuous (Sk27.sidePath z s) := by
    cases s
    · exact continuous_fst.comp hz
    · exact continuous_snd.comp hz
  have e : Function.leftLim (recPath (Sk27.sidePath z) ℓ s) v = Sk27.sidePath z s (invL ℓ v) := by
    rcases eq_zero_or_pos v with rfl | hv
    · rw [Pf.S27_F5.leftLim_zero, Pf.S27_G1.invL_zero h]
      simp only [recPath, Pf.S27_G1.invR_zero h Pf.S02_C4.zero_mem_ancFree]
    · have : (𝓝[<] v).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hv⟩
      exact leftLim_eq_of_tendsto ((hc.tendsto _).comp (Pf.S27_G1.tendsto_invR_left h hv))
  unfold Lev.jump; rw [e]; rfl

theorem gapExc_apply {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (a b u : ℝ≥0) : (gapExc z a b).1 u = z (a + min u (b - a)) - z a := by
  have hc : Continuous (piece z a b) := by unfold piece; fun_prop
  show toC (piece z a b) u = _
  rw [toC, dite_eq_left hc]; rfl

theorem coord_sub (j : Side) (x y : ℝ × ℝ) : coord j (x - y) = coord j x - coord j y := by cases j <;> rfl

/-! ## One sample -/

/-- What is used of one sample. -/
structure Inputs (γ : ℝ) (h : PlaneField) (η : Contour) (z : ℝ≥0 → ℝ × ℝ) : Prop where
  path : z = futPath γ h η
  zcont : Continuous z
  cont : Continuous η.η
  area : MeasureTime (planeArea γ h) η
  chart : ∀ D p F o e β, BeadPath γ h η 0 D p F o e β → ∀ V ∈ (inChord p).faces, (∃ φ, Extended φ half V) ∧ fillStart β V < fillEnd β V ∧
    β '' Icc (fillStart β V) (fillEnd β V) = closure V ∧ ∀ y ∈ frontier (F '' V), ∃ u, fillEnd β V ≤ u ∧ pt (η.η (0 + u)) = y
  disk : ∀ a b : ℝ≥0, IsGap (ancFree z) a b → ∃ q, IsTimedDisk γ h η a b q ∧ q.2 (b - a) = pole
  link : ∀ a b : ℝ≥0, IsGap (ancFree z) a b → ∀ q, IsTimedDisk γ h η a b q → ∀ (i : Side) (s t : ℝ≥0), a < s → s ≤ t → t < b →
    coord i (z s) = coord i (z t) → (∀ w ∈ Icc s t, coord i (z s) ≤ coord i (z w)) → q.2 (s - a) = q.2 (t - a)
  stop : ∀ (j : Side) (a b : ℝ≥0), IsJumpGap z j a b → ∀ q, IsTimedDisk γ h η a b q → ∀ u v, Sk26t.IsStop (gapExc z a b) j u v →
    q.2 u = sidePt γ q.1 j (coord j (z b) - coord j (z a)) v
  nice : ∀ a b : ℝ≥0, IsGap (ancFree z) a b → ∀ q, IsTimedDisk γ h η a b q → S33P1.Nice γ q.1

/-- **27.C2 for one sample.** -/
theorem disks (hγ : γ ∈ Ioo 0 2) {h : PlaneField} {η : Contour} {z : ℝ≥0 → ℝ × ℝ} (X : Inputs γ h η z) {r : RawChain (Dec hWin 1)}
    {b : ℝ≥0 → Pos} (hb : Sk27.Lift γ h η r b) {D : ℕ → Region} {F : ℕ → SphereMap} {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph}
    (L : ListRead γ h η r b D F o e β) {ℓ : ℝ≥0 → ℝ≥0} (hℓ : IsClock (ancFree z) ℓ) :
    ∃ α idx emb, Sk27.Disks γ (Sk27.halfChain r) (Sk27.halfForest γ h η ℓ) z ℓ b α idx emb := by
  have h0 : (0 : ℝ≥0) ∈ ancFree z := Pf.S02_C4.zero_mem_ancFree
  have hgap : ∀ v ∈ gapLabels ℓ, IsGap (ancFree z) (invL ℓ v) (invR ℓ v) := fun v hv => by
    have e := Pf.S27_G1.clock_invR hℓ v
    exact (Pf.S02_Gap.isGap_iff hℓ h0 _ _).2 ⟨by rw [e]; exact hv, by rw [e], by rw [e]⟩
  -- the choice for each label
  have key : ∀ v, ∃ (q : TDisk) (i : ℕ) (V : Region) (T : Sph ≃ₜ Sph) (emb : SphereMap), v ∈ gapLabels ℓ →
      IsTimedDisk γ h η (invL ℓ v) (invR ℓ v) q ∧ q.2 (invR ℓ v - invL ℓ v) = pole ∧ ∃ l p, r i = some (l, p) ∧ V ∈ (inChord p).faces ∧
        (invL ℓ v : ℝ) = fillStart (β i) V ∧ (invR ℓ v : ℝ) = fillEnd (β i) V ∧ (o i : ℝ) ≤ invL ℓ v ∧ (invR ℓ v : ℝ) ≤ e i ∧
        GapChart γ p (β i) V (invL ℓ v) (invR ℓ v) q T emb := by
    intro v
    by_cases hv : v ∈ gapLabels ℓ
    · obtain ⟨q, hq, hq0⟩ := X.disk _ _ (hgap v hv)
      obtain ⟨i, l, p, hi, V, hV, e1, e2⟩ := L.comp _ _ (X.path ▸ hgap v hv)
      obtain ⟨H, -⟩ := L.bead i l p hi
      obtain ⟨⟨φ, hφ⟩, hlt, himg, hout⟩ := X.chart _ _ _ _ _ _ H V hV
      obtain ⟨g1, g2⟩ := S25FL10.fill_inside H hV hlt
      have hs : V ⊆ half := fun x hx => (N49_3Fin.face_sub hV hx).1
      rw [← e1, ← e2] at himg hlt
      rw [← e2] at hout
      rw [← e1] at g1
      rw [← e2] at g2
      have hin := inside_eq X.area X.cont H (N49_3Fin.face_open hV) hs hlt g1 g2 himg hout
      rw [zero_add, zero_add] at hin
      obtain ⟨T, emb, hG⟩ := one_gap H hV hφ g1 g2 hin hq
      exact ⟨q, i, V, T, emb, fun _ => ⟨hq, hq0, l, p, hi, hV, e1, e2, g1, g2, hG⟩⟩
    · exact ⟨default, 0, ∅, Homeomorph.refl _, id, fun h => absurd h hv⟩
  choose q idx V T emb K using key
  have hdisk : ∀ v ∈ gapLabels ℓ, Sk27.gapDisk γ h η ℓ v = q v := fun v hv =>
    S26DU.n26_D2 γ h η _ _ _ _ (Classical.epsilon_spec (p := IsTimedDisk γ h η (invL ℓ v) (invR ℓ v)) ⟨q v, (K v hv).1⟩) (K v hv).1
  have hjl : ∀ s v, v ∈ jumps (Sk27.halfForest γ h η ℓ s).path → v ∈ gapLabels ℓ ∧ IsJumpGap z s (invL ℓ v) (invR ℓ v) ∧
      Lev.jump (Sk27.halfForest γ h η ℓ s).path v = coord s (z (invR ℓ v)) - coord s (z (invL ℓ v)) := fun s v hv => by
    have e : Lev.jump (Sk27.halfForest γ h η ℓ s).path v = coord s (z (invR ℓ v)) - coord s (z (invL ℓ v)) := by
      show Lev.jump (recPath (Sk27.sidePath (futPath γ h η)) ℓ s) v = _
      rw [← X.path]; exact jump_eq X.zcont hℓ s v
    have h1 : 0 < Lev.jump (Sk27.halfForest γ h η ℓ s).path v := hv
    rw [e, sub_pos] at h1
    have h2 : v ∈ gapLabels ℓ := (Pf.S27_G1.invL_le_invR hℓ v).lt_of_ne fun h => by rw [h] at h1; exact lt_irrefl _ h1
    exact ⟨h2, ⟨hgap v h2, h1⟩, e⟩
  have hrep : ∀ s v, v ∈ jumps (Sk27.halfForest γ h η ℓ s).path → (Sk27.halfForest γ h η ℓ s).disk v = (q v).disk γ := fun s v hv => by
    have h1 : (Sk27.halfForest γ h η ℓ s).disk v = (Sk27.gapDisk γ h η ℓ v).disk γ := ite_eq_left hv
    rw [h1, hdisk v (hjl s v hv).1]
  have hlab : ∀ i l p, r i = some (l, p) → lab (forget r) i = l ∧ (forget r i).isSome := fun i l p hi => by
    simp [lab, forget, RawChain.map, hi]
  refine ⟨fun v u => (T v).symm ((q v).2 (u - invL ℓ v)), idx, emb, ⟨fun v hv => ?_, fun v hv u hu => ?_, fun v hv => ?_, fun v hv => ?_,
    fun v hv => ?_, fun v hv j s hs t ht hst => ?_, fun s v hv u hu hmin => ?_, fun i l h' c hi U hU => ?_⟩⟩
  -- the face
  · obtain ⟨-, -, l, p, hi, hV, -, -, -, -, G⟩ := K v hv
    refine ⟨l, p.1, _, halfChain_eq hi, ?_, G.ext, fun s hs => ?_⟩
    · rw [G.img]; exact (isComp_out _ _).2 hV
    · rw [hrep s v hs]; exact G.field
  -- the place in the chain
  · obtain ⟨-, -, l, p, hi, hV, -, -, g1, g2, G⟩ := K v hv
    rw [forget_half]
    refine Prod.ext (hb.base u).1 (Prod.ext (funext fun j => ?_) (hb.base u).2)
    show (b u).2.1 j = if j = idx v then _ else if (forget r j).isSome ∧ lab (forget r) j < lab (forget r) (idx v) then pole else pt 0
    by_cases hj : j = idx v
    · subst hj
      rw [ite_eq_left rfl, (L.bead _ l p hi).2 u]
      exact G.curve u hu
    · rw [ite_eq_right hj]
      rcases hr : r j with _ | ⟨l', p'⟩
      · rw [hb.none j hr u, ite_eq_right]
        rintro ⟨h1, -⟩
        simp [forget, RawChain.map, hr] at h1
      · obtain ⟨H', e'⟩ := L.bead j l' p' hr
        rw [e' u, (hlab j l' p' hr).1, (hlab _ l p hi).1]
        have hu1 := NNReal.coe_le_coe.2 hu.1
        have hu2 := NNReal.coe_le_coe.2 hu.2
        rcases L.order j l' p' _ l p hr hi hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h2' := NNReal.coe_lt_coe.2 h2
          rw [ite_eq_left ⟨(hlab j l' p' hr).2, h1⟩, H'.after u (by linarith)]
          exact N7_4.stripChart_exchange.1.2.1
        · have h2' := NNReal.coe_lt_coe.2 h2
          rw [ite_eq_right fun h => absurd h.2 (not_lt.2 h1.le), H'.before u (by linarith)]
          exact N7_4.stripChart_exchange.1.2.2
  -- continuous
  · exact ((T v).symm.continuous.comp ((q v).2.continuous.comp (continuous_id.sub continuous_const))).continuousOn
  -- onto
  · obtain ⟨hq, -, l, p, hi, hV, -, -, -, -, G⟩ := K v hv
    have hle : invL ℓ v ≤ invR ℓ v := le_of_lt hv
    have e : (fun u => u - invL ℓ v) '' Icc (invL ℓ v) (invR ℓ v) = {u : ℝ≥0 | (u : ℝ) ≤ invR ℓ v - invL ℓ v} := by
      ext w
      rw [mem_image, mem_ofPred_eq, ← NNReal.coe_sub hle, NNReal.coe_le_coe]
      exact ⟨fun ⟨u, hu, hw⟩ => hw ▸ tsub_le_tsub_right hu.2 _, fun hw =>
        ⟨w + invL ℓ v, ⟨le_add_self, (add_le_add_left hw _).trans_eq (tsub_add_cancel_of_le hle)⟩, add_tsub_cancel_right _ _⟩⟩
    show (fun u => (T v).symm ((q v).2 (u - invL ℓ v))) '' _ = _
    rw [← image_image (fun x => (T v).symm x) (fun u => (q v).2 (u - invL ℓ v)), ← image_image (fun x => (q v).2 x) (fun u => u - invL ℓ v), e]
    rw [show (fun x => (q v).2 x) '' {u : ℝ≥0 | (u : ℝ) ≤ invR ℓ v - invL ℓ v} = closure half from hq.onto]
    conv_lhs => rw [← G.closed]
    rw [image_image]; simp
  -- the root
  · obtain ⟨hq, hq0, l, p, hi, hV, -, -, -, -, G⟩ := K v hv
    refine ⟨?_, ?_⟩
    · show (T v).symm ((q v).2 (invL ℓ v - invL ℓ v)) = pole
      rw [tsub_self, hq.start, G.pole]
    · show (T v).symm ((q v).2 (invR ℓ v - invL ℓ v)) = pole
      rw [hq0, G.pole]
  -- the links
  · have hq := (K v hv).1
    show (T v).symm ((q v).2 (s - invL ℓ v)) = (T v).symm ((q v).2 (t - invL ℓ v))
    rcases le_total s t with h1 | h1
    · obtain ⟨k1, k2⟩ := (Pf.S27_G1.linked_of_le h1).1 hst
      rw [X.link _ _ (hgap v hv) _ hq j s t hs.1 h1 ht.2 k1 k2]
    · obtain ⟨k1, k2⟩ := (Pf.S27_G1.linked_of_le h1).1 (Pf.S27_G1.Linked.symm' hst)
      rw [X.link _ _ (hgap v hv) _ hq j t s ht.1 h1 hs.2 k1 k2]
  -- the circle
  · obtain ⟨hv', hj, hjump⟩ := hjl s v hv
    obtain ⟨hq, -, l, p, hi, hV, -, -, -, -, G⟩ := K v hv'
    have hle : invL ℓ v ≤ invR ℓ v := le_of_lt hv'
    have hst : Sk26t.IsStop (gapExc z (invL ℓ v) (invR ℓ v)) s (u - invL ℓ v) (coord s (z u) - coord s (z (invL ℓ v))) := by
      have hlt : u - invL ℓ v < invR ℓ v - invL ℓ v := tsub_lt_tsub_right_of_le hu.1.le hu.2
      refine ⟨tsub_pos_of_lt hu.1, hlt, ?_, fun w hw => ?_⟩
      · rw [gapExc_apply X.zcont, min_eq_left hlt.le, add_tsub_cancel_of_le hu.1.le, coord_sub]
      · have hw2 : w ≤ invR ℓ v - invL ℓ v := hw.2
        rw [gapExc_apply X.zcont, min_eq_left hw2, coord_sub]
        refine sub_le_sub_right (hmin _ ⟨?_, ?_⟩) _
        · exact tsub_le_iff_left.1 hw.1
        · exact (add_le_add_right hw2 _).trans_eq (add_tsub_cancel_of_le hle)
    have h1 := X.stop s _ _ hj _ hq _ _ hst
    obtain ⟨a₀, b₀, ha, hr, hT⟩ := G.affine
    show (T v).symm ((q v).2 (u - invL ℓ v)) = _
    rw [(T v).symm_apply_eq, h1, hT]
    unfold Forest.onCircle
    rw [ite_eq_left hv, hrep s v hv, hr, hjump, ← bdryPt_aff hγ (X.nice _ _ (hgap v hv') _ hq) b₀ ha]
    rfl
  -- each component once
  · obtain ⟨⟨l₀, p⟩, hr⟩ : ∃ y, r i = some y := by
      rcases hr : r i with _ | y
      · simp [Sk27.halfChain, outwards, chorded, RawChain.map, hr] at hi
      · exact ⟨y, rfl⟩
    rw [halfChain_eq hr] at hi
    obtain ⟨-, hi⟩ := Prod.ext_iff.1 (Option.some.inj hi)
    obtain ⟨-, rfl⟩ := Prod.ext_iff.1 hi
    have hex : ∀ W : Region, exchange '' (exchange '' W) = W := fun W => by
      rw [image_image]; simp only [N3_2.exchange_exchange, image_id']
    have hW : exchange '' U ∈ (inChord p).faces := (isComp_out _ _).1 (by rw [hex]; exact hU)
    obtain ⟨s, t, hst, e1, e2⟩ := L.gap i l₀ p hr _ hW
    rw [← X.path] at hst
    obtain ⟨hv, es, et⟩ := (Pf.S02_Gap.isGap_iff hℓ h0 s t).1 hst
    refine ⟨ℓ t, ⟨hv, ?_⟩, fun v' ⟨hv', hi', hU'⟩ => ?_⟩
    · obtain ⟨-, -, l, p', hi, hV, k1, k2, -, -, G⟩ := K _ hv
      rw [← es] at k1
      rw [← et] at k2
      obtain ⟨k3, k4⟩ := L.uniq _ _ _ _ _ _ _ _ hi hV hr hW (k1.symm.trans e1) (k2.symm.trans e2)
      exact ⟨k3, by rw [G.img, k4, hex]⟩
    · obtain ⟨-, -, l, p', hi, hV, k1, k2, -, -, G⟩ := K _ hv'
      have h3 : V v' = exchange '' U := by rw [← hU', G.img, hex]
      rw [h3, hi', ← e2] at k2
      have h4 : invR ℓ v' = t := NNReal.coe_injective k2
      rw [← h4, Pf.S27_G1.clock_invR hℓ]

/-! ## The theorem -/

/-- **27.C2, the disks in the gaps**. -/
theorem n27_C2 : ∀ {γ : ℝ} (hγ : γ ∈ Ioo (√2) 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ r, IsHalf γ (h x) η 0 .right r → ∀ b, MoT.Sk27.Lift γ (h x) η r b → ∀ ℓ, IsClock (ancFree z) ℓ →
        ∃ α idx emb, MoT.Sk27.Disks γ (MoT.Sk27.halfChain r) (MoT.Sk27.halfForest γ (h x) η ℓ) z ℓ b α idx emb := by
  intro γ hγ Ω _ P h ξ hC
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  have := hC.prob
  obtain ⟨hρ, σ, ℓ₀, hS⟩ := exists_clock hγ hC
  filter_upwards [ae_list hγ P h ξ hC, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, S25FL4.n25_Fl4 hγ P h ξ hC 0, MoT.S26DA.n26_D γ hγ P h ξ hC,
    MoT.S26TR13.n26_Tr13a hγ hS, MoT.S26TR13.n26_Tr13b hγ hS, ae_nice_gap hγ hρ hS, hS.bm.cont, Pf.S17_N17_3.quantum_clock γ hγ' P h ξ hC]
    with x h1 h2 h3 h4 h5 h6 h7 h8 h9
  intro η z r hr b hb ℓ hℓ
  obtain ⟨D, F, o, e, β, L⟩ := h1 r hr b hb
  refine disks hγ' ⟨rfl, h8, h9.2.1.1, h9.1, fun D p F o e β H V hV => ?_, fun s t hst => ?_, fun s t hst q hq => (h5 s t hst q hq).2,
    fun j s t hst q hq => (h6 j s t hst q hq).2, h7⟩ hb L hℓ
  · obtain ⟨-, -, -, -, -, -, g⟩ := h2.2.2 D p F o e β H
    obtain ⟨g1, s, φ, u, g2, -⟩ := g V hV
    obtain ⟨-, k2, -, -, -, -, k7⟩ := h3 D p F o e β H V hV
    exact ⟨⟨φ, g2.chart⟩, g1.lt, k2, k7⟩
  · obtain ⟨q, k1, k2, -⟩ := h4 s t hst
    exact ⟨q, k1, k2⟩

end MoT.S27CB
