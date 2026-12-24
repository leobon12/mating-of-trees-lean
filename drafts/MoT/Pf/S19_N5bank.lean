/- 19.N19.5, the bank length of a block at a general time `a` of the contour (`n19_5_banko`). The statement at time
`0` (`banko_zero`) is applied to the coupling re-rooted at `a` (`exists_moved`); the filled half is carried back to
time `0` with its chains (`isHalf_carry`), which changes the labels increasingly and hence no prefix length; charts,
walks and their lengths are read through `z ↦ α z + η(a)`. The marks which the statement at time `0` needs are the row
`n19_8_marks` of 19.N19.8 (`MoT.Pf.S19_At0.marks`). -/
import MoT.Pf.S19_N5banka
import MoT.Pf.S19_AtTime
import MoT.Pf.S19_At0

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N5bank

open MoT MoT.Sfc MoT.Anc MoT.S19
open MoT.Pf.S19_N19_4 (MarkedCharts)
open MoT.Pf.S19_N19_3 (outRaw theta relabel)
open MoT.Pf.S19_AtTime

/-- The field of a chart is not changed when the field and the chart are moved by the same `z ↦ a z + v`. -/
lemma chg_back (γ : ℝ) {a : ℝ} (ha : 0 < a) (v : ℂ) (g : PlaneField) {f G : SphereMap} {U : Set Sph}
    {H' : Set ℂ} (hU : U ⊆ onSphere (win H')) {x y : Sph} (hG : ChordChart G U x y)
    (hfG : ∀ z, f z = moveMap a v (G z)) :
    MoT.Conf (localCoord G) hWin ⊤ ∧
      MoT.chg γ hWin (localCoord G) (MoT.chg γ ⊤ (fun z => (a : ℂ) * z + v) g)
        = MoT.chg γ hWin (localCoord f) g := by
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, -⟩, -, -⟩ := hG
  have hfin : ∀ z ∈ IGBlueprint.points hWin, G (pt z) = pt (localCoord G z) ∧ pt z ∈ (half : Set Sph) := by
    intro z hz
    have hz' : pt z ∈ (half : Set Sph) := ⟨z, hz, rfl⟩
    obtain ⟨w, -, hw⟩ := hU (hbij.mapsTo hz')
    refine ⟨?_, hz'⟩
    have : localCoord G z = w := by
      show value (G (pt z)) = w
      rw [← hw]
      rfl
    rw [this, hw]
  have hconf : MoT.Conf (localCoord G) hWin ⊤ := by
    refine ⟨fun z hz => ?_, fun z hz w hw he => ?_, fun _ _ => trivial⟩
    · have hne : G (pt z) ≠ pole := by
        rw [(hfin z hz).1]
        exact OnePoint.coe_ne_infty _
      exact (hdiff z (hfin z hz).2 hne).differentiableWithinAt
    · have : G (pt z) = G (pt w) := by rw [(hfin z hz).1, (hfin w hw).1, he]
      exact OnePoint.coe_injective (hbij.injOn (hfin z hz).2 (hfin w hw).2 this)
  refine ⟨hconf, ?_⟩
  have heq : EqOn (localCoord f) ((fun z => (a : ℂ) * z + v) ∘ localCoord G) (IGBlueprint.points hWin) := by
    intro z hz
    show value (f (pt z)) = (a : ℂ) * localCoord G z + v
    rw [hfG, (hfin z hz).1, moveMap_pt ha]
    rfl
  rw [MoT.chg_comp γ (MoT.Pf.S19_N19_3.conf_aff ha v) hconf g]
  unfold MoT.chg
  refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window g heq.symm fun z hz => ?_
  unfold MoT.corr
  rw [(heq.symm.deriv hWin.isOpen) hz]

/-- The inverse of `z ↦ a z + v` is again of this form. -/
lemma symm_pt {a : ℝ} (ha : 0 < a) (v z : ℂ) :
    (moveMap a v).symm (pt z) = pt (((a⁻¹ : ℝ) : ℂ) * z + -(((a⁻¹ : ℝ) : ℂ) * v)) := by
  refine (moveMap a v).toEquiv.symm_apply_eq.2 ?_
  show pt z = moveMap a v (pt (((a⁻¹ : ℝ) : ℂ) * z + -(((a⁻¹ : ℝ) : ℂ) * v)))
  have h : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  rw [moveMap_pt ha, mul_add, mul_neg, ← mul_assoc, ← mul_assoc, Complex.ofReal_inv, mul_inv_cancel₀ h, one_mul,
    one_mul, neg_add_cancel_right]

lemma symm_pole {a : ℝ} (ha : 0 < a) (v : ℂ) : (moveMap a v).symm pole = pole :=
  (moveMap a v).toEquiv.symm_apply_eq.2 (moveMap_pole ha v).symm

lemma symm_image_image (Φ : Sph ≃ₜ Sph) (U : Set Sph) : Φ.symm '' (Φ '' U) = U := by
  simp only [image_image, Homeomorph.symm_apply_apply, image_id']

/-- A block chart of the surface, followed by the inverse of `z ↦ a z + v`, is a block chart of the moved
surface. -/
lemma isBlock_back {γ : ℝ} {a : ℝ} (ha : 0 < a) (v : ℂ) (g : PlaneField) {A A' : Curve} {U : Set Sph}
    {H' : Set ℂ} (hU : (moveMap a v).symm '' U ⊆ onSphere (win H')) {p : MoT.Dec hWin 1}
    (hb : IsBlock γ g A U p)
    (hA : A'.inBlock ((moveMap a v).symm '' U) = (A.inBlock U).map (moveMap a v).symm) :
    IsBlock γ (MoT.chg γ ⊤ (fun z => (a : ℂ) * z + v) g) A' ((moveMap a v).symm '' U) p := by
  obtain ⟨f, x, y, hf, hfield, hstart, hfin, htr, hmap⟩ := hb
  set Φ := moveMap a v with hΦ
  have hG : ChordChart (Φ.symm ∘ f) (Φ.symm '' U) (Φ.symm x) (Φ.symm y) :=
    chordChart_move (symm_pt ha v) (symm_pole ha v) hf
  have hcl : ContinuousOn f (closure (half : Set Sph)) := hf.1.2
  have hfield' : p.1 = MoT.chg γ hWin (localCoord (Φ.symm ∘ f))
      (MoT.chg γ ⊤ (fun z => (a : ℂ) * z + v) g) := by
    rw [hfield]
    exact (chg_back γ ha v g (f := f) hU hG fun z => (Φ.apply_symm_apply (f z)).symm).2.symm
  have hmapΦ : (p.2 0).map (Φ.symm ∘ f) = ((p.2 0).map f).map Φ.symm := by
    have hmem : ∀ u, (p.2 0).rep u ∈ closure (half : Set Sph) := fun u =>
      htr ▸ IGBlueprint.Lib.N17_2Chart.rep_mem_trace (p.2 0) u
    have hK : IsCompact (closure (half : Set Sph)) := isClosed_closure.isCompact
    conv_lhs => rw [← IGBlueprint.Lib.N17_2Chart.ofRaw_rep (p.2 0)]
    conv_rhs => rw [← IGBlueprint.Lib.N17_2Chart.ofRaw_rep (p.2 0)]
    rw [IGBlueprint.Lib.N17_2Chart.map_ofRaw hK hmem (Φ.symm.continuous.comp_continuousOn hcl),
      IGBlueprint.Lib.N17_2Chart.map_ofRaw hK hmem hcl, MoT.Pf.S19_N19_3.map_univ]
    rfl
  refine ⟨Φ.symm ∘ f, Φ.symm x, Φ.symm y, hG, hfield', hstart, hfin, htr, ?_⟩
  rw [hA, ← hmap, hmapΦ]

/-- The prefix length depends on the labels only through their order. -/
lemma prefixLen_relabel (γ : ℝ) {f : ℝ → ℝ} {r : RawChain (Dec hWin 1)}
    (hf : ∀ n n' l p l' p', r n = some (l, p) → r n' = some (l', p') → (l < l' ↔ f l < f l'))
    (σ : Side) {n : ℕ} (hn : (r n).isSome) :
    prefixLen γ (forget (relabel f r)) σ n = prefixLen γ (forget r) σ n := by
  unfold prefixLen
  refine tsum_congr fun j => ?_
  obtain ⟨⟨l, p⟩, hl⟩ := Option.isSome_iff_exists.1 hn
  rcases hj : r j with _ | ⟨l', p'⟩
  · simp [forget, RawChain.map, relabel, hj]
  · have h1 : lab (forget (relabel f r)) j = f l' := by simp [lab, forget, RawChain.map, relabel, hj]
    have h2 : lab (forget (relabel f r)) n = f l := by simp [lab, forget, RawChain.map, relabel, hl]
    have h3 : lab (forget r) j = l' := by simp [lab, forget, RawChain.map, hj]
    have h4 : lab (forget r) n = l := by simp [lab, forget, RawChain.map, hl]
    have h5 : fieldAt (forget (relabel f r)) j = fieldAt (forget r) j := by
      simp [fieldAt, forget, RawChain.map, relabel, hj]
    have h6 : (forget (relabel f r) j).isSome = (forget r j).isSome := by
      simp [forget, RawChain.map, relabel, hj]
    rw [h1, h2, h3, h4, h5, h6]
    exact if_congr (and_congr_right' (hf j n l' p' l p hj hl).symm) rfl rfl

lemma preimage_Icc_zero (e : ℝ ≃o ℝ) (h0 : e 0 = 0) (t : ℝ) : e ⁻¹' Icc 0 (e t) = Icc 0 t := by
  ext y
  have h : 0 ≤ e y ↔ 0 ≤ y := by
    conv_lhs => rw [← h0]
    exact e.le_iff_le
  simp only [mem_preimage, mem_Icc, h, e.le_iff_le]

lemma ae_sign (e : Side) {p : ℝ → Prop} (h : ∀ᵐ s : ℝ, p s) : ∀ᵐ s : ℝ, p (e.sign * s) := by
  have hs : e.sign = 1 ∨ e.sign = -1 := by
    cases e <;> simp [Side.sign]
  rcases hs with hs | hs
  · simpa [hs] using h
  · simpa [hs] using (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae h

/-- **19.N19.5, the bank length of a block**, from the marks of the block charts (19.N19.8). -/
theorem n19_5_banko_of (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hM : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour),
      Coupled γ P h ξ → MarkedCharts γ P h ξ) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
          IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
          ∀ (f : SphereMap) (b : Curve), BlockChart (outward η a e) V f b → ∀ i : Side,
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (a + e.sign * s)) →
              let B := walk (γ ^ 2) η (a + e.sign * s) i
              let B₀ := walk (γ ^ 2) η a i
              let m := B.merger B₀
              let σ := chartSide e i
              let own := bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 (axisEnd b u σ))
              B ≠ B₀ ∧ prefixLen γ (forget r) σ n ≠ ⊤ ∧ own ≠ ⊤ ∧
                wallLen γ (h x) B₀ (Icc 0 m.2) = prefixLen γ (forget r) σ n + own := by
  intro Ω _ P h ξ hC a e
  obtain ⟨h', ξ', α, hC', -, M⟩ := exists_moved hγ hC a
  have h0 := banko_zero γ hγ P h' ξ' hC' (hM P h' ξ' hC') e
  filter_upwards [h0, M, MoT.Pf.S17_N17_3.ae_coupled hγ hC, MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC,
    walk_fixed hγ hC hC' M 0, walk_ae hγ hC hC' M, wallLen_fixed hγ hC hC' M 0, wallLen_ae hγ hC hC' M]
    with x h0 M hco hqc W0 Wae L0 Lae
  intro η r hr n l p V hrn hV hl f b hfb i
  have hηdef : quantumCurve γ (h x) (ξ x) = η := rfl
  rw [hηdef] at M hqc W0 Wae L0 Lae
  obtain ⟨-, hprop, hsurj, -, -, τ, -, -, hξ⟩ := hqc
  have hF : MoT.ContourFacts η := by
    have e1 : retime (ξ x) τ.symm = η := by
      rw [hξ]
      refine congrArg Contour.mk (funext fun s => ?_)
      simp [retime]; rfl
    exact e1 ▸ MoT.Pf.S17_N17_3a.facts_time hco.2.2.2.1 τ
  generalize quantumCurve γ (h' x) (ξ' x) = c at h0 M W0 Wae L0 Lae
  have hcprop : c.proper := M.proper hprop
  set Φ := moveMap (α x) (η.η a) with hΦ
  have hα := M.pos
  have hout : MoT.Sfc.outward η a e = (MoT.Sfc.outward c 0 e).map Φ := M.outward hprop e
  have hout' : MoT.Sfc.outward c 0 e = (MoT.Sfc.outward η a e).map Φ.symm := by
    rw [hout, map_symm_map]
  have hW : onSphere (win (MoT.Sfc.halfImage c 0 e))
      = Φ.symm '' onSphere (win (MoT.Sfc.halfImage η a e)) := by
    rw [M.onSphere e, symm_image_image]
  have hp : ∀ u, outRaw c hcprop 0 e u = Φ.symm (outRaw η hprop a e u) := by
    intro u
    have h1 : Curve.ofRaw (outRaw η hprop a e) = (Curve.ofRaw (outRaw c hcprop 0 e)).map Φ := by
      rw [← MoT.Pf.S19_N19_3.outward_eq, ← MoT.Pf.S19_N19_3.outward_eq]
      exact hout
    have h2 : outRaw η hprop a e u = Φ (outRaw c hcprop 0 e u) := by
      obtain ⟨hpr, hcur⟩ : c.proper ∧ c = dilate ((α x : ℂ)⁻¹) (reroot η a) := ⟨hcprop, M.curve⟩
      subst hcur
      rw [hΦ, moveMap_affS hα]
      exact MoT.Pf.S19_N19_3.outRaw_aff hprop hα a e u
    rw [h2, Homeomorph.symm_apply_apply]
  have hvis : ∀ U, IsComp (onSphere (win (MoT.Sfc.halfImage η a e))) U →
      MoT.Pf.S19_N19_3.Visit (outRaw η hprop a e) U :=
    fun U hU => MoT.Pf.S19_N19_3.visit_half hprop hsurj hF a e hU
  have hcomp : ∀ U, IsComp (onSphere (win (MoT.Sfc.halfImage η a e))) U →
      IsComp (onSphere (win (MoT.Sfc.halfImage c 0 e))) (Φ.symm '' U) := by
    intro U hU
    rw [hW]
    exact isComp_move _ hU
  have hsub : ∀ U, IsComp (onSphere (win (MoT.Sfc.halfImage c 0 e))) U →
      U ⊆ onSphere (win (MoT.Sfc.halfImage c 0 e)) := by
    rintro U ⟨z, -, rfl⟩
    exact connectedComponentIn_subset _ _
  -- the half at time `0`
  have hr0 := (MoT.Pf.S19_N19_3.isHalf_carry (γ := γ) (h := h' x) (h' := h x) (c := c) (c' := η) hcprop hprop
    (t := 0) (t' := a) (e := e) (e' := e) (Φ := Φ.symm) hp hW hvis
    (fun U q hU hb hA => by
      rw [M.field_eq]
      exact isBlock_back hα (η.η a) (h x) (H' := MoT.Sfc.halfImage c 0 e) (hsub _ (hcomp U hU)) hb hA) hr).1
  set θ := theta (outRaw c hcprop 0 e) (outRaw η hprop a e) with hθ
  have hr0n : relabel θ r n = some (θ l, p) := by simp [relabel, hrn]
  have hL : 0 < Curve.clock (outRaw c hcprop 0 e) 1 := MoT.Pf.S19_N19_3.clock_outRaw hcprop 0 e
  have hL' : 0 < Curve.clock (outRaw η hprop a e) 1 := MoT.Pf.S19_N19_3.clock_outRaw hprop a e
  have hθfirst : ∀ U, IsComp (onSphere (win (MoT.Sfc.halfImage η a e))) U →
      θ ((MoT.Sfc.outward η a e).firstIn U) = (MoT.Sfc.outward c 0 e).firstIn (Φ.symm '' U) := by
    intro U hU
    rw [MoT.Pf.S19_N19_3.outward_eq hprop a e, MoT.Pf.S19_N19_3.outward_eq hcprop 0 e]
    exact MoT.Pf.S19_N19_3.theta_firstIn hp hL hL' (hvis _ hU)
  have hmono : ∀ n n' l p l' p', r n = some (l, p) → r n' = some (l', p') → (l < l' ↔ θ l < θ l') := by
    intro m m' l₁ q₁ l₂ q₂ hm hm'
    obtain ⟨W, h1, -⟩ := hr
    obtain ⟨hU₁, hl₁, -⟩ := h1 m l₁ q₁ hm
    obtain ⟨hU₂, hl₂, -⟩ := h1 m' l₂ q₂ hm'
    rw [hl₁, hl₂, hθfirst _ hU₁, hθfirst _ hU₂, MoT.Pf.S19_N19_3.outward_eq hprop a e,
      MoT.Pf.S19_N19_3.outward_eq hcprop 0 e]
    exact MoT.Pf.S19_N19_3.firstIn_lt hp hL hL' (hvis _ hU₁) (hvis _ hU₂)
  -- the block chart at time `0`
  have hne : (MoT.Sfc.outward η a e).start ≠ (MoT.Sfc.outward η a e).finish := by
    rw [MoT.Pf.S19_N19_3.outward_eq hprop a e, IGBlueprint.Lib.N4_3Rep.start_ofRaw,
      IGBlueprint.Lib.N4_3Rep.finish_ofRaw]
    have h1 : outRaw η hprop a e 1 = pole := by
      show MoT.Pf.S19_N19_U.outFun η a e 1 = _
      have : ¬ ((1 : unitInterval) : ℝ) < 1 := by norm_num
      exact if_neg this
    have h00 : ((0 : unitInterval) : ℝ) < 1 := by norm_num
    rw [h1, MoT.Pf.S19_N19_3.outRaw_lt hprop a e h00]
    exact OnePoint.coe_ne_infty _
  obtain ⟨eA, hA⟩ := exists_timed hne Φ.symm
  have hfb0 := blockChart_move (symm_pt hα (η.η a)) (symm_pole hα (η.η a)) hA hfb
  rw [← hout'] at hfb0
  have key := h0 (relabel θ r) hr0 n (θ l) p (Φ.symm '' V) hr0n (hcomp V hV)
    (by rw [hl]; exact hθfirst V hV) (Φ.symm ∘ f) b hfb0 i
  -- the walk from the time `a`
  obtain ⟨eB, HB, -, hwall⟩ := L0 i
  rw [add_zero] at hwall
  have hB₀ := W0 i
  rw [add_zero] at hB₀
  have hfield : chg γ hWin (localCoord (Φ.symm ∘ f)) (h' x) = chg γ hWin (localCoord f) (h x) := by
    obtain ⟨⟨_, _, hG⟩, -⟩ := hfb0
    rw [M.field_eq]
    exact (chg_back γ hα (η.η a) (h x) (f := f) (hsub _ (hcomp V hV)) hG
      fun z => (Φ.apply_symm_apply (f z)).symm).2
  filter_upwards [key, ae_sign e Wae, ae_sign e Lae] with s key Ws Ls
  intro hs0 hsV u hu z hz hbu hfz B B₀' m σ own
  have hpt : Φ (pt (c.η (e.sign * s))) = pt (η.η (a + e.sign * s)) := by
    rw [hΦ, moveMap_pt hα, M.point]
  have hpt' : Φ.symm (pt (η.η (a + e.sign * s))) = pt (c.η (e.sign * s)) := by
    rw [← hpt, Homeomorph.symm_apply_apply]
  have key' := key hs0 ⟨_, hsV, hpt'⟩ u hu z hz hbu (by rw [Function.comp_apply, hfz, hpt'])
  obtain ⟨hleast, hBne, hpfin, hofin, hlen⟩ := key'
  obtain ⟨eS, HS, -, -⟩ := Ls i
  have hB : B = (walk (γ ^ 2) c (e.sign * s) i).map Φ := Ws i
  have hB0 : B₀' = (walk (γ ^ 2) c 0 i).map Φ := hB₀
  have hm : m.2 = eB ((walk (γ ^ 2) c (e.sign * s) i).merger (walk (γ ^ 2) c 0 i)).2 := by
    show (B.merger B₀').2 = _
    rw [hB, hB0, merger_move HS HB hleast]
  have hpre : prefixLen γ (forget (relabel θ r)) σ n = prefixLen γ (forget r) σ n :=
    prefixLen_relabel γ hmono σ (by simp [hrn])
  have hown : bankLen γ (chg γ hWin (localCoord (Φ.symm ∘ f)) (h' x)) σ (Ioc 0 (axisEnd b u σ)) = own := by
    exact congrArg (fun g => bankLen γ g σ (Ioc 0 (axisEnd b u σ))) hfield
  refine ⟨fun hBB => ?_, ?_, ?_, ?_⟩
  · rw [hB, hB0] at hBB
    exact hBne (map_cancel Φ hBB)
  · rw [← hpre]
    exact hpfin
  · rw [← hown]
    exact hofin
  · have hw : wallLen γ (h x) B₀' (Icc 0 m.2)
        = wallLen γ (h' x) (walk (γ ^ 2) c 0 i)
          (Icc 0 ((walk (γ ^ 2) c (e.sign * s) i).merger (walk (γ ^ 2) c 0 i)).2) := by
      show wallLen γ (h x) (walk (γ ^ 2) η a i) (Icc 0 m.2) = _
      rw [hwall, hm, Measure.map_apply eB.continuous.measurable measurableSet_Icc]
      congr 1
      exact preimage_Icc_zero eB HB.zero _
    rw [hw, hlen, ← hpre, ← hown]

/-- **19.N19.1 at the time `a`**: the length of the walk from the time `a` up to the merger is the total bank length
of the earlier blocks and the length of the bank of the chart up to the point filled. -/
theorem n19_5_banko (γ : ℝ) (hγ : γ ∈ Ioo 0 2) :
    ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
        ∀ r, IsHalf γ (h x) η a e r → ∀ (n : ℕ) (l : ℝ) (p : Dec hWin 1) (V : Region), r n = some (l, p) →
          IsComp (onSphere (win (halfImage η a e))) V → l = (outward η a e).firstIn V →
          ∀ (f : SphereMap) (b : Curve), BlockChart (outward η a e) V f b → ∀ i : Side,
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (a + e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (a + e.sign * s)) →
              let B := walk (γ ^ 2) η (a + e.sign * s) i
              let B₀ := walk (γ ^ 2) η a i
              let m := B.merger B₀
              let σ := chartSide e i
              let own := bankLen γ (chg γ hWin (localCoord f) (h x)) σ (Ioc 0 (axisEnd b u σ))
              B ≠ B₀ ∧ prefixLen γ (forget r) σ n ≠ ⊤ ∧ own ≠ ⊤ ∧
                wallLen γ (h x) B₀ (Icc 0 m.2) = prefixLen γ (forget r) σ n + own :=
  n19_5_banko_of γ hγ (fun P h ξ hC => MoT.Pf.S19_At0.marks γ hγ P h ξ hC)

end MoT.Pf.S19_N5bank
