import MoT.Pf.S21_H1a
import MoT.Sec21H1
import MoT.Pf.S21_F0

/-!
# 21.H1, part b: the levels argument

Two times on one side of a cut which are related in the tree are approached by the ends of the components of the sets above a
level containing a point of one block; the ends land in that block, at one point.

`ae_below_fixed` is the property of a fixed time which is used: each coordinate goes below its value there immediately.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S21_H1

open MoT MoT.Sfc MoT.Sec21H

/-! ### A fixed time -/

lemma ae_below_fixed {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {σ r : ℝ} (hσ : 0 < σ)
    {Z : ℝ → Ω → ℝ × ℝ} (hZ : BrownianPair σ r Z P) (a : ℝ) :
    ∀ᵐ x ∂P, ∀ i : Side, ∀ t : ℝ, t ≠ a →
      sInf ((fun s => coord i (Z s x)) '' uIcc a t) < coord i (Z a x) := by
  have := hZ.prob
  have key : ∀ i : Side, ∀ᵐ x ∂P, ∀ t : ℝ, t ≠ a →
      sInf ((fun s => coord i (Z s x)) '' uIcc a t) < coord i (Z a x) := by
    intro i
    obtain ⟨L, hL, α, β, hLab, hQ⟩ : ∃ L : ℝ × ℝ →L[ℝ] ℝ, (∀ p, L p = coord i p) ∧ ∃ α β : ℝ,
        (∀ p : ℝ × ℝ, L p = α * p.1 + β * p.2) ∧ σ ^ 2 * (α ^ 2 + 2 * r * α * β + β ^ 2) = σ ^ 2 := by
      cases i
      · exact ⟨ContinuousLinearMap.fst ℝ ℝ ℝ, fun _ => rfl, 1, 0, fun p => by simp, by ring⟩
      · exact ⟨ContinuousLinearMap.snd ℝ ℝ ℝ, fun _ => rfl, 0, 1, fun p => by simp, by ring⟩
    set X : ℝ → Ω → ℝ := fun t x => L (Z (a + t) x) - L (Z a x) with hX
    have hm : ∀ t, AEMeasurable (X t) P := fun t =>
      (L.measurable.comp_aemeasurable (hZ.meas _)).sub (L.measurable.comp_aemeasurable (hZ.meas _))
    have hΔ : ∀ s t x, X t x - X s x = L (Z (a + t) x - Z (a + s) x) := fun s t x => by
      simp only [hX, map_sub]
      ring
    have indep : HasIndepIncrements (fun t x => (X t x, X t x)) P := by
      intro n t ht
      have hta : Monotone fun k => a + t k := fun _ _ h => by
        have := ht h
        linarith
      have h := (hZ.indep n (fun k => a + t k) hta).comp (fun _ p => (L p, L p)) (fun _ => by fun_prop)
      have e : (fun (k : Fin n) x => (X (t k.succ) x, X (t k.succ) x) - (X (t k.castSucc) x, X (t k.castSucc) x)) =
          fun (k : Fin n) => (fun p => (L p, L p)) ∘ fun x => Z (a + t k.succ) x - Z (a + t k.castSucc) x := by
        funext k x
        simp only [Function.comp_apply, Prod.mk_sub_mk, hΔ]
      rw [e]
      exact h
    have law : ∀ s t, s ≤ t → P.map (fun x => X t x - X s x) = gaussianReal 0 ((t - s) * σ ^ 2).toNNReal := by
      intro s t hst
      simp only [hΔ, hLab]
      rw [hZ.law (a + s) (a + t) (by linarith) α β, hQ, add_sub_add_left_eq_sub]
    have cont : ∀ᵐ x ∂P, Continuous fun t => X t x := by
      filter_upwards [hZ.cont] with x h
      exact (L.continuous.comp (h.comp (continuous_const.add continuous_id))).sub continuous_const
    have hW := MoT.Pf.S21_F0.planar_of_increments hm (fun x => by simp [hX]) indep law cont
    have habs : ∀ s t : ℝ, MoT.Lev.bmCov (-s) (-t) = MoT.Lev.bmCov s t := fun s t => by
      rw [MoT.Lev.bmCov, MoT.Lev.bmCov, abs_neg, abs_neg, neg_sub_neg, abs_sub_comm]
    have hf := MoT.Pf.S21_F0.halfLine hW (fun t : ℝ≥0 => (t : ℝ)) NNReal.continuous_coe (fun _ _ => rfl)
    have hb := MoT.Pf.S21_F0.halfLine hW (fun t : ℝ≥0 => -(t : ℝ)) NNReal.continuous_coe.neg (fun s t => habs s t)
    filter_upwards [MoT.Pf.S02_C0.ae_oscillates hσ hf, MoT.Pf.S02_C0.ae_oscillates hσ hb, hZ.cont]
      with x h1 h2 hc t ht
    have hzc : Continuous fun s => coord i (Z s x) := by
      simp only [← hL]
      exact L.continuous.comp hc
    have low : ∀ s ∈ uIcc a t, X (s - a) x < 0 →
        sInf ((fun s => coord i (Z s x)) '' uIcc a t) < coord i (Z a x) := by
      intro s hs h
      refine lt_of_le_of_lt (csInf_le (isCompact_uIcc.image hzc).bddBelow (mem_image_of_mem _ hs)) ?_
      simp only [hX, add_sub_cancel, sub_neg, hL] at h
      exact h
    set ε : ℝ≥0 := Real.toNNReal |t - a| with hε
    have hε0 : 0 < ε := by
      exact Real.toNNReal_pos.2 (abs_pos.2 (sub_ne_zero.2 ht))
    rcases lt_or_gt_of_ne ht with h | h
    · obtain ⟨-, ⟨s, hs, hneg⟩, -⟩ := h2 ε hε0
      have hs' : (s : ℝ) < a - t := by
        have := NNReal.coe_lt_coe.2 hs.2
        rwa [hε, Real.coe_toNNReal _ (abs_nonneg _), abs_of_neg (sub_neg.2 h), neg_sub] at this
      refine low (a - s) ?_ (by rw [sub_sub_cancel_left]; exact hneg)
      rw [uIcc_of_ge h.le]
      exact ⟨by linarith, by linarith [s.coe_nonneg]⟩
    · obtain ⟨-, ⟨s, hs, hneg⟩, -⟩ := h1 ε hε0
      have hs' : (s : ℝ) < t - a := by
        have := NNReal.coe_lt_coe.2 hs.2
        rwa [hε, Real.coe_toNNReal _ (abs_nonneg _), abs_of_pos (sub_pos.2 h)] at this
      refine low (a + s) ?_ (by rw [add_sub_cancel_left]; exact hneg)
      rw [uIcc_of_le h.le]
      exact ⟨by linarith [s.coe_nonneg], by linarith⟩
  filter_upwards [key .left, key .right] with x hl hr i
  cases i
  exacts [hl, hr]

/-! ### The topology of the halves -/

lemma closed_image {c : Contour} (hc : c.proper) {s : Set ℝ} (hs : IsClosed s) : IsClosed (c.η '' s) := by
  obtain ⟨h1, h2, h3⟩ := hc
  have key : ∀ l : Filter ℝ, Tendsto (fun t => pt (c.η t)) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
    intro l h
    rw [← coclosedCompact_eq_cocompact, ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  have : IsProperMap c.η := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨h1, ?_⟩
    rw [cocompact_eq_atBot_atTop]
    exact tendsto_sup.2 ⟨key _ h2, key _ h3⟩
  exact this.isClosedMap _ hs

/-- The components of the image of an open set of the plane are open. -/
lemma isOpen_comp {A : Set ℂ} (hA : IsOpen A) {U : Set Sph} (hU : IsComp (pt '' A) U) : IsOpen U := by
  obtain ⟨_, ⟨w, hw, rfl⟩, rfl⟩ := hU
  have hind : Topology.IsInducing pt := OnePoint.isOpenEmbedding_coe.isInducing
  have h : connectedComponentIn (pt '' A) (pt w) = pt '' connectedComponentIn A w := by
    refine Subset.antisymm ?_ ?_
    · have hsub : connectedComponentIn (pt '' A) (pt w) ⊆ pt '' A := connectedComponentIn_subset _ _
      set V := pt ⁻¹' connectedComponentIn (pt '' A) (pt w) with hV
      have hVi : pt '' V = connectedComponentIn (pt '' A) (pt w) :=
        image_preimage_eq_of_subset (hsub.trans (image_subset_range _ _))
      have hVc : IsPreconnected V := hind.isPreconnected_image.1 (hVi.symm ▸ isPreconnected_connectedComponentIn)
      have hwV : w ∈ V := mem_connectedComponentIn (mem_image_of_mem _ hw)
      have hVA : V ⊆ A := fun v hv => by
        obtain ⟨v', hv', e⟩ := hsub hv
        exact OnePoint.coe_injective e ▸ hv'
      rw [← hVi]
      exact image_mono (hVc.subset_connectedComponentIn hwV hVA)
    · exact (isPreconnected_connectedComponentIn.image _ hind.continuous.continuousOn).subset_connectedComponentIn
        (mem_image_of_mem _ (mem_connectedComponentIn hw)) (image_mono (connectedComponentIn_subset _ _))
  rw [h]
  exact OnePoint.isOpenEmbedding_coe.isOpenMap _ hA.connectedComponentIn

lemma halfSame_comm {c : Contour} {a : ℝ} {e : Side} {u v : ℝ} (h : halfSame c a e u v) : halfSame c a e v u := by
  rcases h with h | ⟨V, f, b, h1, h2, w, h3, h4⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨V, f, b, h1, h2, w, h4, h3⟩

lemma sign_mul_sign (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by
  cases e <;> simp [Side.sign]

/-- `halfSame` with the common landing point in a chart `f` of the block `V` with `Q V f`. -/
def halfSameIn (c : Contour) (a : ℝ) (e : Side) (Q : Region → SphereMap → Prop) (u v : ℝ) : Prop :=
  u = v ∨ ∃ (V : Region) (f : SphereMap) (b : Curve), Q V f ∧ IsComp (onSphere (win (halfImage c a e))) V ∧
    BlockChart (outward c a e) V f b ∧ ∃ w, (w, u) ∈ landing c a e f ∧ (w, v) ∈ landing c a e f

lemma halfSameIn_comm {c : Contour} {a : ℝ} {e : Side} {Q : Region → SphereMap → Prop} {u v : ℝ}
    (h : halfSameIn c a e Q u v) : halfSameIn c a e Q v u := by
  rcases h with h | ⟨V, f, b, h0, h1, h2, w, h3, h4⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨V, f, b, h0, h1, h2, w, h4, h3⟩

/-! ### The levels argument -/

theorem core {γ : ℝ} {h : PlaneField} {η : Contour} {S : Set ℝ} {mk : ℕ → ℂ} {z : Side → ℝ → ℝ}
    (hg : GoodWalks γ h η S) (hS : markTimes η mk ⊆ S) (h20 : ∀ i, TreeOf γ h η i (z i) (markTimes η mk))
    (hcut : ∀ t, cut η t = ⋃ i, lengthWalk η.η (z i) t '' Ici 0)
    (hprop : η.proper) (hsurj : Function.Surjective η.η)
    (hunb : ∀ i, ∀ M T : ℝ, (∃ t, T < t ∧ z i t < M) ∧ (∃ t, t < T ∧ z i t < M))
    (i : Side) (h3 : ∀ t, {s : ℝ | (t, s) ∈ treeRel (z i)}.encard ≤ 3)
    (hloc : ∀ s t : ℝ, s ≠ t → IsLocalMin (z i) s → IsLocalMin (z i) t → z i s ≠ z i t)
    (hcomp : ∀ u k : ℝ, k < z i u → ∃ p q : ℝ, u ∈ Ioo p q ∧ connectedComponentIn {v | k < z i v} u = Ioo p q ∧
      z i p = k ∧ z i q = k ∧ (p, q) ∈ treeRel (z i))
    {a : ℝ} (haS : a ∈ S) (e : Side) (hfix : ∀ t, t ≠ a → sInf (z i '' uIcc a t) < z i a)
    {Q : Region → SphereMap → Prop}
    (hchart : ∀ U, IsComp (onSphere (win (halfImage η a e))) U → ∃ f b, Q U f ∧ BlockChart (outward η a e) U f b)
    (hblock : ∀ U, IsComp (onSphere (win (halfImage η a e))) U → ∀ s₁ s₂ : ℝ,
      0 < s₁ → pt (η.η (a + e.sign * s₁)) ∈ U → 0 < s₂ → pt (η.η (a + e.sign * s₂)) ∈ U →
      ∀ s ∈ Icc s₁ s₂, pt (η.η (a + e.sign * s)) ∈ closure U)
    (hae : volume {s : ℝ | 0 < s ∧ ∀ U, IsComp (onSphere (win (halfImage η a e))) U →
      pt (η.η (a + e.sign * s)) ∉ U} = 0)
    {σ τ : ℝ} (hστ : σ < τ) (hσ : 0 ≤ e.sign * (σ - a)) (hτ : 0 ≤ e.sign * (τ - a))
    (hr : (σ, τ) ∈ treeRel (z i)) : halfSameIn η a e Q (e.sign * (σ - a)) (e.sign * (τ - a)) := by
  have hzc : Continuous (z i) := (h20 i).cont
  set k := z i σ with hk
  have hzτ : z i τ = k := hr.1.symm
  have hge : ∀ t ∈ Icc σ τ, k ≤ z i t := fun t ht => hr.2 t (by rwa [uIcc_of_le hστ.le])
  have hsingle : ∀ t, η.η t = η.η a → t = a := fun t ht => by
    have : t ∈ η.η ⁻¹' {η.η a} := ht
    rwa [hg.single a haS] at this
  have hστη : η.η σ = η.η τ := (h20 i).glue σ τ hr
  have hσa : σ ≠ a := fun e' => by
    have := hsingle τ (by rw [← hστη, e'])
    exact hστ.ne (e'.trans this.symm)
  have hτa : τ ≠ a := fun e' => by
    have := hsingle σ (by rw [hστη, e'])
    exact hστ.ne (this.trans e'.symm)
  -- both times are strictly on the side `e`
  have hsides : (e = .right ∧ a < σ) ∨ (e = .left ∧ τ < a) := by
    cases e
    · refine Or.inr ⟨rfl, lt_of_le_of_ne ?_ hτa⟩
      simp only [Side.sign] at hτ
      linarith
    · refine Or.inl ⟨rfl, lt_of_le_of_ne ?_ hσa.symm⟩
      simp only [Side.sign] at hσ
      linarith
  have hon : ∀ t ∈ Icc σ τ, 0 < e.sign * (t - a) := fun t ht => by
    rcases hsides with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp only [Side.sign] <;> linarith [ht.1, ht.2]
  have hclass : ∀ c : ℝ, z i c = k → (∀ t ∈ uIcc σ c, k ≤ z i t) → (σ, c) ∈ treeRel (z i) :=
    fun c hc h => ⟨hc.symm, h⟩
  obtain ⟨x, hx, hxk⟩ : ∃ x ∈ Ioo σ τ, k < z i x := by
    by_contra hcon
    push Not at hcon
    have hsub : Ioo σ τ ⊆ {s | (σ, s) ∈ treeRel (z i)} := fun t ht =>
      hclass t (le_antisymm (hcon t ht) (hge t ⟨ht.1.le, ht.2.le⟩)) fun u hu => by
        rw [uIcc_of_le ht.1.le] at hu
        exact hge u ⟨hu.1, hu.2.trans ht.2.le⟩
    have := (encard_le_encard hsub).trans (h3 σ)
    rw [(Ioo_infinite hστ).encard_eq] at this
    exact absurd this (by decide)
  -- a time of the same kind whose point is in a block
  obtain ⟨sx, ⟨hsx1, hsx2⟩, U, hU, hxU⟩ : ∃ s, (a + e.sign * s ∈ Ioo σ τ ∧ k < z i (a + e.sign * s)) ∧
      ∃ U, IsComp (onSphere (win (halfImage η a e))) U ∧ pt (η.η (a + e.sign * s)) ∈ U := by
    set O := {s : ℝ | a + e.sign * s ∈ Ioo σ τ ∧ k < z i (a + e.sign * s)} with hO
    have hOo : IsOpen O := by
      have hc : Continuous fun s : ℝ => a + e.sign * s := by fun_prop
      exact (isOpen_Ioo.preimage hc).inter (isOpen_lt continuous_const (hzc.comp hc))
    have hOne : O.Nonempty := ⟨e.sign * (x - a), by
      simp only [hO, mem_setOf_eq, sign_mul_sign, add_sub_cancel]
      exact ⟨hx, hxk⟩⟩
    by_contra hcon
    refine (hOo.measure_pos volume hOne).ne' (measure_mono_null (fun s hs => ?_) hae)
    refine ⟨?_, fun U hU hm => hcon ⟨s, hs, U, hU, hm⟩⟩
    have := hon _ ⟨hs.1.1.le, hs.1.2.le⟩
    rwa [add_sub_cancel_left, sign_mul_sign] at this
  obtain ⟨x, hxdef⟩ : ∃ x', x' = a + e.sign * sx := ⟨_, rfl⟩
  rw [← hxdef] at hsx1 hsx2 hxU
  have hsx : sx = e.sign * (x - a) := by rw [hxdef, add_sub_cancel_left, sign_mul_sign]
  have hxa : x ≠ a := fun e' => by
    have := hon x ⟨hsx1.1.le, hsx1.2.le⟩
    rw [e', sub_self, mul_zero] at this
    exact lt_irrefl _ this
  -- the chart of that block
  obtain ⟨f, b, hQ, hfb⟩ := hchart U hU
  have hfU : BijOn f half U := by
    obtain ⟨⟨_, _, hc⟩, -⟩ := hfb
    exact hc.1.1.2.2.1
  have hUo : IsOpen U := isOpen_comp (A := interior (halfImage η a e)) isOpen_interior hU
  set L0 : Set (Sph × ℝ) := {q | 0 ≤ q.2 ∧ q.1 ∈ half ∧ f q.1 = pt (η.η (a + e.sign * q.2))} with hL0
  -- the levels
  set m := sInf (z i '' uIcc a x) with hm
  set k'' := (k + z i x) / 2 with hk''
  have hkk : k < k'' := by rw [hk'']; linarith
  have hkx : k'' < z i x := by rw [hk'']; linarith
  obtain ⟨d, hd, hdm⟩ : ∃ d ∈ uIcc a x, z i d = m :=
    (isCompact_uIcc.image hzc).sInf_mem (nonempty_uIcc.image _)
  have hmle : ∀ t ∈ uIcc a x, m ≤ z i t := fun t ht =>
    csInf_le (isCompact_uIcc.image hzc).bddBelow (mem_image_of_mem _ ht)
  have hma : m < z i a := hfix x hxa
  obtain ⟨n, hn, hnk, hnI⟩ : ∃ n, (n = σ ∨ n = τ) ∧ z i n = k ∧ uIcc a x ∈ 𝓝 n := by
    rcases hsides with ⟨-, h1⟩ | ⟨-, h1⟩
    · refine ⟨σ, Or.inl rfl, hk.symm, ?_⟩
      rw [uIcc_of_le (h1.trans hsx1.1).le]
      exact Icc_mem_nhds h1 hsx1.1
    · refine ⟨τ, Or.inr rfl, hzτ, ?_⟩
      rw [uIcc_of_ge (hsx1.2.trans h1).le]
      exact Icc_mem_nhds hsx1.2 h1
  have hmk : m ≤ k := hnk ▸ hmle n (mem_of_mem_nhds hnI)
  have hwalls := walls_null hg hS h20 hcut (fun j M T => (hunb j M T).2) a x i hkx
    (lt_of_le_of_lt hmk hkk) hma
  set N := {k' | k' ∈ Ioo (sInf (z i '' uIcc a x)) k'' ∧
    η.η (lastTime (z i) x (z i x - k')) ∈ cut η a ∧ η.η (lastTime (z i) x (z i x - k')) ≠ η.η a} with hN
  have hlevel : ∀ k' < z i x, ∃ p q : ℝ, x ∈ Ioo p q ∧ z i p = k' ∧ z i q = k' ∧
      (∀ t ∈ Ioo p q, k' < z i t) ∧ η.η p = η.η q := by
    intro k' hk'
    obtain ⟨p, q, hxpq, hC, hp, hq, hpq⟩ := hcomp x k' hk'
    refine ⟨p, q, hxpq, hp, hq, fun t ht => ?_, (h20 i).glue p q hpq⟩
    exact connectedComponentIn_subset {v | k' < z i v} x (hC.symm ▸ ht)
  -- the two ends of a good level land at one point of the block
  have hpush : ∀ k' ∈ Ioo m k'', k' ∉ N → ∀ p q : ℝ, x ∈ Ioo p q → z i p = k' → z i q = k' →
      (∀ t ∈ Ioo p q, k' < z i t) → η.η p = η.η q → 0 < e.sign * (p - a) → 0 < e.sign * (q - a) →
      ∃ w : Sph, (w, e.sign * (p - a)) ∈ L0 ∧ (w, e.sign * (q - a)) ∈ L0 := by
    intro k' hk' hkN p q hxpq hp hq hin hpq hps hqs
    have hlast : lastTime (z i) x (z i x - k') = p := lastTime_eq hxpq.1.le hp fun t ht =>
      hin t ⟨ht.1, ht.2.trans_lt hxpq.2⟩
    have hpa : p ≠ a := fun e' => by
      rw [e', sub_self, mul_zero] at hps
      exact lt_irrefl _ hps
    have hpcut : η.η p ∉ cut η a := fun hc => hkN ⟨hk', by
      rw [hlast]
      exact ⟨hc, fun h => hpa (hsingle p h)⟩⟩
    have hpint : η.η p ∈ interior (halfImage η a e) := by
      have hun := past_union_future hsurj a
      rcases hsides with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have hpf : η.η p ∈ future η a := ⟨p, by simp only [Side.sign] at hps; exact mem_Ici.2 (by linarith), rfl⟩
        refine interior_maximal (t := (past η a)ᶜ) (fun y hy => ?_)
          (closed_image hprop isClosed_Iic).isOpen_compl (fun h => hpcut ⟨h, hpf⟩)
        exact (hun.ge (mem_univ y)).resolve_left hy
      · have hpp : η.η p ∈ past η a := ⟨p, by simp only [Side.sign] at hps; exact mem_Iic.2 (by linarith), rfl⟩
        refine interior_maximal (t := (future η a)ᶜ) (fun y hy => ?_)
          (closed_image hprop isClosed_Ici).isOpen_compl (fun h => hpcut ⟨hpp, h⟩)
        exact (hun.ge (mem_univ y)).resolve_right hy
    set W := onSphere (win (halfImage η a e)) with hW
    have hpW : pt (η.η p) ∈ W := mem_image_of_mem _ hpint
    set V := connectedComponentIn W (pt (η.η p)) with hV
    have hVc : IsComp W V := ⟨_, hpW, rfl⟩
    have htime : ∀ t : ℝ, a + e.sign * (e.sign * (t - a)) = t := fun t => by
      rw [sign_mul_sign, add_sub_cancel]
    have hpV : pt (η.η (a + e.sign * (e.sign * (p - a)))) ∈ V := by
      rw [htime]
      exact mem_connectedComponentIn hpW
    have hqV : pt (η.η (a + e.sign * (e.sign * (q - a)))) ∈ V := by
      rw [htime, ← hpq]
      exact mem_connectedComponentIn hpW
    have hxV : pt (η.η x) ∈ closure V := by
      rcases hsides with ⟨he, -⟩ | ⟨he, -⟩
      · have := hblock V hVc _ _ hps hpV hqs hqV sx ⟨by
          rw [hsx, he]; simp only [Side.sign]; linarith [hxpq.1], by
          rw [hsx, he]; simp only [Side.sign]; linarith [hxpq.2]⟩
        rwa [← hxdef] at this
      · have := hblock V hVc _ _ hqs hqV hps hpV sx ⟨by
          rw [hsx, he]; simp only [Side.sign]; linarith [hxpq.2], by
          rw [hsx, he]; simp only [Side.sign]; linarith [hxpq.1]⟩
        rwa [← hxdef] at this
    have hUV : U = V := by
      obtain ⟨y, hyU, hyV⟩ := mem_closure_iff.1 hxV U hUo hxU
      obtain ⟨z0, -, hz0⟩ := hU
      rw [hz0] at hyU ⊢
      rw [connectedComponentIn_eq hyU]
      exact (connectedComponentIn_eq (show y ∈ connectedComponentIn W (pt (η.η p)) from hyV)).symm
    have hpU : pt (η.η p) ∈ U := hUV ▸ mem_connectedComponentIn hpW
    obtain ⟨w, hw, hfw⟩ := hfU.surjOn hpU
    refine ⟨w, ⟨hps.le, hw, ?_⟩, ⟨hqs.le, hw, ?_⟩⟩
    · simp only [htime]; exact hfw
    · simp only [htime]; rw [← hpq]; exact hfw
  -- the limit
  have hfin : ∀ (p q : ℕ → ℝ) (w : ℕ → Sph) (F : Ultrafilter ℕ),
      (∀ n, (w n, e.sign * (p n - a)) ∈ L0 ∧ (w n, e.sign * (q n - a)) ∈ L0) →
      Tendsto p F (𝓝 σ) → Tendsto q F (𝓝 τ) → halfSameIn η a e Q (e.sign * (σ - a)) (e.sign * (τ - a)) := by
    intro p q w F hw hp hq
    obtain ⟨w0, -, hw0⟩ := isCompact_univ.ultrafilter_le_nhds (F.map w) (by simp)
    have hw0' : Tendsto w F (𝓝 w0) := hw0
    have hc : ∀ t : ℝ, Continuous fun s : ℝ => e.sign * (s - a) := fun _ => by fun_prop
    refine Or.inr ⟨U, f, b, hQ, hU, hfb, w0, ?_, ?_⟩
    · exact mem_closure_of_tendsto (hw0'.prodMk_nhds (((hc 0).tendsto σ).comp hp))
        (Eventually.of_forall fun n => (hw n).1)
    · exact mem_closure_of_tendsto (hw0'.prodMk_nhds (((hc 0).tendsto τ).comp hq))
        (Eventually.of_forall fun n => (hw n).2)
  have hlim : ∀ (p : ℕ → ℝ) (F : Ultrafilter ℕ) (l u : ℝ), (∀ n, p n ∈ Icc l u) →
      ∃ L ∈ Icc l u, Tendsto p F (𝓝 L) := by
    intro p F l u hp
    obtain ⟨L, hL, h⟩ := isCompact_Icc.ultrafilter_le_nhds (F.map p)
      (le_principal_iff.2 (Eventually.of_forall hp : ∀ᶠ n in (F : Filter ℕ), p n ∈ Icc l u))
    exact ⟨L, hL, h⟩
  have hpick : ∀ l u : ℝ, l < u → Ioo l u ⊆ Ioo m k'' → ∃ k' ∈ Ioo l u, k' ∉ N := by
    intro l u hlu hsub
    by_contra hcon
    push Not at hcon
    have : volume (Ioo l u) = 0 := measure_mono_null hcon hwalls
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  set F : Ultrafilter ℕ := Ultrafilter.of atTop with hF
  have hFat : (F : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hδ : ∀ δ : ℝ, Tendsto (fun n : ℕ => δ / ((n : ℝ) + 1)) F (𝓝 0) := fun δ => by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul δ
    rw [mul_zero] at this
    exact (this.congr fun n => by ring).mono_left hFat
  have hδle : ∀ δ : ℝ, 0 < δ → ∀ n : ℕ, 0 < δ / ((n : ℝ) + 1) ∧ δ / ((n : ℝ) + 1) ≤ δ := fun δ hδ0 n =>
    ⟨by positivity, div_le_self hδ0.le (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  by_cases hB : ∃ c ∈ Ioo σ τ, z i c = k
  · obtain ⟨c, hc, hck⟩ := hB
    have hmk' : m < k := by
      refine lt_of_le_of_ne hmk fun e' => ?_
      have hn_min : IsLocalMin (z i) n := by
        filter_upwards [hnI] with t ht
        rw [hnk, ← e']
        exact hmle t ht
      have hc_min : IsLocalMin (z i) c := by
        filter_upwards [Ioo_mem_nhds hc.1 hc.2] with t ht
        rw [hck]
        exact hge t ⟨ht.1.le, ht.2.le⟩
      refine hloc n c (fun e'' => ?_) hn_min hc_min (hnk.trans hck.symm)
      rcases hn with h | h
      · exact hc.1.ne (h.symm.trans e'')
      · exact hc.2.ne (e''.symm.trans h)
    obtain ⟨d0, hd0, hd0z⟩ := (hunb i m σ).2
    obtain ⟨d1, hd1, hd1z⟩ := (hunb i m τ).1
    have step : ∀ j : ℕ, ∃ k' p q : ℝ, ∃ w : Sph, k' ∈ Ioo (k - (k - m) / ((j : ℝ) + 1)) k ∧
        p ∈ Icc d0 σ ∧ q ∈ Icc τ d1 ∧ x ∈ Ioo p q ∧ z i p = k' ∧ z i q = k' ∧ (∀ t ∈ Ioo p q, k' < z i t) ∧
        (w, e.sign * (p - a)) ∈ L0 ∧ (w, e.sign * (q - a)) ∈ L0 := by
      intro j
      obtain ⟨hj1, hj2⟩ := hδle (k - m) (sub_pos.2 hmk') j
      have hsub : Ioo (k - (k - m) / ((j : ℝ) + 1)) k ⊆ Ioo m k'' := Ioo_subset_Ioo (by linarith) hkk.le
      obtain ⟨k', hk', hkN⟩ := hpick _ _ (by linarith) hsub
      have hkm := (hsub hk').1
      obtain ⟨p, q, hxpq, hp, hq, hin, hpq⟩ := hlevel k' (hk'.2.trans (hkk.trans hkx))
      have hout : ∀ t, z i t ≤ k' → t ∉ Ioo p q := fun t ht h => (hin t h).not_ge ht
      have hIn : ∀ t ∈ Icc σ τ, t ∈ Ioo p q := by
        have hsub' : Icc σ τ ⊆ {v | k' < z i v} := fun t ht => hk'.2.trans_le (hge t ht)
        obtain ⟨p', q', hx', hC, hp', hq', -⟩ := hcomp x k' (hk'.2.trans (hkk.trans hkx))
        have h1 : Icc σ τ ⊆ connectedComponentIn {v | k' < z i v} x :=
          isPreconnected_Icc.subset_connectedComponentIn ⟨hsx1.1.le, hsx1.2.le⟩ hsub'
        rw [hC] at h1
        have h2 : Ioo p' q' ⊆ {v | k' < z i v} := hC ▸ connectedComponentIn_subset _ _
        have hpp : p' = p := le_antisymm
          (le_of_not_gt fun h => (hin p' ⟨h, hx'.1.trans hxpq.2⟩).ne' hp')
          (le_of_not_gt fun h => (show k' < z i p from h2 ⟨h, hxpq.1.trans hx'.2⟩).ne' hp)
        have hqq : q' = q := le_antisymm
          (le_of_not_gt fun h => (show k' < z i q from h2 ⟨hx'.1.trans hxpq.2, h⟩).ne' hq)
          (le_of_not_gt fun h => (hin q' ⟨hxpq.1.trans hx'.2, h⟩).ne' hq')
        rw [hpp, hqq] at h1
        exact h1
      have hpσ : p < σ := (hIn σ (left_mem_Icc.2 hστ.le)).1
      have hqτ : τ < q := (hIn τ (right_mem_Icc.2 hστ.le)).2
      have hd0p : d0 ≤ p := le_of_not_gt fun h =>
        hout d0 (hd0z.le.trans hkm.le) ⟨h, hd0.trans (hsx1.1.trans hxpq.2)⟩
      have hqd1 : q ≤ d1 := le_of_not_gt fun h =>
        hout d1 (hd1z.le.trans hkm.le) ⟨hxpq.1.trans (hsx1.2.trans hd1), h⟩
      have hdk : z i d ≤ k' := hdm.le.trans hkm.le
      have hdx : d ≠ x := fun e' => by
        rw [e'] at hdk
        linarith [hk'.2]
      have hda : d ≠ a := fun e' => by
        rw [e'] at hdm
        exact hma.ne' hdm
      have hsgn : 0 < e.sign * (p - a) ∧ 0 < e.sign * (q - a) := by
        rcases hsides with ⟨he, h1⟩ | ⟨he, h1⟩
        · rw [uIcc_of_le (h1.trans hsx1.1).le] at hd
          have hdp : d ≤ p := le_of_not_gt fun h =>
            hout d hdk ⟨h, lt_of_le_of_lt (lt_of_le_of_ne hd.2 hdx).le hxpq.2⟩
          have hap : a < p := lt_of_lt_of_le (lt_of_le_of_ne hd.1 hda.symm) hdp
          rw [he]
          simp only [Side.sign, one_mul, sub_pos]
          exact ⟨hap, hap.trans (hxpq.1.trans hxpq.2)⟩
        · rw [uIcc_of_ge (hsx1.2.trans h1).le] at hd
          have hqd : q ≤ d := le_of_not_gt fun h =>
            hout d hdk ⟨hxpq.1.trans (lt_of_le_of_ne hd.1 hdx.symm), h⟩
          have hqa : q < a := lt_of_le_of_lt hqd (lt_of_le_of_ne hd.2 hda)
          rw [he]
          simp only [Side.sign, neg_one_mul, neg_sub, sub_pos]
          exact ⟨(hxpq.1.trans hxpq.2).trans hqa, hqa⟩
      obtain ⟨w, hw⟩ := hpush k' (hsub hk') hkN p q hxpq hp hq hin hpq hsgn.1 hsgn.2
      exact ⟨k', p, q, w, hk', ⟨hd0p, hpσ.le⟩, ⟨hqτ.le, hqd1⟩, hxpq, hp, hq, hin, hw⟩
    choose K p q w hK hpI hqI hxpq hpz hqz hin hw using step
    have hKt : Tendsto K F (𝓝 k) := by
      have h1 := (hδ (k - m)).const_sub k
      rw [sub_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun j => (hK j).1.le)
        (fun j => (hK j).2.le)
    obtain ⟨P, hP, hpt⟩ := hlim p F d0 σ hpI
    obtain ⟨Q, hQ, hqt⟩ := hlim q F τ d1 hqI
    have hfour : ∀ L : ℝ, (σ, L) ∈ treeRel (z i) → L < σ ∨ τ < L → False := by
      intro L hL hLo
      have hcl : (σ, c) ∈ treeRel (z i) := hclass c hck fun t ht => by
        rw [uIcc_of_le hc.1.le] at ht
        exact hge t ⟨ht.1, ht.2.trans hc.2.le⟩
      have hσσ : (σ, σ) ∈ treeRel (z i) := hclass σ hk.symm fun t ht => by
        rw [uIcc_self, mem_singleton_iff] at ht
        rw [ht]
      have hsub : ({L, σ, c, τ} : Set ℝ) ⊆ {s | (σ, s) ∈ treeRel (z i)} := by
        rintro s (rfl | rfl | rfl | rfl)
        exacts [hL, hσσ, hcl, hr]
      have h4 := (encard_le_encard hsub).trans (h3 σ)
      have hLn : L ∉ ({σ, c, τ} : Set ℝ) := by
        intro e'
        simp only [mem_insert_iff, mem_singleton_iff] at e'
        rcases e' with e' | e' | e' <;> rcases hLo with h | h <;> linarith [hc.1, hc.2]
      have hσn : σ ∉ ({c, τ} : Set ℝ) := by
        rintro (e' | e')
        exacts [hc.1.ne e', hστ.ne e']
      rw [encard_insert_of_notMem hLn, encard_insert_of_notMem hσn, encard_pair hc.2.ne] at h4
      exact absurd h4 (by decide)
    have hPσ : P = σ := by
      by_contra hne
      have hlt : P < σ := lt_of_le_of_ne hP.2 hne
      have hPk : z i P = k :=
        tendsto_nhds_unique ((hzc.tendsto P).comp hpt) (hKt.congr fun j => (hpz j).symm)
      refine hfour P (hclass P hPk fun t ht => ?_) (Or.inl hlt)
      rw [uIcc_of_ge hlt.le] at ht
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hPk]
      refine le_of_tendsto_of_tendsto hKt tendsto_const_nhds ?_
      filter_upwards [hpt.eventually_lt_const h] with j hj
      exact (hin j t ⟨hj, lt_of_le_of_lt ht.2 (hsx1.1.trans (hxpq j).2)⟩).le
    have hQτ : Q = τ := by
      by_contra hne
      have hlt : τ < Q := lt_of_le_of_ne hQ.1 (Ne.symm hne)
      have hQk : z i Q = k :=
        tendsto_nhds_unique ((hzc.tendsto Q).comp hqt) (hKt.congr fun j => (hqz j).symm)
      refine hfour Q (hclass Q hQk fun t ht => ?_) (Or.inr hlt)
      rw [uIcc_of_le (hστ.trans hlt).le] at ht
      rcases le_or_gt t τ with h | h
      · exact hge t ⟨ht.1, h⟩
      rcases eq_or_lt_of_le ht.2 with h' | h'
      · rw [h', hQk]
      refine le_of_tendsto_of_tendsto hKt tendsto_const_nhds ?_
      filter_upwards [hqt.eventually_const_lt h'] with j hj
      exact (hin j t ⟨(hxpq j).1.trans (hsx1.2.trans h), hj⟩).le
    exact hfin p q w F hw (hPσ ▸ hpt) (hQτ ▸ hqt)
  · push Not at hB
    have habove : ∀ t ∈ Ioo σ τ, k < z i t := fun t ht =>
      lt_of_le_of_ne (hge t ⟨ht.1.le, ht.2.le⟩) (hB t ht).symm
    have step : ∀ j : ℕ, ∃ k' p q : ℝ, ∃ w : Sph, k' ∈ Ioo k (k + (k'' - k) / ((j : ℝ) + 1)) ∧
        p ∈ Icc σ x ∧ q ∈ Icc x τ ∧ z i p = k' ∧ z i q = k' ∧
        (w, e.sign * (p - a)) ∈ L0 ∧ (w, e.sign * (q - a)) ∈ L0 := by
      intro j
      obtain ⟨hj1, hj2⟩ := hδle (k'' - k) (sub_pos.2 hkk) j
      have hsub : Ioo k (k + (k'' - k) / ((j : ℝ) + 1)) ⊆ Ioo m k'' := Ioo_subset_Ioo hmk (by linarith)
      obtain ⟨k', hk', hkN⟩ := hpick _ _ (by linarith) hsub
      obtain ⟨p, q, hxpq, hp, hq, hin, hpq⟩ := hlevel k' ((hsub hk').2.trans hkx)
      have hσp : σ ≤ p := le_of_not_gt fun h => by
        have := hin σ ⟨h, hsx1.1.trans hxpq.2⟩
        rw [← hk] at this
        linarith [hk'.1]
      have hqτ : q ≤ τ := le_of_not_gt fun h => by
        have := hin τ ⟨hxpq.1.trans hsx1.2, h⟩
        rw [hzτ] at this
        linarith [hk'.1]
      have hpσ := hon p ⟨hσp, (hxpq.1.trans hsx1.2).le⟩
      have hqσ := hon q ⟨(hsx1.1.trans hxpq.2).le, hqτ⟩
      obtain ⟨w, hw⟩ := hpush k' (hsub hk') hkN p q hxpq hp hq hin hpq hpσ hqσ
      exact ⟨k', p, q, w, hk', ⟨hσp, hxpq.1.le⟩, ⟨hxpq.2.le, hqτ⟩, hp, hq, hw⟩
    choose K p q w hK hpI hqI hpz hqz hw using step
    have hKt : Tendsto K F (𝓝 k) := by
      have h1 := (hδ (k'' - k)).const_add k
      rw [add_zero] at h1
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun j => (hK j).1.le)
        (fun j => (hK j).2.le)
    obtain ⟨P, hP, hpt⟩ := hlim p F σ x hpI
    obtain ⟨Q, hQ, hqt⟩ := hlim q F x τ hqI
    have hPk : z i P = k := tendsto_nhds_unique ((hzc.tendsto P).comp hpt) (hKt.congr fun j => (hpz j).symm)
    have hQk : z i Q = k := tendsto_nhds_unique ((hzc.tendsto Q).comp hqt) (hKt.congr fun j => (hqz j).symm)
    have hPσ : P = σ := by
      by_contra hne
      have hPx : P ≠ x := fun e' => by
        rw [e'] at hPk
        exact hsx2.ne' hPk
      exact hB P ⟨lt_of_le_of_ne hP.1 (Ne.symm hne), lt_of_le_of_lt (lt_of_le_of_ne hP.2 hPx).le hsx1.2⟩ hPk
    have hQτ : Q = τ := by
      by_contra hne
      have hQx : x ≠ Q := fun e' => by
        rw [← e'] at hQk
        exact hsx2.ne' hQk
      exact hB Q ⟨hsx1.1.trans (lt_of_le_of_ne hQ.1 hQx), lt_of_le_of_ne hQ.2 hne⟩ hQk
    exact hfin p q w F hw (hPσ ▸ hpt) (hQτ ▸ hqt)

end MoT.Pf.S21_H1
