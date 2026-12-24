import IGBlueprint.Lib.N10_7Later
import MoT.Pf.S19_N19_4
import MoT.Pf.S19_N19_Ua
import MoT.Pf.S17_N1a
import MoT.Pf.S19_N19_8b

/-!
# Node 19.N19.8, the clause (E): visits of the outward curve

Three facts used for `n19_8_marks`.

* `later_of_matched`, `around_of_matched`: the order of the visits of two points, and the visits of a set on both sides of
  the visits of a point, pass between curves at distance zero.
* `visit_block`: a point which is not a limit of the rest of the half is approached through the block on both sides of
  each of its visits.
* `walk_sides`: of two points `W_i(v)`, `W_i(v')`, `v < v'`, the first with one preimage, the first is visited before a
  good time of the block or the second after it.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel MoT.Pf.S19_N19_U
open scoped NNReal ENNReal Real Classical

namespace MoT.Pf.S19_N19_8

open MoT MoT.Sfc MoT.Pf.S19_N1
open MoT.Pf.S19_N19_4 (continuous_run' trace_part)

/-! ### Order of visits along matched curves -/

section
variable {F G : unitInterval → Sph} {e : ℕ → unitInterval ≃o unitInterval}

lemma later_of_matched (hm : MoT.Pf.S19_N19_U.Matched e F G) (hF : Continuous F) (hG : Continuous G) {x y : Sph}
    (H : ∀ w w', G w = x → G w' = y → w' < w) (u u' : unitInterval) (hu : F u = x) (hu' : F u' = y) : u' < u := by
  by_contra hle
  push Not at hle
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := lim_exists l (fun n => e n u)
  obtain ⟨w', hw'⟩ := lim_exists l (fun n => e n u')
  have h1 : F u = G w := matched_lim hl hm hF hG (τ := fun _ => u) tendsto_const_nhds hw
  have h2 : F u' = G w' := matched_lim hl hm hF hG (τ := fun _ => u') tendsto_const_nhds hw'
  have hww : w ≤ w' := le_of_tendsto_of_tendsto' hw hw' fun n => (e n).monotone hle
  exact (H w w' (h1.symm.trans hu) (h2.symm.trans hu')).not_ge hww

lemma around_of_matched (hm : MoT.Pf.S19_N19_U.Matched e F G) (hF : Continuous F) (hG : Continuous G) {V : Set Sph} {x : Sph}
    (H : ∀ w, G w = x → (∃ w', w < w' ∧ G w' ∈ V) ∧ (∃ w', w' < w ∧ G w' ∈ V)) (u : unitInterval) (hu : F u = x) :
    (∃ u', u ≤ u' ∧ F u' ∈ V) ∧ (∃ u', u' ≤ u ∧ F u' ∈ V) := by
  let l : Ultrafilter ℕ := Ultrafilter.of atTop
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨w, hw⟩ := lim_exists l (fun n => e n u)
  have h1 : F u = G w := matched_lim hl hm hF hG (τ := fun _ => u) tendsto_const_nhds hw
  obtain ⟨⟨w1, hw1, hV1⟩, ⟨w2, hw2, hV2⟩⟩ := H w (h1.symm.trans hu)
  have back : ∀ w0 : unitInterval, ∃ u0, Tendsto (fun n => (e n).symm w0) l (𝓝 u0) ∧ F u0 = G w0 := fun w0 => by
    obtain ⟨u0, hu0⟩ := lim_exists l (fun n => (e n).symm w0)
    refine ⟨u0, hu0, matched_lim hl hm hF hG hu0 ?_⟩
    simp only [OrderIso.apply_symm_apply]
    exact tendsto_const_nhds
  constructor
  · obtain ⟨u1, hu1, h2⟩ := back w1
    refine ⟨u1, ge_of_tendsto hu1 ?_, h2 ▸ hV1⟩
    filter_upwards [hw.eventually (gt_mem_nhds hw1)] with n hn
    exact ((e n).symm_apply_apply u).symm.trans_le ((e n).symm.monotone hn.le)
  · obtain ⟨u1, hu1, h2⟩ := back w2
    refine ⟨u1, le_of_tendsto hu1 ?_, h2 ▸ hV2⟩
    filter_upwards [hw.eventually (lt_mem_nhds hw2)] with n hn
    exact ((e n).symm.monotone hn.le).trans_eq ((e n).symm_apply_apply u)

end

/-! ### Visits of the outward curve -/

/-- The point of the curve of the half `e` at the time `t` from the tip. -/
def outPt (c : Contour) (e : Side) (t : ℝ) : Sph := pt (c.η (e.sign * t))

lemma continuous_outPt {c : Contour} (hc : c.proper) (e : Side) : Continuous (outPt c e) :=
  OnePoint.continuous_coe.comp (hc.1.comp (continuous_const.mul continuous_id))

lemma of_mem_half {c : Contour} (e : Side) {z : ℂ} (hz : z ∈ halfImage c 0 e) : ∃ t, 0 ≤ t ∧ c.η (e.sign * t) = z := by
  cases e
  · change z ∈ past c 0 at hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    exact ⟨-τ, neg_nonneg.2 hτ, by simp [Side.sign]⟩
  · change z ∈ future c 0 at hz
    obtain ⟨τ, hτ, rfl⟩ := hz
    exact ⟨τ, hτ, by simp [Side.sign]⟩

lemma mem_half {c : Contour} (e : Side) {t : ℝ} (ht : 0 ≤ t) : c.η (e.sign * t) ∈ halfImage c 0 e := by
  cases e
  · exact ⟨_, show Side.left.sign * t ∈ Iic (0 : ℝ) by simp [Side.sign, ht], rfl⟩
  · exact ⟨_, show Side.right.sign * t ∈ Ici (0 : ℝ) by simp [Side.sign, ht], rfl⟩

lemma mem_cut_of_not_interior {c : Contour} (hshape : MoT.ContourFacts c) (e : Side) {z : ℂ}
    (hz : z ∈ halfImage c 0 e) (hz' : z ∉ interior (halfImage c 0 e)) : z ∈ MoT.Sfc.cut c 0 := by
  cases e
  · rw [hshape.cut_past]; exact ⟨subset_closure hz, hz'⟩
  · rw [hshape.cut_future]; exact ⟨subset_closure hz, hz'⟩

lemma notMem_cut_of_interior {c : Contour} (hshape : MoT.ContourFacts c) (e : Side) {z : ℂ}
    (hz : z ∈ interior (halfImage c 0 e)) : z ∉ MoT.Sfc.cut c 0 := by
  cases e
  · rw [hshape.cut_past]; exact fun h => h.2 hz
  · rw [hshape.cut_future]; exact fun h => h.2 hz

/-- A visit of a point which is not a limit of the half outside the block is a limit of visits of the block, from each
side. -/
lemma visit_block {c : Contour} (hc : c.proper) (hshape : MoT.ContourFacts c)
    (hnull : volume (c.η ⁻¹' MoT.Sfc.cut c 0) = 0) (e : Side) {V : Set Sph}
    (hV : IsComp (onSphere (win (halfImage c 0 e))) V) {q : Sph}
    (hq : q ∉ closure (pt '' halfImage c 0 e \ closure V)) {t : ℝ} (ht : 0 < t) (hqt : outPt c e t = q)
    {a b : ℝ} (ha : a ≤ t) (hb : t ≤ b) (hab : a < b) : ∃ s ∈ Ioo a b, 0 < s ∧ outPt c e s ∈ V := by
  set O : Set ℝ := outPt c e ⁻¹' (closure (pt '' halfImage c 0 e \ closure V))ᶜ with hO
  have hOo : IsOpen O := isClosed_closure.isOpen_compl.preimage (continuous_outPt hc e)
  have htO : t ∈ O := by
    show outPt c e t ∉ _
    rw [hqt]; exact hq
  have hlt : max a 0 < b := max_lt hab (ht.trans_le hb)
  have htc : t ∈ closure (Ioo (max a 0) b) := by
    rw [closure_Ioo hlt.ne]; exact ⟨max_le ha ht.le, hb⟩
  have hne : (O ∩ Ioo (max a 0) b).Nonempty := mem_closure_iff.1 htc O hOo htO
  have hN : volume ((fun s => e.sign * s) ⁻¹' (c.η ⁻¹' MoT.Sfc.cut c 0)) = 0 := by
    cases e
    · have : (fun s : ℝ => Side.left.sign * s) ⁻¹' (c.η ⁻¹' MoT.Sfc.cut c 0) = -(c.η ⁻¹' MoT.Sfc.cut c 0) := by
        ext s; simp [Side.sign]
      rw [this, Measure.measure_neg]; exact hnull
    · have : (fun s : ℝ => Side.right.sign * s) ⁻¹' (c.η ⁻¹' MoT.Sfc.cut c 0) = c.η ⁻¹' MoT.Sfc.cut c 0 := by
        ext s; simp [Side.sign]
      rw [this]; exact hnull
  obtain ⟨s, hs, hsN⟩ : ∃ s ∈ O ∩ Ioo (max a 0) b, s ∉ (fun s => e.sign * s) ⁻¹' (c.η ⁻¹' MoT.Sfc.cut c 0) := by
    by_contra h
    push Not at h
    exact ((hOo.inter isOpen_Ioo).measure_pos volume hne).ne' (measure_mono_null h hN)
  have hs0 : 0 < s := (le_max_right _ _).trans_lt hs.2.1
  refine ⟨s, ⟨(le_max_left _ _).trans_lt hs.2.1, hs.2.2⟩, hs0, ?_⟩
  have hmem : c.η (e.sign * s) ∈ halfImage c 0 e := mem_half e hs0.le
  have hint : c.η (e.sign * s) ∈ interior (halfImage c 0 e) := by
    by_contra h
    exact hsN (mem_cut_of_not_interior hshape e hmem h)
  have hcl : outPt c e s ∈ closure V := by
    by_contra h
    exact hs.1 (subset_closure ⟨⟨_, hmem, rfl⟩, h⟩)
  have hA : outPt c e s ∈ pt '' interior (halfImage c 0 e) := ⟨_, hint, rfl⟩
  have hopen : IsOpen (connectedComponentIn (pt '' interior (halfImage c 0 e)) (outPt c e s)) :=
    isOpen_of_isComp isOpen_interior ⟨_, hA, rfl⟩
  obtain ⟨y, hyW, hyV⟩ := mem_closure_iff.1 hcl _ hopen (mem_connectedComponentIn hA)
  obtain ⟨y0, -, hV0⟩ := hV
  change V = connectedComponentIn (pt '' interior (halfImage c 0 e)) y0 at hV0
  rw [hV0] at hyV ⊢
  rw [connectedComponentIn_eq hyV, ← connectedComponentIn_eq hyW]
  exact mem_connectedComponentIn hA

/-! ### The walk from a good time -/

lemma mem_cut_of_walk {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (G : GoodWalks γ h c S) {τ : ℝ} (hτ : τ ∈ S)
    (k : Side) {y : ℂ} (hy : y ∈ (walk (γ ^ 2) c τ k).finiteTrace) : y ∈ MoT.Sfc.cut c τ := by
  rw [G.frontier τ hτ]
  cases k
  exacts [Or.inl hy, Or.inr hy]

/-- Of two points of a root walk the earlier one, which has one preimage, is visited before the good time `s` of the block
or the later one is visited after it. -/
lemma walk_sides {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ} (G : GoodWalks γ h c S) (hc : c.proper)
    (hsurj : Function.Surjective c.η) (hshape : MoT.ContourFacts c) (hB : BlockStays c) (h0 : (0 : ℝ) ∈ S) (e : Side)
    {V : Set Sph} (hV : IsComp (onSphere (win (halfImage c 0 e))) V) {s : ℝ} (hs : 0 < s) (htS : e.sign * s ∈ S)
    (hsV : outPt c e s ∈ V) (i : Side) {v v' : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) (hv' : v' ∈ Ioo v 1)
    (hl : Lone (fun k => walk (γ ^ 2) c 0 k) i v)
    (hvis : ∃ t, s < t ∧ outPt c e t = (walk (γ ^ 2) c 0 i).run v)
    (hq : ∀ t ∈ Icc 0 s, outPt c e t ≠ (walk (γ ^ 2) c 0 i).run v)
    (hq' : ∀ t, s ≤ t → outPt c e t ≠ (walk (γ ^ 2) c 0 i).run v') : False := by
  obtain ⟨t, hst, hqt⟩ := hvis
  set z : ℂ := c.η (e.sign * t) with hz
  have hz0 : z ∈ MoT.Sfc.cut c 0 := mem_cut_of_walk G h0 i ⟨v, ⟨hv.1.le, hv.2.le⟩, hqt.symm⟩
  have hzs : z ∈ MoT.Sfc.cut c (e.sign * s) := by
    cases e
    · refine ⟨⟨Side.left.sign * t, ?_, rfl⟩, image_mono (Ici_subset_Ici.2 ?_) hz0.2⟩
      · show Side.left.sign * t ≤ Side.left.sign * s
        simp only [Side.sign, neg_one_mul]; linarith
      · simp only [Side.sign, neg_one_mul]; linarith
    · refine ⟨image_mono (Iic_subset_Iic.2 ?_) hz0.1, ⟨Side.right.sign * t, ?_, rfl⟩⟩
      · simp only [Side.sign, one_mul]; linarith
      · show Side.right.sign * s ≤ Side.right.sign * t
        simp only [Side.sign, one_mul]; linarith
  obtain ⟨k, u, hu, huq⟩ : ∃ k, ∃ u ∈ unitInterval, (walk (γ ^ 2) c (e.sign * s) k).run u = pt z := by
    rw [G.frontier _ htS] at hzs
    rcases hzs with ⟨u, hu, huq⟩ | ⟨u, hu, huq⟩
    exacts [⟨_, u, hu, huq⟩, ⟨_, u, hu, huq⟩]
  set B := walk (γ ^ 2) c (e.sign * s) k with hBd
  set m := B.merger (walk (γ ^ 2) c 0 k) with hmd
  have ht0 : e.sign * s ≠ 0 := by
    cases e <;> simp only [Side.sign, neg_one_mul, one_mul] <;> linarith
  have hm : m ∈ B.tailPairs (walk (γ ^ 2) c 0 k) := (G.merge _ htS 0 h0 ht0 k).1
  by_cases hum : u ≤ m.1
  · have hd : Icc 0 m.1 ⊆ closure {a ∈ Icc 0 m.1 | B.run a ∈ V} :=
      dense_of_good G hc hsurj hB h0 e hV k hs htS hsV
    have hcl : IsClosed (outPt c e '' Icc 0 s) := (isCompact_Icc.image (continuous_outPt hc e)).isClosed
    have h1 : B.run u ∈ outPt c e '' Icc 0 s := by
      refine closure_minimal (show B.run '' {a ∈ Icc 0 m.1 | B.run a ∈ V} ⊆ _ from ?_) hcl
        (image_closure_subset_closure_image (continuous_run' B) ⟨u, hd ⟨hu.1, hum⟩, rfl⟩)
      rintro _ ⟨a, ⟨ha, haV⟩, rfl⟩
      have haI : a ∈ unitInterval := ⟨ha.1, ha.2.trans hm.1.2.le⟩
      obtain ⟨y, hy, hay⟩ : B.run a ∈ pt '' interior (halfImage c 0 e) := by
        obtain ⟨y0, -, hV0⟩ := hV
        rw [hV0] at haV
        exact connectedComponentIn_subset _ _ haV
      have hyc : y ∈ MoT.Sfc.cut c (e.sign * s) := mem_cut_of_walk G htS k ⟨a, haI, hay.symm⟩
      have hy0 := notMem_cut_of_interior hshape e hy
      have hyh : y ∈ halfImage c 0 e := interior_subset hy
      rw [← hay]
      cases e
      · change y ∈ past c 0 at hyh
        obtain ⟨τ, hτ, rfl⟩ := hyc.2
        have hτ' : Side.left.sign * s ≤ τ := hτ
        simp only [Side.sign, neg_one_mul] at hτ'
        have hτ0 : τ ≤ 0 := by
          by_contra hc0
          exact hy0 ⟨hyh, ⟨τ, (not_le.1 hc0).le, rfl⟩⟩
        refine ⟨-τ, ⟨by linarith, by linarith⟩, ?_⟩
        show pt (c.η (Side.left.sign * -τ)) = pt (c.η τ)
        simp [Side.sign]
      · change y ∈ future c 0 at hyh
        obtain ⟨τ, hτ, rfl⟩ := hyc.1
        have hτ' : τ ≤ Side.right.sign * s := hτ
        simp only [Side.sign, one_mul] at hτ'
        have hτ0 : 0 ≤ τ := by
          by_contra hc0
          exact hy0 ⟨⟨τ, (not_le.1 hc0).le, rfl⟩, hyh⟩
        refine ⟨τ, ⟨hτ0, hτ'⟩, ?_⟩
        show pt (c.η (Side.right.sign * τ)) = pt (c.η τ)
        simp [Side.sign]
    obtain ⟨a, ha, haq⟩ := h1
    exact hq a ha (haq.trans (huq.trans hqt))
  · push Not at hum
    have htr : B.run '' Icc m.1 1 = (walk (γ ^ 2) c 0 k).run '' Icc m.2 1 := by
      rw [← trace_part B hm.1.2.le, ← trace_part (walk (γ ^ 2) c 0 k) hm.2.1.2.le, hm.2.2]
    have h1 : pt z ∈ (walk (γ ^ 2) c 0 k).run '' Icc m.2 1 := htr ▸ ⟨u, ⟨hum.le, hu.2⟩, huq⟩
    obtain ⟨a, ha, haq⟩ := h1
    obtain ⟨hk, hav⟩ := hl k a ⟨hm.2.1.1.le.trans ha.1, ha.2⟩ (haq.trans hqt)
    have h2 : (walk (γ ^ 2) c 0 i).run v' ∈ B.run '' Icc m.1 1 := by
      rw [htr, hk]
      exact ⟨v', ⟨(hav ▸ ha.1).trans hv'.1.le, hv'.2.le⟩, rfl⟩
    obtain ⟨u', hu', huq'⟩ := h2
    have hne : (walk (γ ^ 2) c 0 i).run v' ≠ pole := by
      intro hp
      have h3 : v' ∈ (walk (γ ^ 2) c 0 i).times pole := ⟨⟨(hv.1.trans hv'.1).le, hv'.2.le⟩, hp⟩
      rw [(G.ends 0 h0 i).2.2] at h3
      exact hv'.2.ne h3
    obtain ⟨z', hz'⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have hz'c : z' ∈ MoT.Sfc.cut c (e.sign * s) :=
      mem_cut_of_walk G htS k ⟨u', ⟨hm.1.1.le.trans hu'.1, hu'.2⟩, huq'.trans hz'.symm⟩
    cases e
    · obtain ⟨τ, hτ, hτz⟩ := hz'c.1
      have hτ' : τ ≤ Side.left.sign * s := hτ
      simp only [Side.sign, neg_one_mul] at hτ'
      refine hq' (-τ) (by linarith) ?_
      have : Side.left.sign * -τ = τ := by simp [Side.sign]
      rw [outPt, this, hτz]; exact hz'
    · obtain ⟨τ, hτ, hτz⟩ := hz'c.2
      have hτ' : Side.right.sign * s ≤ τ := hτ
      simp only [Side.sign, one_mul] at hτ'
      refine hq' τ hτ' ?_
      have : Side.right.sign * τ = τ := by simp [Side.sign]
      rw [outPt, this, hτz]; exact hz'

end MoT.Pf.S19_N19_8
