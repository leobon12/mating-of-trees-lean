import MoT.Pf.S01_A5
import MoT.Pf.S02_C5

/-!
# 25.Fl8: no weak ancestor at a retained time

`s` is a weak ancestor of `t` if `s < t` and each coordinate has at `s` its minimum over `[s,t]`. (a) Almost surely a positive
time of `F` at which no gap of `F` ends has no weak ancestor. (b) For a continuous path the property "no weak ancestor in `[0,v]`"
is open in the time `t > v`. (c) Almost surely the times of (a) are dense in `F`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.Sec25Fl8

open MoT.Lev

/-- `s` is a weak ancestor of `t`: `s < t` and each coordinate has at `s` its minimum over `[s,t]`. -/
def IsWeakAnc (z : ℝ≥0 → ℝ × ℝ) (s t : ℝ≥0) : Prop := s < t ∧ ∀ r ∈ Icc s t, (z s).1 ≤ (z r).1 ∧ (z s).2 ≤ (z r).2

/-- A retained time of the kind of (a): positive, in `F`, and no gap of `F` ends at it. -/
def IsGood (z : ℝ≥0 → ℝ × ℝ) (t : ℝ≥0) : Prop := t ∈ ancFree z ∧ 0 < t ∧ ∀ a, ¬ IsGap (ancFree z) a t

/-! ## (b) -/

/-- A time which is not a weak ancestor of `t` stays so for nearby pairs of times. -/
private lemma eventually_not_weakAnc {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {s t : ℝ≥0} (hst : s < t)
    (h : ¬ IsWeakAnc z s t) : ∀ᶠ p : ℝ≥0 × ℝ≥0 in 𝓝 (t, s), ¬ IsWeakAnc z p.2 p.1 := by
  have key : ∀ f : ℝ≥0 → ℝ, Continuous f → (∃ r ∈ Icc s t, f r < f s) →
      ∃ r, r < t ∧ ∀ᶠ p : ℝ≥0 × ℝ≥0 in 𝓝 (t, s), p.2 ≤ r ∧ r ≤ p.1 ∧ f r < f p.2 := by
    rintro f hf ⟨r, hr, hlt⟩
    have hsr : s < r := lt_of_le_of_ne hr.1 fun e => (e ▸ hlt).ne rfl
    -- a time strictly between `s` and `t` with the same property
    obtain ⟨r', hsr', hr't, hlt'⟩ : ∃ r', s < r' ∧ r' < t ∧ f r' < f s := by
      have hne : (𝓝[<] r).NeBot := nhdsLT_neBot_of_exists_lt ⟨s, hsr⟩
      have h1 : ∀ᶠ x in 𝓝[<] r, s < x ∧ x < r ∧ f x < f s := by
        filter_upwards [Ioo_mem_nhdsLT hsr,
          ((hf.tendsto r).eventually_lt_const hlt).filter_mono nhdsWithin_le_nhds] with x hxm hx
        exact ⟨hxm.1, hxm.2, hx⟩
      obtain ⟨x, h1, h2, h3⟩ := h1.exists
      exact ⟨x, h1, h2.trans_le hr.2, h3⟩
    refine ⟨r', hr't, ?_⟩
    have h2 : ∀ᶠ p : ℝ≥0 × ℝ≥0 in 𝓝 (t, s), p.2 < r' :=
      (continuous_snd.tendsto (t, s)).eventually_lt_const hsr'
    have h3 : ∀ᶠ p : ℝ≥0 × ℝ≥0 in 𝓝 (t, s), r' < p.1 :=
      (continuous_fst.tendsto (t, s)).eventually_const_lt hr't
    have h4 : ∀ᶠ p : ℝ≥0 × ℝ≥0 in 𝓝 (t, s), f r' < f p.2 :=
      ((hf.comp continuous_snd).tendsto (t, s)).eventually_const_lt hlt'
    filter_upwards [h2, h3, h4] with p a b c
    exact ⟨a.le, b.le, c⟩
  have h' : (∃ r ∈ Icc s t, (z r).1 < (z s).1) ∨ ∃ r ∈ Icc s t, (z r).2 < (z s).2 := by
    by_contra hc
    rw [not_or] at hc
    exact h ⟨hst, fun r hr => ⟨le_of_not_gt fun h1 => hc.1 ⟨r, hr, h1⟩, le_of_not_gt fun h2 => hc.2 ⟨r, hr, h2⟩⟩⟩
  rcases h' with h' | h'
  · obtain ⟨r, -, hr⟩ := key (fun u => (z u).1) hz.fst h'
    filter_upwards [hr] with p hp hw
    exact hp.2.2.not_ge (hw.2 r ⟨hp.1, hp.2.1⟩).1
  · obtain ⟨r, -, hr⟩ := key (fun u => (z u).2) hz.snd h'
    filter_upwards [hr] with p hp hw
    exact hp.2.2.not_ge (hw.2 r ⟨hp.1, hp.2.1⟩).2

/-- **Fl8 (b)**, deterministic. -/
theorem fl8_b {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {t v : ℝ≥0} (hv : v < t) (h : ∀ s ≤ v, ¬ IsWeakAnc z s t) :
    ∀ᶠ u in 𝓝 t, ∀ s ≤ v, ¬ IsWeakAnc z s u := by
  have h1 : ∀ᶠ u in 𝓝 t, ∀ s ∈ Icc 0 v, ¬ IsWeakAnc z s u :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := v)).eventually_forall_of_forall_eventually
      (P := fun u s => ¬ IsWeakAnc z s u)
      fun s hs => eventually_not_weakAnc hz (hs.2.trans_lt hv) (h s hs.2)
  exact h1.mono fun u hu s hs => hu s ⟨zero_le, hs⟩

/-! ## Gaps of a closed set -/

/-- A point outside a closed set which contains `0` and goes on beyond the point lies in a gap. -/
private lemma exists_gap {F : Set ℝ≥0} (hF : IsClosed F) (h0 : (0 : ℝ≥0) ∈ F) {u : ℝ≥0} (hu : u ∉ F)
    (h : ∃ t ∈ F, u < t) : ∃ a b, IsGap F a b ∧ a < u ∧ u < b := by
  obtain ⟨t, ht, hut⟩ := h
  have hA : (F ∩ Iic u).Nonempty := ⟨0, h0, show (0 : ℝ≥0) ≤ u from zero_le⟩
  have hAb : BddAbove (F ∩ Iic u) := ⟨u, fun x hx => hx.2⟩
  have hB : (F ∩ Ici u).Nonempty := ⟨t, ht, hut.le⟩
  have hBb : BddBelow (F ∩ Ici u) := ⟨u, fun x hx => hx.2⟩
  have ha := (hF.inter isClosed_Iic).csSup_mem hA hAb
  have hb := (hF.inter isClosed_Ici).csInf_mem hB hBb
  have hau : sSup (F ∩ Iic u) < u := lt_of_le_of_ne ha.2 fun e => hu (e ▸ ha.1)
  have hub : u < sInf (F ∩ Ici u) := lt_of_le_of_ne hb.2 fun e => hu (e.symm ▸ hb.1)
  refine ⟨_, _, ⟨hau.trans hub, ha.1, hb.1, fun x hx hxF => ?_⟩, hau, hub⟩
  rcases le_total x u with hxu | hxu
  · exact hx.1.not_ge (le_csSup hAb ⟨hxF, hxu⟩)
  · exact hx.2.not_ge (csInf_le hBb ⟨hxF, hxu⟩)

/-- The right ends of the gaps of a set are countably many. -/
private lemma countable_gap_ends (F : Set ℝ≥0) : {b : ℝ≥0 | ∃ a, IsGap F a b}.Countable := by
  set E : Set ℝ≥0 := {b | ∃ a, IsGap F a b} with hE
  choose! a ha using fun b (hb : b ∈ E) => hb
  have key : ∀ b ∈ E, ∀ b' ∈ E, b < b' → Disjoint (Ioo (a b) b) (Ioo (a b') b') := by
    intro b hb b' hb' hlt
    have h1 : b ≤ a b' := le_of_not_gt fun h => (ha b' hb').empty b ⟨h, hlt⟩ (ha b hb).right
    exact Set.disjoint_left.2 fun x hx hx' => (hx.2.trans_le h1).not_gt hx'.1
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := fun b => Ioo (a b) b) (fun b hb b' hb' hne => ?_)
    (fun _ _ => isOpen_Ioo) fun b hb => nonempty_Ioo.2 (ha b hb).lt
  rcases hne.lt_or_gt with h | h
  · exact key b hb b' hb' h
  · exact (key b' hb' b hb h).symm

/-! ## (a) and (c) -/

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {σ ρ : ℝ} {Z : ℝ≥0 → Ω → ℝ × ℝ}

omit [IsProbabilityMeasure P] in
/-- Almost surely the minima of a coordinate over two disjoint intervals with ends in a fixed countable dense set differ. -/
private lemma ae_min_ne (hσ : 0 < σ) (hZ : IsPlanarBM σ ρ Z P) (c : Bool) :
    ∀ᵐ ω ∂P, ∀ i j k l : ℕ, TopologicalSpace.denseSeq ℝ≥0 i ≤ TopologicalSpace.denseSeq ℝ≥0 j →
      TopologicalSpace.denseSeq ℝ≥0 j < TopologicalSpace.denseSeq ℝ≥0 k →
      TopologicalSpace.denseSeq ℝ≥0 k ≤ TopologicalSpace.denseSeq ℝ≥0 l →
      sInf ((fun t => σ⁻¹ * MoT.Pf.S02_C0.cr c (Z t ω)) ''
          Icc (TopologicalSpace.denseSeq ℝ≥0 i) (TopologicalSpace.denseSeq ℝ≥0 j)) ≠
        sInf ((fun t => σ⁻¹ * MoT.Pf.S02_C0.cr c (Z t ω)) ''
          Icc (TopologicalSpace.denseSeq ℝ≥0 k) (TopologicalSpace.denseSeq ℝ≥0 l)) := by
  have hB : IsBrownianReal (fun t ω => σ⁻¹ * MoT.Pf.S02_C0.cr c (Z t ω)) P :=
    { toIsPreBrownianReal := MoT.Pf.S02_C0.isPreBrownianReal_coord hσ hZ c
      cont := hZ.cont.mono fun ω h => continuous_const.mul ((MoT.Pf.S02_C0.cr c).continuous.comp h) }
  refine ae_all_iff.2 fun i => ae_all_iff.2 fun j => ae_all_iff.2 fun k => ae_all_iff.2 fun l => ?_
  by_cases h : TopologicalSpace.denseSeq ℝ≥0 i ≤ TopologicalSpace.denseSeq ℝ≥0 j ∧
      TopologicalSpace.denseSeq ℝ≥0 j < TopologicalSpace.denseSeq ℝ≥0 k ∧
      TopologicalSpace.denseSeq ℝ≥0 k ≤ TopologicalSpace.denseSeq ℝ≥0 l
  · exact (MoT.Pf.S01_A5.min_ne_of_disjoint_real hB h.1 h.2.1 h.2.2).mono fun ω hω _ _ _ => hω
  · exact ae_of_all _ fun ω h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h

/-- If the minima over disjoint intervals differ, the value of `f s`, a lower bound on `[s,t]`, is taken at most once in `(s,t)`. -/
private lemma contact_unique {f : ℝ≥0 → ℝ} {k : ℝ} (hk : 0 < k)
    (h : ∀ i j m l : ℕ, TopologicalSpace.denseSeq ℝ≥0 i ≤ TopologicalSpace.denseSeq ℝ≥0 j →
      TopologicalSpace.denseSeq ℝ≥0 j < TopologicalSpace.denseSeq ℝ≥0 m →
      TopologicalSpace.denseSeq ℝ≥0 m ≤ TopologicalSpace.denseSeq ℝ≥0 l →
      sInf ((fun t => k * f t) '' Icc (TopologicalSpace.denseSeq ℝ≥0 i) (TopologicalSpace.denseSeq ℝ≥0 j)) ≠
        sInf ((fun t => k * f t) '' Icc (TopologicalSpace.denseSeq ℝ≥0 m) (TopologicalSpace.denseSeq ℝ≥0 l)))
    {s t : ℝ≥0} (hmin : ∀ r ∈ Icc s t, f s ≤ f r) {r₁ r₂ : ℝ≥0} (h1 : r₁ ∈ Ioo s t) (h2 : r₂ ∈ Ioo s t)
    (e1 : f r₁ = f s) (e2 : f r₂ = f s) : r₁ = r₂ := by
  by_contra hne
  wlog hlt : r₁ < r₂ generalizing r₁ r₂
  · exact this h2 h1 e2 e1 (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hne))
  have hd := TopologicalSpace.denseRange_denseSeq ℝ≥0
  have pick : ∀ a b : ℝ≥0, a < b → ∃ i, TopologicalSpace.denseSeq ℝ≥0 i ∈ Ioo a b := by
    intro a b hab
    obtain ⟨_, hy, i, rfl⟩ := hd.inter_open_nonempty (Ioo a b) isOpen_Ioo (nonempty_Ioo.2 hab)
    exact ⟨i, hy⟩
  obtain ⟨m, hm1, hm2⟩ := exists_between hlt
  obtain ⟨i, hi⟩ := pick s r₁ h1.1
  obtain ⟨j, hj⟩ := pick r₁ m hm1
  obtain ⟨i', hi'⟩ := pick m r₂ hm2
  obtain ⟨l, hl⟩ := pick r₂ t h2.2
  have val : ∀ (a b r : ℝ≥0), s ≤ a → b ≤ t → r ∈ Icc a b → f r = f s →
      sInf ((fun x => k * f x) '' Icc a b) = k * f s := by
    intro a b r ha hb hr er
    refine IsLeast.csInf_eq ⟨⟨r, hr, by simp only [er]⟩, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact mul_le_mul_of_nonneg_left (hmin x ⟨ha.trans hx.1, hx.2.trans hb⟩) hk.le
  refine h i j i' l (hi.2.trans hj.1).le (hj.2.trans hi'.1) (hi'.2.trans hl.1).le ?_
  rw [val _ _ r₁ hi.1.le (hj.2.trans (hm2.trans h2.2)).le ⟨hi.2.le, hj.1.le⟩ e1,
    val _ _ r₂ (h1.1.trans (hm1.trans hi'.1)).le hl.2.le ⟨hi'.2.le, hl.1.le⟩ e2]

/-- **Fl8 (a)**. -/
theorem fl8_a (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ∀ t, IsGood (path Z ω) t → ∀ s, ¬ IsWeakAnc (path Z ω) s t := by
  filter_upwards [hZ.cont, MoT.Pf.S02_C0.ae_eval_zero hZ, MoT.Pf.S02_C0.ae_oscillates hσ hZ,
    ae_min_ne hσ hZ true, ae_min_ne hσ hZ false, MoT.Pf.S02_C5.ae_gap_increment hσ hρ hZ,
    MoT.Pf.S02_C5.ae_below_after_gap hσ hρ hZ, MoT.Pf.S02_C4.ae_no_gap_zero hσ hZ]
    with ω hz h0 hosc hm1 hm2 hinc hbelow hnz t ht s hw
  obtain ⟨htF, -, hend⟩ := ht
  obtain ⟨hst, hmin⟩ := hw
  -- `s = 0` is excluded by oscillation
  rcases eq_zero_or_pos s with rfl | hs
  · obtain ⟨-, ⟨r, hr, hr0⟩, -⟩ := hosc t hst
    have h := (hmin r ⟨zero_le, hr.2.le⟩).1
    change (Z 0 ω).1 ≤ (Z r ω).1 at h
    rw [h0] at h
    exact hr0.not_ge h
  -- each coordinate comes back to its level at most once inside `(s,t)`
  have avoid : ∀ f : ℝ≥0 → ℝ, (∀ r₁ ∈ Ioo s t, ∀ r₂ ∈ Ioo s t, f r₁ = f s → f r₂ = f s → r₁ = r₂) →
      (∀ r ∈ Icc s t, f s ≤ f r) → ∃ u ∈ Ioo s t, ∀ r ∈ Ioc s u, f s < f r := by
    intro f huniq hf
    have strict : ∀ u, u < t → (∀ r ∈ Ioc s u, f r ≠ f s) → ∀ r ∈ Ioc s u, f s < f r := fun u hu hne r hr =>
      lt_of_le_of_ne (hf r ⟨hr.1.le, hr.2.trans hu.le⟩) (Ne.symm (hne r hr))
    by_cases hc : ∃ r₁ ∈ Ioo s t, f r₁ = f s
    · obtain ⟨r₁, hr₁, e1⟩ := hc
      obtain ⟨u, hu1, hu2⟩ := exists_between hr₁.1
      refine ⟨u, ⟨hu1, hu2.trans hr₁.2⟩, strict u (hu2.trans hr₁.2) fun r hr e => ?_⟩
      have := huniq r ⟨hr.1, hr.2.trans_lt (hu2.trans hr₁.2)⟩ r₁ hr₁ e e1
      exact hu2.not_ge (this ▸ hr.2)
    · obtain ⟨u, hu1, hu2⟩ := exists_between hst
      exact ⟨u, ⟨hu1, hu2⟩, strict u hu2 fun r hr e => hc ⟨r, ⟨hr.1, hr.2.trans_lt hu2⟩, e⟩⟩
  have hsig : 0 < σ⁻¹ := inv_pos.2 hσ
  have hu1 := avoid (fun r => (Z r ω).1) (fun r₁ h1 r₂ h2 e1 e2 =>
    contact_unique (f := fun r => (Z r ω).1) hsig hm1 (fun r hr => (hmin r hr).1) h1 h2 e1 e2) fun r hr => (hmin r hr).1
  have hu2 := avoid (fun r => (Z r ω).2) (fun r₁ h1 r₂ h2 e1 e2 =>
    contact_unique (f := fun r => (Z r ω).2) hsig hm2 (fun r hr => (hmin r hr).2) h1 h2 e1 e2) fun r hr => (hmin r hr).2
  obtain ⟨u₁, hu₁, H1⟩ := hu1
  obtain ⟨u₂, hu₂, H2⟩ := hu2
  set u := min u₁ u₂ with hu
  have hsu : s < u := lt_min hu₁.1 hu₂.1
  have hut : u < t := (min_le_left _ _).trans_lt hu₁.2
  have hanc : IsAnc (path Z ω) s u :=
    ⟨hsu, fun r hr => ⟨H1 r ⟨hr.1, hr.2.trans (min_le_left _ _)⟩, H2 r ⟨hr.1, hr.2.trans (min_le_right _ _)⟩⟩⟩
  -- the gap around `u` starts at or before `s` and ends at or before `t`
  have hnot : ∀ r ∈ Ioc s u, r ∉ ancFree (path Z ω) := fun r hr hrF =>
    hrF s hs ⟨hr.1, fun x hx => hanc.2 x ⟨hx.1, hx.2.trans hr.2⟩⟩
  obtain ⟨a, b, hgap, hau, hub⟩ := exists_gap (MoT.Pf.S02_C4.isClosed_ancFree hz) MoT.Pf.S02_C4.zero_mem_ancFree
    (hnot u ⟨hsu, le_rfl⟩) ⟨t, htF, hut⟩
  have has : a ≤ s := le_of_not_gt fun h => hnot a ⟨h, hau.le⟩ hgap.left
  have hbt : b ≤ t := le_of_not_gt fun h => hgap.empty t ⟨hau.trans hut, h⟩ htF
  have hsb : s < b := hsu.trans hub
  have hbI : b ∈ Icc s t := ⟨hsb.le, hbt⟩
  rcases has.lt_or_eq with has | rfl
  · have ha : 0 < a := pos_iff_ne_zero.2 fun e => hnz b (e ▸ hgap)
    have h1 := (MoT.Pf.S02_C4.gap_isAnc hz hgap ha).1 s ⟨has, hsb⟩
    have h2 := h1.2 s ⟨has, le_rfl⟩
    change (Z a ω).1 < (Z s ω).1 ∧ (Z a ω).2 < (Z s ω).2 at h2
    have h3 := hmin b hbI
    change (Z s ω).1 ≤ (Z b ω).1 ∧ (Z s ω).2 ≤ (Z b ω).2 at h3
    rcases hinc a b hgap with ⟨e, -⟩ | ⟨e, -⟩
    · linarith [h2.1, h3.1]
    · linarith [h2.2, h3.2]
  · have hbt' : b < t := lt_of_le_of_ne hbt fun e => hend a (e ▸ hgap)
    have hb := hbelow a b hgap (t - b) (tsub_pos_of_lt hbt')
    rw [add_tsub_cancel_of_le hbt'.le] at hb
    obtain ⟨⟨r, hr, hr1⟩, ⟨r', hr', hr2⟩⟩ := hb
    rcases hinc a b hgap with ⟨e, -⟩ | ⟨e, -⟩
    · have h := (hmin r ⟨(hsb.trans hr.1).le, hr.2.le⟩).1
      change (Z a ω).1 ≤ (Z r ω).1 at h
      linarith
    · have h := (hmin r' ⟨(hsb.trans hr'.1).le, hr'.2.le⟩).2
      change (Z a ω).2 ≤ (Z r' ω).2 at h
      linarith

/-- **Fl8 (c)**. -/
theorem fl8_c (hσ : 0 < σ) (hρ : -1 < ρ ∧ ρ < 1) (hZ : IsPlanarBM σ ρ Z P) :
    ∀ᵐ ω ∂P, ancFree (path Z ω) ⊆ closure {t | IsGood (path Z ω) t} := by
  filter_upwards [hZ.cont, MoT.Pf.S02_C5.ae_below_after_gap hσ hρ hZ, MoT.Pf.S02_C4.ae_no_gap_zero hσ hZ,
    MoT.Pf.S02_C4.ae_unbounded_ancFree hσ hZ] with ω hz hbelow hnz hunb
  set F := ancFree (path Z ω) with hF
  have hFc : IsClosed F := MoT.Pf.S02_C4.isClosed_ancFree hz
  have h0F : (0 : ℝ≥0) ∈ F := MoT.Pf.S02_C4.zero_mem_ancFree
  have hlarge : ∀ u : ℝ≥0, ∃ t ∈ F, u < t := fun u => not_bddAbove_iff.1 hunb u
  -- `F` has no isolated point
  have hiso : ∀ x ∈ F, ∀ ε : ℝ, 0 < ε → ∃ y ∈ F, dist y x < ε ∧ y ≠ x := by
    intro x hx ε hε
    by_contra hc
    have hc' : ∀ y ∈ F, dist y x < ε → y = x := fun y hy hd => by
      by_contra hne
      exact hc ⟨y, hy, hd, hne⟩
    set δ : ℝ≥0 := (ε / 2).toNNReal with hδ
    have hδ0 : 0 < δ := Real.toNNReal_pos.2 (half_pos hε)
    have hδr : (δ : ℝ) = ε / 2 := Real.coe_toNNReal _ (half_pos hε).le
    have near : ∀ y : ℝ≥0, x - δ ≤ y → y ≤ x + δ → y ∈ F → y = x := by
      intro y h1 h2 hy
      refine hc' y hy ?_
      rw [NNReal.dist_eq]
      have h3 : (y : ℝ) ≤ x + δ := by exact_mod_cast h2
      have h4 : (x : ℝ) ≤ y + δ := by exact_mod_cast (tsub_le_iff_right.1 h1)
      rw [abs_lt]
      constructor <;> linarith
    -- the gap after `x`
    have hxδ : x < x + δ := lt_add_of_pos_right x hδ0
    have hu : x + δ ∉ F := fun h => hxδ.ne' (near _ (tsub_le_self.trans hxδ.le) le_rfl h)
    obtain ⟨a, b, hgap, hau, hub⟩ := exists_gap hFc h0F hu (hlarge _)
    have hxa : x ≤ a := le_of_not_gt fun h => hgap.empty x ⟨h, hxδ.trans hub⟩ hx
    have hax : a = x := near a (tsub_le_self.trans hxa) hau.le hgap.left
    rw [hax] at hgap
    have hxb : x < b := hxδ.trans hub
    rcases eq_zero_or_pos x with hx0 | hx0
    · exact hnz b (hx0 ▸ hgap)
    -- the gap before `x`
    set w : ℝ≥0 := x - min δ x with hw
    have hwx : w < x := tsub_lt_self hx0 (lt_min hδ0 hx0)
    have hwδ : x - δ ≤ w := tsub_le_tsub_left (min_le_left _ _) _
    have hwF : w ∉ F := fun h => hwx.ne (near w hwδ (hwx.le.trans hxδ.le) h)
    obtain ⟨a', b', hgap', hau', hub'⟩ := exists_gap hFc h0F hwF ⟨x, hx, hwx⟩
    have hb'x : b' ≤ x := le_of_not_gt fun h => hgap'.empty x ⟨hau'.trans hwx, h⟩ hx
    have hbx : b' = x := near b' (hwδ.trans hub'.le) (hb'x.trans hxδ.le) hgap'.right
    rw [hbx] at hgap'
    obtain ⟨⟨r, hr, hr1⟩, -⟩ := hbelow a' x hgap' (b - x) (tsub_pos_of_lt hxb)
    rw [add_tsub_cancel_of_le hxb.le] at hr
    have h := ((MoT.Pf.S02_C4.gap_isAnc hz hgap hx0).1 r hr).2 r ⟨hr.1, le_rfl⟩
    exact (hr1.trans h.1).false
  -- the bad points of `F` are countably many, so the good ones are dense by Baire
  have : CompleteSpace F := hFc.completeSpace_coe
  set C : Set F := {x | x.1 = 0 ∨ ∃ a, IsGap F a x.1} with hC
  have hCc : C.Countable := by
    have h1 : ({0} ∪ {b : ℝ≥0 | ∃ a, IsGap F a b}).Countable := (countable_singleton 0).union (countable_gap_ends F)
    exact h1.preimage Subtype.val_injective
  have hD : Dense (⋂ c ∈ C, ({c}ᶜ : Set F)) := by
    refine dense_biInter_of_isOpen (fun _ _ => isOpen_compl_singleton) hCc fun c _ => ?_
    refine dense_compl_singleton_iff_not_open.2 fun ho => ?_
    obtain ⟨ε, hε, h⟩ := Metric.isOpen_singleton_iff.1 ho
    obtain ⟨y, hy, hd, hne⟩ := hiso c.1 c.2 ε hε
    exact hne (congrArg Subtype.val (h ⟨y, hy⟩ hd))
  refine (Subtype.dense_iff.1 hD).trans (closure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hxC : x ∉ C := fun h => (mem_iInter₂.1 hx x h) rfl
  exact ⟨x.2, pos_iff_ne_zero.2 fun e => hxC (Or.inl e), fun a ha => hxC (Or.inr ⟨a, ha⟩)⟩

end MoT.Sec25Fl8
