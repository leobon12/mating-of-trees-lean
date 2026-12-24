/-
Helpers for 19.N19.U: matchings of two curves seen through maps which are not injective on the boundary.

If two curves `F = Φ ∘ p` and `G = Ψ ∘ q` are at Fréchet distance zero, every limit pair of matched times is the
limit of pairs of times at which both curves are inside an open set `V`. This needs that `F` cannot move without
entering `V`, and that `p`, `q` stand still while `F`, `G` stand still outside `V`.
-/
import IGBlueprint.Lib.CurveBorel

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib.CurveBorel
open scoped unitInterval Real

namespace MoT.Pf.S19_N19_U

attribute [local instance] sphMetric sph_secondCountable

/-- The matchings `e n` carry `F` to `G` with an error which goes to zero. -/
def Matched (e : ℕ → I ≃o I) (F G : I → Sph) : Prop :=
  ∀ n u, sdist (F u) (G (e n u)) < 1 / ((n : ℝ) + 1)

/-- A curve which is not constant on a stretch of times enters `V` in that stretch. -/
def Enters (V : Set Sph) (F : I → Sph) : Prop :=
  ∀ a b : I, (F '' Icc a b).Nontrivial → ∃ u ∈ Icc a b, F u ∈ V

/-- The curve `p` stands still while `F` stands still outside `V`. -/
def Still (V : Set Sph) (p F : I → Sph) : Prop :=
  ∀ a b : I, a ≤ b → (∀ u ∈ Icc a b, F u = F a) → F a ∉ V → p a = p b

theorem exists_matched_of_matchCost {F G : RawCurve} (h : matchCost F G = 0) :
    ∃ e : ℕ → I ≃o I, Matched e F G := by
  have H : ∀ n : ℕ, ∃ e : I ≃o I, mc F G e < 1 / ((n : ℝ) + 1) := fun n =>
    exists_mc_lt (by rw [h]; positivity)
  choose e he using H
  exact ⟨e, fun n u => (le_mc F G (e n) u).trans_lt (he n)⟩

theorem lim_exists (l : Ultrafilter ℕ) (τ : ℕ → I) : ∃ a : I, Tendsto τ l (𝓝 a) := by
  obtain ⟨a, -, ha⟩ := isCompact_univ.ultrafilter_le_nhds (l.map τ) (by simp)
  exact ⟨a, ha⟩

section
variable {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) {e : ℕ → I ≃o I} {F G : I → Sph}
  (hm : Matched e F G) (hF : Continuous F) (hG : Continuous G)
include hl hm hF hG

/-- At a limit pair of matched times the two curves are at the same point. -/
theorem matched_lim {τ : ℕ → I} {a b : I} (ha : Tendsto τ l (𝓝 a))
    (hb : Tendsto (fun n => e n (τ n)) l (𝓝 b)) : F a = G b := by
  have h1 : Tendsto (fun n => dist (F (τ n)) (G (e n (τ n)))) l (𝓝 (dist (F a) (G b))) :=
    ((hF.tendsto a).comp ha).dist ((hG.tendsto b).comp hb)
  have h2 : Tendsto (fun n => dist (F (τ n)) (G (e n (τ n)))) l (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_)
      (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
    exact (dist_le_sdist _ _).trans (hm n _).le
  exact dist_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- A time of `G` between two limit times of `F` is matched to a time of `F` between them. -/
theorem matched_between {a b : ℕ → I} (hab : ∀ n, a n ≤ b n) {a' b' α β v : I}
    (ha : Tendsto a l (𝓝 a')) (hb : Tendsto b l (𝓝 b'))
    (hα : Tendsto (fun n => e n (a n)) l (𝓝 α)) (hβ : Tendsto (fun n => e n (b n)) l (𝓝 β))
    (h1 : α ≤ v) (h2 : v ≤ β) : ∃ c ∈ Icc a' b', F c = G v := by
  set c : ℕ → I := fun n => (e n).symm (max (e n (a n)) (min v (e n (b n)))) with hc
  have hec : ∀ n, e n (c n) = max (e n (a n)) (min v (e n (b n))) := fun n =>
    (e n).apply_symm_apply _
  have hac : ∀ n, a n ≤ c n := fun n => by
    refine (e n).le_iff_le.1 ?_
    rw [hec]; exact le_max_left _ _
  have hcb : ∀ n, c n ≤ b n := fun n => by
    refine (e n).le_iff_le.1 ?_
    rw [hec]; exact max_le ((e n).monotone (hab n)) (min_le_right _ _)
  obtain ⟨c', hc'⟩ := lim_exists l c
  refine ⟨c', ⟨le_of_tendsto_of_tendsto' ha hc' hac, le_of_tendsto_of_tendsto' hc' hb hcb⟩, ?_⟩
  refine matched_lim hl hm hF hG hc' ?_
  have : Tendsto (fun n => max (e n (a n)) (min v (e n (b n)))) l (𝓝 (max α (min v β))) :=
    hα.max (tendsto_const_nhds.min hβ)
  rw [min_eq_left h2, max_eq_right h1] at this
  exact this.congr fun n => (hec n).symm

end

/-- Entering `V` when moving passes from one curve to a curve matched with it. -/
theorem Enters.of_matched {e : ℕ → I ≃o I} {F G : I → Sph} (hm : Matched e F G) (hF : Continuous F)
    (hG : Continuous G) {V : Set Sph} (h : Enters V G) : Enters V F := by
  intro a b hnt
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨α, hα⟩ := lim_exists l (fun n => e n a)
  obtain ⟨β, hβ⟩ := lim_exists l (fun n => e n b)
  -- some time of `[a, b]` is not at the point `F a`
  obtain ⟨u, hu, hua⟩ : ∃ u ∈ Icc a b, F u ≠ F a := by
    by_contra hne
    push Not at hne
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hnt
    exact hxy ((hne x hx).trans (hne y hy).symm)
  obtain ⟨γ, hγ⟩ := lim_exists l (fun n => e n u)
  have h1 : α ≤ γ := le_of_tendsto_of_tendsto' hα hγ fun n => (e n).monotone hu.1
  have h2 : γ ≤ β := le_of_tendsto_of_tendsto' hγ hβ fun n => (e n).monotone hu.2
  have hGα : F a = G α := matched_lim hl hm hF hG tendsto_const_nhds hα
  have hGγ : F u = G γ := matched_lim hl hm hF hG tendsto_const_nhds hγ
  obtain ⟨v, hv, hvV⟩ := h α β ⟨G α, ⟨α, ⟨le_rfl, h1.trans h2⟩, rfl⟩, G γ, ⟨γ, ⟨h1, h2⟩, rfl⟩,
    fun heq => hua (by rw [hGγ, hGα, heq])⟩
  obtain ⟨c, hc, hcv⟩ := matched_between hl hm hF hG (a := fun _ => a) (b := fun _ => b)
    (fun _ => hu.1.trans hu.2) tendsto_const_nhds tendsto_const_nhds hα hβ hv.1 hv.2
  exact ⟨c, hc, hcv ▸ hvV⟩

/-- A limit pair of times `(a, s)`, approached by pairs at which both curves are at one point of `V`. -/
def Approached (V : Set Sph) (p q F G : I → Sph) (a s : I) : Prop :=
  ∃ x y : ℕ → I, (∀ n, F (x n) = G (y n) ∧ F (x n) ∈ V) ∧
    ∃ l' : Ultrafilter ℕ, Tendsto (fun n => p (x n)) l' (𝓝 (p a)) ∧
      Tendsto (fun n => q (y n)) l' (𝓝 (q s))

/-- The case where `F` enters `V` after the time `a`. -/
theorem approached_right {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) {e : ℕ → I ≃o I}
    {F G p q : I → Sph} (hm : Matched e F G) (hF : Continuous F) (hG : Continuous G)
    (hp : Continuous p) (hq : Continuous q) {V : Set Sph} (hent : Enters V F) (hsp : Still V p F)
    (hsq : Still V q G) {τ : ℕ → I} {a s : I} (ha : Tendsto τ l (𝓝 a))
    (hs : Tendsto (fun n => e n (τ n)) l (𝓝 s)) (hV : F a ∉ V) {u0 : I} (hu0 : a ≤ u0)
    (hu0V : F u0 ∈ V) : Approached V p q F G a s := by
  set w := F a with hw
  -- the last time up to which `F` stays at `w`
  set T : Set I := {t | a ≤ t ∧ ∀ u ∈ Icc a t, F u = w} with hT
  have haT : a ∈ T := ⟨le_rfl, fun u hu => by rw [le_antisymm hu.2 hu.1]⟩
  have hTc : IsClosed T := by
    refine isClosed_of_closure_subset fun t ht => ?_
    have hat : a ≤ t := closure_minimal (fun t' (ht' : t' ∈ T) => ht'.1) isClosed_Ici ht
    have hFt : F t = w :=
      closure_minimal (t := F ⁻¹' {w}) (fun t' (ht' : t' ∈ T) => ht'.2 t' ⟨ht'.1, le_rfl⟩)
        (isClosed_singleton.preimage hF) ht
    refine ⟨hat, fun u hu => ?_⟩
    rcases eq_or_lt_of_le hu.2 with h | h
    · rw [h]; exact hFt
    obtain ⟨t', h1, h2⟩ := mem_closure_iff.1 ht (Ioi u) isOpen_Ioi h
    exact h2.2 u ⟨hu.1, le_of_lt h1⟩
  obtain ⟨t2, ht2T, ht2⟩ : ∃ t2 ∈ T, ∀ t ∈ T, t ≤ t2 := by
    obtain ⟨t2, h1, h2⟩ := hTc.isCompact.exists_isGreatest ⟨a, haT⟩
    exact ⟨t2, h1, fun t ht => h2 ht⟩
  have hat2 : a ≤ t2 := ht2T.1
  have hFt2 : F t2 = w := ht2T.2 t2 ⟨hat2, le_rfl⟩
  have ht2u0 : t2 < u0 := by
    by_contra hle
    exact hV (ht2T.2 u0 ⟨hu0, not_lt.1 hle⟩ ▸ hu0V)
  -- times of `V` just after `t2`
  have hx : ∀ n : ℕ, ∃ x : I, t2 < x ∧ (x : ℝ) ≤ t2 + 1 / ((n : ℝ) + 1) ∧ F x ∈ V := by
    intro n
    have hlt : (t2 : ℝ) < min (u0 : ℝ) (t2 + 1 / ((n : ℝ) + 1)) :=
      lt_min ht2u0 (by have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
                       linarith)
    set r : I := ⟨min (u0 : ℝ) (t2 + 1 / ((n : ℝ) + 1)),
      le_trans t2.2.1 hlt.le, le_trans (min_le_left _ _) u0.2.2⟩ with hr
    have ht2r : t2 < r := hlt
    have hrT : r ∉ T := fun h => absurd (ht2 r h) (not_le.2 ht2r)
    obtain ⟨u, hu, huw⟩ : ∃ u ∈ Icc t2 r, F u ≠ w := by
      by_contra hne
      push Not at hne
      refine hrT ⟨hat2.trans ht2r.le, fun u hu => ?_⟩
      rcases le_total u t2 with h | h
      · exact ht2T.2 u ⟨hu.1, h⟩
      · exact hne u ⟨h, hu.2⟩
    obtain ⟨x, hx, hxV⟩ := hent t2 r ⟨F t2, ⟨t2, ⟨le_rfl, ht2r.le⟩, rfl⟩, F u, ⟨u, hu, rfl⟩,
      fun h => huw (h ▸ hFt2)⟩
    refine ⟨x, lt_of_le_of_ne hx.1 fun h => hV ?_, ?_, hxV⟩
    · rw [← hFt2, h]; exact hxV
    · exact le_trans (show (x : ℝ) ≤ r from hx.2) (min_le_right _ _)
  choose x hx2 hxn hxV using hx
  have hxt : Tendsto x l (𝓝 t2) := by
    refine tendsto_subtype_rng.2 ?_
    have h0 : Tendsto (fun n : ℕ => (t2 : ℝ) + 1 / ((n : ℝ) + 1)) l (𝓝 ((t2 : ℝ) + 0)) :=
      tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat.mono_left hl)
    rw [add_zero] at h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
      (fun n => (show (t2 : ℝ) ≤ x n from (hx2 n).le)) hxn
  have hy : ∀ n, ∃ y : I, Tendsto (fun k => e k (x n)) l (𝓝 y) := fun n => lim_exists l _
  choose y hy using hy
  have hFG : ∀ n, F (x n) = G (y n) := fun n =>
    matched_lim hl hm hF hG tendsto_const_nhds (hy n)
  -- eventually the times `τ k` come before `x n`
  have hτx : ∀ n, ∀ᶠ k in (l : Filter ℕ), τ k ≤ x n := fun n =>
    (ha.eventually_lt_const (lt_of_le_of_lt hat2 (hx2 n))).mono fun k hk => hk.le
  have hsy : ∀ n, s ≤ y n := fun n =>
    le_of_tendsto_of_tendsto hs (hy n) ((hτx n).mono fun k hk => (e k).monotone hk)
  obtain ⟨y', hy'⟩ := lim_exists l y
  have hsy' : s ≤ y' := ge_of_tendsto' hy' hsy
  have hGs : G s = w := (matched_lim hl hm hF hG ha hs).symm
  have hGy' : G y' = w := by
    have h1 : Tendsto (fun n => F (x n)) l (𝓝 (F t2)) := (hF.tendsto t2).comp hxt
    have h2 : Tendsto (fun n => G (y n)) l (𝓝 (G y')) := (hG.tendsto y').comp hy'
    rw [← hFt2]
    exact tendsto_nhds_unique (h2.congr fun n => (hFG n).symm) h1
  have hconst : ∀ v ∈ Ioo s y', G v = w := by
    intro v hv
    have hev : ∀ᶠ n in (l : Filter ℕ), ∃ c ∈ Icc a (x n), F c = G v := by
      refine (hy'.eventually_const_lt hv.2).mono fun n hn => ?_
      have hax : a < x n := lt_of_le_of_lt hat2 (hx2 n)
      have hmin : Tendsto (fun k => min (τ k) (x n)) l (𝓝 a) := by
        have := ha.min (tendsto_const_nhds (x := x n))
        rwa [min_eq_left hax.le] at this
      have hemin : Tendsto (fun k => e k (min (τ k) (x n))) l (𝓝 s) :=
        hs.congr' ((hτx n).mono fun k hk => by simp only [min_eq_left hk])
      exact matched_between hl hm hF hG (a := fun k => min (τ k) (x n)) (b := fun _ => x n)
        (fun k => min_le_right _ _) hmin tendsto_const_nhds hemin (hy n) hv.1.le hn.le
    -- take the limit of those times
    have hc : ∀ n, ∃ c : I, (∃ c' ∈ Icc a (x n), F c' = G v) → c ∈ Icc a (x n) ∧ F c = G v := by
      intro n
      by_cases h : ∃ c' ∈ Icc a (x n), F c' = G v
      · obtain ⟨c', h1, h2⟩ := h
        exact ⟨c', fun _ => ⟨h1, h2⟩⟩
      · exact ⟨a, fun h' => absurd h' h⟩
    choose c hc using hc
    have hc' := hev.mono fun n hn => hc n hn
    obtain ⟨c1, hcl⟩ := lim_exists l c
    have h1 : a ≤ c1 := ge_of_tendsto hcl (hc'.mono fun n hn => hn.1.1)
    have h2 : c1 ≤ t2 := le_of_tendsto_of_tendsto hcl hxt (hc'.mono fun n hn => hn.1.2)
    have h3 : F c1 = G v :=
      tendsto_nhds_unique ((hF.tendsto c1).comp hcl)
        (tendsto_const_nhds.congr' (hc'.mono fun n hn => hn.2.symm))
    rw [← h3]
    exact ht2T.2 c1 ⟨h1, h2⟩
  have hqs : q s = q y' := by
    refine hsq s y' hsy' (fun v hv => ?_) (hGs ▸ hV)
    rw [hGs]
    rcases eq_or_lt_of_le hv.1 with h | h
    · rw [← h]; exact hGs
    rcases eq_or_lt_of_le hv.2 with h' | h'
    · rw [h']; exact hGy'
    exact hconst v ⟨h, h'⟩
  have hpa : p a = p t2 :=
    hsp a t2 hat2 (fun u hu => ht2T.2 u hu) hV
  refine ⟨x, y, fun n => ⟨hFG n, hxV n⟩, l, ?_, ?_⟩
  · rw [hpa]; exact (hp.tendsto t2).comp hxt
  · rw [hqs]; exact (hq.tendsto y').comp hy'

/-! ### The conclusion for every limit pair -/

/-- The reversal of time carries matchings to matchings. -/
def revMatch (e : I ≃o I) : I ≃o I where
  toFun u := σ (e (σ u))
  invFun u := σ (e.symm (σ u))
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' := by
    intro u v
    show σ (e (σ u)) ≤ σ (e (σ v)) ↔ u ≤ v
    rw [unitInterval.symm_le_symm, e.le_iff_le, unitInterval.symm_le_symm]

theorem image_symm_Icc (a b : I) : σ '' Icc a b = Icc (σ b) (σ a) := by
  ext u
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨unitInterval.symm_le_symm.2 hv.2, unitInterval.symm_le_symm.2 hv.1⟩
  · intro h
    refine ⟨σ u, ⟨?_, ?_⟩, unitInterval.symm_symm u⟩
    · rw [← unitInterval.symm_symm a]; exact unitInterval.symm_le_symm.2 h.2
    · rw [← unitInterval.symm_symm b]; exact unitInterval.symm_le_symm.2 h.1

theorem Enters.symm {V : Set Sph} {F : I → Sph} (h : Enters V F) : Enters V (F ∘ σ) := by
  intro a b hnt
  rw [image_comp, image_symm_Icc] at hnt
  obtain ⟨u, hu, huV⟩ := h (σ b) (σ a) hnt
  rw [← image_symm_Icc] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact ⟨v, hv, huV⟩

theorem Still.symm {V : Set Sph} {p F : I → Sph} (h : Still V p F) : Still V (p ∘ σ) (F ∘ σ) := by
  intro a b hab hF hV
  have hb : F (σ b) = F (σ a) := hF b ⟨hab, le_rfl⟩
  refine (h (σ b) (σ a) (unitInterval.symm_le_symm.2 hab) (fun u hu => ?_)
    (fun hc => hV (show F (σ a) ∈ V from hb ▸ hc))).symm
  rw [← image_symm_Icc] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact (hF v hv).trans hb.symm

/-- **Every limit pair of matched times is approached through `V`.** -/
theorem approached {l : Ultrafilter ℕ} (hl : (l : Filter ℕ) ≤ atTop) {e : ℕ → I ≃o I}
    {F G p q : I → Sph} (hm : Matched e F G) (hF : Continuous F) (hG : Continuous G)
    (hp : Continuous p) (hq : Continuous q) {V : Set Sph} (hent : Enters V F) (hsp : Still V p F)
    (hsq : Still V q G) (hne : ∃ u, F u ∈ V) {τ : ℕ → I} {a s : I} (ha : Tendsto τ l (𝓝 a))
    (hs : Tendsto (fun n => e n (τ n)) l (𝓝 s)) : Approached V p q F G a s := by
  by_cases hV : F a ∈ V
  · exact ⟨fun _ => a, fun _ => s, fun _ => ⟨matched_lim hl hm hF hG ha hs, hV⟩, l,
      tendsto_const_nhds, tendsto_const_nhds⟩
  obtain ⟨u0, hu0⟩ := hne
  rcases le_total a u0 with h | h
  · exact approached_right hl hm hF hG hp hq hent hsp hsq ha hs hV h hu0
  have hm' : Matched (fun n => revMatch (e n)) (F ∘ σ) (G ∘ σ) := fun n u => by
    show sdist (F (σ u)) (G (σ (σ (e n (σ u))))) < _
    rw [unitInterval.symm_symm]
    exact hm n (σ u)
  have ha' : Tendsto (fun n => σ (τ n)) l (𝓝 (σ a)) :=
    (unitInterval.continuous_symm.tendsto a).comp ha
  have hs' : Tendsto (fun n => revMatch (e n) (σ (τ n))) l (𝓝 (σ s)) := by
    refine ((unitInterval.continuous_symm.tendsto s).comp hs).congr fun n => ?_
    show σ (e n (τ n)) = σ (e n (σ (σ (τ n))))
    rw [unitInterval.symm_symm]
  have := approached_right hl hm' (hF.comp unitInterval.continuous_symm)
    (hG.comp unitInterval.continuous_symm) (hp.comp unitInterval.continuous_symm)
    (hq.comp unitInterval.continuous_symm) hent.symm hsp.symm hsq.symm ha' hs'
    (show F (σ (σ a)) ∉ V by rwa [unitInterval.symm_symm])
    (u0 := σ u0) (unitInterval.symm_le_symm.2 h) (show F (σ (σ u0)) ∈ V by
      rwa [unitInterval.symm_symm])
  obtain ⟨x, y, hxy, l', h1, h2⟩ := this
  refine ⟨fun n => σ (x n), fun n => σ (y n), hxy, l', ?_, ?_⟩
  · simpa only [Function.comp_apply, unitInterval.symm_symm] using h1
  · simpa only [Function.comp_apply, unitInterval.symm_symm] using h2

/-- **The curve lemma.** If at interior points the two curves determine each other, then the curves
upstairs are at Fréchet distance zero as soon as the curves downstairs are. -/
theorem matchCost_eq_zero_of_eq {p q : RawCurve} {F G : I → Sph} {e : ℕ → I ≃o I}
    (hm : Matched e F G) (hF : Continuous F) (hG : Continuous G) {V : Set Sph} (hent : Enters V F)
    (hsp : Still V p F) (hsq : Still V q G) (hne : ∃ u, F u ∈ V)
    (hint : ∀ x y, F x = G y → F x ∈ V → p x = q y) : matchCost p q = 0 := by
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (matchCost_nonneg _ _)
  rw [zero_add]
  suffices ∃ n, ∀ u, sdist (p u) (q (e n u)) ≤ ε by
    obtain ⟨n, hn⟩ := this
    exact (matchCost_le_mc p q (e n)).trans (mc_le p q (e n) hn)
  by_contra hc
  push Not at hc
  choose τ hτ using hc
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨a, ha⟩ := lim_exists l τ
  obtain ⟨s, hs⟩ := lim_exists l (fun n => e n (τ n))
  obtain ⟨x, y, hxy, l', h1, h2⟩ :=
    approached hl hm hF hG p.continuous q.continuous hent hsp hsq hne ha hs
  have heq : p a = q s := by
    refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
    exact (hint _ _ (hxy n).1 (hxy n).2).symm
  have h3 : Tendsto (fun n => dist (p (τ n)) (q (e n (τ n)))) l (𝓝 (dist (p a) (q s))) :=
    ((p.continuous.tendsto a).comp ha).dist ((q.continuous.tendsto s).comp hs)
  rw [heq, dist_self] at h3
  have h4 : ε ≤ π / 2 * 0 :=
    ge_of_tendsto' (h3.const_mul (π / 2)) fun n => (hτ n).le.trans (sdist_le_dist _ _)
  linarith

end MoT.Pf.S19_N19_U
