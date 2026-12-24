/-
19.N19.U: the list of a half is unique as an ordered chain of decorated surfaces.
Lists: the blocks are indexed by the components of the interior of the half image, the label of a block is read off the curve,
and two decorations of one block differ by a dilation (helpers a, b, c).
-/
import MoT.Pf.S19_N19_Uc
import MoT.SfcOpen
import MoT.Pf.S17_N17_3
import MoT.Pf.S17_N1

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex MeasureTheory ProbabilityTheory IGBlueprint IGBlueprint.Lib.CurveBorel
open scoped unitInterval Real

attribute [local instance] sphMetric sph_secondCountable

namespace MoT.Pf.S19_N19_U

open MoT.Srf MoT.Sfc

/-- Whenever `F` moves on a time interval, the image of that interval has interior. -/
def Fat (F : I → Sph) : Prop :=
  ∀ a b : I, (F '' Icc a b).Nontrivial → (interior (F '' Icc a b)).Nonempty

theorem Fat.of_matched {e : ℕ → I ≃o I} {F G : I → Sph} (hm : Matched e F G) (hF : Continuous F)
    (hG : Continuous G) (h : Fat G) : Fat F := by
  intro a b hnt
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  obtain ⟨α, hα⟩ := lim_exists l (fun n => e n a)
  obtain ⟨β, hβ⟩ := lim_exists l (fun n => e n b)
  obtain ⟨u, hu, hua⟩ : ∃ u ∈ Icc a b, F u ≠ F a := by
    by_contra hne
    push Not at hne
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hnt
    exact hxy ((hne x hx).trans (hne y hy).symm)
  obtain ⟨c, hc⟩ := lim_exists l (fun n => e n u)
  have h1 : α ≤ c := le_of_tendsto_of_tendsto' hα hc fun n => (e n).monotone hu.1
  have h2 : c ≤ β := le_of_tendsto_of_tendsto' hc hβ fun n => (e n).monotone hu.2
  have hGα : F a = G α := matched_lim hl hm hF hG tendsto_const_nhds hα
  have hGc : F u = G c := matched_lim hl hm hF hG tendsto_const_nhds hc
  have hsub : G '' Icc α β ⊆ F '' Icc a b := by
    rintro _ ⟨v, hv, rfl⟩
    exact matched_between hl hm hF hG (a := fun _ => a) (b := fun _ => b)
      (fun _ => hu.1.trans hu.2) tendsto_const_nhds tendsto_const_nhds hα hβ hv.1 hv.2
  refine (h α β ⟨G α, ⟨α, ⟨le_rfl, h1.trans h2⟩, rfl⟩, G c, ⟨c, ⟨h1, h2⟩, rfl⟩,
    fun heq => hua (by rw [hGc, hGα, heq])⟩).mono (interior_mono hsub)

/-- A fat curve with values in the closure of `V` enters `V` whenever it moves. -/
theorem Fat.enters {F : I → Sph} (h : Fat F) {V : Set Sph} (hV : ∀ u, F u ∈ closure V) : Enters V F := by
  intro a b hnt
  obtain ⟨z, hz⟩ := h a b hnt
  have h1 : z ∈ closure V := by
    obtain ⟨u, -, rfl⟩ := interior_subset hz
    exact hV u
  obtain ⟨w, hw, hwV⟩ := mem_closure_iff.1 h1 _ isOpen_interior hz
  obtain ⟨u, hu, rfl⟩ := interior_subset hw
  exact ⟨u, hu, hwV⟩

/-- The formula of the outward curve on the unit interval. -/
def outFun (c : Contour) (t : ℝ) (e : Side) (u : ℝ) : Sph :=
  if u < 1 then pt (c.η (t + e.sign * u / (1 - u))) else pole

theorem sign_sq (e : Side) : e.sign * e.sign = 1 := by
  cases e <;> simp [Side.sign]

theorem continuous_outFun {c : Contour} (hc : c.proper) (t : ℝ) (e : Side) :
    Continuous fun u : I => outFun c t e u := by
  have hpt : Continuous fun z : ℂ => pt z := OnePoint.continuous_coe
  rw [continuous_iff_continuousAt]
  intro u
  rcases lt_or_eq_of_le u.2.2 with hu | hu
  · have h1 : ContinuousAt (fun v : I => pt (c.η (t + e.sign * v / (1 - v)))) u := by
      have h2 : ContinuousAt (fun v : I => t + e.sign * (v : ℝ) / (1 - v)) u :=
        continuousAt_const.add ((continuousAt_const.mul continuous_subtype_val.continuousAt).div
          (continuousAt_const.sub continuous_subtype_val.continuousAt) (sub_pos.2 hu).ne')
      exact (hpt.comp hc.1).continuousAt.comp h2
    refine h1.congr ?_
    filter_upwards [(isOpen_Iio.preimage continuous_subtype_val).mem_nhds (show (u : ℝ) ∈ Iio 1 from hu)]
      with v hv
    exact (if_pos (show (v : ℝ) < 1 from hv)).symm
  rw [continuousAt_iff_punctured_nhds]
  have hval : outFun c t e u = pole := if_neg (by rw [hu]; exact lt_irrefl _)
  rw [hval]
  have hlt : ∀ᶠ v : I in 𝓝[≠] u, (v : ℝ) < 1 := by
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact lt_of_le_of_ne v.2.2 fun h => hv (Subtype.ext (h.trans hu.symm))
  have hu1 : Tendsto (fun v : I => (v : ℝ)) (𝓝[≠] u) (𝓝 1) := by
    rw [← hu]
    exact continuous_subtype_val.continuousAt.mono_left nhdsWithin_le_nhds
  have hw : Tendsto (fun v : I => (v : ℝ) / (1 - v)) (𝓝[≠] u) atTop := by
    have h1 : Tendsto (fun v : I => 1 - (v : ℝ)) (𝓝[≠] u) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hlt.mono fun v hv => sub_pos.2 hv⟩
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hu1
    exact hu1.pos_mul_atTop one_pos h1.inv_tendsto_nhdsGT_zero
  have h2 : Tendsto (fun v : I => pt (c.η (t + e.sign * v / (1 - v)))) (𝓝[≠] u) (𝓝 pole) := by
    cases e with
    | left =>
      have h3 : Tendsto (fun v : I => t + Side.left.sign * (v : ℝ) / (1 - v)) (𝓝[≠] u) atBot := by
        refine (tendsto_atBot_add_const_left _ t (tendsto_neg_atTop_atBot.comp hw)).congr fun v => ?_
        simp [Side.sign, neg_div]
      exact hc.2.1.comp h3
    | right =>
      have h3 : Tendsto (fun v : I => t + Side.right.sign * (v : ℝ) / (1 - v)) (𝓝[≠] u) atTop := by
        refine (tendsto_atTop_add_const_left _ t hw).congr fun v => ?_
        simp [Side.sign]
      exact hc.2.2.comp h3
  refine h2.congr' (hlt.mono fun v hv => ?_)
  exact (if_pos hv).symm

/-- The ball clause makes the outward curve fat. -/
theorem fat_outFun {c : Contour} (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) (t : ℝ) (e : Side) :
    Fat fun u : I => outFun c t e u := by
  intro a b hnt
  have hab : a < b := by
    obtain ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hxy⟩ := hnt
    by_contra h
    have : x = y := le_antisymm (hx.2.trans ((not_lt.1 h).trans hy.1))
      (hy.2.trans ((not_lt.1 h).trans hx.1))
    exact hxy (by rw [this])
  have hab' : (a : ℝ) < b := hab
  have hb1 : (b : ℝ) ≤ 1 := b.2.2
  have ha0 : (0 : ℝ) ≤ a := a.2.1
  set x : ℝ := (2 * a + b) / 3 with hx
  set y : ℝ := (a + 2 * b) / 3 with hy
  have hxy : x < y := by rw [hx, hy]; linarith
  have hx0 : 0 ≤ x := by rw [hx]; linarith [b.2.1]
  have hy1 : y < 1 := by rw [hy]; linarith
  have hx1 : x < 1 := hxy.trans hy1
  set w1 := x / (1 - x) with hw1
  set w2 := y / (1 - y) with hw2
  have h10 : 0 ≤ w1 := div_nonneg hx0 (sub_pos.2 hx1).le
  have h12 : w1 < w2 := by
    rw [hw1, hw2, div_lt_div_iff₀ (sub_pos.2 hx1) (sub_pos.2 hy1)]
    nlinarith
  obtain ⟨s1, s2, hs12, hsw⟩ : ∃ s1 s2 : ℝ, s1 < s2 ∧
      ∀ τ ∈ Ioo s1 s2, e.sign * (τ - t) ∈ Ioo w1 w2 := by
    cases e with
    | left =>
      refine ⟨t - w2, t - w1, by linarith, fun τ hτ => ?_⟩
      simp only [Side.sign, neg_one_mul, neg_sub]
      exact ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    | right =>
      refine ⟨t + w1, t + w2, by linarith, fun τ hτ => ?_⟩
      simp only [Side.sign, one_mul]
      exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  obtain ⟨z, r, hr, hzr⟩ := hb s1 s2 hs12
  have hsub : pt '' Metric.ball z r ⊆ (fun u : I => outFun c t e u) '' Icc a b := by
    rintro _ ⟨z', hz', rfl⟩
    obtain ⟨τ, hτ⟩ := hs z'
    have h1 := hsw τ (hzr (show c.η τ ∈ Metric.ball z r by rw [hτ]; exact hz'))
    set w := e.sign * (τ - t) with hw
    have hw0 : 0 ≤ w := h10.trans h1.1.le
    have hw1p : (0 : ℝ) < 1 + w := by linarith
    set v := w / (1 + w) with hv
    have hv1 : v < 1 := by rw [hv, div_lt_one hw1p]; linarith
    have hvw : v / (1 - v) = w := by
      have h2 : 1 - v = (1 + w)⁻¹ := by
        rw [hv]
        field_simp
        ring
      rw [h2, hv, div_inv_eq_mul, div_mul_cancel₀ _ hw1p.ne']
    have hmono : ∀ p q : ℝ, p < 1 → q < 1 → p / (1 - p) < q / (1 - q) → p < q := by
      intro p q hp hq h
      rw [div_lt_div_iff₀ (sub_pos.2 hp) (sub_pos.2 hq)] at h
      nlinarith
    have hxv : x < v := hmono x v hx1 hv1 (by rw [hvw]; exact h1.1)
    have hvy : v < y := hmono v y hv1 hy1 (by rw [hvw]; exact h1.2)
    have hav : (a : ℝ) ≤ v := le_trans (by rw [hx]; linarith) hxv.le
    have hvb : v ≤ (b : ℝ) := le_trans hvy.le (by rw [hy]; linarith)
    refine ⟨⟨v, ha0.trans hav, hv1.le⟩, ⟨hav, hvb⟩, ?_⟩
    show outFun c t e v = pt z'
    unfold outFun
    rw [ite_eq_left hv1, mul_div_assoc, hvw, hw, ← mul_assoc, sign_sq, one_mul, add_sub_cancel, hτ]
  have hopen : IsOpen (pt '' Metric.ball z r) := OnePoint.isOpenMap_coe _ Metric.isOpen_ball
  exact ⟨pt z, interior_maximal hsub hopen ⟨z, Metric.mem_ball_self hr, rfl⟩⟩

/-- Matched curves have the same image up to closure. -/
theorem range_subset_of_matched {e : ℕ → I ≃o I} {F G : I → Sph} (hm : Matched e F G) (hG : Continuous G)
    (u : I) : F u ∈ range G := by
  have h1 : Tendsto (fun n => G (e n u)) atTop (𝓝 (F u)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (dist_le_sdist _ _).trans (hm n u).le
  exact (isCompact_range hG).isClosed.mem_of_tendsto h1 (Eventually.of_forall fun n => mem_range_self _)

/-- A block of the outward curve which lies in the closure of its component enters the component when it moves. -/
theorem enters_inBlock {c : Contour} (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) (t : ℝ) (e : Side)
    {V : Region} (htr : ((outward c t e).inBlock V).trace ⊆ closure V)
    (G : RawCurve) (hG : Curve.ofRaw G = (outward c t e).inBlock V) : Enters V G := by
  set A := outward c t e with hA
  set Φ : RawCurve := ⟨fun u => outFun c t e u, continuous_outFun hc t e⟩ with hΦ
  have hAΦ : A = Curve.ofRaw Φ := by
    rw [hA]
    exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  have h0 : matchCost A.rep Φ = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact ((IGBlueprint.Lib.N17_2Chart.ofRaw_rep A).trans hAΦ))
  obtain ⟨e1, he1⟩ := exists_matched_of_matchCost h0
  have hfat : Fat A.rep := (fat_outFun hs hb t e).of_matched he1 A.rep.continuous Φ.continuous
  -- the block as a curve on the unit interval
  have hrun : ∀ v : I, A.run v = A.rep v := fun v => by
    unfold Curve.run
    rw [dif_pos v.2]
  have hIn : ∀ v ∈ A.inRegion V, (0 : ℝ) ≤ v ∧ v ≤ 1 := fun v hv => hv.1
  have hfirst : A.firstIn V ∈ Icc (0 : ℝ) 1 ∧ A.lastIn V ∈ Icc (0 : ℝ) 1 ∧ A.firstIn V ≤ A.lastIn V := by
    unfold Curve.firstIn Curve.lastIn
    rcases (A.inRegion V).eq_empty_or_nonempty with h | h
    · rw [h, Real.sInf_empty, Real.sSup_empty]
      exact ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩, le_rfl⟩
    have hbb : BddBelow (A.inRegion V) := ⟨0, fun v hv => (hIn v hv).1⟩
    have hba : BddAbove (A.inRegion V) := ⟨1, fun v hv => (hIn v hv).2⟩
    obtain ⟨v, hv⟩ := h
    refine ⟨⟨le_csInf ⟨v, hv⟩ fun w hw => (hIn w hw).1, (csInf_le hbb hv).trans (hIn v hv).2⟩,
      ⟨(hIn v hv).1.trans (le_csSup hba hv), csSup_le ⟨v, hv⟩ fun w hw => (hIn w hw).2⟩,
      (csInf_le hbb hv).trans (le_csSup hba hv)⟩
  obtain ⟨hp, hq, hpq⟩ := hfirst
  set p := A.firstIn V
  set q := A.lastIn V
  have haff : ∀ s : I, p + (q - p) * s ∈ Icc (0 : ℝ) 1 := fun s => by
    have h1 : 0 ≤ (q - p) * s := mul_nonneg (sub_nonneg.2 hpq) s.2.1
    have h2 : (q - p) * s ≤ q - p := mul_le_of_le_one_right (sub_nonneg.2 hpq) s.2.2
    exact ⟨by linarith [hp.1], by linarith [hq.2]⟩
  set φ : I → I := fun s => ⟨p + (q - p) * s, haff s⟩ with hφ
  have hφc : Continuous φ :=
    (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
  set R : RawCurve := ⟨fun s => A.rep (φ s), A.rep.continuous.comp hφc⟩ with hR
  have hblock : A.inBlock V = Curve.ofRaw R := by
    show Curve.ofFun (fun s => A.run (p + (q - p) * s)) = Curve.ofRaw R
    refine IGBlueprint.Lib.N17_2Chart.ofFun_eq fun s => ?_
    show A.rep (φ s) = A.run (p + (q - p) * s)
    exact (hrun (φ s)).symm
  have hRfat : Fat R := by
    intro x y hnt
    have himg : R '' Icc x y = A.rep '' Icc (φ x) (φ y) := by
      have h1 : φ '' Icc x y = Icc (φ x) (φ y) := by
        apply Subset.antisymm
        · rintro _ ⟨s, hs, rfl⟩
          exact ⟨show p + (q - p) * x ≤ p + (q - p) * s by
              have := mul_le_mul_of_nonneg_left (show (x : ℝ) ≤ s from hs.1) (sub_nonneg.2 hpq)
              linarith,
            show p + (q - p) * s ≤ p + (q - p) * y by
              have := mul_le_mul_of_nonneg_left (show (s : ℝ) ≤ y from hs.2) (sub_nonneg.2 hpq)
              linarith⟩
        · have hxy : x ≤ y := by
            obtain ⟨_, ⟨s, hs, -⟩, -⟩ := hnt
            exact hs.1.trans hs.2
          exact intermediate_value_Icc hxy hφc.continuousOn
      rw [← h1, image_image]
      rfl
    rw [himg] at hnt ⊢
    exact hfat _ _ hnt
  have htrR : ∀ u, R u ∈ closure V := fun u => by
    refine htr ?_
    rw [hblock]
    have h1 : matchCost R (Curve.ofRaw R).rep = 0 :=
      matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (IGBlueprint.Lib.N17_2Chart.ofRaw_rep _).symm)
    obtain ⟨e2, he2⟩ := exists_matched_of_matchCost h1
    obtain ⟨v, hv⟩ := range_subset_of_matched he2 (Curve.ofRaw R).rep.continuous u
    refine ⟨v, v.2, ?_⟩
    rw [← hv]
    unfold Curve.run
    rw [dif_pos v.2]
  have h2 : matchCost G R = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (hG.trans hblock))
  obtain ⟨e3, he3⟩ := exists_matched_of_matchCost h2
  exact (hRfat.enters htrR).of_matched he3 G.continuous R.continuous

/-- A block has the trace of its component. -/
theorem trace_inBlock {γ : ℝ} {h : PlaneField} {A : Curve} {V : Region} {p : Dec hWin 1}
    (hp : IsBlock γ h A V p) : (A.inBlock V).trace ⊆ closure V := by
  obtain ⟨f, x, y, hf, -, h2, h3, h4, h5⟩ := hp
  set b := p.2 0
  have hbrun : ∀ v : I, b.run v = b.rep v := fun v => by
    unfold Curve.run
    rw [dif_pos v.2]
  have hβ : ∀ u : I, b.rep u ∈ closure half := fun u => by
    rw [← h4, ← hbrun]
    exact ⟨u, u.2, rfl⟩
  set F : RawCurve := ⟨fun u => f (b.rep u), hf.1.2.comp_continuous b.rep.continuous hβ⟩
  have hF : b.map f = Curve.ofRaw F :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => by
      show f (b.rep u) = f (b.run u)
      rw [hbrun]
  have h1 : matchCost (A.inBlock V).rep F = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact
      ((IGBlueprint.Lib.N17_2Chart.ofRaw_rep _).trans (h5.symm.trans hF)))
  obtain ⟨e, he⟩ := exists_matched_of_matchCost h1
  rintro _ ⟨t, ht, rfl⟩
  have h6 : (A.inBlock V).run t = (A.inBlock V).rep ⟨t, ht⟩ := by
    unfold Curve.run
    rw [dif_pos ht]
  obtain ⟨u, hu⟩ := range_subset_of_matched he F.continuous ⟨t, ht⟩
  rw [h6, ← hu]
  have h7 : f (b.rep u) ∈ f '' closure half := mem_image_of_mem f (hβ u)
  exact closure_mono hf.1.1.2.2.1.image_eq.subset (hf.1.2.image_closure h7)

/-- The uniqueness of the list, from the properties of the curve. -/
theorem beads_eq {γ : ℝ} {h : PlaneField} {c : Contour} (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {t : ℝ} {e : Side}
    {r r' : RawChain (Dec hWin 1)} (hr : IsHalf γ h c t e r) (hr' : IsHalf γ h c t e r') :
    beads γ r = beads γ r' := by
  obtain ⟨V, h1, h2⟩ := hr
  obtain ⟨V', h1', h2'⟩ := hr'
  have key : ∀ n m l l' p p', r n = some (l, p) → r' m = some (l', p') → V n = V' m →
      l = l' ∧ DBead.mk γ p = DBead.mk γ p' := by
    intro n m l l' p p' hn hm hV
    obtain ⟨hcomp, hl, hbl⟩ := h1 n l p hn
    obtain ⟨-, hl', hbl'⟩ := h1' m l' p' hm
    rw [← hV] at hl' hbl'
    have hpole : pole ∉ V n := by
      obtain ⟨z, -, hz⟩ := hcomp
      intro hmem
      rw [hz] at hmem
      obtain ⟨w, -, hw⟩ := connectedComponentIn_subset _ _ hmem
      exact OnePoint.coe_ne_infty w hw
    exact ⟨hl.trans hl'.symm, Quot.sound (isBlock_sameDisk hpole
      (enters_inBlock hc hs hb t e (trace_inBlock hbl)) hbl hbl')⟩
  -- the bijection of the occupied entries
  have hcomp : ∀ n, (r n).isSome → IsComp (onSphere (win (halfImage c t e))) (V n) := fun n hn => by
    obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
    exact (h1 n l p hlp).1
  have hcomp' : ∀ n, (r' n).isSome → IsComp (onSphere (win (halfImage c t e))) (V' n) := fun n hn => by
    obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 hn
    exact (h1' n l p hlp).1
  have hex : ∀ n : {n // (r n).isSome}, ∃ m : {m // (r' m).isSome}, V' m = V n := fun n => by
    obtain ⟨m, hm, -⟩ := h2' _ (hcomp n n.2)
    exact ⟨⟨m, hm.1⟩, hm.2⟩
  have hex' : ∀ m : {m // (r' m).isSome}, ∃ n : {n // (r n).isSome}, V n = V' m := fun m => by
    obtain ⟨n, hn, -⟩ := h2 _ (hcomp' m m.2)
    exact ⟨⟨n, hn.1⟩, hn.2⟩
  choose f hf using hex
  choose g hg using hex'
  have hinj : ∀ a b : {n // (r n).isSome}, V a = V b → a = b := fun a b hab =>
    Subtype.ext ((h2 _ (hcomp a a.2)).unique ⟨a.2, rfl⟩ ⟨b.2, hab.symm⟩)
  have hinj' : ∀ a b : {n // (r' n).isSome}, V' a = V' b → a = b := fun a b hab =>
    Subtype.ext ((h2' _ (hcomp' a a.2)).unique ⟨a.2, rfl⟩ ⟨b.2, hab.symm⟩)
  let E : {n // (r n).isSome} ≃ {m // (r' m).isSome} :=
    ⟨f, g, fun n => hinj _ _ ((hg (f n)).trans (hf n)), fun m => hinj' _ _ ((hf (g m)).trans (hg m))⟩
  have hsome : ∀ (s : RawChain (Dec hWin 1)) n, ((s.map (DBead.mk γ)) n).isSome = (s n).isSome :=
    fun s n => by
      show ((s n).map _).isSome = _
      rw [Option.isSome_map]
  let ι : ∀ s : RawChain (Dec hWin 1), {n // ((s.map (DBead.mk γ)) n).isSome} ≃ {n // (s n).isSome} :=
    fun s => Equiv.subtypeEquivRight fun n => by rw [hsome]
  have hval : ∀ (s : RawChain (Dec hWin 1)) (n : {n // ((s.map (DBead.mk γ)) n).isSome}) (l p)
      (_ : s n = some (l, p)), ((s.map (DBead.mk γ)) n).get n.2 = (l, DBead.mk γ p) := by
    intro s n l p hn
    apply Option.some_injective
    rw [Option.some_get]
    show (s n.1).map _ = _
    rw [hn]
    rfl
  have hpair : ∀ n : {n // ((r.map (DBead.mk γ)) n).isSome},
      ((r.map (DBead.mk γ)) n).get n.2 =
        ((r'.map (DBead.mk γ)) (((ι r).trans (E.trans (ι r').symm)) n)).get
          (((ι r).trans (E.trans (ι r').symm)) n).2 := by
    intro n
    set m := ((ι r).trans (E.trans (ι r').symm)) n with hm
    have hmv : (m : ℕ) = (E (ι r n) : ℕ) := rfl
    obtain ⟨⟨l, p⟩, hlp⟩ := Option.isSome_iff_exists.1 (ι r n).2
    obtain ⟨⟨l', p'⟩, hlp'⟩ := Option.isSome_iff_exists.1 (E (ι r n)).2
    have hk := key _ _ l l' p p' hlp hlp' (hf (ι r n)).symm
    rw [hval r n l p hlp, hval r' m l' p' (by rw [hmv]; exact hlp'), hk.1, hk.2]
  refine Quotient.sound ⟨(ι r).trans (E.trans (ι r').symm), fun n => ?_, fun n m => ?_⟩
  · rw [← hpair n]
  · rw [← hpair n, ← hpair m]

/-- **19.N19.U.** The list of a half is unique as an ordered chain of decorated surfaces. -/
theorem isHalf_unique (γ : ℝ) (hγ : γ ∈ Ioo 0 2) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (t : ℝ) (e : Side) :
    ∀ᵐ x ∂P, ∀ r r', IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e r →
      IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) t e r' → beads γ r = beads γ r' := by
  have hballs := ae_of_ae_map hC.curve.1 (hC.curve.2.symm ▸ MoT.Pf.S17_N1.n17_1_balls γ hγ)
  filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC, hballs] with x hx hbx r r' hr hr'
  obtain ⟨-, hp, hs, -, -, τ, -, -, hξ⟩ := hx
  refine beads_eq hp hs (fun a b hab => ?_) hr hr'
  obtain ⟨z, ρ, hρ, hsub⟩ := hbx.1 (τ.symm a) (τ.symm b) (τ.symm.strictMono hab)
  refine ⟨z, ρ, hρ, fun u hu => ?_⟩
  have h1 : τ.symm u ∈ Ioo (τ.symm a) (τ.symm b) := by
    refine hsub ?_
    show (ξ x).η (τ.symm u) ∈ Metric.ball z ρ
    rw [hξ]
    show (quantumCurve γ (h x) (ξ x)).η (τ (τ.symm u)) ∈ Metric.ball z ρ
    rw [τ.apply_symm_apply]
    exact hu
  exact ⟨τ.symm.lt_iff_lt.1 h1.1, τ.symm.lt_iff_lt.1 h1.2⟩

end MoT.Pf.S19_N19_U
