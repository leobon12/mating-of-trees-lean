import MoT.Pf.S19_N19_U
import MoT.Sec21H1
import IGBlueprint.Lib.N22_1CurveParts

/-!
# 21.H2, piece 2b: where the curve of a block lands in its chart

One time of the outward curve has one point in the chart, and if the filling reaches `∞` only at its end then only the last
time of the block lands at `∞`.
-/

namespace MoT.Pf.S21_H2b

open Set Filter Topology Metric IGBlueprint IGBlueprint.Lib.CurveBorel IGBlueprint.Lib.StrongMarkov
open MoT MoT.Sfc MoT.Sec21H MoT.Pf.S19_N19_U
open scoped unitInterval

/-! ### A relation between the two parameters of one curve -/

section Matching

variable {e : ℕ → I ≃o I} {l : Ultrafilter ℕ}

/-- `(t, s)` is approached by the graphs of the reparametrizations. -/
def Rel (e : ℕ → I ≃o I) (l : Ultrafilter ℕ) (p : I × I) : Prop :=
  Tendsto (fun n => infDist p (range fun u => (u, e n u))) l (𝓝 0)

lemma isClosed_rel : IsClosed {p | Rel e l p} := by
  refine isClosed_of_closure_subset fun p hp => ?_
  rw [mem_setOf_eq, Rel, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.1 hp (ε / 2) (by linarith)
  filter_upwards [Metric.tendsto_nhds.1 hq (ε / 2) (by linarith)] with n hn
  rw [Real.dist_0_eq_abs, abs_of_nonneg infDist_nonneg] at hn ⊢
  have h1 := infDist_le_infDist_add_dist (s := range fun u => (u, e n u)) (x := p) (y := q)
  linarith

lemma rel_of_tendsto {u : ℕ → I} {t s : I} (h1 : Tendsto u l (𝓝 t)) (h2 : Tendsto (fun n => e n (u n)) l (𝓝 s)) :
    Rel e l (t, s) := by
  have h3 : Tendsto (fun n => dist (t, s) (u n, e n (u n))) l (𝓝 0) := by
    have := (tendsto_const_nhds (x := (t, s))).dist (h1.prodMk_nhds h2)
    simpa using this
  exact squeeze_zero (fun n => infDist_nonneg) (fun n => infDist_le_dist_of_mem (mem_range_self (u n))) h3

lemma exists_of_rel (hl : (l : Filter ℕ) ≤ atTop) {t s : I} (h : Rel e l (t, s)) :
    ∃ u : ℕ → I, Tendsto u l (𝓝 t) ∧ Tendsto (fun n => e n (u n)) l (𝓝 s) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hex : ∀ n, ∃ u : I, dist (t, s) (u, e n u) < infDist (t, s) (range fun u => (u, e n u)) + 1 / ((n : ℝ) + 1) := by
    intro n
    have hne : (range fun u => (u, e n u)).Nonempty := ⟨_, mem_range_self 0⟩
    obtain ⟨y, ⟨u, rfl⟩, hy⟩ := (infDist_lt_iff hne).1
      (lt_add_of_pos_right (infDist (t, s) (range fun u => (u, e n u))) (hpos n))
    exact ⟨u, hy⟩
  choose u hu using hex
  have h1 : Tendsto (fun n => dist (t, s) (u n, e n (u n))) l (𝓝 0) := by
    refine squeeze_zero (fun n => dist_nonneg) (fun n => (hu n).le) ?_
    have := h.add ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hl)
    simpa using this
  have h2 : Tendsto (fun n => (u n, e n (u n))) l (𝓝 (t, s)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simpa only [dist_comm] using h1
  exact ⟨u, (continuous_fst.tendsto _).comp h2, (continuous_snd.tendsto _).comp h2⟩

lemma rel_exists (s : I) : ∃ t, Rel e l (t, s) := by
  obtain ⟨t, ht⟩ := lim_exists l fun n => (e n).symm s
  refine ⟨t, rel_of_tendsto ht ?_⟩
  simp only [OrderIso.apply_symm_apply]
  exact tendsto_const_nhds

lemma rel_one : Rel e l (1, 1) := by
  refine rel_of_tendsto (u := fun _ => 1) tendsto_const_nhds ?_
  have h : ∀ n, e n 1 = 1 := fun n => (e n).map_top
  simp only [h]
  exact tendsto_const_nhds

lemma rel_between_left (hl : (l : Filter ℕ) ≤ atTop) {t₁ t₂ t s : I} (h1 : Rel e l (t₁, s)) (h2 : Rel e l (t₂, s))
    (ha : t₁ ≤ t) (hb : t ≤ t₂) : Rel e l (t, s) := by
  rcases ha.eq_or_lt with rfl | ha
  · exact h1
  rcases hb.eq_or_lt with rfl | hb
  · exact h2
  obtain ⟨u, hu, hue⟩ := exists_of_rel hl h1
  obtain ⟨v, hv, hve⟩ := exists_of_rel hl h2
  refine rel_of_tendsto (u := fun _ => t) tendsto_const_nhds ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hue hve ?_ ?_
  · filter_upwards [hu.eventually_lt_const ha] with n hn
    exact (e n).monotone hn.le
  · filter_upwards [hv.eventually_const_lt hb] with n hn
    exact (e n).monotone hn.le

lemma rel_between_right (hl : (l : Filter ℕ) ≤ atTop) {t s₁ s₂ s : I} (h1 : Rel e l (t, s₁)) (h2 : Rel e l (t, s₂))
    (ha : s₁ ≤ s) (hb : s ≤ s₂) : Rel e l (t, s) := by
  rcases ha.eq_or_lt with rfl | ha
  · exact h1
  rcases hb.eq_or_lt with rfl | hb
  · exact h2
  obtain ⟨u, hu, hue⟩ := exists_of_rel hl h1
  obtain ⟨v, hv, hve⟩ := exists_of_rel hl h2
  refine rel_of_tendsto (u := fun n => (e n).symm s) ?_ ?_
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hv ?_ ?_
    · filter_upwards [hue.eventually_lt_const ha] with n hn
      exact ((e n).le_symm_apply).2 hn.le
    · filter_upwards [hve.eventually_const_lt hb] with n hn
      exact ((e n).symm_apply_le).2 hn.le
  · simp only [OrderIso.apply_symm_apply]
    exact tendsto_const_nhds

end Matching

/-! ### The outward curve is constant on no interval -/

variable {c : Contour} {a : ℝ} {e : Side}

lemma eta_not_const (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {p q : ℝ} (hpq : p < q) :
    ¬ ∀ u ∈ Icc p q, c.η u = c.η p := by
  intro h
  obtain ⟨z, r, hr, hsub⟩ := hb (p + (q - p) / 3) (p + 2 * (q - p) / 3) (by linarith)
  obtain ⟨τ, hτ⟩ := hs z
  have h1 : τ ∈ Ioo (p + (q - p) / 3) (p + 2 * (q - p) / 3) :=
    hsub (by rw [mem_preimage, hτ]; exact mem_ball_self hr)
  have h2 : c.η τ = c.η p := h τ ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have h3 : p ∈ Ioo (p + (q - p) / 3) (p + 2 * (q - p) / 3) :=
    hsub (by rw [mem_preimage, ← h2, hτ]; exact mem_ball_self hr)
  linarith [h3.1]

lemma outFun_not_const (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ 1) : ¬ ∀ w ∈ Icc x y, outFun c a e w = outFun c a e x := by
  intro h
  set m : ℝ := (x + y) / 2 with hm
  have hm1 : m < 1 := by rw [hm]; linarith
  have hx1 : x < 1 := by linarith
  have hm0 : 0 ≤ m := by rw [hm]; linarith
  set P : ℝ := x / (1 - x) with hP
  set Q : ℝ := m / (1 - m) with hQ
  have hPQ : P < Q := by
    rw [hP, hQ, div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith [show x < m by rw [hm]; linarith]
  have hP0 : 0 ≤ P := div_nonneg hx (by linarith)
  have key : ∀ v ∈ Icc P Q, c.η (a + e.sign * v) = c.η (a + e.sign * P) := by
    intro v hv
    have hv0 : 0 ≤ v := hP0.trans hv.1
    set w : ℝ := v / (1 + v) with hw
    have hw1 : w < 1 := by rw [hw, div_lt_one (by linarith)]; linarith
    have hwv : w / (1 - w) = v := by
      have : (1 + v) ≠ 0 := by positivity
      rw [hw]; field_simp; ring
    have hwx : x ≤ w := by
      have h1 := hv.1
      rw [hP, div_le_iff₀ (by linarith)] at h1
      rw [hw, le_div_iff₀ (by linarith)]
      nlinarith
    have hwm : w ≤ m := by
      have h1 := hv.2
      rw [hQ, le_div_iff₀ (by linarith)] at h1
      rw [hw, div_le_iff₀ (by linarith)]
      nlinarith
    have h2 := h w ⟨hwx, hwm.trans (by rw [hm]; linarith)⟩
    unfold outFun at h2
    rw [if_pos hw1, if_pos hx1, mul_div_assoc, mul_div_assoc, hwv, ← hP] at h2
    exact OnePoint.coe_injective h2
  have he : e.sign = 1 ∨ e.sign = -1 := by cases e <;> simp [Side.sign]
  rcases he with he | he
  · refine eta_not_const hs hb (p := a + P) (q := a + Q) (by linarith) fun u hu => ?_
    have h1 := key (u - a) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [he, one_mul, one_mul] at h1
    rwa [add_sub_cancel] at h1
  · refine eta_not_const hs hb (p := a - Q) (q := a - P) (by linarith) fun u hu => ?_
    have h1 := key (a - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have h2 := key Q ⟨hPQ.le, le_rfl⟩
    rw [he, show a + -1 * (a - u) = u by ring, show a + -1 * P = a - P by ring] at h1
    rw [he, show a + -1 * Q = a - Q by ring, show a + -1 * P = a - P by ring] at h2
    rw [h1, h2]

/-- The formula of the outward curve as a raw curve. -/
noncomputable def outRaw (hc : c.proper) (a : ℝ) (e : Side) : RawCurve := ⟨fun u => outFun c a e u, continuous_outFun hc a e⟩

lemma outward_eq (hc : c.proper) : outward c a e = Curve.ofRaw (outRaw hc a e) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

lemma outward_clock_pos (hc : c.proper) : 0 < Curve.clock (outRaw hc a e) 1 := by
  refine IGBlueprint.Lib.N6_3.clock_pos_of_ne (u := 1) ?_
  show outFun c a e ((1 : I) : ℝ) ≠ outFun c a e ((0 : I) : ℝ)
  simp [outFun, pole, pt, eq_comm]

lemma run_outward (hc : c.proper) {x : ℝ} (hx : x ∈ I) :
    (outward c a e).run (phr (outRaw hc a e) x) = outFun c a e x := by
  rw [outward_eq hc, run_phr (outward_clock_pos hc)]
  show outFun c a e ((projIcc 0 1 zero_le_one x : I) : ℝ) = _
  rw [projIcc_of_mem zero_le_one hx]

lemma exists_phr (hc : c.proper) {y : ℝ} (hy : y ∈ I) : ∃ x ∈ I, phr (outRaw hc a e) x = y := by
  have h := intermediate_value_Icc (zero_le_one' ℝ) (continuous_phr (outRaw hc a e)).continuousOn
  rw [phr_zero (outward_clock_pos hc), phr_one (outward_clock_pos hc)] at h
  exact h hy

lemma phr_strict (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I)
    (hxy : x < y) : phr (outRaw hc a e) x < phr (outRaw hc a e) y := by
  refine (monotone_phr _ hxy.le).lt_of_ne fun h => outFun_not_const (a := a) (e := e) hs hb hx.1 hxy hy.2 fun w hw => ?_
  have hw' : w ∈ I := ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩
  have h1 : phr (outRaw hc a e) w = phr (outRaw hc a e) x :=
    le_antisymm (h ▸ monotone_phr _ hw.2) (monotone_phr _ hw.1)
  rw [← run_outward hc hw', ← run_outward hc hx, h1]

lemma run_not_const (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {α β : ℝ} (hα : α ∈ I) (hβ : β ∈ I)
    (hab : α < β) : ¬ ∀ w ∈ Icc α β, (outward c a e).run w = (outward c a e).run α := by
  intro h
  obtain ⟨x, hx, hxα⟩ := exists_phr (a := a) (e := e) hc hα
  obtain ⟨y, hy, hyβ⟩ := exists_phr (a := a) (e := e) hc hβ
  have hxy : x < y := by
    by_contra hle
    have := monotone_phr (outRaw hc a e) (not_lt.1 hle)
    rw [hxα, hyβ] at this
    linarith
  refine outFun_not_const (a := a) (e := e) hs hb hx.1 hxy hy.2 fun w hw => ?_
  have hw' : w ∈ I := ⟨hx.1.trans hw.1, hw.2.trans hy.2⟩
  rw [← run_outward hc hw', ← run_outward hc hx, hxα]
  exact h _ ⟨hxα ▸ monotone_phr _ hw.1, hyβ ▸ monotone_phr _ hw.2⟩

/-! ### The block of a component -/

variable {V : Region}

/-- The ends of a block in an open set: they are different points of `[0,1]`. -/
lemma block_ends {A : Curve} (hV : IsOpen V) (hsb : A.singleBlock V) :
    A.firstIn V ∈ I ∧ A.lastIn V ∈ I ∧ A.firstIn V < A.lastIn V := by
  obtain ⟨⟨t, ht⟩, hcl, -⟩ := hsb
  have hsub : A.inRegion V ⊆ I := fun u hu => hu.1
  have hle : A.firstIn V ≤ A.lastIn V :=
    (csInf_le (bddBelow_Icc.mono hsub) ht).trans (le_csSup (bddAbove_Icc.mono hsub) ht)
  have hIcc : Icc (A.firstIn V) (A.lastIn V) ⊆ I := by
    rw [← hcl]; exact closure_minimal hsub isClosed_Icc
  refine ⟨hIcc (left_mem_Icc.2 hle), hIcc (right_mem_Icc.2 hle), ?_⟩
  have hO : IsOpen (A.run ⁻¹' V) := hV.preimage (IGBlueprint.Lib.N17_2Window.continuous_run A)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO t ht.2
  obtain ⟨t', ht'I, ht'ne, ht'd⟩ : ∃ t' ∈ I, t' ≠ t ∧ dist t' t < ε := by
    set d : ℝ := min (ε / 2) (1 / 2) with hd
    have hd0 : 0 < d := lt_min (by linarith) (by norm_num)
    have hd1 : d ≤ 1 / 2 := min_le_right _ _
    have hdε : d < ε := (min_le_left _ _).trans_lt (by linarith)
    have ht01 := ht.1
    rcases le_or_gt t (1 / 2) with h | h
    · refine ⟨t + d, ⟨by linarith [ht01.1], by linarith⟩, by linarith, ?_⟩
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd0]; exact hdε
    · refine ⟨t - d, ⟨by linarith, by linarith [ht01.2]⟩, by linarith, ?_⟩
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd0]; exact hdε
  have ht' : t' ∈ A.inRegion V := ⟨ht'I, hball ht'd⟩
  rcases lt_or_gt_of_ne ht'ne with h | h
  · exact ((csInf_le (bddBelow_Icc.mono hsub) ht').trans_lt h).trans_le (le_csSup (bddAbove_Icc.mono hsub) ht)
  · exact (csInf_le (bddBelow_Icc.mono hsub) ht).trans_lt (h.trans_le (le_csSup (bddAbove_Icc.mono hsub) ht'))

/-- **Where the block lands in its chart.** -/
theorem block_landing (hc : c.proper) (hs : Function.Surjective c.η)
    (hb : ∀ s t, s < t → ∃ z, ∃ r > 0, c.η ⁻¹' Metric.ball z r ⊆ Ioo s t) {f : SphereMap} (hf : Extended f half V)
    (hVo : IsOpen V) (hpole : pole ∉ V) (hsb : (outward c a e).singleBlock V) {b : Curve} (hbt : b.trace = closure half)
    (hbb : b.map f = (outward c a e).inBlock V) (hend : ∀ u ∈ I, b.run u = pole → u = 1) :
    (∀ u w w', (w, u) ∈ landing c a e f → (w', u) ∈ landing c a e f → w = w') ∧
      ∀ u, (pole, u) ∈ landing c a e f → ∀ v ∈ timesIn c a e V, v ≤ u := by
  obtain ⟨hα, hβ, hαβ⟩ := block_ends hVo hsb
  set A := outward c a e with hA
  set α := A.firstIn V with hαdef
  set β := A.lastIn V with hβdef
  have hrunA : Continuous A.run := IGBlueprint.Lib.N17_2Window.continuous_run A
  let G : RawCurve := ⟨fun s : I => A.run (α + (β - α) * s), hrunA.comp (by fun_prop)⟩
  have hGA : A.inBlock V = Curve.ofRaw G := by
    unfold Curve.inBlock Curve.part
    exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  have hbcont : Continuous fun t : I => b.run t :=
    (IGBlueprint.Lib.N17_2Window.continuous_run b).comp continuous_subtype_val
  have hbcl : ∀ t : I, b.run t ∈ closure half := fun t => hbt ▸ mem_image_of_mem _ t.2
  let F : RawCurve := ⟨fun t : I => f (b.run t), hf.2.comp_continuous hbcont hbcl⟩
  have hFb : b.map f = Curve.ofRaw F := by
    unfold Curve.map
    exact IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  have h0 : matchCost F G = 0 := by
    refine IGBlueprint.Lib.CurveBorel.matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact ?_)
    change Curve.ofRaw F = Curve.ofRaw G
    rw [← hFb, hbb, hGA]
  obtain ⟨eq, hm⟩ := exists_matched_of_matchCost h0
  set l : Ultrafilter ℕ := Ultrafilter.of atTop with hl'
  have hl : (l : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hFG : ∀ t s : I, Rel eq l (t, s) → F t = G s := fun t s h => by
    obtain ⟨u, h1, h2⟩ := exists_of_rel hl h
    exact matched_lim hl hm F.continuous G.continuous h1 h2
  -- the parameter in the block of the outward time `v`
  set Φ := outRaw hc a e with hΦ
  set τ : ℝ → I := fun v => projIcc 0 1 zero_le_one ((phr Φ (max v 0 / (1 + max v 0)) - α) / (β - α)) with hτ
  have hτc : Continuous τ := by
    refine continuous_projIcc.comp ((((continuous_phr Φ).comp ?_).sub continuous_const).div_const _)
    exact (continuous_id.max continuous_const).div (continuous_const.add (continuous_id.max continuous_const))
      fun v => (add_pos_of_pos_of_nonneg one_pos (le_max_right v 0)).ne'
  have hfrac : ∀ v : ℝ, 0 ≤ v → v / (1 + v) ∈ Ico (0 : ℝ) 1 := fun v hv =>
    ⟨div_nonneg hv (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  have hpos : ∀ v : ℝ, 0 ≤ v → A.run (phr Φ (v / (1 + v))) = pt (c.η (a + e.sign * v)) := by
    intro v hv
    have h1 := hfrac v hv
    rw [run_outward hc ⟨h1.1, h1.2.le⟩]
    have h2 : v / (1 + v) / (1 - v / (1 + v)) = v := by
      have : (1 + v) ≠ 0 := by positivity
      field_simp; ring
    unfold outFun
    rw [if_pos h1.2, mul_div_assoc, h2]
  have hin : ∀ v : ℝ, 0 ≤ v → pt (c.η (a + e.sign * v)) ∈ V → phr Φ (v / (1 + v)) ∈ Icc α β := by
    intro v hv hmem
    have h1 : phr Φ (v / (1 + v)) ∈ A.inRegion V := ⟨phr_mem _ _, by rw [hpos v hv]; exact hmem⟩
    have hsub : A.inRegion V ⊆ I := fun u hu => hu.1
    exact ⟨csInf_le (bddBelow_Icc.mono hsub) h1, le_csSup (bddAbove_Icc.mono hsub) h1⟩
  have hGτ : ∀ v : ℝ, 0 ≤ v → pt (c.η (a + e.sign * v)) ∈ V → G (τ v) = pt (c.η (a + e.sign * v)) := by
    intro v hv hmem
    have h1 := hin v hv hmem
    have h2 : (phr Φ (v / (1 + v)) - α) / (β - α) ∈ I :=
      ⟨div_nonneg (by linarith [h1.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [h1.2])⟩
    show A.run (α + (β - α) * (τ v : ℝ)) = _
    have h3 : (τ v : ℝ) = (phr Φ (v / (1 + v)) - α) / (β - α) := by
      simp only [hτ, max_eq_left hv, projIcc_of_mem zero_le_one h2]
    rw [h3, mul_div_cancel₀ _ (by linarith : β - α ≠ 0), add_sub_cancel, hpos v hv]
  -- all landing points are of the form `b t` with `(t, τ u)` in the relation
  have hK : landing c a e f ⊆ {q | 0 ≤ q.2 ∧ ∃ t : I, b.run t = q.1 ∧ Rel eq l (t, τ q.2)} := by
    refine closure_minimal ?_ ?_
    · rintro ⟨w, u⟩ ⟨hu, hw, hfw⟩
      simp only at hu hw hfw ⊢
      obtain ⟨t, ht⟩ := rel_exists (e := eq) (l := l) (τ u)
      have hfwV : f w ∈ V := hf.1.2.2.1.mapsTo hw
      have h1 : f (b.run t) = f w := by
        show F t = f w
        rw [hFG _ _ ht, hGτ u hu (by rw [← hfw]; exact hfwV), hfw]
      have h2 : b.run t ∈ half := by
        by_contra h
        exact chart_outside hf hpole (hbcl t) h (h1 ▸ hfwV)
      exact ⟨hu, t, hf.1.2.2.1.injOn h2 hw h1, ht⟩
    · have h1 : IsClosed {p : (Sph × ℝ) × I | 0 ≤ p.1.2 ∧ b.run p.2 = p.1.1 ∧ Rel eq l (p.2, τ p.1.2)} := by
        refine (isClosed_le continuous_const (continuous_snd.comp continuous_fst)).inter
          ((isClosed_eq (hbcont.comp continuous_snd) (continuous_fst.comp continuous_fst)).inter ?_)
        exact (isClosed_rel (e := eq) (l := l)).preimage
          (continuous_snd.prodMk (hτc.comp (continuous_snd.comp continuous_fst)))
      have h2 := isClosedMap_fst_of_compactSpace (X := Sph × ℝ) (Y := I) _ h1
      convert h2 using 1
      ext q
      constructor
      · rintro ⟨hq, t, ht⟩
        exact ⟨(q, t), ⟨hq, ht⟩, rfl⟩
      · rintro ⟨p, ⟨hq, ht⟩, rfl⟩
        exact ⟨hq, p.2, ht⟩
  have two : ∀ (u : ℝ) (t t' : I), t ≤ t' → Rel eq l (t, τ u) → Rel eq l (t', τ u) → b.run t = b.run t' := by
    intro u t t' htt ht ht'
    have hFF : F t = F t' := by rw [hFG _ _ ht, hFG _ _ ht']
    by_cases hV' : F t ∈ V
    · have hmem : ∀ s : I, F s ∈ V → b.run s ∈ half := fun s hs' => by
        by_contra h
        exact chart_outside hf hpole (hbcl s) h hs'
      exact hf.1.2.2.1.injOn (hmem t hV') (hmem t' (hFF ▸ hV')) hFF
    · refine still_of_chart hf hbcont hbcl t t' htt (fun s hs' => ?_) hV'
      show F s = F t
      rw [hFG _ _ (rel_between_left hl ht ht' hs'.1 hs'.2), hFG _ _ ht]
  refine ⟨fun u w w' hw hw' => ?_, fun u hu v hv => ?_⟩
  · obtain ⟨-, t, htw, ht⟩ := hK hw
    obtain ⟨-, t', htw', ht'⟩ := hK hw'
    simp only at ht ht' htw htw'
    rw [← htw, ← htw']
    rcases le_total t t' with htt | htt
    · exact two u t t' htt ht ht'
    · exact (two u t' t htt ht' ht).symm
  · obtain ⟨hu0, t, htp, ht⟩ := hK hu
    simp only at hu0 htp ht
    have ht1 : t = 1 := Subtype.ext (hend t t.2 htp)
    subst ht1
    have hτ1 : τ u = 1 := by
      by_contra hne
      have hlt : (τ u : ℝ) < 1 := lt_of_le_of_ne (τ u).2.2 fun h => hne (Subtype.ext h)
      have h0σ := (τ u).2.1
      have hγ : α + (β - α) * (τ u : ℝ) ∈ I :=
        ⟨by nlinarith [hα.1], by nlinarith [hβ.2]⟩
      have hγβ : α + (β - α) * (τ u : ℝ) < β := by nlinarith
      refine run_not_const (a := a) (e := e) hc hs hb hγ hβ hγβ fun w hw => ?_
      have key : ∀ w ∈ Icc (α + (β - α) * (τ u : ℝ)) β, A.run w = F 1 := by
        intro w hw
        have hw1 : (w - α) / (β - α) ∈ I :=
          ⟨div_nonneg (by nlinarith [hw.1]) (by linarith), (div_le_one (by linarith)).2 (by linarith [hw.2])⟩
        have h1 : τ u ≤ ⟨_, hw1⟩ := by
          refine Subtype.coe_le_coe.1 ?_
          show (τ u : ℝ) ≤ (w - α) / (β - α)
          rw [le_div_iff₀ (by linarith)]; nlinarith [hw.1]
        have h2 := hFG _ _ (rel_between_right hl ht rel_one h1 (unitInterval.le_one' (t := ⟨_, hw1⟩)))
        rw [h2]
        show A.run w = A.run (α + (β - α) * ((w - α) / (β - α)))
        rw [mul_div_cancel₀ _ (by linarith : β - α ≠ 0), add_sub_cancel]
      rw [← hA, key w hw, key _ ⟨le_rfl, hγβ.le⟩]
    have hu1 : β ≤ phr Φ (u / (1 + u)) := by
      have h1 : (τ u : ℝ) = 1 := by rw [hτ1]; rfl
      simp only [hτ, max_eq_left hu0, coe_projIcc] at h1
      have h2 : 1 ≤ (phr Φ (u / (1 + u)) - α) / (β - α) := by
        by_contra h
        have : max 0 (min 1 ((phr Φ (u / (1 + u)) - α) / (β - α))) < 1 :=
          max_lt one_pos (min_lt_of_right_lt (not_le.1 h))
        exact this.ne h1
      rw [le_div_iff₀ (by linarith)] at h2
      linarith
    by_contra hvu
    have h1 := hfrac u hu0
    have h2 := hfrac v hv.1
    have hlt : u / (1 + u) < v / (1 + v) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith [hv.1])]; nlinarith [not_le.1 hvu]
    have h3 := phr_strict (a := a) (e := e) hc hs hb ⟨h1.1, h1.2.le⟩ ⟨h2.1, h2.2.le⟩ hlt
    have h4 := (hin v hv.1 hv.2).2
    linarith

end MoT.Pf.S21_H2b
