import MoT.Pf.S21_O1

/-!
# Node 21.O2: the gaps at one point add, and the visits of one point are ordered

`gap_add` adds the gaps of three arcs through one point, `side_opp` reverses one gap, and
`visits_order` puts finitely many visits of one point in the order of one real height.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Passage IGBlueprint.Flattening
open MoT.Pf.S21_O1

namespace MoT.Pf.S21_O2

/-! ### Arcs near the point -/

theorem eventually_small (g : Flattening) {x : Passage} {v r : ℝ} {p : ℂ} (hx : x.localArc v)
    (hp : x.pos v = p) (h0 : g.F p = 0) (hr : 0 < r) : ∀ᶠ u in 𝓝 v, ‖g.F (x.pos u)‖ < r := by
  have h1 : Tendsto (fun u => g.F (x.pos u)) (𝓝 v) (𝓝 0) := by
    have := (g.F.continuous.continuousAt.comp (N27_3Fin.localArc_continuousAt hx)).tendsto
    simpa only [Function.comp_def, hp, h0] using this
  exact h1.norm.eventually (eventually_lt_nhds (by simpa using hr))

theorem eventually_ne {x : Passage} {v : ℝ} (hx : x.localArc v) :
    ∀ᶠ u in 𝓝[<] v, x.pos u ≠ x.pos v := by
  obtain ⟨d, hd, -, -, hi, -⟩ := hx
  have h1 : ∀ᶠ u in 𝓝[<] v, u ∈ Ioo (v - d) v := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h1] with u hu h
  exact hu.2.ne (hi ⟨hu.1.le, by linarith [hu.2]⟩ ⟨by linarith, by linarith⟩ h)

theorem tail_straight {g : Flattening} {b : Passage} {t : ℝ} (hg : g.straight b t)
    (hb : b.localArc t) :
    ∀ᶠ v in 𝓝[<] t, (g.F (b.pos v)).im = 0 ∧ (g.F (b.pos v)).re < 0 := by
  obtain ⟨d, hd, h⟩ := N27_3Fin.straight_of hg hb
  obtain ⟨-, hS, -⟩ := h d hd le_rfl
  have h1 : ∀ᶠ v in 𝓝[<] t, v ∈ Ioo (t - d) t := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h1] with v hv
  have hvK : v ∈ Icc (t - d) (t + d) := ⟨hv.1.le, by linarith [hv.2]⟩
  obtain ⟨r, hr, he⟩ := hS.backward hvK hv.2
  rw [he]
  exact ⟨by simp, by simpa using hr⟩

/-! ### Half discs of a chart -/

/-- The closed half disc on the side `e` of the chart `g`, without the point. -/
def disc (g : Flattening) (e : Side) (r : ℝ) : Set ℂ :=
  g.F.symm '' {w : ℂ | w ∈ ball (0 : ℂ) r ∧ 0 ≤ -e.sign * w.im ∧ w ≠ 0}

theorem disc_preconnected (g : Flattening) (e : Side) (r : ℝ) : IsPreconnected (disc g e r) :=
  (N27_5Fin.side_preconnected e r).image _ g.F.symm.continuous.continuousOn

theorem mem_disc {g : Flattening} {e : Side} {r : ℝ} {z : ℂ} (h1 : ‖g.F z‖ < r)
    (h2 : z ∈ half g e) (h3 : g.F z ≠ 0) : z ∈ disc g e r :=
  ⟨g.F z, ⟨mem_ball_zero_iff.2 h1, h2, h3⟩, g.F.symm_apply_apply z⟩

theorem of_mem_disc {g : Flattening} {e : Side} {r : ℝ} {z : ℂ} (h : z ∈ disc g e r) :
    ‖g.F z‖ < r ∧ z ∈ half g e ∧ g.F z ≠ 0 := by
  obtain ⟨w, ⟨h1, h2, h3⟩, rfl⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [g.F.apply_symm_apply]; exact mem_ball_zero_iff.1 h1
  · change 0 ≤ -e.sign * (g.F (g.F.symm w)).im
    rw [g.F.apply_symm_apply]; exact h2
  · rw [g.F.apply_symm_apply]; exact h3

theorem notMem_disc {g : Flattening} {e : Side} {r : ℝ} {p : ℂ} (h0 : g.F p = 0) :
    p ∉ disc g e r := fun h => (of_mem_disc h).2.2 h0

theorem tail_disc {g : Flattening} {e : Side} {r : ℝ} {b : Passage} {t : ℝ} {p : ℂ}
    (hg : g.straight b t) (hb : b.localArc t) (hp : b.pos t = p) (hr : 0 < r) :
    ∀ᶠ v in 𝓝[<] t, b.pos v ∈ disc g e r := by
  have h0 : g.F p = 0 := hp ▸ hg.2.1
  filter_upwards [tail_straight hg hb,
    mem_nhdsWithin_of_mem_nhds (eventually_small g hb hp h0 hr)] with v hv hv'
  refine mem_disc hv' ?_ fun h => ?_
  · change 0 ≤ -e.sign * (g.F (b.pos v)).im
    rw [hv.1, mul_zero]
  · have := hv.2
    rw [h, Complex.zero_re] at this
    exact lt_irrefl _ this

/-! ### Addition -/

theorem gap_add {a b c : Passage} {k s t u d₁ d₂ d₃ : ℝ} {e : Side} {f g : Flattening}
    (hab : a.pairedAt b s t) (hbc : b.pairedAt c t u) (hf : f.straight a s)
    (hg : g.straight b t) (hb : f.fromSide e b t)
    (hc : ∀ᶠ v in 𝓝[<] u, 0 ≤ g.height e c v) (ha : ∀ᶠ v in 𝓝 s, 0 ≤ g.height e.opp a v)
    (h₁ : f.gap e a b k s t d₁) (h₂ : g.gap e b c k t u d₂) (h₃ : f.gap e a c k s u d₃) :
    d₃ = d₁ + d₂ := by
  set p := a.pos s with hp
  have hpb : b.pos t = p := hab.2.2.symm
  have hpc : c.pos u = p := hbc.2.2.symm.trans hpb
  have hf0 : f.F p = 0 := hf.2.1
  have hg0 : g.F p = 0 := hpb ▸ hg.2.1
  obtain ⟨r, hr, hside⟩ := side_lemma hab hf hg ha hb
  rw [opp_opp] at hside
  have h1 : disc g e r ⊆ half f e := fun z hz =>
    hside z (of_mem_disc hz).1 (of_mem_disc hz).2.1
  have h2 : disc g e r ⊆ half g e := fun z hz => (of_mem_disc hz).2.1
  obtain ⟨c₀, hc₀⟩ := theta_const hf.1 hg.1 hf0 hg0 (disc_preconnected g e r) h1 h2
    (notMem_disc hg0)
  have htb : ∀ᶠ v in 𝓝[<] t, b.pos v ∈ disc g e r := tail_disc hg hab.2.1 hpb hr
  have htc : ∀ᶠ v in 𝓝[<] u, c.pos v ∈ disc g e r := by
    filter_upwards [hc, eventually_ne hbc.2.1,
      mem_nhdsWithin_of_mem_nhds (eventually_small g hbc.2.1 hpc hg0 hr)] with v hv hne hsm
    refine mem_disc hsm hv fun h => hne ?_
    rw [hpc]
    exact g.F.injective (h.trans hg0.symm)
  have hac : a.pairedAt c s u := ⟨hab.1, hbc.2.1, hab.2.2.trans hbc.2.2⟩
  obtain ⟨m₁, n₁, ha₁, hb₁, e₁⟩ := gap_reads hab hf h₁
  obtain ⟨m₂, n₂, ha₂, hb₂, e₂⟩ := gap_reads hbc hg h₂
  obtain ⟨m₃, n₃, ha₃, hb₃, e₃⟩ := gap_reads hac hf h₃
  rw [hpb] at ha₂ hb₂
  have hm : m₁ = m₃ := reads_unique (ha₁ e) (ha₃ e)
  have k1 := reads_sub hb₁ (ha₂ e) htb hc₀
  have k2 := reads_sub hb₃ hb₂ htc hc₀
  have ht : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have k3 : (m₂ : ℝ) - n₁ = n₂ - n₃ := mul_left_cancel₀ ht (k1.symm.trans k2)
  have hn : (n₃ : ℝ) = n₂ - m₂ + n₁ := by linarith
  rw [e₁, e₂, e₃, ← hm]
  push_cast
  rw [hn]
  ring

/-! ### Reversal -/

theorem theta_real_neg {f : Flattening} {p z : ℂ} (e e₂ : Side) (hi : (f.F z).im = 0)
    (hr : (f.F z).re < 0) : thetaF f e p z = thetaF f e₂ p z := by
  have h : -f.F z = ((-(f.F z).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hi])
  unfold thetaF
  rw [h, halfArg_ofReal e (by linarith), halfArg_ofReal e₂ (by linarith)]

theorem theta_real_pos {f : Flattening} {p z : ℂ} (e e₂ : Side) (hi : (f.F z).im = 0)
    (hr : 0 < (f.F z).re) :
    thetaF f e p z - thetaF f e₂ p z = e.sign * π - e₂.sign * π := by
  have h : -f.F z = -(((f.F z).re : ℝ) : ℂ) := by
    refine congrArg Neg.neg (Complex.ext (by simp) (by simp [hi]))
  unfold thetaF
  rw [h, halfArg_neg_ofReal e hr, halfArg_neg_ofReal e₂ hr]
  ring

theorem re_ne_zero {w : ℂ} (h : w ≠ 0) (hi : w.im = 0) : w.re < 0 ∨ 0 < w.re :=
  lt_or_gt_of_ne fun h0 => h (Complex.ext h0 hi)

/-- A continuous real function without zero before the end of an interval, not negative at the
start, is not negative on the interval. -/
theorem nonneg_of_no_zero {h : ℝ → ℝ} (hc : Continuous h) {α β : ℝ} (h0 : 0 ≤ h α)
    (hz : ∀ x ∈ Ico α β, h x ≠ 0) (hβ : h β = 0) : ∀ x ∈ Icc α β, 0 ≤ h x := by
  intro x hx
  rcases hx.2.lt_or_eq with hxβ | rfl
  · have hα : α ∈ Ico α β := ⟨le_rfl, hx.1.trans_lt hxβ⟩
    have h1 : 0 < h α := lt_of_le_of_ne h0 (hz α hα).symm
    by_contra hcon
    obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hx.1 hc.continuousOn
      ⟨(not_le.1 hcon).le, h1.le⟩
    exact hz y ⟨hy.1, hy.2.trans_lt hxβ⟩ hy0
  · exact hβ.ge

theorem nonneg_of_no_zero_right {h : ℝ → ℝ} (hc : Continuous h) {α β : ℝ} (h0 : 0 ≤ h β)
    (hz : ∀ x ∈ Ioc α β, h x ≠ 0) (hα : h α = 0) : ∀ x ∈ Icc α β, 0 ≤ h x := by
  intro x hx
  have := nonneg_of_no_zero (h := fun y => h (-y)) (hc.comp continuous_neg) (α := -β) (β := -α)
    (by simpa using h0) (fun y hy => hz (-y) ⟨by linarith [hy.2], by linarith [hy.1]⟩)
    (by simpa using hα) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  simpa using this

theorem side_opp {a b : Passage} {k s t d d' : ℝ} {e e' : Side} {f g : Flattening}
    (hab : a.pairedAt b s t) (hf : f.straight a s) (hg : g.straight b t)
    (hb : f.fromSide e b t) (hb' : ∀ᶠ v in 𝓝 t, 0 ≤ f.height e b v)
    (ha : g.fromSide e' a s) (ha' : ∀ᶠ v in 𝓝 s, 0 ≤ g.height e' a v)
    (h : f.gap e a b k s t d) (h' : g.gap e' b a k t s d') :
    (e' = e.opp ∧ d' = -d) ∨ (e' = e ∧ d + d' = -e.sign * period k) := by
  set p := a.pos s with hp
  have hpb : b.pos t = p := hab.2.2.symm
  have hf0 : f.F p = 0 := hf.2.1
  have hg0 : g.F p = 0 := hpb ▸ hg.2.1
  have hba : b.pairedAt a t s := ⟨hab.2.1, hab.1, hab.2.2.symm⟩
  obtain ⟨r₁, hr₁, hs₁⟩ := side_lemma hab hf hg ha' hb
  obtain ⟨r₂, hr₂, hs₂⟩ := side_lemma hba hg hf hb' ha
  -- the constant on each of the two arcs
  obtain ⟨K, hK⟩ := theta_const (e := e) (e' := e'.opp) hf.1 hg.1 hf0 hg0
    (disc_preconnected g e'.opp r₁)
    (fun z hz => hs₁ z (of_mem_disc hz).1 (of_mem_disc hz).2.1)
    (fun z hz => (of_mem_disc hz).2.1) (notMem_disc hg0)
  obtain ⟨K', hK'⟩ := theta_const (e := e.opp) (e' := e') hf.1 hg.1 hf0 hg0
    (disc_preconnected f e.opp r₂) (fun z hz => (of_mem_disc hz).2.1)
    (fun z hz => hs₂ z (of_mem_disc hz).1 (of_mem_disc hz).2.1) (notMem_disc hf0)
  obtain ⟨m, n, hma, hnb, hd⟩ := gap_reads hab hf h
  obtain ⟨m', n', hmb, hna, hd'⟩ := gap_reads hba hg h'
  rw [hpb] at hmb hna
  have kb := reads_sub hnb (hmb e'.opp) (tail_disc hg hab.2.1 hpb hr₁) hK
  have ka := reads_sub (hma e.opp) hna (tail_disc hf hab.1 hp.symm hr₂) hK'
  have hsum : fullTurn * (d + d') = (K' - K) * period k := by
    rw [ka, kb, hd, hd']
    push_cast
    ring
  -- the two constants, compared along a half circle of the chart `f`
  obtain ⟨da, hda, hA⟩ := N27_3Fin.straight_of hf hab.1
  obtain ⟨db, hdb, hB⟩ := N27_3Fin.straight_of hg hab.2.1
  obtain ⟨εa, hεa, hεa'⟩ := Metric.mem_nhds_iff.1 ha'
  obtain ⟨εb, hεb, hεb'⟩ := Metric.mem_nhds_iff.1 hb'
  set δa := min da (εa / 2) with hδa
  set δb := min db (εb / 2) with hδb
  have hδa0 : 0 < δa := lt_min hda (by linarith)
  have hδb0 : 0 < δb := lt_min hdb (by linarith)
  obtain ⟨-, hSa, hca, -⟩ := hA δa hδa0 (min_le_left _ _)
  obtain ⟨-, hSb, hcb, -⟩ := hB δb hδb0 (min_le_left _ _)
  have hIa : ∀ v ∈ Icc (s - δa) (s + δa), a.pos v ∈ half g e' := fun v hv => hεa' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δa ≤ εa / 2 := min_le_right _ _
    constructor <;> linarith [hv.1, hv.2])
  have hIb : ∀ v ∈ Icc (t - δb) (t + δb), b.pos v ∈ half f e := fun v hv => hεb' (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : δb ≤ εb / 2 := min_le_right _ _
    constructor <;> linarith [hv.1, hv.2])
  have hsm : ∀ᶠ z in 𝓝 p, ‖g.F z‖ < r₁ := by
    have h1 : Tendsto g.F (𝓝 p) (𝓝 0) := hg0 ▸ g.F.continuous.tendsto p
    exact h1.norm.eventually (eventually_lt_nhds (by simpa using hr₁))
  have hbp : ∀ᶠ z in 𝓝 p, (g.F z).im = 0 → z ∈ b.pos '' Icc (t - δb) (t + δb) :=
    hpb ▸ hSb.on_arc hcb
  have hap : ∀ᶠ z in 𝓝 p, (f.F z).im = 0 → z ∈ a.pos '' Icc (s - δa) (s + δa) :=
    hSa.on_arc hca
  obtain ⟨ρ, hρ, hU⟩ := exists_ball f hf0 (hsm.and (hbp.and hap))
  set r := min ρ r₂ / 2 with hrdef
  have hr : 0 < r := by have := lt_min hρ hr₂; positivity
  have hrρ : r < ρ := by have := min_le_left ρ r₂; linarith
  have hrr : r < r₂ := by have := min_le_right ρ r₂; linarith
  let w : ℝ → ℂ := fun φ => ⟨-(r * Real.cos φ), -(e.sign * (r * Real.sin φ))⟩
  have hwc : Continuous w := by
    have e1 : w = fun φ => ((-(r * Real.cos φ) : ℝ) : ℂ) +
        ((-(e.sign * (r * Real.sin φ)) : ℝ) : ℂ) * Complex.I := by
      funext φ
      exact Complex.mk_eq_add_mul_I _ _
    rw [e1]
    fun_prop
  have hσ2 : e.sign * e.sign = 1 := by rcases sign_cases e with h | h <;> simp [h]
  have hwn : ∀ φ, ‖w φ‖ = r := by
    intro φ
    have h1 : ‖w φ‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [w]
      linear_combination (r ^ 2 * Real.sin φ ^ 2) * hσ2 + r ^ 2 * Real.sin_sq_add_cos_sq φ
    exact (sq_eq_sq₀ (norm_nonneg _) hr.le).1 h1
  set γ : ℝ → ℂ := fun φ => f.F.symm (w φ) with hγ
  have hγc : Continuous γ := f.F.symm.continuous.comp hwc
  have hFγ : ∀ φ, f.F (γ φ) = w φ := fun φ => f.F.apply_symm_apply _
  have hγU : ∀ φ, ‖g.F (γ φ)‖ < r₁ ∧
      ((g.F (γ φ)).im = 0 → γ φ ∈ b.pos '' Icc (t - δb) (t + δb)) ∧
      ((f.F (γ φ)).im = 0 → γ φ ∈ a.pos '' Icc (s - δa) (s + δa)) := fun φ =>
    hU _ (by rw [hFγ, hwn]; exact hrρ)
  have hγp : ∀ φ, γ φ ≠ p := fun φ hφ => by
    have h1 := hwn φ
    rw [← hFγ, hφ, hf0, norm_zero] at h1
    exact hr.ne h1
  have hγf : ∀ φ ∈ Icc 0 π, γ φ ∈ half f e := by
    intro φ hφ
    change 0 ≤ -e.sign * (f.F (γ φ)).im
    rw [hFγ]
    have h1 : -e.sign * (w φ).im = r * Real.sin φ := by
      simp only [w]
      linear_combination (r * Real.sin φ) * hσ2
    rw [h1]
    exact mul_nonneg hr.le (Real.sin_nonneg_of_mem_Icc hφ)
  set c : ℝ → ℝ := fun φ => thetaF f e p (γ φ) - thetaF g e' p (γ φ) with hcdef
  -- the ends of the half circle are on the arc `a`
  have hw0i : (f.F (γ 0)).im = 0 := by rw [hFγ]; simp [w]
  have hwπi : (f.F (γ π)).im = 0 := by rw [hFγ]; simp [w]
  have hw0r : (f.F (γ 0)).re < 0 := by rw [hFγ]; simpa [w] using hr
  have hwπr : 0 < (f.F (γ π)).re := by rw [hFγ]; simpa [w] using hr
  have hend : ∀ φ, (f.F (γ φ)).im = 0 → γ φ ∈ half g e' ∧ γ φ ∈ disc f e.opp r₂ := by
    intro φ hi
    obtain ⟨v, hv, hv'⟩ := (hγU φ).2.2 hi
    refine ⟨hv' ▸ hIa v hv, mem_disc (by rw [hFγ, hwn]; exact hrr) ?_ ?_⟩
    · change 0 ≤ -e.opp.sign * (f.F (γ φ)).im
      rw [hi, mul_zero]
    · rw [hFγ, ← norm_ne_zero_iff, hwn]
      exact hr.ne'
  have hc0 : c 0 = K' := by
    have h1 := hK' _ (hend 0 hw0i).2
    have h2 := theta_real_neg (p := p) e e.opp hw0i hw0r
    simp only [hcdef]
    linarith
  have hcπ : c π = K' + e.sign * (2 * π) := by
    have h1 := hK' _ (hend π hwπi).2
    have h2 := theta_real_pos (p := p) e e.opp hwπi hwπr
    rw [sign_opp] at h2
    simp only [hcdef]
    linarith
  have hcconst : ∀ α β : ℝ, α ≤ β → Icc α β ⊆ Icc 0 π → (∀ φ ∈ Icc α β, γ φ ∈ half g e') →
      c α = c β := by
    intro α β hαβ hsub hh
    have hS : IsPreconnected (γ '' Icc α β) := isPreconnected_Icc.image _ hγc.continuousOn
    obtain ⟨c₁, hc₁⟩ := theta_const (e := e) (e' := e') hf.1 hg.1 hf0 hg0 hS
      (by rintro z ⟨φ, hφ, rfl⟩; exact hγf φ (hsub hφ))
      (by rintro z ⟨φ, hφ, rfl⟩; exact hh φ hφ)
      (by rintro ⟨φ, -, h1⟩; exact hγp φ h1)
    simp only [hcdef]
    rw [hc₁ _ (mem_image_of_mem γ (left_mem_Icc.2 hαβ)),
      hc₁ _ (mem_image_of_mem γ (right_mem_Icc.2 hαβ))]
  set q : ℝ → ℝ := fun φ => -e'.sign * (g.F (γ φ)).im with hq
  have hqc : Continuous q := continuous_const.mul
    (Complex.continuous_im.comp (g.F.continuous.comp hγc))
  have hq0 : 0 ≤ q 0 := (hend 0 hw0i).1
  have hqπ : 0 ≤ q π := (hend π hwπi).1
  have hσ' : -e'.sign ≠ 0 := by rcases sign_cases e' with h | h <;> simp [h]
  have hqz : ∀ φ, q φ = 0 ↔ (g.F (γ φ)).im = 0 := fun φ => by
    simp only [hq, mul_eq_zero, hσ', false_or]
  -- where the half circle meets the arc `b`
  have hmeet : ∀ φ ∈ Icc 0 π, q φ = 0 → c φ = K ∨ c φ = K - e'.sign * (2 * π) := by
    intro φ hφ h0
    have hi := (hqz φ).1 h0
    have hne : g.F (γ φ) ≠ 0 := fun h1 => hγp φ (g.F.injective (h1.trans hg0.symm))
    have hmem : γ φ ∈ disc g e'.opp r₁ := by
      refine mem_disc (hγU φ).1 ?_ hne
      change 0 ≤ -e'.opp.sign * (g.F (γ φ)).im
      rw [hi, mul_zero]
    have h1 := hK _ hmem
    rcases re_ne_zero hne hi with h2 | h2
    · have h3 := theta_real_neg (p := p) e' e'.opp hi h2
      left; simp only [hcdef]; linarith
    · have h3 := theta_real_pos (p := p) e' e'.opp hi h2
      rw [sign_opp] at h3
      right; simp only [hcdef]; linarith
  have hπ := Real.pi_pos
  have hZne : (Icc 0 π ∩ {φ | q φ = 0}).Nonempty := by
    by_contra hZ
    have hno : ∀ φ ∈ Icc 0 π, q φ ≠ 0 := fun φ hφ h0 => hZ ⟨φ, hφ, h0⟩
    have hpos : ∀ φ ∈ Icc 0 π, γ φ ∈ half g e' := by
      intro φ hφ
      change 0 ≤ q φ
      by_contra hcon
      have h1 : 0 < q 0 := lt_of_le_of_ne hq0 (hno 0 ⟨le_rfl, hπ.le⟩).symm
      obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc' hφ.1 hqc.continuousOn
        ⟨(not_le.1 hcon).le, h1.le⟩
      exact hno y ⟨hy.1, hy.2.trans hφ.2⟩ hy0
    have h1 := hcconst 0 π hπ.le Subset.rfl hpos
    rw [hc0, hcπ] at h1
    rcases sign_cases e with h2 | h2 <;> rw [h2] at h1 <;> linarith
  have hZc : IsCompact (Icc 0 π ∩ {φ | q φ = 0}) :=
    isCompact_Icc.inter_right (isClosed_eq hqc continuous_const)
  have h1m := hZc.sInf_mem hZne
  have h2m := hZc.sSup_mem hZne
  set φ₁ := sInf (Icc 0 π ∩ {φ | q φ = 0}) with hφ₁
  set φ₂ := sSup (Icc 0 π ∩ {φ | q φ = 0}) with hφ₂
  have c1 : c φ₁ = K' := by
    have hno : ∀ x ∈ Ico 0 φ₁, q x ≠ 0 := fun x hx h0 =>
      not_lt.2 (csInf_le hZc.bddBelow ⟨⟨hx.1, hx.2.le.trans h1m.1.2⟩, h0⟩) hx.2
    have h1 := hcconst 0 φ₁ h1m.1.1 (Icc_subset_Icc le_rfl h1m.1.2)
      (nonneg_of_no_zero hqc hq0 hno h1m.2)
    rw [← h1, hc0]
  have c2 : c φ₂ = K' + e.sign * (2 * π) := by
    have hno : ∀ x ∈ Ioc φ₂ π, q x ≠ 0 := fun x hx h0 =>
      not_lt.2 (le_csSup hZc.bddAbove ⟨⟨h2m.1.1.trans hx.1.le, hx.2⟩, h0⟩) hx.1
    have h1 := hcconst φ₂ π h2m.1.2 (Icc_subset_Icc h2m.1.1 le_rfl)
      (nonneg_of_no_zero_right hqc hqπ hno h2m.2)
    rw [h1, hcπ]
  have m1 := hmeet φ₁ h1m.1 h1m.2
  have m2 := hmeet φ₂ h2m.1 h2m.2
  rw [c1] at m1
  rw [c2] at m2
  have ht : fullTurn ≠ 0 := by unfold fullTurn; positivity
  have hee : e' = e.opp ∨ e' = e := by cases e <;> cases e' <;> simp [Side.opp]
  rcases hee with rfl | rfl
  · left
    refine ⟨rfl, ?_⟩
    rw [sign_opp] at m1 m2
    have hKK : K' = K := by
      rcases sign_cases e with h2 | h2 <;> rw [h2] at m1 m2 <;>
        rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> linarith
    rw [hKK, sub_self, zero_mul] at hsum
    have := (mul_eq_zero.1 hsum).resolve_left ht
    linarith
  · right
    refine ⟨rfl, ?_⟩
    have hKK : K' - K = -e'.sign * fullTurn := by
      unfold fullTurn
      rcases sign_cases e' with h2 | h2 <;> rw [h2] at m1 m2 ⊢ <;>
        rcases m1 with m1 | m1 <;> rcases m2 with m2 | m2 <;> linarith
    refine mul_left_cancel₀ ht ?_
    rw [hsum, hKK]
    ring

/-! ### The order of the visits -/

/-- An arc that runs on the side `e` before its visit differs from the lift of the chart by one
number of turns. -/
theorem exists_reads {f : Flattening} {e : Side} {x : Passage} {v : ℝ} {p : ℂ}
    (hf : PairLift univ f.F f.L) (h0 : f.F p = 0) (hx : x.localArc v) (hp : x.pos v = p)
    (hs : ∀ᶠ u in 𝓝[<] v, x.pos u ∈ half f e) : ∃ N : ℤ, Reads f e p x v N := by
  obtain ⟨d, hd, -, hc, hi, hl⟩ := hx
  obtain ⟨l, hlv, hl'⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' (show v - d < v by linarith)).1
    (inter_mem hs (Ioo_mem_nhdsLT (show v - d < v by linarith)))
  have hlv' : l < v := hlv
  have hI : ∀ u ∈ Ioo l v, u ∈ Icc (v - d) (v + d) := fun u hu =>
    ⟨(hl' hu).2.1.le, by linarith [hu.2]⟩
  have hv : v ∈ Icc (v - d) (v + d) := ⟨by linarith, by linarith⟩
  have hne : ∀ u ∈ Ioo l v, x.pos u ≠ p := fun u hu h =>
    hu.2.ne (hi (hI u hu) hv (h.trans hp.symm))
  have harg : ∀ u ∈ Ioo l v, ArgOf (x.arg u v) (p - x.pos u) := fun u hu =>
    hp ▸ hl.2 (u, v) ⟨hI u hu, hv, hu.2⟩
  have hac : ContinuousOn (fun u => x.arg u v) (Ioo l v) :=
    hl.1.comp (f := fun u : ℝ => (u, v)) (by fun_prop) fun u hu => ⟨hI u hu, hv, hu.2⟩
  have htc : ContinuousOn (fun u => thetaF f e p (x.pos u)) (Ioo l v) := by
    refine (theta_contOn (e := e) (S := half f e \ {p}) hf h0 sdiff_subset (by simp)).comp
      (hc.mono hI) fun u hu => ?_
    exact ⟨(hl' hu).1, hne u hu⟩
  have hu₀ : (l + v) / 2 ∈ Ioo l v := by constructor <;> linarith
  obtain ⟨N, hN⟩ := N27_3Fin.argOf_diff (harg _ hu₀)
    (argOf_theta (e := e) hf h0 (hne _ hu₀))
  have key := N5_3LiftBase.arg_lifts_eqOn isPreconnected_Ioo (f := fun u => p - x.pos u)
    (a := fun u => x.arg u v) (b := fun u => thetaF f e p (x.pos u) + N * fullTurn)
    hac (htc.add continuousOn_const) harg
    (fun u hu => N27_3Fin.argOf_add_turn (argOf_theta hf h0 (hne u hu)) N) hu₀ (by linarith)
  have h1 : ∀ᶠ u in 𝓝[<] v, u ∈ Ioo l v := Ioo_mem_nhdsLT hlv'
  refine ⟨N, ?_⟩
  filter_upwards [h1] with u hu
  have := key hu
  simp only at this
  rw [this]
  ring

theorem gap_exists {f : Flattening} {e : Side} {a b : Passage} {s t : ℝ} (k : ℝ)
    (hab : a.pairedAt b s t) (hf : f.straight a s)
    (hs : ∀ᶠ u in 𝓝[<] t, b.pos u ∈ half f e) : ∃ d, f.gap e a b k s t d := by
  have hpb : b.pos t = a.pos s := hab.2.2.symm
  obtain ⟨n, hn⟩ := exists_reads hf.1 hf.2.1 hab.2.1 hpb hs
  obtain ⟨d, hd, m, hS, -, -, hm⟩ := arc_const hf hab.1
  refine ⟨_, m, n, ⟨?_, ?_⟩, rfl⟩
  · have h1 : ∀ᶠ u in 𝓝[>] s, u ∈ Ioo s (s + d) := Ioo_mem_nhdsGT (by linarith)
    filter_upwards [h1] with u hu
    exact hm s hS.mid u ⟨by linarith [hu.1], hu.2.le⟩ hu.1
  · filter_upwards [hn] with u hu
    unfold Flattening.angle
    unfold thetaF at hu
    rw [hpb]
    linarith

theorem onSide_transfer {f : Flattening} {e : Side} {a b : Passage} {s t : ℝ}
    (h : a.onSide b s t e) (hf : f.straight a s) : ∀ᶠ u in 𝓝 t, 0 ≤ f.height e b u := by
  obtain ⟨hab, g, hg, h1⟩ := h
  filter_upwards [h1, N27_3Fin.height_congr (b := b) hg hf hab e.opp] with u hu hu'
  rw [N27_3Fin.height_nonneg_iff] at hu ⊢
  rwa [← hu']

theorem visits_order {ι : Type*} [Finite ι] {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4)
    (a : ι → Passage) (s : ι → ℝ) (p : ℂ) (hp : ∀ i, (a i).pos (s i) = p)
    (harc : ∀ i, (a i).localArc (s i))
    (hrule : Pairwise fun i j => (a i).rule (a j) k (s i) (s j))
    (hout : Pairwise fun i j => ¬ (a i).matchedOut (a j) k (s i) (s j))
    (hlat : Pairwise fun i j => ∀ e d, (a i).signed (a j) k (s i) (s j) e d →
      ∃ n : ℤ, d = n * (period k / 2)) :
    ∃ h : ι → ℝ, Function.Injective h ∧ ∀ i j, h i < h j →
      h j - h i < k * lam k / 2 ∧
      (a i).signed (a j) k (s i) (s j) .right (h j - h i) ∧
      (a i).onSide (a j) (s i) (s j) .right ∧
      (a j).signed (a i) k (s j) (s i) .left (h i - h j) ∧
      (a j).onSide (a i) (s j) (s i) .left := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => 0, fun i => (hι.false i).elim, fun i => (hι.false i).elim⟩
  have hsq : 0 < Real.sqrt k := Real.sqrt_pos.2 hk.1
  have hsq2 : Real.sqrt k * Real.sqrt k = k := Real.mul_self_sqrt hk.1.le
  have hchi : 0 < chi k := by
    have h2 : Real.sqrt k < 2 := by nlinarith [hk.2]
    have h3 : chi k = (4 - k) / (2 * Real.sqrt k) := by
      change 2 / Real.sqrt k - Real.sqrt k / 2 = _
      field_simp
      rw [Real.sq_sqrt hk.1.le]
      ring
    rw [h3]
    exact div_pos (by linarith [hk.2]) (by positivity)
  have hlam : 2 * lam k - π * chi k = k * lam k / 2 := by
    change 2 * (π / Real.sqrt k) - π * (2 / Real.sqrt k - Real.sqrt k / 2) =
      k * (π / Real.sqrt k) / 2
    field_simp
    rw [Real.sq_sqrt hk.1.le]
    ring
  have hpair : ∀ i j, (a i).pairedAt (a j) (s i) (s j) := fun i j =>
    ⟨harc i, harc j, (hp i).trans (hp j).symm⟩
  have key : ∀ i j, i ≠ j → ∃ e d, (a i).signed (a j) k (s i) (s j) e d ∧ 0 < e.sign * d ∧
      e.sign * d < k * lam k / 2 ∧ (a i).onSide (a j) (s i) (s j) e := by
    intro i j hij
    obtain ⟨e, d, hs⟩ := (hrule hij).1
    obtain ⟨hmem, -, -, hzero, hon⟩ := (hrule hij).2.1 e d hs
    obtain ⟨n, hn⟩ := hlat hij e d hs
    have hP : period k / 2 = π * chi k := by unfold period; ring
    have hpc : 0 < π * chi k := mul_pos Real.pi_pos hchi
    have h0 : e.sign * d ≠ 0 := fun h => hout hij (hzero.1 h)
    have hpos : 0 < e.sign * d := by
      obtain ⟨σ, hσ⟩ : ∃ σ : ℤ, e.sign = σ := by
        cases e
        · exact ⟨-1, by simp [Side.sign]⟩
        · exact ⟨1, by simp [Side.sign]⟩
      have h1 : e.sign * d = ((σ * n : ℤ) : ℝ) * (π * chi k) := by
        rw [hσ, hn, hP]; push_cast; ring
      have h2 : (-1 : ℝ) < ((σ * n : ℤ) : ℝ) := by
        have h3 := hmem.1
        rw [h1, show -π * chi k = (-1) * (π * chi k) by ring] at h3
        exact lt_of_mul_lt_mul_right h3 hpc.le
      have h4 : -1 < σ * n := by exact_mod_cast h2
      have h5 : (0 : ℝ) ≤ e.sign * d := by
        rw [h1]
        have : (0 : ℤ) ≤ σ * n := by omega
        exact mul_nonneg (by exact_mod_cast this) hpc.le
      exact lt_of_le_of_ne h5 h0.symm
    exact ⟨e, d, hs, hpos, hlam ▸ hmem.2, (hon.1 hpos).1⟩
  choose! E D0 hsig hpos hlt hon using key
  have anti : ∀ i j, i ≠ j → E j i = (E i j).opp ∧ D0 j i = -D0 i j := by
    intro i j hij
    obtain ⟨-, f, hf, hfrom, hgap⟩ := hsig i j hij
    obtain ⟨-, g, hg, hfrom', hgap'⟩ := hsig j i hij.symm
    rcases side_opp (hpair i j) hf hg hfrom (onSide_transfer (hon i j hij) hf) hfrom'
      (onSide_transfer (hon j i hij.symm) hg) hgap hgap' with h | ⟨he, hd⟩
    · exact h
    · have h1 := hpos i j hij
      have h2 := hpos j i hij.symm
      rw [he] at h2
      have h3 : (E i j).sign * (D0 i j + D0 j i) = -period k := by
        rw [hd]
        rcases sign_cases (E i j) with h | h <;> rw [h] <;> ring
      have hP : 0 < period k := by unfold period; have := Real.pi_pos; positivity
      rw [mul_add] at h3
      linarith
  have chain : ∀ i j l, i ≠ j → j ≠ l → i ≠ l → E i j = .right → E j l = .right →
      E i l = .right ∧ D0 i l = D0 i j + D0 j l := by
    intro i j l hij hjl hil h1 h2
    obtain ⟨-, f, hf, hfrom, hgap⟩ := hsig i j hij
    obtain ⟨-, g, hg, hfrom', hgap'⟩ := hsig j l hjl
    rw [h1] at hfrom hgap
    rw [h2] at hfrom' hgap'
    have hji : E j i = Side.right.opp := by rw [(anti i j hij).1, h1]
    have hai : ∀ᶠ v in 𝓝 (s i), 0 ≤ g.height Side.right.opp (a i) v :=
      onSide_transfer (hji ▸ hon j i hij.symm) hg
    have hal : ∀ᶠ v in 𝓝 (s l), 0 ≤ g.height .right (a l) v :=
      onSide_transfer (h2 ▸ hon j l hjl) hg
    obtain ⟨r, hr, hside⟩ := side_lemma (hpair i j) hf hg hai hfrom
    rw [opp_opp] at hside
    have hg0 : g.F p = 0 := hp j ▸ hg.2.1
    have hlf : ∀ᶠ v in 𝓝 (s l), (a l).pos v ∈ half f .right := by
      filter_upwards [hal, eventually_small g (harc l) (hp l) hg0 hr] with v hv hv'
      exact hside _ hv' hv
    obtain ⟨d₃, hd₃⟩ := gap_exists (e := .right) k (hpair i l) hf
      (mem_nhdsWithin_of_mem_nhds hlf)
    have hE : E i l = .right := by
      rcases hE' : E i l with _ | _
      · obtain ⟨-, f', hf', hfrom'', -⟩ := hsig i l hil
        rw [hE'] at hfrom''
        have hc := N27_3Fin.height_congr (b := a l) hf' hf (hpair i l) .left
        obtain ⟨v, hv, hv1, hv2⟩ := (hfrom''.2.and_eventually
          (mem_nhdsWithin_of_mem_nhds (hc.and hlf))).exists
        have h3 := hv1.1 hv
        have h4 : 0 ≤ f.height .right (a l) v := hv2
        rw [show Side.left = Side.right.opp from rfl, N27_3Fin.height_opp] at h3
        linarith
      · rfl
    have h3f : f.fromSide .right (a l) (s l) := by
      obtain ⟨-, f', hf', hfrom'', -⟩ := hsig i l hil
      rw [hE] at hfrom''
      refine ⟨mem_nhdsWithin_of_mem_nhds hlf, ?_⟩
      have hc := N27_3Fin.height_congr (b := a l) hf' hf (hpair i l) .right
      exact (hfrom''.2.and_eventually (mem_nhdsWithin_of_mem_nhds hc)).mono
        fun v hv => hv.2.1 hv.1
    have hu := (N27_3.signed_unique (a := a i) (b := a l) ⟨hpair i l, f, hf, h3f, hd₃⟩
      (hsig i l hil)).2
    refine ⟨hE, ?_⟩
    rw [← hu]
    exact gap_add (hpair i j) (hpair j l) hf hg hfrom hfrom'.1 hai hgap hgap' hd₃
  set D : ι → ι → ℝ := fun i j => if i = j then 0 else D0 i j with hD
  have Dne : ∀ i j, i ≠ j → D i j = D0 i j := fun i j h => by simp [hD, h]
  have Dself : ∀ i, D i i = 0 := fun i => by simp [hD]
  have Danti : ∀ i j, D j i = -D i j := by
    intro i j
    by_cases h : i = j
    · subst h; rw [Dself, neg_zero]
    · rw [Dne i j h, Dne j i (Ne.symm h), (anti i j h).2]
  have tot : ∀ i j, i ≠ j → E i j = .right ∨ E j i = .right := by
    intro i j h
    rcases hE : E i j with _ | _
    · right
      rw [(anti i j h).1, hE]; rfl
    · exact Or.inl rfl
  have excl : ∀ i j, i ≠ j → E i j = .right → E j i = .right → False := by
    intro i j h h1 h2
    rw [(anti i j h).1, h1] at h2
    exact absurd h2 (by decide)
  have add : ∀ i j l, D i l = D i j + D j l := by
    intro i j l
    by_cases hij : i = j
    · subst hij; rw [Dself, zero_add]
    by_cases hjl : j = l
    · subst hjl; rw [Dself, add_zero]
    by_cases hil : i = l
    · subst hil; rw [Dself, Danti i j, add_neg_cancel]
    have ch : ∀ x y z, x ≠ y → y ≠ z → x ≠ z → E x y = .right → E y z = .right →
        E x z = .right ∧ D x z = D x y + D y z := fun x y z h1 h2 h3 h4 h5 => by
      rw [Dne x y h1, Dne y z h2, Dne x z h3]
      exact chain x y z h1 h2 h3 h4 h5
    have hji := Ne.symm hij
    have hlj := Ne.symm hjl
    have hli := Ne.symm hil
    have a1 := Danti i j
    have a2 := Danti j l
    have a3 := Danti i l
    rcases tot i j hij with h1 | h1 <;> rcases tot j l hjl with h2 | h2 <;>
      rcases tot i l hil with h3 | h3
    · exact (ch i j l hij hjl hil h1 h2).2
    · exact (excl i l hil (ch i j l hij hjl hil h1 h2).1 h3).elim
    · have := (ch i l j hil hlj hij h3 h2).2
      linarith
    · have := (ch l i j hli hij hlj h3 h1).2
      linarith
    · have := (ch j i l hji hil hjl h1 h3).2
      linarith
    · have := (ch j l i hjl hli hji h2 h3).2
      linarith
    · exact (excl i l hil h3 (ch l j i hlj hji hli h2 h1).1).elim
    · have := (ch l j i hlj hji hli h2 h1).2
      linarith
  have hdiff : ∀ i j, D i₀ j - D i₀ i = D i j := fun i j => by
    rw [add i₀ i j]; ring
  refine ⟨fun i => D i₀ i, fun i j h => ?_, fun i j h => ?_⟩
  · by_contra hij
    have h1 : D i j = 0 := by
      have h' : D i₀ i = D i₀ j := h
      rw [← hdiff, h', sub_self]
    rw [Dne i j hij] at h1
    have := hpos i j hij
    rw [h1, mul_zero] at this
    exact lt_irrefl _ this
  · have h0 : 0 < D i j := by
      have h' : D i₀ i < D i₀ j := h
      rw [← hdiff]; linarith
    have hij : i ≠ j := fun h1 => by
      rw [h1, Dself] at h0
      exact lt_irrefl _ h0
    have hE : E i j = .right := by
      rcases hE : E i j with _ | _
      · have h1 := hpos i j hij
        rw [hE, ← Dne i j hij] at h1
        simp only [Side.sign] at h1
        linarith
      · rfl
    have hE' : E j i = .left := by rw [(anti i j hij).1, hE]; rfl
    have e1 : D i₀ j - D i₀ i = D0 i j := by rw [hdiff, Dne i j hij]
    have e2 : D i₀ i - D i₀ j = D0 j i := by rw [hdiff, Dne j i hij.symm]
    change D i₀ j - D i₀ i < k * lam k / 2 ∧
      (a i).signed (a j) k (s i) (s j) .right (D i₀ j - D i₀ i) ∧
      (a i).onSide (a j) (s i) (s j) .right ∧
      (a j).signed (a i) k (s j) (s i) .left (D i₀ i - D i₀ j) ∧
      (a j).onSide (a i) (s j) (s i) .left
    rw [e1, e2]
    have h1 := hlt i j hij
    have h2 := hsig i j hij
    have h3 := hon i j hij
    have h4 := hsig j i hij.symm
    have h5 := hon j i hij.symm
    rw [hE] at h1 h2 h3
    rw [hE'] at h4 h5
    exact ⟨by simpa [Side.sign] using h1, h2, h3, h4, h5⟩

end MoT.Pf.S21_O2
