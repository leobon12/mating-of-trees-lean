import MoT.Num.N24_8Boundary

/-!
# 24.8: the order of the ends of two hosts on the circle

`arc_conn`: a round cap meets the circle in a connected set. `order_or`: if two hosts with the ends `(a₁, b₁)`, `(a₂, b₂)` have the same sides on the arc of `V`, then a host with the ends
`(a₁, b₂)` or a host with the ends `(a₂, b₁)` has these sides too (`Fits`). This host is constructed in `N24_8Mixed`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.Num.N24_8

variable {V : Set ℂ} {E E' E₁ E₂ : DiskHost}

theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := Complex.norm_exp_ofReal_mul_I t

theorem arc_conn (hV : RoundCap V) : IsPreconnected (V ∩ Metric.sphere 0 1) := by
  obtain ⟨c, r, hr, rfl⟩ := hV
  set u : ℂ := cis c.arg with hu
  have hu1 : ‖u‖ = 1 := norm_cis _
  have hcu : c = (‖c‖ : ℂ) * u := (Complex.norm_mul_exp_arg_mul_I c).symm
  have hd : ∀ t : ℝ, ‖cis t * u - c‖ ^ 2 = 1 + ‖c‖ ^ 2 - 2 * ‖c‖ * Real.cos t := fun t => by
    have h1 : cis t * u - c = (cis t - (‖c‖ : ℂ)) * u := by rw [sub_mul, ← hcu]
    rw [h1, norm_mul, hu1, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h2 : (cis t).re = Real.cos t := Complex.exp_ofReal_mul_I_re t
    have h3 : (cis t).im = Real.sin t := Complex.exp_ofReal_mul_I_im t
    rw [Complex.sub_re, Complex.sub_im, h2, h3, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [Real.sin_sq_add_cos_sq t]
  set S : Set ℝ := {t | t ∈ Icc (-π) π ∧ ‖cis t * u - c‖ < r} with hS
  have hord : S.OrdConnected := ⟨fun a ha b hb t ht => by
    refine ⟨⟨ha.1.1.trans ht.1, ht.2.trans hb.1.2⟩, ?_⟩
    have key : ∀ e ∈ S, |t| ≤ |e| → ‖cis t * u - c‖ < r := fun e he hte => by
      have h1 : Real.cos e ≤ Real.cos t := by
        rw [← Real.cos_abs e, ← Real.cos_abs t]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (abs_le.2 he.1) hte
      refine lt_of_le_of_lt (le_of_sq_le_sq ?_ (norm_nonneg _)) he.2
      rw [hd, hd]
      nlinarith [norm_nonneg c]
    rcases le_total 0 t with h0 | h0
    · exact key b hb (by rw [abs_of_nonneg h0, abs_of_nonneg (h0.trans ht.2)]; exact ht.2)
    · exact key a ha (by rw [abs_of_nonpos h0, abs_of_nonpos (ht.1.trans h0)]; linarith [ht.1])⟩
  have himg : Metric.ball c r ∩ Metric.closedBall 0 1 ∩ Metric.sphere 0 1 = (fun t => cis t * u) '' S := by
    ext w
    constructor
    · rintro ⟨⟨h1, -⟩, h2⟩
      have h3 : ‖w‖ = 1 := mem_sphere_zero_iff_norm.1 h2
      have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; norm_num)
      have h4 : cis (w / u).arg = w / u := by
        have := Complex.norm_mul_exp_arg_mul_I (w / u)
        rw [norm_div, h3, hu1, div_one, Complex.ofReal_one, one_mul] at this
        exact this
      have h5 : cis (w / u).arg * u = w := by rw [h4]; exact div_mul_cancel₀ _ hu0
      refine ⟨(w / u).arg, ⟨⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩, ?_⟩, h5⟩
      rw [h5]; exact mem_ball_iff_norm.1 h1
    · rintro ⟨t, ht, rfl⟩
      have h1 : ‖cis t * u‖ = 1 := by rw [norm_mul, norm_cis, hu1, one_mul]
      exact ⟨⟨mem_ball_iff_norm.2 ht.2, mem_closedBall_zero_iff.2 h1.le⟩, mem_sphere_zero_iff_norm.2 h1⟩
  rw [himg]
  refine hord.isPreconnected.image _ ?_
  unfold cis; fun_prop

/-- The end `b₂` at the coordinate `τ` of the view `A` of `E`: the arc of `V` is on the same side of `0` and of `τ`. -/
def Fits (E : DiskHost) (b : ℂ) (V : Set ℂ) (τ : ℝ) : Prop :=
  (E.f ∘ exchange) (realPt τ) = pt b ∧ ∀ v ∈ V ∩ Metric.sphere 0 1, ∀ y : ℝ, (E.f ∘ exchange) (realPt y) = pt v → 0 < y * (y - τ)

theorem endA (h : E.Valid) : (E.f ∘ exchange) pole = pt E.a := by show E.f (exchange pole) = _; rw [N59_2Fin.exchange_pole]; exact h.chart.1.2.1
theorem endB (h : E.Valid) : (E.f ∘ exchange) (pt 0) = pt E.b := by show E.f (exchange (pt 0)) = _; rw [N59_2Fin.exchange_zero]; exact h.chart.1.2.2

theorem pt_zero_eq : (pt 0 : Sph) = realPt 0 := (congrArg pt Complex.ofReal_zero).symm

/-- It is enough to know the side at one point. -/
theorem fits_of (h : E.Valid) (hV : RoundCap V) (ha : E.a ∉ V) (hb : E.b ∉ V) {b : ℂ} (hbV : b ∉ V) {τ : ℝ} (hτ : (E.f ∘ exchange) (realPt τ) = pt b) {v₀ : ℂ}
    (hv₀ : v₀ ∈ V ∩ Metric.sphere 0 1) {y₀ : ℝ} (hy₀ : (E.f ∘ exchange) (realPt y₀) = pt v₀) (h0 : 0 < y₀ * (y₀ - τ)) : Fits E b V τ := by
  have hA := viewA h
  refine ⟨hτ, ?_⟩
  set T : Set ℝ := {y | ∃ v ∈ V ∩ Metric.sphere 0 1, (E.f ∘ exchange) (realPt y) = pt v} with hT
  have hne : ∀ y ∈ T, y * (y - τ) ≠ 0 := by
    rintro y ⟨v, hv, e⟩ hz
    rcases mul_eq_zero.1 hz with hz | hz
    · rw [hz, ← pt_zero_eq, endB h] at e; exact hb ((OnePoint.coe_injective e : E.b = v) ▸ hv.1)
    · rw [sub_eq_zero.1 hz, hτ] at e; exact hbV ((OnePoint.coe_injective e : b = v) ▸ hv.1)
  have hpre : IsPreconnected T := by
    by_cases hall : ∀ v ∈ V ∩ Metric.sphere 0 1, ∃ y : ℝ, (E.f ∘ exchange) (realPt y) = pt v
    · choose! Y hY using hall
      have hTi : T = Y '' (V ∩ Metric.sphere 0 1) := by
        ext y; constructor
        · rintro ⟨v, hv, e⟩
          exact ⟨v, hv, N7_3Fin.realPt_inj (hA.inj (rc _) (rc _) ((hY v hv).trans e.symm))⟩
        · rintro ⟨v, hv, rfl⟩; exact ⟨v, hv, hY v hv⟩
      rw [hTi]
      refine (arc_conn hV).image _ fun v hv => ?_
      have h1 : Tendsto (fun v' => realPt (Y v')) (𝓝[V ∩ Metric.sphere 0 1] v) (𝓝 (realPt (Y v))) := by
        refine pre_tendsto half_compact hA.ext.2 hA.inj (Eventually.of_forall fun _ => rc _) (rc _) ?_
        rw [hY v hv]
        refine ((OnePoint.continuous_coe.tendsto v).mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with v' hv' using (hY v' hv').symm
      have h2 : Tendsto (fun v' => ((Y v' : ℝ) : ℂ)) (𝓝[V ∩ Metric.sphere 0 1] v) (𝓝 ((Y v : ℝ) : ℂ)) := OnePoint.isOpenEmbedding_coe.tendsto_nhds_iff.2 h1
      exact (Complex.continuous_re.tendsto _).comp h2
    · exfalso
      push Not at hall
      obtain ⟨v, hv, hn⟩ := hall
      obtain ⟨q, hq, e⟩ : ∃ q ∈ closure half, (E.f ∘ exchange) q = pt v := by
        have h1 : IsClosed ((E.f ∘ exchange) '' closure half) := (half_compact.image_of_continuousOn hA.ext.2).isClosed
        have h2 : closure (onSphere dWin) ⊆ (E.f ∘ exchange) '' closure half := closure_minimal (by rw [← hA.ext.1.2.2.1.image_eq]; exact image_mono subset_closure) h1
        refine h2 (image_closure_subset_closure_image OnePoint.continuous_coe ⟨v, ?_, rfl⟩)
        rw [dpts, closure_ball _ one_ne_zero]; exact Metric.sphere_subset_closedBall hv.2
      rcases N7_3Fin.closed_cases hq with h3 | h3 | ⟨y, h3⟩
      · obtain ⟨p, hp, e1⟩ := hA.ext.1.2.2.1.mapsTo h3
        rw [e] at e1
        rw [show p = v from OnePoint.coe_injective e1, dpts] at hp
        have h4 := mem_ball_zero_iff.1 hp
        rw [mem_sphere_zero_iff_norm.1 hv.2] at h4; exact lt_irrefl _ h4
      · rw [h3, endA h] at e; exact ha ((OnePoint.coe_injective e : E.a = v) ▸ hv.1)
      · exact hn y (h3 ▸ e)
  intro v hv y e
  have hy : y ∈ T := ⟨v, hv, e⟩
  have h1 := (hpre.image (fun y => y * (y - τ)) (by fun_prop)).ordConnected
  by_contra hn
  obtain ⟨y', hy', e'⟩ := h1.out (mem_image_of_mem _ hy) (mem_image_of_mem _ (show y₀ ∈ T from ⟨v₀, hv₀, hy₀⟩)) ⟨not_lt.1 hn, h0.le⟩
  exact hne y' hy' e'

/-! ### One of the two hosts has the same sides -/

theorem mob_real {a b p q : ℝ} (hd : 0 < a * q - b * p) (x : ℝ) :
    (p * x + q ≠ 0 → N59_2.mobiusSphere a b p q (realPt x) = realPt ((a * x + b) / (p * x + q))) ∧ (p * x + q = 0 → N59_2.mobiusSphere a b p q (realPt x) = pole) := by
  constructor
  · intro h
    have h1 : (p : ℂ) * (x : ℂ) + q ≠ 0 := by exact_mod_cast h
    show N59_2.mobiusSphere a b p q (pt (x : ℂ)) = _
    rw [N59_2.mobiusSphere_pt hd h1]
    unfold QuantumZipper.CA.realMobius
    show pt _ = pt _
    congr 1; push_cast; rfl
  · intro h
    have hp : p ≠ 0 := by
      rintro rfl
      have hq : q = 0 := by simpa using h
      rw [hq] at hd; simp at hd
    unfold N59_2.mobiusSphere
    rw [ite_eq_right hp]
    have h1 : (x : ℂ) + ((q / p : ℝ) : ℂ) = 0 := by
      have : x + q / p = 0 := by field_simp; linarith
      exact_mod_cast this
    show IGBlueprint.translate _ (dilation _ (exchange (pt ((x : ℂ) + ((q / p : ℝ) : ℂ))))) = pole
    rw [h1, N59_2Fin.exchange_zero]; rfl

theorem order_alg {a b p q x y : ℝ} (hd : 0 < a * q - b * p) (hxy : 0 < x * y) (he : p * x + q ≠ 0) (h : y * (p * x + q) = a * x + b) : 0 < q * (p * x + q) ∨ 0 < a * (p * x + q) := by
  by_contra hn
  push Not at hn
  obtain ⟨h1, h2⟩ := hn
  set e := p * x + q with hedef
  have he2 : 0 < e ^ 2 := by positivity
  have h3 : p * x * e = e ^ 2 - q * e := by rw [hedef]; ring
  have h4 : b * x * e = x * y * e ^ 2 - a * e * x ^ 2 := by
    have : b = y * e - a * x := by linarith
    rw [this]; ring
  have hx2 : 0 < x ^ 2 := by
    have : x ≠ 0 := by rintro rfl; simp at hxy
    positivity
  have h5 : (-(q * e)) * (-(a * e * x ^ 2)) ≤ (p * x * e) * (b * x * e) := by
    rw [h3, h4]
    refine mul_le_mul (by linarith) (by nlinarith [mul_pos hxy he2]) (by nlinarith) (by nlinarith)
  have h6 : (a * q - b * p) * (x ^ 2 * e ^ 2) ≤ 0 := by nlinarith
  nlinarith [mul_pos hd (mul_pos hx2 he2)]

theorem order_or (h₁ : E₁.Valid) (h₂ : E₂.Valid) (hV : RoundCap V) (a₁ : E₁.a ∉ V) (b₁ : E₁.b ∉ V) (a₂ : E₂.a ∉ V) (b₂ : E₂.b ∉ V) (hs : SideV E₁.f E₂.f V)
    (hne : (V ∩ Metric.sphere 0 1).Nonempty) : (∃ τ, Fits E₁ E₂.b V τ) ∨ ∃ τ, Fits E₂ E₁.b V τ := by
  obtain ⟨v₀, hv₀⟩ := hne
  have v₁ := viewA h₁; have v₂ := viewA h₂
  obtain ⟨a, b, p, q, hd, hM⟩ := mob_of v₁ v₂
  obtain ⟨σ, y, x, hy, hx, ey, ex⟩ := side_A hs v₀ hv₀
  have hxy : 0 < x * y := by
    have h1 : 0 < σ.sign * y := hy
    have h2 : 0 < σ.sign * x := hx
    have h3 : σ.sign * σ.sign = 1 := by cases σ <;> simp [Side.sign]
    nlinarith [mul_pos h1 h2]
  have hm := N59_2.mobiusSphere_bijOn_closure hd
  have h1 : N59_2.mobiusSphere a b p q (realPt x) = realPt y := v₁.inj (hm.mapsTo (rc x)) (rc y) (by rw [← hM _ (rc x), ex, ey])
  have he : p * x + q ≠ 0 := fun h => by
    rw [(mob_real hd x).2 h] at h1; exact OnePoint.coe_ne_infty _ h1.symm
  have h2 : y * (p * x + q) = a * x + b := by
    rw [(mob_real hd x).1 he] at h1
    rw [← N7_3Fin.realPt_inj h1]; exact div_mul_cancel₀ _ he
  rcases order_alg hd hxy he h2 with h3 | h3
  · left
    have hq : q ≠ 0 := by rintro rfl; simp at h3
    refine ⟨b / q, fits_of h₁ hV a₁ b₁ b₂ ?_ hv₀ ey ?_⟩
    · have h4 := (mob_real hd 0).1 (by rw [mul_zero, zero_add]; exact hq)
      rw [mul_zero, zero_add, mul_zero, zero_add] at h4
      rw [← h4, ← hM _ (rc 0), ← pt_zero_eq]; exact endB h₂
    · have h4 : y * (y - b / q) = x * y * (a * q - b * p) / (q * (p * x + q)) := by
        have h6 : y - b / q = x * (a * q - b * p) / (q * (p * x + q)) := by
          rw [eq_div_iff (mul_ne_zero hq he)]
          have h7 : (y - b / q) * (q * (p * x + q)) = (q * y - b) * (p * x + q) := by
            rw [← mul_assoc, sub_mul, div_mul_cancel₀ _ hq, mul_comm y q]
          rw [h7]; linear_combination q * h2
        rw [h6]; ring
      rw [h4]; exact div_pos (mul_pos hxy hd) h3
  · right
    have ha : a ≠ 0 := by rintro rfl; simp at h3
    refine ⟨-b / a, fits_of h₂ hV a₂ b₂ b₁ ?_ hv₀ ex ?_⟩
    · have h4 : p * (-b / a) + q ≠ 0 := by
        have : p * (-b / a) + q = (a * q - b * p) / a := by field_simp; ring
        rw [this]; exact div_ne_zero hd.ne' ha
      have h5 := (mob_real hd (-b / a)).1 h4
      rw [show a * (-b / a) + b = 0 by field_simp; ring, zero_div] at h5
      rw [hM _ (rc _), h5, ← pt_zero_eq]; exact endB h₁
    · have h4 : x * (x - -b / a) = x * y * (a * (p * x + q)) / a ^ 2 := by
        have h5 : x - -b / a = (a * x + b) / a := by field_simp; ring
        rw [h5, ← h2]; field_simp
      rw [h4]; positivity

end MoT.Num.N24_8
