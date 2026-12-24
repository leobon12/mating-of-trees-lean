/-
Node 19.N19.4b, step (a): a chart of a block, read in logarithmic coordinates about a point of the half-plane
and about its image. Shared words of the pieces of `walk_arc`.
-/
import IGBlueprint.Geometry
import IGBlueprint.Lib.Koebe
import IGBlueprint.Lib.N32_1FinWi
import Mathlib.Analysis.Complex.RemovableSingularity

open Set Filter Topology Metric
open scoped ComplexConjugate Real

namespace MoT.Pf.S19_N19_4bA

open IGBlueprint

/-- The inverse of `w ↦ (w - z) / (w - conj z)`, as a map to the sphere: `0 ↦ z`, `1 ↦ ∞`. It carries the
closed unit disc to the closed half-plane. -/
noncomputable def unDisc (z ξ : ℂ) : Sph := if ξ = 1 then pole else pt ((z - ξ * conj z) / (1 - ξ))

/-- The closed left half-plane without the points which `f` sends to `∞`. -/
def dom (f : SphereMap) (z : ℂ) : Set ℂ := {ζ | ζ.re ≤ 0 ∧ f (unDisc z (Complex.exp ζ)) ≠ pole}

/-- The open left half-plane. -/
def left : Set ℂ := {ζ | ζ.re < 0}

/-- The open block `V`, in the logarithmic coordinate about `v`. -/
def logSet (V : Region) (v : ℂ) : Set ℂ := {ω | pt (Complex.exp ω + v) ∈ V}

/-- `F` is the chart `f` of `V` in logarithmic coordinates, about `z` at the source and `v = f z` at the target. -/
structure LogChart (f : SphereMap) (V : Region) (z v : ℂ) (F : ℂ → ℂ) : Prop where
  cont : ContinuousOn F (dom f z)
  eq : ∀ ζ ∈ dom f z, f (unDisc z (Complex.exp ζ)) = pt (Complex.exp (F ζ) + v)
  per : ∀ ζ ∈ dom f z, F (ζ + 2 * π * Complex.I) = F ζ + 2 * π * Complex.I
  bij : BijOn F left (logSet V v)
  isOpen : ∀ U ⊆ left, IsOpen U → IsOpen (F '' U)
  off : ∀ ζ ∈ dom f z, ζ.re = 0 → F ζ ∉ logSet V v
  /-- Near the point `z` the map `F` is a translation up to a small error. -/
  tip : ∃ c : ℂ, Tendsto (fun ζ => F ζ - ζ) (comap Complex.re atBot) (𝓝 c)

/-- `β` is a logarithmic lift about `z` of the curve `b` on the times `J`. -/
structure Lift (b : Curve) (z : ℂ) (J : Set ℝ) (β : ℝ → ℂ) : Prop where
  cont : ContinuousOn β J
  re_le : ∀ s ∈ J, (β s).re ≤ 0
  eq : ∀ s ∈ J, unDisc z (Complex.exp (β s)) = b.run s

/-! ## The map of the closed disc onto the closed half-plane -/

lemma im_pos_of_half {z : ℂ} (hz : pt z ∈ half) : 0 < z.im := by
  obtain ⟨w, hw, e⟩ := hz
  have : w = z := OnePoint.coe_injective e
  exact this ▸ hw

lemma unDisc_im (z ξ : ℂ) :
    ((z - ξ * conj z) / (1 - ξ)).im = (1 - Complex.normSq ξ) * z.im / Complex.normSq (1 - ξ) := by
  rw [Complex.div_im, ← sub_div]
  congr 1
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma sub_conj_ne {z : ℂ} (hz : 0 < z.im) : z - conj z ≠ 0 := fun h => by
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
  linarith

lemma unDisc_of_ne {z ξ : ℂ} (h : ξ ≠ 1) : unDisc z ξ = pt ((z - ξ * conj z) / (1 - ξ)) := if_neg h

lemma unDisc_one (z : ℂ) : unDisc z 1 = pole := if_pos rfl

lemma unDisc_zero (z : ℂ) : unDisc z 0 = pt z := by
  rw [unDisc_of_ne zero_ne_one]
  simp

lemma ne_one_of_mem_ball {ξ : ℂ} (h : ξ ∈ ball (0 : ℂ) 1) : ξ ≠ 1 := fun e => by
  simp [e] at h

lemma normSq_lt_one {ξ : ℂ} (h : ξ ∈ ball (0 : ℂ) 1) : Complex.normSq ξ < 1 := by
  rw [mem_ball_zero_iff] at h
  rw [Complex.normSq_eq_norm_sq]
  nlinarith [norm_nonneg ξ]

lemma unDisc_mem_half {z ξ : ℂ} (hz : 0 < z.im) (h : ξ ∈ ball (0 : ℂ) 1) : unDisc z ξ ∈ half := by
  rw [unDisc_of_ne (ne_one_of_mem_ball h)]
  refine ⟨_, ?_, rfl⟩
  change 0 < ((z - ξ * conj z) / (1 - ξ)).im
  rw [unDisc_im]
  exact div_pos (mul_pos (sub_pos.2 (normSq_lt_one h)) hz)
    (Complex.normSq_pos.2 (sub_ne_zero.2 (ne_one_of_mem_ball h).symm))

lemma unDisc_not_half {z ξ : ℂ} (h : ‖ξ‖ = 1) : unDisc z ξ ∉ half := by
  by_cases h1 : ξ = 1
  · rw [h1, unDisc_one]
    rintro ⟨w, -, e⟩
    exact OnePoint.coe_ne_infty w e
  · rw [unDisc_of_ne h1]
    intro hm
    have := im_pos_of_half hm
    rw [unDisc_im, Complex.normSq_eq_norm_sq, h] at this
    simp at this

/-- The inverse formula: a finite value of `unDisc z` gives back the point of the disc. -/
lemma unDisc_inv {z ξ : ℂ} (hz : 0 < z.im) (h : ξ ≠ 1) :
    ((z - ξ * conj z) / (1 - ξ) - z) / ((z - ξ * conj z) / (1 - ξ) - conj z) = ξ := by
  have h1 : 1 - ξ ≠ 0 := sub_ne_zero.2 h.symm
  have h2 := sub_conj_ne hz
  have a : (z - ξ * conj z) / (1 - ξ) - z = ξ * (z - conj z) / (1 - ξ) := by
    field_simp
    ring
  have b : (z - ξ * conj z) / (1 - ξ) - conj z = (z - conj z) / (1 - ξ) := by
    field_simp
    ring
  rw [a, b]
  field_simp

lemma unDisc_injective {z : ℂ} (hz : 0 < z.im) : Function.Injective (unDisc z) := by
  intro a b h
  by_cases ha : a = 1 <;> by_cases hb : b = 1
  · rw [ha, hb]
  · rw [ha, unDisc_one, unDisc_of_ne hb] at h
    exact absurd h.symm (OnePoint.coe_ne_infty _)
  · rw [hb, unDisc_one, unDisc_of_ne ha] at h
    exact absurd h (OnePoint.coe_ne_infty _)
  · rw [unDisc_of_ne ha, unDisc_of_ne hb] at h
    have e : (z - a * conj z) / (1 - a) = (z - b * conj z) / (1 - b) := OnePoint.coe_injective h
    rw [← unDisc_inv hz ha, ← unDisc_inv hz hb, e]

lemma continuous_unDisc {z : ℂ} (hz : 0 < z.im) : Continuous (unDisc z) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  by_cases h : ξ = 1
  · subst h
    rw [ContinuousAt, unDisc_one, ← nhdsNE_sup_pure (1 : ℂ), tendsto_sup]
    refine ⟨?_, by rw [tendsto_pure_left]; intro s hs; rw [unDisc_one]; exact mem_of_mem_nhds hs⟩
    have h1 : Tendsto (fun ξ : ℂ => 1 - ξ) (𝓝[≠] 1) (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Continuous fun ξ : ℂ => 1 - ξ := by fun_prop
        have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
        simpa using this
      · exact eventually_nhdsWithin_of_forall fun x hx => sub_ne_zero.2 (Ne.symm hx)
    have h2 : Tendsto (fun ξ : ℂ => ‖z - ξ * conj z‖) (𝓝[≠] 1) (𝓝 ‖z - conj z‖) := by
      have : Continuous fun ξ : ℂ => ‖z - ξ * conj z‖ := by fun_prop
      have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := {(1 : ℂ)}ᶜ))
      simpa using this
    have h3 : Tendsto (fun ξ : ℂ => ‖(z - ξ * conj z) / (1 - ξ)‖) (𝓝[≠] 1) atTop := by
      have := h2.pos_mul_atTop (norm_pos_iff.2 (sub_conj_ne hz))
        ((tendsto_norm_cobounded_atTop.comp (tendsto_inv₀_nhdsNE_zero (α := ℂ))).comp h1)
      refine this.congr fun ξ => ?_
      simp [div_eq_mul_inv]
    have h4 : Tendsto (fun ξ : ℂ => (z - ξ * conj z) / (1 - ξ)) (𝓝[≠] 1) (coclosedCompact ℂ) := by
      rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
      exact h3
    refine (OnePoint.tendsto_coe_infty.comp h4).congr' ?_
    exact eventually_nhdsWithin_of_forall fun x hx => (unDisc_of_ne hx).symm
  · have he : unDisc z =ᶠ[𝓝 ξ] fun x => pt ((z - x * conj z) / (1 - x)) := by
      filter_upwards [isOpen_ne.mem_nhds h] with x hx
      exact unDisc_of_ne hx
    refine ContinuousAt.congr ?_ he.symm
    refine OnePoint.continuous_coe.continuousAt.comp ?_
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 (Ne.symm h))

lemma mapsTo_unDisc {z : ℂ} (hz : 0 < z.im) : MapsTo (unDisc z) (closedBall 0 1) (closure half) := by
  have h : MapsTo (unDisc z) (ball 0 1) half := fun ξ hξ => unDisc_mem_half hz hξ
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact h.closure (continuous_unDisc hz)

lemma exists_unDisc_half {z : ℂ} (hz : 0 < z.im) {q : Sph} (hq : q ∈ half) :
    ∃ ξ ∈ ball (0 : ℂ) 1, unDisc z ξ = q := by
  obtain ⟨w, hw, rfl⟩ := hq
  have hw' : 0 < w.im := hw
  have h0 : w - conj z ≠ 0 := fun h => by
    have := congrArg Complex.im h
    simp only [Complex.sub_im, Complex.conj_im, Complex.zero_im] at this
    linarith
  have hlt : ‖(w - z) / (w - conj z)‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 h0)]
    refine (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
    nlinarith [mul_pos hw' hz]
  have hmem : (w - z) / (w - conj z) ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 hlt
  refine ⟨_, hmem, ?_⟩
  rw [unDisc_of_ne (ne_one_of_mem_ball hmem)]
  change pt _ = pt w
  congr 1
  have h1 := sub_ne_zero.2 (ne_one_of_mem_ball hmem).symm
  have h2 := sub_conj_ne hz
  have a : 1 - (w - z) / (w - conj z) = (z - conj z) / (w - conj z) := by
    field_simp
    ring
  have b : z - (w - z) / (w - conj z) * conj z = w * (z - conj z) / (w - conj z) := by
    field_simp
    ring
  rw [a, b]
  field_simp

/-! ## The chart in logarithmic coordinates -/

lemma continuousAt_value {q : Sph} (hq : q ≠ pole) : ContinuousAt value q := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
  exact OnePoint.continuousAt_coe.2 continuousAt_id

lemma pt_value' {q : Sph} (hq : q ≠ pole) : pt (value q) = q := by
  obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hq
  rfl

lemma exp_inj_near {a b : ℂ} (h : Complex.exp a = Complex.exp b) (hab : ‖a - b‖ < 2 * π) : a = b := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  have e : a - b = n * (2 * π * Complex.I) := by rw [hn]; ring
  have : ‖a - b‖ = |(n : ℝ)| * (2 * π) := by
    rw [e]
    simp [abs_of_pos Real.pi_pos]
  rw [this] at hab
  have h1 : |(n : ℝ)| < 1 := by
    by_contra hc
    push Not at hc
    exact absurd hab (not_lt.2 (le_mul_of_one_le_left Real.two_pi_pos.le hc))
  have h2 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
  rw [hn, h2]
  simp

open scoped Classical in
/-- Every chart of a block which does not contain `∞` has a logarithmic form. -/
theorem exists_logChart {f : SphereMap} {V : Region} {x y : Sph} (hf : ChordChart f V x y) (hV : pole ∉ V)
    {z v : ℂ} (hz : pt z ∈ half) (hv : f (pt z) = pt v) : ∃ F, LogChart f V z v F := by
  have hzi := im_pos_of_half hz
  obtain ⟨⟨⟨-, -, hbij, -, hdiff⟩, hcl⟩, -, -⟩ := hf
  set φ : ℂ → Sph := fun ξ => f (unDisc z ξ) with hφ
  have φcont : ContinuousOn φ (closedBall 0 1) :=
    hcl.comp (continuous_unDisc hzi).continuousOn (mapsTo_unDisc hzi)
  have φV : ∀ ξ ∈ ball (0 : ℂ) 1, φ ξ ∈ V := fun ξ hξ => hbij.mapsTo (unDisc_mem_half hzi hξ)
  have φfin : ∀ q : Sph, q ∈ V → q ≠ pole := fun q hq h => hV (h ▸ hq)
  have φinj : InjOn φ (ball 0 1) := fun a ha b hb h =>
    unDisc_injective hzi (hbij.injOn (unDisc_mem_half hzi ha) (unDisc_mem_half hzi hb) h)
  set G : ℂ → ℂ := fun ξ => value (φ ξ) - v with hG
  have Ginj : InjOn G (ball 0 1) := fun a ha b hb h => by
    have h1 : value (φ a) = value (φ b) := sub_left_injective h
    apply φinj ha hb
    rw [← pt_value' (φfin _ (φV a ha)), ← pt_value' (φfin _ (φV b hb)), h1]
  have Gd : DifferentiableOn ℂ G (ball 0 1) := by
    intro ξ hξ
    have h1 := ne_one_of_mem_ball hξ
    set w : ℂ → ℂ := fun a => (z - a * conj z) / (1 - a) with hw
    have wd : DifferentiableAt ℂ w ξ :=
      DifferentiableAt.div (by fun_prop) (by fun_prop) (sub_ne_zero.2 h1.symm)
    have hmem : pt (w ξ) ∈ half := by
      rw [hw, ← unDisc_of_ne h1]
      exact unDisc_mem_half hzi hξ
    have hfin : f (pt (w ξ)) ≠ pole := φfin _ (hbij.mapsTo hmem)
    have hd := ((hdiff _ hmem hfin).comp ξ wd).sub_const v
    refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ne.mem_nhds h1] with a ha
    simp only [hG, hφ, unDisc_of_ne ha]
    rfl
  have G0 : G 0 = 0 := by
    simp only [hG, hφ, unDisc_zero, hv]
    exact sub_self v
  have vV : pt v ∈ V := hv ▸ hbij.mapsTo hz
  -- the boundary is not mapped into the block
  have bdry : ∀ ξ : ℂ, ‖ξ‖ = 1 → φ ξ ∉ V := by
    intro ξ hξ h
    obtain ⟨p, hp, hpe⟩ := hbij.surjOn h
    obtain ⟨a, ha, rfl⟩ := exists_unDisc_half hzi hp
    have haξ : a ≠ ξ := fun e => by
      rw [e, mem_ball_zero_iff, hξ] at ha
      exact lt_irrefl _ ha
    set r : ℝ := min (dist a ξ / 2) ((1 - ‖a‖) / 2) with hr
    have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
    have r0 : 0 < r := lt_min (half_pos (dist_pos.2 haξ)) (half_pos (sub_pos.2 ha'))
    have rsub : ball a r ⊆ ball 0 1 := by
      refine ball_subset_ball' ?_
      rw [dist_zero_right]
      have := min_le_right (dist a ξ / 2) ((1 - ‖a‖) / 2)
      linarith
    have hopen : IsOpen (G '' ball a r) := by
      rcases (Gd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected
        with ⟨c, hc⟩ | h'
      · have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have h2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          norm_num
        have := Ginj h0 h2 ((hc 0 h0).trans (hc _ h2).symm)
        norm_num at this
      · exact h' _ rsub isOpen_ball
    have hGa : G a = value (φ ξ) - v := by
      simp only [hG, hφ]
      rw [show f (unDisc z a) = f (unDisc z ξ) from hpe]
    have htend : Tendsto G (𝓝[ball 0 1] ξ) (𝓝 (G a)) := by
      have hξc : ξ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hξ.le
      have h1 : Tendsto φ (𝓝[ball 0 1] ξ) (𝓝 (φ ξ)) :=
        (φcont ξ hξc).mono_left (nhdsWithin_mono _ ball_subset_closedBall)
      rw [hGa]
      exact ((continuousAt_value (φfin _ h)).tendsto.comp h1).sub_const v
    have hne : (𝓝[ball 0 1] ξ).NeBot := by
      refine mem_closure_iff_nhdsWithin_neBot.1 ?_
      rw [closure_ball (0 : ℂ) one_ne_zero]
      exact mem_closedBall_zero_iff.2 hξ.le
    have h1 : ∀ᶠ c in 𝓝[ball 0 1] ξ, G c ∈ G '' ball a r :=
      htend.eventually (hopen.mem_nhds (mem_image_of_mem G (mem_ball_self r0)))
    have h2 : ∀ᶠ c in 𝓝[ball 0 1] ξ, r < dist c a := by
      have : r < dist ξ a := by
        rw [dist_comm]
        have := min_le_left (dist a ξ / 2) ((1 - ‖a‖) / 2)
        have := dist_pos.2 haξ
        linarith
      exact nhdsWithin_le_nhds ((continuous_id.dist continuous_const).continuousAt.eventually (eventually_gt_nhds this))
    obtain ⟨c, ⟨⟨c', hc', e⟩, hc2⟩, hc3⟩ := ((h1.and h2).and self_mem_nhdsWithin).exists
    have := Ginj (rsub hc') hc3 e
    rw [this, mem_ball] at hc'
    exact lt_asymm hc' hc2
  -- a logarithm of `G ξ / ξ`
  set k : ℂ → ℂ := dslope G 0 with hk
  have kd : DifferentiableOn ℂ k (ball 0 1) := (Complex.differentiableOn_dslope (ball_mem_nhds (0 : ℂ) one_pos)).2 Gd
  have Gk : ∀ ξ, G ξ = ξ * k ξ := fun ξ => by
    have := sub_smul_dslope G 0 ξ
    rw [G0, sub_zero, sub_zero, smul_eq_mul] at this
    exact this.symm
  have k0 : ∀ ξ ∈ ball (0 : ℂ) 1, k ξ ≠ 0 := by
    intro ξ hξ h
    by_cases h0 : ξ = 0
    · rw [h0, hk, dslope_same] at h
      exact IGBlueprint.Lib.Koebe.deriv_ne_zero Gd Ginj (mem_ball_self one_pos) h
    · have : G ξ = G 0 := by rw [Gk, h, mul_zero, G0]
      exact h0 (Ginj hξ (mem_ball_self one_pos) this)
  obtain ⟨L, Lc, Le⟩ : ∃ L : ℂ → ℂ, ContinuousOn L (ball 0 1) ∧ ∀ ξ ∈ ball (0 : ℂ) 1, Complex.exp (L ξ) = k ξ := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
    have : LocallyPathConnectedSpace (ball (0 : ℂ) 1) := isOpen_ball.locallyPathConnectedSpace
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun a : ball (0 : ℂ) 1 => (⟨k a, k0 a a.2⟩ : {w : ℂ // w ≠ 0}),
        kd.continuousOn.domRestrict.subtype_mk _⟩ ⟨0, h0⟩ (Complex.log (k 0))
      (Subtype.ext (Complex.exp_log (k0 0 h0)))
    refine ⟨fun ξ => if h : ξ ∈ ball (0 : ℂ) 1 then F ⟨ξ, h⟩ else 0, ?_, fun ξ hξ => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine F.continuous.congr fun a => ?_
      simp only [domRestrict_apply, dite_eq_left a.2]
    · simp only [dite_eq_left hξ]
      exact congrArg Subtype.val (congrFun hF ⟨ξ, hξ⟩)
  -- the lift on the domain
  set h : ℂ → ℂ := fun ζ => G (Complex.exp ζ) with hh
  have expball : ∀ ζ : ℂ, ζ.re < 0 → Complex.exp ζ ∈ ball (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 hζ
  have expclosed : ∀ ζ : ℂ, ζ.re ≤ 0 → Complex.exp ζ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ => by
    rw [mem_closedBall_zero_iff, Complex.norm_exp]
    exact Real.exp_le_one_iff.2 hζ
  have leftdom : left ⊆ dom f z := fun ζ hζ => ⟨le_of_lt hζ, φfin _ (φV _ (expball ζ hζ))⟩
  have h0 : ∀ ζ ∈ dom f z, h ζ ≠ 0 := by
    intro ζ hζ e
    rcases hζ.1.lt_or_eq with hr | hr
    · have : h ζ = Complex.exp ζ * k (Complex.exp ζ) := Gk _
      exact mul_ne_zero (Complex.exp_ne_zero _) (k0 _ (expball ζ hr)) (this ▸ e)
    · have hn : ‖Complex.exp ζ‖ = 1 := by rw [Complex.norm_exp, hr, Real.exp_zero]
      apply bdry _ hn
      have e' : value (φ (Complex.exp ζ)) = v := sub_eq_zero.1 e
      have : φ (Complex.exp ζ) = pt v := by rw [← e', pt_value' (show φ (Complex.exp ζ) ≠ pole from hζ.2)]
      exact this ▸ vV
  have hcont : ContinuousOn h (dom f z) := by
    intro ζ hζ
    have h1 : ContinuousWithinAt (fun a => φ (Complex.exp a)) (dom f z) ζ := by
      exact ContinuousWithinAt.comp (g := φ) (f := Complex.exp) (t := closedBall (0 : ℂ) 1)
        (φcont _ (expclosed ζ hζ.1)) Complex.continuous_exp.continuousWithinAt fun a ha => expclosed a ha.1
    exact (ContinuousAt.comp_continuousWithinAt (g := value) (f := fun a => φ (Complex.exp a))
      (continuousAt_value (show φ (Complex.exp ζ) ≠ pole from hζ.2)) h1).sub_const v
  have hb : (-1 : ℂ) ∈ left := by
    change (-1 : ℂ).re < 0
    norm_num
  have star : ∀ (c : ℂ), c.re < 0 → ∀ (T : Set ℂ), Convex ℝ T → c ∈ T → StarConvex ℝ c (T ∩ dom f z) := by
    intro c hc T hT hcT d hd a b ha hb' hab
    refine ⟨hT hcT hd.1 ha hb' hab, ?_⟩
    rcases eq_or_lt_of_le ha with ha0 | ha0
    · have : b = 1 := by linarith
      simpa [← ha0, this] using hd.2
    · refine leftdom ?_
      change (a • c + b • d).re < 0
      simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      have := mul_neg_of_pos_of_neg ha0 hc
      have := mul_nonpos_of_nonneg_of_nonpos hb' hd.2.1
      linarith
  have : ContractibleSpace (dom f z) := by
    have := star (-1) hb univ convex_univ (mem_univ _)
    rw [univ_inter] at this
    exact this.contractibleSpace ⟨-1, leftdom hb⟩
  have : LocallyPathConnectedSpace (dom f z) := by
    refine LocallyPathConnectedSpace.of_bases (p := fun _ r => 0 < r)
      (s := fun (a : dom f z) r => (Subtype.val : dom f z → ℂ) ⁻¹' ball (a : ℂ) r)
      (fun a => nhds_subtype (dom f z) a ▸ nhds_basis_ball.comap _) fun a r hr => ?_
    have hc : ((a : ℂ) - (r / 2 : ℝ)).re < 0 := by
      rw [Complex.sub_re, Complex.ofReal_re]
      have := a.2.1
      linarith
    have hcb : (a : ℂ) - (r / 2 : ℝ) ∈ ball (a : ℂ) r := by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
    have h1 := (star _ hc (ball (a : ℂ) r) (convex_ball _ _) hcb).isPathConnected ⟨hcb, leftdom hc⟩
    have h2 : IsPathConnected ((Subtype.val : dom f z → ℂ) ⁻¹' (ball (a : ℂ) r ∩ dom f z)) :=
      h1.preimage_coe inter_subset_right
    rwa [preimage_inter, Subtype.coe_preimage_self, inter_univ] at h2
  obtain ⟨F, Fc, Fe⟩ : ∃ F : ℂ → ℂ, ContinuousOn F (dom f z) ∧ ∀ ζ ∈ dom f z, Complex.exp (F ζ) = h ζ := by
    have h1 : (-1 : ℂ) ∈ dom f z := leftdom hb
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun a : dom f z => (⟨h a, h0 a a.2⟩ : {w : ℂ // w ≠ 0}), hcont.domRestrict.subtype_mk _⟩ ⟨-1, h1⟩
      (Complex.log (h (-1))) (Subtype.ext (Complex.exp_log (h0 _ h1)))
    refine ⟨fun ζ => if hζ : ζ ∈ dom f z then F ⟨ζ, hζ⟩ else 0, ?_, fun ζ hζ => ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine F.continuous.congr fun a => ?_
      simp only [domRestrict_apply, dite_eq_left a.2]
    · simp only [dite_eq_left hζ]
      exact congrArg Subtype.val (congrFun hF ⟨ζ, hζ⟩)
  -- on the open half-plane the lift is `ζ + L (exp ζ)` up to a constant
  set d : ℂ := F (-1) - (-1) - L (Complex.exp (-1)) with hd
  have eexp : ∀ ζ ∈ left, Complex.exp (ζ + L (Complex.exp ζ)) = h ζ := fun ζ hζ => by
    rw [Complex.exp_add, Le _ (expball ζ hζ)]
    exact (Gk _).symm
  have ed : Complex.exp d = 1 := by
    rw [hd, sub_sub, Complex.exp_sub, Fe _ (leftdom hb), eexp _ hb, div_self (h0 _ (leftdom hb))]
  have lc : ContinuousOn (fun ζ => L (Complex.exp ζ)) left :=
    Lc.comp Complex.continuous_exp.continuousOn fun ζ hζ => expball ζ hζ
  have form : ∀ ζ ∈ left, F ζ = ζ + L (Complex.exp ζ) + d := by
    have : PreconnectedSpace left :=
      isPreconnected_iff_preconnectedSpace.1 (convex_halfSpace_re_lt 0).isPreconnected
    have := Complex.isCoveringMap_exp.eq_of_comp_eq (g₁ := fun a : left => F a)
      (g₂ := fun a : left => (a : ℂ) + L (Complex.exp a) + d) (Fc.mono leftdom).domRestrict
      ((continuous_subtype_val.add lc.domRestrict).add continuous_const)
      (funext fun a => Subtype.ext (show Complex.exp (F a) = Complex.exp ((a : ℂ) + L (Complex.exp a) + d) by
        rw [Complex.exp_add ((a : ℂ) + L (Complex.exp a)), ed, mul_one, eexp _ a.2, Fe _ (leftdom a.2)]))
      ⟨-1, hb⟩ (show F (-1) = -1 + L (Complex.exp (-1)) + d by rw [hd]; ring)
    intro ζ hζ
    exact congrFun this ⟨ζ, hζ⟩
  have per : ∀ ζ ∈ dom f z, F (ζ + 2 * π * Complex.I) = F ζ + 2 * π * Complex.I := by
    have mem : ∀ ζ ∈ dom f z, ζ + 2 * π * Complex.I ∈ dom f z := fun ζ hζ => by
      refine ⟨by simpa using hζ.1, ?_⟩
      rw [Complex.exp_periodic ζ]
      exact hζ.2
    have hper : ∀ ζ, h (ζ + 2 * π * Complex.I) = h ζ := fun ζ => by
      simp only [hh, Complex.exp_periodic ζ]
    have h1 : Continuous fun a : dom f z => F ((a : ℂ) + 2 * π * Complex.I) :=
      Fc.comp_continuous (continuous_subtype_val.add continuous_const) fun a => mem a a.2
    have h2 : Continuous fun a : dom f z => F a + 2 * π * Complex.I :=
      Fc.domRestrict.add continuous_const
    have hbase : F (-1 + 2 * π * Complex.I) = F (-1) + 2 * π * Complex.I := by
      have hb2 : (-1 + 2 * π * Complex.I : ℂ) ∈ left := by
        change (-1 + 2 * π * Complex.I : ℂ).re < 0
        simp
      rw [form _ hb2, form _ hb, Complex.exp_periodic (-1 : ℂ)]
      ring
    have := Complex.isCoveringMap_exp.eq_of_comp_eq h1 h2
      (funext fun a => Subtype.ext (show Complex.exp (F ((a : ℂ) + 2 * π * Complex.I)) =
          Complex.exp (F a + 2 * π * Complex.I) by
        rw [Fe _ (mem a a.2), hper, Complex.exp_periodic (F a), Fe _ a.2]))
      ⟨-1, leftdom hb⟩ hbase
    intro ζ hζ
    exact congrFun this ⟨ζ, hζ⟩
  have eqn : ∀ ζ ∈ dom f z, φ (Complex.exp ζ) = pt (Complex.exp (F ζ) + v) := fun ζ hζ => by
    rw [Fe ζ hζ]
    simp only [hh, hG, sub_add_cancel]
    exact (pt_value' (show φ (Complex.exp ζ) ≠ pole from hζ.2)).symm
  refine ⟨F, ⟨Fc, eqn, per, ⟨?_, ?_, ?_⟩, ?_, ?_, L 0 + d, ?_⟩⟩
  · intro ζ hζ
    change pt (Complex.exp (F ζ) + v) ∈ V
    rw [← eqn ζ (leftdom hζ)]
    exact φV _ (expball ζ hζ)
  · intro a ha b hb' hab
    have e : Complex.exp a = Complex.exp b := by
      refine φinj (expball a ha) (expball b hb') ?_
      rw [eqn a (leftdom ha), eqn b (leftdom hb'), hab]
    rw [form a ha, form b hb', e] at hab
    exact add_right_cancel (add_right_cancel hab)
  · intro ω hω
    obtain ⟨p, hp, hpe⟩ := hbij.surjOn (show pt (Complex.exp ω + v) ∈ V from hω)
    obtain ⟨ξ, hξ, rfl⟩ := exists_unDisc_half hzi hp
    have ξ0 : ξ ≠ 0 := fun e => by
      rw [e, unDisc_zero, hv] at hpe
      have : v = Complex.exp ω + v := OnePoint.coe_injective hpe
      exact Complex.exp_ne_zero ω (by simpa using this.symm)
    have hl : (Complex.log ξ).re < 0 := by
      rw [Complex.log_re]
      exact Real.log_neg (norm_pos_iff.2 ξ0) (mem_ball_zero_iff.1 hξ)
    have e1 : Complex.exp (F (Complex.log ξ)) = Complex.exp ω := by
      rw [Fe _ (leftdom hl)]
      simp only [hh, hG, hφ, Complex.exp_log ξ0, hpe]
      exact add_sub_cancel_right _ _
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 e1.symm
    have hm : Complex.log ξ + n * (2 * π * Complex.I) ∈ left := by
      change (Complex.log ξ + n * (2 * π * Complex.I)).re < 0
      simpa using hl
    refine ⟨_, hm, ?_⟩
    have e2 : Complex.exp (Complex.log ξ + n * (2 * π * Complex.I)) = Complex.exp (Complex.log ξ) :=
      Complex.exp_periodic.int_mul n _
    rw [hn, form _ hm, form _ hl, e2]
    ring
  · intro U hU hUo
    have hop : ∀ T ⊆ left, IsOpen T → IsOpen (h '' T) := by
      intro T hT hTo
      have h1 : h '' T = G '' (Complex.exp '' T) := by rw [image_image]
      have h2 : Complex.exp '' T ⊆ ball 0 1 := by
        rintro _ ⟨a, ha, rfl⟩
        exact expball a (hT ha)
      rw [h1]
      rcases (Gd.analyticOnNhd isOpen_ball).is_constant_or_isOpen (convex_ball (0 : ℂ) 1).isPreconnected
        with ⟨c, hc⟩ | h'
      · have a0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
        have a2 : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff]
          norm_num
        have := Ginj a0 a2 ((hc 0 a0).trans (hc _ a2).symm)
        norm_num at this
      · exact h' _ h2 (Complex.isOpenMap_exp T hTo)
    refine isOpen_iff_mem_nhds.2 ?_
    rintro ω ⟨a, ha, rfl⟩
    have lo : IsOpen left := isOpen_lt Complex.continuous_re continuous_const
    have U'o : IsOpen (U ∩ F ⁻¹' ball (F a) π) :=
      (Fc.mono (hU.trans leftdom)).isOpen_inter_preimage hUo isOpen_ball
    have h1 := hop _ (inter_subset_left.trans hU) U'o
    have h2 : IsOpen (ball (F a) π ∩ Complex.exp ⁻¹' (h '' (U ∩ F ⁻¹' ball (F a) π))) :=
      isOpen_ball.inter (h1.preimage Complex.continuous_exp)
    refine mem_of_superset (h2.mem_nhds ⟨mem_ball_self Real.pi_pos, a, ⟨ha, mem_ball_self Real.pi_pos⟩,
      (Fe a (leftdom (hU ha))).symm⟩) ?_
    rintro ω ⟨hω, b, ⟨hbU, hbW⟩, hbe⟩
    refine ⟨b, hbU, exp_inj_near (by rw [Fe b (leftdom (hU hbU)), hbe]) ?_⟩
    rw [← dist_eq_norm]
    have e1 : dist (F b) (F a) < π := hbW
    have e2 : dist ω (F a) < π := hω
    have := dist_triangle_right (F b) ω (F a)
    linarith
  · intro ζ hζ hr hm
    have hn : ‖Complex.exp ζ‖ = 1 := by rw [Complex.norm_exp, hr, Real.exp_zero]
    apply bdry _ hn
    rw [eqn ζ hζ]
    exact hm
  · have h1 : Tendsto (fun ζ => L (Complex.exp ζ) + d) (comap Complex.re atBot) (𝓝 (L 0 + d)) := by
      refine Tendsto.add_const d ?_
      exact ((Lc.continuousAt (ball_mem_nhds 0 one_pos)).tendsto).comp Complex.tendsto_exp_comap_re_atBot
    refine h1.congr' ?_
    filter_upwards [preimage_mem_comap (Iio_mem_atBot (0 : ℝ))] with ζ hζ
    rw [form ζ hζ]
    ring

/-! ## The lifts of the curve -/

open scoped Classical in
/-- The curve may stay at `z` during an interval of times `[u1, u2]`.  Before and after it has logarithmic lifts, which go
to `-∞` at the ends of that interval. -/
theorem exists_lift {b : Curve} {z : ℂ} {u1 u2 : ℝ} (hb : b.trace = closure half) (hz : pt z ∈ half)
    (u10 : 0 < u1) (u12 : u1 ≤ u2) (u21 : u2 < 1)
    (stay : ∀ s ∈ unitInterval, b.run s = pt z ↔ s ∈ Icc u1 u2) :
    ∃ β β' : ℝ → ℂ, Lift b z (Ico 0 u1) β ∧ Lift b z (Ioc u2 1) β' ∧
      Tendsto (fun s => (β s).re) (𝓝[<] u1) atBot ∧ Tendsto (fun s => (β' s).re) (𝓝[>] u2) atBot := by
  have hzi := im_pos_of_half hz
  have u11 : u1 ≤ 1 := u12.trans u21.le
  have u20 : 0 ≤ u2 := u10.le.trans u12
  -- the closed disc is homeomorphic to the closed half-plane
  set m : closedBall (0 : ℂ) 1 → closure half := fun a => ⟨unDisc z a, mapsTo_unDisc hzi a.2⟩ with hm
  have mc : Continuous m := ((continuous_unDisc hzi).comp continuous_subtype_val).subtype_mk _
  have mi : Function.Injective m := fun a c h => Subtype.ext (unDisc_injective hzi (congrArg Subtype.val h))
  have ms : Function.Surjective m := by
    rintro ⟨q, hq⟩
    have hK : IsClosed (unDisc z '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : ℂ) 1).image (continuous_unDisc hzi)).isClosed
    have hsub : half ⊆ unDisc z '' closedBall 0 1 := fun p hp => by
      obtain ⟨ξ, hξ, e⟩ := exists_unDisc_half hzi hp
      exact ⟨ξ, ball_subset_closedBall hξ, e⟩
    obtain ⟨ξ, hξ, e⟩ := closure_minimal hsub hK hq
    exact ⟨⟨ξ, hξ⟩, Subtype.ext e⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set E : closedBall (0 : ℂ) 1 ≃ₜ closure half :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective m ⟨mi, ms⟩) mc with hE
  have run_mem : ∀ s : ℝ, b.run (max 0 (min s 1)) ∈ closure half := fun s => by
    rw [← hb]
    exact mem_image_of_mem _ ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩
  set g : ℝ → ℂ := fun s => (E.symm ⟨b.run (max 0 (min s 1)), run_mem s⟩ : ℂ) with hg
  have gc : Continuous g := by
    refine continuous_subtype_val.comp (E.symm.continuous.comp (Continuous.subtype_mk ?_ _))
    exact (IGBlueprint.Lib.N32_1Fin.continuous_run b).comp (by fun_prop)
  have gd : ∀ s, unDisc z (g s) = b.run (max 0 (min s 1)) := fun s =>
    congrArg Subtype.val (E.apply_symm_apply ⟨b.run (max 0 (min s 1)), run_mem s⟩)
  have gle : ∀ s, ‖g s‖ ≤ 1 := fun s =>
    mem_closedBall_zero_iff.1 (E.symm ⟨b.run (max 0 (min s 1)), run_mem s⟩).2
  have clamp : ∀ s ∈ unitInterval, max 0 (min s 1) = s := fun s hs => by
    rw [min_eq_left hs.2, max_eq_right hs.1]
  have g0 : ∀ s ∈ unitInterval, s ∉ Icc u1 u2 → g s ≠ 0 := fun s hs hne e => by
    have h := gd s
    rw [e, unDisc_zero, clamp s hs] at h
    exact hne ((stay s hs).1 h.symm)
  have gu : ∀ u ∈ Icc u1 u2, g u = 0 := fun u hu => by
    have hu' : u ∈ unitInterval := ⟨u10.le.trans hu.1, hu.2.trans u21.le⟩
    apply unDisc_injective hzi
    rw [gd, unDisc_zero, clamp u hu', (stay u hu').2 hu]
  have key : ∀ (J : Set ℝ), Convex ℝ J → J.Nonempty → J ⊆ unitInterval → Disjoint J (Icc u1 u2) →
      ∃ β, Lift b z J β ∧ ∀ s ∈ J, (β s).re = Real.log ‖g s‖ := by
    intro J hJ hne hsub hdis
    have : ContractibleSpace J := hJ.contractibleSpace hne
    have : LocallyPathConnectedSpace J := hJ.locallyPathConnectedSpace
    have nz : ∀ a : J, g a ≠ 0 := fun a => g0 a (hsub a.2) (disjoint_left.1 hdis a.2)
    obtain ⟨p, hp⟩ := hne
    obtain ⟨F, ⟨-, hF⟩, -⟩ := Complex.isCoveringMap_exp.existsUnique_continuousMap_lifts
      ⟨fun a : J => (⟨g a, nz a⟩ : {w : ℂ // w ≠ 0}), (gc.comp continuous_subtype_val).subtype_mk _⟩ ⟨p, hp⟩
      (Complex.log (g p)) (Subtype.ext (Complex.exp_log (nz ⟨p, hp⟩)))
    set β : ℝ → ℂ := fun s => if h : s ∈ J then F ⟨s, h⟩ else 0 with hβ
    have be : ∀ s ∈ J, Complex.exp (β s) = g s := fun s hs => by
      simp only [hβ, dite_eq_left hs]
      exact congrArg Subtype.val (congrFun hF ⟨s, hs⟩)
    have bre : ∀ s ∈ J, (β s).re = Real.log ‖g s‖ := fun s hs => by
      rw [← be s hs, Complex.norm_exp, Real.log_exp]
    refine ⟨β, ⟨?_, fun s hs => ?_, fun s hs => ?_⟩, bre⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      refine F.continuous.congr fun a => ?_
      simp only [hβ, domRestrict_apply, dite_eq_left a.2]
    · rw [bre s hs]
      exact Real.log_nonpos (norm_nonneg _) (gle s)
    · rw [be s hs, gd, clamp s (hsub hs)]
  obtain ⟨β, hβ, rβ⟩ := key (Ico 0 u1) (convex_Ico 0 u1) ⟨0, le_rfl, u10⟩
    (fun s hs => ⟨hs.1, hs.2.le.trans u11⟩) (disjoint_left.2 fun _ h h' => (h.2.trans_le h'.1).false)
  obtain ⟨β', hβ', rβ'⟩ := key (Ioc u2 1) (convex_Ioc u2 1) ⟨1, u21, le_rfl⟩
    (fun s hs => ⟨u20.trans hs.1.le, hs.2⟩) (disjoint_left.2 fun _ h h' => (h'.2.trans_lt h.1).false)
  have lim : ∀ (u : ℝ), u ∈ Icc u1 u2 → ∀ T : Set ℝ, (∀ᶠ s in 𝓝[T] u, s ∈ unitInterval ∧ s ∉ Icc u1 u2) →
      Tendsto (fun s => Real.log ‖g s‖) (𝓝[T] u) atBot := by
    intro u hu T hT
    refine Real.tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have := (gc.norm.tendsto u).mono_left (nhdsWithin_le_nhds (s := T))
      simpa [gu u hu] using this
    · filter_upwards [hT] with s hs
      exact norm_pos_iff.2 (g0 s hs.1 hs.2)
  refine ⟨β, β', hβ, hβ', ?_, ?_⟩
  · have h1 : ∀ᶠ s in 𝓝[<] u1, s ∈ Ico 0 u1 := Ico_mem_nhdsLT u10
    refine (lim u1 (left_mem_Icc.2 u12) (Iio u1) (h1.mono fun s hs =>
      ⟨⟨hs.1, hs.2.le.trans u11⟩, fun h => (hs.2.trans_le h.1).false⟩)).congr' ?_
    exact h1.mono fun s hs => (rβ s hs).symm
  · have h1 : ∀ᶠ s in 𝓝[>] u2, s ∈ Ioc u2 1 := Ioc_mem_nhdsGT u21
    refine (lim u2 (right_mem_Icc.2 u12) (Ioi u2) (h1.mono fun s hs =>
      ⟨⟨u20.trans hs.1.le, hs.2⟩, fun h => (h.2.trans_lt hs.1).false⟩)).congr' ?_
    exact h1.mono fun s hs => (rβ' s hs).symm

/-! ## The lifted curve in the logarithmic chart -/

/-- A time at which the curve is mapped into the block is lifted into the open half-plane. -/
lemma lift_mem_left {f : SphereMap} {V : Region} {z v : ℂ} {F : ℂ → ℂ} (hF : LogChart f V z v F) (hV : pole ∉ V)
    {b : Curve} {J : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β) {s : ℝ} (hs : s ∈ J) (h : f (b.run s) ∈ V) :
    β s ∈ left := by
  refine lt_of_le_of_ne (hβ.re_le s hs) fun h0 => ?_
  have hd : β s ∈ dom f z := ⟨hβ.re_le s hs, by rw [hβ.eq s hs]; exact fun e => hV (e ▸ h)⟩
  apply hF.off _ hd h0
  change pt (Complex.exp (F (β s)) + v) ∈ V
  rw [← hF.eq _ hd, hβ.eq s hs]
  exact h

lemma lift_mem_dom {f : SphereMap} {z : ℂ} {b : Curve} {J : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β)
    (fin : ∀ s ∈ J, f (b.run s) ≠ pole) : MapsTo β J (dom f z) := fun s hs =>
  ⟨hβ.re_le s hs, by rw [hβ.eq s hs]; exact fin s hs⟩

lemma continuousOn_lift {f : SphereMap} {V : Region} {z v : ℂ} {F : ℂ → ℂ} (hF : LogChart f V z v F)
    {b : Curve} {J : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β) (fin : ∀ s ∈ J, f (b.run s) ≠ pole) :
    ContinuousOn (fun s => F (β s)) J :=
  hF.cont.comp hβ.cont (lift_mem_dom hβ fin)

lemma exp_lift {f : SphereMap} {V : Region} {z v : ℂ} {F : ℂ → ℂ} (hF : LogChart f V z v F)
    {b : Curve} {J : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β) (fin : ∀ s ∈ J, f (b.run s) ≠ pole) :
    ∀ s ∈ J, f (b.run s) = pt (Complex.exp (F (β s)) + v) := fun s hs => by
  rw [← hF.eq _ (lift_mem_dom hβ fin hs), hβ.eq s hs]

/-- The lifted curve is closed in the lifted block: a limit of its points which lies over the block is one of
its points.  The set of times `J` has to contain every time of its closure at which the curve is inside the
half-plane and away from `z`. -/
theorem closed_lift {f : SphereMap} {V : Region} {z v : ℂ} {F : ℂ → ℂ} (hF : LogChart f V z v F) (hV : pole ∉ V)
    (hz : pt z ∈ half) (maps : MapsTo f half V) {b : Curve} {J : Set ℝ} {β : ℝ → ℂ} (hβ : Lift b z J β)
    (hJ : J ⊆ unitInterval) (fin : ∀ s ∈ J, f (b.run s) ≠ pole)
    (ends : ∀ s ∈ closure J, b.run s ∈ half → b.run s ≠ pt z → s ∈ J) :
    ∀ a ∈ closure ((fun s => F (β s)) '' J), a ∈ logSet V v → a ∈ (fun s => F (β s)) '' J := by
  have hzi := im_pos_of_half hz
  intro a ha haV
  obtain ⟨ζ, hζ, rfl⟩ := hF.bij.surjOn haV
  have lo : IsOpen left := isOpen_lt Complex.continuous_re continuous_const
  have expball : ∀ x ∈ left, Complex.exp x ∈ ball (0 : ℂ) 1 := fun x hx => by
    rw [mem_ball_zero_iff, Complex.norm_exp]
    exact Real.exp_lt_one_iff.2 hx
  have key : ∀ n : ℕ, ∃ s ∈ J, β s ∈ ball ζ (1 / (n + 1)) := by
    intro n
    have r0 : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    have ho := hF.isOpen (left ∩ ball ζ (1 / (n + 1))) inter_subset_left (lo.inter isOpen_ball)
    obtain ⟨c, ⟨x, ⟨hx, hxb⟩, hxc⟩, s, hs, hsc⟩ :=
      mem_closure_iff.1 ha _ ho ⟨ζ, ⟨hζ, mem_ball_self r0⟩, rfl⟩
    have hsc' : F (β s) = F x := hsc.trans hxc.symm
    have hV' : f (b.run s) ∈ V := by
      rw [exp_lift hF hβ fin s hs, hsc']
      exact hF.bij.mapsTo hx
    have hl := lift_mem_left hF hV hβ hs hV'
    refine ⟨s, hs, ?_⟩
    rw [hF.bij.injOn hl hx hsc']
    exact hxb
  choose s hs hsb using key
  obtain ⟨t, -, φ, φmono, hφ⟩ := isCompact_Icc.tendsto_subseq (fun n => hJ (hs n))
  have tJ : t ∈ closure J := mem_closure_of_tendsto hφ (Eventually.of_forall fun n => hs _)
  have hβt : Tendsto (fun n => β (s (φ n))) atTop (𝓝 ζ) := by
    have h0 : Tendsto (fun n => β (s n)) atTop (𝓝 ζ) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg) (fun n => (mem_ball.1 (hsb n)).le)
        tendsto_one_div_add_atTop_nhds_zero_nat
    exact h0.comp φmono.tendsto_atTop
  have hbt : b.run t = unDisc z (Complex.exp ζ) := by
    have h1 : Tendsto (fun n => b.run (s (φ n))) atTop (𝓝 (b.run t)) :=
      ((IGBlueprint.Lib.N32_1Fin.continuous_run b).tendsto t).comp hφ
    have h2 : Tendsto (fun n => unDisc z (Complex.exp (β (s (φ n))))) atTop (𝓝 (unDisc z (Complex.exp ζ))) :=
      (((continuous_unDisc hzi).comp Complex.continuous_exp).tendsto ζ).comp hβt
    exact tendsto_nhds_unique h1 (h2.congr fun n => hβ.eq _ (hs _))
  have tmem : t ∈ J := by
    refine ends t tJ (hbt ▸ unDisc_mem_half hzi (expball ζ hζ)) fun e => ?_
    rw [hbt, ← unDisc_zero z] at e
    exact Complex.exp_ne_zero ζ (unDisc_injective hzi e)
  have h3 : Tendsto (fun n => β (s (φ n))) atTop (𝓝 (β t)) :=
    (hβ.cont t tmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφ, Eventually.of_forall fun n => hs _⟩)
  exact ⟨t, tmem, congrArg F (tendsto_nhds_unique h3 hβt)⟩

end MoT.Pf.S19_N19_4bA
