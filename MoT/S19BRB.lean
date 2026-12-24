import MoT.S19BRBC
import MoT.S19BRBD
import MoT.S17BS

/-!
# 19.N19.7, two consequences of Theorem 19.3

`S19BRB.n19_7_moves`: the pair of net lengths under a constant, a reversal, a similarity. `S19BRB.n19_7_reroot`: the pair of the re-rooted field and curve.
Both have exactly the types in `SkB.lean`.

Through the proved `Pf.S17_N17_3.quantum_clock` also `Anc.anc_3_1`, `anc_3_text_fields`, `anc_4_text_decay`, `anc_4_text_level`, `GEN.exists_latC`.

The proof of the re-rooting: by 17.N17.6 the re-rooted pair is `s` times a new coupling with the path `Z'`. The factor `s` is random, so the walks are
carried over by `S26TRA.walks_of_eqv`. For almost all pairs of times the differences of `Z'` and of `Z(τ + ·)` are the same net length
(`netLen_sub`); by continuity `Z' = Z(τ + ·) - Z(τ)`. No measurability in the start is needed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BRB

open MoT.Sfc IGBlueprint.Lib MoT.S26TRA MoT.Pf.S17_N17_2 MoT.Pf.S17_N17_2b

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem qmp_mul {κ : ℝ} (hκ : κ ≠ 0) : Measure.QuasiMeasurePreserving (fun t : ℝ => κ * t) volume volume :=
  ⟨measurable_const_mul κ, by rw [Real.map_volume_mul_left hκ]; exact Measure.smul_absolutelyContinuous⟩

theorem qmp_neg : Measure.QuasiMeasurePreserving (fun t : ℝ => -t) volume volume :=
  (Measure.measurePreserving_neg volume).quasiMeasurePreserving

theorem qmp_add (a : ℝ) : Measure.QuasiMeasurePreserving (fun t : ℝ => a + t) volume volume :=
  (measurePreserving_add_left volume a).quasiMeasurePreserving

theorem ae_good1 (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) :
    ∀ᵐ x ∂P, ∀ᵐ t : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ t ∈ S ∧ GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x)) S := by
  filter_upwards [ae_good2 hγ hC] with x hx
  filter_upwards [hx] with s hs
  obtain ⟨t, S, h0, h1, -, hG⟩ := hs.exists
  exact ⟨S, h0, h1, hG⟩

/-- **19.N19.7, the pair under the other moves of the setting.** -/
theorem n19_7_moves : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (b : ℝ) (m : ℂ) (hm : m ≠ 0),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      Continuous Z ∧ Z 0 = 0 ∧
        lengthPair γ (shift (h x) b) (quantumCurve γ (shift (h x) b) (ξ x)) =
          (fun u => Real.exp (γ * b / 2) • Z (Real.exp (-(γ * b)) * u)) ∧
        lengthPair γ (h x) (retime η fun u => -u) = (fun u => (Z (-u)).swap) ∧
        lengthPair γ (similar γ m (h x, η)).1 (similar γ m (h x, η)).2 = Z := by
  intro Ω _ γ hγ P h ξ hC b m hm
  have := hC.prob
  have hk : flowing (γ ^ 2) := flowing_sq hγ
  have hrev : ∀ᵐ c ∂curveLaw γ, Rev (γ ^ 2) c := walks_reverse γ hγ
  have hmd : ∀ᵐ c ∂curveLaw γ, c ∈ Md := ae_md hk
  have hdil : ∀ᵐ c ∂curveLaw γ, Dil (γ ^ 2) m c := by
    filter_upwards [hmd, walks_dilate γ hγ m hm] with c h1 h2 using ⟨h1, h2⟩
  obtain ⟨_, _, _, _, _, _, _, hsh⟩ := MoT.S17BS.n17_7_check γ hγ P h ξ hC (fun _ => b) aemeasurable_const (indepFun_const_left _ _)
  filter_upwards [hsh, ae_path hγ hC, ae_good1 hγ hC, ae_clockable hγ hC, ae_time0 hγ hC hrev, ae_fix hγ hC 0 hrev, ae_time0 hγ hC hdil,
    ae_fix hγ hC 0 hdil] with x h1 h2 h3 h4 r1 r0 d1 d0
  have h1 := h1.1
  obtain ⟨⟨hZ, hI⟩, hZ0⟩ := h2
  dsimp only
  set η := quantumCurve γ (h x) (ξ x) with hη
  set Z := lengthPair γ (h x) η with hZd
  refine ⟨hZ, hZ0, lengthPair_eq ⟨?_, ?_⟩, lengthPair_eq ⟨?_, ?_⟩, lengthPair_eq ⟨hZ, ?_⟩⟩
  · exact (hZ.comp (continuous_const.mul continuous_id)).const_smul (Real.exp (γ * b / 2))
  · have hκ : 0 < Real.exp (-(γ * b)) := Real.exp_pos _
    have hq := qmp_mul hκ.ne'
    filter_upwards [hq.ae hI, hq.ae h3] with t a1 a2 i
    obtain ⟨S, h0S, htS, hG⟩ := a2
    have w : ∀ u, walk (γ ^ 2) (quantumCurve γ (shift (h x) b) (ξ x)) u i = walk (γ ^ 2) η (Real.exp (-(γ * b)) * u) i := fun u => by
      rw [h1]; exact walk_rt (γ ^ 2) (OrderIso.mulLeft₀ _ hκ) u (h4 _) i
    have e1 : increment γ (shift (h x) b) (quantumCurve γ (shift (h x) b) (ξ x)) i 0 t =
        increment γ (shift (h x) b) η i 0 (Real.exp (-(γ * b)) * t) := by
      unfold increment; rw [w, w, mul_zero]
    rw [e1, increment_shift hG h0S htS, ← a1 i]
    cases i <;> rfl
  · exact continuous_swap.comp (hZ.comp continuous_neg)
  · filter_upwards [qmp_neg.ae hI, qmp_neg.ae r1] with t a1 a2 i
    have w0 : walk (γ ^ 2) (retime η fun u => -u) 0 i = walk (γ ^ 2) η 0 i.opp := by
      rw [walk_neg (h4 _) (by rw [neg_zero]; exact r0), neg_zero]
    have e1 : increment γ (h x) (retime η fun u => -u) i 0 t = increment γ (h x) η i.opp 0 (-t) := by
      unfold increment; rw [w0, walk_neg (h4 _) a2]
    rw [e1, ← a1 i.opp]
    cases i <;> rfl
  · filter_upwards [hI, h3, d1] with t a1 a2 a3 i
    obtain ⟨S, h0S, htS, hG⟩ := a2
    have e : (similar γ m (h x, η)).1 = chg γ ⊤ (fn m⁻¹ (ib m 0)) (h x) := by
      show chg γ ⊤ _ _ = chg γ ⊤ _ _
      congr 1; funext z; simp [fn, ib]
    rw [a1 i, e]
    exact (increment_af hm hG h0S htS i (walk_dil hm (h4 _) d0 i) (walk_dil hm (h4 _) a3 i)).symm

/-- The original field, from the re-rooted one and its dilation. -/
theorem field_back {γ s : ℝ} (hs : 0 < s) (w : ℂ) {g g' : PlaneField} (H : chg γ ⊤ (fun z => z + w) g = chg γ ⊤ (fun z => (s : ℂ)⁻¹ * z) g') :
    g = chg γ ⊤ (fn (s : ℂ)⁻¹ (ib s w)) g' := by
  have hs0 := inv_ne_zero (ne_of hs)
  have e1 : (fun z : ℂ => z + w) = fn 1 w := funext fun z => by simp [fn]
  have e2 : (fun z : ℂ => (s : ℂ)⁻¹ * z) = fn (s : ℂ)⁻¹ 0 := funext fun z => by simp [fn]
  rw [e1, e2] at H
  have h1 := congrArg (chg γ ⊤ (fn 1 (-w))) H
  rw [chg_comp γ (conf_fn one_ne_zero) (conf_fn one_ne_zero), chg_comp γ (conf_fn hs0) (conf_fn one_ne_zero), fn_fn, fn_fn] at h1
  have e3 : fn (1 * 1) (1 * -w + w) = id := funext fun z => by simp [fn]
  have e4 : fn ((s : ℂ)⁻¹ * 1) ((s : ℂ)⁻¹ * -w + 0) = fn (s : ℂ)⁻¹ (ib s w) := by
    rw [mul_one, add_zero, ib, mul_neg]
  rwa [e3, e4, chg_id] at h1

/-- **19.N19.7, re-rooting the pair.** -/
theorem n19_7_reroot : ∀ {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (hC : Coupled γ P h ξ)
    (τ : Ω → ℝ) (hτ : AEMeasurable τ P) (hi : IndepFun τ (fun x => (h x, ξ x)) P) (t : ℝ),
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let Z := lengthPair γ (h x) η
      (∀ i, increment γ (h x) η i (τ x) (τ x + t) = coord i (Z (τ x + t) - Z (τ x))) ∧
        lengthPair γ (rerootField γ (h x) η (τ x)) (reroot η (τ x)) = fun u => Z (τ x + u) - Z (τ x) := by
  intro Ω _ γ hγ P h ξ hC τ hτ hi t
  have := hC.prob
  have hE := ae_eqv hγ
  obtain ⟨h', ξ', s, hC', -, hs, -, H⟩ := MoT.S17BR.n17_6_check γ hγ P h ξ hC τ hτ hi
  have hit : IndepFun (fun x => τ x + t) (fun x => (h x, ξ x)) P :=
    hi.comp (φ := fun u : ℝ => u + t) (ψ := id) (measurable_id.add_const t) measurable_id
  filter_upwards [H, ae_clockable hγ hC, ae_clockable hγ hC', ae_path hγ hC, ae_path hγ hC', ae_incr hγ hC, ae_incr hγ hC', ae_good2 hγ hC',
    ae_goodfix hγ hC' t, ae_pathfix hγ hC' t, ae_time hγ hC hτ hi hE, ae_time0 hγ hC' hE,
    MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC τ hτ hi _ hE, ae_fix hγ hC' 0 hE, MoT.S17BR.n17_6_curve_check γ hγ P h ξ hC _ (hτ.add_const t) hit _ hE,
    ae_fix hγ hC' t hE] with x h0 c1 c2 p1 p2 i1 i2 g2 g1 pf e1 e1' z1 z1' t1 t1'
  dsimp only at h0 i1 i2 ⊢
  set η := quantumCurve γ (h x) (ξ x) with hη
  set η' := quantumCurve γ (h' x) (ξ' x) with hη'
  set a := τ x with ha
  have hs0 := ne_of (hs x)
  have hf : rerootField γ (h x) η a = chg γ ⊤ (fun z => (s x : ℂ)⁻¹ * z) (h' x) := congrArg Prod.fst h0
  have hc : reroot η a = dilate (s x) η' := congrArg Prod.snd h0
  have hback : h x = chg γ ⊤ (fn (s x : ℂ)⁻¹ (ib (s x) (η.η a))) (h' x) := field_back (hs x) _ hf
  have hf0 : rerootField γ (h x) η a = chg γ ⊤ (fn (s x : ℂ)⁻¹ (ib (s x) 0)) (h' x) := by
    rw [hf]; congr 1; funext z; simp [fn, ib]
  -- the walks of the re-rooted curve
  have w1 : ∀ u, Eqv (γ ^ 2) (clocked volume (reroot η (a + u))) → Eqv (γ ^ 2) (clocked volume (reroot η' u)) → ∀ i,
      walk (γ ^ 2) (reroot η a) u i = (walk (γ ^ 2) η' u i).map (af (s x) 0) := fun u k1 k2 i => by
    have hr1 : (retime (reroot η a) fun t => 1 * t) = reroot η a := by
      refine congrArg Contour.mk (funext fun v => ?_)
      show (reroot η a).η (1 * v) = (reroot η a).η v
      rw [one_mul]
    have q := walk_dilate (k := γ ^ 2) (κ := 1) (t := u) (c := reroot η a) (c' := η') one_pos (hs x) (hr1.trans hc)
      (by rw [one_mul, reroot_reroot]; exact c1 _) (c2 u) (by rw [one_mul, reroot_reroot]; exact k1) k2 i
    rw [hr1, dl_af] at q
    exact q
  have w2 : ∀ u, Eqv (γ ^ 2) (clocked volume (reroot η (a + u))) → Eqv (γ ^ 2) (clocked volume (reroot η' u)) → ∀ i,
      walk (γ ^ 2) η (a + u) i = (walk (γ ^ 2) η' u i).map (af (s x) (η.η a)) := fun u k1 k2 i => by
    rw [walk_reroot, w1 u k1 k2 i, map_af one_ne_zero hs0]
    congr 2 <;> ring
  have z0 : Eqv (γ ^ 2) (clocked volume (reroot η (a + 0))) := by rw [add_zero]; exact z1
  -- the path of the re-rooted pair is that of the new coupling
  have r1 : lengthPair γ (rerootField γ (h x) η a) (reroot η a) = lengthPair γ (h' x) η' := by
    refine lengthPair_eq ⟨p2.1.1, ?_⟩
    filter_upwards [p2.1.2, g2, e1, e1'] with u k1 k2 k3 k4 i
    obtain ⟨-, S, h0S, huS, -, hG⟩ := k2.exists
    rw [k1 i, hf0]
    exact (increment_af hs0 hG h0S huS i (w1 0 z0 z1' i) (w1 u k3 k4 i)).symm
  -- its differences are those of the path
  have r2 : ∀ᵐ v : ℝ, ∀ᵐ u : ℝ, lengthPair γ (h x) η (a + u) - lengthPair γ (h x) η (a + v) =
      lengthPair γ (h' x) η' u - lengthPair γ (h' x) η' v := by
    have i1' : ∀ᵐ v : ℝ, ∀ᵐ u : ℝ, ∀ i, increment γ (h x) η i (a + v) (a + u) =
        coord i (lengthPair γ (h x) η (a + u) - lengthPair γ (h x) η (a + v)) :=
      ((qmp_add a).ae i1).mono fun v hv => (qmp_add a).ae hv
    filter_upwards [i1', i2, g2, e1, e1'] with v k1 k2 k3 k4 k5
    filter_upwards [k1, k2, k3, e1, e1'] with u l1 l2 l3 l4 l5
    obtain ⟨S, -, hvS, huS, hG⟩ := l3
    refine coord_ext fun i => ?_
    rw [← l1 i, ← l2 i]
    have q := increment_af (γ := γ) hs0 hG hvS huS i (w2 v k4 k5 i) (w2 u l4 l5 i)
    rwa [← hback] at q
  have r3 : lengthPair γ (h' x) η' = fun u => lengthPair γ (h x) η (a + u) - lengthPair γ (h x) η a := by
    obtain ⟨v, hv⟩ := r2.exists
    have k1 : (fun u => lengthPair γ (h x) η (a + u) - lengthPair γ (h x) η (a + v)) =
        fun u => lengthPair γ (h' x) η' u - lengthPair γ (h' x) η' v :=
      (Continuous.ae_eq_iff_eq volume ((p1.1.1.comp (continuous_const.add continuous_id)).sub continuous_const)
        (p2.1.1.sub continuous_const)).1 hv
    funext u
    have k2 := congrFun k1 u
    have k3 := congrFun k1 0
    beta_reduce at k2 k3 ⊢
    rw [add_zero, p2.2] at k3
    rw [← sub_sub_sub_cancel_right (lengthPair γ (h x) η (a + u)) (lengthPair γ (h x) η a) (lengthPair γ (h x) η (a + v)), k2, k3,
      sub_sub_sub_cancel_right, sub_zero]
  refine ⟨fun i => ?_, r1.trans r3⟩
  obtain ⟨S, h0S, htS, hG⟩ := g1
  have q := increment_af (γ := γ) hs0 hG h0S htS i (w2 0 z0 z1' i) (w2 t t1 t1' i)
  rw [← hback, add_zero] at q
  rw [q, ← pf i, r3]

end MoT.S19BRB
