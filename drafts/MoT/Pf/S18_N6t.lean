import MoT.Pf.S18_N4
import MoT.Pf.S18_N5b
import MoT.Anc3Test
import IGBlueprint.Lib.N34_4Merge
import IGBlueprint.Lib.SphereRiemann
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N9_4Redraw
import IGBlueprint.Lib.N15_4ChartReflection
import SmallGammaGeodesics.CC.Pullback

/-!
# 18.N18.6, clause `tails`: two merged walks give their common tail the same length

At the marks, the fixed times and almost every tuple of times, `tails` is proved from the lengths and the edge rule of
18.N18.4 (`n18_4`, `n18_4_edge`) and two premises:

* `Merges`: the merge clause of 18.N18.6 (each pair of walks has a least pair of common tails);
* `TailContacts`: the contacts of the common tail of one walk with the other walk before its merger have no length seen
  from the first walk (the form of the null clauses of 18.N18.5, for times after the merger).

The curve statement `tail_length` has no unproved input. The last theorem `tails` uses `n18_4`, which rests on stated
and unproved inputs (see `Pf/S18_N4`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical ComplexConjugate

namespace MoT.Pf.S18_N6t

open IGBlueprint IGBlueprint.Lib MoT MoT.Sfc MoT.Anc MoT.Pf.S18_N5
open InteractingSLE.R16 QuantumZipper.CA

/-- The merge clause at the times of `S`. -/
def Merges (γ : ℝ) (c : Contour) (S : Set ℝ) : Prop :=
  ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    IsLeast (A.tailPairs B) (A.merger B)

/-- The contacts of the common tail of a walk with another walk before the merger have no length. -/
def TailContacts (γ : ℝ) (h : PlaneField) (c : Contour) (S : Set ℝ) : Prop :=
  ∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
    SideNull γ h A {a ∈ Ioo (A.merger B).1 1 | A.run a ∈ B.run '' Ico 0 (A.merger B).2}

/-- What is used of one walk: its end, its length common to both banks, and the edge rule. -/
structure Walled (γ : ℝ) (h : PlaneField) (A : Curve) : Prop where
  finish : A.finish = pole
  last : A.times pole = {1}
  len : IsCommonLength γ h A (wallLen γ h A)
  atom : ∀ a, wallLen γ h A {a} = 0
  pos : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < wallLen γ h A (Ioo a b)
  mult : wallLen γ h A {a ∈ unitInterval | A.run a ∈ A.multiple} = 0
  edge : MoT.Pf.S18_N4.Edge γ h A

/-! ### Curves -/

lemma mem_multiple {A : Curve} {a b : ℝ} (ha : a ∈ unitInterval) (hb : b ∈ unitInterval) (hab : a ≠ b)
    (h : A.run a = A.run b) : A.run a ∈ A.multiple := by
  show 1 < (A.times (A.run a)).encard
  exact one_lt_encard_iff.2 ⟨a, b, ⟨ha, rfl⟩, ⟨hb, h.symm⟩, hab⟩

lemma run_ne_pole {γ : ℝ} {h : PlaneField} {A : Curve} (hA : Walled γ h A) {a : ℝ} (ha : a ∈ Ico (0 : ℝ) 1) :
    A.run a ≠ pole := by
  intro hp
  have : a ∈ A.times pole := ⟨⟨ha.1, ha.2.le⟩, hp⟩
  rw [hA.last] at this
  exact absurd this ha.2.ne

lemma noStall {γ : ℝ} {h : PlaneField} {A : Curve} (hA : Walled γ h A) : N34_4.NoStall A := by
  intro x y hx hxy hy hc
  refine (hA.pos x y hx hxy hy).ne' (measure_mono_null (fun t ht => ?_) hA.mult)
  have htI : t ∈ unitInterval := ⟨hx.trans ht.1.le, ht.2.le.trans hy⟩
  refine ⟨htI, mem_multiple htI ⟨hx, hxy.le.trans hy⟩ ht.1.ne' ?_⟩
  exact hc t (Ioo_subset_Icc_self ht)

/-- Two reparametrizations of one stretch of a curve with positive length agree. -/
lemma eq_of_run_eq {γ : ℝ} {h : PlaneField} {B : Curve} (hB : Walled γ h B) {a b : ℝ} {e1 e2 : ℝ → ℝ}
    (h1c : ContinuousOn e1 (Ioo a b)) (h1m : StrictMonoOn e1 (Ioo a b)) (h1 : MapsTo e1 (Ioo a b) (Icc 0 1))
    (h2c : ContinuousOn e2 (Ioo a b)) (h2 : MapsTo e2 (Ioo a b) (Icc 0 1))
    (hr : ∀ v ∈ Ioo a b, B.run (e1 v) = B.run (e2 v)) : EqOn e1 e2 (Ioo a b) := by
  intro v hv
  by_contra hne
  have hopen : IsOpen (Ioo a b ∩ (fun w => e1 w - e2 w) ⁻¹' {0}ᶜ) :=
    (h1c.sub h2c).isOpen_inter_preimage isOpen_Ioo isOpen_compl_singleton
  obtain ⟨l, r, hvlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (hopen.mem_nhds ⟨hv, show e1 v - e2 v ≠ 0 from sub_ne_zero.2 hne⟩)
  obtain ⟨w1, hw1, hw1v⟩ := exists_between hvlr.1
  obtain ⟨w2, hvw2, hw2⟩ := exists_between hvlr.2
  have hIcc : Icc w1 w2 ⊆ Ioo l r := fun w hw => ⟨hw1.trans_le hw.1, hw.2.trans_lt hw2⟩
  have hIccab : Icc w1 w2 ⊆ Ioo a b := fun w hw => (hsub (hIcc hw)).1
  have hw12 : w1 < w2 := hw1v.trans hvw2
  have hw1ab := hIccab (left_mem_Icc.2 hw12.le)
  have hw2ab := hIccab (right_mem_Icc.2 hw12.le)
  refine (hB.pos (e1 w1) (e1 w2) (h1 hw1ab).1 (h1m hw1ab hw2ab hw12) (h1 hw2ab).2).ne'
    (measure_mono_null (fun t ht => ?_) hB.mult)
  obtain ⟨w, hw, rfl⟩ := intermediate_value_Ioo hw12.le (h1c.mono hIccab) ht
  have hwab : w ∈ Ioo a b := hIccab (Ioo_subset_Icc_self hw)
  have hne' : e1 w - e2 w ≠ 0 := (hsub (hIcc (Ioo_subset_Icc_self hw))).2
  exact ⟨h1 hwab, mem_multiple (h1 hwab) (h2 hwab) (sub_ne_zero.1 hne') (hr w hwab)⟩

/-! ### The circle -/

lemma eq_cis_or {w : ℂ} {φ : ℝ} (hw : ‖w‖ = 1) (h : ‖w - 1‖ = ‖cis φ - 1‖) : w = cis φ ∨ w = cis (-φ) := by
  have hcis : ‖cis φ‖ = 1 := Complex.norm_exp_ofReal_mul_I φ
  have key : ∀ z : ℂ, ‖z‖ = 1 → z.re * z.re + z.im * z.im = 1 ∧ ‖z - 1‖ ^ 2 = 2 - 2 * z.re := by
    intro z hz
    have h1 : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.normSq_eq_norm_sq z
      rw [hz, Complex.normSq_apply] at this
      linarith
    refine ⟨h1, ?_⟩
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    linear_combination h1
  obtain ⟨h1, h2⟩ := key w hw
  obtain ⟨h3, h4⟩ := key _ hcis
  rw [h, h4] at h2
  have hre : w.re = (cis φ).re := by linarith
  have him : w.im * w.im = (cis φ).im * (cis φ).im := by
    rw [hre] at h1; linarith
  have hconj : cis (-φ) = conj (cis φ) := by
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring_nf
  rcases mul_self_eq_mul_self_iff.1 him with h5 | h5
  · exact Or.inl (Complex.ext hre h5)
  · refine Or.inr ?_
    rw [hconj]
    exact Complex.ext (by rw [Complex.conj_re]; exact hre) (by rw [Complex.conj_im]; exact h5)

/-- A map into the closed disc whose limit points at `x'` all lie in a level set of a Riemann map on the circle has a
limit at `x'`. -/
lemma limit_exists {ψ : ℂ → ℂ} {D : Set ℂ} {x' : ℂ} (hψ : ContinuousOn ψ D)
    (hconn : ∀ δ > 0, IsPreconnected (D ∩ Metric.ball x' δ)) (hne : (𝓝[D] x').NeBot)
    (hb : MapsTo ψ D (Metric.closedBall 0 1)) {f : SphereMap} {U : Region} (hf : Extended f disc U) {q : Sph}
    (hfib : ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, MapClusterPt ζ (𝓝[D] x') ψ → ‖ζ‖ = 1 ∧ f (pt ζ) = q) :
    ∃ g, Tendsto ψ (𝓝[D] x') (𝓝 g) := by
  have hmem : ∀ᶠ z in 𝓝[D] x', ψ z ∈ Metric.closedBall (0 : ℂ) 1 :=
    eventually_mem_nhdsWithin.mono fun z hz => hb hz
  obtain ⟨ζ1, hζ1, hc1⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_mapClusterPt (tendsto_principal.2 hmem)
  refine ⟨ζ1, (isCompact_closedBall (0 : ℂ) 1).tendsto_nhds_of_unique_mapClusterPt hmem fun ζ2 hζ2 hc2 => ?_⟩
  by_contra h21
  have hn1 := (hfib ζ1 hζ1 hc1).1
  have hδ : 0 < ‖ζ2 - ζ1‖ := norm_pos_iff.2 (sub_ne_zero.2 h21)
  -- small angles give distances below `‖ζ2 - ζ1‖`
  have hcont : Continuous fun φ : ℝ => ‖cis φ - 1‖ := by unfold cis; fun_prop
  have h0 : ‖cis 0 - 1‖ = 0 := by simp [cis]
  have hsmall : ∀ᶠ φ in 𝓝 (0 : ℝ), ‖cis φ - 1‖ < ‖ζ2 - ζ1‖ :=
    hcont.continuousAt.eventually (gt_mem_nhds (show ‖cis 0 - 1‖ < ‖ζ2 - ζ1‖ by rw [h0]; exact hδ))
  obtain ⟨ρ, hρ, hρ'⟩ := Metric.eventually_nhds_iff.1 hsmall
  set φ0 : ℝ := min ρ π with hφ0
  have hφ0pos : 0 < φ0 := lt_min hρ Real.pi_pos
  set θ : ℝ := Complex.arg ζ1 with hθ
  have hζθ : cis θ = ζ1 := by
    have := Complex.norm_mul_exp_arg_mul_I ζ1
    rwa [hn1, Complex.ofReal_one, one_mul] at this
  have hadd : ∀ a b : ℝ, cis (a + b) = cis a * cis b := fun a b => by
    unfold cis; rw [← Complex.exp_add]; push_cast; ring_nf
  have key : ∀ φ ∈ Ioo 0 φ0, f (cpt (θ + φ)) = q ∨ f (cpt (θ - φ)) = q := by
    intro φ hφ
    have hφρ : φ < ρ := hφ.2.trans_le (min_le_left _ _)
    have hφπ : φ < π := hφ.2.trans_le (min_le_right _ _)
    set d := ‖cis φ - 1‖ with hd
    have hdlt : d < ‖ζ2 - ζ1‖ := hρ' (by rw [Real.dist_eq, sub_zero, abs_of_pos hφ.1]; exact hφρ)
    have hdpos : 0 < d := by
      refine norm_pos_iff.2 (sub_ne_zero.2 fun hc => ?_)
      have hre : Real.cos φ = 1 := by
        have := congrArg Complex.re hc
        rwa [cis, Complex.exp_ofReal_mul_I_re, Complex.one_re] at this
      have := Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hφπ.le hφ.1
      rw [Real.cos_zero, hre] at this
      exact lt_irrefl _ this
    set T : Set ℂ := D ∩ {z | ‖ψ z - ζ1‖ = d} with hT
    have hTne : (𝓝[T] x').NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, Metric.mem_closure_iff]
      intro δ hδ0
      have hfreq : ∀ ζ, MapClusterPt ζ (𝓝[D] x') ψ → ∀ s ∈ 𝓝 ζ, ∃ z ∈ D ∩ Metric.ball x' δ, ψ z ∈ s := by
        intro ζ hζ s hs
        have h1 := (mapClusterPt_iff_frequently.1 hζ s hs)
        have h2 : ∀ᶠ z in 𝓝[D] x', z ∈ D ∩ Metric.ball x' δ :=
          inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds x' hδ0))
        obtain ⟨z, hz, hz'⟩ := (h1.and_eventually h2).exists
        exact ⟨z, hz', hz⟩
      obtain ⟨z1, hz1, h1⟩ := hfreq ζ1 hc1 {w | ‖w - ζ1‖ < d}
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (show ‖ζ1 - ζ1‖ < d by rwa [sub_self, norm_zero]))
      obtain ⟨z2, hz2, h2⟩ := hfreq ζ2 hc2 {w | d < ‖w - ζ1‖}
        ((isOpen_lt continuous_const (by fun_prop)).mem_nhds hdlt)
      have hcψ : ContinuousOn (fun z => ‖ψ z - ζ1‖) (D ∩ Metric.ball x' δ) :=
        ((hψ.mono inter_subset_left).sub continuousOn_const).norm
      obtain ⟨z, hz, hzd⟩ := (hconn δ hδ0).intermediate_value hz1 hz2 hcψ
        ⟨(show ‖ψ z1 - ζ1‖ < d from h1).le, (show d < ‖ψ z2 - ζ1‖ from h2).le⟩
      exact ⟨z, ⟨hz.1, hzd⟩, by rw [dist_comm]; exact hz.2⟩
    have hTD : 𝓝[T] x' ≤ 𝓝[D] x' := nhdsWithin_mono _ inter_subset_left
    have hsph : IsCompact (Metric.closedBall (0 : ℂ) 1 ∩ {w | ‖w - ζ1‖ = d}) :=
      (isCompact_closedBall (0 : ℂ) 1).inter_right (isClosed_eq (by fun_prop) continuous_const)
    have hmemT : ∀ᶠ z in 𝓝[T] x', ψ z ∈ Metric.closedBall (0 : ℂ) 1 ∩ {w | ‖w - ζ1‖ = d} :=
      eventually_mem_nhdsWithin.mono fun z hz => ⟨hb hz.1, hz.2⟩
    obtain ⟨ζ, hζ, hcζ⟩ := hsph.exists_mapClusterPt (tendsto_principal.2 hmemT)
    obtain ⟨hn, hfq⟩ := hfib ζ hζ.1 (hcζ.mono hTD)
    have hζ10 : ζ1 ≠ 0 := by
      intro h; rw [h, norm_zero] at hn1; exact one_ne_zero hn1.symm
    have hw : ‖ζ / ζ1‖ = 1 := by rw [norm_div, hn, hn1, div_one]
    have hw1 : ‖ζ / ζ1 - 1‖ = ‖cis φ - 1‖ := by
      rw [div_sub_one hζ10, norm_div, hn1, div_one]; exact hζ.2
    have hζe : ζ = ζ1 * (ζ / ζ1) := (mul_div_cancel₀ ζ hζ10).symm
    rcases eq_cis_or hw hw1 with h | h
    · left
      show f (pt (cis (θ + φ))) = q
      rw [hadd, hζθ, ← h, ← hζe]; exact hfq
    · right
      show f (pt (cis (θ - φ))) = q
      rw [sub_eq_add_neg, hadd, hζθ, ← h, ← hζe]; exact hfq
  -- one of the two sides is constant on an arc
  have hfc : Continuous fun u : ℝ => f (cpt u) := by
    refine hf.2.comp_continuous ?_ fun u => ?_
    · exact OnePoint.continuous_coe.comp (by unfold cis; fun_prop)
    · refine ArcNonconstancy.image_closedBall_subset ⟨cis u, ?_, rfl⟩
      rw [mem_closedBall_zero_iff]
      exact (Complex.norm_exp_ofReal_mul_I u).le
  have hclosed : IsClosed {φ : ℝ | f (cpt (θ + φ)) = q} :=
    isClosed_eq (hfc.comp (continuous_const.add continuous_id)) continuous_const
  by_cases hall : Ioo 0 φ0 ⊆ {φ : ℝ | f (cpt (θ + φ)) = q}
  · refine ArcNonconstancy.not_const_on_arc hf (a := θ) (b := θ + φ0) (by linarith) q fun t ht => ?_
    have : t - θ ∈ Ioo 0 φ0 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have := hall this
    rwa [mem_ofPred_eq, add_sub_cancel] at this
  · obtain ⟨φ, hφ, hφn⟩ := not_subset.1 hall
    obtain ⟨l, r, hlr, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1
      ((isOpen_Ioo.inter hclosed.isOpen_compl).mem_nhds ⟨hφ, hφn⟩)
    refine ArcNonconstancy.not_const_on_arc hf (a := θ - r) (b := θ - l) (by linarith [hlr.1, hlr.2]) q
      fun t ht => ?_
    have h1 : θ - t ∈ Ioo l r := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    obtain ⟨h2, h3⟩ := hsub h1
    rcases key _ h2 with h | h
    · exact absurd h h3
    · rwa [sub_sub_cancel] at h

/-! ### One point seen from one bank -/

/-- Near a time of `A` seen from a bank and not on the earlier part of `B`, the two lengths agree. -/
lemma local_length {γ : ℝ} {h : PlaneField} {A B : Curve} (hA : Walled γ h A) (hB : Walled γ h B) {m1 m2 : ℝ}
    (hm1 : m1 ∈ Ioo (0 : ℝ) 1) (hm2 : m2 ∈ Ioo (0 : ℝ) 1) {e : ℝ → ℝ} (hec : ContinuousOn e (Ico m1 1))
    (hem : StrictMonoOn e (Ico m1 1)) (hmaps : MapsTo e (Ioo m1 1) (Ioo m2 1))
    (her : ∀ v ∈ Ico m1 1, A.run v = B.run (e v)) (hsurj : ∀ w ∈ Ico m2 1, B.run w ∈ A.trace)
    {F : SphereMap} {J : Set ℝ} {u : ℝ → ℝ} (c : ShoreChart A .left F J u) {x : ℝ} (hx : x ∈ J)
    (hux : u x ∈ Ioo m1 1) (hgood : A.run (u x) ∉ B.run '' Icc 0 m2) :
    ∃ I : Set ℝ, ShoreChart A .left F I u ∧ x ∈ I ∧ I ⊆ J ∧
      ∀ S ⊆ I, MeasurableSet S → wallLen γ h A (u '' S) = wallLen γ h B (e '' (u '' S)) := by
  obtain ⟨U, hU, hF⟩ := c.comp
  have hBc : Continuous B.run := MoT.Pf.S18_N4.continuous_run B
  have hK : IsCompact (B.run '' Icc 0 m2) := isCompact_Icc.image hBc
  -- the half-disc about `x`
  have hxcl : realPt x ∈ closure half := by
    have h1 : (x : ℂ) ∈ closure {z : ℂ | 0 < z.im} := by
      rw [Complex.closure_setOfPred_lt_im]; simp
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩
  have hmap : MapsTo pt {z : ℂ | 0 ≤ z.im} (closure half) := by
    intro z hz
    have h1 : z ∈ closure {z : ℂ | 0 < z.im} := by rwa [Complex.closure_setOfPred_lt_im]
    exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h1, rfl⟩
  have hFpt : ContinuousOn (fun z : ℂ => F (pt z)) {z : ℂ | 0 ≤ z.im} :=
    hF.2.comp OnePoint.continuous_coe.continuousOn hmap
  have h1 : ∀ᶠ z in 𝓝[{z : ℂ | 0 ≤ z.im}] (x : ℂ), F (pt z) ∉ B.run '' Icc 0 m2 := by
    refine (hFpt (x : ℂ) (by simp)).tendsto.eventually (hK.isClosed.isOpen_compl.mem_nhds ?_)
    rw [show pt (x : ℂ) = realPt x from rfl, c.value x hx]
    exact hgood
  obtain ⟨r1, hr1, h1'⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨r2, hr2, h2'⟩ := Metric.isOpen_iff.1 c.isOpen x hx
  have h3 : ∀ᶠ y in 𝓝 x, u y ∈ Ioo m1 1 :=
    (c.cont.continuousAt (c.isOpen.mem_nhds hx)).eventually (isOpen_Ioo.mem_nhds hux)
  obtain ⟨r3, hr3, h3'⟩ := Metric.eventually_nhds_iff.1 h3
  set r : ℝ := min r1 (min r2 r3) with hrdef
  have hr : 0 < r := lt_min hr1 (lt_min hr2 hr3)
  have hrr1 : r ≤ r1 := min_le_left _ _
  have hrr2 : r ≤ r2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrr3 : r ≤ r3 := (min_le_right _ _).trans (min_le_right _ _)
  set H0 : Set ℂ := {z : ℂ | 0 < z.im} with hH0
  set D0 : Set ℂ := H0 ∩ Metric.ball (x : ℂ) r with hD0
  have hH0o : IsOpen H0 := isOpen_lt continuous_const Complex.continuous_im
  have hD0o : IsOpen D0 := hH0o.inter Metric.isOpen_ball
  have hD0c : Convex ℝ D0 := (convex_halfSpace_im_gt 0).inter (convex_ball _ _)
  have hreal : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → dist y x < r := by
    intro y hy
    rwa [Metric.mem_ball, Complex.isometry_ofReal.dist_eq] at hy
  have hballJ : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → y ∈ J ∧ u y ∈ Ioo m1 1 := by
    intro y hy
    have := hreal y hy
    exact ⟨h2' (this.trans_le hrr2), h3' (this.trans_le hrr3)⟩
  -- the image of the half-disc avoids `B`
  have hptD : ∀ z ∈ D0, pt z ∈ half := fun z hz => ⟨z, hz.1, rfl⟩
  have hFU : ∀ z ∈ D0, F (pt z) ∈ U := fun z hz => hF.1.2.2.1.mapsTo (hptD z hz)
  have hUc : U ⊆ A.traceᶜ := by
    obtain ⟨z, -, rfl⟩ := hU
    exact connectedComponentIn_subset _ _
  have hFB : ∀ z ∈ D0, F (pt z) ∉ B.trace := by
    rintro z hz ⟨w, hw, hwz⟩
    have hzr : F (pt z) ∉ B.run '' Icc 0 m2 :=
      h1' ⟨Metric.ball_subset_ball hrr1 hz.2, show 0 ≤ z.im from (show 0 < z.im from hz.1).le⟩
    have hw2 : m2 ≤ w := by
      by_contra hlt
      exact hzr ⟨w, ⟨hw.1, (not_le.1 hlt).le⟩, hwz⟩
    refine hUc (hFU z hz) ?_
    rw [← hwz]
    rcases hw.2.eq_or_lt with hw1 | hw1
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hw1]
      exact hA.finish.trans hB.finish.symm
    · exact hsurj w ⟨hw2, hw1⟩
  have hpoleA : pole ∈ A.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hA.finish⟩
  have hpoleB : pole ∈ B.trace := ⟨1, ⟨zero_le_one, le_rfl⟩, hB.finish⟩
  have hFne : ∀ z ∈ D0, F (pt z) ≠ pole := fun z hz h => hUc (hFU z hz) (h ▸ hpoleA)
  -- the component of the complement of `B`
  set z0 : ℂ := (x : ℂ) + (r / 2 : ℝ) * Complex.I with hz0
  have hz0D : z0 ∈ D0 := by
    refine ⟨show 0 < z0.im by simp [hz0]; linarith, ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, hz0, add_sub_cancel_left, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_of_nonneg (by linarith)]
    linarith
  set V : Set Sph := connectedComponentIn B.traceᶜ (F (pt z0)) with hVdef
  have hVcomp : IsComp B.traceᶜ V := ⟨_, hFB z0 hz0D, rfl⟩
  have hFV : ∀ z ∈ D0, F (pt z) ∈ V := by
    intro z hz
    have hcon : IsPreconnected ((fun w => F (pt w)) '' D0) :=
      hD0c.isPreconnected.image _ (hFpt.mono fun w hw => show 0 ≤ w.im from (show 0 < w.im from hw.1).le)
    refine hcon.subset_connectedComponentIn (mem_image_of_mem _ hz0D) ?_ (mem_image_of_mem _ hz)
    rintro _ ⟨w, hw, rfl⟩
    exact hFB w hw
  have hVB : V ⊆ B.traceᶜ := connectedComponentIn_subset _ _
  -- the Riemann map of `V`
  have htrace : B.trace = B.run '' unitInterval := rfl
  have hBtc : IsCompact B.trace := isCompact_Icc.image hBc
  have hBlc : LocallyConnectedSpace B.trace := by
    let g : unitInterval → B.trace := fun t => ⟨B.run t, mem_image_of_mem _ t.2⟩
    have hg : Continuous g := (hBc.comp continuous_subtype_val).subtype_mk _
    have hgs : Function.Surjective g := by
      rintro ⟨_, t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
    have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    exact (hg.isClosedMap.isQuotientMap hg hgs).isCoinducing.locallyConnectedSpace
  have hBnt : B.trace.Nontrivial :=
    ⟨B.run 0, mem_image_of_mem _ ⟨le_rfl, zero_le_one⟩, pole, hpoleB, run_ne_pole hB ⟨le_rfl, zero_lt_one⟩⟩
  obtain ⟨f, hf⟩ := SphereRiemann.exists_extended hBtc
    ((isConnected_Icc (zero_le_one' ℝ)).image _ hBc.continuousOn) hBnt hBlc hVcomp
  have hdisc : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, pt ζ ∈ disc := fun ζ hζ => ⟨ζ, hζ, rfl⟩
  have hfV : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) ∈ V := fun ζ hζ => hf.1.2.2.1.mapsTo (hdisc ζ hζ)
  have hfne : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) ≠ pole := fun ζ hζ h => hVB (hfV ζ hζ) (h ▸ hpoleB)
  have hpt : ∀ p : Sph, p ≠ pole → pt (value p) = p := by
    intro p hp
    obtain ⟨w, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
    rfl
  have hfl : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, pt (localCoord f ζ) = f (pt ζ) := fun ζ hζ => hpt _ (hfne ζ hζ)
  have hFl : ∀ z ∈ D0, pt (localCoord F z) = F (pt z) := fun z hz => hpt _ (hFne z hz)
  have hfd : DifferentiableOn ℂ (localCoord f) (Metric.ball (0 : ℂ) 1) := fun ζ hζ =>
    (hf.1.2.2.2.2 ζ (hdisc ζ hζ) (hfne ζ hζ)).differentiableWithinAt
  have hfi : InjOn (localCoord f) (Metric.ball (0 : ℂ) 1) := by
    intro a ha b hb hab
    have h1 : f (pt a) = f (pt b) := by rw [← hfl a ha, ← hfl b hb, hab]
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (hdisc a ha) (hdisc b hb) h1)
  -- the change of chart
  set inv : ℂ → ℂ := Function.invFunOn (localCoord f) (Metric.ball (0 : ℂ) 1) with hinv
  have hinvd : DifferentiableOn ℂ inv (localCoord f '' Metric.ball (0 : ℂ) 1) :=
    SmallGammaGeodesics.CC.differentiableOn_leftInv Metric.isOpen_ball hfd hfi fun z hz => hfi.leftInvOn_invFunOn hz
  have hFim : ∀ z ∈ D0, ∃ ζ ∈ Metric.ball (0 : ℂ) 1, f (pt ζ) = F (pt z) := by
    intro z hz
    obtain ⟨p, ⟨ζ, hζ, rfl⟩, hp⟩ := hf.1.2.2.1.surjOn (hFV z hz)
    exact ⟨ζ, hζ, hp⟩
  have hFim' : MapsTo (localCoord F) D0 (localCoord f '' Metric.ball (0 : ℂ) 1) := by
    intro z hz
    obtain ⟨ζ, hζ, h⟩ := hFim z hz
    exact ⟨ζ, hζ, OnePoint.coe_injective (show pt (localCoord f ζ) = pt (localCoord F z) by
      rw [hfl ζ hζ, hFl z hz, h])⟩
  set ψ0 : ℂ → ℂ := inv ∘ localCoord F with hψ0
  have hψ0b : ∀ z ∈ D0, ψ0 z ∈ Metric.ball (0 : ℂ) 1 := fun z hz => Function.invFunOn_mem (hFim' hz)
  have hψ0e : ∀ z ∈ D0, f (pt (ψ0 z)) = F (pt z) := by
    intro z hz
    rw [← hfl _ (hψ0b z hz), ← hFl z hz]
    exact congrArg pt (Function.invFunOn_eq (hFim' hz))
  have hFd : DifferentiableOn ℂ (localCoord F) D0 := fun z hz =>
    (hF.1.2.2.2.2 z (hptD z hz) (hFne z hz)).differentiableWithinAt
  have hψ0d : DifferentiableOn ℂ ψ0 D0 := hinvd.comp hFd hFim'
  have hψ0i : InjOn ψ0 D0 := by
    intro a ha b hb hab
    have h1 : F (pt a) = F (pt b) := by rw [← hψ0e a ha, ← hψ0e b hb, hab]
    exact OnePoint.coe_injective (hF.1.2.2.1.injOn (hptD a ha) (hptD b hb) h1)
  -- boundary values
  set X : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) r with hX
  have hXD : X ⊆ closure D0 := by
    intro z hz
    have h1 : z ∈ closure H0 := by rw [hH0, Complex.closure_setOfPred_lt_im]; exact hz.1
    rw [hD0, inter_comm]
    exact Metric.isOpen_ball.inter_closure ⟨hz.2, h1⟩
  have hD0X : D0 ⊆ X := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hfc : ContinuousOn (fun ζ : ℂ => f (pt ζ)) (Metric.closedBall (0 : ℂ) 1) :=
    hf.2.comp OnePoint.continuous_coe.continuousOn fun ζ hζ =>
      ArcNonconstancy.image_closedBall_subset ⟨ζ, hζ, rfl⟩
  have hcl : ∀ y : ℂ, y ∈ X → ∀ ζ ∈ Metric.closedBall (0 : ℂ) 1, MapClusterPt ζ (𝓝[D0] y) ψ0 →
      f (pt ζ) = F (pt y) := by
    intro y hy ζ hζ hc
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    have h1 : MapClusterPt (f (pt ζ)) (𝓝[D0] y) ((fun w => f (pt w)) ∘ ψ0) := by
      refine hc.tendsto_comp' ?_
      refine (hfc ζ hζ).tendsto.mono_left (le_inf inf_le_left ?_)
      refine inf_le_right.trans (le_principal_iff.2 (mem_map.2 ?_))
      exact mem_of_superset self_mem_nhdsWithin fun w hw => Metric.ball_subset_closedBall (hψ0b w hw)
    have h2 : Tendsto ((fun w => f (pt w)) ∘ ψ0) (𝓝[D0] y) (𝓝 (F (pt y))) := by
      have h3 : Tendsto (fun w => F (pt w)) (𝓝[D0] y) (𝓝 (F (pt y))) :=
        (hFpt y hy.1).mono_left (nhdsWithin_mono _ (hD0X.trans inter_subset_left))
      exact h3.congr' (eventually_mem_nhdsWithin.mono fun w hw => (hψ0e w hw).symm)
    exact eq_of_nhds_neBot (ClusterPt.mono h1 h2)
  have hreal0 : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → F (pt y) ∈ B.trace := by
    intro y hy
    obtain ⟨hyJ, huy⟩ := hballJ y hy
    rw [show pt (y : ℂ) = realPt y from rfl, c.value y hyJ, her _ (Ioo_subset_Ico_self huy)]
    have := hmaps huy
    exact mem_image_of_mem _ ⟨hm2.1.le.trans this.1.le, this.2.le⟩
  have hlim : ∀ y ∈ X, ∃ w, Tendsto ψ0 (𝓝[D0] y) (𝓝 w) := by
    intro y hy
    rcases (show 0 ≤ y.im from hy.1).eq_or_lt with h0 | h0
    swap
    · exact ⟨ψ0 y, (hψ0d.continuousOn y ⟨h0, hy.2⟩).tendsto⟩
    have hyr : ((y.re : ℝ) : ℂ) = y := Complex.ext rfl (by simpa using h0)
    refine limit_exists hψ0d.continuousOn (fun δ _ => (hD0c.inter (convex_ball _ _)).isPreconnected)
      (mem_closure_iff_nhdsWithin_neBot.1 (hXD hy))
      (fun w hw => Metric.ball_subset_closedBall (hψ0b w hw)) hf (q := F (pt y)) fun ζ hζ hc => ?_
    have h1 := hcl y hy ζ hζ hc
    refine ⟨le_antisymm (mem_closedBall_zero_iff.1 hζ) (not_lt.1 fun hlt => ?_), h1⟩
    refine hVB (hfV ζ (mem_ball_zero_iff.2 hlt)) ?_
    rw [h1, ← hyr]
    exact hreal0 y.re (by rw [hyr]; exact hy.2)
  set Ψ : ℂ → ℂ := extendFrom D0 ψ0 with hΨ
  have hΨc : ContinuousOn Ψ X := continuousOn_extendFrom hXD hlim
  have hΨD : ∀ z ∈ D0, Ψ z = ψ0 z := fun z hz =>
    extendFrom_eq (subset_closure hz) (hψ0d.continuousOn z hz)
  have hΨt : ∀ y ∈ X, Tendsto ψ0 (𝓝[D0] y) (𝓝 (Ψ y)) := fun y hy => tendsto_extendFrom (hlim y hy)
  have hΨb : ∀ y ∈ X, Ψ y ∈ Metric.closedBall (0 : ℂ) 1 := by
    intro y hy
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    exact Metric.isClosed_closedBall.mem_of_tendsto (hΨt y hy)
      (eventually_mem_nhdsWithin.mono fun w hw => Metric.ball_subset_closedBall (hψ0b w hw))
  have hΨf : ∀ y ∈ X, f (pt (Ψ y)) = F (pt y) := by
    intro y hy
    have hne : (𝓝[D0] y).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (hXD hy)
    exact hcl y hy _ (hΨb y hy) (hΨt y hy).mapClusterPt
  have hΨ1 : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) r → ‖Ψ y‖ = 1 := by
    intro y hy
    have hyX : (y : ℂ) ∈ X := ⟨by simp, hy⟩
    refine le_antisymm (mem_closedBall_zero_iff.1 (hΨb _ hyX)) (not_lt.1 fun hlt => ?_)
    refine hVB (hfV _ (mem_ball_zero_iff.2 hlt)) ?_
    rw [hΨf _ hyX]
    exact hreal0 y hy
  -- rotate and shrink
  have hxX : (x : ℂ) ∈ X := ⟨by simp, Metric.mem_ball_self hr⟩
  obtain ⟨ζ0, hζ0n, hζ0⟩ : ∃ ζ0 : ℂ, ‖ζ0‖ = 1 ∧ Ψ x ≠ ζ0 := by
    by_cases h : Ψ x = 1
    · exact ⟨-1, by simp, by rw [h]; norm_num⟩
    · exact ⟨1, by simp, h⟩
  have h4 : ∀ᶠ z in 𝓝[X] (x : ℂ), Ψ z ≠ ζ0 :=
    (hΨc x hxX).tendsto.eventually (isOpen_compl_singleton.mem_nhds hζ0)
  obtain ⟨r4, hr4, h4'⟩ := Metric.mem_nhdsWithin_iff.1 h4
  set s : ℝ := min r4 r with hsdef
  have hs : 0 < s := lt_min hr4 hr
  have hsr : s ≤ r := min_le_right _ _
  set D1 : Set ℂ := H0 ∩ Metric.ball (x : ℂ) s with hD1
  set X1 : Set ℂ := {z : ℂ | 0 ≤ z.im} ∩ Metric.ball (x : ℂ) s with hX1
  have hD1o : IsOpen D1 := hH0o.inter Metric.isOpen_ball
  have hD10 : D1 ⊆ D0 := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hX10 : X1 ⊆ X := inter_subset_inter_right _ (Metric.ball_subset_ball hsr)
  have hD1X : D1 ⊆ X1 := fun z hz => ⟨show 0 ≤ z.im from (show 0 < z.im from hz.1).le, hz.2⟩
  have hΨζ : ∀ z ∈ X1, Ψ z / ζ0 ≠ 1 := by
    intro z hz h
    have hζ00 : ζ0 ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hζ0n; exact one_ne_zero hζ0n.symm
    rw [div_eq_one_iff_eq hζ00] at h
    exact h4' ⟨Metric.ball_subset_ball (min_le_left _ _) hz.2, hX10 hz⟩ h
  have hζ00 : ζ0 ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hζ0n; exact one_ne_zero hζ0n.symm
  set ψ : ℂ → ℂ := fun z => N7_4.cayleyℂ (Ψ z / ζ0) with hψdef
  have hψpt : ∀ z ∈ X1, ζ0 * N9_4Redraw.mC (pt (ψ z)) = Ψ z := by
    intro z hz
    have h1 : pt (ψ z) = N7_4.cayley (Ψ z / ζ0) := by
      rw [N7_4.cayley, if_neg (hΨζ z hz)]
    have h2 : Ψ z / ζ0 ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [mem_closedBall_zero_iff, norm_div, hζ0n, div_one]
      exact mem_closedBall_zero_iff.1 (hΨb z (hX10 hz))
    rw [h1, N9_4Redraw.mC_cayley h2, mul_div_cancel₀ _ hζ00]
  have hψc : ContinuousOn ψ X1 := by
    intro z hz
    have h1 : ContinuousWithinAt (fun z => Ψ z / ζ0) X1 z := ((hΨc z (hX10 hz)).mono hX10).div_const _
    refine ((continuousWithinAt_const.mul (continuousWithinAt_const.add h1)).div
      (continuousWithinAt_const.sub h1) (sub_ne_zero.2 (hΨζ z hz).symm) :)
  have hψd : DifferentiableOn ℂ ψ D1 := by
    intro z hz
    have h1 : DifferentiableWithinAt ℂ (fun z => Ψ z / ζ0) D1 z := by
      refine ((hψ0d.mono hD10 z hz).div_const ζ0).congr (fun w hw => ?_) ?_
      · rw [hΨD w (hD10 hw)]
      · rw [hΨD z (hD10 hz)]
    exact (((differentiableWithinAt_const _).add h1).const_mul _).div ((differentiableWithinAt_const _).sub h1)
      (sub_ne_zero.2 (hΨζ z (hD1X hz)).symm)
  have him : ∀ w : ℂ, (N7_4.cayleyℂ w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    intro w
    unfold N7_4.cayleyℂ
    rw [Complex.div_im]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  have hψH : MapsTo ψ D1 H0 := by
    intro z hz
    have h1 : ‖Ψ z / ζ0‖ < 1 := by
      rw [norm_div, hζ0n, div_one, hΨD z (hD10 hz)]
      exact mem_ball_zero_iff.1 (hψ0b z (hD10 hz))
    show 0 < (ψ z).im
    rw [hψdef]
    simp only [him]
    refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 (hΨζ z (hD1X hz)).symm))
    rw [Complex.normSq_eq_norm_sq]
    have := norm_nonneg (Ψ z / ζ0)
    nlinarith
  have hψr : ∀ y : ℝ, (y : ℂ) ∈ Metric.ball (x : ℂ) s → (ψ y).im = 0 := by
    intro y hy
    rw [hψdef]
    simp only [him]
    rw [Complex.normSq_eq_norm_sq, norm_div, hζ0n, div_one, hΨ1 y (Metric.ball_subset_ball hsr hy)]
    norm_num
  have hψi : InjOn ψ D1 := by
    intro a ha b hb hab
    refine hψ0i (hD10 ha) (hD10 hb) ?_
    rw [← hΨD a (hD10 ha), ← hΨD b (hD10 hb), ← hψpt a (hD1X ha), ← hψpt b (hD1X hb), hab]
  -- the chart of `B`
  set G : SphereMap := fun p => f (pt (ζ0 * N9_4Redraw.mC p)) with hGdef
  have hGψ : ∀ z ∈ X1, G (pt (ψ z)) = F (pt z) := by
    intro z hz
    rw [hGdef]
    simp only
    rw [hψpt z hz, hΨf z (hX10 hz)]
  have hmb : ∀ w : ℂ, ‖ζ0 * w‖ = ‖w‖ := fun w => by rw [norm_mul, hζ0n, one_mul]
  have hmD : ∀ p ∈ half, ζ0 * N9_4Redraw.mC p ∈ Metric.ball (0 : ℂ) 1 := by
    intro p hp
    rw [mem_ball_zero_iff, hmb]
    exact N9_4Redraw.norm_mC_lt hp
  have hG : Extended G half V := by
    refine ⟨⟨N1_2.isRegion_half, hf.1.2.1, ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_⟩
    · intro p hp
      exact hfV _ (hmD p hp)
    · intro p hp p' hp' h
      have h1 := hf.1.2.2.1.injOn (hdisc _ (hmD p hp)) (hdisc _ (hmD p' hp')) h
      have h2 := mul_left_cancel₀ hζ00 (OnePoint.coe_injective h1)
      exact N9_4Redraw.mC_injOn (subset_closure hp) (subset_closure hp') h2
    · intro q hq
      obtain ⟨_, ⟨ζ, hζ, rfl⟩, h⟩ := hf.1.2.2.1.surjOn hq
      have hw : ζ / ζ0 ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_div, hζ0n, div_one]; exact mem_ball_zero_iff.1 hζ
      have hw1 : ζ / ζ0 ≠ 1 := by
        intro h1
        rw [h1, mem_ball_zero_iff, norm_one] at hw
        exact lt_irrefl _ hw
      refine ⟨N7_4.cayley (ζ / ζ0), ?_, ?_⟩
      · rw [N7_4.cayley, if_neg hw1]
        refine ⟨_, show 0 < (N7_4.cayleyℂ (ζ / ζ0)).im from ?_, rfl⟩
        rw [him]
        refine div_pos ?_ (Complex.normSq_pos.2 (sub_ne_zero.2 hw1.symm))
        rw [Complex.normSq_eq_norm_sq]
        have h1 := mem_ball_zero_iff.1 hw
        have := norm_nonneg (ζ / ζ0)
        nlinarith
      · rw [hGdef]
        simp only
        rw [N9_4Redraw.mC_cayley (Metric.ball_subset_closedBall hw), mul_div_cancel₀ _ hζ00]
        exact h
    · have h1 : ContinuousOn (fun p => ζ0 * N9_4Redraw.mC p) half :=
        continuousOn_const.mul (N9_4Redraw.continuousOn_mC.mono subset_closure)
      exact hfc.comp h1 fun p hp => Metric.ball_subset_closedBall (hmD p hp)
    · intro z hz _
      have hz' : 0 < z.im := by
        obtain ⟨w, hw, hwz⟩ := hz
        rwa [OnePoint.coe_injective hwz] at hw
      have hzI : z + Complex.I ≠ 0 := by
        intro h
        have := congrArg Complex.im h
        simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
        linarith
      have e : localCoord G = fun w => localCoord f (ζ0 * N9_4Redraw.mC (pt w)) := rfl
      rw [e]
      have h1 : DifferentiableAt ℂ (fun w => ζ0 * N9_4Redraw.mC (pt w)) z := by
        have e1 : (fun w => ζ0 * N9_4Redraw.mC (pt w)) = fun w => ζ0 * ((w - Complex.I) / (w + Complex.I)) := by
          funext w
          rw [N9_4Redraw.mC_pt]
        rw [e1]
        exact ((by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w - Complex.I) z).div
          (by fun_prop : DifferentiableAt ℂ (fun w : ℂ => w + Complex.I) z) hzI).const_mul _
      have h2 := hmD (pt z) hz
      have h3 : DifferentiableAt ℂ (localCoord f) (ζ0 * N9_4Redraw.mC (pt z)) :=
        hfd.differentiableAt (Metric.isOpen_ball.mem_nhds h2)
      exact DifferentiableAt.comp (𝕜 := ℂ) (g := localCoord f) z h3 h1
    · have h1 : ContinuousOn (fun p => ζ0 * N9_4Redraw.mC p) (closure half) :=
        continuousOn_const.mul N9_4Redraw.continuousOn_mC
      refine hfc.comp h1 fun p hp => ?_
      rw [mem_closedBall_zero_iff, hmb]
      exact N9_4Redraw.norm_mC_le hp
  -- boundary values increase
  have hR : IsRealBoundaryConformal ψ x s := by
    refine ⟨hψd, hψc, fun z hz hz0 => ?_, hψH, hψi⟩
    have hzr : ((z.re : ℝ) : ℂ) = z := Complex.ext rfl (by simpa using hz0.symm)
    rw [← hzr]
    exact hψr z.re (by rwa [hzr])
  set g : ℝ → ℝ := fun y => (ψ y).re with hgdef
  set a : ℝ := x - s / 2 with ha
  set b : ℝ := x + s / 2 with hb
  have hIball : ∀ y ∈ Icc a b, (y : ℂ) ∈ Metric.ball (x : ℂ) s := by
    intro y hy
    rw [Metric.mem_ball, Complex.isometry_ofReal.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hsw : ∀ y : ℝ, (schwarzReflect ψ y).re = g y := by
    intro y
    simp [schwarzReflect, hgdef]
  have hderiv : ∀ y ∈ Icc a b, HasDerivAt g (deriv (schwarzReflect ψ) y).re y := by
    intro y hy
    have h1 := (hR.differentiableOn_schwarzReflect.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hIball y hy))).hasDerivAt
    have h2 := h1.real_of_complex
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun t => (hsw t).symm)
  have hgc : ContinuousOn g (Icc a b) := fun y hy => (hderiv y hy).continuousAt.continuousWithinAt
  have hgm : StrictMonoOn g (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) hgc fun y hy => ?_
    have hy' : y ∈ Icc a b := interior_subset hy
    rw [(hderiv y hy').deriv]
    exact (hR.deriv_schwarzReflect_pos (hIball y hy')).2
  set I : Set ℝ := Ioo a b with hI
  have hIc : I ⊆ Icc a b := Ioo_subset_Icc_self
  have hIX : ∀ y ∈ I, (y : ℂ) ∈ X1 := fun y hy => ⟨by simp, hIball y (hIc hy)⟩
  have hIJ : I ⊆ J := fun y hy => (hballJ y (Metric.ball_subset_ball hsr (hIball y (hIc hy)))).1
  have huI : ∀ y ∈ I, u y ∈ Ioo m1 1 := fun y hy =>
    (hballJ y (Metric.ball_subset_ball hsr (hIball y (hIc hy)))).2
  have hgψ : ∀ y ∈ I, (g y : ℂ) = ψ y := by
    intro y hy
    exact Complex.ext (by simp [hgdef]) (by simpa using (hψr y (hIball y (hIc hy))).symm)
  set gi : ℝ → ℝ := Function.invFunOn g (Icc a b) with hgi
  have hab : a ≤ b := by linarith
  set J' : Set ℝ := g '' I with hJ'
  have hJ'e : J' = Ioo (g a) (g b) := by
    refine Subset.antisymm ?_ (intermediate_value_Ioo hab hgc)
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hgm (left_mem_Icc.2 hab) (hIc hy) hy.1, hgm (hIc hy) (right_mem_Icc.2 hab) hy.2⟩
  have hgil : ∀ y ∈ Icc a b, gi (g y) = y := fun y hy => hgm.injOn.leftInvOn_invFunOn hy
  have hgiI : ∀ z ∈ J', gi z ∈ I ∧ g (gi z) = z := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hgil y (hIc hy)]
    exact ⟨hy, rfl⟩
  have hgic : ContinuousOn gi J' := by
    refine N9_4Redraw.continuousOn_leftInv (f := g) isCompact_Icc hgc (s := J') (g := gi)
      (fun z hz => hIc (hgiI z hz).1) (fun z hz => (hgiI z hz).2) hgil
  have hgim : StrictMonoOn gi J' := by
    intro z hz z' hz' hzz
    refine (hgm.lt_iff_lt (hIc (hgiI z hz).1) (hIc (hgiI z' hz').1)).1 ?_
    rwa [(hgiI z hz).2, (hgiI z' hz').2]
  have crA : ShoreChart A .left F I u := by
    have hm : StrictMonoOn u J := by simpa [Side.select] using c.mono
    exact ⟨⟨U, hU, hF⟩, isOpen_Ioo, ordConnected_Ioo, c.cont.mono hIJ,
      by simpa [Side.select] using hm.mono hIJ, c.maps.mono_left hIJ, fun y hy => c.value y (hIJ hy)⟩
  have humono : StrictMonoOn u I := by simpa [Side.select] using crA.mono
  set u' : ℝ → ℝ := e ∘ u ∘ gi with hu'
  have huIco : MapsTo u I (Ico m1 1) := fun y hy => Ioo_subset_Ico_self (huI y hy)
  have crB : ShoreChart B .left G J' u' := by
    have h1 : MapsTo gi J' I := fun z hz => (hgiI z hz).1
    refine ⟨⟨V, hVcomp, hG⟩, hJ'e ▸ isOpen_Ioo, hJ'e ▸ ordConnected_Ioo, ?_, ?_, ?_, ?_⟩
    · exact hec.comp (crA.cont.comp hgic h1) fun z hz => huIco (h1 hz)
    · have : StrictMonoOn u' J' := fun z hz z' hz' hzz =>
        hem (huIco (h1 hz)) (huIco (h1 hz')) (humono (h1 hz) (h1 hz') (hgim hz hz' hzz))
      simpa [Side.select] using this
    · intro z hz
      have := hmaps (huI _ (h1 hz))
      exact ⟨hm2.1.trans this.1, this.2⟩
    · intro z hz
      have hy := h1 hz
      have h2 : realPt z = pt (ψ (gi z)) := by
        rw [← hgψ _ hy, (hgiI z hz).2]
        rfl
      rw [h2, hGψ _ (hIX _ hy), show pt ((gi z : ℝ) : ℂ) = realPt (gi z) from rfl, crA.value _ hy]
      exact her _ (huIco hy)
  -- the edge rule, in the two charts, read in the half-disc
  set W : Window := ⟨D1, hD1o⟩ with hW
  have hflat : FlatEdge W I := by
    refine ⟨isOpen_Ioo, fun y hy => ⟨s / 2, by linarith, ?_⟩⟩
    have hsub : Metric.ball (y : ℂ) (s / 2) ⊆ Metric.ball (x : ℂ) s := by
      refine Metric.ball_subset_ball' ?_
      rw [Complex.isometry_ofReal.dist_eq, Real.dist_eq]
      have : |y - x| < s / 2 := abs_lt.2 ⟨by linarith [hy.1], by linarith [hy.2]⟩
      linarith
    show D1 ∩ Metric.ball (y : ℂ) (s / 2) = Metric.ball (y : ℂ) (s / 2) ∩ H0
    ext z
    exact ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, hsub h.1⟩, h.1⟩⟩
  have hcψ : Conf ψ W hWin := ⟨hψd, hψi, hψH⟩
  have hcid : Conf id W hWin := ⟨differentiableOn_id, injOn_id _, fun z hz => hz.1⟩
  have hnW : ∀ y ∈ I, 𝓝[points W] (y : ℂ) ≤ 𝓝[X1] (y : ℂ) := fun y _ => nhdsWithin_mono _ hD1X
  have eψ : EdgeChart ψ W hWin I J' g := by
    refine ⟨hcψ, hflat, fun y hy => ⟨mem_image_of_mem _ hy, ?_⟩⟩
    rw [hgψ y hy]
    exact (hψc (y : ℂ) (hIX y hy)).mono_left (hnW y hy)
  have eid : EdgeChart id W hWin I I id :=
    ⟨hcid, hflat, fun y hy => ⟨hy, (continuous_id.tendsto (y : ℂ)).mono_left nhdsWithin_le_nhds⟩⟩
  set hfA := chg γ hWin (localCoord F) h with hhA
  set hfB := chg γ hWin (localCoord G) h with hhB
  have rB := (hB.edge .left G J' u' crB (fun _ => 0) continuousOn_const W ψ I g eψ).2.2
  have rA := (hA.edge .left F I u crA (fun _ => 0) continuousOn_const W id I id eid).2.2
  have hchg : chg γ W ψ hfB = chg γ W id hfA := by
    have hcfA := MoT.Pf.S18_N4.conf_chart hA.finish crA
    have hcfB := MoT.Pf.S18_N4.conf_chart hB.finish crB
    rw [hhA, hhB, MoT.chg_comp γ hcfB.1 hcψ, MoT.chg_comp γ hcfA.1 hcid]
    have heq : EqOn (localCoord G ∘ ψ) (localCoord F ∘ id) (points W) := by
      intro z hz
      show value (G (pt (ψ z))) = value (F (pt z))
      rw [hGψ z (hD1X hz)]
    refine IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => ?_
    have hd := heq.deriv W.isOpen hz
    simp only [corr, hd]
  have hlen : ∀ S ⊆ I, MeasurableSet S → qLenOn γ I hfA S = qLenOn γ J' hfB (g '' S) := by
    intro S hS hSm
    have h1 := rB S hS hSm
    have h2 := rA S hS hSm
    rw [regular_zero, add_zero] at h1 h2
    rw [hchg] at h1
    simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one, setLIntegral_one, image_id] at h1 h2
    rw [h2, edgeLen_half, edgeLen_half] at h1
    exact h1
  -- the two lengths
  have hmsub : ∀ (C : ShoreChart A .left F I u), ∀ S ⊆ I, MeasurableSet S →
      wallLen γ h A (u '' S) = qLenOn γ I hfA S := by
    intro C S hS hSm
    have h1 := (hA.len .left).2 F I u C
    have hum : MeasurableSet (u '' S) := hSm.image_of_continuousOn_injOn (C.cont.mono hS) (C.injOn.mono hS)
    have h2 := congrArg (fun μ : Measure ℝ => μ (u '' S)) h1
    rw [Measure.restrict_apply hum, inter_eq_left.2 (image_mono hS),
      Measure.map_apply_of_aemeasurable (C.cont.aemeasurable isOpen_Ioo.measurableSet) hum,
      Measure.restrict_apply' isOpen_Ioo.measurableSet, C.injOn.preimage_image_inter hS] at h2
    exact h2
  refine ⟨I, crA, ⟨by linarith, by linarith⟩, hIJ, fun S hS hSm => ?_⟩
  have hgS : g '' S ⊆ J' := image_mono hS
  have hgSm : MeasurableSet (g '' S) :=
    hSm.image_of_continuousOn_injOn (hgc.mono (hS.trans hIc)) (hgm.injOn.mono (hS.trans hIc))
  have himg : u' '' (g '' S) = e '' (u '' S) := by
    rw [image_image, image_image]
    refine image_congr fun y hy => ?_
    show e (u (gi (g y))) = e (u y)
    rw [hgil y (hIc (hS hy))]
  have hBS : wallLen γ h B (u' '' (g '' S)) = qLenOn γ J' hfB (g '' S) := by
    have hJm : MeasurableSet J' := crB.isOpen.measurableSet
    have h1 := (hB.len .left).2 G J' u' crB
    have hum : MeasurableSet (u' '' (g '' S)) :=
      hgSm.image_of_continuousOn_injOn (crB.cont.mono hgS) (crB.injOn.mono hgS)
    have h2 := congrArg (fun μ : Measure ℝ => μ (u' '' (g '' S))) h1
    rw [Measure.restrict_apply hum, inter_eq_left.2 (image_mono hgS),
      Measure.map_apply_of_aemeasurable (crB.cont.aemeasurable hJm) hum,
      Measure.restrict_apply' hJm, crB.injOn.preimage_image_inter hgS] at h2
    exact h2
  rw [hmsub crA S hS hSm, hlen S hS hSm, ← hBS, himg]

/-! ### The whole tail -/

/-- The length of `A` on a set after the merger is at most the length of `B` on its image. -/
lemma le_length {γ : ℝ} {h : PlaneField} {A B : Curve} (hA : Walled γ h A) (hB : Walled γ h B) {m1 m2 : ℝ}
    (hm1 : m1 ∈ Ioo (0 : ℝ) 1) (hm2 : m2 ∈ Ioo (0 : ℝ) 1) {e : ℝ → ℝ} (hec : ContinuousOn e (Ico m1 1))
    (hem : StrictMonoOn e (Ico m1 1)) (hmaps : MapsTo e (Ioo m1 1) (Ioo m2 1))
    (her : ∀ v ∈ Ico m1 1, A.run v = B.run (e v)) (hsurj : ∀ w ∈ Ico m2 1, B.run w ∈ A.trace)
    (hstart : A.run m1 = B.run m2)
    (HT : wallLen γ h A {a ∈ Ioo m1 1 | A.run a ∈ B.run '' Ico 0 m2} = 0)
    {E : Set ℝ} (hE : MeasurableSet E) (hEs : E ⊆ Ioo m1 1) :
    wallLen γ h A E ≤ wallLen γ h B (e '' E) := by
  set ν := wallLen γ h A with hν
  -- the exceptional times
  set K : Set ℝ := {a ∈ Ioo m1 1 | A.run a ∈ B.run '' Icc 0 m2} with hK
  have hK0 : ν K = 0 := by
    refine measure_mono_null (fun a ha => ?_) (measure_union_null HT hA.mult)
    obtain ⟨w, hw, hwa⟩ := ha.2
    rcases hw.2.eq_or_lt with h2 | h2
    · right
      have haI : a ∈ unitInterval := ⟨hm1.1.le.trans ha.1.1.le, ha.1.2.le⟩
      exact ⟨haI, mem_multiple haI (Ioo_subset_Icc_self hm1) ha.1.1.ne' (by rw [← hwa, h2, hstart])⟩
    · left
      exact ⟨ha.1, w, ⟨hw.1, h2⟩, hwa⟩
  -- a countable cover of the others by good intervals
  let P : Set ℝ → Prop := fun W => IsOpen W ∧
    ∀ T ⊆ W, MeasurableSet T → T ⊆ Ioo m1 1 → ν T = wallLen γ h B (e '' T)
  let V : {W : Set ℝ // P W} → Set ℝ := fun W => W.1
  obtain ⟨T, hT, hTV⟩ := TopologicalSpace.isOpen_iUnion_countable V fun W => W.2.1
  have hcover : E ⊆ (⋃ W ∈ T, V W) ∪ (K ∪ (seen A .left)ᶜ) := by
    intro a ha
    by_cases haK : a ∈ K
    · exact Or.inr (Or.inl haK)
    by_cases has : a ∈ seen A .left
    swap
    · exact Or.inr (Or.inr has)
    left
    obtain ⟨F, J, u, c, x, hx, rfl⟩ := has
    have hux := hEs ha
    obtain ⟨I, crA, hxI, -, hI⟩ := local_length hA hB hm1 hm2 hec hem hmaps her hsurj c hx hux
      fun hc => haK ⟨hux, hc⟩
    have hPW : P (u '' I) := by
      refine ⟨isOpen_chart_image crA, fun S hS hSm _ => ?_⟩
      have h1 : MeasurableSet (I ∩ u ⁻¹' S) := by
        have h2 := crA.isOpen.measurableSet.subtype_image (crA.cont.domRestrict.measurable hSm)
        have e2 : Subtype.val '' (I.domRestrict u ⁻¹' S) = I ∩ u ⁻¹' S := by
          ext y
          constructor
          · rintro ⟨⟨z, hz⟩, h, rfl⟩; exact ⟨hz, h⟩
          · rintro ⟨hz, h⟩; exact ⟨⟨y, hz⟩, h, rfl⟩
        rwa [e2] at h2
      have h3 : u '' (I ∩ u ⁻¹' S) = S := by
        rw [image_inter_preimage, inter_eq_right.2 hS]
      have h4 := hI _ inter_subset_left h1
      rwa [h3] at h4
    have : u x ∈ ⋃ W, V W := mem_iUnion.2 ⟨⟨_, hPW⟩, mem_image_of_mem _ hxI⟩
    rwa [← hTV] at this
  have hmain : ν (E ∩ ⋃ W ∈ T, V W) ≤ wallLen γ h B (e '' E) := by
    rcases T.eq_empty_or_nonempty with h0 | h0
    · rw [h0]; simp
    obtain ⟨w, hw⟩ := hT.exists_eq_range h0
    have hun : (⋃ W ∈ T, V W) = ⋃ n, V (w n) := by rw [hw, biUnion_range]
    set d : ℕ → Set ℝ := disjointed fun n => E ∩ V (w n) with hd
    have hdm : ∀ n, MeasurableSet (d n) :=
      fun n => MeasurableSet.disjointed (fun k => hE.inter (w k).2.1.measurableSet) n
    have hds : ∀ n, d n ⊆ E ∩ V (w n) := fun n => disjointed_subset _ n
    have hdE : ∀ n, d n ⊆ Ioo m1 1 := fun n => ((hds n).trans inter_subset_left).trans hEs
    have hinj : InjOn e (Ioo m1 1) := hem.injOn.mono Ioo_subset_Ico_self
    have hdisj : Pairwise (Function.onFun Disjoint fun n => e '' d n) := by
      intro i j hij
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
      have := hinj (hdE j hq) (hdE i hp) hqp
      rw [this] at hq
      exact disjoint_left.1 (disjoint_disjointed _ hij) hp hq
    have him : ∀ n, MeasurableSet (e '' d n) := fun n =>
      (hdm n).image_of_continuousOn_injOn (hec.mono ((hdE n).trans Ioo_subset_Ico_self)) (hinj.mono (hdE n))
    rw [hun, inter_iUnion, ← iUnion_disjointed, ← hd,
      measure_iUnion (disjoint_disjointed _) hdm]
    have h1 : ∀ n, ν (d n) = wallLen γ h B (e '' d n) := fun n =>
      (w n).2.2 _ ((hds n).trans inter_subset_right) (hdm n) (hdE n)
    rw [tsum_congr h1, ← measure_iUnion hdisj him]
    exact measure_mono (iUnion_subset fun n => image_mono ((hds n).trans inter_subset_left))
  have hsplit : E ⊆ (E ∩ ⋃ W ∈ T, V W) ∪ (K ∪ (seen A .left)ᶜ) := fun a ha =>
    (hcover ha).imp (fun h => ⟨ha, h⟩) id
  refine (measure_mono hsplit).trans ((measure_union_le _ _).trans ?_)
  rw [measure_union_null hK0 (hA.len .left).1, add_zero]
  exact hmain

/-- **Two merged walks give their common tail the same length.** -/
theorem tail_length {γ : ℝ} {h : PlaneField} {A B : Curve} (hA : Walled γ h A) (hB : Walled γ h B) {m : ℝ × ℝ}
    (hm : IsLeast (A.tailPairs B) m)
    (HA : wallLen γ h A {a ∈ Ioo m.1 1 | A.run a ∈ B.run '' Ico 0 m.2} = 0)
    (HB : wallLen γ h B {b ∈ Ioo m.2 1 | B.run b ∈ A.run '' Ico 0 m.1} = 0) :
    ∀ p ∈ A.tailPairs B, wallLen γ h A (Icc m.1 p.1) = wallLen γ h B (Icc m.2 p.2) := by
  intro p hp
  obtain ⟨hm1, hm2, hmp⟩ := hm.1
  have hle := hm.2 hp
  have nA := noStall hA
  have nB := noStall hB
  obtain ⟨e, hec, hem, he0, hemaps, hesurj, her⟩ := N34_4.tail_reparam nA nB hm1 hm2 hmp
  obtain ⟨f, hfc, hfm, hf0, hfmaps, hfsurj, hfr⟩ := N34_4.tail_reparam nB nA hm2 hm1 hmp.symm
  have open_maps : ∀ {k : ℝ → ℝ} {a b : ℝ}, a ∈ Ioo (0 : ℝ) 1 → StrictMonoOn k (Ico a 1) → k a = b →
      MapsTo k (Ico a 1) (Ico b 1) → MapsTo k (Ioo a 1) (Ioo b 1) := by
    intro k a b ha hk h0 hmk v hv
    have h1 := hk (left_mem_Ico.2 ha.2) (Ioo_subset_Ico_self hv) hv.1
    rw [h0] at h1
    exact ⟨h1, (hmk (Ioo_subset_Ico_self hv)).2⟩
  have heo := open_maps hm1 hem he0 hemaps
  have hfo := open_maps hm2 hfm hf0 hfmaps
  have hI : ∀ {a v : ℝ}, a ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo a 1 → v ∈ Icc (0 : ℝ) 1 := fun ha hv =>
    ⟨ha.1.le.trans hv.1.le, hv.2.le⟩
  -- the two reparametrizations are inverse to each other
  have inverse : ∀ {C C' : Curve} (hC : Walled γ h C) {a a' : ℝ} {k k' : ℝ → ℝ}, a ∈ Ioo (0 : ℝ) 1 →
      a' ∈ Ioo (0 : ℝ) 1 → ContinuousOn k (Ico a 1) → StrictMonoOn k (Ico a 1) → MapsTo k (Ioo a 1) (Ioo a' 1) →
      (∀ v ∈ Ico a 1, C.run v = C'.run (k v)) → ContinuousOn k' (Ico a' 1) → MapsTo k' (Ioo a' 1) (Ioo a 1) →
      (∀ v ∈ Ico a' 1, C'.run v = C.run (k' v)) → ∀ v ∈ Ioo a 1, k' (k v) = v := by
    intro C C' hC a a' k k' ha ha' hkc hkm hkmaps hkr hk'c hk'maps hk'r v hv
    have h1 : EqOn id (k' ∘ k) (Ioo a 1) := by
      refine eq_of_run_eq hC continuousOn_id strictMonoOn_id (fun w hw => hI ha hw) ?_ ?_ ?_
      · exact (hk'c.mono Ioo_subset_Ico_self).comp (hkc.mono Ioo_subset_Ico_self) hkmaps
      · exact fun w hw => hI ha (hk'maps (hkmaps hw))
      · intro w hw
        show C.run w = C.run (k' (k w))
        rw [hkr w (Ioo_subset_Ico_self hw), hk'r _ (Ioo_subset_Ico_self (hkmaps hw))]
    exact (h1 hv).symm
  have hfe := inverse hA hm1 hm2 hec hem heo her hfc hfo hfr
  have hef := inverse hB hm2 hm1 hfc hfm hfo hfr hec heo her
  -- the given pair of tails is matched
  obtain ⟨hp1, hp2, hpp⟩ := hp
  obtain ⟨e', he'c, -, he'0, he'maps, -, he'r⟩ := N34_4.tail_reparam nA nB hp1 hp2 hpp
  have hep : e p.1 = p.2 := by
    have hsub : Ioo p.1 1 ⊆ Ioo m.1 1 := Ioo_subset_Ioo_left hle.1
    have h1 : EqOn e e' (Ioo p.1 1) := by
      refine eq_of_run_eq hB (hec.mono (hsub.trans Ioo_subset_Ico_self))
        (hem.mono (hsub.trans Ioo_subset_Ico_self)) (fun v hv => hI hm2 (heo (hsub hv)))
        (he'c.mono Ioo_subset_Ico_self) (fun v hv => ?_) fun v hv => ?_
      · have := he'maps (Ioo_subset_Ico_self hv)
        exact ⟨hp2.1.le.trans this.1, this.2.le⟩
      · rw [← her v (Ioo_subset_Ico_self (hsub hv)), he'r v (Ioo_subset_Ico_self hv)]
    have hne : (𝓝[Ioo p.1 1] p.1).NeBot := left_nhdsWithin_Ioo_neBot hp1.2
    have hpm : p.1 ∈ Ico m.1 1 := ⟨hle.1, hp1.2⟩
    have t1 : Tendsto e (𝓝[Ioo p.1 1] p.1) (𝓝 (e p.1)) :=
      (hec p.1 hpm).mono_left (nhdsWithin_mono _ (hsub.trans Ioo_subset_Ico_self))
    have t2 : Tendsto e' (𝓝[Ioo p.1 1] p.1) (𝓝 (e' p.1)) :=
      (he'c p.1 (left_mem_Ico.2 hp1.2)).mono_left (nhdsWithin_mono _ Ioo_subset_Ico_self)
    have t3 := t1.congr' (eventually_mem_nhdsWithin.mono fun v hv => h1 hv)
    rw [tendsto_nhds_unique t3 t2, he'0]
  have hpm : p.1 ∈ Ico m.1 1 := ⟨hle.1, hp1.2⟩
  have hm1m : m.1 ∈ Ico m.1 1 := left_mem_Ico.2 hm1.2
  have hsubI : Icc m.1 p.1 ⊆ Ico m.1 1 := fun v hv => ⟨hv.1, hv.2.trans_lt hp1.2⟩
  have himg : e '' Ioo m.1 p.1 = Ioo m.2 p.2 := by
    rw [← he0, ← hep]
    refine Subset.antisymm ?_ (intermediate_value_Ioo hle.1 (hec.mono hsubI))
    rintro _ ⟨v, hv, rfl⟩
    have hvm : v ∈ Ico m.1 1 := hsubI (Ioo_subset_Icc_self hv)
    exact ⟨hem hm1m hvm hv.1, hem hvm hpm hv.2⟩
  have hsubo : Ioo m.1 p.1 ⊆ Ioo m.1 1 := Ioo_subset_Ioo_right hp1.2.le
  have himg' : f '' Ioo m.2 p.2 = Ioo m.1 p.1 := by
    rw [← himg, image_image]
    conv_rhs => rw [← image_id (Ioo m.1 p.1)]
    exact image_congr fun v hv => hfe v (hsubo hv)
  have hsuA : ∀ w ∈ Ico m.2 1, B.run w ∈ A.trace := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hesurj hw
    exact ⟨v, ⟨hm1.1.le.trans hv.1, hv.2.le⟩, her v hv⟩
  have hsuB : ∀ w ∈ Ico m.1 1, A.run w ∈ B.trace := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := hfsurj hw
    exact ⟨v, ⟨hm2.1.le.trans hv.1, hv.2.le⟩, hfr v hv⟩
  have hstart : A.run m.1 = B.run m.2 := by rw [her m.1 hm1m, he0]
  have l1 := le_length hA hB hm1 hm2 hec hem heo her hsuA hstart HA (measurableSet_Ioo (a := m.1) (b := p.1)) hsubo
  have l2 := le_length hB hA hm2 hm1 hfc hfm hfo hfr hsuB hstart.symm HB
    (measurableSet_Ioo (a := m.2) (b := p.2)) (Ioo_subset_Ioo_right hp2.2.le)
  rw [himg] at l1
  rw [himg'] at l2
  have : NullSingletonClass (wallLen γ h A) := ⟨hA.atom⟩
  have : NullSingletonClass (wallLen γ h B) := ⟨hB.atom⟩
  rw [← measure_congr Ioo_ae_eq_Icc, ← measure_congr Ioo_ae_eq_Icc]
  exact le_antisymm l1 l2

/-- The clause `tails` at the times of `S`, from the walks, the merge clause and the contacts. -/
theorem tails_of {γ : ℝ} {h : PlaneField} {c : Contour} {S : Set ℝ}
    (HW : ∀ t ∈ S, ∀ i, Walled γ h (walk (γ ^ 2) c t i)) (HM : Merges γ c S) (HT : TailContacts γ h c S) :
    ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ∀ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
      ∀ p ∈ A.tailPairs B, wallLen γ h A (Icc (A.merger B).1 p.1) = wallLen γ h B (Icc (A.merger B).2 p.2) := by
  intro s hs t ht hst i A B
  have hm : IsLeast (A.tailPairs B) (A.merger B) := HM s hs t ht hst i
  have hm' : IsLeast (B.tailPairs A) (B.merger A) := HM t ht s hs hst.symm i
  have swap : ∀ (C C' : Curve) (q : ℝ × ℝ), q ∈ C.tailPairs C' → q.swap ∈ C'.tailPairs C :=
    fun C C' q hq => ⟨hq.2.1, hq.1, hq.2.2.symm⟩
  have hsw : B.merger A = (A.merger B).swap := by
    refine le_antisymm (hm'.2 (swap _ _ _ hm.1)) ?_
    have h1 := hm.2 (swap _ _ _ hm'.1)
    exact ⟨h1.2, h1.1⟩
  have HA := (HT s hs t ht hst i).null (HW s hs i).len (HW s hs i).atom
  have HB := (HT t ht s hs hst.symm i).null (HW t ht i).len (HW t ht i).atom
  change wallLen γ h B {b ∈ Ioo (B.merger A).1 1 | B.run b ∈ A.run '' Ico 0 (B.merger A).2} = 0 at HB
  rw [hsw] at HB
  exact tail_length (HW s hs i) (HW t ht i) hm HA HB

/-- **18.N18.6, clause `tails`.** At the marks, the fixed times and almost every tuple of further times, two merged walks
give the common tail the same length. -/
theorem tails {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ)
    (HM : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      Merges γ c (markTimes c z ∪ range T ∪ range s))
    (HT : ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      TailContacts γ (h x) c (markTimes c z ∪ range T ∪ range s)) :
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      let c := quantumCurve γ (h x) (ξ x)
      let S := markTimes c z ∪ range T ∪ range s
      ∀ u ∈ S, ∀ t ∈ S, u ≠ t → ∀ i, let A := walk (γ ^ 2) c u i; let B := walk (γ ^ 2) c t i
        ∀ p ∈ A.tailPairs B,
          wallLen γ (h x) A (Icc (A.merger B).1 p.1) = wallLen γ (h x) B (Icc (A.merger B).2 p.2) := by
  filter_upwards [MoT.Pf.S18_N4.n18_4 γ hγ P h ξ hC z T, MoT.Pf.S18_N4.n18_4_edge γ hγ P h ξ hC z T, HM, HT]
    with x hL hE hM hT
  have h1 := ae_times (n := n) (S := markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T)
    (p := fun t => ∀ i, Walled γ (h x) (walk (γ ^ 2) (quantumCurve γ (h x) (ξ x)) t i))
    (fun t ht i => by
      obtain ⟨⟨-, hf, hl⟩, ⟨a, b, c, -, -⟩, d⟩ := hL.1 t ht i
      exact ⟨hf, hl, a, b, c, d, hE.1 t ht i⟩)
    (by
      filter_upwards [hL.2, hE.2] with t ht ht' i
      obtain ⟨⟨-, hf, hl⟩, ⟨a, b, c, -, -⟩, d⟩ := ht i
      exact ⟨hf, hl, a, b, c, d, ht' i⟩)
  filter_upwards [h1, hM, hT] with s hs hm ht
  exact tails_of hs hm ht

end MoT.Pf.S18_N6t
