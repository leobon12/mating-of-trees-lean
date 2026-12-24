/-
19.N19.5: what is needed about conformal maps at a straight edge.

A bounded holomorphic map of a half disk into a disk, followed by a chart of a domain, which tends to a point outside the
domain at every point of the diameter, tends to a point of the circle there (`bdry_lima`).  A holomorphic map of a half disk
into the half plane with real limits on the diameter has increasing boundary values (`refl_monoa`).
-/
import IGBlueprint.Lib.ArcNonconstancy
import IGBlueprint.Lib.N6_4Cluster
import QuantumZipper.Proofs.Zipper.FieldLawler3Refl

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric Complex IGBlueprint
open scoped Real ComplexConjugate

namespace MoT.Pf.S19_N5la

/-- The half disk with centre `x` on the real line. -/
def hda (x r : ℝ) : Set ℂ := ball (x : ℂ) r ∩ {z | 0 < z.im}

theorem isOpen_hda (x r : ℝ) : IsOpen (hda x r) := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)

theorem convex_hda (x r : ℝ) : Convex ℝ (hda x r) :=
  (convex_ball _ _).inter (convex_halfSpace_gt (f := fun z : ℂ => z.im) imLm.isLinear 0)

theorem up_mema {x r t ε : ℝ} (hε : 0 < ε) (h : |t - x| + ε < r) : (t : ℂ) + ε * I ∈ hda x r := by
  refine ⟨?_, by simp [hε]⟩
  rw [mem_ball, dist_eq_norm]
  calc ‖(t : ℂ) + ε * I - x‖ = ‖((t - x : ℝ) : ℂ) + ε * I‖ := by push_cast; ring_nf
    _ ≤ ‖((t - x : ℝ) : ℂ)‖ + ‖(ε : ℂ) * I‖ := norm_add_le _ _
    _ = |t - x| + ε := by
      rw [norm_mul, norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos hε]
    _ < r := h

theorem abs_lt_of_mema {x r t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) : |t - x| < r := by
  rw [abs_sub_lt_iff]; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem neBot_hda {x r t : ℝ} (ht : t ∈ Ioo (x - r) (x + r)) : (𝓝[hda x r] (t : ℂ)).NeBot := by
  refine mem_closure_iff_nhdsWithin_neBot.1 (Metric.mem_closure_iff.2 fun δ hδ => ?_)
  have h1 := abs_lt_of_mema ht
  set ε := min (δ / 2) ((r - |t - x|) / 2) with hεd
  have hε : 0 < ε := lt_min (half_pos hδ) (by linarith)
  have h2 : ε ≤ (r - |t - x|) / 2 := min_le_right _ _
  refine ⟨(t : ℂ) + ε * I, up_mema hε (by linarith), ?_⟩
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hε]
  exact (min_le_left _ _).trans_lt (half_lt_self hδ)

/-! ### A connected set of the circle with two points has an arc -/

theorem sinformula (α β θ : ℝ) (h : Real.sin ((β - α) / 2) ≠ 0) :
    ((cis θ - cis α) / (cis β - cis α)).im =
      Real.sin ((θ - β) / 2) * Real.sin ((θ - α) / 2) / Real.sin ((β - α) / 2) := by
  have key : ∀ a b : ℝ, cis a - cis b = cis ((a + b) / 2) * (2 * I * Real.sin ((a - b) / 2)) := by
    intro a b
    have h1 : cis a = cis ((a + b) / 2) * cis ((a - b) / 2) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : cis b = cis ((a + b) / 2) * cis (-((a - b) / 2)) := by
      unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]
    unfold cis
    rw [ofReal_neg ((a - b) / 2), Complex.exp_mul_I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ofReal_sin]
    ring
  have h3 : cis ((θ + α) / 2) = cis ((β + α) / 2) * cis ((θ - β) / 2) := by
    unfold cis; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h4 : cis ((β + α) / 2) ≠ 0 := Complex.exp_ne_zero _
  have h5 : (Real.sin ((β - α) / 2) : ℂ) ≠ 0 := ofReal_ne_zero.2 h
  have h6 : (cis θ - cis α) / (cis β - cis α) =
      cis ((θ - β) / 2) * ((Real.sin ((θ - α) / 2) / Real.sin ((β - α) / 2) : ℝ) : ℂ) := by
    rw [key θ α, key β α, h3, ofReal_div]
    field_simp
  rw [h6, im_mul_ofReal]
  have h7 : (cis ((θ - β) / 2)).im = Real.sin ((θ - β) / 2) := by
    unfold cis; rw [Complex.exp_ofReal_mul_I_im]
  rw [h7]; ring

theorem chord_zeroa {A B ζ : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hζ : ‖ζ‖ = 1) (hAB : B ≠ A)
    (h : ((ζ - A) / (B - A)).im = 0) : ζ = A ∨ ζ = B := by
  set s : ℝ := ((ζ - A) / (B - A)).re with hs
  have hq : (ζ - A) / (B - A) = (s : ℂ) := Complex.ext (by simp [hs]) (by simpa using h)
  have hd : B - A ≠ 0 := sub_ne_zero.2 hAB
  have hz : ζ = A + s * (B - A) := by rw [← hq]; field_simp; ring
  have n1 : normSq A = 1 := by rw [normSq_eq_norm_sq, hA, one_pow]
  have n2 : normSq B = 1 := by rw [normSq_eq_norm_sq, hB, one_pow]
  have n3 : normSq ζ = 1 := by rw [normSq_eq_norm_sq, hζ, one_pow]
  have n4 : 0 < normSq (B - A) := normSq_pos.2 hd
  have key : normSq (A + s * (B - A)) = (1 - s) * normSq A + s * normSq B - s * (1 - s) * normSq (B - A) := by
    simp only [normSq_apply, add_re, add_im, mul_re, mul_im, sub_re, sub_im, ofReal_re, ofReal_im]; ring
  rw [← hz, n1, n2, n3] at key
  have : s * (1 - s) * normSq (B - A) = 0 := by linear_combination key
  rcases mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_right n4.ne') with h0 | h1
  · left; rw [hz, h0]; simp
  · right
    have : s = 1 := by linarith
    rw [hz, this]; push_cast; ring

theorem cis_periodica (a : ℝ) : cis (a + 2 * π) = cis a := by
  unfold cis
  rw [ofReal_add, add_mul, Complex.exp_add]
  have : Complex.exp (((2 * π : ℝ) : ℂ) * I) = 1 := by
    rw [ofReal_mul, ofReal_ofNat]; exact Complex.exp_two_pi_mul_I
  rw [this, mul_one]

theorem arc_of_preconnecteda {S : Set ℂ} (hS : IsPreconnected S) (hc : ∀ ζ ∈ S, ‖ζ‖ = 1) {ζ₁ ζ₂ : ℂ} (h1 : ζ₁ ∈ S)
    (h2 : ζ₂ ∈ S) (hne : ζ₁ ≠ ζ₂) : ∃ a b : ℝ, a < b ∧ ∀ t ∈ Ioo a b, cis t ∈ S := by
  have hcis : ∀ ζ : ℂ, ‖ζ‖ = 1 → ∃ a : ℝ, cis a = ζ := fun ζ h =>
    ⟨arg ζ, by have := norm_mul_exp_arg_mul_I ζ; rw [h, ofReal_one, one_mul] at this; exact this⟩
  obtain ⟨a, ha⟩ := hcis ζ₁ (hc _ h1)
  obtain ⟨b₀, hb₀⟩ := hcis ζ₂ (hc _ h2)
  -- choose the argument of `ζ₂` in `(a, a + 2π)`
  have h2π : (0 : ℝ) < 2 * π := by positivity
  set b := toIocMod h2π a b₀ with hbd
  have hbI : b ∈ Ioc a (a + 2 * π) := toIocMod_mem_Ioc h2π a b₀
  have hb : cis b = ζ₂ := by
    have hper : Function.Periodic cis (2 * π) := cis_periodica
    rw [hbd, toIocMod, hper.sub_zsmul_eq, hb₀]
  have hbne : b ≠ a + 2 * π := fun h => hne (by rw [← ha, ← hb, h, cis_periodica])
  have hab : a < b := hbI.1
  have hba : b < a + 2 * π := lt_of_le_of_ne hbI.2 hbne
  by_contra hcon
  push_neg at hcon
  obtain ⟨α, hα, hαS⟩ := hcon a b hab
  obtain ⟨β, hβ, hβS⟩ := hcon b (a + 2 * π) hba
  have hsin : 0 < Real.sin ((β - α) / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.2, hβ.1]) (by linarith [hα.1, hβ.2])
  have hAB : cis β ≠ cis α := fun h => by
    have := sinformula α β ((α + β) / 2) hsin.ne'
    rw [h, sub_self, div_zero, zero_im] at this
    have s1 : 0 < Real.sin (((α + β) / 2 - α) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.2, hβ.1]) (by linarith [hα.1, hβ.2])
    have s2 : Real.sin (((α + β) / 2 - β) / 2) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hα.2, hβ.1]) (by linarith [hα.1, hβ.2])
    have := div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos s2 s1) hsin
    linarith
  set F : ℂ → ℝ := fun ζ => ((ζ - cis α) / (cis β - cis α)).im with hF
  have hFc : Continuous F := continuous_im.comp ((continuous_id.sub continuous_const).div_const _)
  have hp : 0 < F ζ₁ := by
    have e : ζ₁ = cis (a + 2 * π) := by rw [cis_periodica, ha]
    simp only [hF]
    rw [e, sinformula _ _ _ hsin.ne']
    refine div_pos (mul_pos ?_ ?_) hsin
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hβ.2]) (by linarith [hβ.1, hab])
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.2, hba]) (by linarith [hα.1])
  have hn : F ζ₂ < 0 := by
    simp only [hF]
    rw [← hb, sinformula _ _ _ hsin.ne']
    refine div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos ?_ ?_) hsin
    · exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith [hβ.1]) (by linarith [hβ.2, hab])
    · exact Real.sin_pos_of_pos_of_lt_pi (by linarith [hα.2]) (by linarith [hα.1, hba])
  obtain ⟨ζ, hζS, hζ0⟩ := hS.intermediate_value h2 h1 hFc.continuousOn ⟨hn.le, hp.le⟩
  have hA1 : ‖cis α‖ = 1 := Complex.norm_exp_ofReal_mul_I α
  have hB1 : ‖cis β‖ = 1 := Complex.norm_exp_ofReal_mul_I β
  rcases chord_zeroa hA1 hB1 (hc ζ hζS) hAB hζ0 with h | h
  · exact hαS (h ▸ hζS)
  · exact hβS (h ▸ hζS)

/-! ### The limit at the edge -/

theorem bdry_lima {g : SphereMap} {W : Region} (hg : Extended g disc W) {Φ : ℂ → ℂ} {x r : ℝ}
    (hc : ContinuousOn Φ (hda x r)) (hΦ : ∀ z ∈ hda x r, ‖Φ z‖ < 1) {t : ℝ} (ht : t ∈ Ioo (x - r) (x + r))
    {p : Sph} (hp : p ∉ W) (hlim : Tendsto (fun z => g (pt (Φ z))) (𝓝[hda x r] (t : ℂ)) (𝓝 p)) :
    ∃ θ : ℂ, ‖θ‖ = 1 ∧ Tendsto Φ (𝓝[hda x r] (t : ℂ)) (𝓝 θ) ∧ g (pt θ) = p := by
  haveI := neBot_hda ht
  set l := 𝓝[hda x r] (t : ℂ) with hl
  have hK : IsCompact (closedBall (0 : ℂ) 1) := isCompact_closedBall _ _
  have hev : ∀ᶠ z in l, Φ z ∈ closedBall (0 : ℂ) 1 := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact mem_closedBall_zero_iff.2 (hΦ z hz).le
  have hpre := IGBlueprint.Lib.N6_4.isPreconnected_clusterSet (l := l) (g := Φ) hK hev (fun s hs => by
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.1 hs
    refine ⟨ball (t : ℂ) ε ∩ hda x r, ?_, hsub, ?_⟩
    · exact inter_mem (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε)) self_mem_nhdsWithin
    · exact ((convex_ball _ _).inter (convex_hda x r)).isPreconnected.image _ (hc.mono inter_subset_right))
  set S := {y | MapClusterPt y l Φ} with hS
  have hSK : ∀ ζ ∈ S, ζ ∈ closedBall (0 : ℂ) 1 := fun ζ hζ =>
    hK.isClosed.closure_subset ((show MapClusterPt ζ l Φ from hζ).clusterPt.mem_closure_of_mem _
      (Filter.mem_map.2 hev))
  have hmem : ∀ ζ ∈ S, ‖ζ‖ = 1 ∧ g (pt ζ) = p := by
    intro ζ hζ
    obtain ⟨U, hUl, hUt⟩ := mapClusterPt_iff_ultrafilter.1 (show MapClusterPt ζ l Φ from hζ)
    have hcl : pt ζ ∈ closure disc := by
      refine IGBlueprint.Lib.ArcNonconstancy.image_closedBall_subset ⟨ζ, hSK ζ hζ, rfl⟩
    have h1 : Tendsto (fun z => pt (Φ z)) U (𝓝[closure disc] (pt ζ)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(OnePoint.continuous_coe.tendsto ζ).comp hUt, ?_⟩
      have : ∀ᶠ z in (U : Filter ℂ), z ∈ hda x r := hUl self_mem_nhdsWithin
      filter_upwards [this] with z hz
      exact subset_closure (mem_image_of_mem pt (mem_ball_zero_iff.2 (hΦ z hz)))
    have h2 : Tendsto (fun z => g (pt (Φ z))) U (𝓝 (g (pt ζ))) := (hg.2 _ hcl).tendsto.comp h1
    have h3 : g (pt ζ) = p := tendsto_nhds_unique h2 (hlim.mono_left hUl)
    refine ⟨le_antisymm (mem_closedBall_zero_iff.1 (hSK ζ hζ)) (not_lt.1 fun h => hp ?_), h3⟩
    rw [← h3]
    exact hg.1.2.2.1.mapsTo (mem_image_of_mem pt (mem_ball_zero_iff.2 h))
  obtain ⟨θ, -, hθ⟩ := hK.exists_mapClusterPt (f := l) (u := Φ) (le_principal_iff.2 hev)
  have hsub : ∀ ζ ∈ S, ζ = θ := by
    intro ζ hζ
    by_contra hne
    obtain ⟨a, b, hab, harc⟩ := arc_of_preconnecteda hpre (fun z hz => (hmem z hz).1) hζ hθ hne
    exact IGBlueprint.Lib.ArcNonconstancy.not_const_on_arc hg hab p fun s hs => (hmem _ (harc s hs)).2
  refine ⟨θ, (hmem θ hθ).1, ?_, (hmem θ hθ).2⟩
  exact hK.tendsto_nhds_of_unique_mapClusterPt hev fun ζ _ hζ => hsub ζ hζ

/-! ### Increasing boundary values -/

theorem refl_monoa {ψ : ℂ → ℂ} {x r : ℝ} (hd : DifferentiableOn ℂ ψ (hda x r)) (hpos : ∀ z ∈ hda x r, 0 < (ψ z).im)
    {g : ℝ → ℝ} (hlim : ∀ t ∈ Ioo (x - r) (x + r), Tendsto ψ (𝓝[hda x r] (t : ℂ)) (𝓝 (g t : ℂ))) :
    StrictMonoOn g (Ioo (x - r) (x + r)) ∧ ContinuousOn g (Ioo (x - r) (x + r)) := by
  set ψb : ℂ → ℂ := fun z => if z.im = 0 then (g z.re : ℂ) else ψ z with hψb
  have hreI : ∀ z ∈ ball (x : ℂ) r, z.re ∈ Ioo (x - r) (x + r) := by
    intro z hz
    have h1 := (abs_re_le_norm (z - x)).trans_lt (by rw [← dist_eq_norm]; exact hz)
    rw [sub_re, ofReal_re, abs_sub_lt_iff] at h1
    exact ⟨by linarith [h1.2], by linarith [h1.1]⟩
  have hreal : ∀ z : ℂ, z.im = 0 → z = (z.re : ℂ) := fun z h => Complex.ext rfl (by simp [h])
  have hbar : ContinuousOn ψb (QuantumZipper.Hbar ∩ ball (x : ℂ) r) := by
    rintro z ⟨hz0, hzb⟩
    rcases (show 0 ≤ z.im from hz0).lt_or_eq with hz | hz
    · have hzh : z ∈ hda x r := ⟨hzb, hz⟩
      refine (((hd z hzh).continuousWithinAt.continuousAt ((isOpen_hda x r).mem_nhds hzh)).congr_of_eventuallyEq
        ?_).continuousWithinAt
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds hz] with w hw
      exact if_neg (ne_of_gt hw)
    · have e := hreal z hz.symm
      have ht := hreI z hzb
      have hval : ψb z = (g z.re : ℂ) := if_pos hz.symm
      refine Metric.continuousWithinAt_iff.2 fun ε hε => ?_
      obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.1 (hlim _ ht) (ε / 2) (half_pos hε)
      refine ⟨δ / 2, half_pos hδ, fun {w} hw hwz => ?_⟩
      rw [hval]
      rcases (show 0 ≤ w.im from hw.1).lt_or_eq with hw0 | hw0
      · have : ψb w = ψ w := if_neg (ne_of_gt hw0)
        rw [this]
        refine (hball ⟨hw.2, hw0⟩ ?_).trans (half_lt_self hε)
        rw [← e]; exact hwz.trans (half_lt_self hδ)
      · have : ψb w = (g w.re : ℂ) := if_pos hw0.symm
        rw [this]
        have htw := hreI w hw.2
        haveI := neBot_hda htw
        have hwt : dist (w.re : ℂ) (z.re : ℂ) < δ / 2 := by rw [← hreal w hw0.symm, ← e]; exact hwz
        have : dist (g w.re : ℂ) (g z.re : ℂ) ≤ ε / 2 := by
          refine le_of_tendsto ((hlim _ htw).dist tendsto_const_nhds) ?_
          have hn : ∀ᶠ y in 𝓝[hda x r] (w.re : ℂ), dist y (w.re : ℂ) < δ / 2 :=
            mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos hδ))
          filter_upwards [hn, self_mem_nhdsWithin] with y hy hyh
          refine (hball hyh ?_).le
          calc dist y (z.re : ℂ) ≤ dist y (w.re : ℂ) + dist (w.re : ℂ) (z.re : ℂ) := dist_triangle _ _ _
            _ < δ / 2 + δ / 2 := add_lt_add hy hwt
            _ = δ := add_halves δ
        exact this.trans_lt (half_lt_self hε)
  have hdbar : DifferentiableOn ℂ ψb (QuantumZipper.H ∩ ball (x : ℂ) r) := by
    have hsub : QuantumZipper.H ∩ ball (x : ℂ) r ⊆ hda x r := fun z hz => ⟨hz.2, hz.1⟩
    exact (hd.mono hsub).congr fun z hz => if_neg (ne_of_gt (show 0 < z.im from hz.1))
  have hbr : ∀ z ∈ ball (x : ℂ) r, z.im = 0 → (ψb z).im = 0 := fun z _ hz => by
    simp only [hψb, if_pos hz, ofReal_im]
  obtain ⟨G, hG, hEq, -⟩ := QuantumZipper.CA.exists_reflection_extension hdbar hbar hbr
  have hGr : ∀ s ∈ Ioo (x - r) (x + r), G (s : ℂ) = (g s : ℂ) := by
    intro s hs
    have hmem : (s : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact abs_lt_of_mema hs
    rw [hEq ⟨show 0 ≤ (s : ℂ).im by simp, hmem⟩]
    simp [hψb]
  have hder : ∀ t ∈ Ioo (x - r) (x + r), 0 < (deriv G t).re ∧ HasDerivAt g (deriv G t).re t := by
    intro t ht
    have h1 := abs_lt_of_mema ht
    have htb : (t : ℂ) ∈ ball (x : ℂ) r := by
      rw [mem_ball, dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; exact h1
    have hsub : ball (t : ℂ) (r - |t - x|) ⊆ ball (x : ℂ) r := by
      refine ball_subset_ball' ?_
      rw [dist_eq_norm, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hGd : HasDerivAt G (deriv G t) (t : ℂ) := (hG.differentiableAt (isOpen_ball.mem_nhds htb)).hasDerivAt
    have hpos' : ∀ z ∈ QuantumZipper.H ∩ ball (t : ℂ) (r - |t - x|), 0 < (G z).im := by
      intro z hz
      have hzb := hsub hz.2
      have hz0 : 0 < z.im := hz.1
      rw [hEq ⟨show 0 ≤ z.im from hz0.le, hzb⟩]
      rw [show ψb z = ψ z from if_neg (ne_of_gt hz0)]
      exact hpos z ⟨hzb, hz0⟩
    have hne : deriv G t ≠ 0 :=
      QuantumZipper.FieldLawler.fl3Refl_deriv_ne_zero (sub_pos.2 h1) (hG.mono hsub) (by rw [hGr t ht, ofReal_im]) hpos'
    have hre : HasDerivAt (fun s : ℝ => (G s).re) (deriv G t).re t := hGd.real_of_complex
    have hnh : Ioo (x - r) (x + r) ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hg' : HasDerivAt g (deriv G t).re t := by
      refine hre.congr_of_eventuallyEq ?_
      filter_upwards [hnh] with s hs
      rw [hGr s hs, ofReal_re]
    have him : (deriv G t).im = 0 := by
      have h2 : HasDerivAt (fun s : ℝ => (G s).im) (deriv G t).im t := by
        have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hGd.comp_ofReal)
        simpa [Function.comp_def] using this
      have h3 : HasDerivAt (fun s : ℝ => (G s).im) 0 t := by
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with s hs
        rw [hGr s hs, ofReal_im]
      exact h2.unique h3
    have hge : 0 ≤ (deriv G t).re := by
      have hline : HasDerivAt (fun y : ℝ => G ((t : ℂ) + y * I)) (deriv G t * I) 0 := by
        have h4 : HasDerivAt (fun y : ℝ => (t : ℂ) + y * I) I 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const I).const_add (t : ℂ)
        have h5 : HasDerivAt G (deriv G t) ((t : ℂ) + ((0 : ℝ) : ℂ) * I) := by simpa using hGd
        exact h5.comp 0 h4
      have him' : HasDerivAt (fun y : ℝ => (G ((t : ℂ) + y * I)).im) (deriv G t).re 0 := by
        have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
        simpa [Function.comp_def] using this
      have hs := hasDerivAt_iff_tendsto_slope_zero.1 him'
      have hs' := hs.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun y hy => ne_of_gt hy))
      refine ge_of_tendsto hs' ?_
      have hsmall : ∀ᶠ y in 𝓝[>] (0 : ℝ), y < r - |t - x| := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (sub_pos.2 h1))
      filter_upwards [hsmall, self_mem_nhdsWithin] with y hy hy0
      have hy0' : 0 < y := hy0
      have hm : (t : ℂ) + y * I ∈ hda x r := up_mema hy0' (by linarith)
      have h0 : (G ((t : ℂ) + ((0 : ℝ) : ℂ) * I)).im = 0 := by
        rw [ofReal_zero, zero_mul, add_zero, hGr t ht, ofReal_im]
      have hp : 0 < (G ((t : ℂ) + y * I)).im := by
        rw [hEq ⟨show 0 ≤ ((t : ℂ) + y * I).im by simpa using hy0'.le, hm.1⟩]
        rw [show ψb ((t : ℂ) + y * I) = ψ ((t : ℂ) + y * I) from if_neg (by simpa using hy0'.ne')]
        exact hpos _ hm
      rw [zero_add, h0, sub_zero, smul_eq_mul]
      exact mul_nonneg (inv_nonneg.2 hy0'.le) hp.le
    refine ⟨lt_of_le_of_ne hge fun h => hne (Complex.ext h.symm ?_), hg'⟩
    rw [him, zero_im]
  have hgc : ContinuousOn g (Ioo (x - r) (x + r)) := fun t ht => (hder t ht).2.continuousAt.continuousWithinAt
  refine ⟨strictMonoOn_of_deriv_pos (convex_Ioo _ _) hgc fun t ht => ?_, hgc⟩
  rw [interior_Ioo] at ht
  rw [(hder t ht).2.deriv]
  exact (hder t ht).1

end MoT.Pf.S19_N5la
