/-
Helpers for 19.N19.U: a block of a half determines its decorated surface. Two charts of the half-plane onto the same
component, with two fillings which have the same physical traversal, differ by a dilation.
-/
import MoT.Pf.S19_N19_Ub
import MoT.SfcSides
import MoT.SrfGroup

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Bornology MeasureTheory IGBlueprint IGBlueprint.Lib.CurveBorel
open QuantumZipper.CA (cayleyInv)
open SupercriticalConformalCovariance (IsConformalBijection)
open IGBlueprint.Lib.N1_1 (isOpen_H rot_of_disc tendsto_affine_cobounded)
open scoped unitInterval Real

namespace MoT.Pf.S19_N19_U

open MoT.Srf MoT.Sfc

/-- A conformal self-map of the half-plane with `θ z → 0` along some points tending to `0`, and `θ z → ∞` along some
points tending to `∞`, is a dilation. -/
theorem dilation_of_aut {θ : ℂ → ℂ} (hθ : IsConformalBijection θ QuantumZipper.H QuantumZipper.H)
    {l1 l2 : Filter ℕ} [l1.NeBot] [l2.NeBot] {z1 z2 : ℕ → ℂ} (h1 : ∀ n, z1 n ∈ QuantumZipper.H)
    (h2 : ∀ n, z2 n ∈ QuantumZipper.H) (ha : Tendsto z1 l1 (𝓝 0))
    (hb : Tendsto (fun n => θ (z1 n)) l1 (𝓝 0)) (hc : Tendsto z2 l2 (cobounded ℂ))
    (hd : Tendsto (fun n => θ (z2 n)) l2 (cobounded ℂ)) :
    ∃ v : ℝ, 0 < v ∧ ∀ z ∈ QuantumZipper.H, θ z = v * z := by
  have hI : (Complex.I : ℂ) ∈ QuantumZipper.H := by show (0 : ℝ) < Complex.I.im; simp
  set w₀ := θ Complex.I with hw₀def
  have hw₀ : w₀ ∈ QuantumZipper.H := hθ.2.mapsTo hI
  set u := w₀.re
  set v := w₀.im
  have hv : 0 < v := hw₀
  set θ₁ : ℂ → ℂ := fun z => (θ z - u) / v with hθ₁
  have hvne : (v : ℂ) ≠ 0 := by exact_mod_cast hv.ne'
  have him : ∀ w : ℂ, ((w - u) / v).im = w.im / v := fun w => by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
  have hθ₁b : IsConformalBijection θ₁ QuantumZipper.H QuantumZipper.H := by
    refine ⟨(hθ.1.sub (differentiableOn_const _)).div_const _, fun z hz => ?_,
      fun z hz z' hz' h => ?_, fun y hy => ?_⟩
    · show (0 : ℝ) < ((θ z - u) / v).im
      rw [him]
      exact div_pos (hθ.2.mapsTo hz) hv
    · apply hθ.2.injOn hz hz'
      exact sub_left_injective ((div_left_inj' hvne).1 h)
    have hy' : y * v + u ∈ QuantumZipper.H := by
      show (0 : ℝ) < (y * v + u).im
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
        add_zero, zero_add]
      exact mul_pos (show (0 : ℝ) < y.im from hy) hv
    obtain ⟨z, hz, hzy⟩ := hθ.2.surjOn hy'
    refine ⟨z, hz, ?_⟩
    show (θ z - u) / v = y
    rw [hzy]
    field_simp
    ring
  have hθ₁I : θ₁ Complex.I = Complex.I := by
    show (w₀ - u) / v = Complex.I
    rw [div_eq_iff hvne]
    apply Complex.ext <;> simp [u, v]
  set θ₂ := Function.invFunOn θ₁ QuantumZipper.H
  have hθ₂b : IsConformalBijection θ₂ QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_invFunOn isOpen_H hθ₁b
  have hθ₂θ₁ : ∀ z ∈ QuantumZipper.H, θ₂ (θ₁ z) = z := fun z hz => hθ₁b.2.2.1.leftInvOn_invFunOn hz
  have hθ₂I : θ₂ Complex.I = Complex.I := by
    have := hθ₂θ₁ Complex.I hI
    rwa [hθ₁I] at this
  have hball_ne : ∀ w ∈ ball (0 : ℂ) 1, w ≠ 1 := fun w hw h => by
    rw [h, mem_ball_zero_iff, norm_one] at hw
    exact lt_irrefl _ hw
  have hIne : ∀ z ∈ QuantumZipper.H, z + Complex.I ≠ 0 := fun z hz =>
    QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (le_of_lt hz)
  have hdisc : ∀ φ : ℂ → ℂ, IsConformalBijection φ QuantumZipper.H QuantumZipper.H →
      DifferentiableOn ℂ (fun w => QuantumZipper.CA.cayley (φ (cayleyInv w))) (ball 0 1) ∧
      MapsTo (fun w => QuantumZipper.CA.cayley (φ (cayleyInv w))) (ball 0 1) (ball 0 1) := by
    intro φ hφ
    refine ⟨fun w hw => ?_, fun w hw => ?_⟩
    · have h1 := QuantumZipper.CA.differentiableAt_cayleyInv (hball_ne w hw)
      have hm : cayleyInv w ∈ QuantumZipper.H := QuantumZipper.CA.cayleyInv_mem_H hw
      have h2 : DifferentiableAt ℂ φ (cayleyInv w) := hφ.1.differentiableAt (isOpen_H.mem_nhds hm)
      have h3 := QuantumZipper.CA.differentiableAt_cayley (hIne _ (hφ.2.mapsTo hm))
      exact (h3.comp w (h2.comp w h1)).differentiableWithinAt
    · exact QuantumZipper.CA.cayley_mem_ball (hφ.2.mapsTo (QuantumZipper.CA.cayleyInv_mem_H hw))
  have hci0 : cayleyInv 0 = Complex.I := by simp [cayleyInv]
  have hcI : QuantumZipper.CA.cayley Complex.I = 0 := by simp [QuantumZipper.CA.cayley]
  obtain ⟨hΘd, hΘm⟩ := hdisc θ₁ hθ₁b
  obtain ⟨hΨd, hΨm⟩ := hdisc θ₂ hθ₂b
  obtain ⟨l, hl⟩ := rot_of_disc hΘd hΘm (by simp only [hci0, hθ₁I, hcI]) hΨd hΨm
    (by simp only [hci0, hθ₂I, hcI]) (fun w hw => by
      have hm : cayleyInv w ∈ QuantumZipper.H := QuantumZipper.CA.cayleyInv_mem_H hw
      rw [QuantumZipper.CA.cayleyInv_cayley (hIne _ (hθ₁b.2.mapsTo hm)), hθ₂θ₁ _ hm,
        QuantumZipper.CA.cayley_cayleyInv (hball_ne w hw)])
  have hrot : ∀ z ∈ QuantumZipper.H, QuantumZipper.CA.cayley (θ₁ z) = l * QuantumZipper.CA.cayley z := by
    intro z hz
    have h := hl _ (QuantumZipper.CA.cayley_mem_ball hz)
    rwa [QuantumZipper.CA.cayleyInv_cayley (hIne z hz)] at h
  -- the point at infinity is fixed, so the rotation is trivial
  have hl1 : l = 1 := by
    have h3 : Tendsto (fun n => QuantumZipper.CA.cayley (θ₁ (z2 n))) l2 (𝓝 1) :=
      QuantumZipper.CA.tendsto_cayley_cobounded.comp ((tendsto_affine_cobounded hv).comp hd)
    have h4 : Tendsto (fun n => l * QuantumZipper.CA.cayley (z2 n)) l2 (𝓝 (l * 1)) :=
      tendsto_const_nhds.mul (QuantumZipper.CA.tendsto_cayley_cobounded.comp hc)
    rw [mul_one] at h4
    exact tendsto_nhds_unique (h4.congr fun n => (hrot _ (h2 n)).symm) h3
  have hid : ∀ z ∈ QuantumZipper.H, θ z = v * z + u := by
    intro z hz
    have h := hrot z hz
    rw [hl1, one_mul] at h
    have h' := congrArg cayleyInv h
    rw [QuantumZipper.CA.cayleyInv_cayley (hIne _ (hθ₁b.2.mapsTo hz)),
      QuantumZipper.CA.cayleyInv_cayley (hIne z hz)] at h'
    have h'' : (θ z - u) / v = z := h'
    rw [div_eq_iff hvne] at h''
    linear_combination h''
  have hu : (u : ℂ) = 0 := by
    have h3 : Tendsto (fun n => (v : ℂ) * z1 n + u) l1 (𝓝 ((v : ℂ) * 0 + u)) :=
      (tendsto_const_nhds.mul ha).add tendsto_const_nhds
    rw [mul_zero, zero_add] at h3
    exact tendsto_nhds_unique (h3.congr fun n => (hid _ (h1 n)).symm) hb
  exact ⟨v, hv, fun z hz => by rw [hid z hz, hu, add_zero]⟩

/-- A dilation as a homeomorphism of the sphere. -/
theorem continuous_dil {a : ℂ} (ha : a ≠ 0) : Continuous (atInfinity (mulChart a)) :=
  ((Homeomorph.mulLeft₀ a ha).onePointCongr).continuous

theorem dil_pt (a z : ℂ) : atInfinity (mulChart a) (pt z) = pt (a * z) := rfl

theorem dil_mapsTo {a : ℝ} (ha : 0 < a) :
    MapsTo (atInfinity (mulChart (a : ℂ))) (closure half) (closure half) := by
  refine MapsTo.closure ?_ (continuous_dil (Complex.ofReal_ne_zero.2 ha.ne'))
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨(a : ℂ) * z, ?_, rfl⟩
  show (0 : ℝ) < ((a : ℂ) * z).im
  rw [Complex.im_ofReal_mul]
  exact mul_pos ha hz

theorem pt_zero_not_half : pt 0 ∉ (half : Set Sph) := fun h => by
  have := IGBlueprint.Lib.N17_2Chart.mem_half.1 h
  simp at this

theorem pole_not_half : pole ∉ (half : Set Sph) := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

/-- What the two charts of a block give: the fillings, seen through the charts, have the same traversal. -/
theorem chart_unique {f f' : SphereMap} {V : Region} (hf : Extended f half V) (hf' : Extended f' half V)
    (hpole : pole ∉ V) {b b' : Curve} (hb0 : b.start = pt 0) (hb1 : b.finish = pole)
    (hbt : b.trace = closure half) (hb0' : b'.start = pt 0) (hb1' : b'.finish = pole)
    (hbt' : b'.trace = closure half) (hbb : b.map f = b'.map f')
    (hent : ∀ G : RawCurve, Curve.ofRaw G = b'.map f' → Enters V G) :
    ∃ v : ℝ, 0 < v ∧ EqOn (localCoord f') (localCoord f ∘ mulChart v) QuantumZipper.H ∧
      b' = b.map (atInfinity (mulChart (v : ℂ)⁻¹)) := by
  have hrun : ∀ (c : Curve) (t : I), c.run t = c.rep t := fun c t => by
    unfold Curve.run
    rw [dif_pos t.2]
  have hmem : ∀ (c : Curve), c.trace = closure half → ∀ u : I, c.rep u ∈ closure half := by
    intro c hc u
    rw [← hc, ← hrun]
    exact ⟨u, u.2, rfl⟩
  have hβ := hmem b hbt
  have hβ' := hmem b' hbt'
  have h00 : b.rep 0 = pt 0 := by rw [← hb0]; exact (hrun b 0).symm
  have h00' : b'.rep 0 = pt 0 := by rw [← hb0']; exact (hrun b' 0).symm
  have h11 : b.rep 1 = pole := by rw [← hb1]; exact (hrun b 1).symm
  have h11' : b'.rep 1 = pole := by rw [← hb1']; exact (hrun b' 1).symm
  set F : RawCurve := ⟨fun u => f (b.rep u), hf.2.comp_continuous b.rep.continuous hβ⟩ with hFdef
  set F' : RawCurve := ⟨fun u => f' (b'.rep u), hf'.2.comp_continuous b'.rep.continuous hβ'⟩
    with hF'def
  have hmap : ∀ (c : Curve) (g : SphereMap) (G : RawCurve), (∀ u : I, G u = g (c.rep u)) →
      c.map g = Curve.ofRaw G := fun c g G h =>
    IGBlueprint.Lib.N17_2Chart.ofFun_eq fun u => by rw [h u, Function.comp_apply, hrun]
  have hF : b.map f = Curve.ofRaw F := hmap b f F fun _ => rfl
  have hF' : b'.map f' = Curve.ofRaw F' := hmap b' f' F' fun _ => rfl
  have hFF : matchCost F' F = 0 :=
    matchCost_eq_zero_of_eqvGen (Quot.eqvGen_exact (hF'.symm.trans (hbb.symm.trans hF)))
  have hFF' : matchCost F F' = 0 := by rw [matchCost_comm]; exact hFF
  obtain ⟨e, he⟩ := exists_matched_of_matchCost hFF
  obtain ⟨e2, he2⟩ := exists_matched_of_matchCost hFF'
  have hentF' : Enters V F' := hent F' hF'.symm
  have hentF : Enters V F := hentF'.of_matched he2 F.continuous F'.continuous
  have hst' : Still V b'.rep F' := still_of_chart hf' b'.rep.continuous hβ'
  have hst : Still V b.rep F := still_of_chart hf b.rep.continuous hβ
  have hne : ∃ u, F' u ∈ V := by
    have h1 : pt Complex.I ∈ b'.trace := by
      rw [hbt']
      exact subset_closure ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩
    obtain ⟨t, ht, h2⟩ := h1
    refine ⟨⟨t, ht⟩, ?_⟩
    show f' (b'.rep ⟨t, ht⟩) ∈ V
    rw [← hrun, h2]
    exact hf'.1.2.2.1.mapsTo ⟨Complex.I, show (0 : ℝ) < Complex.I.im by simp, rfl⟩
  -- the transition between the two charts
  have hchart : ChordChart f V (f (pt 0)) (f pole) := ⟨hf, rfl, rfl⟩
  have hchart' : ChordChart f' V (f' (pt 0)) (f' pole) := ⟨hf', rfl, rfl⟩
  have hcf := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole hchart
  have hcf' := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole hchart'
  set g := Function.invFunOn (localCoord f) QuantumZipper.H ∘ localCoord f' with hg
  have hgc : IsConformalBijection g QuantumZipper.H QuantumZipper.H :=
    InteractingSLE.isConformalBijection_comp
      (InteractingSLE.isConformalBijection_invFunOn isOpen_H hcf) hcf'
  have htrans : ∀ z ∈ QuantumZipper.H, ∀ ζ ∈ QuantumZipper.H, f (pt ζ) = f' (pt z) → ζ = g z := by
    intro z _ ζ hζ h
    have h1 : localCoord f' z = localCoord f ζ := by
      show value (f' (pt z)) = value (f (pt ζ))
      rw [h]
    show ζ = Function.invFunOn (localCoord f) QuantumZipper.H (localCoord f' z)
    rw [h1]
    exact (hcf.2.2.1.leftInvOn_invFunOn hζ).symm
  have hgf : ∀ z ∈ QuantumZipper.H, f (pt (g z)) = f' (pt z) := by
    intro z hz
    have h1 : localCoord f' z ∈ localCoord f '' QuantumZipper.H := hcf.2.surjOn (hcf'.2.mapsTo hz)
    have h2 : localCoord f (g z) = localCoord f' z := Function.invFunOn_eq h1
    rw [IGBlueprint.Lib.N13_1Fin.cc_pt hpole hchart (hgc.2.mapsTo hz),
      IGBlueprint.Lib.N13_1Fin.cc_pt hpole hchart' hz, h2]
  -- interior points of the two fillings correspond
  have hint : ∀ x y : I, F' x = F y → F' x ∈ V →
      ∃ z ∈ QuantumZipper.H, b'.rep x = pt z ∧ b.rep y = pt (g z) := by
    intro x y h hV
    have h1 : b'.rep x ∈ half := by
      by_contra hc
      exact chart_outside hf' hpole (hβ' x) hc hV
    have h2 : b.rep y ∈ half := by
      by_contra hc
      exact chart_outside hf hpole (hβ y) hc (show F y ∈ V from h ▸ hV)
    obtain ⟨z, hz, hzx⟩ := h1
    obtain ⟨ζ, hζ, hζy⟩ := h2
    refine ⟨z, hz, hzx.symm, ?_⟩
    have h3 : f (pt ζ) = f' (pt z) := by
      rw [hζy, hzx]
      exact h.symm
    rw [← htrans z hz ζ hζ h3]
    exact hζy.symm
  -- the two ends
  obtain ⟨l, hl⟩ := Ultrafilter.exists_le (atTop : Filter ℕ)
  have hend : ∀ t : I, (∀ n, e n t = t) → ∃ z : ℕ → ℂ, (∀ n, z n ∈ QuantumZipper.H) ∧
      ∃ l' : Ultrafilter ℕ, Tendsto (fun n => pt (z n)) l' (𝓝 (b'.rep t)) ∧
        Tendsto (fun n => pt (g (z n))) l' (𝓝 (b.rep t)) := by
    intro t ht
    have h1 : Tendsto (fun n => e n ((fun _ => t) n)) l (𝓝 t) :=
      tendsto_const_nhds.congr fun n => (ht n).symm
    obtain ⟨x, y, hxy, l', hx, hy⟩ := approached hl he F'.continuous F.continuous b'.rep.continuous
      b.rep.continuous hentF' hst' hst hne (τ := fun _ => t) tendsto_const_nhds h1
    choose z hz hzx hzy using fun n => hint (x n) (y n) (hxy n).1 (hxy n).2
    exact ⟨z, hz, l', hx.congr hzx, hy.congr hzy⟩
  have hbot : ∀ n, e n 0 = 0 := fun n => (e n).map_bot
  have htop : ∀ n, e n 1 = 1 := fun n => (e n).map_top
  obtain ⟨z1, hz1, l1, ha, hb⟩ := hend 0 hbot
  obtain ⟨z2, hz2, l2, hc, hd⟩ := hend 1 htop
  rw [h00'] at ha
  rw [h00] at hb
  rw [h11'] at hc
  rw [h11] at hd
  have hzero : ∀ (w : ℕ → ℂ) (m : Filter ℕ), Tendsto (fun n => pt (w n)) m (𝓝 (pt 0)) →
      Tendsto w m (𝓝 0) := fun w m h =>
    OnePoint.isOpenEmbedding_coe.isEmbedding.isInducing.tendsto_nhds_iff.2 h
  have hinf : ∀ (w : ℕ → ℂ) (m : Filter ℕ), Tendsto (fun n => pt (w n)) m (𝓝 pole) →
      Tendsto w m (cobounded ℂ) := by
    intro w m h
    rw [Metric.cobounded_eq_cocompact, ← Filter.coclosedCompact_eq_cocompact,
      ← OnePoint.comap_coe_nhds_infty]
    exact tendsto_comap_iff.2 h
  obtain ⟨v, hv, hgv⟩ := dilation_of_aut hgc (l1 := l1) (l2 := l2) hz1 hz2 (hzero _ _ ha)
    (hzero _ _ hb) (hinf _ _ hc) (hinf _ _ hd)
  have hff : ∀ z ∈ QuantumZipper.H, f' (pt z) = f (pt ((v : ℂ) * z)) := fun z hz => by
    rw [← hgf z hz, hgv z hz]
  refine ⟨v, hv, fun z hz => ?_, ?_⟩
  · show value (f' (pt z)) = value (f (pt (mulChart v z)))
    rw [hff z hz]
    rfl
  -- the fillings
  have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv.ne'
  have hvi : ((v : ℂ))⁻¹ = ((v⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv v).symm
  set q : RawCurve := ⟨fun u => atInfinity (mulChart (v : ℂ)⁻¹) (b.rep u),
    (continuous_dil (inv_ne_zero hvc)).comp b.rep.continuous⟩ with hqdef
  have hqcl : ∀ u, q u ∈ closure half := fun u => by
    show atInfinity (mulChart (v : ℂ)⁻¹) (b.rep u) ∈ closure half
    rw [hvi]
    exact dil_mapsTo (inv_pos.2 hv) (hβ u)
  have hkey : EqOn (fun p => f' (atInfinity (mulChart (v : ℂ)⁻¹) p)) f (closure half) := by
    have hm : MapsTo (atInfinity (mulChart (v : ℂ)⁻¹)) (closure half) (closure half) := by
      rw [hvi]
      exact dil_mapsTo (inv_pos.2 hv)
    have h1 : EqOn (fun p => f' (atInfinity (mulChart (v : ℂ)⁻¹) p)) f half := by
      rintro _ ⟨z, hz, rfl⟩
      have h2 : (v : ℂ)⁻¹ * z ∈ QuantumZipper.H := by
        show (0 : ℝ) < ((v : ℂ)⁻¹ * z).im
        rw [hvi, Complex.im_ofReal_mul]
        exact mul_pos (inv_pos.2 hv) hz
      show f' (pt ((v : ℂ)⁻¹ * z)) = f (pt z)
      rw [hff _ h2, mul_inv_cancel_left₀ hvc]
    exact h1.of_subset_closure (hf'.2.comp (continuous_dil (inv_ne_zero hvc)).continuousOn hm) hf.2
      subset_closure subset_rfl
  have hqF : (fun u => f' (q u)) = F := funext fun u => hkey (hβ u)
  have hpq : matchCost b'.rep q = 0 := by
    refine matchCost_eq_zero_of_eq he F'.continuous F.continuous hentF' hst' ?_ hne ?_
    · have := still_of_chart hf' q.continuous hqcl
      rwa [show (f' ∘ q : I → Sph) = F from hqF] at this
    intro x y h hV
    have h1 : b'.rep x ∈ half := by
      by_contra hc
      exact chart_outside hf' hpole (hβ' x) hc hV
    have h3 : f' (q y) = F y := congrFun hqF y
    have h2 : q y ∈ half := by
      by_contra hc
      exact chart_outside hf' hpole (hqcl y) hc (h3 ▸ h ▸ hV)
    exact hf'.1.2.2.1.injOn h1 h2 (h.trans h3.symm)
  calc b' = Curve.ofRaw b'.rep := (IGBlueprint.Lib.N17_2Chart.ofRaw_rep b').symm
    _ = Curve.ofRaw q := Quot.sound hpq
    _ = b.map (atInfinity (mulChart (v : ℂ)⁻¹)) := (hmap b _ q fun _ => rfl).symm

/-- **A block of a half determines its decorated surface.** -/
theorem isBlock_sameDisk {γ : ℝ} {h : PlaneField} {A : Curve} {V : Region} (hpole : pole ∉ V)
    (hent : ∀ G : RawCurve, Curve.ofRaw G = A.inBlock V → Enters V G) {p p' : Dec hWin 1}
    (hp : IsBlock γ h A V p) (hp' : IsBlock γ h A V p') : SameDisk γ p p' := by
  obtain ⟨f, x, y, hf, h1, h2, h3, h4, h5⟩ := hp
  obtain ⟨f', x', y', hf', h1', h2', h3', h4', h5'⟩ := hp'
  obtain ⟨v, hv, heq, hb⟩ := chart_unique hf.1 hf'.1 hpole h2 h3 h4 h2' h3' h4' (h5.trans h5'.symm)
    (fun G hG => hent G (hG.trans h5'))
  refine ⟨v, hv, Prod.ext ?_ (funext fun i => ?_)⟩
  · have hc : Conf (localCoord f) hWin ⊤ := by
      have := IGBlueprint.Lib.N13_1Fin.cc_conformal hpole hf
      exact ⟨this.1, this.2.2.1, fun _ _ => mem_univ _⟩
    show p'.1 = chg γ hWin (mulChart v) p.1
    rw [h1, h1', chg_comp γ hc (conf_mul_half hv)]
    exact IGBlueprint.Lib.N21_2Fin.pullAdd_congr_window h heq fun z hz => by
      have := heq.deriv hWin.isOpen hz
      unfold corr
      rw [this]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hb

end MoT.Pf.S19_N19_U
