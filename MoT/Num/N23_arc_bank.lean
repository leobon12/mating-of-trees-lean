import MoT.SfcSides
import IGBlueprint.Lib.N27_2Slit
import IGBlueprint.Lib.HydroBdry

/-! # A simple arc is seen from both sides

`arc_bank`: for a continuous simple arc and a time strictly inside it, and for each side, there is a chart of the upper
half-plane onto the complement of the arc whose boundary values run along the arc through that time, increasing for the
left side and decreasing for the right side. -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Complex IGBlueprint
open scoped Real

namespace MoT.N23

open IGBlueprint.Lib.N27_2 IGBlueprint.Lib.N74_1Full IGBlueprint.Lib.SectorSeparation
open IGBlueprint.Lib
open IGBlueprint.Lib.HydroBdry (T mulH mulH_pt T_pt T_image_half mem_H_ne isRegion_half' extended_comp)

/-- The Cayley map of the disk onto the half plane, turned by `c`. -/
theorem turn_disk {G₀ : SphereMap} {W : Region} (hG₀ : Extended G₀ disc W) {c : ℂ} (hc : ‖c‖ = 1) (hc0 : c ≠ 0) :
    Extended (G₀ ∘ (T.trans (mulH c hc0))) half W ∧
      ∀ w : ℂ, w + I ≠ 0 → (G₀ ∘ (T.trans (mulH c hc0))) (pt w) = G₀ (pt (c * QuantumZipper.CA.cayley w)) := by
  have hS : ∀ w : ℂ, w + I ≠ 0 → (T.trans (mulH c hc0)) (pt w) = pt (c * QuantumZipper.CA.cayley w) := fun w hw => by
    rw [Homeomorph.trans_apply, T_pt hw, mulH_pt]
  refine ⟨extended_comp hG₀ ?_ isRegion_half' fun z hz => ?_, fun w hw => by
    rw [Function.comp_apply, hS w hw]⟩
  · have h1 : (mulH c hc0) '' disc = disc := by
      have h2 : (fun z => c * z) '' D = D := by
        ext z
        constructor
        · rintro ⟨w, hw, rfl⟩
          simpa [D, hc] using hw
        · intro hz
          refine ⟨c⁻¹ * z, ?_, ?_⟩
          · simpa [D, hc] using hz
          · show c * (c⁻¹ * z) = z
            rw [← mul_assoc, mul_inv_cancel₀ hc0, one_mul]
      conv_rhs => rw [disc, ← h2]
      rw [disc, image_image, image_image]
      rfl
    rw [show (T.trans (mulH c hc0) : Sph → Sph) = (mulH c hc0) ∘ T from rfl, image_comp, T_image_half, h1]
  · obtain ⟨z', hz', he⟩ := hz
    have hzz : z' = z := OnePoint.coe_injective he
    subst hzz
    have hne := mem_H_ne hz'
    refine ⟨_, hS z' hne, ?_⟩
    have ho : IsOpen {w : ℂ | w + I ≠ 0} := isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
    have hd : DifferentiableAt ℂ (fun w => c * QuantumZipper.CA.cayley w) z' :=
      (QuantumZipper.CA.differentiableAt_cayley hne).const_mul c
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hne] with w hw
    simp only [Function.comp_apply, hS w hw]
    rfl

/-- The Cayley map on the real line, in angle form. -/
theorem neg_cayley_real (x : ℝ) : -QuantumZipper.CA.cayley (x : ℂ) = cis (2 * Real.arctan x) := by
  have hs : (0 : ℝ) < 1 + x ^ 2 := by positivity
  have hr : Real.sqrt (1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hs).ne'
  have hr2 : ((Real.sqrt (1 + x ^ 2) : ℝ) : ℂ) ^ 2 = 1 + (x : ℂ) ^ 2 := by
    rw [← ofReal_pow, Real.sq_sqrt hs.le]
    push_cast
    ring
  have h1 : cis (Real.arctan x) = (1 + (x : ℂ) * I) / (Real.sqrt (1 + x ^ 2) : ℝ) := by
    unfold cis
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    push_cast
    ring
  have h2 : cis (2 * Real.arctan x) = cis (Real.arctan x) ^ 2 := by
    unfold cis
    rw [sq, ← exp_add]
    push_cast
    ring_nf
  have hne : (x : ℂ) + I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
  rw [h2, h1, div_pow, hr2]
  have hs' : (1 : ℂ) + (x : ℂ) ^ 2 ≠ 0 := by
    have h := ofReal_ne_zero.2 hs.ne'
    push_cast at h
    exact h
  unfold QuantumZipper.CA.cayley
  rw [← neg_div, div_eq_div_iff hne hs']
  linear_combination (-2 * (x : ℂ) - (x : ℂ) ^ 3 - (x : ℂ) ^ 2 * I) * I_sq

/-- **The two banks of a simple arc**: a chart of the complement of the arc, seen from the side `i`, at a time strictly
inside the arc. -/
theorem arc_bank (p : ℝ → ℂ) (a b t : ℝ) (hat : a < t) (htb : t < b) (hc : ContinuousOn p (Icc a b))
    (hi : InjOn p (Icc a b)) (i : Side) :
    ∃ (F : SphereMap) (J : Set ℝ) (u : ℝ → ℝ), Extended F half (pt '' (p '' Icc a b))ᶜ ∧ IsOpen J ∧ J.OrdConnected ∧
      ContinuousOn u J ∧ i.select (StrictMonoOn u J) (StrictAntiOn u J) ∧ MapsTo u J (Ioo a b) ∧
      (∀ x ∈ J, F (realPt x) = pt (p (u x))) ∧ t ∈ u '' J := by
  set d : ℝ := (b - a) / 2 with hdd
  set m : ℝ := (a + b) / 2 with hmm
  have hd : 0 < d := by rw [hdd]; linarith
  have hmaps : MapsTo (fun s => m + s) (Icc (-d) d) (Icc a b) := by
    intro s hs
    exact ⟨by rw [hmm]; rw [hdd] at hs; linarith [hs.1], by rw [hmm]; rw [hdd] at hs; linarith [hs.2]⟩
  set q : ℝ → ℂ := fun s => p (m + s) with hq
  have hqc : ContinuousOn q (Icc (-d) d) := hc.comp (continuous_const.add continuous_id).continuousOn hmaps
  have hqi : InjOn q (Icc (-d) d) := fun x hx y hy h => add_left_cancel (hi (hmaps hx) (hmaps hy) h)
  have himg : (pt ∘ q) '' Icc (-d) d = pt '' (p '' Icc a b) := by
    have h1 : (fun s => m + s) '' Icc (-d) d = Icc a b := by
      rw [image_const_add_Icc]
      congr 1 <;> rw [hmm, hdd] <;> ring
    rw [image_comp, ← h1, image_image p]
  obtain ⟨f, hf, hdense⟩ := simple_slit hd hqc hqi
  have hall (s : ℝ) : ∃ u ∈ Icc (-d) d, pt (q u) = f (cpt s) := by
    have hfront := ArcNonconstancy.mapsTo_frontier hf (cpt_mem_unitCircle s)
    have hn := hfront.2
    rw [hf.1.2.1.1.interior_eq] at hn
    exact not_not.mp hn
  choose g hg he using hall
  have cg : Continuous g := by
    let K := Icc (-d) d
    let φ : K → Sph := fun z => pt (q z)
    have cp : Continuous φ := OnePoint.continuous_coe.comp
      (hqc.comp_continuous continuous_subtype_val (fun z : K => z.2))
    have hi' : Function.Injective φ := fun i j h =>
      Subtype.ext (hqi i.2 j.2 (OnePoint.coe_injective h))
    let ψ : ℝ → K := fun s => ⟨g s, hg s⟩
    have hψ : Continuous ψ := (cp.isClosedEmbedding hi').isEmbedding.continuous_iff.mpr
      ((hf.2.comp_continuous ArcNonconstancy.continuous_cpt
        (fun s => ArcNonconstancy.unitCircle_subset (cpt_mem_unitCircle s))).congr fun s => (he s).symm)
    exact continuous_subtype_val.comp hψ
  have H (s u : ℝ) (hu : u ∈ Icc (-d) d) (h : f (cpt s) = pt (q u)) : g s = u :=
    hqi (hg s) hu (OnePoint.coe_injective ((he s).trans h))
  have hle : -d ≤ d := by linarith
  have hl := left_mem_Icc.mpr hle
  have hr := right_mem_Icc.mpr hle
  obtain ⟨ζ, hζ, hζ'⟩ := exists_circle_preimage hf hdense (y := pt (q (-d)))
    (fun hn => hn ⟨-d, hl, rfl⟩)
  obtain ⟨w, hw, hw'⟩ := exists_circle_preimage hf hdense (y := pt (q d))
    (fun hn => hn ⟨d, hr, rfl⟩)
  have hn : w ≠ ζ := by
    rintro rfl
    have heq := hqi hl hr (OnePoint.coe_injective (hζ'.symm.trans hw'))
    linarith
  obtain ⟨β, hβ, hcis⟩ := exists_cis_Ioo hζ hw hn
  set α : ℝ := ζ.arg with hα
  have ha : g α = -d := H α _ hl (by rw [hα, cpt, cis_arg hζ, hζ'])
  have hb : g β = d := H β _ hr (by rw [cpt, hcis, hw'])
  have ha' : g (α + 2 * π) = -d := H (α + 2 * π) _ hl (by rw [hα, cpt, cis_add_two_pi, cis_arg hζ, hζ'])
  have hb' : g (β + 2 * π) = d := H (β + 2 * π) _ hr (by rw [cpt, cis_add_two_pi, hcis, hw'])
  -- one bank increases, the other decreases
  have hm : StrictMonoOn g (Icc α β) :=
    increasing_bank hf hd hβ.1 hβ.2 cg hg (fun s => (he s).symm) ha hb ha'
  have hm' : StrictAntiOn g (Icc β (α + 2 * π)) := by
    have h := increasing_bank (p := fun s => q (-s)) (g := fun s => -g s) hf hd hβ.2 (by linarith [hβ.1]) cg.neg
      (fun s => ⟨neg_le_neg (hg s).2, by linarith [(hg s).1]⟩) (fun s => by simp only [neg_neg]; exact (he s).symm)
      (by simp only [hb]) (by simp only [ha', neg_neg]) (by simp only [hb'])
    intro x hx y hy hxy
    exact neg_lt_neg_iff.1 (h hx hy hxy)
  have hτ : t - m ∈ Ioo (-d) d := by
    rw [hmm, hdd]
    constructor <;> linarith
  have key : ∃ lo hi θ₀ : ℝ, θ₀ ∈ Ioo lo hi ∧ g θ₀ = t - m ∧ MapsTo g (Ioo lo hi) (Ioo (-d) d) ∧
      i.select (StrictMonoOn g (Ioo lo hi)) (StrictAntiOn g (Ioo lo hi)) := by
    cases i
    · obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Ioo hβ.1.le cg.continuousOn
        (show t - m ∈ Ioo (g α) (g β) by rw [ha, hb]; exact hτ)
      refine ⟨α, β, θ, hθ, hθv, fun x hx => ?_, by simpa [Side.select] using hm.mono Ioo_subset_Icc_self⟩
      have hxI := Ioo_subset_Icc_self hx
      exact ⟨ha ▸ hm (left_mem_Icc.2 hβ.1.le) hxI hx.1, hb ▸ hm hxI (right_mem_Icc.2 hβ.1.le) hx.2⟩
    · obtain ⟨θ, hθ, hθv⟩ := intermediate_value_Ioo' hβ.2.le cg.continuousOn
        (show t - m ∈ Ioo (g (α + 2 * π)) (g β) by rw [ha', hb]; exact hτ)
      refine ⟨β, α + 2 * π, θ, hθ, hθv, fun x hx => ?_, by simpa [Side.select] using hm'.mono Ioo_subset_Icc_self⟩
      have hxI := Ioo_subset_Icc_self hx
      exact ⟨ha' ▸ hm' hxI (right_mem_Icc.2 hβ.2.le) hx.2, hb ▸ hm' (left_mem_Icc.2 hβ.2.le) hxI hx.1⟩
  obtain ⟨lo, up, θ₀, hθ₀, hgθ, hgm, hmono⟩ := key
  -- the chart of the half plane which sends `0` to the angle `θ₀`
  set c : ℂ := -cis θ₀ with hcdef
  have hc1 : ‖c‖ = 1 := by rw [hcdef, norm_neg, cis, norm_exp_ofReal_mul_I]
  have hc0 : c ≠ 0 := norm_ne_zero_iff.1 (by rw [hc1]; exact one_ne_zero)
  obtain ⟨hFe, hFv⟩ := turn_disk hf hc1 hc0
  set θ : ℝ → ℝ := fun x => θ₀ + 2 * Real.arctan x with hθdef
  have hθm : StrictMono θ := fun x y h => by
    have := Real.arctan_strictMono h
    simp only [hθdef]
    linarith
  have hθc : Continuous θ := continuous_const.add (continuous_const.mul Real.continuous_arctan)
  set J : Set ℝ := θ ⁻¹' Ioo lo up with hJ
  have hθJ : MapsTo θ J (Ioo lo up) := fun x hx => hx
  refine ⟨_, J, fun x => m + g (θ x), himg ▸ hFe, isOpen_Ioo.preimage hθc, ordConnected_Ioo.preimage_mono hθm.monotone,
    (continuous_const.add (cg.comp hθc)).continuousOn, ?_, fun x hx => ?_, fun x _ => ?_, 0, ?_, ?_⟩
  · cases i
    · have h : StrictMonoOn g (Ioo lo up) := by simpa [Side.select] using hmono
      have h' : StrictMonoOn (fun x => m + g (θ x)) J := fun x hx y hy hxy =>
        by
          have := h (hθJ hx) (hθJ hy) (hθm hxy)
          dsimp only
          linarith
      simpa [Side.select] using h'
    · have h : StrictAntiOn g (Ioo lo up) := by simpa [Side.select] using hmono
      have h' : StrictAntiOn (fun x => m + g (θ x)) J := fun x hx y hy hxy =>
        by
          have := h (hθJ hx) (hθJ hy) (hθm hxy)
          dsimp only
          linarith
      simpa [Side.select] using h'
  · have h := hgm (hθJ hx)
    exact ⟨by rw [hmm]; rw [hdd] at h; linarith [h.1], by rw [hmm]; rw [hdd] at h; linarith [h.2]⟩
  · have hne : (x : ℂ) + I ≠ 0 := QuantumZipper.CA.add_I_ne_zero_of_im_nonneg (by simp)
    have hcx : c * QuantumZipper.CA.cayley (x : ℂ) = cis (θ x) := by
      rw [hcdef, neg_mul, ← mul_neg, neg_cayley_real]
      simp only [cis, hθdef]
      rw [← exp_add]
      push_cast
      ring_nf
    show (f ∘ (T.trans (mulH c hc0))) (pt (x : ℂ)) = _
    rw [hFv _ hne, hcx]
    exact (he (θ x)).symm
  · show θ₀ + 2 * Real.arctan 0 ∈ Ioo lo up
    simpa using hθ₀
  · show m + g (θ₀ + 2 * Real.arctan 0) = t
    rw [Real.arctan_zero, mul_zero, add_zero, hgθ]
    ring

end MoT.N23

#print axioms MoT.N23.arc_bank
