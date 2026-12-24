/- 23.I1: the record of an interval is a Borel function of the beads of a half which contains it.

An interior component of `η [a, b]` lies in one bead. In the chart of the bead the record is the record of the path of the bead,
read by area between the times at which the interval starts and ends; the time at which the bead opens is the sum of the areas
of the beads before it. The path is turned by the dilation which puts a fixed point of it on the unit circle of the half plane,
so that what is read depends on the bead only. -/
import MoT.Pf.S23_I1ra
import MoT.Pf.S23_I1rb
import MoT.Pf.S23_I1c
import MoT.Pf.S23_I1a
import MoT.Pf.S23_I1b

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Metric
open IGBlueprint MoT MoT.Sec23 MoT.Sfc
open scoped ENNReal

namespace MoT.Pf.S23_I1d

local notation "I" => unitInterval

/-! ### The half plane in the disk -/

/-- The inverse of the disk chart. -/
def cinv (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

/-- The dilation of the half plane by `l`, read in the disk. -/
def dil (l : ℝ) (w : ℂ) : ℂ := (((l : ℂ) + 1) * w + ((l : ℂ) - 1)) / (((l : ℂ) - 1) * w + ((l : ℂ) + 1))

theorem add_I_ne {z : ℂ} (hz : 0 ≤ z.im) : z + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  linarith

theorem cay_pt (z : ℂ) : i23_cay (pt z) = (z - Complex.I) / (z + Complex.I) := rfl

theorem cay_pole : i23_cay pole = 1 := rfl

theorem norm_cay_lt {z : ℂ} (hz : 0 ≤ z.im) : ‖i23_cay (pt z)‖ < 1 ↔ 0 < z.im := by
  have h0 : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz)
  rw [cay_pt, norm_div, div_lt_one h0, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, sub_zero, add_zero]
  constructor <;> intro h <;> nlinarith

theorem norm_cay_le {z : ℂ} (hz : 0 ≤ z.im) : ‖i23_cay (pt z)‖ ≤ 1 := by
  have h0 : 0 < ‖z + Complex.I‖ := norm_pos_iff.2 (add_I_ne hz)
  rw [cay_pt, norm_div, div_le_one h0, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
    Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.I_re,
    Complex.I_im, sub_zero, add_zero]
  nlinarith

theorem closure_half {y : Sph} (hy : y ∈ closure half) : y = pole ∨ ∃ z : ℂ, 0 ≤ z.im ∧ y = pt z := by
  have hc : IsClosed (insert pole (pt '' {z : ℂ | 0 ≤ z.im})) := by
    have e : (insert pole (pt '' {z : ℂ | 0 ≤ z.im}))ᶜ = pt '' {z : ℂ | z.im < 0} := by
      ext w
      induction w using OnePoint.rec with
      | infty =>
        refine iff_of_false (fun h => h (mem_insert _ _)) ?_
        rintro ⟨z, -, hz⟩
        exact OnePoint.coe_ne_infty z hz
      | coe z =>
        have h1 : ∀ s : Set ℂ, ((z : OnePoint ℂ) ∈ pt '' s ↔ z ∈ s) := fun s => OnePoint.coe_injective.mem_set_image
        have h2 : (z : OnePoint ℂ) ≠ pole := OnePoint.coe_ne_infty z
        rw [mem_compl_iff, mem_insert_iff, h1, h1, mem_setOf_eq, mem_setOf_eq]
        simp [h2]
    refine isOpen_compl_iff.1 ?_
    rw [e]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ (isOpen_lt Complex.continuous_im continuous_const)
  have hsub : half ⊆ insert pole (pt '' {z : ℂ | 0 ≤ z.im}) := by
    rintro _ ⟨z, hz, rfl⟩
    exact Or.inr ⟨z, le_of_lt (show 0 < z.im from hz), rfl⟩
  rcases closure_minimal hsub hc hy with h | ⟨z, hz, e⟩
  · exact Or.inl h
  · exact Or.inr ⟨z, hz, e.symm⟩

theorem pt_mem_half {z : ℂ} : pt z ∈ half ↔ 0 < z.im :=
  ⟨fun ⟨_, hw, e⟩ => OnePoint.coe_injective e ▸ hw, fun h => ⟨z, h, rfl⟩⟩

theorem pole_notMem_half : pole ∉ half := by
  rintro ⟨z, -, hz⟩
  exact OnePoint.coe_ne_infty z hz

theorem norm_cay_mem {y : Sph} (hy : y ∈ closure half) :
    ‖i23_cay y‖ ≤ 1 ∧ (‖i23_cay y‖ < 1 ↔ y ∈ half) := by
  rcases closure_half hy with rfl | ⟨z, hz, rfl⟩
  · refine ⟨by simp [cay_pole], iff_of_false (by simp [cay_pole]) pole_notMem_half⟩
  · exact ⟨norm_cay_le hz, (norm_cay_lt hz).trans pt_mem_half.symm⟩

theorem dil_den {l : ℝ} (hl : 0 < l) {w : ℂ} (hw : ‖w‖ ≤ 1) : ((l : ℂ) - 1) * w + ((l : ℂ) + 1) ≠ 0 := by
  intro h
  have h1 : ((l : ℂ) - 1) * w = -(((l + 1 : ℝ)) : ℂ) := by
    push_cast
    exact eq_neg_of_add_eq_zero_left h
  have h2 := congrArg norm h1
  rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith),
    show (l : ℂ) - 1 = ((l - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs] at h2
  have h3 : |l - 1| < l + 1 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h4 : |l - 1| * ‖w‖ ≤ |l - 1| := mul_le_of_le_one_right (abs_nonneg _) hw
  linarith

theorem dil_cay {l : ℝ} (hl : 0 < l) {y : Sph} (hy : y ∈ closure half) :
    dil l (i23_cay y) = i23_cay (atInfinity (mulChart l) y) := by
  rcases closure_half hy with rfl | ⟨z, hz, rfl⟩
  · have e : atInfinity (mulChart l) pole = pole := rfl
    have h2 : (2 : ℂ) * l ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hl.ne')
    rw [e, cay_pole, dil, mul_one, mul_one,
      show (l : ℂ) + 1 + ((l : ℂ) - 1) = 2 * l by ring, show (l : ℂ) - 1 + ((l : ℂ) + 1) = 2 * l by ring,
      div_self h2]
  · have e : atInfinity (mulChart l) (pt z) = pt ((l : ℂ) * z) := rfl
    have h1 : z + Complex.I ≠ 0 := add_I_ne hz
    have h2 : (l : ℂ) * z + Complex.I ≠ 0 := add_I_ne (by simpa using mul_nonneg hl.le hz)
    have h3 := dil_den hl (norm_cay_le hz)
    rw [cay_pt] at h3
    rw [e, cay_pt, cay_pt, dil, div_eq_div_iff h3 h2]
    field_simp
    ring

theorem cinv_cay {z : ℂ} (hz : 0 ≤ z.im) : cinv (i23_cay (pt z)) = z := by
  have h1 : z + Complex.I ≠ 0 := add_I_ne hz
  have e1 : (1 : ℂ) + (z - Complex.I) / (z + Complex.I) = 2 * z / (z + Complex.I) := by
    field_simp; ring
  have e2 : (1 : ℂ) - (z - Complex.I) / (z + Complex.I) = 2 * Complex.I / (z + Complex.I) := by
    field_simp; ring
  rw [cay_pt, cinv, e1, e2]
  field_simp

theorem one_sub_ne {w : ℂ} (hw : ‖w‖ < 1) : (1 : ℂ) - w ≠ 0 := by
  intro h
  rw [← sub_eq_zero.1 h, norm_one] at hw
  exact lt_irrefl _ hw

theorem cinv_im {w : ℂ} (hw : ‖w‖ < 1) : 0 < (cinv w).im := by
  have h1 := one_sub_ne hw
  have h2 : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.2 h1
  have h3 : Complex.normSq w < 1 := by
    rw [← Complex.sq_norm]
    exact pow_lt_one₀ (norm_nonneg _) hw two_ne_zero
  have e : (cinv w).im = (1 - Complex.normSq w) / Complex.normSq (1 - w) := by
    rw [cinv, Complex.div_im]
    simp only [Complex.mul_im, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
    ring
  rw [e]
  exact div_pos (by linarith) h2

theorem cay_cinv {w : ℂ} (hw : ‖w‖ < 1) : i23_cay (pt (cinv w)) = w := by
  have h1 := one_sub_ne hw
  have e1 : cinv w - Complex.I = 2 * Complex.I * w / (1 - w) := by
    unfold cinv; field_simp; ring
  have e2 : cinv w + Complex.I = 2 * Complex.I / (1 - w) := by
    unfold cinv; field_simp; ring
  rw [cay_pt, e1, e2]
  field_simp

theorem differentiableOn_cinv : DifferentiableOn ℂ cinv (ball 0 1) := by
  refine DifferentiableOn.div (by fun_prop) (by fun_prop) fun w hw => ?_
  exact one_sub_ne (mem_ball_zero_iff.1 hw)

/-! ### Records -/

theorem mem_of_mem_cc {F : Set ℂ} {x y : ℂ} (h : y ∈ connectedComponentIn F x) : x ∈ F := by
  by_contra h'
  rw [connectedComponentIn_eq_empty h'] at h
  exact h

theorem recValue_notMem {U : Set ℂ} {x y z : ℂ} (hz : z ∉ U) : recValue U x y z = OnePoint.infty := by
  rw [recValue, dite_eq_right]
  exact fun h => hz h.1

theorem recValue_notMem' {U : Set ℂ} {x y z : ℂ} (hy : y ∉ U) : recValue U x y z = OnePoint.infty := by
  rw [recValue, dite_eq_right]
  rintro ⟨-, φ, -, -, him, -, s, hs0, hs1, hs⟩
  refine hy ?_
  rw [← him, ← hs]
  refine mem_image_of_mem _ ?_
  rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]

/-- A conformal map of the disk carries the components of the interior of a set of the closed disk. -/
theorem image_comp_interior {Φ : ℂ → ℂ} (hd : DifferentiableOn ℂ Φ (ball 0 1)) (hi : InjOn Φ (ball 0 1))
    {K A : Set ℂ} (hK : K ⊆ closedBall 0 1) (hA : Φ '' (K ∩ ball 0 1) = A ∩ Φ '' ball 0 1) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (hsat : connectedComponentIn (interior A) (Φ w) ⊆ Φ '' ball 0 1) :
    Φ '' connectedComponentIn (interior K) w = connectedComponentIn (interior A) (Φ w) := by
  set e := QuantumZipper.CA.univalentOPH isOpen_ball hd hi with he
  have hsub : interior K ⊆ ball (0 : ℂ) 1 := by
    refine (interior_mono hK).trans ?_
    rw [interior_closedBall _ one_ne_zero]
  have hopen : ∀ O ⊆ ball (0 : ℂ) 1, IsOpen O → IsOpen (Φ '' O) := fun O hO h =>
    e.isOpen_image_of_subset_source h hO
  have hΩ : IsOpen (Φ '' ball 0 1) := hopen _ Subset.rfl isOpen_ball
  have himg : Φ '' interior K = interior A ∩ Φ '' ball 0 1 := by
    refine Subset.antisymm ?_ ?_
    · refine subset_inter (interior_maximal ?_ (hopen _ hsub isOpen_interior)) (image_mono hsub)
      refine (image_mono (subset_inter interior_subset hsub)).trans ?_
      rw [hA]; exact inter_subset_left
    · rintro y ⟨hy, v, hv, rfl⟩
      set O := interior A ∩ Φ '' ball 0 1 with hO
      have hOo : IsOpen O := isOpen_interior.inter hΩ
      set P := ball (0 : ℂ) 1 ∩ Φ ⁻¹' O with hP
      have hPo : IsOpen P := hd.continuousOn.isOpen_inter_preimage isOpen_ball hOo
      have hPK : P ⊆ K := by
        rintro u ⟨hu, huO⟩
        have : Φ u ∈ Φ '' (K ∩ ball 0 1) := by
          rw [hA]; exact ⟨interior_subset huO.1, huO.2⟩
        obtain ⟨u', hu', e'⟩ := this
        exact hi hu'.2 hu e' ▸ hu'.1
      exact mem_image_of_mem _ (interior_maximal hPK hPo ⟨hv, hy, mem_image_of_mem _ hv⟩)
  by_cases hwK : w ∈ interior K
  swap
  · have h2 : Φ w ∉ interior A := by
      intro h
      have : Φ w ∈ Φ '' interior K := by
        rw [himg]; exact ⟨h, mem_image_of_mem _ hw⟩
      obtain ⟨u, hu, e'⟩ := this
      exact hwK (hi (hsub hu) hw e' ▸ hu)
    rw [connectedComponentIn_eq_empty hwK, connectedComponentIn_eq_empty h2, image_empty]
  have hΦw : Φ w ∈ interior A := by
    have : Φ w ∈ Φ '' interior K := mem_image_of_mem _ hwK
    rw [himg] at this; exact this.1
  have hsubc : connectedComponentIn (interior K) w ⊆ ball 0 1 := (connectedComponentIn_subset _ _).trans hsub
  refine Subset.antisymm ?_ ?_
  · refine (isPreconnected_connectedComponentIn.image _ (hd.continuousOn.mono hsubc)).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hwK)) ?_
    refine (image_mono (connectedComponentIn_subset _ _)).trans ?_
    rw [himg]; exact inter_subset_left
  · -- the component on the other side lies in the image of the disk
    set C := connectedComponentIn (interior A) (Φ w) with hC
    have hCΩ : C ⊆ Φ '' ball 0 1 := hsat
    have hcont : ContinuousOn e.symm (Φ '' ball 0 1) := e.continuousOn_symm
    have hleft : ∀ u ∈ ball (0 : ℂ) 1, e.symm (Φ u) = u := fun u hu =>
      QuantumZipper.CA.univalentOPH_symm_apply_apply isOpen_ball hd hi hu
    have h2 : e.symm '' C ⊆ connectedComponentIn (interior K) w := by
      refine (isPreconnected_connectedComponentIn.image _ (hcont.mono hCΩ)).subset_connectedComponentIn
        ⟨Φ w, mem_connectedComponentIn hΦw, hleft w hw⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have : y ∈ Φ '' interior K := by
        rw [himg]; exact ⟨connectedComponentIn_subset _ _ hy, hCΩ hy⟩
      obtain ⟨u, hu, rfl⟩ := this
      rwa [hleft u (hsub hu)]
    intro y hy
    obtain ⟨u, hu, rfl⟩ := hCΩ hy
    exact mem_image_of_mem _ (h2 ⟨Φ u, hy, hleft u hu⟩)

/-! ### One bead: the path of the interval in the disk -/

/-- `g` is the curve in outward time, `σ` and `m` are the opening time and the area of the component `V`, `τ` is the area filled
in the chart, `γ` is the path of the bead between the two areas, after a dilation by `lam`. -/
theorem bead_value {f : SphereMap} {V : Region} (hf : Extended f half V) (hVp : pole ∉ V) {b : Curve}
    (htr : b.trace = closure half) {g : ℝ → ℂ} {σ s0 s1 lam α β : ℝ} {m : ℝ≥0∞} {τ : ℝ → ℝ≥0∞}
    (hlam : 0 < lam) (hσ : 0 ≤ σ) (hs0 : 0 ≤ s0) (hτ0 : τ 0 = 0) (hτ1 : τ 1 = m) (hτc : ContinuousOn τ (Icc 0 1))
    (hpar : ∀ u ∈ Icc (0 : ℝ) 1, τ u ≠ ⊤ → f (b.run u) = pt (g (σ + (τ u).toReal)))
    (htimes : ∀ s, 0 ≤ s → pt (g s) ∈ V → σ < s ∧ ENNReal.ofReal (s - σ) < m)
    (γ : C(ℝ, ℂ)) (hα : α = max (s0 - σ) 0) (hβ : β = (min (ENNReal.ofReal (s1 - σ)) m).toReal)
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, τ u = ENNReal.ofReal (α + (β - α) * s) →
      γ s = dil lam (i23_cay (b.run u)))
    (hsat : ∀ z, pt z ∈ V → connectedComponentIn (interior (g '' Icc s0 s1)) z ⊆ pt ⁻¹' V)
    {si sj sk : ℝ} (hi : si ∈ Ioo s0 s1) (hj : sj ∈ Ioo s0 s1) (hk : sk ∈ Ioo s0 s1) (hci1 : σ ≤ si)
    (hci2 : ENNReal.ofReal (si - σ) < m) [Decidable (pt (g si) ∈ V)]
    [Decidable ((σ ≤ sj ∧ ENNReal.ofReal (sj - σ) < m) ∧ (σ ≤ sk ∧ ENNReal.ofReal (sk - σ) < m))] :
    (if (σ ≤ sj ∧ ENNReal.ofReal (sj - σ) < m) ∧ (σ ≤ sk ∧ ENNReal.ofReal (sk - σ) < m) then
        recValue (connectedComponentIn (interior (γ '' Icc 0 1)) (γ ((si - σ - α) / (β - α))))
          (γ ((si - σ - α) / (β - α))) (γ ((sj - σ - α) / (β - α))) (γ ((sk - σ - α) / (β - α)))
      else OnePoint.infty) =
    if pt (g si) ∈ V then
      recValue (connectedComponentIn (interior (g '' Icc s0 s1)) (g si)) (g si) (g sj) (g sk)
    else OnePoint.infty := by
  have hfin : min (ENNReal.ofReal (s1 - σ)) m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
  have hβm : ENNReal.ofReal β = min (ENNReal.ofReal (s1 - σ)) m := by rw [hβ, ENNReal.ofReal_toReal hfin]
  have hα0 : 0 ≤ α := hα ▸ le_max_right _ _
  have hβ0 : 0 ≤ β := hβ ▸ ENNReal.toReal_nonneg
  -- the times of the block which lie in the interval
  have hle : ∀ x, 0 ≤ x → x ≤ s1 - σ → ENNReal.ofReal x ≤ m → x ≤ β := by
    intro x hx h1 h2
    rw [← ENNReal.ofReal_le_ofReal_iff hβ0, hβm]
    exact le_min (ENNReal.ofReal_le_ofReal h1) h2
  have hmemαβ : ∀ s ∈ Ioo s0 s1, σ ≤ s → ENNReal.ofReal (s - σ) < m → α ≤ s - σ ∧ s - σ ≤ β := by
    intro s hs h1 h2
    refine ⟨?_, hle _ (by linarith) (by linarith [hs.2]) h2.le⟩
    rw [hα]; exact max_le (by linarith [hs.1]) (by linarith)
  have hαβ : α < β := by
    have h1 := hmemαβ si hi hci1 hci2
    rcases le_or_gt 0 (s0 - σ) with h | h
    · have : α = s0 - σ := by rw [hα, max_eq_left h]
      linarith [hi.1, h1.2]
    · have : α = 0 := by rw [hα, max_eq_right h.le]
      rw [this, ← ENNReal.ofReal_pos, hβm, lt_min_iff]
      exact ⟨ENNReal.ofReal_pos.2 (by linarith [hi.2]), lt_of_le_of_lt (zero_le) hci2⟩
  have hαx : ∀ s ∈ Icc (0 : ℝ) 1, α ≤ α + (β - α) * s ∧ α + (β - α) * s ≤ β := by
    intro s hs
    have h1 := mul_nonneg (sub_nonneg.2 hαβ.le) hs.1
    have h2 := mul_le_of_le_one_right (sub_nonneg.2 hαβ.le) hs.2
    constructor <;> linarith
  -- the area takes all values
  have hivt : ∀ x, ENNReal.ofReal x ≤ m → ∃ u ∈ Icc (0 : ℝ) 1, τ u = ENNReal.ofReal x := by
    intro x hx
    have h := intermediate_value_Icc (zero_le_one' ℝ) hτc (show ENNReal.ofReal x ∈ Icc (τ 0) (τ 1) from
      ⟨by rw [hτ0]; exact zero_le, hτ1 ▸ hx⟩)
    exact h
  have hbr : ∀ u ∈ Icc (0 : ℝ) 1, b.run u ∈ closure half := fun u hu => htr ▸ mem_image_of_mem _ hu
  have hfb : BijOn f half V := hf.1.2.2.1
  set Φ : ℂ → ℂ := fun w => localCoord f (cinv w / lam) with hΦ
  have hfH : ∀ z : ℂ, 0 < z.im → f (pt z) = pt (localCoord f z) := by
    intro z hz
    have hV : f (pt z) ∈ V := hfb.mapsTo (pt_mem_half.2 hz)
    have hne : f (pt z) ≠ pole := fun h => hVp (h ▸ hV)
    obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
    have e : localCoord f z = w := by
      show value (f (pt z)) = w
      rw [← hw]; rfl
    rw [e, ← hw]; rfl
  have hHdiv : ∀ z : ℂ, 0 < z.im → 0 < (z / (lam : ℂ)).im := fun z hz => by
    rw [Complex.div_ofReal_im]; exact div_pos hz hlam
  have hlamC : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hlam.ne'
  have hΦd : DifferentiableOn ℂ Φ (ball 0 1) := by
    intro w hw
    have him := hHdiv _ (cinv_im (mem_ball_zero_iff.1 hw))
    have hmem : pt (cinv w / lam) ∈ half := pt_mem_half.2 him
    have hne : f (pt (cinv w / lam)) ≠ pole := fun h => hVp (h ▸ hfb.mapsTo hmem)
    have h1 := hf.1.2.2.2.2 _ hmem hne
    exact (h1.comp w ((differentiableOn_cinv.differentiableAt (isOpen_ball.mem_nhds hw)).div_const _)
      ).differentiableWithinAt
  have hΦi : InjOn Φ (ball 0 1) := by
    intro w1 h1 w2 h2 e
    have i1 := hHdiv _ (cinv_im (mem_ball_zero_iff.1 h1))
    have i2 := hHdiv _ (cinv_im (mem_ball_zero_iff.1 h2))
    have h3 : f (pt (cinv w1 / lam)) = f (pt (cinv w2 / lam)) := by
      rw [hfH _ i1, hfH _ i2]; exact congrArg pt e
    have h4 := OnePoint.coe_injective (hfb.injOn (pt_mem_half.2 i1) (pt_mem_half.2 i2) h3)
    have h5 : cinv w1 = cinv w2 := (div_left_inj' hlamC).1 h4
    rw [← cay_cinv (mem_ball_zero_iff.1 h1), ← cay_cinv (mem_ball_zero_iff.1 h2), h5]
  -- the point of the disk at an area
  have hw : ∀ u ∈ Icc (0 : ℝ) 1, ‖dil lam (i23_cay (b.run u))‖ ≤ 1 ∧
      (‖dil lam (i23_cay (b.run u))‖ < 1 ↔ b.run u ∈ half) ∧
      (b.run u ∈ half → pt (Φ (dil lam (i23_cay (b.run u)))) = f (b.run u)) := by
    intro u hu
    have hy := hbr u hu
    rw [dil_cay hlam hy]
    rcases closure_half hy with h | ⟨z, hz, h⟩
    · have e : atInfinity (mulChart (lam : ℂ)) (b.run u) = pole := by rw [h]; rfl
      rw [e, h]
      refine ⟨by simp [cay_pole], iff_of_false (by simp [cay_pole]) pole_notMem_half,
        fun h' => absurd h' pole_notMem_half⟩
    · have e : atInfinity (mulChart (lam : ℂ)) (b.run u) = pt ((lam : ℂ) * z) := by rw [h]; rfl
      have him : ((lam : ℂ) * z).im = lam * z.im := Complex.im_ofReal_mul _ _
      have hz' : 0 ≤ ((lam : ℂ) * z).im := by rw [him]; exact mul_nonneg hlam.le hz
      have hiff : ‖i23_cay (pt ((lam : ℂ) * z))‖ < 1 ↔ b.run u ∈ half := by
        rw [norm_cay_lt hz', h, pt_mem_half, him]
        exact mul_pos_iff_of_pos_left hlam
      rw [e]
      refine ⟨norm_cay_le hz', hiff, fun h' => ?_⟩
      have hzp : 0 < z.im := by rwa [h, pt_mem_half] at h'
      have e2 : Φ (i23_cay (pt ((lam : ℂ) * z))) = localCoord f z := by
        show localCoord f (cinv (i23_cay (pt ((lam : ℂ) * z))) / lam) = _
        rw [cinv_cay hz', mul_div_cancel_left₀ z hlamC]
      rw [e2, h, hfH z hzp]
  -- the path in the disk and the path in the plane
  have hK : γ '' Icc 0 1 ⊆ closedBall 0 1 := by
    rintro _ ⟨s, hs, rfl⟩
    have hx := hαx s hs
    obtain ⟨u, hu, e⟩ := hivt (α + (β - α) * s)
      ((ENNReal.ofReal_le_ofReal hx.2).trans (hβm ▸ min_le_right _ _))
    rw [hγ s hs u hu e, mem_closedBall_zero_iff]
    exact (hw u hu).1
  have hA : Φ '' (γ '' Icc 0 1 ∩ ball 0 1) = g '' Icc s0 s1 ∩ Φ '' ball 0 1 := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, ⟨⟨s, hs, rfl⟩, hwb⟩, rfl⟩
      refine ⟨?_, mem_image_of_mem _ hwb⟩
      have hx := hαx s hs
      have hx0 : 0 ≤ α + (β - α) * s := hα0.trans hx.1
      obtain ⟨u, hu, e⟩ := hivt (α + (β - α) * s)
        ((ENNReal.ofReal_le_ofReal hx.2).trans (hβm ▸ min_le_right _ _))
      have e1 := hγ s hs u hu e
      rw [e1, mem_ball_zero_iff, (hw u hu).2.1] at hwb
      have e2 := (hw u hu).2.2 hwb
      rw [← e1, hpar u hu (e ▸ ENNReal.ofReal_ne_top), e, ENNReal.toReal_ofReal hx0] at e2
      refine ⟨σ + (α + (β - α) * s), ?_, (OnePoint.coe_injective e2).symm⟩
      have h1 : s0 - σ ≤ α := hα ▸ le_max_left _ _
      have h2 : β ≤ s1 - σ := by
        have : ENNReal.ofReal β ≤ ENNReal.ofReal (s1 - σ) := hβm ▸ min_le_left _ _
        rcases le_total 0 (s1 - σ) with h | h
        · exact (ENNReal.ofReal_le_ofReal_iff h).1 this
        · rw [ENNReal.ofReal_of_nonpos h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at this
          linarith [hi.2, hci1, hi.1, (hmemαβ si hi hci1 hci2).2]
      constructor <;> linarith [hx.1, hx.2]
    · rintro _ ⟨⟨s, hs, rfl⟩, w', hw', e'⟩
      have hV : pt (g s) ∈ V := by
        rw [← e']
        have i1 := hHdiv _ (cinv_im (mem_ball_zero_iff.1 hw'))
        have : pt (Φ w') = f (pt (cinv w' / lam)) := (hfH _ i1).symm
        rw [this]
        exact hfb.mapsTo (pt_mem_half.2 i1)
      obtain ⟨h1, h2⟩ := htimes s (hs0.trans hs.1) hV
      have hx0 : 0 ≤ s - σ := by linarith
      have hxβ : s - σ ≤ β := hle _ hx0 (by linarith [hs.2]) h2.le
      have hxα : α ≤ s - σ := by rw [hα]; exact max_le (by linarith [hs.1]) hx0
      obtain ⟨u, hu, e⟩ := hivt (s - σ) h2.le
      have e2 := hpar u hu (e ▸ ENNReal.ofReal_ne_top)
      rw [e, ENNReal.toReal_ofReal hx0, add_sub_cancel] at e2
      have huh : b.run u ∈ half := by
        by_contra h
        exact maps_boundary hf (hbr u hu) h (e2 ▸ hV)
      set t := (s - σ - α) / (β - α) with ht
      have htm : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩
      have htx : α + (β - α) * t = s - σ := by
        rw [ht, mul_div_cancel₀ _ (sub_ne_zero.2 hαβ.ne')]; ring
      have e1 := hγ t htm u hu (by rw [htx]; exact e)
      refine ⟨γ t, ⟨mem_image_of_mem _ htm, ?_⟩, ?_⟩
      · rw [e1, mem_ball_zero_iff, (hw u hu).2.1]; exact huh
      · have := (hw u hu).2.2 huh
        rw [e1]
        exact OnePoint.coe_injective (this.trans e2)
  -- the three points
  have hpts : ∀ s ∈ Ioo s0 s1, σ ≤ s → ENNReal.ofReal (s - σ) < m →
      (pt (g s) ∈ V → γ ((s - σ - α) / (β - α)) ∈ ball (0 : ℂ) 1 ∧ Φ (γ ((s - σ - α) / (β - α))) = g s) ∧
      (pt (g s) ∉ V → γ ((s - σ - α) / (β - α)) ∉ ball (0 : ℂ) 1) := by
    intro s hs h1 h2
    have hx := hmemαβ s hs h1 h2
    have hx0 : 0 ≤ s - σ := by linarith
    obtain ⟨u, hu, e⟩ := hivt (s - σ) h2.le
    have e2 := hpar u hu (e ▸ ENNReal.ofReal_ne_top)
    rw [e, ENNReal.toReal_ofReal hx0, add_sub_cancel] at e2
    set t := (s - σ - α) / (β - α) with ht
    have htm : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).2 (by linarith)⟩
    have htx : α + (β - α) * t = s - σ := by
      rw [ht, mul_div_cancel₀ _ (sub_ne_zero.2 hαβ.ne')]; ring
    have e1 := hγ t htm u hu (by rw [htx]; exact e)
    refine ⟨fun hV => ?_, fun hV hb => ?_⟩
    · have huh : b.run u ∈ half := by
        by_contra h
        exact maps_boundary hf (hbr u hu) h (e2 ▸ hV)
      refine ⟨by rw [e1, mem_ball_zero_iff, (hw u hu).2.1]; exact huh, ?_⟩
      have := (hw u hu).2.2 huh
      rw [e1]
      exact OnePoint.coe_injective (this.trans e2)
    · rw [e1, mem_ball_zero_iff, (hw u hu).2.1] at hb
      exact hV (e2 ▸ hfb.mapsTo hb)
  have hint : interior (γ '' Icc 0 1) ⊆ ball (0 : ℂ) 1 := by
    refine (interior_mono hK).trans ?_
    rw [interior_closedBall _ one_ne_zero]
  have hsub : ∀ z, connectedComponentIn (interior (γ '' Icc 0 1)) z ⊆ ball 0 1 := fun z =>
    (connectedComponentIn_subset _ _).trans hint
  obtain ⟨hiV, hiN⟩ := hpts si hi hci1 hci2
  by_cases hV : pt (g si) ∈ V
  swap
  · rw [ite_eq_right hV]
    split_ifs
    · exact recValue_notMem fun h => hiN hV (hint (mem_of_mem_cc h))
    · rfl
  rw [ite_eq_left hV]
  by_cases hc : (σ ≤ sj ∧ ENNReal.ofReal (sj - σ) < m) ∧ (σ ≤ sk ∧ ENNReal.ofReal (sk - σ) < m)
  swap
  · rw [ite_eq_right hc]
    rcases not_and_or.1 hc with h | h
    · refine (recValue_notMem' fun h' => h ?_).symm
      have h1 := htimes sj (hs0.trans hj.1.le) (hsat _ hV h')
      exact ⟨h1.1.le, h1.2⟩
    · refine (recValue_notMem fun h' => h ?_).symm
      have h1 := htimes sk (hs0.trans hk.1.le) (hsat _ hV h')
      exact ⟨h1.1.le, h1.2⟩
  rw [ite_eq_left hc]
  obtain ⟨hiw, hiΦ⟩ := hiV hV
  have hU : Φ '' connectedComponentIn (interior (γ '' Icc 0 1)) (γ ((si - σ - α) / (β - α))) =
      connectedComponentIn (interior (g '' Icc s0 s1)) (g si) := by
    rw [← hiΦ]
    refine image_comp_interior hΦd hΦi hK hA hiw ?_
    rw [hiΦ]
    intro z hz
    have hzV : pt z ∈ V := hsat _ hV hz
    obtain ⟨y, hy, e⟩ := hfb.surjOn hzV
    obtain ⟨z', hz', rfl⟩ := hy
    have hz'' : 0 < z'.im := hz'
    have h1 : 0 ≤ ((lam : ℂ) * z').im := by
      rw [Complex.im_ofReal_mul]; exact (mul_pos hlam hz'').le
    refine ⟨i23_cay (pt ((lam : ℂ) * z')), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_cay_lt h1, Complex.im_ofReal_mul]
      exact mul_pos hlam hz''
    · show localCoord f (cinv (i23_cay (pt ((lam : ℂ) * z'))) / lam) = z
      rw [cinv_cay h1, mul_div_cancel_left₀ z' hlamC]
      exact OnePoint.coe_injective ((hfH z' hz'').symm.trans e)
  by_cases hVj : pt (g sj) ∈ V
  swap
  · have h1 := (hpts sj hj hc.1.1 hc.1.2).2 hVj
    rw [recValue_notMem' (fun h => h1 (hsub _ h)), recValue_notMem']
    exact fun h => hVj (hsat _ hV h)
  by_cases hVk : pt (g sk) ∈ V
  swap
  · have h1 := (hpts sk hk hc.2.1 hc.2.2).2 hVk
    rw [recValue_notMem (fun h => h1 (hsub _ h)), recValue_notMem]
    exact fun h => hVk (hsat _ hV h)
  obtain ⟨hjw, hjΦ⟩ := (hpts sj hj hc.1.1 hc.1.2).1 hVj
  obtain ⟨hkw, hkΦ⟩ := (hpts sk hk hc.2.1 hc.2.2).1 hVk
  rw [← hU, ← hiΦ, ← hjΦ, ← hkΦ]
  exact (i23_1_rec_conf isOpen_ball hΦd hΦi isOpen_interior.connectedComponentIn (hsub _) hiw hjw hkw).symm

/-! ### A bead does not know its embedding -/

/-- A curve seen through a homeomorphism of the sphere is the composed path, run by another increasing clock. -/
theorem map_run_eq (b : Curve) (hne : b.run 0 ≠ b.run 1) (f : Sph → Sph) (hf : Continuous f)
    (hfi : Function.Injective f) : ∃ φ : I ≃o I, ∀ u : I, (b.map f).run (φ u) = f (b.run u) := by
  set p : RawCurve := ⟨fun u => f (b.run u),
    hf.comp ((IGBlueprint.Lib.N17_2Window.continuous_run b).comp continuous_subtype_val)⟩ with hp
  have hmap : b.map f = Curve.ofRaw p :=
    IGBlueprint.Lib.N17_2Chart.ofFun_eq (F := f ∘ b.run) (p := p) fun _ => rfl
  have hL : 0 < Curve.clock p 1 := by
    rcases (IGBlueprint.Lib.N4_3Rep.clock_nonneg p 1).lt_or_eq with h | h
    · exact h
    · exfalso
      refine hne (hfi ?_)
      exact IGBlueprint.Lib.N4_3Rep.eq_of_clock_eq p (zero_le_one : (0 : I) ≤ 1)
        (by rw [IGBlueprint.Lib.N4_3Rep.clock_zero, ← h])
  have hLb : 0 < IGBlueprint.Lib.N1_1.Lc b := by
    refine IGBlueprint.Lib.N1_1.Lc_pos_of_ne ?_
    exact hne
  have hsm : StrictMono (IGBlueprint.Lib.N4_3Rep.Phi p) := by
    intro x y hxy
    refine lt_of_le_of_ne (IGBlueprint.Lib.N4_3Rep.Phi_mono p hxy.le) fun h => ?_
    obtain ⟨t, hxt, hty, ht⟩ := IGBlueprint.Lib.N1_1.rep_ne_on_interval b hLb hxy
    have h1 : IGBlueprint.Lib.N4_3Rep.Phi p x = IGBlueprint.Lib.N4_3Rep.Phi p t :=
      le_antisymm (IGBlueprint.Lib.N4_3Rep.Phi_mono p hxt)
        (h ▸ IGBlueprint.Lib.N4_3Rep.Phi_mono p hty)
    have h2 := hfi (IGBlueprint.Lib.N4_3Rep.eq_of_Phi_eq p hL h1)
    rw [IGBlueprint.Lib.N1_2.run_eq_rep, IGBlueprint.Lib.N1_2.run_eq_rep] at h2
    exact ht h2.symm
  refine ⟨hsm.orderIsoOfSurjective _ (IGBlueprint.Lib.N4_3Rep.Phi_surj p hL), fun u => ?_⟩
  rw [hmap, IGBlueprint.Lib.N1_2.run_eq_rep]
  exact IGBlueprint.Lib.N1_1.rep_ofRaw_Phi hL u

/-- The area filled in the chart of the bead. -/
def clk (γ : ℝ) (p : Dec hWin 1) : ℝ → ℝ≥0∞ := i23_fill (qArea γ p.1) id (p.2 0)

/-- The area of the bead. -/
def mass (γ : ℝ) (p : Dec hWin 1) : ℝ≥0∞ := qArea γ p.1 (pt ⁻¹' half)

structure Good (γ : ℝ) (p : Dec hWin 1) : Prop where
  zero : clk γ p 0 = 0
  cont : ContinuousOn (clk γ p) (Icc 0 1)
  mono : StrictMonoOn (clk γ p) (Icc 0 1)
  start : (p.2 0).start = pt 0
  finish : (p.2 0).finish = pole
  trace : (p.2 0).trace = closure half

theorem clk_one {γ : ℝ} {p : Dec hWin 1} (hp : Good γ p) : clk γ p 1 = mass γ p := by
  unfold clk i23_fill mass
  have e : (p.2 0).run '' Icc (0 : ℝ) 1 = closure half := hp.trace
  rw [image_id, e, inter_eq_left.2 subset_closure]

theorem meas_cut (b : Curve) (s : Set ℝ) (hs : IsCompact s) : MeasurableSet (pt ⁻¹' (half ∩ b.run '' s)) := by
  refine (OnePoint.continuous_coe.measurable) ?_
  refine (IGBlueprint.Lib.N1_1.isOpen_half.measurableSet).inter ?_
  exact (hs.image (IGBlueprint.Lib.N17_2Window.continuous_run b)).isClosed.measurableSet

/-- What a dilation does to a good bead. -/
theorem good_mulDec {γ : ℝ} {p : Dec hWin 1} (hp : Good γ p) {a : ℝ} (ha : 0 < a)
    (hsc : ∀ B ⊆ points hWin, MeasurableSet B →
      qArea γ (mulDec γ (a : ℂ) p).1 B = qArea γ p.1 (mulChart (a : ℂ) '' B)) :
    Good γ (mulDec γ (a : ℂ) p) ∧ mass γ (mulDec γ (a : ℂ) p) = mass γ p ∧
      ∃ φ : I ≃o I, ∀ u : I, ((mulDec γ (a : ℂ) p).2 0).run (φ u) =
          atInfinity (mulChart (a : ℂ)⁻¹) ((p.2 0).run u) ∧ clk γ (mulDec γ (a : ℂ) p) (φ u) = clk γ p u := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hai : (a : ℂ)⁻¹ ≠ 0 := inv_ne_zero haC
  set q := mulDec γ (a : ℂ) p with hq
  set f : Sph → Sph := atInfinity (mulChart (a : ℂ)⁻¹) with hf
  have hfc : Continuous f := continuous_mulSph hai
  have hfi : Function.Injective f := Option.map_injective (mul_right_injective₀ hai)
  have hqb : q.2 0 = (p.2 0).map f := rfl
  have hne : (p.2 0).run 0 ≠ (p.2 0).run 1 := by
    have h0 : (p.2 0).run 0 = pt 0 := hp.start
    have h1 : (p.2 0).run 1 = pole := hp.finish
    rw [h0, h1]
    exact OnePoint.coe_ne_infty 0
  obtain ⟨φ, hφ⟩ := map_run_eq (p.2 0) hne f hfc hfi
  have hai' : (a : ℂ)⁻¹ = ((a⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv a).symm
  have hsmul : ∀ z : ℂ, ((a : ℂ)⁻¹ * z).im = a⁻¹ * z.im := fun z => by rw [hai', Complex.im_ofReal_mul]
  have hfpt : ∀ z : ℂ, f (pt z) = pt ((a : ℂ)⁻¹ * z) := fun z => rfl
  have hfhalf : f '' half = half := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      rw [hfpt, pt_mem_half, hsmul]
      exact mul_pos (inv_pos.2 ha) hz
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨pt ((a : ℂ) * z), pt_mem_half.2 ?_, ?_⟩
      · rw [Complex.im_ofReal_mul]; exact mul_pos ha hz
      · rw [hfpt, inv_mul_cancel_left₀ haC]
  have hprefix : ∀ u : I, (q.2 0).run '' Icc (0 : ℝ) (φ u) = f '' ((p.2 0).run '' Icc (0 : ℝ) u) := by
    intro u
    have h0 : φ 0 = 0 := φ.map_bot
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      have hxI : x ∈ I := ⟨hx.1, hx.2.trans (φ u).2.2⟩
      obtain ⟨w, hw⟩ := φ.surjective ⟨x, hxI⟩
      have hwu : w ≤ u := by
        refine φ.le_iff_le.1 ?_
        rw [hw]; exact hx.2
      refine ⟨(p.2 0).run w, mem_image_of_mem _ ⟨w.2.1, hwu⟩, ?_⟩
      rw [← hφ w, hw, hqb]
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hxI : x ∈ I := ⟨hx.1, hx.2.trans u.2.2⟩
      refine ⟨φ ⟨x, hxI⟩, ⟨(φ _).2.1, φ.monotone (show (⟨x, hxI⟩ : I) ≤ u from hx.2)⟩, ?_⟩
      exact hφ ⟨x, hxI⟩
  have hclk : ∀ u : I, clk γ q (φ u) = clk γ p u := by
    intro u
    set E := pt ⁻¹' (half ∩ (p.2 0).run '' Icc (0 : ℝ) u) with hE
    have hEm : MeasurableSet E := meas_cut _ _ isCompact_Icc
    have hEH : E ⊆ points hWin := fun z hz => pt_mem_half.1 hz.1
    have e1 : pt ⁻¹' (half ∩ (q.2 0).run '' Icc (0 : ℝ) (φ u)) = mulChart (a : ℂ)⁻¹ '' E := by
      have e2 : half ∩ f '' ((p.2 0).run '' Icc (0 : ℝ) u) = f '' (half ∩ (p.2 0).run '' Icc (0 : ℝ) u) := by
        rw [image_inter hfi, hfhalf]
      rw [hprefix, e2]
      ext z
      constructor
      · rintro ⟨y, hy, e⟩
        obtain ⟨w, -, rfl⟩ := hy.1
        exact ⟨w, hy, OnePoint.coe_injective ((hfpt w).symm.trans e)⟩
      · rintro ⟨w, hw, rfl⟩
        exact ⟨pt w, hw, rfl⟩
    have e3 : mulChart (a : ℂ)⁻¹ '' E = mulChart (a : ℂ) ⁻¹' E := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        show mulChart (a : ℂ) (mulChart (a : ℂ)⁻¹ w) ∈ E
        rwa [show mulChart (a : ℂ) (mulChart (a : ℂ)⁻¹ w) = w from mul_inv_cancel_left₀ haC w]
      · intro hz
        exact ⟨_, hz, inv_mul_cancel_left₀ haC z⟩
    have e4 : mulChart (a : ℂ) '' (mulChart (a : ℂ)⁻¹ '' E) = E := by
      rw [image_image]
      refine (image_congr fun w _ => ?_).trans (image_id E)
      exact mul_inv_cancel_left₀ haC w
    unfold clk i23_fill
    rw [image_id, image_id, e1, hsc _ ?_ ?_, e4]
    · rintro _ ⟨w, hw, rfl⟩
      show 0 < ((a : ℂ)⁻¹ * w).im
      rw [hsmul]; exact mul_pos (inv_pos.2 ha) (hEH hw)
    · rw [e3]
      exact (measurable_const_mul (a : ℂ)) hEm
  have h0 : φ 0 = 0 := φ.map_bot
  have h1 : φ 1 = 1 := φ.map_top
  have hrun0 : (q.2 0).run 0 = pt 0 := by
    have := hφ 0
    rw [h0, show (p.2 0).run ((0 : I) : ℝ) = pt 0 from hp.start, hfpt, mul_zero] at this
    exact this
  have hrun1 : (q.2 0).run 1 = pole := by
    have := hφ 1
    rw [h1, show (p.2 0).run ((1 : I) : ℝ) = pole from hp.finish] at this
    exact this
  have htrace : (q.2 0).trace = closure half := by
    have e : (q.2 0).trace = f '' (p.2 0).trace := by
      have := hprefix 1
      rw [h1] at this
      exact this
    rw [e, hp.trace]
    have hcl : IsClosedMap f := hfc.isClosedMap
    rw [← hcl.closure_image_eq_of_continuous hfc, hfhalf]
  have hinv : ∀ x (hx : x ∈ I), clk γ q x = clk γ p (φ.symm ⟨x, hx⟩) := by
    intro x hx
    have := hclk (φ.symm ⟨x, hx⟩)
    rwa [φ.apply_symm_apply] at this
  have hzero : clk γ q 0 = 0 := by
    have := hclk 0
    rw [h0] at this
    exact this.trans hp.zero
  have hcont : ContinuousOn (clk γ q) (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : (Icc (0 : ℝ) 1).domRestrict (clk γ q) = (fun w : I => clk γ p w) ∘ φ.symm :=
      funext fun x => hinv x.1 x.2
    rw [e]
    exact (continuousOn_iff_continuous_domRestrict.1 hp.cont).comp φ.symm.continuous
  have hmono : StrictMonoOn (clk γ q) (Icc 0 1) := by
    intro x hx y hy hxy
    rw [hinv x hx, hinv y hy]
    exact hp.mono (φ.symm _).2 (φ.symm _).2 (φ.symm.strictMono (show (⟨x, hx⟩ : I) < ⟨y, hy⟩ from hxy))
  have hgood : Good γ q := ⟨hzero, hcont, hmono, hrun0, hrun1, htrace⟩
  refine ⟨hgood, ?_, φ, fun u => ⟨hφ u, hclk u⟩⟩
  rw [← clk_one hgood, ← clk_one hp]
  have := hclk 1
  rwa [h1] at this

/-! ### The data of a bead -/

theorem norm_div_max (w : ℂ) : ‖w / ((max 1 ‖w‖ : ℝ) : ℂ)‖ ≤ 1 := by
  have h : 0 < max 1 ‖w‖ := lt_max_of_lt_left one_pos
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h.le, div_le_one h]
  exact le_max_right _ _

theorem continuous_turn :
    Continuous fun p : ℝ × ℂ => dil (Real.exp p.1) (p.2 / ((max 1 ‖p.2‖ : ℝ) : ℂ)) := by
  have hv : Continuous fun p : ℝ × ℂ => p.2 / ((max 1 ‖p.2‖ : ℝ) : ℂ) :=
    continuous_snd.div (Complex.continuous_ofReal.comp (continuous_const.max continuous_snd.norm))
      fun p => Complex.ofReal_ne_zero.2 (lt_max_of_lt_left one_pos).ne'
  have he : Continuous fun p : ℝ × ℂ => ((Real.exp p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_fst)
  unfold dil
  exact (((he.add continuous_const).mul hv).add (he.sub continuous_const)).div
    (((he.sub continuous_const).mul hv).add (he.add continuous_const))
    fun p => dil_den (Real.exp_pos _) (norm_div_max _)

/-- The dilation by `e^t` in the disk, made continuous on the whole plane. -/
def turn (t : ℝ) : C(ℂ, ℂ) :=
  ⟨fun w => dil (Real.exp t) (w / ((max 1 ‖w‖ : ℝ) : ℂ)),
    continuous_turn.comp (Continuous.prodMk continuous_const continuous_id)⟩

theorem turn_apply {t : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1) : turn t w = dil (Real.exp t) w := by
  show dil _ (w / ((max 1 ‖w‖ : ℝ) : ℂ)) = _
  rw [max_eq_left hw, Complex.ofReal_one, div_one]

theorem continuous_turn_apply : Continuous fun q : ℝ × ℂ => turn q.1 q.2 := continuous_turn

attribute [local irreducible] turn

def clampC : C(ℝ, ℝ) := ⟨fun s => max 0 (min 1 s), by fun_prop⟩

theorem clampC_of_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : clampC s = s := by
  show max 0 (min 1 s) = s
  rw [min_eq_right hs.2, max_eq_right hs.1]

theorem clampC_mem (s : ℝ) : clampC s ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- A numbering of the rationals. -/
def rat (n : ℕ) : ℚ := Denumerable.ofNat ℚ n

theorem rat_surj : Function.Surjective rat := fun r =>
  ⟨Denumerable.eqv ℚ r, (Denumerable.eqv ℚ).symm_apply_apply r⟩

section Data

variable (γ : ℝ) (W : Dec hWin 1 × ℝ × ℝ → C(ℝ, ℂ))

/-- The point of the path at the area `r`. -/
def atArea (r : ℝ) (p : Dec hWin 1) : ℂ := W (p, r, r) 0

/-- The `n`-th rational is an area at which the path is at neither of the two marked points. -/
def Mark (n : ℕ) (p : Dec hWin 1) : Prop :=
  0 ≤ (rat n : ℝ) ∧ ENNReal.ofReal (rat n) ≤ mass γ p ∧ atArea W (rat n) p ≠ 1 ∧ atArea W (rat n) p ≠ -1

theorem ex_mark (p : Dec hWin 1) : ∃ n, Mark γ W n p ∨ ∀ k, ¬Mark γ W k p := by
  by_cases h : ∃ k, Mark γ W k p
  · exact h.imp fun _ h => Or.inl h
  · exact ⟨0, Or.inr (not_exists.1 h)⟩

open Classical in
def markIndex (p : Dec hWin 1) : ℕ := Nat.find (ex_mark γ W p)

/-- The logarithm of the dilation which puts the marked point on the unit circle. -/
def turnBy (p : Dec hWin 1) : ℝ := -Real.log ‖cinv (atArea W (rat (markIndex γ W p)) p)‖

def bpath (n : ℕ) (p : Dec hWin 1) : C(ℝ, ℂ) :=
  (turn (turnBy γ W p)).comp ((W (p, 0, (min (n : ℝ≥0∞) (mass γ p)).toReal)).comp clampC)

/-- The area of a bead and its turned paths up to the areas `n`. -/
def bdata (p : Dec hWin 1) : ℝ≥0∞ × (ℕ → C(ℝ, ℂ)) := (mass γ p, fun n => bpath γ W n p)

theorem pt_preimage_half : pt ⁻¹' half = {z : ℂ | 0 < z.im} := by
  ext z; exact pt_mem_half

theorem meas_half : MeasurableSet (pt ⁻¹' half) := by
  rw [pt_preimage_half]
  exact (isOpen_lt continuous_const Complex.continuous_im).measurableSet

theorem meas_mass (hm : Measurable (qArea γ : Fld hWin → Measure ℂ)) : Measurable (mass γ) :=
  (Measure.measurable_coe meas_half).comp (hm.comp measurable_fst)

theorem meas_atArea (hW : Measurable W) (r : ℝ) : Measurable (atArea W r) :=
  (continuous_eval_const (0 : ℝ)).measurable.comp (hW.comp (measurable_id.prodMk measurable_const))

theorem continuous_turnPath :
    Continuous fun q : ℝ × C(ℝ, ℂ) => (turn q.1).comp (q.2.comp clampC) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have h1 : Continuous fun x : (ℝ × C(ℝ, ℂ)) × ℝ => x.1.2 (clampC x.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk (clampC.continuous.comp continuous_snd))
  exact continuous_turn_apply.comp₂ continuous_fst.fst h1

theorem meas_bdata (hm : Measurable (qArea γ : Fld hWin → Measure ℂ)) (hW : Measurable W) :
    Measurable (bdata γ W) := by
  classical
  have hM : ∀ n, MeasurableSet {p | Mark γ W n p} := by
    intro n
    refine MeasurableSet.inter (MeasurableSet.const _) ((measurableSet_le measurable_const (meas_mass γ hm)).inter
      (MeasurableSet.inter ?_ ?_))
    · exact meas_atArea W hW _ (measurableSet_singleton (1 : ℂ)).compl
    · exact meas_atArea W hW _ (measurableSet_singleton (-1 : ℂ)).compl
  have hidx : Measurable (markIndex γ W) := by
    refine measurable_find (ex_mark γ W) fun k => ?_
    refine (hM k).union ?_
    show MeasurableSet {p | ∀ j, ¬Mark γ W j p}
    rw [setOf_forall]
    exact MeasurableSet.iInter fun j => (hM j).compl
  have hat : Measurable fun q : ℕ × Dec hWin 1 => atArea W (rat q.1) q.2 :=
    measurable_from_prod_countable_right fun n => meas_atArea W hW (rat n)
  have hturn : Measurable (turnBy γ W) := by
    have h1 : Measurable fun p => atArea W (rat (markIndex γ W p)) p :=
      hat.comp (hidx.prodMk measurable_id)
    have h2 : Measurable cinv := by unfold cinv; fun_prop
    exact (Real.measurable_log.comp (h2.comp h1).norm).neg
  refine (meas_mass γ hm).prodMk (Measurable.of_eval fun n => ?_)
  have hpath : Measurable fun p : Dec hWin 1 => W (p, 0, (min (n : ℝ≥0∞) (mass γ p)).toReal) :=
    hW.comp (measurable_id.prodMk (measurable_const.prodMk
      (measurable_const.min (meas_mass γ hm)).ennreal_toReal))
  exact continuous_turnPath.measurable.comp (hturn.prodMk hpath)

/-- What `W` is known to do. -/
def Reads : Prop :=
  ∀ (p : Dec hWin 1) (α β : ℝ),
    let τ := i23_fill (qArea γ p.1) id (p.2 0)
    τ 0 = 0 → ContinuousOn τ (Icc 0 1) → StrictMonoOn τ (Icc 0 1) → (p.2 0).trace = closure half →
    0 ≤ α → α ≤ β → ENNReal.ofReal β ≤ τ 1 →
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, τ u = ENNReal.ofReal (α + (β - α) * s) →
      W (p, α, β) s = i23_cay ((p.2 0).run u)

variable {γ W}

theorem Reads.val (hR : Reads γ W) {p : Dec hWin 1} (hp : Good γ p) {α β : ℝ} (h1 : 0 ≤ α) (h2 : α ≤ β)
    (h3 : ENNReal.ofReal β ≤ mass γ p) {s u : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : clk γ p u = ENNReal.ofReal (α + (β - α) * s)) : W (p, α, β) s = i23_cay ((p.2 0).run u) :=
  hR p α β hp.zero hp.cont hp.mono hp.trace h1 h2
    (show ENNReal.ofReal β ≤ clk γ p 1 by rw [clk_one hp]; exact h3) s hs u hu h

theorem Good.ivt {p : Dec hWin 1} (hp : Good γ p) {x : ℝ} (hx : ENNReal.ofReal x ≤ mass γ p) :
    ∃ u ∈ Icc (0 : ℝ) 1, clk γ p u = ENNReal.ofReal x :=
  intermediate_value_Icc (zero_le_one' ℝ) hp.cont
    ⟨by rw [hp.zero]; exact zero_le, by rw [clk_one hp]; exact hx⟩

theorem cay_ne_one {z : ℂ} (hz : 0 ≤ z.im) : i23_cay (pt z) ≠ 1 := by
  rw [cay_pt, Ne, div_eq_one_iff_eq (add_I_ne hz)]
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.add_im, Complex.I_im] at this
  linarith

theorem cay_eq_neg_one {z : ℂ} (hz : 0 ≤ z.im) : i23_cay (pt z) = -1 ↔ z = 0 := by
  rw [cay_pt, div_eq_iff (add_I_ne hz)]
  constructor
  · intro h
    have : (2 : ℂ) * z = 0 := by linear_combination h
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  · rintro rfl; ring

theorem exists_mark (hR : Reads γ W) {p : Dec hWin 1} (hp : Good γ p) : ∃ n, Mark γ W n p := by
  have hI : pt Complex.I ∈ (p.2 0).run '' Icc (0 : ℝ) 1 := by
    have e : (p.2 0).run '' Icc (0 : ℝ) 1 = closure half := hp.trace
    rw [e]
    exact subset_closure (pt_mem_half.2 (by simp))
  obtain ⟨u0, hu0, e0⟩ := hI
  have hopen : IsOpen ((p.2 0).run ⁻¹' half) :=
    IGBlueprint.Lib.N1_1.isOpen_half.preimage (IGBlueprint.Lib.N17_2Window.continuous_run _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen u0
    (show (p.2 0).run u0 ∈ half by rw [e0]; exact pt_mem_half.2 (by simp))
  set c := max 0 (u0 - ε / 2) with hc
  set d := min 1 (u0 + ε / 2) with hd
  have hcu : c ≤ u0 := max_le hu0.1 (by linarith)
  have hud : u0 ≤ d := le_min hu0.2 (by linarith)
  have hcd : c < d := by
    rw [hc, hd]
    exact max_lt (lt_min one_pos (by linarith [hu0.1])) (lt_min (by linarith [hu0.2]) (by linarith))
  have hc0 : 0 ≤ c := le_max_left _ _
  have hd1 : d ≤ 1 := min_le_left _ _
  have hlt : clk γ p c < clk γ p d := hp.mono ⟨hc0, hcu.trans hu0.2⟩ ⟨hu0.1.trans hud, hd1⟩ hcd
  obtain ⟨r, hr0, hr1, hr2⟩ := ENNReal.lt_iff_exists_rat_btwn.1 hlt
  have hcont : ContinuousOn (clk γ p) (Icc c d) := hp.cont.mono (Icc_subset_Icc hc0 hd1)
  obtain ⟨u, hu, e⟩ := intermediate_value_Icc hcd.le hcont
    (show ENNReal.ofReal (r : ℝ) ∈ Icc (clk γ p c) (clk γ p d) from ⟨hr1.le, hr2.le⟩)
  have huI : u ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hu.1, hu.2.trans hd1⟩
  have hhalf : (p.2 0).run u ∈ half := by
    refine hball ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have h1 : u0 - ε / 2 ≤ c := le_max_right _ _
    have h2 : d ≤ u0 + ε / 2 := min_le_right _ _
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hrm : ENNReal.ofReal (r : ℝ) ≤ mass γ p := by
    rw [← clk_one hp]
    exact hr2.le.trans (hp.mono.monotoneOn ⟨hu0.1.trans hud, hd1⟩ (right_mem_Icc.2 zero_le_one) hd1)
  have hr0' : (0 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr0
  have hat : atArea W r p = i23_cay ((p.2 0).run u) :=
    hR.val hp hr0' le_rfl hrm (s := 0) (left_mem_Icc.2 zero_le_one) huI (by rw [e, mul_zero, add_zero])
  obtain ⟨z, hz, ez⟩ := hhalf
  obtain ⟨n, hn⟩ := rat_surj r
  have hz' : 0 < z.im := hz
  refine ⟨n, ?_⟩
  unfold Mark
  rw [hn, hat, ← ez]
  refine ⟨hr0', hrm, cay_ne_one hz'.le, fun h => ?_⟩
  rw [(cay_eq_neg_one hz'.le).1 h] at hz'
  exact lt_irrefl _ hz'

/-- The data of a bead do not depend on its embedding. -/
theorem bdata_mulDec (hR : Reads γ W) {p : Dec hWin 1} (hp : Good γ p) {a : ℝ} (ha : 0 < a)
    (hsc : ∀ B ⊆ points hWin, MeasurableSet B →
      qArea γ (mulDec γ (a : ℂ) p).1 B = qArea γ p.1 (mulChart (a : ℂ) '' B)) :
    bdata γ W (mulDec γ (a : ℂ) p) = bdata γ W p := by
  classical
  obtain ⟨hq, hmass, φ, hφ⟩ := good_mulDec hp ha hsc
  set q := mulDec γ (a : ℂ) p
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha.ne'
  have hai' : (a : ℂ)⁻¹ = ((a⁻¹ : ℝ) : ℂ) := (Complex.ofReal_inv a).symm
  set f : Sph → Sph := atInfinity (mulChart (a : ℂ)⁻¹) with hf
  -- the two paths at one area
  have hpair : ∀ α β : ℝ, 0 ≤ α → α ≤ β → ENNReal.ofReal β ≤ mass γ p → ∀ s ∈ Icc (0 : ℝ) 1,
      ∃ y ∈ closure half, f y ∈ closure half ∧ W (p, α, β) s = i23_cay y ∧ W (q, α, β) s = i23_cay (f y) := by
    intro α β h1 h2 h3 s hs
    have h4 : α + (β - α) * s ≤ β := by
      have := mul_le_of_le_one_right (sub_nonneg.2 h2) hs.2
      linarith
    obtain ⟨u, hu, e⟩ := hp.ivt ((ENNReal.ofReal_le_ofReal h4).trans h3)
    have hφu := hφ ⟨u, hu⟩
    refine ⟨(p.2 0).run u, hp.trace ▸ mem_image_of_mem _ hu, ?_, hR.val hp h1 h2 h3 hs hu e, ?_⟩
    · have h5 : (q.2 0).run (φ ⟨u, hu⟩) ∈ closure half := hq.trace ▸ mem_image_of_mem _ (φ ⟨u, hu⟩).2
      rwa [hφu.1] at h5
    · rw [← hφu.1]
      exact hR.val hq h1 h2 (hmass.symm ▸ h3) hs (φ ⟨u, hu⟩).2 (hφu.2.trans e)
  have hfpt : ∀ z : ℂ, f (pt z) = pt ((a : ℂ)⁻¹ * z) := fun z => rfl
  have him : ∀ z : ℂ, 0 ≤ z.im → 0 ≤ ((a : ℂ)⁻¹ * z).im := fun z hz => by
    rw [hai', Complex.im_ofReal_mul]; exact mul_nonneg (inv_nonneg.2 ha.le) hz
  have hmarks : ∀ y ∈ closure half, (i23_cay (f y) = 1 ↔ i23_cay y = 1) ∧
      (i23_cay (f y) = -1 ↔ i23_cay y = -1) := by
    intro y hy
    rcases closure_half hy with rfl | ⟨z, hz, rfl⟩
    · have e : f pole = pole := rfl
      rw [e]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · rw [hfpt]
      refine ⟨iff_of_false (cay_ne_one (him z hz)) (cay_ne_one hz), ?_⟩
      rw [cay_eq_neg_one (him z hz), cay_eq_neg_one hz, mul_eq_zero, or_iff_right (inv_ne_zero haC)]
  have hmarkiff : ∀ n, Mark γ W n q ↔ Mark γ W n p := by
    intro n
    unfold Mark
    rw [hmass]
    refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
    obtain ⟨y, hy, -, e1, e2⟩ := hpair _ _ h0 le_rfl h1 0 (left_mem_Icc.2 zero_le_one)
    unfold atArea
    rw [e1, e2, Ne, Ne, Ne, Ne, (hmarks y hy).1, (hmarks y hy).2]
  have hidx : markIndex γ W q = markIndex γ W p := by
    refine Nat.find_congr' fun {n} => ?_
    simp only [hmarkiff]
  have hmp : Mark γ W (markIndex γ W p) p := by
    have h := Nat.find_spec (ex_mark γ W p)
    rcases h with h | h
    · exact h
    · obtain ⟨n, hn⟩ := exists_mark hR hp
      exact absurd hn (h n)
  have hturn : Real.exp (turnBy γ W q) = Real.exp (turnBy γ W p) * a := by
    obtain ⟨h0, h1, h2, h3⟩ := hmp
    obtain ⟨y, hy, -, e1, e2⟩ := hpair _ _ h0 le_rfl h1 0 (left_mem_Icc.2 zero_le_one)
    unfold atArea at h2 h3
    rw [e1] at h2 h3
    unfold turnBy atArea
    rw [hidx, e1, e2]
    rcases closure_half hy with rfl | ⟨z, hz, rfl⟩
    · exact absurd cay_pole h2
    · have hz0 : z ≠ 0 := fun h => h3 ((cay_eq_neg_one hz).2 h)
      have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
      rw [hfpt, cinv_cay (him z hz), cinv_cay hz, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ha.le,
        Real.exp_neg, Real.exp_neg, Real.exp_log (mul_pos (inv_pos.2 ha) hzn), Real.exp_log hzn]
      rw [mul_inv, inv_inv, mul_comm]
  refine Prod.ext hmass (funext fun n => ContinuousMap.ext fun s => ?_)
  show turn (turnBy γ W q) (W (q, 0, (min (n : ℝ≥0∞) (mass γ q)).toReal) (clampC s)) =
    turn (turnBy γ W p) (W (p, 0, (min (n : ℝ≥0∞) (mass γ p)).toReal) (clampC s))
  rw [hmass]
  have hfin : min (n : ℝ≥0∞) (mass γ p) ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) (min_le_left _ _)
  have hβ : ENNReal.ofReal (min (n : ℝ≥0∞) (mass γ p)).toReal ≤ mass γ p := by
    rw [ENNReal.ofReal_toReal hfin]; exact min_le_right _ _
  obtain ⟨y, hy, hfy, e1, e2⟩ := hpair 0 _ le_rfl ENNReal.toReal_nonneg hβ (clampC s) (clampC_mem s)
  rw [e1, e2, turn_apply (norm_cay_mem hfy).1, turn_apply (norm_cay_mem hy).1, dil_cay (Real.exp_pos _) hfy,
    dil_cay (Real.exp_pos _) hy, hturn]
  congr 1
  rcases closure_half hy with rfl | ⟨z, -, rfl⟩
  · rfl
  · rw [hfpt]
    refine congrArg pt ?_
    show ((Real.exp (turnBy γ W p) * a : ℝ) : ℂ) * ((a : ℂ)⁻¹ * z) = (Real.exp (turnBy γ W p) : ℂ) * z
    rw [Complex.ofReal_mul, mul_assoc, mul_inv_cancel_left₀ haC]

end Data

/-! ### The record from the data of the beads -/

abbrev BData : Type := ℝ≥0∞ × (ℕ → C(ℝ, ℂ))

/-- The area after the opening at which the interval starts. -/
def lo (s0 : ℝ) (o : ℝ≥0∞) : ℝ := max (s0 - o.toReal) 0

/-- The area after the opening at which the interval ends or the bead closes. -/
def hi (s1 : ℝ) (o m : ℝ≥0∞) : ℝ := (min (ENNReal.ofReal (s1 - o.toReal)) m).toReal

def aff (u v : ℝ) : C(ℝ, ℝ) := ⟨fun s => u + v * s, by fun_prop⟩

/-- The path of the bead between these two areas, on `[0, 1]`. -/
def wpath (s0 s1 : ℝ) (o : ℝ≥0∞) (x : BData) : C(ℝ, ℂ) :=
  (x.2 ⌈hi s1 o x.1⌉₊).comp
    (aff (lo s0 o / (min (⌈hi s1 o x.1⌉₊ : ℝ≥0∞) x.1).toReal)
      ((hi s1 o x.1 - lo s0 o) / (min (⌈hi s1 o x.1⌉₊ : ℝ≥0∞) x.1).toReal))

def wtime (s0 s1 : ℝ) (o m : ℝ≥0∞) (s : ℝ) : ℝ := (s - o.toReal - lo s0 o) / (hi s1 o m - lo s0 o)

/-- The time `s` falls into the bead which opens at `o` and has area `m`. -/
def inb (o m : ℝ≥0∞) (s : ℝ) : Prop := o ≤ ENNReal.ofReal s ∧ ENNReal.ofReal s < o + m

open Classical in
def bval (s0 s1 si sj sk : ℝ) (o : ℝ≥0∞) (x : BData) : OnePoint ℂ :=
  if inb o x.1 sj ∧ inb o x.1 sk then
    recValue (connectedComponentIn (interior (wpath s0 s1 o x '' Icc 0 1)) (wpath s0 s1 o x (wtime s0 s1 o x.1 si)))
      (wpath s0 s1 o x (wtime s0 s1 o x.1 si)) (wpath s0 s1 o x (wtime s0 s1 o x.1 sj))
      (wpath s0 s1 o x (wtime s0 s1 o x.1 sk))
  else OnePoint.infty

theorem meas_inb (s : ℝ) : MeasurableSet {q : ℝ≥0∞ × ℝ≥0∞ | inb q.1 q.2 s} :=
  (measurableSet_le measurable_fst measurable_const).inter
    (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))

attribute [local irreducible] recValue connectedComponentIn interior in
theorem meas_bval (s0 s1 si sj sk : ℝ) : Measurable fun q : ℝ≥0∞ × BData => bval s0 s1 si sj sk q.1 q.2 := by
  classical
  have ho : Measurable fun q : ℝ≥0∞ × BData => q.1.toReal := measurable_fst.ennreal_toReal
  have hlo : Measurable fun q : ℝ≥0∞ × BData => lo s0 q.1 := (measurable_const.sub ho).max measurable_const
  have hhi : Measurable fun q : ℝ≥0∞ × BData => hi s1 q.1 q.2.1 :=
    ((measurable_const.sub ho).ennreal_ofReal.min measurable_snd.fst).ennreal_toReal
  have hn : Measurable fun q : ℝ≥0∞ × BData => ⌈hi s1 q.1 q.2.1⌉₊ := Nat.measurable_ceil.comp hhi
  have hb : Measurable fun q : ℝ≥0∞ × BData => (min (⌈hi s1 q.1 q.2.1⌉₊ : ℝ≥0∞) q.2.1).toReal :=
    (((measurable_from_nat (f := fun n : ℕ => (n : ℝ≥0∞))).comp hn).min measurable_snd.fst).ennreal_toReal
  have hev : Measurable fun r : ℕ × (ℕ → C(ℝ, ℂ)) => r.2 r.1 :=
    measurable_from_prod_countable_right fun n => measurable_pi_apply n
  have hpath : Measurable fun q : ℝ≥0∞ × BData => wpath s0 s1 q.1 q.2 := by
    have hc : Continuous fun r : C(ℝ, ℂ) × ℝ × ℝ => r.1.comp (aff r.2.1 r.2.2) := by
      refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
      exact continuous_eval.comp (continuous_fst.fst.prodMk
        (continuous_fst.snd.fst.add (continuous_fst.snd.snd.mul continuous_snd)))
    exact hc.measurable.comp ((hev.comp (hn.prodMk measurable_snd.snd)).prodMk
      ((hlo.div hb).prodMk ((hhi.sub hlo).div hb)))
  have ht : ∀ s, Measurable fun q : ℝ≥0∞ × BData => wtime s0 s1 q.1 q.2.1 s := fun s =>
    ((measurable_const.sub ho).sub hlo).div (hhi.sub hlo)
  unfold bval
  refine Measurable.ite ?_ ?_ measurable_const
  · have h : Measurable fun q : ℝ≥0∞ × BData => (q.1, q.2.1) := measurable_fst.prodMk measurable_snd.fst
    exact (h (meas_inb sj)).inter (h (meas_inb sk))
  · exact i23_1_rec_meas.comp (hpath.prodMk ((ht si).prodMk ((ht sj).prodMk (ht sk))))

/-- A measurable coding of the sphere by numbers, with `∞` sent to `0`. -/
theorem exists_code : ∃ (enc : Sph → ℝ≥0∞) (dec : ℝ≥0∞ → Sph), Measurable enc ∧ Measurable dec ∧
    enc pole = 0 ∧ dec 0 = pole ∧ ∀ w, dec (enc w) = w := by
  classical
  obtain ⟨f, hf⟩ := exists_measurableEmbedding_real Sph
  obtain ⟨g, hg, hgf⟩ := hf.exists_measurable_extend measurable_id fun _ => ⟨pole⟩
  refine ⟨fun w => if w = pole then 0 else ENNReal.ofReal (Real.exp (f w)),
    fun x => if x = 0 then pole else g (Real.log x.toReal), ?_, ?_, ite_eq_left rfl, ite_eq_left rfl,
    fun w => ?_⟩
  · exact Measurable.ite (measurableSet_singleton _) measurable_const
      (Real.measurable_exp.comp hf.measurable).ennreal_ofReal
  · exact Measurable.ite (measurableSet_singleton _) measurable_const
      (hg.comp (Real.measurable_log.comp ENNReal.measurable_toReal))
  · by_cases h : w = pole
    · simp [h]
    · have h1 : ENNReal.ofReal (Real.exp (f w)) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
      simp only [h, ite_false, h1]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]
      exact congrFun hgf w

theorem measurable_elim {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {f : X → Y} (hf : Measurable f)
    (c : Y) : Measurable fun o : Option X => o.elim c f := by
  classical
  intro B hB
  have e : (fun o : Option X => o.elim c f) ⁻¹' B = (if c ∈ B then {none} else ∅) ∪ some '' (f ⁻¹' B) := by
    ext o
    cases o <;> split_ifs <;> simp [*]
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, hf hB, rfl⟩))
  split_ifs
  · exact MeasurableSpace.measurableSet_generateFrom (Or.inl rfl)
  · exact MeasurableSet.empty

def lab (k : ℕ) (r : RawChain BData) : ℝ := (r k).elim 0 Prod.fst
def obj (k : ℕ) (r : RawChain BData) : BData := (r k).elim (0, fun _ => 0) Prod.snd
def mas (k : ℕ) (r : RawChain BData) : ℝ≥0∞ := (r k).elim 0 fun y => y.2.1

/-- The area of the beads before the bead `n`. -/
def off (n : ℕ) (r : RawChain BData) : ℝ≥0∞ := ∑' k, if lab k r < lab n r then mas k r else 0

open Classical in
def term (enc : Sph → ℝ≥0∞) (s0 s1 si sj sk : ℝ) (r : RawChain BData) (n : ℕ) : ℝ≥0∞ :=
  if (r n).isSome = true ∧ inb (off n r) (obj n r).1 si then
    enc (bval s0 s1 si sj sk (off n r) (obj n r))
  else 0

theorem meas_term {enc : Sph → ℝ≥0∞} (henc : Measurable enc) (s0 s1 si sj sk : ℝ) (n : ℕ) :
    Measurable fun r => term enc s0 s1 si sj sk r n := by
  classical
  have hlab : ∀ k, Measurable (lab k) := fun k =>
    (measurable_elim (measurable_fst (α := ℝ) (β := BData)) 0).comp (measurable_pi_apply k)
  have hmas : ∀ k, Measurable (mas k) := fun k =>
    (measurable_elim (f := fun y : ℝ × BData => y.2.1) measurable_snd.fst 0).comp (measurable_pi_apply k)
  have hobj : Measurable (obj n) :=
    (measurable_elim (measurable_snd (α := ℝ) (β := BData)) _).comp (measurable_pi_apply n)
  have hoff : Measurable (off n) :=
    Measurable.ennreal_tsum fun k => Measurable.ite (measurableSet_lt (hlab k) (hlab n)) (hmas k) measurable_const
  have hsome : MeasurableSet {r : RawChain BData | (r n).isSome = true} := by
    have h : Measurable fun r : RawChain BData => (r n).elim false fun _ => true :=
      (measurable_elim (measurable_const (a := true)) false).comp (measurable_pi_apply n)
    have e : {r : RawChain BData | (r n).isSome = true} =
        (fun r : RawChain BData => (r n).elim false fun _ => true) ⁻¹' {true} := by
      ext r
      show (r n).isSome = true ↔ ((r n).elim false fun _ => true) = true
      cases r n <;> simp
    rw [e]
    exact h (measurableSet_singleton _)
  unfold term
  refine Measurable.ite (hsome.inter ?_) ?_ measurable_const
  · exact (hoff.prodMk hobj.fst) (meas_inb si)
  · exact henc.comp ((meas_bval s0 s1 si sj sk).comp (hoff.prodMk hobj))

theorem obj_get {r : RawChain BData} {n : ℕ} (h : (r n).isSome) : obj n r = ((r n).get h).2 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  simp [obj, hy]

theorem lab_get {r : RawChain BData} {n : ℕ} (h : (r n).isSome) : lab n r = ((r n).get h).1 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  simp [lab, hy]

theorem mas_get {r : RawChain BData} {n : ℕ} (h : (r n).isSome) : mas n r = (((r n).get h).2).1 := by
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h
  simp [mas, hy]

theorem iSup_term_same (enc : Sph → ℝ≥0∞) (s0 s1 si sj sk : ℝ) {r s : RawChain BData} (h : SameChain r s) :
    ⨆ n, term enc s0 s1 si sj sk r n = ⨆ n, term enc s0 s1 si sj sk s n := by
  classical
  obtain ⟨e, h1, h2⟩ := h
  have hsup : ∀ (t : RawChain BData) (x : ℝ),
      Function.support (fun k => if lab k t < x then mas k t else 0) ⊆ {k | (t k).isSome = true} := by
    intro t x k hk
    by_contra h
    apply hk
    have h' : t k = none := by simpa using h
    simp [mas, h']
  have hoff : ∀ n : {n // (r n).isSome}, off (e n) s = off n r := by
    intro n
    unfold off
    rw [← tsum_subtype_eq_of_support_subset (hsup s _), ← tsum_subtype_eq_of_support_subset (hsup r _)]
    refine (e.tsum_eq fun k : {n // (s n).isSome} => if lab k s < lab (e n) s then mas k s else 0).symm.trans
      (tsum_congr fun k => ?_)
    have hl : lab (e k) s < lab (e n) s ↔ lab k r < lab n r := by
      rw [lab_get (e k).2, lab_get (e n).2, lab_get k.2, lab_get n.2]
      exact (h2 k n).symm
    have hm : mas (e k) s = mas k r := by
      rw [mas_get (e k).2, mas_get k.2, h1 k]
    show (if lab (e k) s < lab (e n) s then mas (e k) s else 0) = if lab k r < lab n r then mas k r else 0
    simp only [hl, hm]
  have hres : ∀ t : RawChain BData, ⨆ n, term enc s0 s1 si sj sk t n =
      ⨆ n : {n // (t n).isSome}, term enc s0 s1 si sj sk t n := by
    intro t
    refine le_antisymm (iSup_le fun n => ?_) (iSup_le fun n => le_iSup (term enc s0 s1 si sj sk t) n.1)
    by_cases h : (t n).isSome
    · exact le_iSup (fun k : {n // (t n).isSome} => term enc s0 s1 si sj sk t k) ⟨n, h⟩
    · simp [term, h]
  have hterm : ∀ n : {n // (r n).isSome}, term enc s0 s1 si sj sk r n = term enc s0 s1 si sj sk s (e n) := by
    intro n
    have ho : obj (e n) s = obj n r := by rw [obj_get (e n).2, obj_get n.2, h1 n]
    unfold term
    simp only [hoff n, ho, n.2, (e n).2]
  rw [hres r, hres s]
  simp only [hterm]
  exact e.iSup_comp (g := fun k : {n // (s n).isSome} => term enc s0 s1 si sj sk s k)

open Classical in
def recOf {ι : Type} (q : ι → ℝ) (a b : ℝ) (e : Side) (c : ℝ) (enc : Sph → ℝ≥0∞) (dec : ℝ≥0∞ → Sph)
    (r : RawChain BData) : ι × ι × ι → OnePoint ℂ := fun t =>
  if q t.1 ∈ Ioo a b ∧ q t.2.1 ∈ Ioo a b ∧ q t.2.2 ∈ Ioo a b then
    dec (⨆ n, term enc (min (e.sign * (a - c)) (e.sign * (b - c))) (max (e.sign * (a - c)) (e.sign * (b - c)))
      (e.sign * (q t.1 - c)) (e.sign * (q t.2.1 - c)) (e.sign * (q t.2.2 - c)) r n)
  else OnePoint.infty

theorem meas_recOf {ι : Type} (q : ι → ℝ) (a b : ℝ) (e : Side) (c : ℝ) {enc : Sph → ℝ≥0∞} {dec : ℝ≥0∞ → Sph}
    (henc : Measurable enc) (hdec : Measurable dec) : Measurable (recOf q a b e c enc dec) := by
  classical
  refine Measurable.of_eval fun t => ?_
  unfold recOf
  split_ifs
  · exact hdec.comp (Measurable.iSup fun n => meas_term henc _ _ _ _ _ n)
  · exact measurable_const

theorem recOf_same {ι : Type} (q : ι → ℝ) (a b : ℝ) (e : Side) (c : ℝ) (enc : Sph → ℝ≥0∞) (dec : ℝ≥0∞ → Sph)
    {r s : RawChain BData} (h : SameChain r s) : recOf q a b e c enc dec r = recOf q a b e c enc dec s := by
  funext t
  unfold recOf
  rw [iSup_term_same enc _ _ _ _ _ h]

theorem same_map {X Y : Type} (f : X → Y) {r s : RawChain X} (h : SameChain r s) :
    SameChain (r.map f) (s.map f) := by
  obtain ⟨e, h1, h2⟩ := h
  have hs : ∀ (t : RawChain X) n, (t.map f n).isSome = (t n).isSome := fun t n => by
    show ((t n).map _).isSome = _
    exact Option.isSome_map ..
  have hg : ∀ (t : RawChain X) n (h : (t.map f n).isSome) (h' : (t n).isSome),
      (t.map f n).get h = (((t n).get h').1, f ((t n).get h').2) := fun t n h h' => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 h'
    simp [RawChain.map, hy]
  set er : {n // (r.map f n).isSome} ≃ {n // (r n).isSome} := Equiv.subtypeEquivRight fun n => by rw [hs]
  set es : {n // (s.map f n).isSome} ≃ {n // (s n).isSome} := Equiv.subtypeEquivRight fun n => by rw [hs]
  refine ⟨er.trans (e.trans es.symm), fun n => ?_, fun n m => ?_⟩
  · rw [hg r n n.2 (er n).2, hg s _ (er.trans (e.trans es.symm) n).2 (e (er n)).2]
    exact congrArg f (h1 (er n))
  · rw [hg r n n.2 (er n).2, hg r m m.2 (er m).2, hg s _ (er.trans (e.trans es.symm) n).2 (e (er n)).2,
      hg s _ (er.trans (e.trans es.symm) m).2 (e (er m)).2]
    exact h2 (er n) (er m)

/-! ### Charts and components -/

theorem comp_saturated {F A : Set ℂ} {V : Region} (hV : IsComp (onSphere (win F)) V) (hA : A ⊆ F) {z : ℂ}
    (hz : pt z ∈ V) : connectedComponentIn (interior A) z ⊆ pt ⁻¹' V := by
  obtain ⟨w, -, rfl⟩ := hV
  intro y hy
  have hzA : z ∈ interior A := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hy
    exact hy
  have h1 : pt '' connectedComponentIn (interior A) z ⊆ connectedComponentIn (onSphere (win F)) (pt z) :=
    (isPreconnected_connectedComponentIn.image _ OnePoint.continuous_coe.continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mem_connectedComponentIn hzA))
      (image_mono ((connectedComponentIn_subset _ _).trans (interior_mono hA)))
  show pt y ∈ connectedComponentIn (onSphere (win F)) w
  rw [connectedComponentIn_eq hz]
  exact h1 (mem_image_of_mem _ hy)

theorem chart_pt {f : SphereMap} {V : Region} (hf : Extended f half V) (hVp : pole ∉ V) {z : ℂ} (hz : 0 < z.im) :
    f (pt z) = pt (localCoord f z) := by
  have hV : f (pt z) ∈ V := hf.1.2.2.1.mapsTo (pt_mem_half.2 hz)
  have hne : f (pt z) ≠ pole := fun h => hVp (h ▸ hV)
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have e : localCoord f z = w := by
    show value (f (pt z)) = w
    rw [← hw]; rfl
  rw [e, ← hw]; rfl

theorem chart_image {f : SphereMap} {V : Region} (hf : Extended f half V) (hVp : pole ∉ V) {E : Set ℂ}
    (hE : E ⊆ points hWin) : pt ⁻¹' (f '' (pt '' E)) = localCoord f '' E := by
  ext w
  constructor
  · rintro ⟨_, ⟨z, hz, rfl⟩, e⟩
    exact ⟨z, hz, OnePoint.coe_injective ((chart_pt hf hVp (hE hz)).symm.trans e)⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pt z, mem_image_of_mem _ hz, chart_pt hf hVp (hE hz)⟩

theorem chart_conf {f : SphereMap} {V : Region} (hf : Extended f half V) (hVp : pole ∉ V) :
    Conf (localCoord f) hWin ⊤ := by
  have hH : ∀ z ∈ points hWin, pt z ∈ half := fun z hz => pt_mem_half.2 hz
  refine ⟨fun z hz => ?_, fun z hz w hw e => ?_, fun _ _ => mem_univ _⟩
  · have hne : f (pt z) ≠ pole := fun h => hVp (h ▸ hf.1.2.2.1.mapsTo (hH z hz))
    exact (hf.1.2.2.2.2 z (hH z hz) hne).differentiableWithinAt
  · have h : f (pt z) = f (pt w) := by
      rw [chart_pt hf hVp hz, chart_pt hf hVp hw, e]
    exact OnePoint.coe_injective (hf.1.2.2.1.injOn (hH z hz) (hH w hw) h)

theorem chart_half {f : SphereMap} {V : Region} (hf : Extended f half V) (hVp : pole ∉ V) :
    pt ⁻¹' V = localCoord f '' points hWin := by
  have e : pt '' points hWin = half := rfl
  rw [← chart_image hf hVp Subset.rfl, e, hf.1.2.2.1.image_eq]

theorem inb_iff {σ s : ℝ} (hσ : 0 ≤ σ) (hs : 0 ≤ s) (m : ℝ≥0∞) :
    inb (ENNReal.ofReal σ) m s ↔ σ ≤ s ∧ ENNReal.ofReal (s - σ) < m := by
  unfold inb
  rw [ENNReal.ofReal_le_ofReal_iff hs]
  refine and_congr_right fun h => ?_
  have e : ENNReal.ofReal s = ENNReal.ofReal σ + ENNReal.ofReal (s - σ) := by
    rw [← ENNReal.ofReal_add hσ (sub_nonneg.2 h), add_sub_cancel]
  rw [e]
  exact ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top

/-! ### The theorem, from the clock and the area rule -/

theorem read_core {Ω ι : Type} [MeasurableSpace Ω] (q : ι → ℝ) (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (a b c : ℝ) (e : Side) (he : e.select (b ≤ c) (c ≤ a)) (hab : a < b)
    (hm : Measurable (qArea γ : Fld hWin → Measure ℂ))
    (hclock : ∀ᵐ x ∂P, MeasureTime (planeArea γ (h x)) (quantumCurve γ (h x) (ξ x)) ∧
      (quantumCurve γ (h x) (ξ x)).proper ∧ Function.Surjective (quantumCurve γ (h x) (ξ x)).η)
    (harea : ∀ᵐ x ∂P, (∀ (V : Window) (ψ : ℂ → ℂ), Conf ψ V ⊤ → ∀ B ⊆ points V, MeasurableSet B →
      qArea γ (chg γ V ψ (h x)) B = qArea γ (h x) (ψ '' B)) ∧ qArea γ (h x) = planeArea γ (h x)) :
    ∃ g : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ), Measurable g ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
        g (beads γ r) = intervalRec q a b (quantumCurve γ (h x) (ξ x)).η := by
  classical
  obtain ⟨W, hW, hR⟩ := i23_1_bead γ hm
  replace hR : Reads γ W := hR
  obtain ⟨gD, hgD, hgDp⟩ := i23_1_descend γ (bdata γ W) (meas_bdata γ W hm hW)
  obtain ⟨enc, dec, henc, hdec, he0, hd0, hde⟩ := exists_code
  set s0 := min (e.sign * (a - c)) (e.sign * (b - c)) with hs0def
  set s1 := max (e.sign * (a - c)) (e.sign * (b - c)) with hs1def
  refine ⟨Quotient.lift (fun r => recOf q a b e c enc dec (RawChain.map gD r))
    (fun r s h => recOf_same q a b e c enc dec (same_map gD h)), ?_, ?_⟩
  · have hG : Measurable fun r => recOf q a b e c enc dec (RawChain.map gD r) :=
      (meas_recOf q a b e c henc hdec).comp (RawChain.measurable_map hgD)
    exact fun B hB => hG hB
  filter_upwards [hclock, harea] with x hx hax r hr
  obtain ⟨hμ, hp, hsurj⟩ := hx
  obtain ⟨hrule, hqa⟩ := hax
  set cx := quantumCurve γ (h x) (ξ x) with hcx
  set μ := planeArea γ (h x) with hμdef
  obtain ⟨V, hV1, hV2⟩ := hr
  -- the sides
  have hsg : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have hsides : (0 ≤ s0) ∧ (fun s => c + e.sign * s) '' Icc s0 s1 = Icc a b ∧
      (∀ t ∈ Ioo a b, e.sign * (t - c) ∈ Ioo s0 s1) ∧ cx.η '' Icc a b ⊆ halfImage cx c e := by
    cases e with
    | left =>
      have hbc : b ≤ c := he
      have hsign : Side.left.sign = -1 := rfl
      have e0 : s0 = c - b := by
        rw [hs0def, hsign, min_eq_right (by linarith)]; ring
      have e1 : s1 = c - a := by
        rw [hs1def, hsign, max_eq_left (by linarith)]; ring
      refine ⟨by linarith, ?_, fun t ht => ?_, ?_⟩
      · rw [hsign, e0, e1]
        refine Subset.antisymm ?_ fun t ht => ⟨c - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by ring⟩
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · rw [hsign, e0, e1]
        exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
      · show cx.η '' Icc a b ⊆ cx.η '' Iic c
        exact image_mono fun t ht => ht.2.trans hbc
    | right =>
      have hca : c ≤ a := he
      have hsign : Side.right.sign = 1 := rfl
      have e0 : s0 = a - c := by
        rw [hs0def, hsign, min_eq_left (by linarith)]; ring
      have e1 : s1 = b - c := by
        rw [hs1def, hsign, max_eq_right (by linarith)]; ring
      refine ⟨by linarith, ?_, fun t ht => ?_, ?_⟩
      · rw [hsign, e0, e1]
        refine Subset.antisymm ?_ fun t ht => ⟨t - c, ⟨by linarith [ht.1], by linarith [ht.2]⟩, by ring⟩
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      · rw [hsign, e0, e1]
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      · show cx.η '' Icc a b ⊆ cx.η '' Ici c
        exact image_mono fun t ht => hca.trans ht.1
  obtain ⟨hs0, himg, hsof, hsub⟩ := hsides
  set g : ℝ → ℂ := fun s => cx.η (c + e.sign * s) with hg
  have hgimg : g '' Icc s0 s1 = cx.η '' Icc a b := by
    rw [← himg, image_image]
  have hgs : ∀ t, g (e.sign * (t - c)) = cx.η t := fun t => by
    show cx.η (c + e.sign * (e.sign * (t - c))) = cx.η t
    rw [← mul_assoc, hsg, one_mul, add_sub_cancel]
  -- the charts
  have hcomp : ∀ n, (r n).isSome → IsComp (onSphere (win (halfImage cx c e))) (V n) := by
    intro n hn
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
    exact (hV1 n y.1 y.2 hy).1
  have hch : ∀ n, ∃ f : SphereMap, ∀ l p, r n = some (l, p) → ∃ y z, ChordChart f (V n) y z ∧
      p.1 = chg γ hWin (localCoord f) (h x) ∧ (p.2 0).start = pt 0 ∧ (p.2 0).finish = pole ∧
      (p.2 0).trace = closure half ∧ (p.2 0).map f = (outward cx c e).inBlock (V n) := by
    intro n
    rcases hrn : r n with _ | ⟨l, p⟩
    · exact ⟨fun _ => pole, fun _ _ h => by cases h⟩
    · obtain ⟨-, -, f, y, z, h1⟩ := hV1 n l p hrn
      exact ⟨f, fun l' p' h' => by cases h'; exact ⟨y, z, h1⟩⟩
  choose f hf using hch
  have hhalf := fun n l p hn => i23_1_half cx μ hμ hp hsurj c e r V hcomp (fun n l p hn => (hV1 n l p hn).2.1)
    hV2 f (fun n l p hn => by
      obtain ⟨y, z, h1, -, h3, h4, h5, h6⟩ := hf n l p hn
      exact ⟨y, z, h1, h3, h4, h5, h6⟩) n l p hn
  -- what is known of one bead
  have hbead : ∀ n l p, r n = some (l, p) → Extended (f n) half (V n) ∧ pole ∉ V n ∧ Good γ p ∧
      mass γ p = μ (pt ⁻¹' V n) ∧ clk γ p = i23_fill μ (f n) (p.2 0) ∧
      gD (DBead.mk γ p) = bdata γ W p := by
    intro n l p hn
    obtain ⟨y, z, h1, h2, h3, h4, h5, -⟩ := hf n l p hn
    have hfx : Extended (f n) half (V n) := h1.1
    have hVp : pole ∉ V n := by
      intro hmem
      have hc' := hcomp n (by rw [hn]; rfl)
      obtain ⟨w, -, ew⟩ := hc'
      rw [ew] at hmem
      obtain ⟨u, -, hu⟩ := connectedComponentIn_subset _ _ hmem
      exact OnePoint.coe_ne_infty u hu
    have hconf := chart_conf hfx hVp
    have harea1 : ∀ B ⊆ points hWin, MeasurableSet B → qArea γ p.1 B = μ (localCoord (f n) '' B) := by
      intro B hB hBm
      rw [h2, hrule hWin _ hconf B hB hBm, hqa]
    have hmass : mass γ p = μ (pt ⁻¹' V n) := by
      rw [chart_half hfx hVp]
      unfold mass
      rw [pt_preimage_half]
      exact harea1 _ Subset.rfl (by rw [← pt_preimage_half]; exact meas_half)
    have hclk : clk γ p = i23_fill μ (f n) (p.2 0) := by
      funext u
      set E := pt ⁻¹' (half ∩ (p.2 0).run '' Icc 0 u) with hE
      have hEH : E ⊆ points hWin := fun w hw => pt_mem_half.1 hw.1
      have hEm : MeasurableSet E := by
        have hsm : MeasurableSet (half ∩ (p.2 0).run '' Icc 0 u) :=
          IGBlueprint.Lib.N1_1.isOpen_half.measurableSet.inter
            (isCompact_Icc.image (IGBlueprint.Lib.N17_2Window.continuous_run _)).isClosed.measurableSet
        exact OnePoint.continuous_coe.measurable hsm
      have hptE : pt '' E = half ∩ (p.2 0).run '' Icc 0 u := by
        refine image_preimage_eq_of_subset (inter_subset_left.trans ?_)
        rintro _ ⟨w, -, rfl⟩
        exact mem_range_self w
      unfold clk i23_fill
      have hEE : pt ⁻¹' (pt '' E) = E := preimage_image_eq _ OnePoint.coe_injective
      rw [image_id, ← hptE, hEE, chart_image hfx hVp hEH]
      exact harea1 E hEH hEm
    have hH := hhalf n l p hn
    simp only at hH
    have hgood : Good γ p := by
      refine ⟨?_, ?_, ?_, h3, h4, h5⟩
      · rw [hclk]; exact hH.2.2.1
      · rw [hclk]; exact hH.2.2.2.2.1
      · rw [hclk]; exact hH.2.2.2.2.2.1
    refine ⟨hfx, hVp, hgood, hmass, hclk, hgDp p fun t ht => ?_⟩
    refine bdata_mulDec hR hgood ht fun B hB hBm => ?_
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
    have hmul := conf_mul_half ht
    have e1 : (mulDec γ (t : ℂ) p).1 = chg γ hWin (localCoord (f n) ∘ mulChart (t : ℂ)) (h x) := by
      show chg γ hWin (mulChart (t : ℂ)) p.1 = _
      rw [h2, chg_comp γ hconf hmul]
    have htB : mulChart (t : ℂ) '' B ⊆ points hWin := by
      rintro _ ⟨w, hw, rfl⟩
      exact hmul.maps (hB hw)
    have htBm : MeasurableSet (mulChart (t : ℂ) '' B) := by
      have e2 : mulChart (t : ℂ) '' B = mulChart (t : ℂ)⁻¹ ⁻¹' B := by
        ext w
        constructor
        · rintro ⟨v, hv, rfl⟩
          show (t : ℂ)⁻¹ * ((t : ℂ) * v) ∈ B
          rwa [inv_mul_cancel_left₀ htC]
        · intro hw
          exact ⟨_, hw, mul_inv_cancel_left₀ htC w⟩
      rw [e2]
      exact (measurable_const_mul ((t : ℂ)⁻¹)) hBm
    rw [e1, hrule hWin _ (hconf.comp hmul) B hB hBm, harea1 _ htB htBm, image_comp, hqa]
  -- the record
  show recOf q a b e c enc dec (RawChain.map gD (RawChain.map (DBead.mk γ) r)) = intervalRec q a b cx.η
  set R := RawChain.map gD (RawChain.map (DBead.mk γ) r) with hRdef
  have hRsome : ∀ n l p, r n = some (l, p) → R n = some (l, bdata γ W p) := by
    intro n l p hn
    have h6 := (hbead n l p hn).2.2.2.2.2
    simp [hRdef, RawChain.map, hn, h6]
  have hRnone : ∀ n, r n = none → R n = none := by
    intro n hn
    simp [hRdef, RawChain.map, hn]
  funext t
  unfold recOf intervalRec
  rw [← hs0def, ← hs1def]
  by_cases hc : q t.1 ∈ Ioo a b ∧ q t.2.1 ∈ Ioo a b ∧ q t.2.2 ∈ Ioo a b
  swap
  · rw [ite_eq_right hc, ite_eq_right hc]
  rw [ite_eq_left hc, ite_eq_left hc, ← hgimg, ← hgs (q t.1), ← hgs (q t.2.1), ← hgs (q t.2.2)]
  set si := e.sign * (q t.1 - c) with hsi
  set sj := e.sign * (q t.2.1 - c) with hsj
  set sk := e.sign * (q t.2.2 - c) with hsk
  have hi' : si ∈ Ioo s0 s1 := hsof _ hc.1
  have hj' : sj ∈ Ioo s0 s1 := hsof _ hc.2.1
  have hk' : sk ∈ Ioo s0 s1 := hsof _ hc.2.2
  set truth := recValue (connectedComponentIn (interior (g '' Icc s0 s1)) (g si)) (g si) (g sj) (g sk) with htruth
  have htn : ∀ n, r n = none → term enc s0 s1 si sj sk R n = 0 := by
    intro n hn
    simp [term, hRnone n hn]
  have hts : ∀ n l p, r n = some (l, p) →
      term enc s0 s1 si sj sk R n = if pt (g si) ∈ V n then enc truth else 0 := by
    intro n l p hn
    obtain ⟨hfx, hVp, hgood, hmass, hclk, -⟩ := hbead n l p hn
    obtain ⟨y, z, -, -, -, -, htr, -⟩ := hf n l p hn
    have hH := hhalf n l p hn
    simp only at hH
    set σ := sInf {s : ℝ | 0 ≤ s ∧ pt (cx.η (c + e.sign * s)) ∈ V n} with hσdef
    have hσ : 0 ≤ σ := Real.sInf_nonneg fun s hs => hs.1
    obtain ⟨htimes, hsum, hτ0, hτ1, hτc, -, hpar⟩ := hH
    rw [← hmass] at htimes hτ1
    rw [← hclk] at hτ0 hτ1 hτc hpar
    have hRn := hRsome n l p hn
    have hoff : off n R = ENNReal.ofReal σ := by
      rw [hsum]
      unfold off
      refine tsum_congr fun k => ?_
      have hlabn : lab n R = l := by simp [lab, hRn]
      rcases hrk : r k with _ | ⟨lk, pk⟩
      · simp [mas, hRnone k hrk]
      · have hRk := hRsome k lk pk hrk
        have hlabk : lab k R = lk := by simp [lab, hRk]
        have hmk : mas k R = μ (pt ⁻¹' V k) := by
          rw [← (hbead k lk pk hrk).2.2.2.1]
          simp [mas, hRk, bdata]
        rw [hlabn, hlabk, hmk]
    have hobj : obj n R = bdata γ W p := by simp [obj, hRn]
    have hsome : (R n).isSome = true := by rw [hRn]; rfl
    have hsi0 : 0 ≤ si := hs0.trans hi'.1.le
    unfold term
    rw [hoff, hobj]
    have hfst : (bdata γ W p).1 = mass γ p := rfl
    rw [hfst]
    by_cases hin : inb (ENNReal.ofReal σ) (mass γ p) si
    swap
    · rw [ite_eq_right fun h => hin h.2, ite_eq_right]
      intro hV
      obtain ⟨h1, h2⟩ := htimes si hsi0 hV
      exact hin ((inb_iff hσ hsi0 _).2 ⟨h1.le, h2⟩)
    rw [ite_eq_left ⟨hsome, hin⟩]
    obtain ⟨hci1, hci2⟩ := (inb_iff hσ hsi0 _).1 hin
    have hj0 : 0 ≤ sj := hs0.trans hj'.1.le
    have hk0 : 0 ≤ sk := hs0.trans hk'.1.le
    set m := mass γ p with hmdef
    set α := max (s0 - σ) 0 with hα
    set β := (min (ENNReal.ofReal (s1 - σ)) m).toReal with hβ
    have hoσ : (ENNReal.ofReal σ).toReal = σ := ENNReal.toReal_ofReal hσ
    have hfin : min (ENNReal.ofReal (s1 - σ)) m ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (min_le_left _ _)
    have hβm : ENNReal.ofReal β = min (ENNReal.ofReal (s1 - σ)) m := by rw [hβ, ENNReal.ofReal_toReal hfin]
    have hα0 : 0 ≤ α := le_max_right _ _
    have hβ0 : 0 ≤ β := ENNReal.toReal_nonneg
    have hsiβ : si - σ ≤ β := by
      rw [← ENNReal.ofReal_le_ofReal_iff hβ0, hβm]
      exact le_min (ENNReal.ofReal_le_ofReal (by linarith [hi'.2])) hci2.le
    have hαβ : α ≤ β := le_trans (max_le (by linarith [hi'.1]) (by linarith)) hsiβ
    have hβpos : 0 < β := by
      rw [← ENNReal.ofReal_pos, hβm, lt_min_iff]
      exact ⟨ENNReal.ofReal_pos.2 (by linarith [hi'.2]), lt_of_le_of_lt (zero_le) hci2⟩
    set N := ⌈β⌉₊ with hN
    set B := (min (N : ℝ≥0∞) m).toReal with hB
    have hBfin : min (N : ℝ≥0∞) m ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top N) (min_le_left _ _)
    have hβB : β ≤ B := by
      refine ENNReal.toReal_mono hBfin (le_min ?_ (min_le_right _ _))
      rw [← hβm, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (Nat.le_ceil β)
    have hBpos : 0 < B := hβpos.trans_le hβB
    have hBm : ENNReal.ofReal B ≤ m := by rw [hB, ENNReal.ofReal_toReal hBfin]; exact min_le_right _ _
    have hlo : lo s0 (ENNReal.ofReal σ) = α := by rw [lo, hoσ]
    have hhi : hi s1 (ENNReal.ofReal σ) m = β := by rw [hi, hoσ]
    set Γ := wpath s0 s1 (ENNReal.ofReal σ) (bdata γ W p) with hΓ
    have hΓs : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, clk γ p u = ENNReal.ofReal (α + (β - α) * s) →
        Γ s = dil (Real.exp (turnBy γ W p)) (i23_cay ((p.2 0).run u)) := by
      intro s hs u hu hτu
      have h1 : 0 ≤ α + (β - α) * s := add_nonneg hα0 (mul_nonneg (sub_nonneg.2 hαβ) hs.1)
      have h2 : α + (β - α) * s ≤ β := by
        have := mul_le_of_le_one_right (sub_nonneg.2 hαβ) hs.2
        linarith
      set w := α / B + (β - α) / B * s with hw
      have hwB : 0 + (B - 0) * w = α + (β - α) * s := by
        rw [hw]; field_simp; ring
      have hwI : w ∈ Icc (0 : ℝ) 1 := by
        have e3 : w = (α + (β - α) * s) / B := by rw [hw]; ring
        rw [e3]
        exact ⟨div_nonneg h1 hBpos.le, (div_le_one hBpos).2 (h2.trans hβB)⟩
      have e4 : Γ s = turn (turnBy γ W p) (W (p, 0, B) (clampC w)) := by
        rw [hΓ]
        unfold wpath
        show bpath γ W ⌈hi s1 (ENNReal.ofReal σ) m⌉₊ p (lo s0 (ENNReal.ofReal σ) /
            (min (⌈hi s1 (ENNReal.ofReal σ) m⌉₊ : ℝ≥0∞) m).toReal +
          (hi s1 (ENNReal.ofReal σ) m - lo s0 (ENNReal.ofReal σ)) /
            (min (⌈hi s1 (ENNReal.ofReal σ) m⌉₊ : ℝ≥0∞) m).toReal * s) = _
        rw [hlo, hhi]
        rfl
      have e5 := hR.val hgood le_rfl hBpos.le hBm (s := w) (u := u) hwI hu (by rw [hwB]; exact hτu)
      have hcl : (p.2 0).run u ∈ closure half := htr ▸ mem_image_of_mem _ hu
      rw [e4, clampC_of_mem hwI, e5, turn_apply (norm_cay_mem hcl).1]
    have hbv := bead_value hfx hVp (b := p.2 0) htr (g := g) (σ := σ) (s0 := s0) (s1 := s1)
      (lam := Real.exp (turnBy γ W p)) (α := α) (β := β) (m := m) (τ := clk γ p) (Real.exp_pos _) hσ hs0
      hτ0 hτ1 hτc hpar htimes Γ hα hβ hΓs
      (fun w hw => comp_saturated (hcomp n (by rw [hn]; rfl)) (hgimg ▸ hsub) hw)
      (si := si) (sj := sj) (sk := sk) hi' hj' hk' hci1 hci2
    have hval : bval s0 s1 si sj sk (ENNReal.ofReal σ) (bdata γ W p) =
        if pt (g si) ∈ V n then truth else OnePoint.infty := by
      rw [htruth, ← hbv]
      unfold bval wtime
      rw [hfst, hlo, hhi, hoσ, ← hΓ]
      refine if_congr ?_ rfl rfl
      exact and_congr (inb_iff hσ hj0 _) (inb_iff hσ hk0 _)
    rw [hval]
    split_ifs
    · rfl
    · exact he0
  -- the supremum
  have hz : truth ≠ OnePoint.infty → ∃ n l p, r n = some (l, p) ∧ pt (g si) ∈ V n := by
    intro hne
    have h1 : g si ∈ interior (g '' Icc s0 s1) := by
      by_contra h
      exact hne (recValue_notMem fun h' => h (mem_of_mem_cc h'))
    have h2 : pt (g si) ∈ onSphere (win (halfImage cx c e)) :=
      mem_image_of_mem _ (show g si ∈ interior (halfImage cx c e) from interior_mono (hgimg ▸ hsub) h1)
    obtain ⟨n, ⟨hn, hVn⟩, -⟩ := hV2 _ ⟨pt (g si), h2, rfl⟩
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
    exact ⟨n, y.1, y.2, hy, hVn.symm ▸ mem_connectedComponentIn h2⟩
  have hle : ∀ n, term enc s0 s1 si sj sk R n ≤ enc truth := by
    intro n
    rcases hrn : r n with _ | ⟨l, p⟩
    · rw [htn n hrn]; exact zero_le
    · rw [hts n l p hrn]
      split_ifs
      · exact le_rfl
      · exact zero_le
  have hsup : ⨆ n, term enc s0 s1 si sj sk R n = enc truth := by
    refine le_antisymm (iSup_le hle) ?_
    by_cases hne : truth = OnePoint.infty
    · have : enc truth = 0 := by rw [hne]; exact he0
      rw [this]; exact zero_le
    · obtain ⟨n, l, p, hn, hV⟩ := hz hne
      refine le_iSup_of_le n ?_
      rw [hts n l p hn, ite_eq_left hV]
  rw [hsup, hde]

end MoT.Pf.S23_I1d

open MoT.Pf.S23_I1d

theorem i23_1_read {Ω ι : Type} [MeasurableSpace Ω] [Countable ι] (q : ι → ℝ) (γ : ℝ)
    (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ) (a b c : ℝ) (e : Side) (hab : a < b) (he : e.select (b ≤ c) (c ≤ a))
    (hm : Measurable (qArea γ : Fld hWin → Measure ℂ)) :
    ∃ g : Chain (DBead γ 1) → (ι × ι × ι → OnePoint ℂ), Measurable g ∧
      ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (quantumCurve γ (h x) (ξ x)) c e r →
        g (beads γ r) = intervalRec q a b (quantumCurve γ (h x) (ξ x)).η := by
  refine read_core q γ P h ξ a b c e he hab hm ?_ ?_
  · filter_upwards [MoT.Pf.S17_N17_3.quantum_clock γ hγ P h ξ hC] with x hx
    exact ⟨hx.1, hx.2.1, hx.2.2.1⟩
  · have h1 := i23_1_area γ hγ
    rw [← hC.field.2] at h1
    exact ae_of_ae_map hC.field.1 h1
