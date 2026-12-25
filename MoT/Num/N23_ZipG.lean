import MoT.Num.N23_ZipS
import MoT.S29N0A
import MoT.S11C3J
import MoT.S11C3G
import MoT.S11C1C
import MoT.S11S2A
import QuantumZipper.Proofs.Thm18.G1ZA1a2Base
import QuantumZipper.Proofs.Zipper.E1Glue

/-!
# `n23_zip`: the point of capacity time `T` on the two pieces of the chord

The driving function of almost every chord is good (simple trace which generates the hulls), and on the
bank of each piece which runs along the chord there is a point at the image of the point of time `T`; the
length up to it is the length of one side of the unzipped field.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint InteractingSLE
open MoT.Anc MoT.Sk11 MoT.Zip
open QuantumZipper (IsSimpleChord fwdHull fwdMapInv trace drive sideImages)
open QuantumZipper.Thm18Asm (G1zDrvGood)
open scoped NNReal ENNReal Real

namespace MoT.N23.Zip

variable {γ : ℝ} {V : Curve → ℝ≥0 → ℝ} {Φ : (ℝ≥0 → ℝ) → Curve}

theorem ae_chord (hγ : γ ∈ Ioo 0 2) (hC : CurveSide γ V Φ) :
    ∀ᵐ c ∂adjLaw (γ ^ 2) 0 0, Drives (capOf c) c ∧ (capOf c).W = V c ∧
      G1zDrvGood (fun r : ℝ => V c r.toNNReal) ∧ MoT.S11C3.Par (trace fun r : ℝ => V c r.toNNReal) c ∧
      ∀ t : ℝ≥0, (capOf c).η t = trace (fun r : ℝ => V c r.toNNReal) t := by
  have := prob_chord hγ
  have hRS := QuantumZipper.RS.rohdeSchrammSimple (γ ^ 2) (pow_pos hγ.1 2) (by nlinarith [hγ.1, hγ.2])
    (adjLaw (γ ^ 2) 0 0) (fun t c => V c t / γ) hC.brown
  filter_upwards [hRS, hC.drives] with c h1 h2
  obtain ⟨hs, hh⟩ := h1
  obtain ⟨hd, hW⟩ := h2
  set W : ℝ → ℝ := fun r => V c r.toNNReal with hWdef
  have hdrive : drive (γ ^ 2) (fun t c => V c t / γ) c = W := by
    funext r
    have hγ0 : γ ≠ 0 := hγ.1.ne'
    simp only [drive, Real.sqrt_sq hγ.1.le, hWdef]
    field_simp
  have htr : QuantumZipper.sleTrace (γ ^ 2) (fun t c => V c t / γ) c = trace W := by
    unfold QuantumZipper.sleTrace
    rw [hdrive]
  rw [htr] at hs hh
  rw [hdrive] at hh
  have hdrv : MoT.S29N0.drv (capOf c) = W := by
    funext r
    show (capOf c).W r.toNNReal = V c r.toNNReal
    rw [hW]
  have hWc : Continuous W := hdrv ▸ MoT.S29N0.drv_cont hd
  have hW0 : W 0 = 0 := hdrv ▸ MoT.S29N0.drv_zero hd
  have hL := MoT.S29N0.trc hd
  rw [hdrv] at hL
  have heta : ∀ t : ℝ≥0, (capOf c).η t = trace W t := by
    intro t
    have h3 := (hL.tendsto_fwdMapInv_tip hWc hW0 t.coe_nonneg).comp InteractingSLE.tendsto_ofReal_mul_I_nhdsWithin_H
    rw [Real.toNNReal_coe] at h3
    unfold trace
    exact (Tendsto.limUnder_eq h3).symm
  have hgood : G1zDrvGood W := by
    refine ⟨hWc, hW0, fun r => ?_, hs, hh⟩
    simp only [hWdef]
    congr 1
    rcases le_total 0 r with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, Real.toNNReal_of_nonpos h, Real.toNNReal_zero]
  refine ⟨hd, hW, hgood, ?_, heta⟩
  have hline : ∀ r : ℝ, 0 ≤ r → etaLine (capOf c) r = trace W r := fun r hr => by
    unfold etaLine
    rw [heta, Real.coe_toNNReal r hr]
  have hpath : Curve.ofFun (capOf c).fromTime = c := hd.path
  have hsimple : IsSimpleChord (etaLine (capOf c)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hline 0 le_rfl]; exact hs.1
    · exact hs.2.1.congr fun r hr => hline r hr
    · exact hs.2.2.1.congr fun r hr => (hline r hr).symm
    · intro r hr
      rw [hline r hr.le]; exact hs.2.2.2.1 r hr
    · refine hs.2.2.2.2.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
      rw [hline r hr]
  have hpar : MoT.S11C3.Par (etaLine (capOf c)) c := by
    have h4 := MoT.S11C3.par_ofFun hsimple (g := (capOf c).fromTime) (fun u h0 h1 => ?_) ?_
    · rwa [hpath] at h4
    · unfold Stage.fromTime
      rw [if_pos h1]
      rfl
    · unfold Stage.fromTime Stage.endPoint
      rw [if_neg (lt_irrefl _), if_pos hd.life]
  obtain ⟨θ, h5, h6, h7, h8⟩ := hpar
  exact ⟨θ, h5, h6, fun t ht => (h7 t ht).trans (by rw [hline t ht]), h8⟩

/-- The image of the unit interval under a negative factor. -/
theorem image_neg_Ioo {x : ℝ} (hx : x < 0) : (fun l => x * l) '' Ioo (0 : ℝ) 1 = Ioo x 0 := by
  ext y
  constructor
  · rintro ⟨l, hl, rfl⟩
    have h1 : x * l < 0 := mul_neg_of_neg_of_pos hx hl.1
    have h2 : x * (1 - l) < 0 := mul_neg_of_neg_of_pos hx (sub_pos.2 hl.2)
    refine ⟨?_, h1⟩
    show x < x * l
    linarith
  · intro hy
    exact ⟨y / x, ⟨div_pos_of_neg_of_neg hy.2 hx, (div_lt_one_of_neg hx).2 hy.1⟩, mul_div_cancel₀ y hx.ne⟩

/-- **The point of time `T` on a piece.** On the bank of `q e` which runs along the chord there is a point at
the image of the point of time `T`, and the length up to it is the length of the side `e` of the field
unzipped up to time `T`, read in any dilate. -/
theorem piece_cut (hγ : γ ∈ Ioo 0 2) {c : Curve} {W : ℝ → ℝ} (hG : G1zDrvGood W) (hpar : MoT.S11C3.Par (trace W) c)
    {q : Side → Piece} (hq : PiecesOf c q) {h : HField} (hM : PieceMatch γ h q) (e : Side) {T : ℝ} (hT : 0 < T) :
    ∃ r : ℝ, 0 < r ∧ c.run ((q e).u e.opp r) = pt (trace W T) ∧
      ∀ (H : HField) (k : ℝ), 0 < k → EdgeRule γ hWin {0}ᶜ H →
        H = chg γ hWin (mulChart (k : ℂ)) (chg γ hWin (fwdMapInv W T) h) →
        bankLen γ (pieceField γ h (q e)) e.opp (Ioc 0 r) =
          qLen γ H (e.select (Ioo ((sideImages W T).1 / k) 0) (Ioo 0 ((sideImages W T).2 / k))) := by
  have hGc := hG.1
  have hG0 := hG.2.1
  have hη : IsSimpleChord (trace W) := hG.2.2.2.1
  have hK : fwdHull W T = trace W '' Ioc 0 T := hG.2.2.2.2 T hT.le
  set η := trace W with hηdef
  have hη0 : η 0 = 0 := hη.1
  have hsgn : e.sign * e.sign = 1 := by cases e <;> simp [Side.sign]
  have hopp : e.opp.sign = -e.sign := by cases e <;> simp [Side.sign, Side.opp]
  -- the chart of the piece
  have hw := MoT.S11C3.whole hη hpar (hq e)
  obtain ⟨rr, -, ri, hr⟩ := hw.ray
  set p := rr 1 with hpdef
  have hp : 0 < p := ri.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
  set F : ℂ → ℂ := fun z => localCoord (q e).F (((1 : ℝ) : ℂ) * z) with hFdef
  have hFz : ∀ z, F z = localCoord (q e).F z := fun z => by simp [hFdef]
  have hF : MoT.S11J.Chart (MoT.S11J.sideComp η e) e.sign (e.sign * p) F := hw.chart hη hpar one_pos (hr 1 one_pos)
  -- the boundary values of the inverse map at time `T`
  obtain ⟨hsc, hdiff, hbij, hinf, Fb, a, b, hazm, ha, hb, hlim, ⟨τ1, -, m1, h1a, h10, hF1⟩, ⟨τ2, -, m2, h20, h2b, hF2⟩,
    ⟨g1, -, g1i, hg1⟩, g2, -, g2i, hg2⟩ := MoT.S11S2.slit_boundary hGc hG0 hη hT hK
  obtain ⟨x₀, μ, d, hd, hx₀, hμ, σ, σm, σ0, σ1, hσ, hray, hunit, hend⟩ : ∃ x₀ μ d : ℝ, 0 < d ∧ x₀ = e.sign * d ∧
      0 < μ ∧ ∃ σ : ℝ → ℝ, StrictMonoOn σ (Icc 0 1) ∧ σ 0 = 0 ∧ σ 1 = T ∧ (∀ l ∈ Icc (0 : ℝ) 1, Fb (x₀ * (1 - l)) = η (σ l)) ∧
      (∀ z : ℝ, 0 < e.sign * z → ∃ y : ℝ, 0 < e.sign * y ∧ Fb (x₀ + μ * z) = (y : ℂ)) ∧
      Fb (x₀ + μ * e.sign) = ((e.sign * p : ℝ) : ℂ) ∧ x₀ = e.select a b := by
    cases e with
    | left =>
      have hs : Side.sign .left = -1 := rfl
      obtain ⟨x1, hx1, e1⟩ := g1i.symm.subset (show -p ∈ Iio (0 : ℝ) by simpa using hp)
      have hmem : ∀ l ∈ Icc (0 : ℝ) 1, a * (1 - l) ∈ Icc a 0 := fun l hl =>
        ⟨by nlinarith [hl.1, hl.2], mul_nonpos_of_nonpos_of_nonneg ha.le (by linarith [hl.2])⟩
      refine ⟨a, a - x1, -a, by linarith, by rw [hs]; ring, sub_pos.2 hx1, fun l => τ1 (a * (1 - l)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl l' hl' h
        exact m1 (hmem l hl) (hmem l' hl') (by nlinarith)
      · simp only [sub_zero, mul_one, h1a]
      · simp only [sub_self, mul_zero, h10]
      · exact fun l hl => hF1 _ (hmem l hl)
      · intro z hz
        rw [hs] at hz ⊢
        have h0 : (a - x1) * z < 0 := mul_neg_of_pos_of_neg (sub_pos.2 (mem_Iio.1 hx1)) (by linarith)
        have h1 : a + (a - x1) * z < a := by linarith
        refine ⟨g1 (a + (a - x1) * z), ?_, hg1 _ h1⟩
        have : g1 (a + (a - x1) * z) ∈ Iio (0 : ℝ) := g1i.subset (mem_image_of_mem _ h1)
        have := mem_Iio.1 this
        linarith
      · rw [hs, show a + (a - x1) * (-1) = x1 by ring, hg1 _ hx1, e1, neg_one_mul]
      · rfl
    | right =>
      have hs : Side.sign .right = 1 := rfl
      obtain ⟨x1, hx1, e1⟩ := g2i.symm.subset (show p ∈ Ioi (0 : ℝ) from hp)
      have hmem : ∀ l ∈ Icc (0 : ℝ) 1, b * (1 - l) ∈ Icc 0 b := fun l hl =>
        ⟨mul_nonneg hb.le (by linarith [hl.2]), by nlinarith [hl.1, hl.2]⟩
      refine ⟨b, x1 - b, b, hb, by rw [hs, one_mul], sub_pos.2 hx1, fun l => τ2 (b * (1 - l)), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro l hl l' hl' h
        exact m2 (hmem l' hl') (hmem l hl) (by nlinarith)
      · simp only [sub_zero, mul_one, h2b]
      · simp only [sub_self, mul_zero, h20]
      · exact fun l hl => hF2 _ (hmem l hl)
      · intro z hz
        rw [hs] at hz ⊢
        have h0 : 0 < (x1 - b) * z := mul_pos (sub_pos.2 (mem_Ioi.1 hx1)) (by linarith)
        have h1 : b < b + (x1 - b) * z := by linarith
        refine ⟨g2 (b + (x1 - b) * z), ?_, hg2 _ h1⟩
        have : g2 (b + (x1 - b) * z) ∈ Ioi (0 : ℝ) := g2i.subset (mem_image_of_mem _ h1)
        have := mem_Ioi.1 this
        linarith
      · rw [hs, mul_one, one_mul, show b + (x1 - b) = x1 by ring, hg2 _ hx1, e1]
      · rfl
  have hx0 : x₀ ≠ 0 := by
    rw [hx₀]
    refine mul_ne_zero (fun h => ?_) hd.ne'
    rw [h, mul_zero] at hsgn
    exact zero_ne_one hsgn
  -- the slit chart at time `T`
  set aff : ℂ → ℂ := fun z => (x₀ : ℂ) + (μ : ℂ) * z with haffdef
  set Ft : ℂ → ℂ := fun z => fwdMapInv W T (aff z) with hFtdef
  have haffm : MapsTo aff QuantumZipper.H QuantumZipper.H := fun z hz => by
    have hz' : 0 < z.im := hz
    show 0 < (aff z).im
    simpa [haffdef] using mul_pos hμ hz'
  have haff : ∀ w : ℝ, Tendsto aff (𝓝[QuantumZipper.H] (w : ℂ)) (𝓝[QuantumZipper.H] ((x₀ + μ * w : ℝ) : ℂ)) := fun w => by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto aff (𝓝 (w : ℂ)) (𝓝 (aff w)) := by
        rw [haffdef]; exact (continuous_const.add (continuous_const.mul continuous_id)).tendsto _
      rw [show ((x₀ + μ * w : ℝ) : ℂ) = aff w by simp [haffdef]]
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz using haffm hz
  have hFtlim : ∀ w : ℝ, Tendsto Ft (𝓝[QuantumZipper.H] (w : ℂ)) (𝓝 (Fb (x₀ + μ * w))) := fun w =>
    (hlim (x₀ + μ * w)).comp (haff w)
  have hFt : MoT.S11J.SlitChart η T e p Ft :=
    { diff := hdiff.comp (by rw [haffdef]; fun_prop) haffm
      bij := by
        refine hbij.comp ⟨haffm, fun z _ z' _ h => ?_, fun w hw' => ?_⟩
        · exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hμ.ne') (add_left_cancel h)
        · refine ⟨(w - x₀) / μ, ?_, ?_⟩
          · have hw'' : 0 < w.im := hw'
            show 0 < ((w - x₀) / μ).im
            rw [Complex.div_ofReal_im]
            simpa using div_pos hw'' hμ
          · have : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ.ne'
            simp only [haffdef]
            field_simp
            ring
      zero := by
        have h1 := hFtlim 0
        have h2 : Fb (x₀ + μ * 0) = 0 := by
          have h3 := hσ 0 ⟨le_rfl, zero_le_one⟩
          rw [sub_zero, mul_one, σ0, hη0] at h3
          rwa [mul_zero, add_zero]
        rwa [h2, Complex.ofReal_zero] at h1
      infty := by
        refine hinf.comp (tendsto_inf.2 ⟨?_, tendsto_principal.2 ?_⟩)
        · rw [← tendsto_norm_atTop_iff_cobounded]
          have h1 : Tendsto (fun z : ℂ => μ * ‖z‖ - ‖(x₀ : ℂ)‖) (Bornology.cobounded ℂ) atTop :=
            tendsto_atTop_add_const_right _ _ (tendsto_norm_cobounded_atTop.const_mul_atTop hμ)
          refine tendsto_atTop_mono (fun z => ?_) (h1.mono_left inf_le_left)
          have h2 := norm_sub_norm_le ((μ : ℂ) * z) (-(x₀ : ℂ))
          rw [norm_neg, sub_neg_eq_add, norm_mul, Complex.norm_of_nonneg hμ.le, add_comm ((μ : ℂ) * z)] at h2
          exact h2
        · filter_upwards [mem_inf_of_right (mem_principal_self QuantumZipper.H)] with z hz using haffm hz
      unit := by
        have h1 := hFtlim e.sign
        rwa [hunit] at h1
      ray := fun x hx => by
        obtain ⟨y, hy, e1⟩ := hray x hx
        exact ⟨y, hy, e1 ▸ hFtlim x⟩ }
  obtain ⟨-, -, -, -, u, uc, um, u0, -, hu, hψ'⟩ := MoT.S11J.two_charts hη e hp hF
  obtain ⟨ψ, hψ⟩ := hψ' T hT Ft hFt
  set r := u T with hrdef
  have hr0 : 0 < r := by rw [← u0]; exact um (mem_Ici.2 le_rfl) (mem_Ici.2 hT.le) hT
  have hFext : ∀ x : ℝ, extendFrom QuantumZipper.H F (x : ℂ) = localCoord (q e).F x := fun x => by
    rw [← hFz]
    exact hw.ext_eq hη hpar one_pos (show (0 : ℝ) ≤ (x : ℂ).im by simp)
  refine ⟨r, hr0, ?_, fun H k hk hE hH => ?_⟩
  · have h1 := hu T hT.le
    rw [hFext] at h1
    rw [← hw.wall r hr0]
    unfold realPt
    rw [← hw.pt_coord hη hpar (show (0 : ℝ) ≤ (((-(e.sign * r)) : ℝ) : ℂ).im by rw [Complex.ofReal_im])]
    exact congrArg pt h1
  -- the clock along the curve side
  set xv : ℝ → ℝ := fun v => -(e.sign * v) with hxv
  set wv : ℝ → ℝ := fun v => (ψ (xv v : ℂ)).re with hwv
  set lam : ℝ → ℝ := fun v => -(μ * wv v) / x₀ with hlam
  have hin : ∀ v, v < r → -r < e.sign * xv v := fun v hv => by
    simp only [hxv]
    rw [mul_neg, ← mul_assoc, hsgn, one_mul]
    linarith
  have hψreal : ∀ v, v < r → ψ (xv v : ℂ) = (wv v : ℂ) := fun v hv =>
    Complex.ext rfl (by simpa using hψ.real _ (hin v hv))
  have hxlam : ∀ v, x₀ + μ * wv v = x₀ * (1 - lam v) := fun v => by
    simp only [hlam]
    field_simp
    ring
  have hlam0 : lam 0 = 0 := by simp [hlam, hwv, hxv, hψ.zero]
  have hlamm : StrictMonoOn lam (Iio r) := by
    intro v hv v' hv' h
    have h1 := hin v hv
    have h2 := hin v' hv'
    have key : e.sign * wv v' < e.sign * wv v := by
      have hm1 : xv v < xv v' → wv v < wv v' := fun hh => hψ.mono (a := xv v) h1 (b := xv v') h2 hh
      have hm2 : xv v' < xv v → wv v' < wv v := fun hh => hψ.mono (a := xv v') h2 (b := xv v) h1 hh
      cases e with
      | left =>
        have hs : Side.sign .left = -1 := rfl
        have := hm1 (by simp only [hxv, hs]; linarith)
        rw [hs]; linarith
      | right =>
        have hs : Side.sign .right = 1 := rfl
        have := hm2 (by simp only [hxv, hs]; linarith)
        rw [hs]; linarith
    have hform : ∀ t, lam t = μ / d * (-(e.sign * wv t)) := fun t => by
      have he0 : e.sign ≠ 0 := fun h => by rw [h, mul_zero] at hsgn; exact zero_ne_one hsgn
      have hd0 := hd.ne'
      simp only [hlam, hx₀]
      field_simp
      linear_combination (wv t) * hsgn
    rw [hform v, hform v']
    exact mul_lt_mul_of_pos_left (by linarith) (div_pos hμ hd)
  have hcut : IsOpen (MoT.S11J.cutPlane e r) := by
    refine IsOpen.union ?_ (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re))
    exact isOpen_ne_fun Complex.continuous_im continuous_const
  have hxin : ∀ v, v < r → (xv v : ℂ) ∈ MoT.S11J.cutPlane e r := fun v hv =>
    Or.inr (by rw [Complex.ofReal_re]; exact hin v hv)
  have hlamc : ContinuousOn lam (Iio r) := by
    have h1 : ContinuousOn wv (Iio r) := by
      refine Complex.continuous_re.comp_continuousOn (hψ.diff.continuousOn.comp ?_ fun v hv => hxin v hv)
      exact (Complex.continuous_ofReal.comp (by rw [hxv]; fun_prop)).continuousOn
    exact ((continuousOn_const.mul h1).neg).div_const _
  have hbdry : ∀ v, v < r → extendFrom QuantumZipper.H F (xv v : ℂ) = Fb (x₀ * (1 - lam v)) := fun v hv => by
    have h1 := hψ.bdry (xv v) (hin v hv)
    rw [hψreal v hv] at h1
    have : (𝓝[QuantumZipper.H] (wv v : ℂ)).NeBot := MoT.S11C1.neBot_real _
    rw [← hxlam]
    exact tendsto_nhds_unique h1 (hFtlim (wv v))
  have htime : ∀ v, 0 ≤ v → v < r → ∃ t, 0 ≤ t ∧ t < T ∧ u t = v := fun v h0 h1 => by
    obtain ⟨t, ht, e1⟩ := intermediate_value_Icc hT.le (uc.mono fun x hx => hx.1) (show v ∈ Icc (u 0) (u T) by
      rw [u0]; exact ⟨h0, h1.le⟩)
    refine ⟨t, ht.1, lt_of_le_of_ne ht.2 fun h => ?_, e1⟩
    rw [h] at e1
    exact h1.ne e1.symm
  have hat : ∀ t, 0 ≤ t → t < T → η t = Fb (x₀ * (1 - lam (u t))) := fun t h0 h1 => by
    have h2 : u t < r := um (mem_Ici.2 h0) (mem_Ici.2 hT.le) h1
    rw [← hbdry _ h2]
    exact (hu t h0).symm
  have hηinj : InjOn η (Ici 0) := hη.2.2.1
  have hlt : ∀ v, 0 ≤ v → v < r → lam v < 1 := by
    intro v h0 h1
    by_contra hcon
    rw [not_lt] at hcon
    obtain ⟨v', hv', e1⟩ := intermediate_value_Icc h0 (hlamc.mono fun x hx => lt_of_le_of_lt hx.2 h1)
      (show (1 : ℝ) ∈ Icc (lam 0) (lam v) by rw [hlam0]; exact ⟨zero_le_one, hcon⟩)
    obtain ⟨t, t0, tT, et⟩ := htime v' hv'.1 (lt_of_le_of_lt hv'.2 h1)
    have h2 := hat t t0 tT
    have h3 := hσ 1 ⟨zero_le_one, le_rfl⟩
    rw [et, e1, h3, σ1] at h2
    exact tT.ne (hηinj (mem_Ici.2 t0) (mem_Ici.2 hT.le) h2)
  have hpos : ∀ v, 0 < v → v < r → 0 < lam v := fun v h0 h1 => by
    rw [← hlam0]; exact hlamm (mem_Iio.2 hr0) h1 h0
  have himg : lam '' Ioo 0 r = Ioo 0 1 := by
    refine Set.Subset.antisymm ?_ fun l hl => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact ⟨hpos v hv.1 hv.2, hlt v hv.1.le hv.2⟩
    have hl' : l ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hl
    have t0 : 0 < σ l := by rw [← σ0]; exact σm ⟨le_rfl, zero_le_one⟩ hl' hl.1
    have tT : σ l < T := by rw [← σ1]; exact σm hl' ⟨zero_le_one, le_rfl⟩ hl.2
    have hv0 : 0 < u (σ l) := by rw [← u0]; exact um (mem_Ici.2 le_rfl) (mem_Ici.2 t0.le) t0
    have hv1 : u (σ l) < r := um (mem_Ici.2 t0.le) (mem_Ici.2 hT.le) tT
    refine ⟨u (σ l), ⟨hv0, hv1⟩, ?_⟩
    have hm : lam (u (σ l)) ∈ Icc (0 : ℝ) 1 := ⟨(hpos _ hv0 hv1).le, (hlt _ hv0.le hv1).le⟩
    have h2 := hat (σ l) t0.le tT
    rw [hσ _ hm] at h2
    have hσ0 : 0 ≤ σ (lam (u (σ l))) := by
      rw [← σ0]; exact σm.monotoneOn ⟨le_rfl, zero_le_one⟩ hm hm.1
    exact σm.injOn hm hl' (hηinj (mem_Ici.2 t0.le) (mem_Ici.2 hσ0) h2).symm
  -- the change of coordinates between the piece and the field cut at time `T`
  set Φ : ℂ → ℂ := fun z => ((x₀ / k : ℝ) : ℂ) + ((μ / k : ℝ) : ℂ) * ψ z with hΦdef
  have hsub : QuantumZipper.H ⊆ MoT.S11J.cutPlane e r := fun z hz => Or.inl (ne_of_gt hz)
  have hmk : 0 < μ / k := div_pos hμ hk
  have hmkc : ((μ / k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hmk.ne'
  have hΦ : Conf Φ hWin hWin :=
    { diff := ((hψ.diff.mono hsub).const_mul _).const_add _
      inj := fun z hz z' hz' h => (hψ.inj.mono hsub) hz hz' (mul_left_cancel₀ hmkc (add_left_cancel h))
      maps := fun z hz => by
        have h1 : 0 < (ψ z).im := hψ.mem z hz
        show 0 < (Φ z).im
        simp only [hΦdef, Complex.add_im, Complex.ofReal_im, zero_add, Complex.im_ofReal_mul]
        exact mul_pos hmk h1 }
  have hinv : Conf (fwdMapInv W T) hWin hWin := ⟨hdiff, hbij.injOn, fun _ hz => (hbij.mapsTo hz).1⟩
  have hmul : Conf (mulChart (k : ℂ)) hWin hWin :=
    { diff := by unfold mulChart; fun_prop
      inj := fun z _ z' _ h => mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hk.ne') h
      maps := fun z hz => by
        have h1 : 0 < z.im := hz
        show 0 < ((k : ℂ) * z).im
        rw [Complex.im_ofReal_mul]; exact mul_pos hk h1 }
  have hcomp : Conf (fwdMapInv W T ∘ mulChart (k : ℂ)) hWin hWin :=
    { diff := hinv.diff.comp hmul.diff hmul.maps
      inj := hinv.inj.comp hmul.inj hmul.maps
      maps := hinv.maps.comp hmul.maps }
  have hPf : pieceField γ h (q e) = chg γ hWin Φ H := by
    rw [hH, MoT.chg_comp γ hinv hmul, MoT.chg_comp γ hcomp hΦ]
    refine MoT.S03S2.chg_congr' γ (fun z hz => ?_) h
    have e1 : mulChart (k : ℂ) (Φ z) = aff (ψ z) := by
      simp only [mulChart, hΦdef, haffdef, Complex.ofReal_div]
      have : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk.ne'
      field_simp
    show localCoord (q e).F z = fwdMapInv W T (mulChart (k : ℂ) (Φ z))
    rw [e1, ← hFz]
    exact (hψ.comp z hz).symm
  set I : Set ℝ := {x | e.opp.sign * x ∈ Ioo 0 r} with hIdef
  have hIo : IsOpen I := isOpen_Ioo.preimage (continuous_const.mul continuous_id)
  have hIx : I = xv '' Ioo 0 r := by
    ext x
    have h1 : xv (e.opp.sign * x) = x := by
      simp only [hxv, hopp]
      linear_combination x * hsgn
    have h2 : ∀ v, e.opp.sign * xv v = v := fun v => by
      simp only [hxv, hopp]
      linear_combination v * hsgn
    constructor
    · exact fun hx => ⟨_, hx, h1⟩
    · rintro ⟨v, hv, rfl⟩
      show e.opp.sign * xv v ∈ Ioo 0 r
      rwa [h2]
  set g : ℝ → ℝ := fun x => (x₀ + μ * (ψ (x : ℂ)).re) / k with hgdef
  have hgx : ∀ v, g (xv v) = x₀ * (1 - lam v) / k := fun v => by
    rw [← hxlam]
  have hI0 : I ⊆ ({0}ᶜ : Set ℝ) := fun x hx h => by
    rw [mem_singleton_iff] at h
    have h1 := hx.1
    rw [h, mul_zero] at h1
    exact lt_irrefl _ h1
  have hEC : EdgeChart Φ hWin hWin I {0}ᶜ g := by
    refine ⟨hΦ, MoT.S11C1.flat hIo, fun x hx => ?_⟩
    rw [hIx] at hx
    obtain ⟨v, hv, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · rw [hgx]
      exact div_ne_zero (mul_ne_zero hx0 (sub_ne_zero.2 (hlt v hv.1.le hv.2).ne')) hk.ne'
    have hc : ContinuousAt Φ (xv v : ℂ) :=
      continuousAt_const.add (continuousAt_const.mul (hψ.diff.continuousOn.continuousAt (hcut.mem_nhds (hxin v hv.2))))
    have e1 : (g (xv v) : ℂ) = Φ (xv v : ℂ) := by
      simp only [hΦdef, hgdef]
      rw [hψreal v hv.2, Complex.ofReal_re]
      push_cast
      ring
    rw [e1]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hgI : g '' I = e.select (Ioo ((sideImages W T).1 / k) 0) (Ioo 0 ((sideImages W T).2 / k)) := by
    have h1 : g '' I = (fun l => x₀ * (1 - l) / k) '' Ioo 0 1 := by
      rw [hIx, ← himg, image_image, image_image]
      exact image_congr fun v _ => hgx v
    have halive : ∀ y : ℝ, y ≠ 0 → ∃ v, QuantumZipper.IsForwardSol W (y : ℂ) T v :=
      fun y hy => QuantumZipper.Thm18Asm.G1ZA1a.real_alive_of_good hG hT.le hy
    have hO1 : (sideImages W T).1 = a := by
      rw [hazm]
      exact QuantumZipper.B5.sideImages_fst_eq_zeroMinus_vrev hGc hG0 hT hsc halive
    have hO2 : (sideImages W T).2 = b := by
      rw [QuantumZipper.Thm18Asm.G1ZA1a.sideImages_snd_eq_zeroPlus_trev hG hT]
      have hcongr : QuantumZipper.zeroPlus (QuantumZipper.ArcDriver.trev W T) T =
          QuantumZipper.zeroPlus (QuantumZipper.B2.vrev W T) T := by
        refine QuantumZipper.F2.zeroPlus_congr_drive fun v hv => ?_
        simp [QuantumZipper.B2.vrev, QuantumZipper.ArcDriver.trev, max_eq_left hv.1, min_eq_left hv.2]
      rw [hcongr]
      have hVc : Continuous (QuantumZipper.B2.vrev W T) := QuantumZipper.B2.continuous_vrev hGc T
      have hV0 : QuantumZipper.B2.vrev W T 0 = 0 := QuantumZipper.B2.vrev_zero hT.le
      have hrev : QuantumZipper.revHull (QuantumZipper.B2.vrev W T) T = η '' Ioc 0 T :=
        (QuantumZipper.Cor15Group.revHull_vrev_eq_fwdHull hGc hG0 hT).trans hK
      set γc : ℝ → ℂ := fun v => η (T * v) with hγcdef
      have hmap : MapsTo (fun v : ℝ => T * v) (Icc 0 1) (Ici 0) := fun v hv => mul_nonneg hT.le hv.1
      have hγc : ContinuousOn γc (Icc 0 1) := hη.2.1.comp (continuous_const.mul continuous_id).continuousOn hmap
      have hγi : InjOn γc (Icc 0 1) := fun x hx y hy h => mul_left_cancel₀ hT.ne' (hηinj (hmap hx) (hmap hy) h)
      have hγ00 : γc 0 = 0 := by simp only [hγcdef, mul_zero, hη0]
      have hγ0 : (γc 0).im = 0 := by rw [hγ00]; rfl
      have hγH : ∀ v ∈ Ioc (0 : ℝ) 1, γc v ∈ QuantumZipper.H := fun v hv => hη.2.2.2.1 _ (mul_pos hT hv.1)
      have hKγ : QuantumZipper.revHull (QuantumZipper.B2.vrev W T) T = γc '' Ioc 0 1 := by
        rw [hrev]
        ext z; constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨t / T, ⟨div_pos ht.1 hT, (div_le_one hT).2 ht.2⟩, ?_⟩
          show η (T * (t / T)) = η t
          rw [mul_div_cancel₀ _ hT.ne']
        · rintro ⟨v, hv, rfl⟩
          exact ⟨T * v, ⟨mul_pos hT hv.1, by nlinarith [hv.2]⟩, rfl⟩
      obtain ⟨Fc, hFc⟩ := QuantumZipper.CaraR.extExists _ hVc hV0 T hT γc hγc hγi hγ0 hγH hKγ
      have htip := QuantumZipper.CaraR.revExt_zero_eq_tip QuantumZipper.CaraR.extExists hVc hV0 hT hγc hγi hγ0 hγH hKγ hFc
      obtain ⟨a', b', -, -, hS⟩ := QuantumZipper.CaraR.swallowedSet_eq_Icc hVc hV0 hT.le
      obtain ⟨ha0, hb0, ha', hb'⟩ := QuantumZipper.CaraR.revExt_ends QuantumZipper.CaraR.extExists hVc hV0 hT hγc hγi hγ0
        hγH hKγ hFc htip hS
      obtain ⟨hleft, hright, htop, hbot⟩ := QuantumZipper.CaraR.revExt_real_outside hVc hV0 hT hFc hS
      obtain ⟨hmid, hinjL, hinjR, hpair⟩ := QuantumZipper.CaraR.revExt_structure_S hγc hγi hγH hFc hγ00 htip ha0 hb0
        ha' hb' hleft hright htop hbot
      have hcar := QuantumZipper.CaraR.isCaratheodoryRevExt_of_structure hVc hT hγc hγi hγH hKγ hFc hγ00 ha0 hb0 ha' hb'
        hleft hright hmid hinjL hinjR hpair
      obtain ⟨hzm, -, hzero⟩ := QuantumZipper.Thm18Asm.G1ZA1a.car_zero_facts hVc hT hcar
        (QuantumZipper.WeldingConsistency.simpleCurveHull_nonempty hsc)
      have hxb : (b : ℂ) ∈ QuantumZipper.Hbar := by show (0 : ℝ) ≤ (b : ℂ).im; simp
      have h1 := QuantumZipper.CA.Car.tendsto_nhdsWithin_H_of_extension (ψ := fwdMapInv W T)
        (fun z hz => (hFc.eqOn hz).trans (QuantumZipper.B2.fwdMapInv_eq_revMap_vrev hGc hG0 hT.le hz).symm) hFc.cont hxb
      have : (𝓝[QuantumZipper.H] (b : ℂ)).NeBot := MoT.S11C1.neBot_real _
      have h2 := tendsto_nhds_unique h1 (hlim b)
      rw [hF2 b ⟨hb.le, le_rfl⟩, h2b, hη0] at h2
      rcases hzero b h2 with h3 | h3
      · exact absurd (h3.trans_lt hzm) (not_lt.2 hb.le)
      · exact h3.symm
    have h2 : (fun l => x₀ * (1 - l) / k) '' Ioo (0 : ℝ) 1 = e.select (Ioo (x₀ / k) 0) (Ioo 0 (x₀ / k)) := by
      have h3 : (fun l => x₀ * (1 - l) / k) '' Ioo (0 : ℝ) 1 = (fun l => x₀ / k * l) '' Ioo (0 : ℝ) 1 := by
        ext y
        constructor
        · rintro ⟨l, hl, rfl⟩
          exact ⟨1 - l, ⟨by linarith [hl.2], by linarith [hl.1]⟩, by ring⟩
        · rintro ⟨l, hl, rfl⟩
          exact ⟨1 - l, ⟨by linarith [hl.2], by linarith [hl.1]⟩, by ring⟩
      rw [h3]
      cases e with
      | left =>
        have hs : Side.sign .left = -1 := rfl
        have hneg : x₀ / k < 0 := div_neg_of_neg_of_pos (by rw [hx₀, hs]; linarith) hk
        show _ = Ioo (x₀ / k) 0
        exact image_neg_Ioo hneg
      | right =>
        have hs : Side.sign .right = 1 := rfl
        have hpos' : 0 < x₀ / k := div_pos (by rw [hx₀, hs, one_mul]; exact hd) hk
        show _ = Ioo 0 (x₀ / k)
        rw [image_mul_left_Ioo hpos', mul_zero, mul_one]
    rw [h1, h2, hO1, hO2, hend]
    cases e <;> rfl
  -- the lengths
  have hdf : diffuseSupport (Ioi 0) (bankLen γ (pieceField γ h (q e)) e.opp) := by
    cases e
    exacts [hM.diffuseL, hM.diffuseR]
  have happ : ∀ B : Set ℝ, MeasurableSet B → B ⊆ Ioi 0 →
      bankLen γ (pieceField γ h (q e)) e.opp B = qLen γ (pieceField γ h (q e)) ((fun x => e.opp.sign * x) ⁻¹' B) := by
    intro B hB hsub'
    unfold bankLen
    rw [Measure.restrict_apply hB, inter_eq_self_of_subset_left hsub',
      Measure.map_apply (measurable_const_mul _) hB]
  have hIoo : bankLen γ (pieceField γ h (q e)) e.opp (Ioo 0 r) = qLen γ (pieceField γ h (q e)) I :=
    happ _ measurableSet_Ioo Ioo_subset_Ioi_self
  have hne : qLen γ (pieceField γ h (q e)) ≠ 0 := by
    intro h0
    have h1 := hdf.2 (Ioo 0 r) Ioo_subset_Ioi_self isOpen_Ioo (nonempty_Ioo.2 hr0)
    rw [hIoo, h0] at h1
    simp at h1
  have hvl : QuantumZipper.IsVagueLimitOnR {0}ᶜ (lenSeq γ (pieceField γ h (q e))) (qLen γ (pieceField γ h (q e))) := by
    unfold qLen qLenOn at hne ⊢
    split_ifs at hne ⊢ with hex
    · exact hex.choose_spec
    · exact absurd rfl hne
  have hres := MoT.S11T.qLenOn_eq hIo (QuantumZipper.E1.isVagueLimitOnR_restrict_open hvl hIo hI0)
  have hrule := MoT.S11C1.rule0 hE hEC Subset.rfl hIo.measurableSet
  rw [← hPf, hres, Measure.restrict_apply_self, hgI] at hrule
  rw [← measure_congr (Ioo_ae_eq_Ioc' (hdf.1 r)), hIoo]
  exact hrule

end MoT.N23.Zip
