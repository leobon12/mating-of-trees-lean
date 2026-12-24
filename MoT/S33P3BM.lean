import MoT.S32L6CK
import MoT.S33P3BE

/-!
# 33.P3b, part M: the intensity (ladder), seen in the points of part A

`Psi f w`: the mass of `f` over the label `w` in the intensity `c_p (a+d)^{-1-p} da dd`, with the disk of perimeter `a+d` and the forward record of `[0,a]`.
`ladder_val`: the image of the intensity (ladder) of 32.L6 is `∫ Psi f dv`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P3B

open MoT.Lev MoT.S32L6C MoT.Zip

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℝ} {X : ℝ≥0 → Ω → ℝ}
variable {𝓓 S : Type*} [MeasurableSpace 𝓓] [MeasurableSpace S]

/-- **The record of a stopped path with one more independent mark.** -/
theorem fibre (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    {D : ℝ≥0 → Ω → 𝓓} (hD : Sec27.HasMarks K X D P) {φ : 𝓓 → S} (hφ : Measurable φ) {a : ℝ} (ha : 0 < a) (ρ : Measure 𝓓) [SFinite ρ]
    {g : 𝓓 × Seg S → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, (∫⁻ D', (∫⁻ Dk, g (D', sgC φ (code (stopped a (path X ω))) Dk)
        ∂(Measure.infinitePi fun k => K (jump (stopped a (path X ω)) (rankJump (stopped a (path X ω)) k)))) ∂ρ) ∂P =
      ∫⁻ D', (∫⁻ ω, g (D', dn φ (fwdRec (path X ω) (path D ω) 0 a)) ∂P) ∂ρ := by
  have hxm : Measurable (path X) := measurable_pi_iff.2 hXm
  have hz : ∀ k, Measurable fun ω => (sizeC k (cA a (path X ω))).toReal := fun k =>
    (((measurable_sizeC k).comp (measurable_cA a)).comp hxm).ennreal_toReal
  have h1 : ∀ᵐ ω ∂P, ∀ D', (∫⁻ Dk, g (D', sgC φ (code (stopped a (path X ω))) Dk)
        ∂(Measure.infinitePi fun k => K (jump (stopped a (path X ω)) (rankJump (stopped a (path X ω)) k)))) =
      ∫⁻ Dk, g (D', sgC φ (cA a (path X ω)) Dk) ∂(seqKer K hz ω) := by
    filter_upwards [ae_at hp hX ha] with ω h D'
    have e : (fun k => K (jump (stopped a (path X ω)) (rankJump (stopped a (path X ω)) k))) = fun k => K (sizeC k (cA a (path X ω))).toReal := by
      funext k
      obtain ⟨-, -, h3, h4⟩ := h.ranks k
      rw [h.jump_V, ite_eq_left (show _ < _ from h4.2), h3]
    rw [e, h.code_V]
    rfl
  have hm : Measurable fun y : Ω × 𝓓 => ∫⁻ Dk, g (y.2, sgC φ (cA a (path X y.1)) Dk) ∂(seqKer K hz y.1) := by
    have h2 : Measurable fun w : (Ω × 𝓓) × (ℕ → 𝓓) => g (w.1.2, sgC φ (cA a (path X w.1.1)) w.2) :=
      hg.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_sgC hφ).comp
        ((((measurable_cA a).comp hxm).comp (measurable_fst.comp measurable_fst)).prodMk measurable_snd)))
    exact Measurable.lintegral_kernel_prod_right' (κ := (seqKer K hz).comap Prod.fst measurable_fst) h2
  calc _ = ∫⁻ ω, (∫⁻ D', (∫⁻ Dk, g (D', sgC φ (cA a (path X ω)) Dk) ∂(seqKer K hz ω)) ∂ρ) ∂P := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with ω h
        exact lintegral_congr fun D' => h D'
    _ = ∫⁻ D', (∫⁻ ω, (∫⁻ Dk, g (D', sgC φ (cA a (path X ω)) Dk) ∂(seqKer K hz ω)) ∂P) ∂ρ :=
        lintegral_lintegral_swap hm.aemeasurable
    _ = _ := by
        refine lintegral_congr fun D' => ?_
        rw [← record_law hp hX hXm K hD hφ ha (g := fun z => g (D', z)) (hg.comp measurable_prodMk_left)]
        refine lintegral_congr_ae ?_
        filter_upwards [h1] with ω h
        exact (h D').symm

/-- The mass over one label. -/
def Psi (p : ℝ) (P : Measure Ω) (K : Kernel ℝ 𝓓) (φ : 𝓓 → S) (Z : ℝ × Ω → Seg S) (f : Pnt S → ℝ≥0∞) (w : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ a in Ioi (0 : ℝ), ∫⁻ d in Ioi (0 : ℝ), ENNReal.ofReal (cStable p * (a + d) ^ (-1 - p)) *
    ∫⁻ D', (∫⁻ ω, f (w, a + d, φ D', Z (a, ω)) ∂P) ∂K (a + d)

theorem measurable_Psi (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {φ : 𝓓 → S} (hφ : Measurable φ) {Z : ℝ × Ω → Seg S} (hZ : Measurable Z)
    {f : Pnt S → ℝ≥0∞} (hf : Measurable f) : Measurable (Psi p P K φ Z f) := by
  have h1 : Measurable fun y : (((ℝ≥0 × ℝ) × ℝ) × 𝓓) × Ω => f (y.1.1.1.1, y.1.1.1.2 + y.1.1.2, φ y.1.2, Z (y.1.1.1.2, y.2)) := by
    refine hf.comp (Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) (Measurable.prodMk (hφ.comp (by fun_prop)) (hZ.comp ?_))))
    exact Measurable.prodMk (by fun_prop) measurable_snd
  have h2 := h1.lintegral_prod_right' (ν := P)
  have h3 : Measurable fun y : (ℝ≥0 × ℝ) × ℝ => ∫⁻ D', (∫⁻ ω, f (y.1.1, y.1.2 + y.2, φ D', Z (y.1.2, ω)) ∂P) ∂K (y.1.2 + y.2) :=
    Measurable.lintegral_kernel_prod_right' (κ := K.comap (fun y : (ℝ≥0 × ℝ) × ℝ => y.1.2 + y.2) (by fun_prop)) h2
  have h4 : Measurable fun y : (ℝ≥0 × ℝ) × ℝ => ENNReal.ofReal (cStable p * (y.1.2 + y.2) ^ (-1 - p)) := by
    have : Measurable fun y : (ℝ≥0 × ℝ) × ℝ => y.1.2 + y.2 := by fun_prop
    exact ((this.pow_const _).const_mul _).ennreal_ofReal
  exact ((h4.mul h3).lintegral_prod_right' (ν := volume.restrict (Ioi 0))).lintegral_prod_right' (ν := volume.restrict (Ioi 0))

/-- The point of a coded record. -/
def ptE (φ : 𝓓 → S) (s : Pt 𝓓) : Pnt S := (s.1, s.2.1 + s.2.2.1, φ s.2.2.2.2.1, sgC φ s.2.2.2.1 s.2.2.2.2.2)

theorem measurable_ptE {φ : 𝓓 → S} (hφ : Measurable φ) : Measurable (ptE φ) := by
  have h1 : Measurable fun s : Pt 𝓓 => sgC φ s.2.2.2.1 s.2.2.2.2.2 :=
    (measurable_sgC hφ).comp (Measurable.prodMk (f := fun s : Pt 𝓓 => s.2.2.2.1) (g := fun s : Pt 𝓓 => s.2.2.2.2.2) (by fun_prop) (by fun_prop))
  exact Measurable.prodMk (by fun_prop) (Measurable.prodMk (by fun_prop) (Measurable.prodMk (hφ.comp (by fun_prop)) h1))

/-- **The intensity (ladder) in the points of part A.** -/
theorem ladder_val (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) (hXm : ∀ t, Measurable (X t)) (K : Kernel ℝ 𝓓) [IsMarkovKernel K]
    {D : ℝ≥0 → Ω → 𝓓} (hD : Sec27.HasMarks K X D P) {φ : 𝓓 → S} (hφ : Measurable φ) {Z : ℝ × Ω → Seg S}
    (hZ' : ∀ a : ℝ, 0 < a → ∀ᵐ ω ∂P, Z (a, ω) = dn φ (fwdRec (path X ω) (path D ω) 0 a)) {f : Pnt S → ℝ≥0∞} (hf : Measurable f) :
    ladderInt p K (fun t ω => -X t ω) P (fun x => f (ptE φ (enc x))) = ∫⁻ w, Psi p P K φ Z f w ∂leb := by
  refine lintegral_congr fun w => setLIntegral_congr_fun measurableSet_Ioi fun a ha => setLIntegral_congr_fun measurableSet_Ioi fun d _ => ?_
  refine congrArg _ ?_
  have h1 := fibre hp hX hXm K hD hφ (a := a) ha (K (a + d)) (g := fun y => f (w, a + d, φ y.1, y.2))
    (hf.comp (measurable_const.prodMk (measurable_const.prodMk ((hφ.comp measurable_fst).prodMk measurable_snd))))
  refine Eq.trans ?_ (h1.trans ?_)
  · rfl
  · refine lintegral_congr fun D' => lintegral_congr_ae ?_
    filter_upwards [hZ' a ha] with ω h
    rw [h]

/-- The blocks have finite mass. -/
theorem sigmaFinite_ptE (hp : 1 < p) (K : Kernel ℝ 𝓓) [IsMarkovKernel K] {Y : ℝ≥0 → Ω → ℝ} {M : Measure (ℝ≥0 × Rec 𝓓)}
    (hM : ∀ f, Measurable f → ∫⁻ x, f x ∂M = ladderInt p K Y P f) {φ : 𝓓 → S} (hφ : Measurable φ) (k : ℕ) :
    ((M.map enc).map (ptE φ)) (block0 S k) < ⊤ := by
  rw [Measure.map_apply (measurable_ptE hφ) (measurableSet_block0 k)]
  have e : ptE φ ⁻¹' block0 S k = (lvl k : Set (Pt 𝓓)) := rfl
  have hm := measurable_enc (measurableSet_lvl (𝓓 := 𝓓) k)
  rw [e, Measure.map_apply measurable_enc (measurableSet_lvl k), ← lintegral_indicator_one hm, hM _ (_root_.measurable_one.indicator hm)]
  exact ladder_lvl K hp k

/-- Change of the scale of the labels. -/
theorem scale {κ : ℝ} (hκ : 0 < κ) {G : ℝ≥0 → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ v in Ioi (0 : ℝ), G (κ * v).toNNReal = ENNReal.ofReal κ⁻¹ * ∫⁻ w, G w ∂leb := by
  have hG' : Measurable fun v : ℝ => (Ioi (0 : ℝ)).indicator (fun v => G v.toNNReal) v := (hG.comp measurable_real_toNNReal).indicator measurableSet_Ioi
  have h1 : ∫⁻ w, G w ∂leb = ∫⁻ v, (Ioi (0 : ℝ)).indicator (fun v => G v.toNNReal) v := by
    rw [leb, lintegral_map hG measurable_real_toNNReal, lintegral_indicator measurableSet_Ioi, restrict_Ioi_eq_restrict_Ici]
  rw [h1, ← lintegral_indicator measurableSet_Ioi, ← smul_eq_mul, ← lintegral_smul_measure]
  have h2 : ENNReal.ofReal κ⁻¹ • (volume : Measure ℝ) = volume.map (κ * ·) := by
    rw [Real.map_volume_mul_left hκ.ne', abs_of_pos (inv_pos.2 hκ)]
  rw [h2, lintegral_map hG' (measurable_const_mul κ)]
  refine lintegral_congr fun v => ?_
  by_cases hv : 0 < v
  · rw [indicator_of_mem (show v ∈ Ioi 0 from hv), indicator_of_mem (show κ * v ∈ Ioi 0 from mul_pos hκ hv)]
  · rw [indicator_of_notMem (show v ∉ Ioi 0 from hv), indicator_of_notMem (show κ * v ∉ Ioi 0 from fun h => hv ((mul_pos_iff_of_pos_left hκ).1 h))]

end MoT.S33P3B
