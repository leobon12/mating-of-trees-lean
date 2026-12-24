import MoT.S24N6CE

/-!
# 24.N6b1, part F: the tag on one path, the formula
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N6C

open MoT.Lev MoT.Sk24 MoT.POIA MoT.Pf.S24_N6a

section

attribute [local irreducible] part

theorem Measurable.part {Θ : Type*} [MeasurableSpace Θ] {f : Θ → Lst} {a b : Θ → ℝ} (hf : Measurable f) (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => part (f x) (a x) (b x) := measurable_part.comp (hf.prodMk (ha.prodMk hb))

/-- The integrand of the sum over the beads is Borel in the bead. -/
theorem measurable_bead {κ : Kernel HField ℝ} [IsSFiniteKernel κ] {G : Val → ℝ≥0∞} (hG : Measurable G) (r : Lst) (s : ℝ≥0) :
    Measurable fun p : ℝ≥0 × Dec hWin 1 => ∫⁻ x, G ((p.2, x), (part r 0 p.1, part r p.1 s)) ∂κ p.2.1 := by
  let κ' : Kernel (ℝ≥0 × Dec hWin 1) ℝ := κ.comap (fun q => q.2.1) measurable_snd.fst
  have ma : Measurable fun q : (ℝ≥0 × Dec hWin 1) × ℝ => (q.1.1 : ℝ) := measurable_fst.fst.coe_nnreal_real
  have h1 : Measurable fun q : (ℝ≥0 × Dec hWin 1) × ℝ => part r 0 q.1.1 := Measurable.part measurable_const measurable_const ma
  have h2 : Measurable fun q : (ℝ≥0 × Dec hWin 1) × ℝ => part r q.1.1 s := Measurable.part measurable_const ma measurable_const
  have h : Measurable fun q : (ℝ≥0 × Dec hWin 1) × ℝ => G ((q.1.2, q.2), (part r 0 q.1.1, part r q.1.1 s)) :=
    hG.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk (h1.prodMk h2))
  exact Measurable.lintegral_kernel_prod_right' (κ := κ') h

end

/-- **The tag on one path.** -/
theorem path_formula {γ : ℝ} {ℓ : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} {r : Lst} {s : ℝ≥0} (L : Lists γ ℓ z r) (hs : ∀ m, lab r m ≠ s)
    (h0 : 0 < -(z (invR ℓ s)).2) {κ : Kernel HField ℝ} [IsSFiniteKernel κ] (hκ : ∀ h, κ h = bankLen γ h .right) {G : Val → ℝ≥0∞} (hG : Measurable G)
    {D : ℝ → Val} (hD : ∀ u n, ((r, s), u) ∈ hit γ n → D u = val γ n ((r, s), u)) :
    tilt 0 (z (invR ℓ s)) * ∫⁻ u in Icc (0 : ℝ) 1, G (D u) =
      nexp (∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < s}, (leftLen γ p.2 : ℝ≥0∞) ∂pts r) *
        ∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < s}, Fun κ G (chainBefore (pts r) p.1) p.2 (chainBetween (pts r) p.1 s) ∂pts r := by
  have hp : ∀ n, occ r n → 0 < lab r n := fun n hn => (L.label n hn).1
  have tR : (tot γ .right r s).toReal = -(z (invR ℓ s)).2 := tot_toReal L s .right
  have tL : (tot γ .left r s).toReal = -(z (invR ℓ s)).1 := tot_toReal L s .left
  have m1 : Measurable fun p : ℝ≥0 × Dec hWin 1 => (leftLen γ p.2 : ℝ≥0∞) := ((measurable_leftLen γ).comp measurable_snd).coe_nnreal_ennreal
  have e1 : ∫⁻ p in {p : ℝ≥0 × Dec hWin 1 | p.1 < s}, (leftLen γ p.2 : ℝ≥0∞) ∂pts r = tot γ .left r s := by
    rw [lintegral_pts hp s m1, tot, upto_eq_below hs, below]
    refine tsum_congr fun n => ?_
    by_cases h : inPre r s n
    · rw [ite_eq_left h, ite_eq_left (show occ r n ∧ lab r n < s from h)]
      exact ENNReal.coe_toNNReal (len_ne_top L h.1 .left)
    · rw [ite_eq_right h, ite_eq_right (show ¬(occ r n ∧ lab r n < s) from h)]
  have e2 : ∀ p : ℝ≥0 × Dec hWin 1, Fun κ G (chainBefore (pts r) p.1) p.2 (chainBetween (pts r) p.1 s) =
      ∫⁻ x, G ((p.2, x), (part r 0 p.1, part r p.1 s)) ∂κ p.2.1 := fun p => by rw [Fun, up_before hp, up_between hp]
  have m2 := measurable_bead hG r s (κ := κ)
  have ht : Lev.tilt 0 (z (invR ℓ s)) = ENNReal.ofReal (Real.exp (z (invR ℓ s)).1) * ENNReal.ofReal (-(z (invR ℓ s)).2) := by
    unfold Lev.tilt; rw [ite_eq_left h0, ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [e1, lintegral_congr e2, lintegral_pts hp s m2, nexp_of_ne_top (tot_ne_top L s .left), tL, neg_neg, ht, mul_assoc, ← tR,
    sum_formula (lab_inj L) hs (tot_ne_top L s .right) (tR ▸ h0) hG hD]
  congr 1
  refine tsum_congr fun n => ?_
  by_cases h : inPre r s n
  · rw [ite_eq_left h, ite_eq_left h, hκ, Real.coe_toNNReal _ (hp n h.1).le]
  · rw [ite_eq_right h, ite_eq_right h]

/-- For almost every value of the uniform variable the tag lies in one of the beads. -/
theorem ae_hit {γ : ℝ} {r : Lst} {s : ℝ≥0} (hl : ∀ n m, occ r n → occ r m → lab r n = lab r m → n = m) (hs : ∀ m, lab r m ≠ s)
    (hf : tot γ .right r s ≠ ⊤) (h0 : 0 < (tot γ .right r s).toReal) :
    ∀ᵐ u ∂(volume.restrict (Icc (0 : ℝ) 1)), ∃ n, ((r, s), u) ∈ hit γ n := by
  set Y := (tot γ .right r s).toReal with hY
  have hb : below (occ r) (lab r) (len γ .right r) s = ENNReal.ofReal Y := by
    rw [hY, ENNReal.ofReal_toReal hf]; exact (upto_eq_below hs).symm
  let A : Set ℝ := ⋃ n, ⋃ (_ : occ r n ∧ lab r n < s), seg (occ r) (lab r) (len γ .right r) n
  have hA : MeasurableSet A := .iUnion fun n => .iUnion fun _ => measurableSet_Ioo
  have h1 := uniform_scale h0 (Aᶜ.indicator 1)
  have h2 : ∫⁻ y in Ioo 0 Y, Aᶜ.indicator (1 : ℝ → ℝ≥0∞) y = 0 := by
    rw [lintegral_indicator_one hA.compl, cover hl hb, Measure.sum_apply _ hA.compl, ENNReal.tsum_eq_zero]
    intro n
    split_ifs with h
    · rw [Measure.restrict_apply hA.compl]
      convert measure_empty (μ := volume)
      exact eq_empty_of_forall_notMem fun y hy => hy.1 (mem_iUnion₂.2 ⟨n, h, hy.2⟩)
    · rfl
  rw [h2, mul_eq_zero, or_iff_right (ENNReal.ofReal_pos.2 h0).ne'] at h1
  have hm : Measurable fun u : ℝ => Aᶜ.indicator (1 : ℝ → ℝ≥0∞) (u * Y) := (measurable_one.indicator hA.compl).comp (measurable_id.mul_const Y)
  filter_upwards [(lintegral_eq_zero_iff hm).1 h1] with u hu
  have h3 : u * Y ∈ A := by
    by_contra h
    simp [indicator_of_mem (show u * Y ∈ Aᶜ from h)] at hu
  obtain ⟨n, hn, h4⟩ := mem_iUnion₂.1 h3
  exact ⟨n, hn.1, hn.2, hs, h4⟩

end MoT.S24N6C
