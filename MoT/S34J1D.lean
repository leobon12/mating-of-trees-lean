import MoT.Sk27JoinD

/-!
# Pieces 34.J1 and 35.S3b, part D: almost every disk can be read in every chart

`reroot`: by 33.P1 a dilation invariant Borel property of almost every doubly marked disk holds at almost every other opening mark. Two different
opening marks give the good event on the whole line (`seed_full1`), the symmetry `-1/z` of the bead measure gives it at the root.
Result: `field_full2`, `seed_full2`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S34J1

open MoT.Anc MoT.Sk03 MoT.For MoT.Zip MoT.Sk33 QuantumZipper.CA

variable {γ : ℝ} {f : HField}

/-! ## The whole line -/

theorem seed_full1 (hγ : Range γ) : ∀ᵐ h ∂diskSeed γ, Full1 γ h := by
  have hγ' := Zrange hγ
  have hT : Measurable fun q : HField × ℝ => chg γ hWin (affChart (Real.exp q.2) 0) q.1 :=
    measurable_aff γ Real.measurable_exp measurable_const fun _ => Real.exp_pos _
  obtain ⟨A, h1, h2, h3, h4⟩ := exists_inv (ν := (volume : Measure ℝ)) hT (field_off hγ') fun f t => by
    rw [← chg_id_mul]; exact goodOn_dil hγ' (Real.exp_pos _)
  have a1 : ∀ a : ℝ, 0 < a → ∀ f ∈ A, chg γ hWin (mulChart a) f ∈ A := fun a ha => by
    refine h4 _ (fun t => t + Real.log a) (measurePreserving_add_right volume _).quasiMeasurePreserving fun f t => ?_
    show chg γ hWin (affChart (Real.exp t) 0) (chg γ hWin (mulChart a) f) = chg γ hWin (affChart (Real.exp (t + Real.log a)) 0) f
    rw [chg_id_mul, chg_aff_aff _ _ ha (Real.exp_pos _), Real.exp_add, Real.exp_log ha, mul_comm a, mul_zero, zero_add]
  have a2 : ∀ a : ℝ, 0 < a → ∀ f, chg γ hWin (mulChart a) f ∈ A ↔ f ∈ A := fun a ha f => by
    refine ⟨fun h => ?_, a1 a ha f⟩
    have := a1 a⁻¹ (inv_pos.2 ha) _ h
    rwa [chg_id_mul, chg_id_mul, chg_aff_aff _ _ ha (inv_pos.2 ha), mul_inv_cancel₀ ha.ne', mul_zero, zero_add, chg_aff_one] at this
  obtain ⟨l, hl, h5⟩ := reroot hγ h1 a2 h3
  have m1 := meas_fourth γ l
  have h6 := MoT.Sk27.ae_rootLen hγ hl
  rw [diskAt_eq_resize] at h6
  filter_upwards [h5, ae_of_ae_map m1.aemeasurable h6] with h h7 h8
  set g := resize γ l h with hg
  obtain ⟨-, b1, b2, -⟩ := h8
  have hfin : IsFiniteMeasure (rootLen γ g) := ⟨by rw [b1]; exact ENNReal.ofReal_lt_top⟩
  have hq : ∀ d, 0 < d → d < l → rootLen γ g (Iic (openPos γ .left g d)) = ENNReal.ofReal d := fun d h0 h1 => by
    rw [openPos_left]
    exact mass_quant b2.1 (ENNReal.ofReal_pos.2 h0) (by rw [b1]; exact (ENNReal.ofReal_lt_ofReal_iff hl).2 h1)
  obtain ⟨d₁, hd₁, e₁⟩ := ex_of_ae h7 (show (0 : ℝ) < l / 2 by linarith)
  obtain ⟨d₂, hd₂, e₂⟩ := ex_of_ae h7 (show l / 2 < l by linarith)
  have k1 := h2 _ (e₁ hd₁.1 (by linarith [hd₁.2]))
  have k2 := h2 _ (e₂ (by linarith [hd₂.1]) hd₂.2)
  have hne : openPos γ .left g d₁ ≠ openPos γ .left g d₂ := fun he => by
    have q1 := hq d₁ hd₁.1 (by linarith [hd₁.2])
    rw [he, hq d₂ (by linarith [hd₂.1]) hd₂.2] at q1
    have := (ENNReal.ofReal_eq_ofReal_iff (by linarith [hd₂.1]) hd₁.1.le).1 q1
    linarith [hd₁.2, hd₂.1]
  have key : ∀ c, GoodOn γ {0}ᶜ (chg γ hWin (affChart 1 c) g) → EdgeGood γ {c}ᶜ g := fun c H => by
    have := (aff_good hγ' isOpen_compl_singleton H (-c) one_pos).1
    rw [chg_aff_aff _ _ one_pos one_pos, one_mul, one_mul, neg_add_cancel, chg_aff_one] at this
    have e : {x : ℝ | 1 * x + -c ∈ ({0}ᶜ : Set ℝ)} = {c}ᶜ := by
      ext x; simp only [one_mul, mem_ofPred_eq, mem_compl_iff, mem_singleton_iff, ← sub_eq_add_neg, sub_eq_zero]
    rwa [e] at this
  have hu : EdgeGood γ univ g := edge_union isOpen_compl_singleton isOpen_compl_singleton (by
    ext x
    simp only [mem_union, mem_compl_iff, mem_singleton_iff, mem_univ, iff_true]
    by_contra hh
    push Not at hh
    exact hne (hh.1.symm.trans hh.2)) (key _ k1) (key _ k2)
  exact (full1_shift hγ' _).1 ⟨hu, by rw [← rootLen_eq]; exact b2⟩

/-! ## The root -/

/-- **Almost every doubly marked disk is good on the whole line and at the root.** -/
theorem field_full2 (hγ : Range γ) : ∀ᵐ f ∂diskField γ 2, Full2 γ f := by
  have hγ' := Zrange hγ
  have h1 : ∀ᵐ f ∂diskField γ 2, Full1 γ f := by
    rw [field_eq]
    refine ae_map' (S04C3.meas_shift measurable_fst measurable_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae ((seed_ac hγ').1.ae_le (seed_full1 hγ))] with p hp
    exact hp.shift hγ' _
  have h2 := (MoT.S04C1.beadSymm hγ' (drift_pos hγ')).1
  have e : (fun z : ℂ => -1 / z) = realMobius 0 (-1) 1 0 := by funext z; simp [realMobius]
  rw [e] at h2
  have h3 : ∀ᵐ f ∂(diskField γ 2).map (chg γ hWin (realMobius 0 (-1) 1 0)), Full1 γ f := by
    unfold diskField at h1 ⊢
    rw [h2.2]; exact h1
  filter_upwards [h1, ae_of_ae_map h2.1 h3] with f a b
  exact ⟨a, b⟩

theorem seed_full2 (hγ : Range γ) : ∀ᵐ f ∂diskSeed γ, Full2 γ f := by
  have hγ' := Zrange hγ
  have h1 := field_full2 hγ
  rw [field_eq] at h1
  have h2 := ae_of_ae_map (S04C3.meas_shift measurable_fst measurable_snd).aemeasurable h1
  refine (seed_ac hγ').2.ae_le ?_
  filter_upwards [Measure.ae_ae_of_ae_prod h2] with f hf
  have hac : (volume : Measure ℝ) ≪ maxInt 2 (wedgeDrift γ 2) := by
    unfold maxInt
    refine withDensity_absolutelyContinuous' (by fun_prop) (Eventually.of_forall fun m => ?_)
    have := drift_pos hγ'
    exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  obtain ⟨m, -, hm⟩ := ex_of_ae (hac.ae_le hf) one_pos
  exact (full2_shift hγ' _).1 hm

end MoT.S34J1
