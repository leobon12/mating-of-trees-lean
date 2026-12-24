import MoT.S24N12

/-!
# 24.N15b, part B: no atom at the tag; the length of the disk with maximum zero

`tag_null`: the length of the tagged bead has no atom at the tag. The tag is a sample from the length of the bead, so the field itself is a field of the class
off the opening mark (24.N12, clause 3, in the form `S24N12.n12`), and the chart is a dilation. `bead_len`, `mean_tot`: the length of the disk with maximum `m` is
`e^{bm}` times that of the disk with maximum `0`, which has a finite mean (4.L5a with 3.A6b, `S04C3.bank_moment`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N15B

open MoT.Anc MoT.For MoT.Sk24t MoT.S03A2 MoT.S03A1B

variable {γ : ℝ}

theorem range_mem (hγ : Zip.Range γ) : γ ∈ Ioo 0 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

/-! ## The mark -/

/-- A cut of the line into pieces which are finite for every length. -/
def ring (x : ℝ) : ℕ := ⌊|Real.log x|⌋₊

theorem measurable_ring : Measurable ring := Nat.measurable_floor.comp Real.measurable_log.norm

theorem ring_lt (γ : ℝ) (h : HField) (n : ℕ) : qLen γ h (ring ⁻¹' {n}) < ⊤ := by
  have hp : qLen γ h ({0}ᶜ : Set ℝ)ᶜ = 0 ∧ ∀ K, IsCompact K → K ⊆ {0}ᶜ → qLen γ h K < ⊤ := by
    unfold qLen qLenOn
    split_ifs with H
    · exact ⟨H.choose_spec.1, H.choose_spec.2.1⟩
    · simp
  set K : Set ℝ := Metric.closedBall 0 (Real.exp (n + 1)) ∩ {x | Real.exp (-(n + 1 : ℝ)) ≤ |x|} with hK
  have hs : ring ⁻¹' {n} ⊆ ({0}ᶜ : Set ℝ)ᶜ ∪ K := fun x hx => by
    by_cases h0 : x = 0
    · exact Or.inl (by simp [h0])
    · have hx' : ⌊|Real.log x|⌋₊ = n := hx
      have h1 : |Real.log x| < n + 1 := by rw [← hx']; exact Nat.lt_floor_add_one _
      rw [← Real.log_abs] at h1
      obtain ⟨h2, h3⟩ := abs_lt.1 h1
      have hp : 0 < |x| := abs_pos.2 h0
      refine Or.inr ⟨?_, (Real.le_log_iff_exp_le hp).1 h2.le⟩
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
      exact (Real.log_le_iff_le_exp hp).1 h3.le
  refine (measure_mono hs).trans_lt ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨by rw [hp.1]; exact ENNReal.zero_lt_top, ?_⟩))
  refine hp.2 K ((isCompact_closedBall _ _).inter_right (isClosed_le continuous_const continuous_abs)) ?_
  rintro x ⟨-, hx⟩ (h0 : x = 0)
  have hx : Real.exp (-(n + 1 : ℝ)) ≤ |x| := hx
  rw [h0, abs_zero] at hx
  exact absurd hx (not_le.2 (Real.exp_pos _))

theorem measurable_mark (γ : ℝ) : Measurable fun h : HField => (bankLen γ h .right).map fun x => (h, x) := by
  obtain ⟨κ, h1, h2⟩ := S33P3A.exists_ker (S33P1.measurable_qLen γ) measurable_ring
  have h2 : ∀ k, κ k = qLen γ k := fun k => h2 k (ring_lt γ k)
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  have h3 : ∀ h : HField, (bankLen γ h .right).map (fun x => (h, x)) s =
      κ h (Prod.mk h ⁻¹' {q : HField × ℝ | (q.1, Side.right.sign * q.2) ∈ s ∧ 0 < Side.right.sign * q.2}) := fun h => by
    have m1 : Measurable fun x : ℝ => (h, x) := measurable_const.prodMk measurable_id
    rw [Measure.map_apply m1 hs, bankLen, Measure.restrict_apply (m1 hs),
      Measure.map_apply (measurable_const_mul _) ((m1 hs).inter measurableSet_Ioi), h2]
    rfl
  simp only [h3]
  refine Kernel.measurable_kernel_prodMk_left (MeasurableSet.inter ?_ ?_)
  · exact (measurable_fst.prodMk (measurable_snd.const_mul _)) hs
  · exact measurableSet_lt measurable_const (measurable_snd.const_mul _)

/-- What holds for almost every bead holds for the bead with a mark. -/
theorem ae_mark {c : ℝ} {p : HField → Prop} (h : ∀ᵐ h ∂beadMeasure γ c, p h) : ∀ᵐ q ∂Sk24.markBead γ c, p q.1 := by
  obtain ⟨N, hN, mN, h0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  have m : MeasurableSet (Prod.fst ⁻¹' N : Set (HField × ℝ)) := measurable_fst mN
  refine measure_mono_null (t := Prod.fst ⁻¹' N) (fun q hq => hN hq) ?_
  rw [Sk24.markBead, Measure.bind_apply m (measurable_mark γ).aemeasurable]
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with h hh
  have m1 : Measurable fun x : ℝ => (h, x) := measurable_const.prodMk measurable_id
  rw [Measure.map_apply m1 m]
  have : (fun x : ℝ => (h, x)) ⁻¹' (Prod.fst ⁻¹' N) = ∅ := by ext x; simp [hh]
  rw [this, measure_empty]

theorem ae_tagBead {p : HField → Prop} (h : ∀ᵐ h ∂beadMeasure γ (-wedgeDrift γ (2 - γ ^ 2 / 2)), p h) : ∀ᵐ q ∂Sk24.tagBead γ, p q.1 := by
  unfold Sk24.tagBead IGBlueprint.normalize
  exact Measure.ae_smul_measure ((withDensity_absolutelyContinuous _ _).ae_le (ae_mark h)) _

/-- **No atom at the tag. -/
theorem tag_null (hγ : Zip.Range γ) : ∀ᵐ k ∂(IGBlueprint.normalize (tagMod γ)).map (modFld γ), qLen γ k {Real.exp 1} = 0 := by
  have hγ' := range_mem hγ
  obtain ⟨-, -, ⟨-, h1, h2⟩, -, h3⟩ := MoT.S24N12.n12 hγ
  have hm : MeasurableSet {k : HField | qLen γ k {Real.exp 1} = 0} :=
    ((Measure.measurable_coe (measurableSet_singleton _)).comp (S33P1.measurable_qLen γ)) (measurableSet_singleton 0)
  rw [← h2, ae_map_iff h1 hm]
  have hc := (S03S2.bead γ (-wedgeDrift γ (2 - γ ^ 2 / 2))).2
  have hb := (S03A2.edge_class hγ' _ _ _ (S33P1.flat_half isOpen_compl_singleton) hc).and ((S03A5.diffuse_support hγ').2 _ _ _ (S33P1.flat_half isOpen_compl_singleton) hc)
  filter_upwards [ae_tagBead hb, h3] with q hq hq'
  have ha : 0 < q.2 * Real.exp (-1) := mul_pos hq'.1 (Real.exp_pos _)
  obtain ⟨-, h4⟩ := S33P1.aff_event hγ' isOpen_compl_singleton hq.1.self 0 ha
  have e : (fun x : ℝ => q.2 * Real.exp (-1) * x + 0) ⁻¹' {0}ᶜ = {0}ᶜ := by
    ext x
    show ¬ (q.2 * Real.exp (-1) * x + 0 = 0) ↔ ¬ (x = 0)
    rw [add_zero, mul_eq_zero, or_iff_right ha.ne']
  rw [e] at h4
  have e2 : atTag γ 1 q = chg γ hWin (affChart (q.2 * Real.exp (-1)) 0) q.1 := by rw [S33P1.aff_zero]; rfl
  show qLen γ (atTag γ 1 q) {Real.exp 1} = 0
  rw [e2, show ∀ h : HField, qLen γ h = edgeLen γ {0}ᶜ h from fun h => (edgeLen_half γ _ h).symm, h4,
    Measure.map_apply (by fun_prop) (measurableSet_singleton _)]
  refine measure_mono_null (fun y hy => ?_) (hq.2.1 (q.2 * Real.exp (-1) * Real.exp 1))
  have hy : (y - 0) / (q.2 * Real.exp (-1)) = Real.exp 1 := hy
  rw [sub_zero, div_eq_iff ha.ne'] at hy
  rw [mem_singleton_iff, hy, mul_comm]

/-! ## The length of the disk with maximum zero -/

/-- The total length of the disk with maximum zero. -/
def tot (γ : ℝ) (s : TwoSided × HField) : ℝ≥0∞ :=
  bankTotal γ (beadOf γ (dDr γ) 2 (s, 0)) .left + bankTotal γ (beadOf γ (dDr γ) 2 (s, 0)) .right

theorem univ_le (h : HField) : qLen γ h univ ≤ bankTotal γ h .left + bankTotal γ h .right := by
  have h0 : qLen γ h {0} = 0 := by
    unfold qLen qLenOn
    split_ifs with H
    · have := H.choose_spec.1; rwa [compl_compl] at this
    · simp
  have hs : (univ : Set ℝ) ⊆ (Side.left.ray ∪ Side.right.ray) ∪ {0} := fun x _ => by
    rcases lt_trichotomy x 0 with h | h | h
    · exact Or.inl (Or.inl (by show 0 < Side.left.sign * x; simp [Side.sign, h]))
    · exact Or.inr h
    · exact Or.inl (Or.inr (by show 0 < Side.right.sign * x; simp [Side.sign, h]))
  rw [bankTotal_eq, bankTotal_eq]
  refine (measure_mono hs).trans ((measure_union_le _ _).trans ?_)
  rw [h0, add_zero]
  exact measure_union_le _ _

/-- Good samples: the disk is a good field for every maximum `m`, and its length is `e^{bm}` times that for `m = 0`. -/
def Good (γ : ℝ) (s : TwoSided × HField) : Prop :=
  ∀ m : ℝ, EdgeWeyl γ {0}ᶜ (beadOf γ (dDr γ) 2 (s, m)) ∧
    qLen γ (beadOf γ (dDr γ) 2 (s, m)) univ ≤ ENNReal.ofReal (Real.exp (γ / 2 * m)) * tot γ s

theorem ae_good (hγ : γ ∈ Ioo 0 2) : ∀ᵐ s ∂fieldSample hWin latH, Good γ s := by
  filter_upwards [S04C3.ae_sample_edge hγ] with s hs m
  constructor
  · have hX := (SRO3.GoodPath.add_const (SRO3.hat_good (v := 2) zero_le_two (dDr γ) hs.1) m).1
    exact S03A2.edge_event (S33P1.flat_half isOpen_compl_singleton) (hs.2.add _ (S04C3.rad_cts (γ := γ) hX S03A6B.half_ne0))
  · refine (univ_le _).trans (le_of_eq ?_)
    unfold tot
    simp only [S04C3.edge_one hs.1 hs.2]
    rw [mul_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul, one_mul, mul_add]

theorem drift_pos (hγ : γ ∈ Ioo 0 2) : 0 < dDr γ := div_pos (by nlinarith [hγ.1, hγ.2]) hγ.1

theorem aem_tot (γ : ℝ) : AEMeasurable (tot γ) (fieldSample hWin latH) := by
  have h := S04C3.aem_zero (U := hWin) latH γ (v := 2) zero_le_two (dDr γ)
  exact ((S04C3.meas_bank γ .left).comp_aemeasurable h).add ((S04C3.meas_bank γ .right).comp_aemeasurable h)

theorem mean_tot (hγ : γ ∈ Ioo 0 2) : ∫⁻ s, tot γ s ∂fieldSample hWin latH < ⊤ := by
  have h := S04C3.aem_zero (U := hWin) latH γ (v := 2) zero_le_two (dDr γ)
  obtain ⟨C, hC, hb⟩ := (S03A6B.band_moments hγ).2.2
  have H : ∀ s, ∫⁻ p, bankTotal γ (beadOf γ (dDr γ) 2 (p, 0)) s ∂fieldSample hWin latH < ⊤ := fun s => by
    have H := S04C3.bank_moment hγ (drift_pos hγ) one_pos s hC fun x => by simp only [ENNReal.rpow_one]; exact hb s x
    simp only [ENNReal.rpow_one] at H
    unfold maxZero at H
    rwa [lintegral_map' (S04C3.meas_bank γ s).aemeasurable h] at H
  have m : AEMeasurable (fun p => bankTotal γ (beadOf γ (dDr γ) 2 (p, 0)) .left) (fieldSample hWin latH) := (S04C3.meas_bank γ .left).comp_aemeasurable h
  unfold tot
  rw [lintegral_add_left' m]
  exact ENNReal.add_lt_top.2 ⟨H _, H _⟩

end MoT.S24N15B
