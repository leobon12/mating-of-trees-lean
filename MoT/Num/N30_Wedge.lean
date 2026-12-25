import MoT.Num.N30_Clock
import MoT.S29AR
import MoT.S29N1M

/-!
# The clock of the wedge as a clock of all windows

`clk_of_nat`: Lemma 29.2, which is proved for the field of the wedge, in the words of `Clk` and for any value of the constant `C_A`. `ae_pull`, `ae_push`: almost
sure statements about a product and an image of one factor.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N30

open MoT.S29N0

section
variable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] {μ : Measure A} {ν : Measure C} [SFinite μ] [SFinite ν] {g : A → B}

theorem ae_pull (hg : AEMeasurable g μ) {p : B × C → Prop} (h : ∀ᵐ q ∂(μ.map g).prod ν, p q) : ∀ᵐ q ∂μ.prod ν, p (g q.1, q.2) := by
  have h1 : MeasurePreserving (Prod.map hg.mk (id : C → C)) (μ.prod ν) ((μ.map hg.mk).prod ν) :=
    MeasurePreserving.prod ⟨hg.measurable_mk, rfl⟩ (MeasurePreserving.id ν)
  rw [Measure.map_congr hg.ae_eq_mk] at h
  filter_upwards [h1.quasiMeasurePreserving.ae h, Measure.quasiMeasurePreserving_fst.ae hg.ae_eq_mk] with q h2 h3
  rw [h3]; exact h2

theorem ae_push [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace C] [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hg : Measurable g) {p : B × C → Prop} (h : ∀ᵐ q ∂μ.prod ν, p (g q.1, q.2)) : ∀ᵐ q ∂(μ.map g).prod ν, p q := by
  have h1 : MeasurePreserving (Prod.map g (id : C → C)) (μ.prod ν) ((μ.map g).prod ν) := MeasurePreserving.prod ⟨hg, rfl⟩ (MeasurePreserving.id ν)
  rw [← h1.map_eq]
  exact Lib.AeFactor.ae_map_of_ae h1.measurable h
end

variable {γ CA : ℝ} {x : HField × Curve} {m : Measure ℝ≥0}

theorem Iic_split {m : Measure ℝ≥0} {s t : ℝ≥0} (h : s ≤ t) : m (Iic t) = m (Iic s) + m (Ioc s t) := by
  have hd : Disjoint (Iic s) (Ioc s t) := Set.disjoint_left.2 fun u hu hu' => not_lt.2 (show u ≤ s from hu) hu'.1
  rw [← Iic_union_Ioc_eq_Iic h, measure_union hd measurableSet_Ioc]

/-- No atoms and positivity from an inverse of the distribution function. -/
theorem inv_facts {T : ℝ≥0 → ℝ≥0} (hf : ∀ t, m (Iic t) < ⊤) (h1 : ∀ u : ℝ≥0, m (Iic (T u)) = u) (h2 : ∀ t, T (m (Iic t)).toNNReal = t) :
    (∀ t, m {t} = 0) ∧ ∀ s t, s < t → 0 < m (Ioc s t) := by
  have hsplit : ∀ s t : ℝ≥0, s ≤ t → m (Iic t) = m (Iic s) + m (Ioc s t) := fun s t h => Iic_split h
  constructor
  · intro t
    by_contra hne
    have hfin : m {t} < ⊤ := (measure_mono (singleton_subset_iff.2 (mem_Iic.2 le_rfl))).trans_lt (hf t)
    obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (d : ℝ≥0∞) = m {t} := WithTop.ne_top_iff_exists.1 hfin.ne
    obtain ⟨n, hn⟩ : ∃ n : ℝ≥0, (n : ℝ≥0∞) = m (Iic t) := WithTop.ne_top_iff_exists.1 (hf t).ne
    have hd0 : 0 < d := pos_iff_ne_zero.2 fun e => hne (by rw [← hd, e]; rfl)
    have hdn : d ≤ n := by
      have := measure_mono (μ := m) (singleton_subset_iff.2 (mem_Iic.2 (le_refl t)))
      rw [← hd, ← hn] at this; exact ENNReal.coe_le_coe.1 this
    have hlt : n - d / 2 < n := tsub_lt_self (hd0.trans_le hdn) (half_pos hd0)
    have h3 : T (n - d / 2) < t := by
      by_contra h4
      have h5 := measure_mono (μ := m) (Iic_subset_Iic.2 (not_lt.1 h4))
      rw [h1, ← hn] at h5
      exact absurd (ENNReal.coe_le_coe.1 h5) (not_le.2 hlt)
    have h4 : m (Iic (T (n - d / 2))) + m {t} ≤ m (Iic t) := by
      rw [hsplit _ t h3.le]
      exact add_le_add_right (measure_mono (singleton_subset_iff.2 (show t ∈ Ioc (T (n - d / 2)) t from ⟨h3, le_rfl⟩))) _
    rw [h1, ← hd, ← hn, ← ENNReal.coe_add] at h4
    have h5 := ENNReal.coe_le_coe.1 h4
    have h6 : (n : ℝ) - d / 2 + d ≤ n := by
      have h7 := NNReal.coe_le_coe.2 h5
      have h8 : d / 2 ≤ n := (half_le_self (zero_le)).trans hdn
      rw [NNReal.coe_add, NNReal.coe_sub h8] at h7
      simpa using h7
    have h7 : (0 : ℝ) < d := hd0
    linarith
  · intro s t hst
    rw [pos_iff_ne_zero]
    intro h0
    have h3 := hsplit s t hst.le
    rw [h0, add_zero] at h3
    have h4 := h2 t
    rw [h3, h2 s] at h4
    exact hst.ne h4

/-- Lemma 29.2 in the words of the windows. -/
theorem clk_of_nat {C : ℝ} (hC : 0 < C) (hCA : 0 < CA) (G : Good γ x) (hf : ∀ t, m (Iic t) < ⊤)
    (hc : ∀ t, ∀ ε > 0, (S29AR.areaSet γ x t ε).Finite) (hl : ∀ t, Tendsto (S29AR.areaClockApp γ C x t) (𝓝[>] 0) (𝓝 (m (Iic t)).toReal))
    (ha : ∀ t, m {t} = 0) (hp : ∀ s t, s < t → 0 < m (Ioc s t)) (ho : m {t | ¬ Zip.OnceAt (Zip.capOf x.2) t} = 0) :
    Clk univ γ CA x (ENNReal.ofReal (C / CA) • m) := by
  have hr : 0 < C / CA := div_pos hC hCA
  have he : ∀ t ε, S29AR.areaSet γ x t ε = dsel γ x 0 t ε := fun t ε => by
    ext U; exact ⟨fun h => ⟨h.1, (G.cls U h.1).1, h.2.1, h.2.2⟩, fun h => ⟨h.1, h.2.2.1, h.2.2.2⟩⟩
  refine ⟨fun s _ t => ?_, fun s _ t ε hε => ?_, fun s _ t hst => ?_, fun t => by simp [ha], fun s _ t hst => ?_, by simp [ho]⟩
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Icc_subset_Iic_self).trans_lt (hf t))
  · exact (hc t ε hε).subset fun U hU => ⟨hU.1, hU.2.2.1, hU.2.2.2⟩
  · have h1 : m (Iic t) = m (Iic s) + m (Ioc s t) := Iic_split hst
    have h2 : (m (Ioc s t)).toReal = (m (Iic t)).toReal - (m (Iic s)).toReal := by
      rw [h1, ENNReal.toReal_add (hf s).ne ((measure_mono Ioc_subset_Iic_self).trans_lt (hf t)).ne]; ring
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le, h2]
    refine (((hl t).sub (hl s)).const_mul (C / CA)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h3 : dsel γ x 0 s ε ∪ dsel γ x s t ε = dsel γ x 0 t ε := by
      ext U
      constructor
      · rintro (h | h)
        · exact ⟨h.1, h.2.1, h.2.2.1.trans hst, h.2.2.2⟩
        · exact ⟨h.1, (G.cls U h.1).1, h.2.2⟩
      · intro h
        rcases le_or_gt (dcl x.2 U) s with h4 | h4
        · exact Or.inl ⟨h.1, h.2.1, h4, h.2.2.2⟩
        · exact Or.inr ⟨h.1, h4, h.2.2⟩
    have f1 : (dsel γ x 0 s ε).Finite := he s ε ▸ hc s ε hε
    have f2 : (dsel γ x s t ε).Finite := (he t ε ▸ hc t ε hε : (dsel γ x 0 t ε).Finite).subset (h3 ▸ subset_union_right)
    have h4 := ncard_union_eq (Set.disjoint_left.2 fun U (hU : U ∈ dsel γ x 0 s ε) (hU' : U ∈ dsel γ x s t ε) => not_lt.2 hU.2.2.1 hU'.2.1) f1 f2
    rw [h3] at h4
    unfold S29AR.areaClockApp S29AR.areaCount dcnt ncnt
    rw [he, he, h4]
    unfold qN; push_cast; field_simp; ring
  · rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 hr).ne' (hp s t hst).ne'

end MoT.N30
