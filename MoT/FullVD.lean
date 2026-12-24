import MoT.FullVC
import MoT.Sk15JoinA

/-!
# Lemma 12.2, part 3: its hypotheses hold together

`exists_good_dilation`: a configuration with a removable chord has a dilation which satisfies `Weldable`, `normalized` and `LocRemHomeo` together.
`ae_good_dilation`: so has almost every bead of a thick wedge cut by its chord. `compare_nonvacuous`: all hypotheses of part 3, measurability included,
hold for some sample.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Full

open MoT.Anc MoT.Sk13

variable {γ : ℝ}

theorem raySet_right (a : ℝ) : raySet .right (Ioc 0 a) = Ioc 0 a := by simp [raySet, Side.sign]

/-- **Every configuration of 12.2 has a normalized dilation.** -/
theorem exists_normalized {γ : ℝ} {R : Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x) : ∃ a : ℝ, 0 < a ∧ (x.dilate γ a).normalized := by
  have hfin : ∀ a : ℝ, x.ray (Ioc 0 a) < ⊤ := fun a => by simpa [raySet_right a] using hx.ray_fin .right a
  have hpos : 0 < x.ray (Ioi 0) := by
    refine lt_of_lt_of_le (hx.ray_diffuse.2 (Ioo 0 1) (fun z hz => hz.1.ne') isOpen_Ioo ⟨1/2, by norm_num, by norm_num⟩) (measure_mono fun z hz => hz.1)
  -- the target size
  obtain ⟨m, m0, m1, hm⟩ : ∃ m : ℝ≥0∞, 0 < m ∧ m < x.ray (Ioi 0) ∧ ∀ y : Weld, y.ray (Ioi 0) = x.ray (Ioi 0) → y.ray (Ioc 0 1) = m → y.normalized := by
    rcases eq_or_ne (x.ray (Ioi 0)) ⊤ with h | h
    · exact ⟨1, one_pos, by rw [h]; exact ENNReal.one_lt_top, fun y h1 h2 => Or.inl ⟨h1.trans h, h2⟩⟩
    · refine ⟨x.ray (Ioi 0) / 2, ENNReal.half_pos hpos.ne', ENNReal.half_lt_self hpos.ne' h, fun y h1 h2 => Or.inr ⟨h1 ▸ h.lt_top, ?_⟩⟩
      rw [h1, h2, ENNReal.mul_div_cancel two_ne_zero ENNReal.ofNat_ne_top]
  -- the length of `(0,a]` is a continuous function
  obtain ⟨b, hb0, hb⟩ : ∃ b : ℝ, 0 < b ∧ m < x.ray (Ioc 0 b) := by
    have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
      ext z; simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      exact ⟨fun h => ⟨⌈z⌉₊, h, (Nat.le_ceil z).trans (by linarith)⟩, fun ⟨n, h, _⟩ => h⟩
    have hd : Monotone fun n : ℕ => Ioc (0 : ℝ) ((n : ℝ) + 1) := fun i j h => by
      have : (i : ℝ) ≤ j := by exact_mod_cast h
      exact Ioc_subset_Ioc_right (by linarith)
    rw [hU, hd.measure_iUnion] at m1
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 m1
    exact ⟨n + 1, by positivity, hn⟩
  let μ := x.ray.restrict (Ioc 0 b)
  have hμf : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hfin b⟩
  have hμa : NullSingletonClass μ := ⟨fun z => measure_mono_null (fun _ h => h) (le_antisymm ((Measure.restrict_apply_le _ _).trans (hx.ray_diffuse.1 z).le) bot_le)⟩
  have hc : Continuous fun a : ℝ => ∫ _ in (0:ℝ)..a, (1 : ℝ) ∂μ := intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_const) 0
  have hv : ∀ a ∈ Icc 0 b, ∫ _ in (0:ℝ)..a, (1 : ℝ) ∂μ = (x.ray (Ioc 0 a)).toReal := fun a ha => by
    rw [intervalIntegral.integral_of_le ha.1, integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ, Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Ioc_right ha.2)]
  have mt : m ≠ ⊤ := (m1.trans_le le_top).ne
  obtain ⟨a, ha, he⟩ : m.toReal ∈ (fun a : ℝ => ∫ _ in (0:ℝ)..a, (1 : ℝ) ∂μ) '' Icc 0 b := by
    refine intermediate_value_Icc hb0.le hc.continuousOn ⟨?_, ?_⟩
    · simp
    · show _ ≤ ∫ _ in (0:ℝ)..b, (1 : ℝ) ∂μ
      rw [hv b ⟨hb0.le, le_rfl⟩]; exact ENNReal.toReal_mono (hfin b).ne hb.le
  have he' : x.ray (Ioc 0 a) = m := (ENNReal.toReal_eq_toReal_iff' (hfin a).ne mt).1 ((hv a ha).symm.trans he)
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha.1 fun h => ?_
    rw [← h] at he'; simp at he'; exact m0.ne he'
  refine ⟨a, ha0, hm _ ?_ ?_⟩
  · show (x.ray.map _) (Ioi 0) = _
    rw [Measure.map_apply (measurable_const_mul _) measurableSet_Ioi]
    congr 1; ext v; simp [ha0]
  · show (x.ray.map _) (Ioc 0 1) = _
    rw [Measure.map_apply (measurable_const_mul _) measurableSet_Ioc, ← he']
    congr 1; ext v
    simp only [mem_preimage, mem_Ioc, inv_mul_le_iff₀ ha0, mul_one]
    exact and_congr_left fun _ => by simp [ha0]

/-- A dilated configuration has the same two ordered chains. -/
theorem sides_dilate {R : Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x) {a : ℝ} (ha : 0 < a) : (x.dilate γ a).sides γ = x.sides γ := by
  have h : beads γ (x.dilate γ a).raw = beads γ x.raw := by
    show Chain.mk _ = Chain.mk _
    congr 1; funext i
    by_cases hi : i = 0
    · subst hi
      show some ((0 : ℝ), DBead.mk γ _) = some ((0 : ℝ), DBead.mk γ _)
      exact congrArg (fun b => some ((0 : ℝ), b)) (Weld.dilate_bead γ ha x)
    · simp [RawChain.map, RawChain.single, Weld.raw, hi]
  have g : ∀ {y : Weld}, Weldable γ R y → ∀ i j l h c, y.raw j = some (l, h, c) → S13C0.GoodWalls (walls i c) := fun {y} hy i j l h c e => by
    obtain ⟨-, e'⟩ := S13C0.single_eq e
    obtain ⟨-, rfl⟩ := Prod.mk.inj e'
    exact S13C0.goodWalls_chord (c := fun _ => y.c) hy.simple (fun s => hy.order s) _
  have k := fun i => S13R1.sector_congr h (S13C0.labelled_single _) (S13C0.labelled_single _) i (g (weldable_dilate hx ha) i) (g hx i)
  exact Prod.ext (k 0) (k 1)

/-- **All hypotheses of 12.2, part 3, after one dilation**, with the same two chains. -/
theorem exists_good_dilation {R : Measure ℂ → HField} {x : Weld} (hx : Weldable γ R x) (hc : LocRemHomeo IGBlueprint.H x.c.finiteTrace) :
    ∃ a : ℝ, 0 < a ∧ Weldable γ R (x.dilate γ a) ∧ (x.dilate γ a).normalized ∧ LocRemHomeo IGBlueprint.H (x.dilate γ a).c.finiteTrace ∧
      (x.dilate γ a).sides γ = x.sides γ := by
  obtain ⟨a, ha, hn⟩ := exists_normalized hx
  exact ⟨a, ha, weldable_dilate hx ha, hn, locRemHomeo_dilate hc ha, sides_dilate hx ha⟩

/-- **For almost every sample all hypotheses of 12.2, part 3 hold together after a dilation.** The sample is a wedge of weight `x + y > γ²/2` (one bead)
cut by its chord, `w` the bead with the chord and its lengths. The rule `R` is that of Lemma 3.3. -/
theorem ae_good_dilation {x y : ℝ} (hγ : γ ∈ Ioo 0 2) (hx : 0 < x) (hy : 0 < y) (hk : γ ^ 2 / 2 < x + y) {R : Measure ℂ → HField}
    (hR : S13G.Rule γ R) : ∀ᵐ r ∂cutWedge γ x y, ∃ w : Weld, r = w.raw ∧ ∃ a : ℝ, 0 < a ∧
      Weldable γ R (w.dilate γ a) ∧ (w.dilate γ a).normalized ∧ LocRemHomeo IGBlueprint.H (w.dilate γ a).c.finiteTrace ∧
      (w.dilate γ a).sides γ = w.sides γ := by
  obtain ⟨h1, h2, -⟩ := Sk15.n15_B1 hγ hx hy
  rw [← Sk15.auxLaw_eq hγ hx, ← Sk15.auxLaw_eq hγ hy] at h1
  filter_upwards [S13G.known_cut hγ hx hy hk h1 h2 hR] with r hr
  obtain ⟨h, c, ray, seam, e, -, hw, hc⟩ := hr
  exact ⟨⟨h, c, ray, seam⟩, e, exists_good_dilation hw hc⟩

/-- **The hypotheses of 12.2, part 3, can be satisfied**, all together and for every `0 < γ < 2`. -/
theorem compare_nonvacuous (hγ : γ ∈ Ioo 0 2) : ∃ R : Measure ℂ → HField, Measurable R ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Ω → Weld), IsProbabilityMeasure P ∧
      AEMeasurable (fun ω => (X ω).data) P ∧ AEMeasurable (fun ω => (X ω).sides γ) P ∧
      ∀ᵐ ω ∂P, Weldable γ R (X ω) ∧ (X ω).normalized ∧ LocRemHomeo IGBlueprint.H (X ω).c.finiteTrace := by
  obtain ⟨R, hR⟩ := S13G.exists_rule hγ
  have hk : γ ^ 2 / 2 < 2 + 2 := by nlinarith [hγ.1, hγ.2]
  have : IsProbabilityMeasure (cutWedge γ 2 2) := by unfold cutWedge; infer_instance
  obtain ⟨r, w, -, a, -, h⟩ := (ae_good_dilation hγ two_pos two_pos hk hR).exists
  exact ⟨R, hR.1, Unit, inferInstance, Measure.dirac (), fun _ => w.dilate γ a, inferInstance, aemeasurable_const, aemeasurable_const,
    ae_of_all _ fun _ => ⟨h.1, h.2.1, h.2.2.1⟩⟩

end MoT.Full
