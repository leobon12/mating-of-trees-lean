import MoT.S22C1C
import MoT.S05M5
import MoT.S04C2BC
import MoT.S04C2BE

/-!
# 22.C1, part D: the labels and sums of a thin wedge are read off from its chain

For the thin wedge with curves: almost every labelled list has a good chain, and the sums `totC` of the chain are the cumulative areas `Anc.cumul` in the labels of the
Poisson process (`raw_facts`). Inputs: 4.C2a, 4.C2c (labels from sizes), 5.M5 (normal forms).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S22C1

open MoT.S05M5

variable {γ : ℝ} {n : ℕ}

theorem eps_pos (j : ℕ) : 0 < eps j := by unfold eps; positivity

theorem tendsto_eps : Tendsto eps atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall eps_pos⟩

/-- On a nice bead the area of the normal form is the area in the chart. -/
theorem area_mk {p : Dec hWin n} (H : Nice γ p.1) : area γ (DBead.mk γ p) = qArea γ p.1 univ := by
  unfold area
  rw [(nf_mk H).2]
  exact H.tot _ (rad_pos _)

/-- Forgetting the curves gives the law of the wedge. -/
theorem map_forget (γ W : ℝ) (μ : Measure (Fin n → Curve)) : (rawDecorated γ W μ).map forget = rawWedge γ W := by
  have hf : Measurable (forget : RawChain (Dec hWin n) → RawChain HField) := RawChain.measurable_map measurable_fst
  unfold rawDecorated
  rw [Measure.map_map hf S15O1.measurable_attach]
  have h1 : (forget ∘ attach : RawChain HField × (ℕ → Fin n → Curve) → RawChain HField) = Prod.fst := by
    funext ⟨r, c⟩; funext i; simp [forget, attach, RawChain.map, Function.comp_def]
  rw [h1, Measure.map_fst_prod, measure_univ, one_smul]

/-- What holds almost surely for the wedge holds for the wedge under the curves. -/
theorem ae_forget (γ W : ℝ) (μ : Measure (Fin n → Curve)) {E : RawChain HField → Prop} (h : ∀ᵐ r ∂rawWedge γ W, E r) :
    ∀ᵐ s ∂rawDecorated γ W μ, E (forget s) := by
  rw [← map_forget γ W μ] at h
  exact ae_of_ae_map (RawChain.measurable_map measurable_fst).aemeasurable h

theorem forget_isSome (s : RawChain (Dec hWin n)) (i : ℕ) : (forget s i).isSome = (s i).isSome := by simp [forget, RawChain.map]
theorem forget_lab (s : RawChain (Dec hWin n)) (i : ℕ) : lab (forget s) i = lab s i := by unfold lab forget RawChain.map; cases s i <;> rfl
theorem mk_isSome (s : RawChain (Dec hWin n)) (i : ℕ) : (s.map (DBead.mk γ) i).isSome = (s i).isSome := by simp [RawChain.map]
theorem mk_lab (s : RawChain (Dec hWin n)) (i : ℕ) : lab (s.map (DBead.mk γ)) i = lab s i := by unfold lab RawChain.map; cases s i <;> rfl

/-- The function `L` of an occupied entry of the chain. -/
theorem mk_len {s : RawChain (Dec hWin n)} (L : DBead γ n → ℝ≥0∞) {i : ℕ} (hi : (s i).isSome) :
    ∃ p, s i = some (lab s i, p) ∧ fieldAt (forget s) i = p.1 ∧ len L (s.map (DBead.mk γ)) i = L (DBead.mk γ p) := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hi
  exact ⟨p, by simp [lab, hp], by simp [fieldAt, forget, RawChain.map, hp], by simp [len, RawChain.map, hp]⟩

/-- A list whose labels are the limits of the counts, with nice beads. -/
structure Read (γ K β : ℝ) (s : RawChain (Dec hWin n)) : Prop where
  nice : ∀ i p l, s i = some (l, p) → Nice γ p.1
  pos : ∀ i, (s i).isSome → 0 < lab s i
  count : ∀ ε : ℝ, 0 < ε → ∀ S : ℝ, {i | (s i).isSome ∧ lab s i ≤ S ∧ ENNReal.ofReal ε < qArea γ (fieldAt (forget s) i) univ}.Finite
  limit : ∀ v : ℝ, 0 ≤ v → Tendsto (fun ε => ({i | (s i).isSome ∧ lab s i < v ∧ ENNReal.ofReal ε < qArea γ (fieldAt (forget s) i) univ}.ncard : ℝ) /
    (K * ε ^ (-β))) (𝓝[>] 0) (𝓝 v)
  sum : ∀ T : ℝ, (∑' i, if (s i).isSome ∧ lab s i ≤ T then qArea γ (fieldAt (forget s) i) univ else 0) < ⊤

variable {K β : ℝ} {s : RawChain (Dec hWin n)}

theorem Read.area_eq (H : Read γ K β s) {i : ℕ} (hi : (s i).isSome) :
    len (area γ) (s.map (DBead.mk γ)) i = qArea γ (fieldAt (forget s) i) univ := by
  obtain ⟨p, h1, h2, h3⟩ := mk_len (γ := γ) (area γ) hi
  rw [h3, h2, area_mk (H.nice i p _ h1)]

theorem Read.pre_eq (H : Read γ K β s) {ε : ℝ} (hε : 0 < ε) (i : ℕ) : pre (big γ ε) (s.map (DBead.mk γ)) i =
    (({j | (s j).isSome ∧ lab s j < lab s i ∧ ENNReal.ofReal ε < qArea γ (fieldAt (forget s) j) univ}.ncard : ℕ) : ℝ≥0∞) := by
  set B := {j | (s j).isSome ∧ lab s j < lab s i ∧ ENNReal.ofReal ε < qArea γ (fieldAt (forget s) j) univ} with hB
  have hf : B.Finite := (H.count ε hε (lab s i)).subset fun j hj => ⟨hj.1, hj.2.1.le, hj.2.2⟩
  have h1 : pre (big γ ε) (s.map (DBead.mk γ)) i = ∑' j, B.indicator (fun _ => (1 : ℝ≥0∞)) j := by
    refine tsum_congr fun j => ?_
    rw [mk_isSome, mk_lab, mk_lab]
    by_cases hj : (s j).isSome
    · obtain ⟨p, h2, h3, h4⟩ := mk_len (γ := γ) (big γ ε) hj
      rw [h4]
      unfold big
      rw [area_mk (H.nice j p _ h2), ← h3]
      by_cases h5 : lab s j < lab s i <;> by_cases h6 : ENNReal.ofReal ε < qArea γ (fieldAt (forget s) j) univ <;> simp [hB, indicator, hj, h5, h6]
    · simp [hB, indicator, hj]
  rw [h1, ← tsum_subtype, ENNReal.tsum_set_one, ← hf.cast_ncard_eq]
  simp

/-- **The label is read off.** -/
theorem Read.lam_eq (hK : 0 < K) (H : Read γ K β s) {i : ℕ} (hi : (s i).isSome) : lam K β (s.map (DBead.mk γ)) i = ENNReal.ofReal (lab s i) := by
  have h1 := (ENNReal.continuous_ofReal.tendsto _).comp ((H.limit _ (H.pos i hi).le).comp tendsto_eps)
  refine Tendsto.liminf_eq (h1.congr fun j => ?_)
  have h2 : 0 < K * eps j ^ (-β) := mul_pos hK (Real.rpow_pos_of_pos (eps_pos j) _)
  simp only [Function.comp]
  rw [H.pre_eq (eps_pos j), ENNReal.ofReal_div_of_pos h2, ENNReal.ofReal_natCast]

/-- **The sums of the chain are the cumulative areas.** -/
theorem Read.tot_eq (hK : 0 < K) (H : Read γ K β s) {v : ℝ} (hv : 0 ≤ v) : tot K β v (s.map (DBead.mk γ)) =
    ∑' i, if (s i).isSome ∧ lab s i ≤ v then qArea γ (fieldAt (forget s) i) univ else 0 := by
  refine tsum_congr fun i => ?_
  rw [mk_isSome]
  by_cases hi : (s i).isSome
  · rw [H.lam_eq hK hi, H.area_eq hi]
    exact if_congr (and_congr_right fun _ => ENNReal.ofReal_le_ofReal_iff hv) rfl rfl
  · simp [hi]

theorem Read.tame (hK : 0 < K) (H : Read γ K β s) : Tame K β (s.map (DBead.mk γ)) := by
  have hs : ∀ i : Occ (s.map (DBead.mk γ)), (s i).isSome := fun i => by rw [← mk_isSome (γ := γ)]; exact i.2
  refine ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_, fun N => ?_⟩
  · obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 (hs i)
    have h1 := eq_some (s.map (DBead.mk γ)) i
    have h2 : s.map (DBead.mk γ) i = some (l, DBead.mk γ p) := by simp [RawChain.map, hp]
    rw [h2] at h1
    have h3 : DBead.mk γ p = ob (s.map (DBead.mk γ)) i := congrArg Prod.snd (Option.some.inj h1)
    rw [← h3]
    exact (nf_mk (H.nice i p l hp)).1
  · rw [H.lam_eq hK (hs i)]; exact ENNReal.ofReal_lt_top
  · rw [mk_lab, mk_lab] at hij
    rw [H.lam_eq hK (hs i), H.lam_eq hK (hs j)]
    exact (ENNReal.ofReal_lt_ofReal_iff (H.pos j (hs j))).2 hij
  · rw [H.tot_eq hK N.cast_nonneg]; exact H.sum N

/-- **For the thin wedge** the chain is good and its sums are the cumulative areas in the Poisson labels. -/
theorem raw_facts (hγ : γ ∈ Ioo 0 2) {w : ℝ} (hw : 0 < w) (hw' : w < γ ^ 2 / 2) (μ : Measure (Fin n → Curve)) : ∃ K β : ℝ,
    ∀ᵐ s ∂rawDecorated γ w μ, beads γ s ∈ TameC γ n K β ∧ ∀ v : ℝ≥0, Anc.cumul γ .area v (forget s) = (totC γ n K β v (beads γ s)).toReal := by
  obtain ⟨K, k0, k1, hβ, -, hT⟩ := S04C2B.tail_gauge hγ hw hw' .area
  set β := -wedgeDrift γ w / Anc.Gauge.rate γ .area with hβd
  have hK : 0 < K.toReal := ENNReal.toReal_pos k0.ne' k1.ne
  have ht := S04C2B.labels hγ hw hw' (S04C2B.measurable_total γ .area) hK hβ fun ε hε => by
    rw [hT ε hε, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal k1.ne]
  have hl := S04J0.labels_sizes_sums_of @S03A2M.choice_borel @S04C1.tails hγ hw hw'
  have e : rawWedge γ w = thinRaw γ w := by unfold rawWedge; rw [ite_eq_right (not_le.2 hw')]
  refine ⟨K.toReal, β, ?_⟩
  filter_upwards [ae_forget γ w μ (e ▸ ht), ae_forget γ w μ (e ▸ hl), ae_fit_all hγ hw μ] with s h1 h2 h3
  simp only [forget_isSome, forget_lab] at h1 h2
  have H : Read γ K.toReal β s := by
    refine ⟨fun i p l hi => ?_, fun i hi => (h2.1 i hi).1, fun ε hε S => h1.1 ε hε S, fun v hv => ?_, fun T => (h2.2.2.2 .area).1 T⟩
    · have hi' : (s i).isSome := by rw [hi]; rfl
      have h4 := h3.1 ⟨i, hi'⟩
      have h5 : some (l, p) = some (lab s i, ob s ⟨i, hi'⟩) := hi.symm.trans (eq_some s ⟨i, hi'⟩)
      have h6 : p = ob s ⟨i, hi'⟩ := congrArg Prod.snd (Option.some.inj h5)
      rw [h6]; exact h4
    · exact (h1.2 v).tendsto_at ⟨hv, le_rfl⟩
  refine ⟨H.tame hK, fun v => ?_⟩
  have h4 : totC γ n K.toReal β v (beads γ s) = tot K.toReal β v (s.map (DBead.mk γ)) := rfl
  rw [h4, H.tot_eq hK v.coe_nonneg]
  unfold Anc.cumul
  simp only [forget_isSome, forget_lab]
  rfl

end MoT.S22C1
