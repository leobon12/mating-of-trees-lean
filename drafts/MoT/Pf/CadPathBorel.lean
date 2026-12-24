import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
Càdlàg paths `[0,∞) → E`, `E` Polish, with the σ-algebra of the values, are a standard Borel space. The values on a
countable dense set of times determine the path, and the families of values which come from a càdlàg path are those with
boundedly many oscillations of a given size up to a given time which are right continuous at the points of the set.
-/

set_option autoImplicit false

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal

namespace MoT.Pf.CadPathBorel

section Metric

variable {E : Type*} [MetricSpace E] (D : Set ℝ≥0)

/-- `K` successive jumps larger than `ε` along increasing times of `D` in `A`. -/
def Jumps (x : D → E) (ε : ℝ) (A : Set ℝ≥0) (K : ℕ) : Prop :=
  ∃ s : Fin (K + 1) → D, StrictMono s ∧ (∀ i, (s i : ℝ≥0) ∈ A) ∧
    ∀ i : Fin K, ε < dist (x (s i.castSucc)) (x (s i.succ))

/-- The families of values on `D` which come from a càdlàg path. -/
def Good (x : D → E) : Prop :=
  (∀ N m : ℕ, ∃ K, ¬ Jumps D x (1 / (m + 1)) (Iic (N : ℝ≥0)) K) ∧
    ∀ q : D, ∀ m : ℕ, ∃ k : ℕ, ∀ q' : D, (q : ℝ≥0) < q' → (q' : ℝ≥0) < q + 1 / (k + 1) →
      dist (x q') (x q) ≤ 1 / (m + 1)

/-- The path read off a family of values: the limit from the right. -/
noncomputable def path [Nonempty E] (x : D → E) (t : ℝ≥0) : E := limUnder (comap ((↑) : D → ℝ≥0) (𝓝[>] t)) x

variable {D}

lemma neBot_right (hD : Dense D) (t : ℝ≥0) : (comap ((↑) : D → ℝ≥0) (𝓝[>] t)).NeBot := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨b, hb, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hs
  obtain ⟨q, hq, hqI⟩ := hD.exists_between hb
  exact ⟨⟨q, hq⟩, hsub hqI⟩

lemma neBot_left (hD : Dense D) {t : ℝ≥0} (ht : 0 < t) : (comap ((↑) : D → ℝ≥0) (𝓝[<] t)).NeBot := by
  refine comap_neBot fun s hs => ?_
  obtain ⟨a, ha, hsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ht).1 hs
  obtain ⟨q, hq, hqI⟩ := hD.exists_between ha
  exact ⟨⟨q, hq⟩, hsub hqI⟩

lemma ball_between {t u v w : ℝ≥0} {δ : ℝ} (hu : dist u t < δ) (hv : dist v t < δ) (h1 : u ≤ w) (h2 : w ≤ v) :
    dist w t < δ := by
  rw [NNReal.dist_eq, abs_lt] at hu hv ⊢
  have a : (u : ℝ) ≤ w := by exact_mod_cast h1
  have b : (w : ℝ) ≤ v := by exact_mod_cast h2
  constructor <;> linarith [hu.1, hv.2]

/-- A càdlàg path has boundedly many jumps larger than `ε` up to a given time. -/
lemma exists_not_jumps {f : ℝ≥0 → E} (hf : IsCadlag f) {ε : ℝ} (hε : 0 < ε) (N : ℝ≥0) :
    ∃ K, ¬ Jumps D (fun q => f q) ε (Iic N) K := by
  have h : ∀ t : ℝ≥0, ∃ δ > 0, (∀ u v, dist u t < δ → dist v t < δ → u < t → v < t → dist (f u) (f v) ≤ ε) ∧
      ∀ u v, dist u t < δ → dist v t < δ → t ≤ u → t ≤ v → dist (f u) (f v) ≤ ε := by
    intro t
    obtain ⟨l, hl⟩ := hf.tendsto_nhdsLT t
    obtain ⟨δ1, h1, H1⟩ := Metric.tendsto_nhdsWithin_nhds.1 hl (ε / 2) (half_pos hε)
    obtain ⟨δ2, h2, H2⟩ := Metric.continuousWithinAt_iff.1 (hf.isRightContinuous t) (ε / 2) (half_pos hε)
    refine ⟨min δ1 δ2, lt_min h1 h2, fun u v hu hv hut hvt => ?_, fun u v hu hv htu htv => ?_⟩
    · have a := H1 hut (lt_of_lt_of_le hu (min_le_left _ _))
      have b := H1 hvt (lt_of_lt_of_le hv (min_le_left _ _))
      linarith [dist_triangle_right (f u) (f v) l]
    · have key : ∀ w, dist w t < min δ1 δ2 → t ≤ w → dist (f w) (f t) ≤ ε / 2 := by
        intro w hw htw
        rcases eq_or_lt_of_le htw with c | c
        · rw [← c, dist_self]
          exact (half_pos hε).le
        · exact (H2 c (lt_of_lt_of_le hw (min_le_right _ _))).le
      linarith [dist_triangle_right (f u) (f v) (f t), key u hu htu, key v hv htv]
  choose δ hδ hL hR using h
  obtain ⟨F, -, hF⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := N)).elim_nhds_subcover (fun t => Metric.ball t (δ t))
    fun t _ => Metric.ball_mem_nhds t (hδ t)
  set J : F × Bool → Set ℝ≥0 := fun p =>
    {u | dist u p.1.1 < δ p.1.1 ∧ if p.2 then u < p.1.1 else p.1.1 ≤ u} with hJ
  have hsmall : ∀ p, ∀ u ∈ J p, ∀ v ∈ J p, dist (f u) (f v) ≤ ε := by
    rintro ⟨t, b⟩ u ⟨hu, hu'⟩ v ⟨hv, hv'⟩
    cases b
    · exact hR _ u v hu hv hu' hv'
    · exact hL _ u v hu hv hu' hv'
  have hconv : ∀ p, ∀ u ∈ J p, ∀ v ∈ J p, ∀ w, u ≤ w → w ≤ v → w ∈ J p := by
    rintro ⟨t, b⟩ u ⟨hu, hu'⟩ v ⟨hv, hv'⟩ w h1 h2
    refine ⟨ball_between hu hv h1 h2, ?_⟩
    cases b
    · exact le_trans (show t.1 ≤ u from hu') h1
    · exact lt_of_le_of_lt h2 (show v < t.1 from hv')
  have hcov : ∀ u ≤ N, ∃ p, u ∈ J p := by
    intro u hu
    obtain ⟨t, ht, hut⟩ := mem_iUnion₂.1 (hF ⟨zero_le, hu⟩)
    rcases lt_or_ge u t with c | c
    · exact ⟨(⟨t, ht⟩, true), hut, c⟩
    · exact ⟨(⟨t, ht⟩, false), hut, c⟩
  refine ⟨Fintype.card (F × Bool) + 1, fun ⟨s, hs, hsN, hj⟩ => ?_⟩
  choose p hp using fun i : Fin (Fintype.card (F × Bool) + 1) => hcov _ (hsN i.castSucc)
  have hinj : Function.Injective p := by
    refine Function.Injective.of_lt_imp_ne fun i j hij e => ?_
    refine not_lt.2 (hsmall (p i) _ (hp i) _ ?_) (hj i)
    refine hconv (p i) _ (hp i) _ (e ▸ hp j) _ ?_ ?_
    · exact_mod_cast (hs i.castSucc_lt_succ).le
    · exact_mod_cast hs.monotone (Fin.le_castSucc_iff.2 (Fin.succ_lt_succ_iff.2 hij))
  have := Fintype.card_le_of_injective p hinj
  rw [Fintype.card_fin] at this
  exact Nat.not_succ_le_self _ this

lemma good_of_cadlag {f : ℝ≥0 → E} (hf : IsCadlag f) : Good D fun q => f q := by
  refine ⟨fun N m => exists_not_jumps hf Nat.one_div_pos_of_nat _, fun q m => ?_⟩
  obtain ⟨δ, hδ, H⟩ := Metric.continuousWithinAt_iff.1 (hf.isRightContinuous (q : ℝ≥0)) (1 / (m + 1))
    Nat.one_div_pos_of_nat
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  refine ⟨k, fun q' h1 h2 => (H h1 ?_).le⟩
  have a : ((q : ℝ≥0) : ℝ) < ((q' : ℝ≥0) : ℝ) := by exact_mod_cast h1
  have b : ((q' : ℝ≥0) : ℝ) < ((q : ℝ≥0) : ℝ) + 1 / (k + 1) := by
    have := NNReal.coe_lt_coe.2 h2
    push_cast at this
    exact this
  rw [NNReal.dist_eq, abs_of_pos (by linarith)]
  linarith

/-- Jumps on every interval `(t, b)` give arbitrarily many jumps on each of them. -/
lemma jumps_right {x : D → E} {ε : ℝ} {t : ℝ≥0}
    (h : ∀ b > t, ∃ q q' : D, (q : ℝ≥0) ∈ Ioo t b ∧ (q' : ℝ≥0) ∈ Ioo t b ∧ ε < dist (x q) (x q')) (K : ℕ) :
    ∀ b > t, Jumps D x (ε / 2) (Ioo t b) K := by
  induction K with
  | zero =>
    intro b hb
    obtain ⟨q, -, hq, -⟩ := h b hb
    exact ⟨fun _ => q, Subsingleton.strictMono (α := Fin 1) _, fun _ => hq, fun i => i.elim0⟩
  | succ K ih =>
    intro b hb
    obtain ⟨s, hs, hsI, hj⟩ := ih b hb
    obtain ⟨q1, q2, h1, h2, hd⟩ := h _ (hsI 0).1
    obtain ⟨q, hq, hqd⟩ : ∃ q : D, (q : ℝ≥0) ∈ Ioo t (s 0) ∧ ε / 2 < dist (x q) (x (s 0)) := by
      by_contra c
      push Not at c
      linarith [dist_triangle_right (x q1) (x q2) (x (s 0)), c q1 h1, c q2 h2]
    refine ⟨Fin.cons q s, Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_, fun i => ?_⟩
    · induction i using Fin.cases with
      | zero => simpa using hq.2
      | succ j =>
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hs j.castSucc_lt_succ
    · induction i using Fin.cases with
      | zero => exact ⟨hq.1, hq.2.trans (hsI 0).2⟩
      | succ j => simpa using hsI j
    · induction i using Fin.cases with
      | zero => simpa using hqd
      | succ j =>
        rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
        exact hj j

/-- The same on intervals `(a, t)`. -/
lemma jumps_left {x : D → E} {ε : ℝ} {t : ℝ≥0}
    (h : ∀ a < t, ∃ q q' : D, (q : ℝ≥0) ∈ Ioo a t ∧ (q' : ℝ≥0) ∈ Ioo a t ∧ ε < dist (x q) (x q')) (K : ℕ) :
    ∀ a < t, Jumps D x (ε / 2) (Ioo a t) K := by
  induction K with
  | zero =>
    intro a ha
    obtain ⟨q, -, hq, -⟩ := h a ha
    exact ⟨fun _ => q, Subsingleton.strictMono (α := Fin 1) _, fun _ => hq, fun i => i.elim0⟩
  | succ K ih =>
    intro a ha
    obtain ⟨s, hs, hsI, hj⟩ := ih a ha
    obtain ⟨q1, q2, h1, h2, hd⟩ := h _ (hsI (Fin.last K)).2
    obtain ⟨q, hq, hqd⟩ : ∃ q : D, (q : ℝ≥0) ∈ Ioo (s (Fin.last K) : ℝ≥0) t ∧
        ε / 2 < dist (x (s (Fin.last K))) (x q) := by
      by_contra c
      push Not at c
      linarith [dist_triangle_left (x q1) (x q2) (x (s (Fin.last K))), c q1 h1, c q2 h2]
    refine ⟨Fin.snoc s q, Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_, fun i => ?_⟩
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact_mod_cast hq.1
      | cast j =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hs j.castSucc_lt_succ
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last]
        exact ⟨(hsI (Fin.last K)).1.trans hq.1, hq.2⟩
      | cast j =>
        rw [Fin.snoc_castSucc]
        exact hsI j
    · induction i using Fin.lastCases with
      | last =>
        rw [Fin.succ_last, Fin.snoc_last, Fin.snoc_castSucc]
        exact hqd
      | cast j =>
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hj j

lemma Jumps.mono {x : D → E} {ε ε' : ℝ} {A A' : Set ℝ≥0} {K : ℕ} (h : Jumps D x ε A K) (he : ε' ≤ ε)
    (hA : A ⊆ A') : Jumps D x ε' A' K :=
  let ⟨s, hs, hsA, hj⟩ := h
  ⟨s, hs, fun i => hA (hsA i), fun i => lt_of_le_of_lt he (hj i)⟩

lemma osc_right {x : D → E} (hx : Good D x) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ b > t, ∀ q q' : D, (q : ℝ≥0) ∈ Ioo t b → (q' : ℝ≥0) ∈ Ioo t b → dist (x q) (x q') ≤ ε := by
  by_contra c
  push Not at c
  obtain ⟨N, hN⟩ := exists_nat_ge (t + 1)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K, hK⟩ := hx.1 N m
  refine hK ((jumps_right c K (t + 1) (lt_add_one t)).mono hm.le fun u hu => ?_)
  exact hu.2.le.trans hN

lemma osc_left {x : D → E} (hx : Good D x) (t : ℝ≥0) {ε : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    ∃ a < t, ∀ q q' : D, (q : ℝ≥0) ∈ Ioo a t → (q' : ℝ≥0) ∈ Ioo a t → dist (x q) (x q') ≤ ε := by
  by_contra c
  push Not at c
  obtain ⟨N, hN⟩ := exists_nat_ge t
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K, hK⟩ := hx.1 N m
  refine hK ((jumps_left c K 0 ht).mono hm.le fun u hu => ?_)
  exact hu.2.le.trans hN

variable [CompleteSpace E]

/-- A limit along a filter of `D` whose oscillation is arbitrarily small exists. -/
lemma tendsto_limUnder [Nonempty E] {x : D → E} (l : Filter D) [l.NeBot]
    (h : ∀ ε > 0, ∃ s ∈ l, ∀ q ∈ s, ∀ q' ∈ s, dist (x q) (x q') ≤ ε) : Tendsto x l (𝓝 (limUnder l x)) := by
  refine tendsto_nhds_limUnder (CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun ε hε => ?_⟩))
  obtain ⟨s, hs, H⟩ := h (ε / 2) (half_pos hε)
  refine ⟨x '' s, image_mem_map hs, ?_⟩
  rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
  exact (H q hq q' hq').trans_lt (half_lt_self hε)

lemma tendsto_path [Nonempty E] (hD : Dense D) {x : D → E} (hx : Good D x) (t : ℝ≥0) :
    Tendsto x (comap ((↑) : D → ℝ≥0) (𝓝[>] t)) (𝓝 (path D x t)) := by
  have := neBot_right hD t
  refine tendsto_limUnder _ fun ε hε => ?_
  obtain ⟨b, hb, H⟩ := osc_right hx t hε
  exact ⟨_, preimage_mem_comap (Ioo_mem_nhdsGT hb), fun q hq q' hq' => H q q' hq hq'⟩

lemma dist_path_le [Nonempty E] (hD : Dense D) {x : D → E} (hx : Good D x) {a b u : ℝ≥0} {y : E} {ε : ℝ}
    (h : ∀ q : D, (q : ℝ≥0) ∈ Ioo a b → dist (x q) y ≤ ε) (hu : u ∈ Ioo a b) : dist (path D x u) y ≤ ε := by
  have := neBot_right hD u
  refine le_of_tendsto ((tendsto_path hD hx u).dist tendsto_const_nhds) ?_
  filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hu.2)] with q hq
  exact h q ⟨hu.1.trans hq.1, hq.2⟩

lemma isCadlag_path [Nonempty E] (hD : Dense D) {x : D → E} (hx : Good D x) : IsCadlag (path D x) := by
  refine ⟨fun t => Metric.tendsto_nhds.2 fun ε hε => ?_, fun t => ?_⟩
  · obtain ⟨b, hb, H⟩ := osc_right hx t (half_pos hε)
    have key : ∀ q : D, (q : ℝ≥0) ∈ Ioo t b → dist (x q) (path D x t) ≤ ε / 2 := by
      intro q hq
      have := neBot_right hD t
      refine le_of_tendsto (tendsto_const_nhds.dist (tendsto_path hD hx t)) ?_
      filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hb)] with q' hq'
      exact H q q' hq hq'
    filter_upwards [Ioo_mem_nhdsGT hb] with u hu
    exact (dist_path_le hD hx key hu).trans_lt (half_lt_self hε)
  rcases eq_or_lt_of_le (zero_le : 0 ≤ t) with c | ht
  · refine ⟨path D x 0, ?_⟩
    have : 𝓝[<] t = ⊥ := by
      have e : Iio t = ∅ := by
        rw [← c]
        exact eq_empty_of_forall_notMem fun u hu => not_lt.2 zero_le (show u < 0 from hu)
      rw [e, nhdsWithin_empty]
    rw [this]
    exact tendsto_bot
  have := neBot_left hD ht
  set L := limUnder (comap ((↑) : D → ℝ≥0) (𝓝[<] t)) x with hL
  have hlim : Tendsto x (comap ((↑) : D → ℝ≥0) (𝓝[<] t)) (𝓝 L) := by
    refine tendsto_limUnder _ fun ε hε => ?_
    obtain ⟨a, ha, H⟩ := osc_left hx t hε ht
    exact ⟨_, preimage_mem_comap (Ioo_mem_nhdsLT ha), fun q hq q' hq' => H q q' hq hq'⟩
  refine ⟨L, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨a, ha, H⟩ := osc_left hx t (half_pos hε) ht
  have key : ∀ q : D, (q : ℝ≥0) ∈ Ioo a t → dist (x q) L ≤ ε / 2 := by
    intro q hq
    refine le_of_tendsto (tendsto_const_nhds.dist hlim) ?_
    filter_upwards [preimage_mem_comap (Ioo_mem_nhdsLT ha)] with q' hq'
    exact H q q' hq hq'
  filter_upwards [Ioo_mem_nhdsLT ha] with u hu
  exact (dist_path_le hD hx key hu).trans_lt (half_lt_self hε)

omit [CompleteSpace E] in
lemma path_apply [Nonempty E] (hD : Dense D) {x : D → E} (hx : Good D x) (q : D) : path D x q = x q := by
  have := neBot_right hD q
  refine Tendsto.limUnder_eq (Metric.tendsto_nhds.2 fun ε hε => ?_)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨k, hk⟩ := hx.2 q m
  have hb : (q : ℝ≥0) < q + 1 / (k + 1) := lt_add_of_pos_right _ (by positivity)
  filter_upwards [preimage_mem_comap (Ioo_mem_nhdsGT hb)] with q' hq'
  exact (hk q' hq'.1 hq'.2).trans_lt hm

omit [CompleteSpace E] in
lemma path_restrict [Nonempty E] (hD : Dense D) {f : ℝ≥0 → E} (hf : IsCadlag f) : path D (fun q => f q) = f := by
  funext t
  have := neBot_right hD t
  exact Tendsto.limUnder_eq ((hf.isRightContinuous t).tendsto.comp tendsto_comap)

end Metric

lemma standardBorel_of_equiv {α β : Type*} [mα : MeasurableSpace α] [MeasurableSpace β] [StandardBorelSpace β]
    (e : α ≃ᵐ β) : StandardBorelSpace α := by
  obtain ⟨τ, hb, hp⟩ := StandardBorelSpace.polish (α := β)
  let := τ
  refine ⟨⟨TopologicalSpace.induced e τ, ?_, ?_⟩⟩
  · refine @BorelSpace.mk α (TopologicalSpace.induced e τ) mα ?_
    rw [borel_comap, ← hb.measurable_eq, e.measurableEmbedding.comap_eq]
  · let : TopologicalSpace α := TopologicalSpace.induced e τ
    exact (e.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩).isClosedEmbedding.polishSpace

variable (E : Type*) [TopologicalSpace E] [PolishSpace E] [MeasurableSpace E] [BorelSpace E]

/-- **Càdlàg paths into a Polish space are a standard Borel space.** -/
instance standardBorelSpace_cadlag : StandardBorelSpace {e : ℝ≥0 → E // IsCadlag e} := by
  rcases isEmpty_or_nonempty E with hE | hE
  · have : IsEmpty {e : ℝ≥0 → E // IsCadlag e} := ⟨fun e => hE.elim (e.1 0)⟩
    infer_instance
  let := upgradeIsCompletelyMetrizable E
  obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have : Countable D := hDc.to_subtype
  have hmeas : MeasurableSet {x : D → E | Good D x} := by
    have hj : ∀ (ε : ℝ) (A : Set ℝ≥0) (K : ℕ), MeasurableSet {x : D → E | Jumps D x ε A K} := by
      intro ε A K
      have e : {x : D → E | Jumps D x ε A K} = ⋃ s : Fin (K + 1) → D,
          ⋃ (_ : StrictMono s ∧ ∀ i, (s i : ℝ≥0) ∈ A),
            ⋂ i : Fin K, {x | ε < dist (x (s i.castSucc)) (x (s i.succ))} := by
        ext x
        simp only [Jumps, mem_ofPred_eq, mem_iUnion, mem_iInter, exists_prop, and_assoc]
      rw [e]
      exact MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ => MeasurableSet.iInter fun i =>
        measurableSet_lt measurable_const ((measurable_pi_apply _).dist (measurable_pi_apply _))
    have e : {x : D → E | Good D x} =
        (⋂ N : ℕ, ⋂ m : ℕ, ⋃ K, {x : D → E | Jumps D x (1 / (m + 1)) (Iic (N : ℝ≥0)) K}ᶜ) ∩
          ⋂ q : D, ⋂ m : ℕ, ⋃ k : ℕ, ⋂ q' : D, ⋂ (_ : (q : ℝ≥0) < q'), ⋂ (_ : (q' : ℝ≥0) < q + 1 / (k + 1)),
            {x : D → E | dist (x q') (x q) ≤ 1 / (m + 1)} := by
      ext x
      simp only [Good, mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_iUnion, mem_compl_iff]
    rw [e]
    refine MeasurableSet.inter (MeasurableSet.iInter fun N => MeasurableSet.iInter fun m =>
      MeasurableSet.iUnion fun K => (hj _ _ K).compl) ?_
    exact MeasurableSet.iInter fun q => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
      MeasurableSet.iInter fun q' => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le ((measurable_pi_apply _).dist (measurable_pi_apply _)) measurable_const
  have := hmeas.standardBorel
  have hinv : ∀ t : ℝ≥0, Measurable fun x : {x : D → E | Good D x} => path D x.1 t := by
    intro t
    have := neBot_right hD t
    obtain ⟨u, hu⟩ := exists_seq_tendsto (comap ((↑) : D → ℝ≥0) (𝓝[>] t))
    refine measurable_of_tendsto_metrizable (f := fun k (x : {x : D → E | Good D x}) => x.1 (u k))
      (fun k => (measurable_pi_apply _).comp measurable_subtype_coe) (tendsto_pi_nhds.2 fun x => ?_)
    exact (tendsto_path hD x.2 t).comp hu
  exact standardBorel_of_equiv (β := {x : D → E | Good D x})
    { toFun := fun e => ⟨fun q => e.1 q, good_of_cadlag e.2⟩
      invFun := fun x => ⟨path D x.1, isCadlag_path hD x.2⟩
      left_inv := fun e => Subtype.ext (path_restrict hD e.2)
      right_inv := fun x => Subtype.ext (funext fun q => path_apply hD x.2 q)
      measurable_toFun := by
        refine Measurable.subtype_mk (measurable_pi_iff.2 fun q => ?_)
        have h : Measurable fun e : {e : ℝ≥0 → E // IsCadlag e} => e.1 := measurable_subtype_coe
        exact measurable_pi_iff.1 h (q : ℝ≥0)
      measurable_invFun := Measurable.subtype_mk (measurable_pi_iff.2 hinv) }

end MoT.Pf.CadPathBorel
