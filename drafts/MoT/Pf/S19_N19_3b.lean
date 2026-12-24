import MoT.Pf.S19_N19_3a
import IGBlueprint.Lib.CurveRepMeasurable

/-!
# `Fine` is a Borel property of a curve

A component of the interior of one side is a union of chains of small discs inside the side, so every
condition in `Good` is a countable combination of closed and open conditions.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric TopologicalSpace
open scoped unitInterval
open IGBlueprint MoT.Sfc IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S19_N19_3

attribute [local instance] sphMetric sph_secondCountable

local instance : BorelSpace Sph := ⟨rfl⟩

local instance : Finite Side :=
  Finite.of_injective (fun s : Side => decide (s = Side.left)) fun a b => by cases a <;> cases b <;> simp

/-! ### Chains of discs -/

/-- A countable family of discs which is a base of the plane. -/
def disc (q : ℕ × ℕ) : Set ℂ := ball (denseSeq ℂ q.1) (1 / (q.2 + 1))

theorem exists_disc {O : Set ℂ} (hO : IsOpen O) {z : ℂ} (hz : z ∈ O) : ∃ q, z ∈ disc q ∧ disc q ⊆ O := by
  obtain ⟨r, hr, hsub⟩ := isOpen_iff.1 hO z hz
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hr)
  have hm' : (0 : ℝ) < 1 / (m + 1) := by positivity
  obtain ⟨n, hn⟩ := (denseRange_denseSeq ℂ).exists_mem_open isOpen_ball ⟨z, mem_ball_self (x := z) hm'⟩
  refine ⟨(n, m), ?_, fun w hw => hsub ?_⟩
  · simp only [disc, mem_ball] at hn ⊢
    rwa [dist_comm]
  · simp only [disc, mem_ball] at hn hw ⊢
    have := dist_triangle w (denseSeq ℂ n) z
    linarith

theorem isOpen_disc (q : ℕ × ℕ) : IsOpen (disc q) := isOpen_ball

theorem preconnected_disc (q : ℕ × ℕ) : IsPreconnected (disc q) := (convex_ball _ _).isPreconnected

def Step (F : Set ℂ) (a b : ℕ × ℕ) : Prop := (disc a ∩ disc b).Nonempty ∧ disc b ⊆ F

def Reach (F : Set ℂ) : ℕ × ℕ → ℕ × ℕ → Prop := Relation.ReflTransGen (Step F)

theorem reach_subset {F : Set ℂ} {q : ℕ × ℕ} {x : ℂ} (hq : disc q ⊆ F) (hx : x ∈ disc q) {c : ℕ × ℕ}
    (h : Reach F q c) : disc c ⊆ connectedComponentIn (interior F) x := by
  induction h with
  | refl => exact (preconnected_disc q).subset_connectedComponentIn hx (interior_maximal hq (isOpen_disc q))
  | @tail b c _ hbc ih =>
    obtain ⟨⟨z, hzb, hzc⟩, hc⟩ := hbc
    rw [connectedComponentIn_eq (ih hzb)]
    exact (preconnected_disc c).subset_connectedComponentIn hzc (interior_maximal hc (isOpen_disc c))

theorem exists_reach {F : Set ℂ} {q : ℕ × ℕ} {x y : ℂ} (hq : disc q ⊆ F) (hx : x ∈ disc q)
    (hy : y ∈ connectedComponentIn (interior F) x) : ∃ c, Reach F q c ∧ y ∈ disc c := by
  set V := connectedComponentIn (interior F) x with hV
  set W := ⋃ c ∈ {c | Reach F q c}, disc c with hW
  have hVo : IsOpen V := isOpen_interior.connectedComponentIn
  have hxi : x ∈ interior F := interior_maximal hq (isOpen_disc q) hx
  have hsub : V ⊆ W := by
    refine (isPreconnected_connectedComponentIn (F := interior F) (x := x)).subset_left_of_subset_union
      (u := W) (v := ⋃ a ∈ {a | disc a ⊆ V ∧ Disjoint (disc a) W}, disc a)
      (isOpen_biUnion fun c _ => isOpen_disc c) (isOpen_biUnion fun a _ => isOpen_disc a)
      (disjoint_iUnion₂_right.2 fun a ha => ha.2.symm) (fun z hz => ?_)
      ⟨x, mem_connectedComponentIn hxi, mem_biUnion (x := q) Relation.ReflTransGen.refl hx⟩
    by_cases hzW : z ∈ W
    · exact Or.inl hzW
    obtain ⟨a, hza, haV⟩ := exists_disc hVo hz
    refine Or.inr (mem_biUnion (x := a) ⟨haV, ?_⟩ hza)
    refine Set.disjoint_left.2 fun w hwa hwW => hzW ?_
    obtain ⟨c, hc, hwc⟩ := mem_iUnion₂.1 hwW
    exact mem_biUnion (x := a) (hc.tail ⟨⟨w, hwc, hwa⟩, fun t ht => interior_subset
      (connectedComponentIn_subset _ _ (haV ht))⟩) hza
  obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 (hsub hy)
  exact ⟨c, hc, hyc⟩

/-! ### The times of one side -/

/-- The times of one side, run through by a parameter in `I`. -/
def lam (e : Side) (z v : I) : I := e.select (v * z) (σ (σ v * σ z))

theorem lam_mono (e : Side) (z : I) : Monotone (lam e z) := by
  intro v w h
  cases e
  · exact mul_le_mul_of_nonneg_right h z.2.1
  · exact unitInterval.symm_le_symm.2
      (mul_le_mul_of_nonneg_right (unitInterval.symm_le_symm.2 h) (σ z).2.1)

theorem continuous_lam (e : Side) : Continuous fun x : I × I => lam e x.1 x.2 := by
  cases e
  · show Continuous fun x : I × I => x.2 * x.1
    fun_prop
  · show Continuous fun x : I × I => σ (σ x.2 * σ x.1)
    fun_prop

theorem exists_mul {t z : I} (h : t ≤ z) : ∃ v : I, v * z = t := by
  rcases eq_or_lt_of_le z.2.1 with hz | hz
  · refine ⟨0, Subtype.ext ?_⟩
    have h' : (t : ℝ) ≤ z := h
    have := t.2.1
    push_cast
    linarith
  · exact ⟨⟨t / z, div_nonneg t.2.1 hz.le, (div_le_one hz).2 h⟩, Subtype.ext (div_mul_cancel₀ _ hz.ne')⟩

theorem range_lam (e : Side) (z : I) : range (lam e z) = sideSet e z := by
  cases e
  · refine Subset.antisymm ?_ fun t ht => exists_mul ht
    rintro _ ⟨v, rfl⟩
    exact unitInterval.mul_le_right
  · refine Subset.antisymm ?_ fun t ht => ?_
    · rintro _ ⟨v, rfl⟩
      show z ≤ σ (σ v * σ z)
      rw [unitInterval.le_symm_comm]
      exact unitInterval.mul_le_right
    · obtain ⟨v, hv⟩ := exists_mul (unitInterval.symm_le_symm.2 (show z ≤ t from ht))
      refine ⟨σ v, ?_⟩
      show σ (σ (σ v) * σ z) = t
      rw [unitInterval.symm_symm, hv, unitInterval.symm_symm]

theorem mem_cover {p : RawCurve} {e : Side} {w : ℂ} :
    w ∈ cover p e ↔ ∃ v, p (lam e (firstZero p) v) = pt w := by
  unfold cover
  rw [← range_lam, mem_preimage, ← range_comp]
  rfl

/-! ### Measurability -/

theorem continuous_pt : Continuous (pt : ℂ → Sph) := OnePoint.continuous_coe

theorem isOpen_pt {O : Set ℂ} (hO : IsOpen O) : IsOpen (pt '' O) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hO

theorem isClosed_ex (A : Set (RawCurve × I)) (hA : IsClosed A) : IsClosed {p : RawCurve | ∃ u, (p, u) ∈ A} := by
  have : {p : RawCurve | ∃ u, (p, u) ∈ A} = Prod.fst '' A := by
    ext p
    exact ⟨fun ⟨u, hu⟩ => ⟨(p, u), hu, rfl⟩, fun ⟨x, hx, h⟩ => ⟨x.2, h ▸ hx⟩⟩
  rw [this]
  exact isClosedMap_fst_of_compactSpace _ hA

theorem isClosed_zeroIn {K : Set I} (hK : IsClosed K) : IsClosed {p : RawCurve | ∃ u ∈ K, p u = pt 0} :=
  isClosed_ex {x : RawCurve × I | x.2 ∈ K ∧ x.1 x.2 = pt 0}
    ((hK.preimage continuous_snd).inter (isClosed_eq (by fun_prop) continuous_const))

theorem measurable_firstZero : Measurable firstZero := by
  refine measurable_of_Iic fun c => ?_
  have : firstZero ⁻¹' Iic c = {p : RawCurve | ∃ u ∈ Iic c, p u = pt 0} ∪ {_p : RawCurve | c = ⊤} := by
    ext p
    have hc : IsClosed {u : I | p u = pt 0} := isClosed_eq p.continuous continuous_const
    constructor
    · intro h
      rcases eq_empty_or_nonempty {u : I | p u = pt 0} with h0 | h0
      · refine Or.inr (top_le_iff.1 ?_)
        have : firstZero p = ⊤ := by rw [firstZero, h0, sInf_empty]
        exact this ▸ h
      · exact Or.inl ⟨firstZero p, h, hc.sInf_mem h0⟩
    · rintro (⟨u, hu, h0⟩ | h)
      · exact le_trans (sInf_le (show u ∈ {u : I | p u = pt 0} from h0)) hu
      · exact le_of_le_of_eq le_top h.symm
  rw [this]
  exact (isClosed_zeroIn isClosed_Iic).measurableSet.union (MeasurableSet.const _)

theorem measurable_at (e : Side) (v : I) : Measurable fun p : RawCurve => p (lam e (firstZero p) v) := by
  have h1 : Measurable fun x : RawCurve × I => x.1 x.2 :=
    (show Continuous fun x : RawCurve × I => x.1 x.2 by fun_prop).measurable
  have h2 : Measurable fun p : RawCurve => lam e (firstZero p) v :=
    ((continuous_lam e).comp (continuous_id.prodMk continuous_const)).measurable.comp measurable_firstZero
  exact h1.comp (measurable_id.prodMk h2)

theorem measurableSet_cover (e : Side) (w : ℂ) : MeasurableSet {p : RawCurve | w ∈ cover p e} := by
  have h : IsClosed {x : RawCurve × I | ∃ v, x.1 (lam e x.2 v) = pt w} := by
    have : {x : RawCurve × I | ∃ v, x.1 (lam e x.2 v) = pt w}
        = Prod.fst '' {y : (RawCurve × I) × I | y.1.1 (lam e y.1.2 y.2) = pt w} := by
      ext x
      exact ⟨fun ⟨v, hv⟩ => ⟨(x, v), hv, rfl⟩, fun ⟨y, hy, h⟩ => ⟨y.2, h ▸ hy⟩⟩
    rw [this]
    refine isClosedMap_fst_of_compactSpace _ (isClosed_eq ?_ continuous_const)
    have hl : Continuous fun y : (RawCurve × I) × I => lam e y.1.2 y.2 :=
      (continuous_lam e).comp (f := fun y : (RawCurve × I) × I => (y.1.2, y.2)) (by fun_prop)
    exact continuous_eval.comp (f := fun y : (RawCurve × I) × I => (y.1.1, lam e y.1.2 y.2))
      (by fun_prop)
  have e' : {p : RawCurve | w ∈ cover p e}
      = (fun p => (p, firstZero p)) ⁻¹' {x : RawCurve × I | ∃ v, x.1 (lam e x.2 v) = pt w} := by
    ext p
    exact mem_cover
  rw [e']
  exact (measurable_id.prodMk measurable_firstZero) h.measurableSet

theorem measurableSet_disc (e : Side) (q : ℕ × ℕ) : MeasurableSet {p : RawCurve | disc q ⊆ cover p e} := by
  have : {p : RawCurve | disc q ⊆ cover p e}
      = ⋂ k : ℕ, {p : RawCurve | denseSeq ℂ k ∈ disc q → denseSeq ℂ k ∈ cover p e} := by
    ext p
    rw [mem_iInter]
    refine ⟨fun h k hk => h hk, fun h => ?_⟩
    refine ((denseRange_denseSeq ℂ).open_subset_closure_inter (isOpen_disc q)).trans ?_
    refine closure_minimal ?_ (isClosed_cover p e)
    rintro _ ⟨hz, k, rfl⟩
    exact h k hz
  rw [this]
  refine MeasurableSet.iInter fun k => ?_
  by_cases hk : denseSeq ℂ k ∈ disc q
  · simpa [hk] using measurableSet_cover e _
  · simp [hk]

theorem measurableSet_reach (e : Side) (q c : ℕ × ℕ) : MeasurableSet {p : RawCurve | Reach (cover p e) q c} := by
  have hn : ∀ n : ℕ, ∀ c, MeasurableSet {p : RawCurve |
      Nat.rec (motive := fun _ => ℕ × ℕ → Prop) (fun c => q = c)
        (fun _ ih c => ∃ b, ih b ∧ Step (cover p e) b c) n c} := by
    intro n
    induction n with
    | zero => exact fun c => MeasurableSet.const _
    | succ n ih =>
      intro c
      have : ∀ b, MeasurableSet {p : RawCurve | Step (cover p e) b c} := fun b =>
        (MeasurableSet.const _).inter (measurableSet_disc e c)
      simp only [setOf_exists]
      exact MeasurableSet.iUnion fun b => (ih b).inter (this b)
  have : {p : RawCurve | Reach (cover p e) q c} = ⋃ n : ℕ, {p : RawCurve |
      Nat.rec (motive := fun _ => ℕ × ℕ → Prop) (fun c => q = c)
        (fun _ ih c => ∃ b, ih b ∧ Step (cover p e) b c) n c} := by
    ext p
    rw [mem_iUnion]
    constructor
    · intro h
      induction h with
      | refl => exact ⟨0, rfl⟩
      | @tail b c _ hbc ih =>
        obtain ⟨n, hn⟩ := ih
        exact ⟨n + 1, b, hn, hbc⟩
    · rintro ⟨n, h⟩
      induction n generalizing c with
      | zero => exact h ▸ Relation.ReflTransGen.refl
      | succ n ih =>
        obtain ⟨b, hb, hbc⟩ := h
        exact (ih b hb).tail hbc
  rw [this]
  exact MeasurableSet.iUnion fun n => hn n c

/-- The failure of `Good`, by countably many data. -/
def Bad (p : RawCurve) : Prop :=
  ∃ e : Side, ∃ i j k : ℕ, denseSeq I i < denseSeq I j ∧ denseSeq I j < denseSeq I k ∧
    ∃ q c a : ℕ × ℕ, disc q ⊆ cover p e ∧ Reach (cover p e) q c ∧
      p (lam e (firstZero p) (denseSeq I i)) ∈ pt '' disc q ∧
      p (lam e (firstZero p) (denseSeq I k)) ∈ pt '' disc c ∧
      p (lam e (firstZero p) (denseSeq I j)) ∈ pt '' disc a ∧
      ∀ b, Reach (cover p e) q b → Disjoint (disc b) (disc a)

theorem measurableSet_bad : MeasurableSet {p : RawCurve | Bad p} := by
  unfold Bad
  simp only [setOf_exists]
  refine MeasurableSet.iUnion fun e => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun j =>
    MeasurableSet.iUnion fun k => ?_
  have hat : ∀ (v : I) (q : ℕ × ℕ),
      MeasurableSet {p : RawCurve | p (lam e (firstZero p) v) ∈ pt '' disc q} := fun v q =>
    measurable_at e v (isOpen_pt (isOpen_disc q)).measurableSet
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter ?_)
  refine measurableSet_setOf.2 (Measurable.exists fun q => Measurable.exists fun c => Measurable.exists fun a => ?_)
  refine (measurableSet_setOf.1 (measurableSet_disc e q)).and ((measurableSet_setOf.1 (measurableSet_reach e q c)).and
    ((measurableSet_setOf.1 (hat _ q)).and ((measurableSet_setOf.1 (hat _ c)).and
      ((measurableSet_setOf.1 (hat _ a)).and (Measurable.forall fun b => ?_)))))
  refine measurableSet_setOf.1 ?_
  by_cases hb : Disjoint (disc b) (disc a)
  · simp [hb]
  · simpa [hb] using (measurableSet_setOf.1 (measurableSet_reach e q b)).not

theorem exists_three {O : Set (I × I × I)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ i j k : ℕ, (denseSeq I i, denseSeq I j, denseSeq I k) ∈ O := by
  have hd : DenseRange (Prod.map (denseSeq I) (Prod.map (denseSeq I) (denseSeq I))) :=
    (denseRange_denseSeq I).prodMap ((denseRange_denseSeq I).prodMap (denseRange_denseSeq I))
  obtain ⟨⟨i, j, k⟩, h⟩ := hd.exists_mem_open hO hne
  exact ⟨i, j, k, h⟩

theorem good_iff_not_bad (p : RawCurve) : Good p ↔ ¬Bad p := by
  constructor
  · rintro h ⟨e, i, j, k, hij, hjk, q, c, a, hq, hr, ⟨x, hx, hxp⟩, ⟨y, hy, hyp⟩, ⟨w, hw, hwp⟩, hd⟩
    have hmem : ∀ v, lam e (firstZero p) v ∈ sideSet e (firstZero p) := fun v =>
      range_lam e (firstZero p) ▸ mem_range_self v
    have hm := lam_mono e (firstZero p)
    have h1 := h e _ (hmem (denseSeq I i)) _ (hmem (denseSeq I k)) (lam e (firstZero p) (denseSeq I j))
      (Icc_subset_uIcc ⟨hm hij.le, hm hjk.le⟩) x y hxp.symm hyp.symm
      (reach_subset hq hx hr hy) w hwp.symm
    obtain ⟨z, hza, hzV⟩ := mem_closure_iff.1 h1 _ (isOpen_disc a) hw
    obtain ⟨b, hb, hzb⟩ := exists_reach hq hx hzV
    exact Set.disjoint_left.1 (hd b hb) hzb hza
  · intro h e a ha b hb s hs x y hx hy hxy w hw
    by_contra hwV
    apply h
    set V := connectedComponentIn (interior (cover p e)) x with hV
    have hVo : IsOpen V := isOpen_interior.connectedComponentIn
    have hxV : x ∈ V := mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩)
    set z := firstZero p with hz
    have hm := lam_mono e z
    rw [← range_lam] at ha hb
    obtain ⟨α, rfl⟩ := ha
    obtain ⟨β, rfl⟩ := hb
    have hsr : s ∈ range (lam e z) := by
      rw [range_lam]
      exact (ordConnected_sideSet e z).uIcc_subset (range_lam e z ▸ mem_range_self α)
        (range_lam e z ▸ mem_range_self β) hs
    obtain ⟨τ, rfl⟩ := hsr
    have hopen : IsOpen {v : I × I × I | v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧ p (lam e z v.1) ∈ pt '' V ∧
        p (lam e z v.2.1) ∈ pt '' (closure V)ᶜ ∧ p (lam e z v.2.2) ∈ pt '' V} := by
      have hc : ∀ f : I × I × I → I, Continuous f → Continuous fun v => p (lam e z (f v)) := fun f hf =>
        p.continuous.comp ((continuous_lam e).comp (f := fun v => (z, f v)) (continuous_const.prodMk hf))
      exact (isOpen_lt (by fun_prop) (by fun_prop)).inter ((isOpen_lt (by fun_prop) (by fun_prop)).inter
        (((isOpen_pt hVo).preimage (hc _ (by fun_prop))).inter
          (((isOpen_pt isClosed_closure.isOpen_compl).preimage (hc _ (by fun_prop))).inter
            ((isOpen_pt hVo).preimage (hc _ (by fun_prop))))))
    have hout : p (lam e z τ) ∈ pt '' (closure V)ᶜ := ⟨w, hwV, hw.symm⟩
    have hne : ∀ γ : I, p (lam e z γ) ∈ pt '' V → lam e z τ ≠ lam e z γ := by
      rintro γ ⟨v, hv, hvp⟩ h'
      rw [← h', hw] at hvp
      exact hwV (subset_closure (OnePoint.coe_injective hvp ▸ hv))
    have hain : p (lam e z α) ∈ pt '' V := ⟨x, hxV, hx.symm⟩
    have hbin : p (lam e z β) ∈ pt '' V := ⟨y, hxy, hy.symm⟩
    have hne3 : {v : I × I × I | v.1 < v.2.1 ∧ v.2.1 < v.2.2 ∧ p (lam e z v.1) ∈ pt '' V ∧
        p (lam e z v.2.1) ∈ pt '' (closure V)ᶜ ∧ p (lam e z v.2.2) ∈ pt '' V}.Nonempty := by
      have key : ∀ γ δ : I, p (lam e z γ) ∈ pt '' V → p (lam e z δ) ∈ pt '' V → lam e z γ ≤ lam e z τ →
          lam e z τ ≤ lam e z δ → γ < τ ∧ τ < δ := fun γ δ hγ hδ h1 h2 => by
        refine ⟨lt_of_not_ge fun h' => ?_, lt_of_not_ge fun h' => ?_⟩
        · exact hne γ hγ (le_antisymm (hm h') h1)
        · exact hne δ hδ (le_antisymm h2 (hm h'))
      rcases mem_uIcc.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · obtain ⟨k1, k2⟩ := key α β hain hbin h1 h2
        exact ⟨(α, τ, β), k1, k2, hain, hout, hbin⟩
      · obtain ⟨k1, k2⟩ := key β α hbin hain h1 h2
        exact ⟨(β, τ, α), k1, k2, hbin, hout, hain⟩
    obtain ⟨i, j, k, hij, hjk, ⟨x', hx', hxp⟩, ⟨w', hw', hwp⟩, ⟨y', hy', hyp⟩⟩ := exists_three hopen hne3
    have hVx : connectedComponentIn (interior (cover p e)) x' = V := (connectedComponentIn_eq hx').symm
    obtain ⟨q, hxq, hqV⟩ := exists_disc hVo hx'
    have hqF : disc q ⊆ cover p e := fun t ht =>
      interior_subset (connectedComponentIn_subset _ _ (hqV ht))
    obtain ⟨c, hc, hyc⟩ := exists_reach hqF hxq (hVx.symm ▸ hy')
    obtain ⟨a, hwa, haV⟩ := exists_disc isClosed_closure.isOpen_compl hw'
    refine ⟨e, i, j, k, hij, hjk, q, c, a, hqF, hc, ⟨x', hxq, hxp⟩, ⟨y', hyc, hyp⟩, ⟨w', hwa, hwp⟩,
      fun b hb => Set.disjoint_left.2 fun t htb hta => haV hta (subset_closure ?_)⟩
    exact hVx ▸ reach_subset hqF hxq hb htb

theorem measurableSet_oneVisit : MeasurableSet {p : RawCurve | OneVisit p} := by
  have : {p : RawCurve | OneVisit p} = ⋂ j : ℕ, ({p : RawCurve | p (denseSeq I j) = pt 0} ∪
      ({p : RawCurve | ∃ u ∈ Iic (denseSeq I j), p u = pt 0}ᶜ ∪
        {p : RawCurve | ∃ u ∈ Ici (denseSeq I j), p u = pt 0}ᶜ)) := by
    ext p
    rw [mem_iInter]
    constructor
    · intro h j
      by_cases h1 : ∃ u ∈ Iic (denseSeq I j), p u = pt 0
      · by_cases h2 : ∃ u ∈ Ici (denseSeq I j), p u = pt 0
        · obtain ⟨u, hu, hpu⟩ := h1
          obtain ⟨v, hv, hpv⟩ := h2
          exact Or.inl (Set.OrdConnected.out h hpu hpv ⟨hu, hv⟩)
        · exact Or.inr (Or.inr h2)
      · exact Or.inr (Or.inl h1)
    · intro h
      refine ⟨fun a ha b hb c hc => ?_⟩
      by_contra hcp
      set O : Set I := Ioo a b ∩ p ⁻¹' {pt 0}ᶜ with hO
      have hca : a < c := lt_of_le_of_ne hc.1 fun h' => hcp (h' ▸ ha)
      have hcb : c < b := lt_of_le_of_ne hc.2 fun h' => hcp (h'.symm ▸ hb)
      obtain ⟨j, hj⟩ := (denseRange_denseSeq I).exists_mem_open
        (isOpen_Ioo.inter (isClosed_singleton.isOpen_compl.preimage p.continuous) : IsOpen O)
        ⟨c, ⟨hca, hcb⟩, hcp⟩
      rcases h j with h1 | h1 | h1
      · exact hj.2 h1
      · exact h1 ⟨a, hj.1.1.le, ha⟩
      · exact h1 ⟨b, hj.1.2.le, hb⟩
  rw [this]
  refine MeasurableSet.iInter fun j => ?_
  refine (isClosed_eq (continuous_eval_const (denseSeq I j)) continuous_const).measurableSet.union ?_
  exact (isClosed_zeroIn isClosed_Iic).measurableSet.compl.union (isClosed_zeroIn isClosed_Ici).measurableSet.compl

theorem measurableSet_fine : MeasurableSet {p : RawCurve | Fine p} := by
  have : {p : RawCurve | Fine p} = {p : RawCurve | Bad p}ᶜ ∩ {p : RawCurve | OneVisit p} := by
    ext p
    exact and_congr_left' (good_iff_not_bad p)
  rw [this]
  exact measurableSet_bad.compl.inter measurableSet_oneVisit

theorem measurableSet_fine_rep : MeasurableSet {l : Curve | Fine l.rep} :=
  IGBlueprint.Lib.CurveRepMeasurable.measurable_rep measurableSet_fine

end MoT.Pf.S19_N19_3
