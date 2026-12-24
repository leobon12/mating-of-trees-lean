import MoT.Pf.S21_F1a
import MoT.Pf.S21_F2o
import IGBlueprint.Lib.N36_2FinSyn
import MoT.Pf.S18_main

/-!
# 21.F2: the irregular points of the cuts lie in a countable union of compact totally disconnected sets

A reduction: it rests on the anchor `MoT.Sfc.lemma18_1` and on `MoT.walk_local_arc`.

Every irregular point which is neither a tip nor a merger point is visited by a walk at a parameter of an interval of
injectivity, and by a walk (the same or another one) at a parameter of a second such interval. The parameters of the first
interval at which this happens form a compact set which has no length, by `GoodWalks`, hence contains no interval, since the
common length has full support.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Sfc

namespace MoT.Pf.S21_F2

/-! ### Curves -/

private lemma run_eq (A : Curve) (t : ℝ) : A.run t = A.rep (projIcc 0 1 zero_le_one t) := by
  unfold Curve.run
  split_ifs with h h'
  · rw [projIcc_of_mem _ h]
  · rw [projIcc_of_le_left _ h'.le]; rfl
  · have : (1 : ℝ) ≤ t := by
      rcases le_or_gt t 1 with h1 | h1
      · exact absurd ⟨not_lt.1 h', h1⟩ h
      · exact h1.le
    rw [projIcc_of_right_le _ this]; rfl

private lemma continuous_run (A : Curve) : Continuous A.run := by
  rw [show A.run = fun t => A.rep (projIcc 0 1 zero_le_one t) from funext (run_eq A)]
  exact A.rep.continuous.comp continuous_projIcc

/-! ### Sets covered by countably many compact totally disconnected sets -/

private def Cov (X : Set ℂ) : Prop :=
  ∃ 𝒮 : Set (Set ℂ), 𝒮.Countable ∧ (∀ E ∈ 𝒮, IsCompact E ∧ IsTotallyDisconnected E) ∧ X ⊆ ⋃₀ 𝒮

private lemma cov_of {X E : Set ℂ} (hc : IsCompact E) (ht : IsTotallyDisconnected E) (h : X ⊆ E) : Cov X :=
  ⟨{E}, countable_singleton _, fun F hF => by rw [mem_singleton_iff.1 hF]; exact ⟨hc, ht⟩, by simpa using h⟩

private lemma cov_mono {X Y : Set ℂ} (h : Cov Y) (hXY : X ⊆ Y) : Cov X := by
  obtain ⟨𝒮, hc, h𝒮, hY⟩ := h
  exact ⟨𝒮, hc, h𝒮, hXY.trans hY⟩

private lemma cov_iUnion {ι : Type} {s : Set ι} (hs : s.Countable) {X : ι → Set ℂ} (h : ∀ i ∈ s, Cov (X i)) :
    Cov (⋃ i ∈ s, X i) := by
  choose 𝒮 hc h𝒮 hX using h
  have : Countable s := hs.to_subtype
  refine ⟨⋃ i : s, 𝒮 i i.2, countable_iUnion fun i => hc i i.2, ?_, iUnion₂_subset fun i hi p hp => ?_⟩
  · intro E hE
    obtain ⟨i, hE⟩ := mem_iUnion.1 hE
    exact h𝒮 i i.2 E hE
  · obtain ⟨E, hE, hpE⟩ := hX i hi hp
    exact ⟨E, mem_iUnion.2 ⟨⟨i, hi⟩, hE⟩, hpE⟩

private lemma cov_countable {X : Set ℂ} (h : X.Countable) : Cov X :=
  cov_mono (cov_iUnion h (X := fun p => {p}) fun _ _ =>
    cov_of isCompact_singleton isTotallyDisconnected_singleton Subset.rfl) fun _ hp => mem_biUnion hp rfl

private lemma cov_union {X Y : Set ℂ} (hX : Cov X) (hY : Cov Y) : Cov (X ∪ Y) := by
  refine cov_mono (cov_iUnion (s := (univ : Set Bool)) countable_univ (X := fun b => cond b X Y)
    fun b _ => by cases b <;> assumption) (union_subset (fun p hp => ?_) fun p hp => ?_)
  · exact mem_biUnion (mem_univ true) hp
  · exact mem_biUnion (mem_univ false) hp

private lemma cov_seq {X : Set ℂ} (h : Cov X) :
    ∃ E : ℕ → Set ℂ, (∀ m, IsCompact (E m) ∧ IsTotallyDisconnected (E m)) ∧ X ⊆ ⋃ m, E m := by
  obtain ⟨𝒮, hc, h𝒮, hX⟩ := h
  obtain ⟨E, hE⟩ := (hc.insert ∅).exists_eq_range (insert_nonempty _ _)
  refine ⟨E, fun m => ?_, ?_⟩
  · have hm : E m ∈ insert ∅ 𝒮 := hE ▸ mem_range_self m
    rcases mem_insert_iff.1 hm with h0 | h0
    · rw [h0]; exact ⟨isCompact_empty, isTotallyDisconnected_empty⟩
    · exact h𝒮 _ h0
  · rw [← sUnion_range, ← hE]
    exact hX.trans (sUnion_mono (subset_insert _ _))

/-! ### A compact set of parameters without an interval -/

private lemma td_image {f : ℝ → Sph} (hf : Continuous f) {K : Set ℝ} (hK : IsCompact K) (hinj : InjOn f K)
    (h0 : ∀ u v, u < v → ¬ Ioo u v ⊆ K) : IsTotallyDisconnected (f '' K) := by
  have hKt : IsTotallyDisconnected K := by
    intro t ht htc x hx y hy
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact h0 x y h ((Ioo_subset_Icc_self.trans (htc.Icc_subset hx hy)).trans ht)
    · exact h0 y x h ((Ioo_subset_Icc_self.trans (htc.Icc_subset hy hx)).trans ht)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 hKt
  have hc : Continuous (Equiv.Set.imageOfInjOn f K hinj) :=
    (hf.comp continuous_subtype_val).subtype_mk _
  have := (hc.homeoOfEquivCompactToT2).totallyDisconnectedSpace
  exact totallyDisconnectedSpace_subtype_iff.1 this

private lemma cov_param {A : Curve} (hA : A.times pole = {1}) {K : Set ℝ} (hK : IsCompact K) (hinj : InjOn A.run K)
    (h0 : ∀ u v, u < v → ¬ Ioo u v ⊆ K) (h1 : K ⊆ Ioo 0 1) {X : Set ℂ} (hX : ∀ p ∈ X, ∃ a ∈ K, A.run a = pt p) :
    Cov X := by
  have hsub : A.run '' K ⊆ range pt := by
    rintro x ⟨a, ha, rfl⟩
    refine OnePoint.ne_infty_iff_exists.1 fun hc => ?_
    have h2 : a ∈ A.times pole := ⟨⟨(h1 ha).1.le, (h1 ha).2.le⟩, hc⟩
    rw [hA, mem_singleton_iff] at h2
    exact (h1 ha).2.ne h2
  have hc : IsCompact (pt ⁻¹' (A.run '' K)) :=
    OnePoint.isOpenEmbedding_coe.isInducing.isCompact_preimage' (hK.image (continuous_run A)) hsub
  refine cov_of hc (fun t ht htc x hx y hy => ?_) fun p hp => ?_
  · have h2 := td_image (continuous_run A) hK hinj h0 (pt '' t) (image_subset_iff.2 ht)
      (htc.image _ OnePoint.continuous_coe.continuousOn)
    exact OnePoint.coe_injective (h2 (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  · obtain ⟨a, ha, h⟩ := hX p hp
    exact ⟨a, ha, h⟩

/-! ### Intervals of injectivity -/

/-- The rational intervals in `(0, 1)` on which the walk is injective. -/
private def Inj (A : Curve) (q : ℚ × ℚ) : Prop := 0 < (q.1 : ℝ) ∧ (q.2 : ℝ) < 1 ∧ InjOn A.run (Icc (q.1 : ℝ) q.2)

private def I (q : ℚ × ℚ) : Set ℝ := Icc (q.1 : ℝ) q.2

private lemma exists_inj {A : Curve}
    (hl : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn A.run (Icc (a - d) (a + d)))
    {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) {e : ℝ} (he : 0 < e) : ∃ q, Inj A q ∧ a ∈ I q ∧ I q ⊆ Icc (a - e) (a + e) := by
  obtain ⟨d, hd, hinj⟩ := hl a ha
  set r := min (min d e) (min (a / 2) ((1 - a) / 2)) with hr
  have hr0 : 0 < r := lt_min (lt_min hd he) (lt_min (by linarith [ha.1]) (by linarith [ha.2]))
  have hrd : r ≤ d := (min_le_left _ _).trans (min_le_left _ _)
  have hre : r ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  have hra : r ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hr1 : r ≤ (1 - a) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨u, hu, hu'⟩ := exists_rat_btwn (show a - r < a by linarith)
  obtain ⟨v, hv, hv'⟩ := exists_rat_btwn (show a < a + r by linarith)
  refine ⟨(u, v), ⟨by linarith [ha.1], by linarith [ha.2], ?_⟩, ⟨hu'.le, hv.le⟩,
    Icc_subset_Icc (by linarith) (by linarith)⟩
  exact hinj.mono (Icc_subset_Icc (by linarith) (by linarith))

/-- The points visited at a parameter of `I q` which the walk `B` visits at a parameter of `I r` are covered, if the
parameters of `I q` with this property have no length. -/
private lemma cov_meet {A B : Curve} (hA : A.times pole = {1}) {q r : ℚ × ℚ} (hq : Inj A q) (ν : Measure ℝ)
    (hfull : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) {N : Set ℝ} (hN : ν N = 0)
    (hsub : ∀ a ∈ I q, A.run a ∈ B.run '' I r → a ∈ N) :
    Cov {p | ∃ a ∈ I q, ∃ b ∈ I r, A.run a = pt p ∧ B.run b = pt p} := by
  set K := I q ∩ A.run ⁻¹' (B.run '' I r) with hK
  have hKc : IsCompact K :=
    isCompact_Icc.inter_right ((isCompact_Icc.image (continuous_run B)).isClosed.preimage (continuous_run A))
  refine cov_param hA hKc (hq.2.2.mono inter_subset_left) (fun u v huv h => ?_) (fun a ha => ?_) ?_
  · have h2 := (isClosed_Icc.closure_subset_iff (s := Ioo u v)).2 (h.trans inter_subset_left)
    rw [closure_Ioo huv.ne] at h2
    have hu : (0 : ℝ) ≤ u := hq.1.le.trans (h2 (left_mem_Icc.2 huv.le)).1
    have hv : v ≤ 1 := (h2 (right_mem_Icc.2 huv.le)).2.trans hq.2.1.le
    exact (hfull u v hu huv hv).ne' (measure_mono_null (fun a ha => hsub a (h ha).1 (h ha).2) hN)
  · exact ⟨hq.1.trans_le ha.1.1, ha.1.2.trans_lt hq.2.1⟩
  · rintro p ⟨a, ha, b, hb, hpa, hpb⟩
    exact ⟨a, ⟨ha, b, hb, hpb.trans hpa.symm⟩, hpa⟩

private lemma I_unit {A : Curve} {q : ℚ × ℚ} (hq : Inj A q) : I q ⊆ unitInterval :=
  fun _ ha => ⟨(hq.1.trans_le ha.1).le, (ha.2.trans_lt hq.2.1).le⟩

/-! ### The tails of two merged walks -/

private lemma nc_part {A : Curve} (hl : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn A.run (Icc (a - d) (a + d)))
    {m : ℝ} (hm : m ∈ Ioo (0 : ℝ) 1) : IGBlueprint.Lib.N36_2Fin.NC fun s => A.run (m + (1 - m) * s) := by
  intro a ha b hb hab
  have h1m : 0 < 1 - m := sub_pos.2 hm.2
  set w := (a + b) / 2 with hw
  have hx : m + (1 - m) * w ∈ Ioo (0 : ℝ) 1 := by
    have hw0 : 0 < w := by rw [hw]; linarith [ha.1]
    have hw1 : w < 1 := by rw [hw]; linarith [hb.2]
    constructor
    · exact add_pos hm.1 (mul_pos h1m hw0)
    · have := mul_lt_mul_of_pos_left hw1 h1m
      linarith
  obtain ⟨d, hd, hinj⟩ := hl _ hx
  set e := min d ((1 - m) * ((b - a) / 2)) with he
  have he0 : 0 < e := lt_min hd (mul_pos h1m (by linarith))
  set v := w + e / (1 - m) with hv
  have hvw : w < v := by rw [hv]; linarith [div_pos he0 h1m]
  have hvb : v ≤ b := by
    have : e / (1 - m) ≤ (b - a) / 2 := by
      rw [div_le_iff₀ h1m, mul_comm]; exact min_le_right _ _
    rw [hv, hw]; linarith
  have hmv : m + (1 - m) * v = m + (1 - m) * w + e := by
    rw [hv, mul_add, mul_div_cancel₀ _ h1m.ne', add_assoc]
  have hne : A.run (m + (1 - m) * w) ≠ A.run (m + (1 - m) * v) := by
    intro h
    have := hinj ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith [min_le_left d ((1 - m) * ((b - a) / 2))]⟩ h
    linarith
  have haw : a ≤ w := by rw [hw]; linarith
  by_cases h : A.run (m + (1 - m) * w) = A.run (m + (1 - m) * a)
  · exact ⟨v, ⟨haw.trans hvw.le, hvb⟩, fun h' => hne (h.trans h'.symm)⟩
  · exact ⟨w, ⟨haw, by rw [hw]; linarith⟩, h⟩

private lemma ofFun_eq_of_clock {F G : ℝ → Sph} (hF : Continuous F) (hG : Continuous G)
    (e : unitInterval ≃o unitInterval) (h : ∀ t : unitInterval, F t = G (e t)) : Curve.ofFun F = Curve.ofFun G := by
  obtain ⟨p, hp, h1⟩ := IGBlueprint.Lib.N36_2Fin.exists_raw hF.continuousOn
  obtain ⟨q, hq, h2⟩ := IGBlueprint.Lib.N36_2Fin.exists_raw hG.continuousOn
  rw [h1, h2]
  exact Quot.sound (IGBlueprint.Lib.N1_2.matchCost_eq_zero_of e fun u => by rw [hp, hq, h])

/-- Past a tail pair, every time of the first walk has a partner. -/
private lemma tail_partner {A B : Curve}
    (hlA : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn A.run (Icc (a - d) (a + d)))
    (hlB : ∀ a ∈ Ioo (0 : ℝ) 1, ∃ d : ℝ, 0 < d ∧ InjOn B.run (Icc (a - d) (a + d)))
    {m : ℝ × ℝ} (hm : m ∈ A.tailPairs B) {a : ℝ} (ham : m.1 < a) (ha1 : a < 1) :
    ∃ b ∈ Ioo (0 : ℝ) 1, B.run b = A.run a ∧ (a, b) ∈ A.tailPairs B := by
  obtain ⟨hm1, hm2, heq⟩ := hm
  set F := fun s => A.run (m.1 + (1 - m.1) * s) with hF
  set G := fun s => B.run (m.2 + (1 - m.2) * s) with hG
  have hFc : Continuous F := (continuous_run A).comp (by fun_prop)
  have hGc : Continuous G := (continuous_run B).comp (by fun_prop)
  obtain ⟨e, he⟩ := IGBlueprint.Lib.N36_2Fin.same_clock hFc.continuousOn hGc.continuousOn
    (nc_part hlA hm1) (nc_part hlB hm2) heq
  have h1m1 : 0 < 1 - m.1 := sub_pos.2 hm1.2
  have h1m2 : 0 < 1 - m.2 := sub_pos.2 hm2.2
  set u := (a - m.1) / (1 - m.1) with hu
  have hu0 : 0 < u := div_pos (sub_pos.2 ham) h1m1
  have hu1 : u < 1 := by rw [hu, div_lt_one h1m1]; linarith
  have hua : m.1 + (1 - m.1) * u = a := by rw [hu, mul_div_cancel₀ _ h1m1.ne']; ring
  set U : unitInterval := ⟨u, hu0.le, hu1.le⟩ with hU
  set v : ℝ := (e U : ℝ) with hv
  have e0 : e ⊥ = ⊥ := e.map_bot
  have e1 : e ⊤ = ⊤ := e.map_top
  have hv0 : 0 < v := by
    have h := e.strictMono (show (⊥ : unitInterval) < U from hu0)
    rw [e0] at h
    exact h
  have hv1 : v < 1 := by
    have h := e.strictMono (show U < (⊤ : unitInterval) from hu1)
    rw [e1] at h
    exact h
  set b := m.2 + (1 - m.2) * v with hb
  have hb1 : b < 1 := by
    have := mul_lt_mul_of_pos_left hv1 h1m2
    rw [hb]; linarith
  have hb0 : 0 < b := add_pos hm2.1 (mul_pos h1m2 hv0)
  have hab : B.run b = A.run a := by
    have h := he U
    simp only [hF, hG] at h
    rw [hb, hv, ← h, hU, hua]
  refine ⟨b, ⟨hb0, hb1⟩, hab, ⟨hm1.1.trans ham, ha1⟩, ⟨hb0, hb1⟩, ?_⟩
  -- the tails from `a` and from `b` differ by the clock `e` restricted and rescaled
  have h1u : 0 < 1 - u := sub_pos.2 hu1
  have h1v : 0 < 1 - v := sub_pos.2 hv1
  have hmem : ∀ s : unitInterval, u + (1 - u) * s ∈ unitInterval := fun s => by
    have h1 := mul_nonneg h1u.le s.2.1
    have h2 := mul_le_mul_of_nonneg_left s.2.2 h1u.le
    exact ⟨by linarith, by linarith⟩
  have hge : ∀ s : unitInterval, v ≤ e ⟨_, hmem s⟩ := fun s =>
    e.monotone (show U ≤ ⟨_, hmem s⟩ from le_add_of_nonneg_right (mul_nonneg h1u.le s.2.1))
  have hphi : ∀ s : unitInterval, ((e ⟨_, hmem s⟩ : ℝ) - v) / (1 - v) ∈ unitInterval := fun s =>
    ⟨div_nonneg (sub_nonneg.2 (hge s)) h1v.le,
      (div_le_one h1v).2 (sub_le_sub_right (e ⟨_, hmem s⟩).2.2 _)⟩
  set φ : unitInterval → unitInterval := fun s => ⟨_, hphi s⟩ with hφ
  have hmono : StrictMono φ := fun s s' hss => by
    have : (⟨_, hmem s⟩ : unitInterval) < ⟨_, hmem s'⟩ :=
      add_lt_add_right (mul_lt_mul_of_pos_left (show (s : ℝ) < s' from hss) h1u) u
    exact div_lt_div_of_pos_right (sub_lt_sub_right (show (e ⟨_, hmem s⟩ : ℝ) < e ⟨_, hmem s'⟩ from
      e.strictMono this) _) h1v
  have hsurj : Function.Surjective φ := fun y => by
    have hy : v + (1 - v) * y ∈ unitInterval := by
      have h1 := mul_nonneg h1v.le y.2.1
      have h2 := mul_le_mul_of_nonneg_left y.2.2 h1v.le
      exact ⟨by linarith, by linarith⟩
    set x := e.symm ⟨_, hy⟩ with hx
    have hex : e x = ⟨_, hy⟩ := e.apply_symm_apply _
    have hux : u ≤ x := by
      have : U ≤ x := by
        rw [hx, e.le_symm_apply]
        exact le_add_of_nonneg_right (mul_nonneg h1v.le y.2.1)
      exact this
    have hs : ((x : ℝ) - u) / (1 - u) ∈ unitInterval :=
      ⟨div_nonneg (sub_nonneg.2 hux) h1u.le, (div_le_one h1u).2 (sub_le_sub_right x.2.2 _)⟩
    refine ⟨⟨_, hs⟩, Subtype.ext ?_⟩
    have hxx : (⟨_, hmem ⟨_, hs⟩⟩ : unitInterval) = x := Subtype.ext (by
      change u + (1 - u) * (((x : ℝ) - u) / (1 - u)) = x
      rw [mul_div_cancel₀ _ h1u.ne']; ring)
    change ((e ⟨_, hmem ⟨_, hs⟩⟩ : ℝ) - v) / (1 - v) = y
    rw [hxx, hex]
    change (v + (1 - v) * y - v) / (1 - v) = y
    rw [add_sub_cancel_left, mul_div_cancel_left₀ _ h1v.ne']
  refine ofFun_eq_of_clock ((continuous_run A).comp (by fun_prop)) ((continuous_run B).comp (by fun_prop))
    (hmono.orderIsoOfSurjective _ hsurj) fun s => ?_
  change A.run (a + (1 - a) * s) = B.run (b + (1 - b) * (((e ⟨_, hmem s⟩ : ℝ) - v) / (1 - v)))
  have h1 : a + (1 - a) * s = m.1 + (1 - m.1) * (u + (1 - u) * s) := by rw [← hua]; ring
  have h2 : b + (1 - b) * (((e ⟨_, hmem s⟩ : ℝ) - v) / (1 - v)) = m.2 + (1 - m.2) * (e ⟨_, hmem s⟩ : ℝ) := by
    have h3 : 1 - b = (1 - m.2) * (1 - v) := by rw [hb]; ring
    rw [h3, mul_assoc, mul_div_cancel₀ _ h1v.ne', hb]; ring
  rw [h1, h2]
  exact he ⟨_, hmem s⟩

/-! ### The deterministic statement -/

/-- The tips, the repeated visits, the points of both colours and the points of two walks of one colour up to their merger. -/
private def irregularPoints (γ : ℝ) (c : Contour) (T : Set ℝ) : Set ℂ :=
  c.η '' T ∪
  {p | ∃ t ∈ T, ∃ i, pt p ∈ (walk (γ ^ 2) c t i).multiple} ∪
  {p | ∃ s ∈ T, ∃ t ∈ T, ∃ i, pt p ∈ (walk (γ ^ 2) c s i).trace ∧ pt p ∈ (walk (γ ^ 2) c t i.opp).trace} ∪
  {p | ∃ s ∈ T, ∃ t ∈ T, s ≠ t ∧ ∃ i, let A := walk (γ ^ 2) c s i; let B := walk (γ ^ 2) c t i
    pt p ∈ A.run '' Ioc 0 (A.merger B).1 ∧ pt p ∈ B.trace}

/-- A point of a cut outside this set is regular. -/
private lemma regular_of (γ : ℝ) (h : PlaneField) (c : Contour) (S : Set ℝ) (hG : GoodWalks γ h c S)
    (hl : ∀ t ∈ S, ∀ i, ∀ a ∈ Ioo (0 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) c t i).run (Icc (a - d) (a + d)))
    {m : ℕ} {t : Fin m → ℝ} (ht : StrictMono t) (hS : ∀ j, t j ∈ S) {p : ℂ} (hp : p ∈ allCuts c t)
    (hn : p ∉ irregularPoints γ c S) : IsRegularPoint (γ ^ 2) c t p := by
  have htip : ∀ s ∈ S, p ≠ c.η s := fun s hs h => hn (Or.inl (Or.inl (Or.inl ⟨s, hs, h.symm⟩)))
  obtain ⟨j₀, hj₀⟩ := mem_iUnion.1 hp
  rw [hG.frontier _ (hS j₀)] at hj₀
  obtain ⟨i, hi⟩ : ∃ i : Side, pt p ∈ (walk (γ ^ 2) c (t j₀) i).trace := by
    rcases hj₀ with h | h
    · exact ⟨.left, h⟩
    · exact ⟨.right, h⟩
  have hsub : ∀ j, ((walk (γ ^ 2) c (t j) i).times (pt p)).Subsingleton := fun j a ha b hb => by
    by_contra hab
    exact hn (Or.inl (Or.inl (Or.inr ⟨t j, hS j, i, one_lt_encard_iff.2 ⟨a, b, ha, hb, hab⟩⟩)))
  refine ⟨hp, fun j => htip _ (hS j), i, fun j h => hn (Or.inl (Or.inr ⟨t j₀, hS j₀, t j, hS j, i, hi, h⟩)), hsub,
    fun j l hjl a ha b hb => ?_⟩
  have hst : t j ≠ t l := fun h => hjl (ht.injective h)
  set A := walk (γ ^ 2) c (t j) i with hA
  set B := walk (γ ^ 2) c (t l) i with hB
  have ha0 : 0 < a := ha.1.1.lt_of_ne fun h0 => by
    have h1 : A.run 0 = pt (c.η (t j)) := (hG.ends _ (hS j) i).1
    have h2 := ha.2
    rw [← h0, h1] at h2
    exact htip _ (hS j) (OnePoint.coe_injective h2).symm
  have ha1 : a < 1 := ha.1.2.lt_of_ne fun h0 => by
    have h1 : A.run 1 = pole := (hG.ends _ (hS j) i).2.1
    have h2 := ha.2
    rw [h0, h1] at h2
    exact OnePoint.infty_ne_coe p h2
  have ham : (A.merger B).1 < a := by
    by_contra hc
    exact hn (Or.inr ⟨t j, hS j, t l, hS l, hst, i, ⟨a, ⟨ha0, not_lt.1 hc⟩, ha.2⟩, ⟨b, hb.1, hb.2⟩⟩)
  have hmer : A.merger B ∈ A.tailPairs B := (hG.merge _ (hS j) _ (hS l) hst i).1
  obtain ⟨b', hb', hbr, htail⟩ := tail_partner (hl _ (hS j) i) (hl _ (hS l) i) hmer ham ha1
  have : b' = b := hsub l ⟨⟨hb'.1.le, hb'.2.le⟩, hbr.trans ha.2⟩ hb
  exact ⟨this ▸ htail, ham⟩

private theorem cov_irregular (γ : ℝ) (h : PlaneField) (c : Contour) (S : Set ℝ) (hG : GoodWalks γ h c S)
    (hS : S.Countable)
    (hl : ∀ t ∈ S, ∀ i, ∀ a ∈ Ioo (0 : ℝ) 1,
      ∃ d : ℝ, 0 < d ∧ InjOn (walk (γ ^ 2) c t i).run (Icc (a - d) (a + d))) :
    Cov (irregularPoints γ c S) := by
  have htips : Cov (c.η '' S) := cov_countable (hS.image _)
  have hsides : (univ : Set Side).Countable :=
    (toFinite ({Side.left, Side.right} : Set Side)).countable.mono fun i _ => by cases i <;> simp
  have hQ : (univ : Set ((ℚ × ℚ) × (ℚ × ℚ))).Countable := countable_univ
  -- a point of a walk is a tip or is visited inside `(0, 1)`
  have visit : ∀ t ∈ S, ∀ i, ∀ a ∈ unitInterval, ∀ p, (walk (γ ^ 2) c t i).run a = pt p →
      p ∈ c.η '' S ∨ a ∈ Ioo (0 : ℝ) 1 := by
    intro t ht i a ha p hp
    rcases ha.1.eq_or_lt with h0 | h0
    · refine Or.inl ⟨t, ht, ?_⟩
      have h1 : (walk (γ ^ 2) c t i).run 0 = pt (c.η t) := (hG.ends t ht i).1
      rw [← h0, h1] at hp
      exact OnePoint.coe_injective hp
    · refine Or.inr ⟨h0, ha.2.lt_of_ne fun h1 => ?_⟩
      have h2 : (walk (γ ^ 2) c t i).run 1 = pole := (hG.ends t ht i).2.1
      rw [h1, h2] at hp
      exact OnePoint.infty_ne_coe p hp
  refine cov_union (cov_union (cov_union htips ?_) ?_) ?_
  · -- repeated visits of one walk
    refine cov_mono (cov_union htips (cov_iUnion ((hS.prod hsides).prod hQ) (X := fun x =>
      let A := walk (γ ^ 2) c x.1.1 x.1.2
      {p | Inj A x.2.1 ∧ Inj A x.2.2 ∧ Disjoint (I x.2.1) (I x.2.2) ∧
        ∃ a ∈ I x.2.1, ∃ b ∈ I x.2.2, A.run a = pt p ∧ A.run b = pt p}) fun x hx => ?_)) fun p hp => ?_
    · obtain ⟨⟨t, i⟩, q, r⟩ := x
      have ht : t ∈ S := hx.1.1
      set A := walk (γ ^ 2) c t i with hA
      by_cases hc : Inj A q ∧ Inj A r ∧ Disjoint (I q) (I r)
      swap
      · exact cov_mono (cov_countable countable_empty) fun p hp => (hc ⟨hp.1, hp.2.1, hp.2.2.1⟩).elim
      obtain ⟨hq, hr, hd⟩ := hc
      refine cov_mono (cov_meet (A := A) (B := A) (q := q) (r := r) (hG.ends t ht i).2.2 hq _
        (hG.common t ht i).2.2.1 (hG.simple t ht i) fun a ha hm => ?_) fun p hp => hp.2.2.2
      obtain ⟨b, hb, hab⟩ := hm
      refine ⟨I_unit hq ha, ?_⟩
      refine one_lt_encard_iff.2 ⟨a, b, ⟨I_unit hq ha, rfl⟩, ⟨I_unit hr hb, hab⟩, ?_⟩
      rintro rfl
      exact disjoint_left.1 hd ha hb
    · obtain ⟨t, ht, i, hm⟩ := hp
      obtain ⟨a, b, ha, hb, hab⟩ := one_lt_encard_iff.1 hm
      rcases visit t ht i a ha.1 p ha.2 with h1 | h1
      · exact Or.inl h1
      rcases visit t ht i b hb.1 p hb.2 with h2 | h2
      · exact Or.inl h2
      refine Or.inr ?_
      have he : 0 < |a - b| / 3 := div_pos (abs_pos.2 (sub_ne_zero.2 hab)) three_pos
      obtain ⟨q, hq, haq, hqs⟩ := exists_inj (hl t ht i) h1 he
      obtain ⟨r, hr, hbr, hrs⟩ := exists_inj (hl t ht i) h2 he
      refine mem_biUnion (x := ((t, i), (q, r))) ⟨⟨ht, mem_univ _⟩, mem_univ _⟩
        ⟨hq, hr, disjoint_left.2 fun y hy hy' => ?_, a, haq, b, hbr, ha.2, hb.2⟩
      have h3 := hqs hy
      have h4 := hrs hy'
      have h5 : |a - b| ≤ 2 * (|a - b| / 3) :=
        abs_le.2 ⟨by linarith [h3.2, h4.1], by linarith [h3.1, h4.2]⟩
      linarith
  · -- both colours
    refine cov_mono (cov_union htips (cov_iUnion (((hS.prod hS).prod hsides).prod hQ) (X := fun x =>
      let A := walk (γ ^ 2) c x.1.1.1 x.1.2
      let B := walk (γ ^ 2) c x.1.1.2 x.1.2.opp
      {p | Inj A x.2.1 ∧ Inj B x.2.2 ∧ ∃ a ∈ I x.2.1, ∃ b ∈ I x.2.2, A.run a = pt p ∧ B.run b = pt p})
      fun x hx => ?_)) fun p hp => ?_
    · obtain ⟨⟨⟨s, t⟩, i⟩, q, r⟩ := x
      have hs : s ∈ S := hx.1.1.1
      have ht : t ∈ S := hx.1.1.2
      set A := walk (γ ^ 2) c s i with hA
      set B := walk (γ ^ 2) c t i.opp with hB
      by_cases hc : Inj A q ∧ Inj B r
      swap
      · exact cov_mono (cov_countable countable_empty) fun p hp => (hc ⟨hp.1, hp.2.1⟩).elim
      obtain ⟨hq, hr⟩ := hc
      refine cov_mono (cov_meet (A := A) (B := B) (q := q) (r := r) (hG.ends s hs i).2.2 hq _
        (hG.common s hs i).2.2.1 (hG.other s hs t ht i) fun a ha hm => ?_) fun p hp => hp.2.2
      obtain ⟨b, hb, hab⟩ := hm
      exact ⟨⟨hq.1.trans_le ha.1, ha.2.trans_lt hq.2.1⟩, b, I_unit hr hb, hab⟩
    · obtain ⟨s, hs, t, ht, i, ⟨a, ha, hpa⟩, b, hb, hpb⟩ := hp
      rcases visit s hs i a ha p hpa with h1 | h1
      · exact Or.inl h1
      rcases visit t ht i.opp b hb p hpb with h2 | h2
      · exact Or.inl h2
      refine Or.inr ?_
      obtain ⟨q, hq, haq, -⟩ := exists_inj (hl s hs i) h1 one_pos
      obtain ⟨r, hr, hbr, -⟩ := exists_inj (hl t ht i.opp) h2 one_pos
      exact mem_biUnion (x := (((s, t), i), (q, r))) ⟨⟨⟨hs, ht⟩, mem_univ _⟩, mem_univ _⟩
        ⟨hq, hr, a, haq, b, hbr, hpa, hpb⟩
  · -- one colour, up to the merger
    have hM : Cov (⋃ x ∈ (S ×ˢ S) ×ˢ (univ : Set Side),
        {p | pt p = (walk (γ ^ 2) c x.1.1 x.2).run ((walk (γ ^ 2) c x.1.1 x.2).merger
          (walk (γ ^ 2) c x.1.2 x.2)).1}) :=
      cov_iUnion ((hS.prod hS).prod hsides) fun x _ => cov_countable <|
        Set.Subsingleton.countable fun p hp p' hp' => OnePoint.coe_injective (hp.trans hp'.symm)
    refine cov_mono (cov_union (cov_union htips hM) (cov_iUnion (((hS.prod hS).prod hsides).prod hQ) (X := fun x =>
      let A := walk (γ ^ 2) c x.1.1.1 x.1.2
      let B := walk (γ ^ 2) c x.1.1.2 x.1.2
      {p | x.1.1.1 ≠ x.1.1.2 ∧ Inj A x.2.1 ∧ Inj B x.2.2 ∧ (x.2.1.2 : ℝ) < (A.merger B).1 ∧
        ∃ a ∈ I x.2.1, ∃ b ∈ I x.2.2, A.run a = pt p ∧ B.run b = pt p}) fun x hx => ?_)) fun p hp => ?_
    · obtain ⟨⟨⟨s, t⟩, i⟩, q, r⟩ := x
      have hs : s ∈ S := hx.1.1.1
      have ht : t ∈ S := hx.1.1.2
      set A := walk (γ ^ 2) c s i with hA
      set B := walk (γ ^ 2) c t i with hB
      by_cases hc : s ≠ t ∧ Inj A q ∧ Inj B r ∧ (q.2 : ℝ) < (A.merger B).1
      swap
      · exact cov_mono (cov_countable countable_empty)
          fun p hp => (hc ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1⟩).elim
      obtain ⟨hst, hq, hr, hm⟩ := hc
      refine cov_mono (cov_meet (A := A) (B := B) (q := q) (r := r) (hG.ends s hs i).2.2 hq _
        (hG.common s hs i).2.2.1 (hG.same s hs t ht hst i) fun a ha hab => ?_) fun p hp => hp.2.2.2.2
      obtain ⟨b, hb, hab⟩ := hab
      exact ⟨⟨hq.1.trans_le ha.1, ha.2.trans_lt hm⟩, b, I_unit hr hb, hab⟩
    · obtain ⟨s, hs, t, ht, hst, i, ⟨a, ha, hpa⟩, b, hb, hpb⟩ := hp
      rcases ha.2.eq_or_lt with h0 | h0
      · refine Or.inl (Or.inr (mem_biUnion (x := ((s, t), i)) ⟨⟨hs, ht⟩, mem_univ _⟩ ?_))
        exact h0 ▸ hpa.symm
      have ha1 : a < 1 := by
        have h1 : (walk (γ ^ 2) c s i).merger (walk (γ ^ 2) c t i) ∈
            (walk (γ ^ 2) c s i).tailPairs (walk (γ ^ 2) c t i) := (hG.merge s hs t ht hst i).1
        exact h0.trans h1.1.2
      rcases visit t ht i b hb p hpb with h2 | h2
      · exact Or.inl (Or.inl h2)
      refine Or.inr ?_
      have h1 : a ∈ Ioo (0 : ℝ) 1 := ⟨ha.1, ha1⟩
      have he := half_pos (sub_pos.2 h0)
      obtain ⟨q, hq, haq, hqs⟩ := exists_inj (hl s hs i) h1 he
      obtain ⟨r, hr, hbr, -⟩ := exists_inj (hl t ht i) h2 one_pos
      have h3 := (hqs (right_mem_Icc.2 (haq.1.trans haq.2))).2
      exact mem_biUnion (x := (((s, t), i), (q, r))) ⟨⟨⟨hs, ht⟩, mem_univ _⟩, mem_univ _⟩
        ⟨hst, hq, hr, by linarith, a, haq, b, hbr, hpa, hpb⟩

/-- **21.F2.** -/
theorem n21_F2 {Ω : Type} [MeasurableSpace Ω] (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField)
    (ξ : Ω → Contour) (hC : Coupled γ P h ξ) (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ) :
    let η := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ, ∃ E : ℕ → Set ℂ, (∀ m, IsCompact (E m) ∧ IsTotallyDisconnected (E m)) ∧
      ∀ (m : ℕ) (t : Fin m → ℝ), StrictMono t → (∀ j, t j ∈ markTimes (η x) z ∪ range T ∪ range s) →
        ∀ p ∈ allCuts (η x) t, ¬ IsRegularPoint (γ ^ 2) (η x) t p → p ∈ ⋃ i, E i := by
  intro η
  filter_upwards [(MoT.Pf.S18_main.lemma18_1 γ hγ P h ξ hC z T n).1, walk_local_arc γ hγ P h ξ hC z T n] with x hx hy
  filter_upwards [hx, hy] with s hG hl
  obtain ⟨E, hE, hsub⟩ := cov_seq (cov_irregular γ (h x) (η x) _ hG
    (((countable_range _).union (countable_range _)).union (countable_range _)) hl)
  refine ⟨E, hE, fun m t ht hS p hp hn => hsub ?_⟩
  by_contra hirr
  exact hn (regular_of γ (h x) (η x) _ hG hl ht hS hp hirr)

end MoT.Pf.S21_F2
