import MoT.Pf.S24_N2a
import MoT.Pf.S02_B6b

/-!
# Number 24.N2, second part: the clock as a measurable function of the path, and the scaling identity

`ℓ_t = Γ(1-β) lim δ^β #{gaps of length > δ before t}` (Lemma 2.1) is read off the path of `Z`. The occupation time before the
inverse clock at level `w` is then a measurable function `G w` of the path, and for the dilated path `u ↦ z(δ²u)/δ` it is
`δ^{-2} Leb {s ∈ near z δ : s ≤ T_{δ^{2β} w}}`.
-/

set_option autoImplicit false

noncomputable section

namespace MoT.Pf.S24_N2

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real
open MoT.Lev MoT.Sec24N2 MoT.Pf.S24_N1

/-! ## The number of long gaps, on the path space -/

/-- A dense sequence of times. -/
def dq : ℕ → ℝ≥0 := TopologicalSpace.denseSeq ℝ≥0

lemma exists_dq {a b : ℝ≥0} (h : a < b) : ∃ k, a < dq k ∧ dq k < b := by
  obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.2 h)
  exact ⟨k, hk⟩

/-- `dq k` lies in a gap of length `> δ` which closes before `t`. -/
def good (δ : ℝ) (t : ℝ≥0) (k : ℕ) : Set C(ℝ≥0, ℝ × ℝ) :=
  meets (dq k) t ∩ ⋃ i, ⋃ j, {_z | δ < (dq j : ℝ) - dq i} ∩ (meets (min (dq i) (dq k)) (max (dq j) (dq k)))ᶜ

/-- `dq k` is the first point of the sequence in such a gap. -/
def rep (δ : ℝ) (t : ℝ≥0) (k : ℕ) : Set C(ℝ≥0, ℝ × ℝ) :=
  good δ t k ∩ ⋂ j, ⋂ _h : j < k, (good δ t j)ᶜ ∪ meets (min (dq j) (dq k)) (max (dq j) (dq k))

lemma measurableSet_good (δ : ℝ) (t : ℝ≥0) (k : ℕ) : MeasurableSet (good δ t k) :=
  (isClosed_meets _ _).measurableSet.inter <| .iUnion fun _ => .iUnion fun _ =>
    (MeasurableSet.const _).inter (isClosed_meets _ _).measurableSet.compl

lemma measurableSet_rep (δ : ℝ) (t : ℝ≥0) (k : ℕ) : MeasurableSet (rep δ t k) :=
  (measurableSet_good δ t k).inter <| .iInter fun _ => .iInter fun _ =>
    (measurableSet_good _ _ _).compl.union (isClosed_meets _ _).measurableSet

/-- The number of such gaps. -/
def count (δ : ℝ) (t : ℝ≥0) (z : C(ℝ≥0, ℝ × ℝ)) : ℝ≥0∞ := ∑' k, (rep δ t k).indicator 1 z

lemma measurable_count (δ : ℝ) (t : ℝ≥0) : Measurable (count δ t) :=
  Measurable.tsum fun k => measurable_const.indicator (measurableSet_rep δ t k)

lemma isClosed_simMinC (z : C(ℝ≥0, ℝ × ℝ)) : IsClosed (simMin z) :=
  isClosed_record.preimage (continuous_const.prodMk continuous_id)

lemma zero_mem_simMin (z : ℝ≥0 → ℝ × ℝ) : (0 : ℝ≥0) ∈ simMin z := fun s hs => by
  rw [nonpos_iff_eq_zero.1 hs]; exact ⟨le_rfl, le_rfl⟩

lemma count_eq {z : C(ℝ≥0, ℝ × ℝ)} {δ : ℝ} (hδ : 0 < δ) (t : ℝ≥0) : count δ t z = gapCount (simMin z) δ t := by
  set F := simMin z with hF
  have hc : IsClosed F := isClosed_simMinC z
  have h0 : (0 : ℝ≥0) ∈ F := zero_mem_simMin z
  have hfree : ∀ a b : ℝ≥0, z ∉ meets a b ↔ ∀ y ∈ Icc a b, y ∉ F := fun a b => by
    change ¬ (F ∩ Icc a b).Nonempty ↔ _
    exact ⟨fun h y hy hyF => h ⟨y, hyF, hy⟩, fun h ⟨y, hyF, hy⟩ => h y hy hyF⟩
  set G : Set (ℝ≥0 × ℝ≥0) := {g | IsGap F g.1 g.2 ∧ g.2 ≤ t ∧ δ < (g.2 : ℝ) - g.1} with hG
  set R : Set ℕ := {k | z ∈ rep δ t k} with hR
  set φ : ℕ → ℝ≥0 × ℝ≥0 := fun k => (sSup (F ∩ Iic (dq k)), sInf (F ∩ Ici (dq k))) with hφ
  have hfin : G.Finite := MoT.Pf.S02_B6b.finite_gaps F hδ t
  -- the value of `φ` at a point of a gap
  have val : ∀ (k : ℕ) (a b : ℝ≥0), IsGap F a b → a < dq k → dq k < b → φ k = (a, b) := by
    intro k a b h hak hkb
    have h1 : IsGreatest (F ∩ Iic (dq k)) a := by
      refine ⟨⟨h.left, hak.le⟩, fun y hy => le_of_not_gt fun hay => ?_⟩
      exact h.empty y ⟨hay, lt_of_le_of_lt (mem_Iic.1 hy.2) hkb⟩ hy.1
    have h2 : IsLeast (F ∩ Ici (dq k)) b := by
      refine ⟨⟨h.right, hkb.le⟩, fun y hy => le_of_not_gt fun hyb => ?_⟩
      exact h.empty y ⟨lt_of_lt_of_le hak (mem_Ici.1 hy.2), hyb⟩ hy.1
    rw [hφ]; exact Prod.ext h1.csSup_eq h2.csInf_eq
  -- a representative lies in the gap `φ k`, which is long
  have mapsTo : ∀ k, z ∈ good δ t k → φ k ∈ G ∧ (φ k).1 < dq k ∧ dq k < (φ k).2 := by
    rintro k ⟨⟨y, hyF, hy⟩, hk⟩
    simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff] at hk
    obtain ⟨i, j, hij, hm⟩ := hk
    rw [hfree] at hm
    have hkF : dq k ∉ F := hm _ ⟨min_le_right _ _, le_max_right _ _⟩
    have hne1 : (F ∩ Iic (dq k)).Nonempty := ⟨0, h0, mem_Iic.2 zero_le⟩
    have hne2 : (F ∩ Ici (dq k)).Nonempty := ⟨y, hyF, hy.1⟩
    have ha : (φ k).1 ∈ F ∩ Iic (dq k) := (hc.inter isClosed_Iic).csSup_mem hne1 ⟨dq k, fun _ h => h.2⟩
    have hb : (φ k).2 ∈ F ∩ Ici (dq k) := (hc.inter isClosed_Ici).csInf_mem hne2 (OrderBot.bddBelow _)
    have hak : (φ k).1 < dq k := lt_of_le_of_ne ha.2 fun e => hkF (e ▸ ha.1)
    have hkb : dq k < (φ k).2 := lt_of_le_of_ne hb.2 fun e => hkF (e ▸ hb.1)
    have hgap : IsGap F (φ k).1 (φ k).2 := by
      refine ⟨hak.trans hkb, ha.1, hb.1, fun x hx hxF => ?_⟩
      rcases le_total x (dq k) with h | h
      · exact absurd (le_csSup ⟨dq k, fun _ h => h.2⟩ (show x ∈ F ∩ Iic (dq k) from ⟨hxF, h⟩)) (not_le.2 hx.1)
      · exact absurd (csInf_le (OrderBot.bddBelow _) (show x ∈ F ∩ Ici (dq k) from ⟨hxF, h⟩)) (not_le.2 hx.2)
    have hai : (φ k).1 < dq i := by
      refine lt_of_not_ge fun h => hm _ ⟨?_, ?_⟩ ha.1
      · exact (min_le_left _ _).trans h
      · exact ha.2.trans (le_max_right _ _)
    have hjb : dq j < (φ k).2 := by
      refine lt_of_not_ge fun h => hm _ ⟨?_, ?_⟩ hb.1
      · exact (min_le_right _ _).trans hb.2
      · exact h.trans (le_max_left _ _)
    refine ⟨⟨hgap, ?_, ?_⟩, hak, hkb⟩
    · exact (csInf_le (OrderBot.bddBelow _) (show y ∈ F ∩ Ici (dq k) from ⟨hyF, hy.1⟩)).trans hy.2
    · have h1 : ((φ k).1 : ℝ) < dq i := NNReal.coe_lt_coe.2 hai
      have h2 : (dq j : ℝ) < (φ k).2 := NNReal.coe_lt_coe.2 hjb
      linarith
  have bij : BijOn φ R G := by
    refine ⟨fun k hk => (mapsTo k hk.1).1, fun k hk k' hk' e => ?_, fun g hg => ?_⟩
    · by_contra hne
      wlog hlt : k' < k generalizing k k'
      · exact this k' hk' k hk e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hlt) hne)
      have h1 := mapsTo k hk.1
      have h2 := mapsTo k' hk'.1
      rw [← e] at h2
      have h3 := mem_iInter₂.1 hk.2 k' hlt
      rcases h3 with h3 | ⟨y, hyF, hy⟩
      · exact h3 hk'.1
      · refine h1.1.1.empty y ⟨?_, ?_⟩ hyF
        · exact lt_of_lt_of_le (lt_min h2.2.1 h1.2.1) hy.1
        · exact lt_of_le_of_lt hy.2 (max_lt h2.2.2 h1.2.2)
    · obtain ⟨a, b⟩ := g
      obtain ⟨hgap, hbt, hlen⟩ := hg
      dsimp only at hgap hbt hlen
      have hex : ∃ k, a < dq k ∧ dq k < b := exists_dq hgap.lt
      classical
      set k := Nat.find hex with hk
      obtain ⟨hak, hkb⟩ := Nat.find_spec hex
      rw [← hk] at hak hkb
      have hinner : ∀ u v : ℝ≥0, a < u → v < b → z ∉ meets u v := fun u v hu hv =>
        (hfree u v).2 fun y hy => hgap.empty y ⟨hu.trans_le hy.1, hy.2.trans_lt hv⟩
      have hgood : z ∈ good δ t k := by
        refine ⟨⟨b, hgap.right, hkb.le, hbt⟩, ?_⟩
        set ε : ℝ≥0 := Real.toNNReal (((b : ℝ) - a - δ) / 3) with hε
        have hε0 : (0 : ℝ) < ((b : ℝ) - a - δ) / 3 := by linarith
        have hεc : (ε : ℝ) = ((b : ℝ) - a - δ) / 3 := Real.coe_toNNReal _ hε0.le
        have hεpos : 0 < ε := Real.toNNReal_pos.2 hε0
        have hab : (a : ℝ) < b := NNReal.coe_lt_coe.2 hgap.lt
        obtain ⟨i, hi1, hi2⟩ := exists_dq (show a < min (a + ε) b from lt_min (lt_add_of_pos_right a hεpos) hgap.lt)
        obtain ⟨j, hj1, hj2⟩ := exists_dq (show max (b - ε) a < b from
          max_lt (tsub_lt_self (zero_le.trans_lt hgap.lt) hεpos) hgap.lt)
        simp only [mem_iUnion, mem_inter_iff, mem_setOf_eq, mem_compl_iff]
        refine ⟨i, j, ?_, hinner _ _ (lt_min hi1 hak) (max_lt hj2 hkb)⟩
        have h1 : (dq i : ℝ) < a + ε := by
          rw [← NNReal.coe_add]; exact NNReal.coe_lt_coe.2 (hi2.trans_le (min_le_left _ _))
        have h2 : (b : ℝ) - ε < dq j := by
          have h3 : b ≤ dq j + ε := tsub_le_iff_right.1 ((le_max_left _ _).trans hj1.le)
          have h4 : b - ε < dq j := (le_max_left _ _).trans_lt hj1
          rcases le_total ε b with h | h
          · rw [← NNReal.coe_sub h]; exact NNReal.coe_lt_coe.2 h4
          · have h5 : (b : ℝ) ≤ ε := NNReal.coe_le_coe.2 h
            have h6 : (0 : ℝ) < dq j := NNReal.coe_pos.2 (zero_le.trans_lt ((le_max_right _ _).trans_lt hj1))
            linarith
        rw [hεc] at h1 h2
        linarith
      refine ⟨k, ⟨hgood, mem_iInter₂.2 fun j hj => ?_⟩, val k a b hgap hak hkb⟩
      by_cases hjg : z ∈ good δ t j
      · refine Or.inr (by_contra fun hm => ?_)
        have hjk := Nat.find_min hex (hk ▸ hj)
        have hj' := mapsTo j hjg
        rw [hfree] at hm
        have h1 : a < dq j := lt_of_not_ge fun h => hm a ⟨(min_le_left _ _).trans h,
          hak.le.trans (le_max_right _ _)⟩ hgap.left
        have h2 : dq j < b := lt_of_not_ge fun h => hm b ⟨(min_le_right _ _).trans hkb.le,
          h.trans (le_max_left _ _)⟩ hgap.right
        exact hjk ⟨h1, h2⟩
      · exact Or.inl hjg
  have hRfin : R.Finite := Set.Finite.of_injOn bij.mapsTo bij.injOn hfin
  have hcard : R.ncard = G.ncard := by
    rw [← bij.image_eq, bij.injOn.ncard_image]
  have e1 : count δ t z = R.encard := by
    have : (fun k => (rep δ t k).indicator (1 : C(ℝ≥0, ℝ × ℝ) → ℝ≥0∞) z) = R.indicator 1 := by
      funext k
      by_cases h : z ∈ rep δ t k
      · rw [indicator_of_mem h, indicator_of_mem (show k ∈ R from h)]; rfl
      · rw [indicator_of_notMem h, indicator_of_notMem (show k ∉ R from h)]
    unfold count
    rw [this, ← tsum_subtype R (1 : ℕ → ℝ≥0∞)]
    exact ENNReal.tsum_set_one R
  rw [e1, ← hRfin.cast_ncard_eq, hcard]
  rfl

/-! ## The clock read off the path -/

/-- `Γ(1-β) lim δ^β #{gaps before t longer than δ}`, along `δ = 1/(n+1)`. -/
def Phi (β : ℝ) (t : ℝ≥0) (z : C(ℝ≥0, ℝ × ℝ)) : ℝ≥0∞ :=
  liminf (fun n : ℕ => ENNReal.ofReal (Real.Gamma (1 - β) * (1 / (n + 1 : ℝ)) ^ β) * count (1 / (n + 1 : ℝ)) t z) atTop

lemma measurable_Phi (β : ℝ) (t : ℝ≥0) : Measurable (Phi β t) :=
  Measurable.liminf fun _ => (measurable_count _ t).const_mul _

lemma simMin_dil {δ : ℝ≥0} (hδ : δ ≠ 0) (z : C(ℝ≥0, ℝ × ℝ)) : simMin (dil δ z) = (fun u => δ ^ 2 * u) ⁻¹' simMin z := by
  have hδ0 : (0 : ℝ) < (δ : ℝ)⁻¹ := inv_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ))
  have h2 : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  ext u
  simp only [simMin, mem_setOf_eq, mem_preimage, dil, ContinuousMap.coe_mk, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    mul_le_mul_iff_right₀ hδ0]
  constructor
  · intro h r hr
    have hr' : r / δ ^ 2 ≤ u := by
      rw [div_le_iff₀' (pos_iff_ne_zero.2 h2)]; exact hr
    simpa only [mul_div_cancel₀ r h2] using h _ hr'
  · intro h r hr
    exact h _ (by gcongr)

lemma gapCount_dil {c : ℝ≥0} (hc : c ≠ 0) (F : Set ℝ≥0) (ε : ℝ) (t : ℝ≥0) :
    gapCount ((fun u => c * u) ⁻¹' F) ε t = gapCount F (c * ε) (c * t) := by
  have hc0 : 0 < c := pos_iff_ne_zero.2 hc
  have hcr : (0 : ℝ) < c := NNReal.coe_pos.2 hc0
  have hgap : ∀ a b : ℝ≥0, IsGap ((fun u => c * u) ⁻¹' F) a b ↔ IsGap F (c * a) (c * b) := by
    intro a b
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      refine ⟨mul_lt_mul_of_pos_left h1 hc0, h2, h3, fun y hy hyF => ?_⟩
      have e : c * (y / c) = y := mul_div_cancel₀ y hc
      refine h4 (y / c) ⟨?_, ?_⟩ (show c * (y / c) ∈ F by rwa [e])
      · exact lt_of_mul_lt_mul_left (e.symm ▸ hy.1) zero_le
      · exact lt_of_mul_lt_mul_left (e.symm ▸ hy.2) zero_le
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨lt_of_mul_lt_mul_left h1 zero_le, h2, h3, fun y hy hyF =>
        h4 (c * y) ⟨mul_lt_mul_of_pos_left hy.1 hc0, mul_lt_mul_of_pos_left hy.2 hc0⟩ hyF⟩
  have hinj : Function.Injective fun g : ℝ≥0 × ℝ≥0 => (c * g.1, c * g.2) := fun g g' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hc h.1) (mul_left_cancel₀ hc h.2)
  unfold gapCount
  rw [← ncard_image_of_injective _ hinj]
  congr 1
  ext g
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h1, h2, h3⟩, rfl⟩
    refine ⟨(hgap a b).1 h1, mul_le_mul_right h2 c, ?_⟩
    push_cast
    rw [← mul_sub]
    exact mul_lt_mul_of_pos_left h3 hcr
  · rintro ⟨h1, h2, h3⟩
    have e1 : c * (g.1 / c) = g.1 := mul_div_cancel₀ _ hc
    have e2 : c * (g.2 / c) = g.2 := mul_div_cancel₀ _ hc
    refine ⟨(g.1 / c, g.2 / c), ⟨(hgap _ _).2 (by rwa [e1, e2]), ?_, ?_⟩, Prod.ext e1 e2⟩
    · exact le_of_mul_le_mul_left (e2.symm ▸ h2) hc0
    · dsimp only
      push_cast
      rw [div_sub_div_same, lt_div_iff₀' hcr]
      exact h3

/-- The clock of the dilated path, from the gap formula of the clock of `z`. -/
lemma Phi_dil {β : ℝ} (hβ : β < 1) {δ : ℝ≥0} (hδ : δ ≠ 0) {z : C(ℝ≥0, ℝ × ℝ)} {l : ℝ≥0 → ℝ≥0}
    (h : GapClock β (simMin z) l) (t : ℝ≥0) :
    Phi β t (dil δ z) = ENNReal.ofReal (((δ : ℝ) ^ 2) ^ (-β) * l (δ ^ 2 * t)) := by
  have hc : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have hcr : (0 : ℝ) < (δ : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)) 2
  have hΓ : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith)
  have hε : Tendsto (fun n : ℕ => (δ : ℝ) ^ 2 * (1 / (n + 1 : ℝ))) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => mem_Ioi.2 (by positivity)⟩
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((δ : ℝ) ^ 2)
  have hlim := (((tendstoLocallyUniformlyOn_univ.2 h).tendsto_at (mem_univ (δ ^ 2 * t))).comp hε).const_mul (((δ : ℝ) ^ 2) ^ (-β))
  have e : ∀ n : ℕ, ENNReal.ofReal (Real.Gamma (1 - β) * (1 / (n + 1 : ℝ)) ^ β) * count (1 / (n + 1 : ℝ)) t (dil δ z) =
      ENNReal.ofReal (((δ : ℝ) ^ 2) ^ (-β) * (Real.Gamma (1 - β) * ((δ : ℝ) ^ 2 * (1 / (n + 1 : ℝ))) ^ β *
        gapCount (simMin z) ((δ : ℝ) ^ 2 * (1 / (n + 1 : ℝ))) (δ ^ 2 * t))) := by
    intro n
    have hn : (0 : ℝ) < 1 / (n + 1 : ℝ) := by positivity
    rw [count_eq hn, simMin_dil hδ, gapCount_dil hc, NNReal.coe_pow, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.mul_rpow hcr.le hn.le, Real.rpow_neg hcr.le]
    have : ((δ : ℝ) ^ 2) ^ β ≠ 0 := (Real.rpow_pos_of_pos hcr β).ne'
    field_simp
  unfold Phi
  simp_rw [e]
  exact (ENNReal.tendsto_ofReal hlim).liminf_eq

/-! ## The occupation time before the inverse clock -/

/-- `Leb {u ∈ near z 1 : ℓ_s ≤ w for s < u}`, with the clock read off the path. -/
def Gset (β : ℝ) (w : ℝ≥0) : Set (C(ℝ≥0, ℝ × ℝ) × ℝ≥0) :=
  {q | q.2 ∈ nearMin q.1 1} ∩ {q | ∀ j, dq j < q.2 → Phi β (dq j) q.1 ≤ w}

def Gfun (β : ℝ) (w : ℝ≥0) (z : C(ℝ≥0, ℝ × ℝ)) : ℝ≥0∞ := leb (Prod.mk z ⁻¹' Gset β w)

lemma measurableSet_Gset (β : ℝ) (w : ℝ≥0) : MeasurableSet (Gset β w) := by
  refine measurableSet_near.inter ?_
  have e : {q : C(ℝ≥0, ℝ × ℝ) × ℝ≥0 | ∀ j, dq j < q.2 → Phi β (dq j) q.1 ≤ w} =
      ⋂ j, {q | q.2 ≤ dq j} ∪ {q | Phi β (dq j) q.1 ≤ w} := by
    ext q
    simp only [mem_setOf_eq, mem_iInter, mem_union, ← not_lt, imp_iff_not_or]
  rw [e]
  exact .iInter fun j => (measurableSet_le measurable_snd measurable_const).union
    (measurableSet_le ((measurable_Phi _ _).comp measurable_fst) measurable_const)

lemma measurable_Gfun (β : ℝ) (w : ℝ≥0) : Measurable (Gfun β w) := by
  have : SFinite leb := by unfold leb; infer_instance
  exact measurable_measure_prodMk_left (measurableSet_Gset β w)

lemma leb_preimage_mul {c : ℝ≥0} (hc : c ≠ 0) {A : Set ℝ≥0} (hA : MeasurableSet A) :
    leb ((fun u => c * u) ⁻¹' A) = (c : ℝ≥0∞)⁻¹ * leb A := by
  have hcr : (0 : ℝ) < c := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hc)
  have e : Real.toNNReal ⁻¹' ((fun u => c * u) ⁻¹' A) ∩ Ici 0 = (fun x => (c : ℝ) * x) ⁻¹' (Real.toNNReal ⁻¹' A ∩ Ici 0) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, mem_Ici, mul_nonneg_iff_of_pos_left hcr,
      Real.toNNReal_mul c.coe_nonneg, Real.toNNReal_coe]
  rw [leb_apply (hA.preimage (measurable_const_mul c)), leb_apply hA, e, Real.volume_preimage_mul_left hcr.ne',
    abs_of_nonneg (inv_nonneg.2 hcr.le), ENNReal.ofReal_inv_of_pos hcr, ENNReal.ofReal_coe_nnreal]

lemma le_invR_iff {l : ℝ≥0 → ℝ≥0} (hm : Monotone l) (htop : Tendsto l atTop atTop) (s w : ℝ≥0) :
    s ≤ invR l w ↔ ∀ j, dq j < s → l (dq j) ≤ w := by
  have hne : {t | w < l t}.Nonempty := (htop.eventually_gt_atTop w).exists
  constructor
  · intro h j hj
    refine le_of_not_gt fun hw => ?_
    exact absurd (h.trans (csInf_le (OrderBot.bddBelow _) (show dq j ∈ {t | w < l t} from hw))) (not_le.2 hj)
  · intro h
    refine le_csInf hne fun t ht => le_of_not_gt fun hts => ?_
    obtain ⟨j, hj1, hj2⟩ := exists_dq hts
    exact absurd (ht.trans_le ((hm hj1.le).trans (h j hj2))) (lt_irrefl _)

/-- The scaling identity. -/
lemma Gfun_dil {β : ℝ} (hβ : β < 1) {δ : ℝ≥0} (hδ : δ ≠ 0) {z : C(ℝ≥0, ℝ × ℝ)} {l : ℝ≥0 → ℝ≥0}
    (h : GapClock β (simMin z) l) (hm : Monotone l) (htop : Tendsto l atTop atTop) (w : ℝ≥0) :
    Gfun β w (dil δ z) =
      ((δ ^ 2 : ℝ≥0) : ℝ≥0∞)⁻¹ * leb (nearMin z δ ∩ Iic (invR l (((δ : ℝ) ^ 2) ^ β * w).toNNReal)) := by
  have hc : δ ^ 2 ≠ 0 := pow_ne_zero 2 hδ
  have hcr : (0 : ℝ) < (δ : ℝ) ^ 2 := pow_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hδ)) 2
  set w' : ℝ≥0 := (((δ : ℝ) ^ 2) ^ β * w).toNNReal with hw'
  have hw'c : (w' : ℝ) = ((δ : ℝ) ^ 2) ^ β * w := Real.coe_toNNReal _ (by positivity)
  have hA : MeasurableSet (nearMin z δ ∩ Iic (invR l w')) := by
    refine MeasurableSet.inter ?_ measurableSet_Iic
    have e : nearMin z δ = (fun s => (δ ^ 2)⁻¹ * s) ⁻¹' (Prod.mk (dil δ z) ⁻¹' {q | q.2 ∈ nearMin q.1 1}) := by
      ext s
      change s ∈ nearMin z δ ↔ (δ ^ 2)⁻¹ * s ∈ nearMin (dil δ z) 1
      rw [mem_near_dil hδ, mul_inv_cancel_left₀ hc]
    rw [e]
    exact (measurableSet_near.preimage measurable_prodMk_left).preimage (measurable_const_mul _)
  have e : Prod.mk (dil δ z) ⁻¹' Gset β w = (fun u => δ ^ 2 * u) ⁻¹' (nearMin z δ ∩ Iic (invR l w')) := by
    ext u
    change (u ∈ nearMin (dil δ z) 1 ∧ ∀ j, dq j < u → Phi β (dq j) (dil δ z) ≤ w) ↔
      δ ^ 2 * u ∈ nearMin z δ ∧ δ ^ 2 * u ≤ invR l w'
    refine and_congr (mem_near_dil hδ z u) ?_
    have key : ∀ j, (Phi β (dq j) (dil δ z) ≤ w ↔ l (δ ^ 2 * dq j) ≤ w') := by
      intro j
      rw [Phi_dil hβ hδ h, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_le_ofReal_iff w.coe_nonneg,
        Real.rpow_neg hcr.le, inv_mul_le_iff₀ (Real.rpow_pos_of_pos hcr β), ← NNReal.coe_le_coe, hw'c]
    simp only [key]
    have hm' : Monotone fun t => l (δ ^ 2 * t) := fun a b hab => hm (mul_le_mul_right hab _)
    have htop' : Tendsto (fun t => l (δ ^ 2 * t)) atTop atTop := by
      refine htop.comp (tendsto_atTop_atTop.2 fun b => ⟨b / δ ^ 2, fun a ha => ?_⟩)
      rwa [div_le_iff₀' (pos_iff_ne_zero.2 hc)] at ha
    rw [← le_invR_iff hm' htop']
    have hne : {t | w' < l t}.Nonempty := (htop.eventually_gt_atTop w').exists
    have hne' : {t | w' < l (δ ^ 2 * t)}.Nonempty := (htop'.eventually_gt_atTop w').exists
    have e2 : δ ^ 2 * invR (fun t => l (δ ^ 2 * t)) w' = invR l w' := by
      apply le_antisymm
      · have : invR (fun t => l (δ ^ 2 * t)) w' ≤ invR l w' / δ ^ 2 := by
          refine le_of_forall_gt_imp_ge_of_dense fun a ha => ?_
          rw [div_lt_iff₀' (pos_iff_ne_zero.2 hc)] at ha
          obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt hne ha
          refine csInf_le_of_le (OrderBot.bddBelow _)
            (show a ∈ {t | w' < l (δ ^ 2 * t)} from lt_of_lt_of_le ht (hm hta.le)) le_rfl
        rwa [le_div_iff₀' (pos_iff_ne_zero.2 hc)] at this
      · exact le_of_forall_gt_imp_ge_of_dense fun a ha => by
          have e3 : δ ^ 2 * (a / δ ^ 2) = a := mul_div_cancel₀ _ hc
          have h1 : invR (fun t => l (δ ^ 2 * t)) w' < a / δ ^ 2 := by
            rwa [lt_div_iff₀' (pos_iff_ne_zero.2 hc)]
          obtain ⟨t, ht, hta⟩ := exists_lt_of_csInf_lt hne' h1
          exact csInf_le_of_le (OrderBot.bddBelow _) (show δ ^ 2 * t ∈ {t | w' < l t} from ht)
            (e3 ▸ (mul_lt_mul_of_pos_left hta (pos_iff_ne_zero.2 hc)).le)
    rw [← e2]
    exact (mul_le_mul_iff_right₀ (pos_iff_ne_zero.2 hc)).symm
  unfold Gfun
  rw [e, leb_preimage_mul hc hA]

end MoT.Pf.S24_N2
