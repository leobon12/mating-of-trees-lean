import MoT.Pf.S21_O3a
import MoT.Pf.S21_O2
import MoT.Pf.S18_N2
import MoT.SfcConeDef
import MoT.SfcInverseDef

/-!
# 21.O3, the count on one sample

The deterministic part: the walks at dense marks are merging rays, the tree with contour `Z` glues them, and the passages
through one point which give different vertices are not matched.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.Pf.S21_O3b

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin MoT.Sfc MoT.Pf.S21_O3a

/-- The pieces of passages have the same image. -/
theorem image_of_piece {x y : ℝ → ℂ} (hx : Continuous x) (hy : Continuous y) {a b : Passage} (ha : a.pos = x)
    (hb : b.pos = y) {s u t v : ℝ} (hsu : s < u) (htv : t < v) (h : a.piece s u = b.piece t v) :
    x '' Icc s u = y '' Icc t v := by
  have key : ∀ (c : Passage) (z : ℝ → ℂ), Continuous z → c.pos = z → ∀ p q : ℝ, p < q →
      (c.piece p q).trace = pt '' (z '' Icc p q) := by
    intro c z hz hc p q hpq
    have hf : Continuous fun w : ℝ => pt (c.pos (p + (q - p) * w)) := by
      rw [hc]
      exact OnePoint.continuous_coe.comp (hz.comp (continuous_const.add (continuous_const.mul continuous_id)))
    unfold Passage.piece
    rw [IGBlueprint.Lib.N5_2.trace_ofFun hf.continuousOn]
    have himg : (fun w : ℝ => p + (q - p) * w) '' Icc 0 1 = Icc p q := by
      have h := Set.image_affine_Icc' (show (0 : ℝ) < q - p by linarith) p 0 1
      rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h
      rw [← h]
      exact image_congr fun w _ => add_comm _ _
    rw [← himg, image_image, image_image, hc]
  have h' := congrArg Curve.trace h
  rw [key a x hx ha s u hsu, key b y hy hb t v htv] at h'
  exact (image_injective.2 (show Function.Injective pt from OnePoint.coe_injective)) h'

/-- A class of the scalar relation with two times is left upwards. -/
theorem exists_above {Z : ℝ → ℝ} (hcls : ∀ t, {s | (t, s) ∈ treeRel Z}.encard ≤ 3) {s t : ℝ} (hst : s < t)
    (h : (s, t) ∈ treeRel Z) : ∃ r ∈ Ioo s t, Z s < Z r := by
  by_contra hcon
  push Not at hcon
  have hge : ∀ w ∈ Icc s t, Z s ≤ Z w := fun w hw => h.2 w (by rw [uIcc_of_le hst.le]; exact hw)
  have hsub : Icc s t ⊆ {q | (s, q) ∈ treeRel Z} := by
    intro q hq
    have hq' : Z q = Z s := by
      rcases eq_or_lt_of_le hq.1 with h1 | h1
      · rw [← h1]
      rcases eq_or_lt_of_le hq.2 with h2 | h2
      · rw [h2]
        exact h.1.symm
      exact le_antisymm (hcon q ⟨h1, h2⟩) (hge q hq)
    refine ⟨hq'.symm, fun w hw => ?_⟩
    rw [uIcc_of_le hq.1] at hw
    exact hge w ⟨hw.1, hw.2.trans hq.2⟩
  have htop : (Icc s t).encard = ⊤ := (Icc_infinite hst).encard_eq
  have := (encard_le_encard hsub).trans (hcls s)
  rw [htop] at this
  exact absurd (top_le_iff.1 this) (by decide)

/-- Integers times a period, all different and within `kλ/2`, are at most `⌈k / (2 (4 - k))⌉` in number. -/
theorem count {k : ℝ} (hk : k ∈ Ioo (0 : ℝ) 4) (h : Fin (⌈k / (2 * (4 - k))⌉₊ + 1) → ℝ) (hinj : Function.Injective h)
    (hstep : ∀ i j, h i < h j → h j - h i < k * lam k / 2 ∧ ∃ m : ℤ, h j - h i = m * period k) : False := by
  generalize hN : ⌈k / (2 * (4 - k))⌉₊ = N at h hinj hstep
  obtain ⟨hper, hlam⟩ := MoT.Pf.S18_N2.n18_2_period k hk
  have h4 : (0 : ℝ) < 4 - k := by linarith [hk.2]
  have hP : 0 < period k := hper ▸ mul_pos h4 hlam
  have hNpos : 0 < N := hN ▸ Nat.ceil_pos.2 (div_pos hk.1 (by positivity))
  obtain ⟨j₀, -, hmin⟩ := Finset.exists_min_image Finset.univ h Finset.univ_nonempty
  have hc : ∀ j, ∃ c : ℕ, h j - h j₀ = c * period k := by
    intro j
    by_cases hj : j = j₀
    · exact ⟨0, by rw [hj]; simp⟩
    have hlt : h j₀ < h j := lt_of_le_of_ne (hmin j (Finset.mem_univ _)) fun e => hj (hinj e.symm)
    obtain ⟨-, m, hm⟩ := hstep _ _ hlt
    have hm0 : (0 : ℝ) < m := by
      have : (0 : ℝ) < m * period k := hm ▸ sub_pos.2 hlt
      exact pos_of_mul_pos_left this hP.le
    have hm0' : 0 ≤ m := by exact_mod_cast hm0.le
    refine ⟨m.toNat, ?_⟩
    rw [hm]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hm0').symm
  choose c hc using hc
  have hcinj : Function.Injective c := by
    intro i j e
    apply hinj
    have h1 := hc i
    rw [e, ← hc j] at h1
    linarith
  obtain ⟨j, hj⟩ : ∃ j, N ≤ c j := by
    by_contra hcon
    push Not at hcon
    have hle := Fintype.card_le_of_injective (fun j => (⟨c j, hcon j⟩ : Fin N)) fun i j e =>
      hcinj (by simpa using e)
    simp only [Fintype.card_fin] at hle
    omega
  have hne : h j₀ < h j := by
    have h0 : (0 : ℝ) < c j * period k := mul_pos (by exact_mod_cast hNpos.trans_le hj) hP
    rw [← hc j] at h0
    linarith
  have hlt := (hstep _ _ hne).1
  have h1 : (N : ℝ) * period k < k * lam k / 2 := by
    refine lt_of_le_of_lt ?_ hlt
    rw [hc j]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hP.le
  have h2 : (N : ℝ) * (4 - k) < k / 2 := by
    refine lt_of_mul_lt_mul_right ?_ hlam.le
    rw [hper] at h1
    calc (N : ℝ) * (4 - k) * lam k = N * ((4 - k) * lam k) := by ring
      _ < k * lam k / 2 := h1
      _ = k / 2 * lam k := by ring
  have h3 : k / (2 * (4 - k)) ≤ N := hN ▸ Nat.le_ceil _
  rw [div_le_iff₀ (by positivity)] at h3
  nlinarith

/-- **21.O3 on one sample.** `x n` is the ray from the mark `zs n` of the walk of colour `i`, `a n` its passage. -/
theorem bound_det {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {h : PlaneField} {η : Contour} {i : Side} {Z : ℝ → ℝ} {p : ℂ}
    (zs : ℕ → ℂ) (hinj : Function.Injective zs) (hη : ∀ n, η.η (η.through (zs n)) = zs n)
    (x : ℕ → ℝ → ℂ) (hx : ∀ n, Ridge (x n) (zs n))
    (hwalk : ∀ n, walk (γ ^ 2) η (η.through (zs n)) i = crv (x n) (zs n))
    (hmrg : ∀ n n', n ≠ n' → Mrg (x n) (x n'))
    (hne : ∀ n n', n ≠ n' → ∀ s, x n s ≠ zs n')
    (a : ℕ → Passage) (ha : ∀ n, (a n).pos = x n) (hoff : ∀ n n', (a n).offset = (a n').offset)
    (harc : ∀ n s, (a n).localArc s)
    (hmeet : ∀ n n' s t, (a n).pos s = (a n').pos t → (a n).matchedOut (a n') (γ ^ 2) s t ∨
      ((a n).rule (a n') (γ ^ 2) s t ∧
        ∀ e d, (a n).signed (a n') (γ ^ 2) s t e d → ∃ m : ℤ, d = m * (period (γ ^ 2) / 2)))
    (hT : TreeOf γ h η i Z (markTimes η zs)) (hG : GoodWalks γ h η (markTimes η zs))
    (hcls : ∀ t, {s | (t, s) ∈ treeRel Z}.encard ≤ 3) :
    {C : Set ℝ | C.Nontrivial ∧ (∃ u, C = {v | (u, v) ∈ treeRel Z}) ∧ ∃ u ∈ C, η.η u = p}.encard
      ≤ (⌈γ ^ 2 / (2 * (4 - γ ^ 2))⌉₊ : ℕ∞) := by
  have hk : γ ^ 2 ∈ Ioo (0 : ℝ) 4 := by
    refine ⟨pow_pos hγ.1 2, ?_⟩
    nlinarith [hγ.1, hγ.2]
  set k := γ ^ 2 with hkdef
  set m : ℕ → ℝ := fun n => η.through (zs n) with hm
  have hmS : ∀ n, m n ∈ markTimes η zs := fun n => ⟨n, rfl⟩
  have hmne : ∀ n n', n ≠ n' → m n ≠ m n' := by
    intro n n' hnn e
    apply hnn
    apply hinj
    have : η.η (m n) = η.η (m n') := by rw [e]
    simp only [hm] at this
    rwa [hη, hη] at this
  set ν : ℕ → Measure ℝ := fun n => wallLen γ h (crv (x n) (zs n)) with hν
  have hcommon : ∀ n, IsCommonLength γ h (crv (x n) (zs n)) (ν n) ∧ (∀ a, ν n {a} = 0) ∧
      (∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν n (Ioo a b)) ∧ (∀ b < 1, ν n (Iic b) < ⊤) ∧ ν n univ = ⊤ := by
    intro n
    have := hG.common (m n) (hmS n) i
    simp only [hm] at this
    rw [← hkdef, hwalk] at this
    exact this
  have hfull := fun n => (hcommon n).2.2.1
  have hatom := fun n => (hcommon n).2.1
  have hfin : ∀ n q, q < 1 → ν n (Icc 0 q) ≠ ⊤ := fun n q hq =>
    ((measure_mono Icc_subset_Iic_self).trans_lt ((hcommon n).2.2.2.1 q hq)).ne
  have hsimple : ∀ n, ν n {b ∈ unitInterval | (crv (x n) (zs n)).run b ∈ (crv (x n) (zs n)).multiple} = 0 := by
    intro n
    have := hG.simple (m n) (hmS n) i
    simp only [hm] at this
    rw [← hkdef, hwalk] at this
    exact this
  -- the length of the walk `n` up to the capacity time `s`
  set len : ℕ → ℝ → ℝ := fun n s => (ν n (Icc 0 (ck (hx n) s))).toReal with hlen
  set cls : ℕ → ℝ → Set ℝ := fun n s => {v | (lastTime Z (m n) (len n s), v) ∈ treeRel Z} with hclsdef
  have hdata : ∀ C ∈ {C : Set ℝ | C.Nontrivial ∧ (∃ u, C = {v | (u, v) ∈ treeRel Z}) ∧ ∃ u ∈ C, η.η u = p},
      ∃ q : ℕ × ℝ, x q.1 q.2 = p ∧ C = cls q.1 q.2 := by
    rintro C ⟨hnt, ⟨u₀, hC⟩, u₁, hu₁, hp⟩
    have hrel : ∀ b ∈ C, ∀ c ∈ C, (b, c) ∈ treeRel Z := by
      intro b hb c hc
      rw [hC] at hb hc
      exact treeRel_trans (treeRel_symm hb) hc
    have hclosed : ∀ b ∈ C, ∀ c, (b, c) ∈ treeRel Z → c ∈ C := by
      intro b hb c hbc
      rw [hC] at hb ⊢
      exact treeRel_trans hb hbc
    have hover : ∀ b ∈ C, η.η b = p := fun b hb => (hT.glue _ _ (hrel b hb u₁ hu₁)).trans hp
    obtain ⟨s, hs, t, ht, hst⟩ : ∃ s ∈ C, ∃ t ∈ C, s < t := by
      obtain ⟨s, hs, t, ht, hne'⟩ := hnt
      rcases lt_or_gt_of_ne hne' with h | h
      · exact ⟨s, hs, t, ht, h⟩
      · exact ⟨t, ht, s, hs, h⟩
    obtain ⟨r, hr, hZr⟩ := exists_above hcls hst (hrel s hs t ht)
    set u := Z r - Z s with hu
    have hu0 : 0 < u := sub_pos.2 hZr
    have hlev : Z r - u = Z s := by rw [hu]; ring
    have hcl : IsClosed {q | q ≤ r ∧ Z q ≤ Z s} :=
      (isClosed_le continuous_id continuous_const).inter (isClosed_le hT.cont continuous_const)
    have hbdd : BddAbove {q | q ≤ r ∧ Z q ≤ Z s} := ⟨r, fun q hq => hq.1⟩
    have hsm : s ∈ {q | q ≤ r ∧ Z q ≤ Z s} := ⟨hr.1.le, le_rfl⟩
    set l := lastTime Z r u with hl
    have hldef : l = sSup {q | q ≤ r ∧ Z q ≤ Z s} := by
      rw [hl]
      unfold lastTime
      rw [hlev]
    have hlmem : l ≤ r ∧ Z l ≤ Z s := hldef ▸ hcl.csSup_mem ⟨s, hsm⟩ hbdd
    have hsl : s ≤ l := hldef ▸ le_csSup hbdd hsm
    have hZge : ∀ w ∈ Icc s t, Z s ≤ Z w := fun w hw =>
      (hrel s hs t ht).2 w (by rw [uIcc_of_le hst.le]; exact hw)
    have hlt : l ≤ t := hlmem.1.trans hr.2.le
    have hlC : l ∈ C := by
      refine hclosed s hs l ⟨le_antisymm (hZge l ⟨hsl, hlt⟩) hlmem.2, fun w hw => ?_⟩
      rw [uIcc_of_le hsl] at hw
      exact hZge w ⟨hw.1, hw.2.trans hlt⟩
    obtain ⟨b, ⟨n, hn⟩, v, hv, hrel', -⟩ := hT.inner r u hu0
    have hn' : m n = b := hn
    rw [← hn', ← hl] at hrel'
    have hmC : lastTime Z (m n) v ∈ C := hclosed l hlC _ hrel'
    have hv0 : 0 < v := by
      refine lt_of_le_of_ne hv fun e => ?_
      have hlast : lastTime Z (m n) v = m n := by
        rw [← e]
        unfold lastTime
        rw [sub_zero]
        exact IsGreatest.csSup_eq ⟨⟨le_rfl, le_rfl⟩, fun q hq => hq.1⟩
      rw [hlast] at hmC
      have hsing : ∀ c ∈ C, c = m n := by
        intro c hc
        have h1 : c ∈ η.η ⁻¹' {η.η (m n)} := (hover c hc).trans (hover _ hmC).symm
        rw [hG.single (m n) (hmS n)] at h1
        exact h1
      exact hst.ne ((hsing s hs).trans (hsing t ht).symm)
    have h0 : ν n (Iio 0) = 0 := by
      refine measure_mono_null ?_ ((hcommon n).1 .left).1
      intro q hq hsn
      exact absurd (seen_subset _ _ hsn).1 (not_lt.2 (le_of_lt hq))
    have h1 : ν n (Ioi 1) = 0 := by
      refine measure_mono_null ?_ ((hcommon n).1 .left).1
      intro q hq hsn
      exact absurd (seen_subset _ _ hsn).2 (not_lt.2 (le_of_lt hq))
    obtain ⟨b', hb', hlb⟩ := exists_length (hatom n) h0 h1 (hcommon n).2.2.2.1 (hcommon n).2.2.2.2 hv0
    obtain ⟨σ, hσ⟩ := exists_ck (hx n) hb'
    have hray := hT.ray (m n) (hmS n) b' ⟨hb'.1.le, hb'.2⟩
    simp only [hm] at hray
    rw [← hkdef, hwalk, ← hσ, run_ck] at hray
    have hlen' : (ν n (Icc 0 (ck (hx n) σ))).toReal = v := by rw [hσ]; exact hlb
    have hpos : x n σ = p := by
      have h2 : (wallLen γ h (crv (x n) (zs n)) (Icc 0 (ck (hx n) σ))).toReal = v := hlen'
      rw [h2] at hray
      exact (OnePoint.coe_injective hray).trans (hover _ hmC)
    refine ⟨(n, σ), hpos, ?_⟩
    have h3 : len n σ = v := hlen'
    simp only [hclsdef, h3]
    ext w
    exact ⟨fun hw => treeRel_trans (hrel _ hmC w hw) (treeRel_refl _ _), fun hw => hclosed _ hmC w hw⟩
  -- matched passages give one vertex
  have hmatch : ∀ n s n' t, x n s = p → x n' t = p → (a n).matchedOut (a n') k s t → cls n s = cls n' t := by
    intro n s n' t _ _ hmo
    suffices hr : (lastTime Z (m n) (len n s), lastTime Z (m n') (len n' t)) ∈ treeRel Z by
      ext w
      exact ⟨fun hw => treeRel_trans (treeRel_symm hr) hw, fun hw => treeRel_trans hr hw⟩
    obtain ⟨u, -, v, -, hsu, htv, hag⟩ := hmo
    have himg := image_of_piece (hx n).cont (hx n').cont (ha n) (ha n') hsu htv hag.1
    rcases eq_or_ne n n' with rfl | hnn
    · have : s = t := overlap_eq (hx n) (hfull n) (hsimple n) hsu htv himg
      rw [this]
      exact treeRel_refl _ _
    have hzz : zs n ≠ zs n' := fun e => hnn (hinj e)
    obtain ⟨q₁, q₂, hq, hleast⟩ := exists_least (hx n) (hx n') hzz (hne n n' hnn) (hne n' n hnn.symm) (hmrg n n' hnn)
    have hM : (crv (x n) (zs n)).merger (crv (x n') (zs n')) = (ck (hx n) q₁, ck (hx n') q₂) :=
      (isLeast_merger (hx n) (hx n') hq hleast).2
    have hM' : (crv (x n') (zs n')).merger (crv (x n) (zs n)) = (ck (hx n') q₂, ck (hx n) q₁) :=
      (isLeast_merger (hx n') (hx n) hq.symm fun s' t' h' => (hleast t' s' h'.symm).symm).2
    have hsame : ∀ n n', n ≠ n' → ν n {b ∈ Ioo 0 ((crv (x n) (zs n)).merger (crv (x n') (zs n'))).1 |
        (crv (x n) (zs n)).run b ∈ (crv (x n') (zs n')).trace} = 0 := by
      intro n n' hnn
      have := hG.same (m n) (hmS n) (m n') (hmS n') (hmne n n' hnn) i
      simp only [hm] at this
      rw [← hkdef, hwalk, hwalk] at this
      exact this
    have h1 := hsame n n' hnn
    have h2 := hsame n' n hnn.symm
    rw [hM] at h1
    rw [hM'] at h2
    have hst := mat_of_overlap (hx n) (hx n') (hfull n) (hfull n') hq h1 h2 (hsimple n') hsu htv himg
    have hqs := hleast s t hst
    have htail : ν n (Icc (ck (hx n) q₁) (ck (hx n) s)) = ν n' (Icc (ck (hx n') q₂) (ck (hx n') t)) := by
      have := hG.tails (m n) (hmS n) (m n') (hmS n') (hmne n n' hnn) i
      simp only [hm] at this
      rw [← hkdef, hwalk, hwalk] at this
      have h3 := this (ck (hx n) s, ck (hx n') t) ((mem_tailPairs (hx n) (hx n')).2 ⟨s, t, hst, rfl⟩)
      rw [hM] at h3
      exact h3
    -- the lengths up to the merger
    set L := (ν n (Icc 0 (ck (hx n) q₁))).toReal with hL
    set L' := (ν n' (Icc 0 (ck (hx n') q₂))).toReal with hL'
    set d := (ν n (Icc (ck (hx n) q₁) (ck (hx n) s))).toReal with hd
    have hsplit : ∀ (n : ℕ) (q s : ℝ), q ≤ s → len n s
        = (ν n (Icc 0 (ck (hx n) q))).toReal + (ν n (Icc (ck (hx n) q) (ck (hx n) s))).toReal := by
      intro n q s hqs
      have h0q : (0 : ℝ) ≤ ck (hx n) q := (ck_mem (hx n) q).1.le
      have hmono : ck (hx n) q ≤ ck (hx n) s := (ck_strictMono (hx n)).monotone hqs
      have hIoc : ν n (Ioc (ck (hx n) q) (ck (hx n) s)) = ν n (Icc (ck (hx n) q) (ck (hx n) s)) := by
        refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
        rw [← Ioc_insert_left hmono, insert_eq]
        exact (measure_union_le _ _).trans (by rw [hatom n, zero_add])
      have hun : ν n (Icc 0 (ck (hx n) s))
          = ν n (Icc 0 (ck (hx n) q)) + ν n (Icc (ck (hx n) q) (ck (hx n) s)) := by
        rw [← hIoc, ← Icc_union_Ioc_eq_Icc h0q hmono, measure_union _ measurableSet_Ioc]
        exact disjoint_left.2 fun w hw hw' => absurd hw.2 (not_le.2 hw'.1)
      have hfs := hfin n (ck (hx n) s) (ck_mem (hx n) s).2
      rw [hun] at hfs
      obtain ⟨hf1, hf2⟩ := ENNReal.add_ne_top.1 hfs
      show (ν n (Icc 0 (ck (hx n) s))).toReal = _
      rw [hun, ENNReal.toReal_add hf1 hf2]
    have hv : len n s = L + d := hsplit n q₁ s hqs.1
    have hv' : len n' t = L' + d := by
      rw [hsplit n' q₂ t hqs.2, hd, htail]
    -- the tree: the merger is the branch point
    have hdist := hT.dist (m n) (hmS n) (m n') (hmS n') (hmne n n' hnn)
    have hnet := hT.net (m n') (hmS n') (m n) (hmS n)
    simp only [hm] at hdist
    rw [← hkdef, hwalk, hwalk, hM] at hdist
    have hAne : crv (x n) (zs n) ≠ crv (x n') (zs n') := by
      intro e
      have h3 := congrArg (fun c : Curve => c.run 0) e
      rw [run_zero (hx n), run_zero (hx n')] at h3
      exact hzz (OnePoint.coe_injective h3)
    have hnet' : L - L' = Z (m n) - Z (m n') := by
      unfold increment netLen at hnet
      simp only [hm] at hnet
      rw [← hkdef, hwalk, hwalk, ite_eq_right hAne, hM] at hnet
      exact hnet
    set M := sInf (Z '' uIcc (m n) (m n')) with hMdef
    have hdist' : Z (m n) + Z (m n') - 2 * M = L + L' := by
      simp only [hm, hMdef]
      exact hdist
    have hA : Z (m n) - len n s = M - d := by linarith
    have hB : Z (m n') - len n' t = M - d := by linarith
    rw [lastTime_eq_lastLevel, lastTime_eq_lastLevel, hA, hB]
    refine treeRel_lastLevel hT.low.2 hT.cont fun r hr => ?_
    have h4 : M ≤ Z r := csInf_le (isCompact_uIcc.image hT.cont).bddBelow (mem_image_of_mem Z hr)
    have h5 : 0 ≤ d := ENNReal.toReal_nonneg
    linarith
  -- count
  by_contra hcon
  have hbig : ((⌈k / (2 * (4 - k))⌉₊ + 1 : ℕ) : ℕ∞)
      ≤ {C : Set ℝ | C.Nontrivial ∧ (∃ u, C = {v | (u, v) ∈ treeRel Z}) ∧ ∃ u ∈ C, η.η u = p}.encard := by
    rw [Nat.cast_add, Nat.cast_one]
    exact Order.add_one_le_of_lt (not_le.1 hcon)
  obtain ⟨F, hF, hFc⟩ := exists_subset_encard_eq hbig
  have hFfin : F.Finite := finite_of_encard_eq_coe hFc
  have := hFfin.fintype
  have hcard : Fintype.card F = ⌈k / (2 * (4 - k))⌉₊ + 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_def, hFc, ENat.toNat_natCast]
  set f := (Fintype.equivFinOfCardEq hcard).symm with hf
  choose q hqp hqc using fun j : Fin (⌈k / (2 * (4 - k))⌉₊ + 1) => hdata _ (hF (f j).2)
  have hnm : Pairwise fun i j => ¬ (a (q i).1).matchedOut (a (q j).1) k (q i).2 (q j).2 := by
    intro j j' hjj hmo
    apply hjj
    apply f.injective
    apply Subtype.ext
    rw [hqc j, hqc j']
    exact hmatch _ _ _ _ (hqp j) (hqp j') hmo
  have hpos : ∀ j j', (a (q j).1).pos (q j).2 = (a (q j').1).pos (q j').2 := by
    intro j j'
    rw [ha, ha, hqp, hqp]
  obtain ⟨g, hg, hord⟩ := MoT.Pf.S21_O2.visits_order hk (fun j => a (q j).1) (fun j => (q j).2) p
    (fun j => by rw [ha]; exact hqp j) (fun j => harc _ _)
    (fun j j' hjj => ((hmeet _ _ _ _ (hpos j j')).resolve_left (hnm hjj)).1) hnm
    (fun j j' hjj => ((hmeet _ _ _ _ (hpos j j')).resolve_left (hnm hjj)).2)
  refine count hk g hg fun j j' hlt => ⟨(hord j j' hlt).1, ?_⟩
  obtain ⟨-, fl, -, -, m₁, m₂, -, hd⟩ := (hord j j' hlt).2.1
  refine ⟨m₂ - m₁, ?_⟩
  rw [hd, hoff (q j').1 (q j).1, sub_self, zero_add]

end MoT.Pf.S21_O3b
