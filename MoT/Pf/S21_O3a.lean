import IGBlueprint.S32Contour
import IGBlueprint.S76QuantumData
import MoT.SfcTree

/-!
# 21.O3, lemmas: overlapping arcs of merging rays, the length of a walk, the level of a branch point
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace MoT.Pf.S21_O3a

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin MoT.Sfc

variable {x y : ℝ → ℂ} {z w : ℂ}

/-- A measure of full support on the time of a walk which does not see the repeated visits: two arcs of the ray with the
same image start at the same time. -/
theorem overlap_eq (hy : Ridge y w) {ν : Measure ℝ}
    (hfull : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b))
    (hsimple : ν {a ∈ unitInterval | (crv y w).run a ∈ (crv y w).multiple} = 0)
    {t v t' v' : ℝ} (h1 : t < v) (h2 : t' < v') (he : y '' Icc t v = y '' Icc t' v') : t = t' := by
  suffices H : ∀ t v t' v' : ℝ, t < v → t' < v' → y '' Icc t v = y '' Icc t' v' → ¬ t < t' by
    rcases lt_trichotomy t t' with h | h | h
    · exact (H t v t' v' h1 h2 he h).elim
    · exact h
    · exact (H t' v' t v h2 h1 he.symm h).elim
  intro t v t' v' h1 _ he h
  set m := min t' v with hm
  have htm : t < m := lt_min h h1
  have hsub : Ioo (ck hy t) (ck hy m) ⊆ {a ∈ unitInterval | (crv y w).run a ∈ (crv y w).multiple} := by
    intro a ha
    have h01 : a ∈ Ioo (0 : ℝ) 1 := ⟨(ck_mem hy t).1.trans ha.1, ha.2.trans (ck_mem hy m).2⟩
    obtain ⟨r, rfl⟩ := exists_ck hy h01
    have htr : t < r := (ck_strictMono hy).lt_iff_lt.1 ha.1
    have hrm : r < m := (ck_strictMono hy).lt_iff_lt.1 ha.2
    have hyr : y r ∈ y '' Icc t' v' :=
      he ▸ mem_image_of_mem y ⟨htr.le, hrm.le.trans (min_le_right _ _)⟩
    obtain ⟨r', hr', hyr'⟩ := hyr
    have hrr : ck hy r < ck hy r' := ck_strictMono hy ((hrm.trans_le (min_le_left _ _)).trans_le hr'.1)
    refine ⟨⟨h01.1.le, h01.2.le⟩, ?_⟩
    show 1 < ((crv y w).times ((crv y w).run (ck hy r))).encard
    refine one_lt_encard_iff.2 ⟨ck hy r, ck hy r', ⟨⟨h01.1.le, h01.2.le⟩, rfl⟩,
      ⟨⟨(ck_mem hy r').1.le, (ck_mem hy r').2.le⟩, ?_⟩, hrr.ne⟩
    rw [run_ck, run_ck, hyr']
  have := hfull _ _ (ck_mem hy t).1.le (ck_strictMono hy htm) (ck_mem hy m).2.le
  exact this.ne' (measure_mono_null hsub hsimple)

/-- An arc of `x` which lies on `y` starts after the merger. -/
theorem merged_before (hx : Ridge x z) (hy : Ridge y w) {ν : Measure ℝ}
    (hfull : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) {q s u : ℝ}
    (hsame : ν {a ∈ Ioo 0 (ck hx q) | (crv x z).run a ∈ (crv y w).trace} = 0)
    (hsu : s < u) (hsub : x '' Icc s u ⊆ range y) : q ≤ s := by
  by_contra h
  push Not at h
  set m := min u q with hm
  have hsm : s < m := lt_min hsu h
  have hI : Ioo (ck hx s) (ck hx m) ⊆ {a ∈ Ioo 0 (ck hx q) | (crv x z).run a ∈ (crv y w).trace} := by
    intro a ha
    have h01 : a ∈ Ioo (0 : ℝ) 1 := ⟨(ck_mem hx s).1.trans ha.1, ha.2.trans (ck_mem hx m).2⟩
    obtain ⟨r, rfl⟩ := exists_ck hx h01
    have hsr : s < r := (ck_strictMono hx).lt_iff_lt.1 ha.1
    have hrm : r < m := (ck_strictMono hx).lt_iff_lt.1 ha.2
    obtain ⟨r', hr'⟩ := hsub (mem_image_of_mem x ⟨hsr.le, hrm.le.trans (min_le_left _ _)⟩)
    refine ⟨⟨h01.1, ck_strictMono hx (hrm.trans_le (min_le_right _ _))⟩, ck hy r',
      ⟨(ck_mem hy r').1.le, (ck_mem hy r').2.le⟩, ?_⟩
    rw [run_ck, run_ck, hr']
  have := hfull _ _ (ck_mem hx s).1.le (ck_strictMono hx hsm) (ck_mem hx m).2.le
  exact this.ne' (measure_mono_null hI hsame)

/-- Two arcs with the same image, on two rays with a merger `(q₁, q₂)`: they start at matched times. -/
theorem mat_of_overlap (hx : Ridge x z) (hy : Ridge y w) {ν μ : Measure ℝ}
    (hfν : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b))
    (hfμ : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → 0 < μ (Ioo a b))
    {q₁ q₂ : ℝ} (hq : Mat x y q₁ q₂)
    (h1 : ν {a ∈ Ioo 0 (ck hx q₁) | (crv x z).run a ∈ (crv y w).trace} = 0)
    (h2 : μ {a ∈ Ioo 0 (ck hy q₂) | (crv y w).run a ∈ (crv x z).trace} = 0)
    (hm : μ {a ∈ unitInterval | (crv y w).run a ∈ (crv y w).multiple} = 0)
    {s u t v : ℝ} (hsu : s < u) (htv : t < v) (he : x '' Icc s u = y '' Icc t v) : Mat x y s t := by
  have hs : q₁ ≤ s := merged_before hx hy hfν h1 hsu (he ▸ image_subset_range y _)
  obtain ⟨t', -, hst, -⟩ := hq.later hs
  obtain ⟨e, he'⟩ := id hst
  have hbase : ((e ⟨s, self_mem_Ici⟩ : Ici t') : ℝ) = t' := iso_base e
  have hlt : t' < (e ⟨u, hsu.le⟩ : ℝ) := by
    have h := e.strictMono (show (⟨s, self_mem_Ici⟩ : Ici s) < ⟨u, hsu.le⟩ from hsu)
    have h' : (e ⟨s, self_mem_Ici⟩ : ℝ) < e ⟨u, hsu.le⟩ := h
    rwa [hbase] at h'
  have himg : y '' Icc t' (e ⟨u, hsu.le⟩ : ℝ) = x '' Icc s u := by
    apply Subset.antisymm
    · rintro p ⟨r', hr', rfl⟩
      have hr'0 : r' ∈ Ici t' := hr'.1
      set r := e.symm ⟨r', hr'0⟩ with hr
      have her : e r = ⟨r', hr'0⟩ := e.apply_symm_apply _
      have hru : r ≤ ⟨u, hsu.le⟩ := by
        rw [← e.le_iff_le, her]
        exact hr'.2
      refine ⟨r, ⟨r.2, hru⟩, ?_⟩
      rw [← he' r, her]
    · rintro p ⟨r, hr, rfl⟩
      refine ⟨e ⟨r, hr.1⟩, ⟨(e ⟨r, hr.1⟩).2, ?_⟩, he' ⟨r, hr.1⟩⟩
      exact e.monotone (show (⟨r, hr.1⟩ : Ici s) ≤ ⟨u, hsu.le⟩ from hr.2)
  have : t' = t := overlap_eq hy hfμ hm hlt htv (himg.trans he)
  exact this ▸ hst

/-- The length of a walk takes every positive value on the initial arcs. -/
theorem exists_length {ν : Measure ℝ} (hatom : ∀ a, ν {a} = 0) (h0 : ν (Iio 0) = 0) (h1 : ν (Ioi 1) = 0)
    (hfin : ∀ b < 1, ν (Iic b) < ⊤) (htop : ν univ = ⊤) {v : ℝ} (hv : 0 < v) :
    ∃ a ∈ Ioo (0 : ℝ) 1, (ν (Icc 0 a)).toReal = v := by
  have hIco : ν (Ico 0 1) = ⊤ := by
    have hsub : (univ : Set ℝ) ⊆ Iio 0 ∪ Ico 0 1 ∪ {1} ∪ Ioi 1 := by
      intro a _
      rcases lt_or_ge a 0 with h | h
      · exact Or.inl (Or.inl (Or.inl h))
      rcases lt_trichotomy a 1 with h' | h' | h'
      · exact Or.inl (Or.inl (Or.inr ⟨h, h'⟩))
      · exact Or.inl (Or.inr h')
      · exact Or.inr h'
    have hle : ν univ ≤ ν (Ico 0 1) := by
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
      rw [h1, add_zero]
      refine (measure_union_le _ _).trans ?_
      rw [hatom, add_zero]
      refine (measure_union_le _ _).trans ?_
      rw [h0, zero_add]
    rw [htop] at hle
    exact top_le_iff.1 hle
  have hU : (⋃ n : ℕ, Icc (0 : ℝ) (1 - 1 / (n + 2))) = Ico 0 1 := by
    ext a
    simp only [mem_iUnion, mem_Icc, mem_Ico]
    constructor
    · rintro ⟨n, h2, h3⟩
      have : (0 : ℝ) < 1 / (n + 2) := by positivity
      exact ⟨h2, by linarith⟩
    · rintro ⟨h2, h3⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < 1 - a by linarith)
      refine ⟨n, h2, ?_⟩
      have : (1 : ℝ) / (n + 2) ≤ 1 / (n + 1) := by
        apply one_div_le_one_div_of_le (by positivity)
        linarith
      linarith
  have hmono : Monotone fun n : ℕ => Icc (0 : ℝ) (1 - 1 / (n + 2)) := by
    intro m n hmn
    refine Icc_subset_Icc_right (sub_le_sub_left ?_ _)
    apply one_div_le_one_div_of_le (by positivity)
    have : (m : ℝ) ≤ n := by exact_mod_cast hmn
    linarith
  have hex : ∃ n : ℕ, ENNReal.ofReal v < ν (Icc (0 : ℝ) (1 - 1 / (n + 2))) := by
    rw [← lt_iSup_iff, ← hmono.measure_iUnion, hU, hIco]
    exact ENNReal.ofReal_lt_top
  obtain ⟨n, hn⟩ := hex
  set b : ℝ := 1 - 1 / (n + 2) with hb
  have hb1 : b < 1 := by
    have : (0 : ℝ) < 1 / (n + 2) := by positivity
    linarith
  have hb0 : 0 ≤ b := by
    have : (1 : ℝ) / (n + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    linarith
  set μ := ν.restrict (Icc 0 b) with hμ
  have hfinμ : IsFiniteMeasure μ :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono Icc_subset_Iic_self).trans_lt (hfin b hb1)⟩
  have : NullSingletonClass μ := ⟨fun a => le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (hatom a)) zero_le⟩
  have hIoc : ∀ a ∈ Icc 0 b, μ (Ioc 0 a) = ν (Icc 0 a) := by
    intro a ha
    rw [Measure.restrict_apply measurableSet_Ioc,
      inter_eq_left.2 (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ha.2))]
    refine le_antisymm (measure_mono Ioc_subset_Icc_self) ?_
    have : Icc (0 : ℝ) a ⊆ {0} ∪ Ioc 0 a := fun c hc => by
      rcases eq_or_lt_of_le hc.1 with h | h
      · exact Or.inl h.symm
      · exact Or.inr ⟨h, hc.2⟩
    exact (measure_mono this).trans ((measure_union_le _ _).trans (by rw [hatom, zero_add]))
  set f : ℝ → ℝ := fun a => ∫ _ in (0 : ℝ)..a, (1 : ℝ) ∂μ with hf
  have hfc : Continuous f :=
    intervalIntegral.continuous_primitive (fun _ _ => intervalIntegrable_const) 0
  have hfv : ∀ a ∈ Icc 0 b, f a = (ν (Icc 0 a)).toReal := by
    intro a ha
    simp only [hf]
    rw [intervalIntegral.integral_of_le ha.1, setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hIoc a ha]
  have hf0 : f 0 = 0 := by simp [hf]
  have hvb : v ≤ f b := by
    rw [hfv b ⟨hb0, le_rfl⟩]
    have hne : ν (Icc 0 b) ≠ ⊤ := ((measure_mono Icc_subset_Iic_self).trans_lt (hfin b hb1)).ne
    exact ((ENNReal.ofReal_lt_iff_lt_toReal hv.le hne).1 hn).le
  obtain ⟨a, ha, hav⟩ := intermediate_value_Icc hb0 hfc.continuousOn ⟨hf0.symm ▸ hv.le, hvb⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hv.ne (hf0.symm.trans hav)
  exact ⟨a, ⟨lt_of_le_of_ne ha.1 ha0.symm, ha.2.trans_lt hb1⟩, (hfv a ha).symm.trans hav⟩

/-- The last time before `s` at which `Z` is at most `l`. -/
def lastLevel (Z : ℝ → ℝ) (s l : ℝ) : ℝ := sSup {r | r ≤ s ∧ Z r ≤ l}

theorem lastTime_eq_lastLevel (Z : ℝ → ℝ) (t u : ℝ) : lastTime Z t u = lastLevel Z t (Z t - u) := rfl

variable {Z : ℝ → ℝ}

theorem exists_below (hlow : Tendsto (fun t => sInf (Z '' Icc t 0)) atBot atBot) (hZ : Continuous Z) (s l : ℝ) :
    ∃ r ≤ s, Z r ≤ l := by
  set m := sInf (Z '' Icc (min s 0) 0) with hm
  obtain ⟨t, ht, htm⟩ := ((hlow.eventually (eventually_lt_atBot (min l m))).and (eventually_le_atBot (min s 0))).exists
  have hne : (Z '' Icc t 0).Nonempty := ⟨_, mem_image_of_mem Z ⟨htm.trans (min_le_right _ _), le_rfl⟩⟩
  obtain ⟨p, ⟨r, hr, rfl⟩, hp⟩ := exists_lt_of_csInf_lt hne ht
  have hrm : r < min s 0 := by
    by_contra h
    push Not at h
    have : m ≤ Z r := csInf_le (isCompact_Icc.image hZ).bddBelow (mem_image_of_mem Z ⟨h, hr.2⟩)
    exact absurd (hp.trans_le (min_le_right _ _)) (not_lt.2 this)
  exact ⟨r, hrm.le.trans (min_le_left _ _), hp.le.trans (min_le_left _ _)⟩

/-- The vertex at a level below the minimum between two times is the same seen from both. -/
theorem treeRel_lastLevel (hlow : Tendsto (fun t => sInf (Z '' Icc t 0)) atBot atBot) (hZ : Continuous Z) {s t l : ℝ}
    (hl : ∀ r ∈ uIcc s t, l ≤ Z r) : (lastLevel Z s l, lastLevel Z t l) ∈ treeRel Z := by
  wlog hst : s ≤ t generalizing s t with H
  · exact treeRel_symm (H (uIcc_comm s t ▸ hl) (le_of_not_ge hst))
  rw [uIcc_of_le hst] at hl
  have hbdd : ∀ q, BddAbove {r | r ≤ q ∧ Z r ≤ l} := fun q => ⟨q, fun r hr => hr.1⟩
  have hne : ∀ q, {r | r ≤ q ∧ Z r ≤ l}.Nonempty := fun q => exists_below hlow hZ q l
  have hcl : ∀ q, IsClosed {r | r ≤ q ∧ Z r ≤ l} := fun q =>
    (isClosed_le continuous_id continuous_const).inter (isClosed_le hZ continuous_const)
  have hmem : ∀ q, lastLevel Z q l ≤ q ∧ Z (lastLevel Z q l) ≤ l := fun q => (hcl q).csSup_mem (hne q) (hbdd q)
  by_cases hstrict : ∀ r ∈ Icc s t, l < Z r
  · have : {r | r ≤ t ∧ Z r ≤ l} = {r | r ≤ s ∧ Z r ≤ l} := by
      ext r
      refine ⟨fun hr => ⟨?_, hr.2⟩, fun hr => ⟨hr.1.trans hst, hr.2⟩⟩
      by_contra h
      exact absurd hr.2 (not_le.2 (hstrict r ⟨(not_le.1 h).le, hr.1⟩))
    have e : lastLevel Z t l = lastLevel Z s l := congrArg sSup this
    rw [e]
    exact treeRel_refl _ _
  push Not at hstrict
  obtain ⟨r₀, hr₀, hr₀l⟩ := hstrict
  have heq : ∀ q, s ≤ q → q ≤ t → l ≤ Z (lastLevel Z q l) → Z (lastLevel Z q l) = l :=
    fun q _ _ h => le_antisymm (hmem q).2 h
  have hval : ∀ q, s ≤ q → q ≤ t → Z (lastLevel Z q l) = l := by
    intro q hsq hqt
    refine le_antisymm (hmem q).2 ?_
    by_contra h
    push Not at h
    set a := lastLevel Z q l with ha
    rcases lt_or_ge a s with has | has
    · -- `Z` crosses the level between `a` and `s`
      have hs : l ≤ Z s := hl s ⟨le_rfl, hst⟩
      obtain ⟨c, hc, hcl'⟩ := intermediate_value_Icc has.le hZ.continuousOn ⟨h.le, hs⟩
      have : c ≤ a := le_csSup (hbdd q) ⟨hc.2.trans hsq, hcl'.le⟩
      have hca : c = a := le_antisymm this hc.1
      rw [hca] at hcl'
      exact h.ne hcl'
    · exact absurd (hl a ⟨has, (hmem q).1.trans hqt⟩) (not_le.2 h)
  have ha := hval s le_rfl hst
  have hb := hval t hst le_rfl
  have hab : lastLevel Z s l ≤ lastLevel Z t l :=
    csSup_le_csSup (hbdd t) (hne s) fun r hr => ⟨hr.1.trans hst, hr.2⟩
  refine ⟨ha.trans hb.symm, fun r hr => ?_⟩
  rw [uIcc_of_le hab] at hr
  show Z (lastLevel Z s l) ≤ Z r
  rw [ha]
  rcases le_or_gt s r with h | h
  · exact hl r ⟨h, hr.2.trans (hmem t).1⟩
  · rcases eq_or_lt_of_le hr.1 with h' | h'
    · rw [← h', ha]
    by_contra hcon
    push Not at hcon
    exact absurd (le_csSup (hbdd s) ⟨h.le, hcon.le⟩) (not_le.2 h')

end MoT.Pf.S21_O3a
