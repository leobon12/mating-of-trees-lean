import MoT.Pf.S19_N19_2g
import MoT.Pf.S19_N19_2b
import IGBlueprint.Lib.N36_2FinFieOrd
import IGBlueprint.Lib.N34_5FinEdgBase

/-!
# Node 19.N19.2, helpers: measurable data of one curve

Measurable versions of the walls, of the two walks at the start and of the fillings of the disks; the order in which a contour
visits two points, as a measurable event.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology Function
open scoped NNReal ENNReal Real Classical
open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N34_4 MoT MoT.Sfc
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_3Fin (ctr Smp)
open IGBlueprint.Lib.N34_5Fin hiding off fld
open IGBlueprint.Lib.N36_2Fin (swp measurable_swp law_swp)

namespace MoT.Pf.S19_N19_2

/-! ### The order of two points on a contour -/

/-- The contour hits `a` between the times `-n` and `q`, read at the rational times. -/
def Hit (c : Contour) (a : ℂ) (q : ℚ) (n : ℕ) : Prop :=
  ∀ m : ℕ, ∃ r : ℚ, -(n : ℝ) ≤ r ∧ (r : ℝ) ≤ q ∧ ‖c.η r - a‖ < 1 / (m + 1)

/-- The contour visits `a` before `b`. -/
def Bef (c : Contour) (a b : ℂ) : Prop := ∃ q : ℚ, (∃ n, Hit c a q n) ∧ ¬ ∃ n, Hit c b q n

theorem measurable_eta (t : ℝ) : Measurable fun c : Contour => c.η t := by
  have h : Measurable fun c : Contour => (c.η, decide (Continuous c.η)) := comap_measurable _
  exact (measurable_pi_apply t).comp (measurable_fst.comp h)

theorem measurableSet_bef (a b : ℂ) : MeasurableSet {c : Contour | Bef c a b} := by
  have hh : ∀ (a : ℂ) (q : ℚ) (n : ℕ), MeasurableSet {c : Contour | Hit c a q n} := by
    intro a q n
    unfold Hit
    simp only [ofPred_forall, ofPred_exists]
    refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun r => ?_
    by_cases h : -(n : ℝ) ≤ r ∧ (r : ℝ) ≤ q
    · have e : {c : Contour | -(n : ℝ) ≤ r ∧ (r : ℝ) ≤ q ∧ ‖c.η r - a‖ < 1 / (m + 1)}
          = {c : Contour | ‖c.η r - a‖ < 1 / (m + 1)} := by
        ext c; exact ⟨fun x => x.2.2, fun x => ⟨h.1, h.2, x⟩⟩
      rw [e]
      exact measurableSet_lt ((measurable_eta r).sub_const a).norm measurable_const
    · have e : {c : Contour | -(n : ℝ) ≤ r ∧ (r : ℝ) ≤ q ∧ ‖c.η r - a‖ < 1 / (m + 1)} = ∅ := by
        ext c; exact ⟨fun x => (h ⟨x.1, x.2.1⟩).elim, fun x => x.elim⟩
      rw [e]
      exact MeasurableSet.empty
  have h1 : ∀ (a : ℂ) (q : ℚ), MeasurableSet {c : Contour | ∃ n, Hit c a q n} := by
    intro a q
    rw [ofPred_exists]
    exact MeasurableSet.iUnion fun n => hh a q n
  unfold Bef
  rw [ofPred_exists]
  exact MeasurableSet.iUnion fun q => (h1 a q).inter (h1 b q).compl

/-- A contour of area type: it hits `a` by the time `q` exactly if its first time at `a` is at most `q`. -/
theorem hit_iff {c : Contour} (hc : c.atArea) (a : ℂ) (q : ℚ) : (∃ n, Hit c a q n) ↔ c.through a ≤ q := by
  have hcont := hc.1.1
  set S := c.η ⁻¹' {a} with hS
  have hne : S.Nonempty := by
    obtain ⟨t, ht⟩ := hc.2.1 a
    exact ⟨t, ht⟩
  have hcl : IsClosed S := isClosed_singleton.preimage hcont
  have hbd : BddBelow S := by
    have h1 : ∀ᶠ t in atBot, pt (c.η t) ∈ ({pt a}ᶜ : Set Sph) :=
      hc.1.2.1.eventually_mem (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty a).symm)
    obtain ⟨N, hN⟩ := eventually_atBot.1 h1
    refine ⟨N, fun t ht => ?_⟩
    by_contra h
    exact hN t (le_of_lt (not_le.1 h)) (congrArg pt ht)
  have hmem : c.through a ∈ S := hcl.csInf_mem hne hbd
  constructor
  · rintro ⟨n, hn⟩
    have hk : IsCompact (Icc (-(n : ℝ)) q) := isCompact_Icc
    choose r hr1 hr2 hr3 using hn
    have hrm : ∀ m, (r m : ℝ) ∈ Icc (-(n : ℝ)) q := fun m => ⟨hr1 m, hr2 m⟩
    obtain ⟨t, ht, φ, hφ, hlim⟩ := hk.tendsto_subseq hrm
    have h1 : Tendsto (fun m => c.η (r (φ m))) atTop (𝓝 (c.η t)) := (hcont.tendsto t).comp hlim
    have h2 : Tendsto (fun m => c.η (r (φ m))) atTop (𝓝 a) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun m => (hr3 (φ m)).le) ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    have h3 : t ∈ S := tendsto_nhds_unique h1 h2
    exact le_trans (csInf_le hbd h3) ht.2
  · intro h
    obtain ⟨n, hn⟩ := exists_nat_ge (-(c.through a) + 1)
    refine ⟨n, fun m => ?_⟩
    have hε : (0 : ℝ) < 1 / (m + 1) := by positivity
    have hnh : {t : ℝ | ‖c.η t - a‖ < 1 / (m + 1)} ∈ 𝓝 (c.through a) := by
      refine (isOpen_lt ((hcont.sub continuous_const).norm) continuous_const).mem_nhds ?_
      show ‖c.η (c.through a) - a‖ < 1 / (m + 1)
      rw [show c.η (c.through a) = a from hmem, sub_self, norm_zero]
      exact hε
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hnh
    obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show c.through a - min δ 1 < c.through a by
      have := lt_min hδ one_pos; linarith)
    refine ⟨r, ?_, le_trans hr2.le h, hball ?_⟩
    · have := min_le_right δ 1
      linarith
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have := min_le_left δ 1
      constructor <;> linarith

theorem bef_iff {c : Contour} (hc : c.atArea) (a b : ℂ) : Bef c a b ↔ c.through a < c.through b := by
  unfold Bef
  simp only [hit_iff hc, not_le]
  constructor
  · rintro ⟨q, h1, h2⟩
    exact lt_of_le_of_lt h1 h2
  · intro h
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn h
    exact ⟨q, h1.le, h2⟩

/-- Two different points are first visited at different times. -/
theorem through_ne {c : Contour} (hc : c.atArea) {a b : ℂ} (hab : a ≠ b) : c.through a ≠ c.through b := by
  have h : ∀ w : ℂ, c.η (c.through w) = w := by
    intro w
    have hcont := hc.1.1
    have hne : (c.η ⁻¹' {w}).Nonempty := by
      obtain ⟨t, ht⟩ := hc.2.1 w
      exact ⟨t, ht⟩
    have hbd : BddBelow (c.η ⁻¹' {w}) := by
      have h1 : ∀ᶠ t in atBot, pt (c.η t) ∈ ({pt w}ᶜ : Set Sph) :=
        hc.1.2.1.eventually_mem (isOpen_compl_singleton.mem_nhds (OnePoint.coe_ne_infty w).symm)
      obtain ⟨N, hN⟩ := eventually_atBot.1 h1
      refine ⟨N, fun t ht => ?_⟩
      by_contra h
      exact hN t (le_of_lt (not_le.1 h)) (congrArg pt ht)
    exact (isClosed_singleton.preimage hcont).csInf_mem hne hbd
  intro e
  exact hab (by rw [← h a, e, h b])

/-! ### Measurable versions -/

namespace Setting

variable {k : ℝ} (s : Setting k)

structure Data where
  oc : ℕ → Set Walls
  hoc : ∀ n, MeasurableSet (oc n)
  occ_ae : ∀ n, ∀ᵐ g ∂plaw (sd k), (s.Wa g ∈ oc n ↔ s.occ n g)
  wm : PlaneField → Walls
  hwm : Measurable wm
  wm_ae : ∀ᵐ g ∂plaw (sd k), wm g = s.Wa g
  rm : PlaneField → Curve × Curve
  hrm : Measurable rm
  rm_ae : ∀ᵐ g ∂plaw (sd k), rm g = rootWalks k (ctr k g)
  fr : Curve → Curve × Curve
  hfr : Measurable fr
  fr_ae : ∀ᵐ g ∂plaw (sd k), fr (pst k s.q s.j0 g) = rootWalks k (ctr k g)
  fm : ℕ → PlaneField → Curve
  hfm : ∀ n, Measurable (fm n)
  fm_ae : ∀ n, ∀ᵐ g ∂plaw (sd k), s.occ n g → fm n g = s.fil n g

theorem wa_aem : AEMeasurable s.Wa (plaw (sd k)) := (((s.base 0).walls s.j0).1 .right).1

theorem sc_aem : AEMeasurable s.sc (plaw (sd k)) :=
  (IGBlueprint.Lib.N32_3Fin.kernelStep s.flow s.version (s.q s.j0) (s.L s.j0) (s.R s.j0)
    ((s.base 0).left s.j0).2 ((s.base 0).right s.j0).2).1

/-- **A measurable version of the filling of a disk**: it is read from the walls and the whole section. -/
theorem exists_fil (n : ℕ) : ∃ f : PlaneField → Curve, Measurable f ∧ ∀ᵐ g ∂plaw (sd k), s.occ n g → f g = s.fil n g := by
  have hk := s.flow
  obtain ⟨C, hC⟩ := s.exists_code n
  choose g hgm hg using fun φ : HTest => reader_off C (s.q s.j0) φ (fun _ => (0 : ℝ)) measurable_const k
  obtain ⟨N, hN, hNe⟩ := exists_field_of g hgm
  have hW := s.wa_aem
  have hS := s.sc_aem
  set pf : PlaneField → Patch := fun x => ⟨⊤, hS.mk s.sc x⟩ with hpf
  have hpfm : Measurable pf := by
    refine measurable_comap_iff.2 (Measurable.prodMk measurable_const (measurable_pi_iff.2 fun ψ => ?_))
    have e : (fun x => (pf x).read ψ) = fun x => hS.mk s.sc x ψ := by
      funext x
      have h1 : tsupport ψ ⊆ points (pf x).dom := fun _ _ => trivial
      rw [Patch.read, ite_eq_left h1]
      show hS.mk s.sc x (asTest ⊤ ψ) = _
      refine congrArg _ ?_
      ext z
      rw [N2_3.coe_asTest _ h1]
    show Measurable fun x => (pf x).read ψ
    rw [e]
    exact (LQGMetric.measurable_distOn_apply ψ).comp hS.measurable_mk
  refine ⟨fun x => plainFill (dual k) (-N (hW.mk s.Wa x, pf x)),
    (meas_fill_neg hk).comp (hN.comp (hW.measurable_mk.prodMk hpfm)), ?_⟩
  filter_upwards [hC, hW.ae_eq_mk, hS.ae_eq_mk, s.typ_ae] with x hc e1 e2 T h
  have O := hc h.1
  have e3 : N (s.Wa x, pf x) = s.raw n x := by
    refine hNe _ _ fun φ => hg φ (s.Wa x) (pf x) _ O (s.sc x) (fun _ _ => trivial) fun ψ _ => ?_
    have h1 : tsupport ψ ⊆ points (pf x).dom := fun _ _ => trivial
    have h2 : (pf x).read ψ = s.sc x ψ := by
      rw [Patch.read, ite_eq_left h1]
      show hS.mk s.sc x (asTest ⊤ ψ) = _
      rw [← e2]
      refine congrArg _ ?_
      ext z
      rw [N2_3.coe_asTest _ h1]
    rw [h2, zero_mul, add_zero]
  show plainFill (dual k) (-N (hW.mk s.Wa x, pf x)) = _
  rw [← e1, e3]
  rfl

theorem exists_data : Nonempty s.Data := by
  have hk := s.flow
  choose oc hoc hocc using s.exists_occ
  have hW := s.wa_aem
  have hl : Smp k 0 (π / 2) (s.L s.j0) := by
    have := ((s.base 0).left s.j0).2
    rwa [s.q0] at this
  have hr : Smp k 0 (-π / 2) (s.R s.j0) := by
    have := ((s.base 0).right s.j0).2
    rwa [s.q0] at this
  obtain ⟨hp, f, hf, hfe⟩ := (s.base 0).past s.j0
  have hroot : ∀ᵐ g ∂plaw (sd k), rootWalks k (ctr k g) = (planeBranch 0 (s.L s.j0 g), planeBranch 0 (s.R s.j0 g)) :=
    (rootWalks_spec hk).2 (plaw (sd k)) id _ _ (isProb_plaw (good hk)) hl hr
  have hfr : ∀ᵐ g ∂plaw (sd k), f (pst k s.q s.j0 g) = rootWalks k (ctr k g) := by
    filter_upwards [hfe, hroot] with g h1 h2
    rw [h2]
    refine h1.trans ?_
    rw [s.q0]
  choose fm hfm hfme using s.exists_fil
  exact ⟨{
    oc := oc
    hoc := hoc
    occ_ae := hocc
    wm := hW.mk s.Wa
    hwm := hW.measurable_mk
    wm_ae := hW.ae_eq_mk.mono fun _ h => h.symm
    rm := fun g => f (hp.mk _ g)
    hrm := hf.comp hp.measurable_mk
    rm_ae := by
      filter_upwards [hp.ae_eq_mk, hfr] with g h1 h2
      rw [← h1, h2]
    fr := f
    hfr := hf
    fr_ae := hfr
    fm := fm
    hfm := hfm
    fm_ae := hfme }⟩

end Setting

end MoT.Pf.S19_N19_2
