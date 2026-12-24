import MoT.Pf.S20_N20_3c
import MoT.Pf.S17_N17Wa

/-!
# Node 20.N20.3, one curve and one field

The curve `c` in its area time is fixed, its two walks at a time `r` do not depend on the field `h`, and the
quantum clock
`θ r = clock (planeArea γ h) c r` does. `Sample` collects the facts about `h` which hold almost surely. Then:

* at a mark the continuous pair is the net length up to the merger with the walk at `0`, up to a defect which is
  nonnegative,
  and multiplied by `e^{γ/2}` when the field is raised by `1` near the mark;
* if the defect vanishes at all marks, the same holds for the defect of the net length at the merger of two walks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_3

open MoT MoT.Sfc MoT.Pf.S19_N5a

variable {γ : ℝ} {c : Contour} {z : ℕ → ℂ} {H : PlaneField} {i : Side} {f : ℂ → ℝ}

/-- The facts about one field and one curve. -/
structure Sample (γ : ℝ) (c : Contour) (z : ℕ → ℂ) (H : PlaneField) : Prop where
  clk : ∃ θ : ℝ ≃o ℝ, (∀ t, θ t = clock (planeArea γ H) c t) ∧ θ 0 = 0 ∧ c = retime (quantumCurve γ H c) θ
  mt : MeasureTime (planeArea γ H) (quantumCurve γ H c)
  pair : IsPair γ H (quantumCurve γ H c) (lengthPair γ H (quantumCurve γ H c))
  walks : ∀ᵐ u : ℝ,
    GoodWalks γ H (quantumCurve γ H c) (markTimes (quantumCurve γ H c) z ∪ {0} ∪ {u})

/-- The quantum clock. -/
abbrev Θ (γ : ℝ) (c : Contour) (H : PlaneField) (r : ℝ) : ℝ := clock (planeArea γ H) c r

/-- The continuous pair. -/
abbrev Z (γ : ℝ) (c : Contour) (H : PlaneField) : ℝ → ℝ × ℝ := lengthPair γ H (quantumCurve γ H c)

/-- The visit of the mark `k`, in area time. -/
abbrev vt (c : Contour) (z : ℕ → ℂ) (k : ℕ) : ℝ := c.through (z k)

/-- The length of the walk at `r` up to the position `p`. -/
abbrev ln (γ : ℝ) (c : Contour) (i : Side) (H : PlaneField) (r p : ℝ) : ℝ :=
  (wallLen γ H (W γ c i r) (Icc 0 p)).toReal

/-! ### The curve -/

theorem preimage_bdd (hc : c.atArea) (w : ℂ) : BddBelow (c.η ⁻¹' {w}) := by
  have h1 : ∀ᶠ t in atBot, pt (c.η t) ≠ pt w :=
    hc.1.2.1.eventually (isOpen_compl_singleton.mem_nhds (OnePoint.infty_ne_coe w))
  obtain ⟨a, ha⟩ := eventually_atBot.1 h1
  refine ⟨a, fun t ht => ?_⟩
  by_contra h2
  exact ha t (not_le.1 h2).le (congrArg pt ht)

theorem eta_through (hc : c.atArea) (w : ℂ) : c.η (c.through w) = w :=
  (isClosed_singleton.preimage hc.1.1).csInf_mem (hc.2.1 w) (preimage_bdd hc w)

/-! ### The quantum curve -/

theorem eta_eq (S : Sample γ c z H) (_hc : c.atArea) :
    ∃ θ : ℝ ≃o ℝ, (∀ t, θ t = Θ γ c H t) ∧ θ 0 = 0 ∧ quantumCurve γ H c = retime c θ.symm := by
  obtain ⟨θ, h1, h2, h3⟩ := S.clk
  refine ⟨θ, h1, h2, ?_⟩
  have h4 : c.η = (quantumCurve γ H c).η ∘ θ := congrArg Contour.η h3
  have h5 : (quantumCurve γ H c).η = c.η ∘ θ.symm := by
    rw [h4]
    funext u
    simp
  calc quantumCurve γ H c = ⟨(quantumCurve γ H c).η⟩ := rfl
    _ = retime c θ.symm := by rw [h5]; rfl

variable (S : Sample γ c z H) (hc : c.atArea)
include S hc

theorem walk_eta (r : ℝ) (j : Side) : walk (γ ^ 2) (quantumCurve γ H c) (Θ γ c H r) j = W γ c j r := by
  obtain ⟨θ, h1, -, h3⟩ := eta_eq S hc
  rw [h3, walk_retime (γ ^ 2) hc.2.2 θ.symm, ← h1, θ.symm_apply_apply]

theorem walk_eta' (r : ℝ) (j : Side) : W γ (quantumCurve γ H c) j (Θ γ c H r) = W γ c j r := walk_eta S hc r j

theorem eta_at (r : ℝ) : (quantumCurve γ H c).η (Θ γ c H r) = c.η r := by
  obtain ⟨θ, h1, -, h3⟩ := eta_eq S hc
  rw [h3, ← h1]
  show c.η (θ.symm (θ r)) = c.η r
  rw [θ.symm_apply_apply]

theorem eta_cont : Continuous (quantumCurve γ H c).η := by
  obtain ⟨θ, -, -, h3⟩ := eta_eq S hc
  rw [h3]
  exact hc.1.1.comp θ.symm.continuous

theorem interval_eta (r s : ℝ) :
    (quantumCurve γ H c).interval (Θ γ c H r) (Θ γ c H s) = c.interval r s := by
  obtain ⟨θ, h1, -, h3⟩ := eta_eq S hc
  rw [h3, ← h1, ← h1]
  show (c.η ∘ θ.symm) '' Icc (θ r) (θ s) = c.η '' Icc r s
  rw [image_comp, OrderIso.image_Icc, θ.symm_apply_apply, θ.symm_apply_apply]

theorem theta_mono : StrictMono (Θ γ c H) ∧ Continuous (Θ γ c H) ∧ Θ γ c H 0 = 0 := by
  obtain ⟨θ, h1, h2, -⟩ := eta_eq S hc
  have e : Θ γ c H = θ := funext fun t => (h1 t).symm
  rw [e]
  exact ⟨θ.strictMono, θ.continuous, h2⟩

theorem mark_eta (k : ℕ) : (quantumCurve γ H c).through (z k) = Θ γ c H (vt c z k) := by
  obtain ⟨θ, h1, -, h3⟩ := eta_eq S hc
  have e : (quantumCurve γ H c).η ⁻¹' {z k} = θ '' (c.η ⁻¹' {z k}) := by
    rw [h3, θ.image_eq_preimage_symm]
    rfl
  show sInf ((quantumCurve γ H c).η ⁻¹' {z k}) = _
  rw [e, ← h1]
  exact (θ.map_csInf' (hc.2.1 (z k)) (preimage_bdd hc (z k))).symm

theorem mark_mem (k : ℕ) (u : Set ℝ) : Θ γ c H (vt c z k) ∈ markTimes (quantumCurve γ H c) z ∪ {0} ∪ u :=
  Or.inl (Or.inl ⟨k, mark_eta S hc k⟩)

theorem zero_mem (u : Set ℝ) : Θ γ c H 0 ∈ markTimes (quantumCurve γ H c) z ∪ {0} ∪ u :=
  Or.inl (Or.inr (theta_mono S hc).2.2)

omit hc in
/-- The walks at the marks and at `0` are good. -/
theorem good0 : ∃ u : ℝ, GoodWalks γ H (quantumCurve γ H c) (markTimes (quantumCurve γ H c) z ∪ {0} ∪ {u}) :=
  S.walks.exists

/-- The net length of two walks, read at a common tail. -/
theorem net_tail {T : Set ℝ} (G : GoodWalks γ H (quantumCurve γ H c) T) {r s : ℝ} (hr : Θ γ c H r ∈ T)
    (hs : Θ γ c H s ∈ T) (hrs : r ≠ s) {p q : ℝ} (hpq : (p, q) ∈ (W γ c i r).tailPairs (W γ c i s)) :
    netLen γ H (W γ c i r) (W γ c i s) = ln γ c i H r p - ln γ c i H s q := by
  have h1 := netLen_tail G hr hs ((theta_mono S hc).1.injective.ne hrs) i (p := p) (q := q)
    (by rw [walk_eta S hc, walk_eta S hc]; exact hpq)
  rwa [walk_eta S hc, walk_eta S hc] at h1

/-- The merger of the walks at two times. -/
theorem merger_c {T : Set ℝ} (G : GoodWalks γ H (quantumCurve γ H c) T) {r s : ℝ} (hr : Θ γ c H r ∈ T)
    (hs : Θ γ c H s ∈ T) (hrs : r ≠ s) (j : Side) :
    (mp γ c j r s, mp γ c j s r) ∈ (W γ c j r).tailPairs (W γ c j s) := by
  have h1 := (merger_mem (i := j) G hr hs ((theta_mono S hc).1.injective.ne hrs)).1
  simp only [mp, W] at h1 ⊢
  rwa [walk_eta S hc, walk_eta S hc] at h1

/-- The increments of the boundary length from `0`, split at `s`. -/
theorem split {T : Set ℝ} (G : GoodWalks γ H (quantumCurve γ H c) T) {r s : ℝ} (h0 : Θ γ c H 0 ∈ T)
    (hr : Θ γ c H r ∈ T) (hs : Θ γ c H s ∈ T) (j : Side) :
    increment γ H (quantumCurve γ H c) j 0 (Θ γ c H r) =
      netLen γ H (W γ c j s) (W γ c j 0) + netLen γ H (W γ c j r) (W γ c j s) := by
  have e0 : (0 : ℝ) = Θ γ c H 0 := (theta_mono S hc).2.2.symm
  conv_lhs => rw [e0]
  rw [increment_add G h0 hs hr j]
  unfold increment
  rw [walk_eta S hc, walk_eta S hc, walk_eta S hc]

/-- The walks of two times stay in the image of the interval up to their merger. -/
theorem sub_c {T : Set ℝ} (G : GoodWalks γ H (quantumCurve γ H c) T) {r s : ℝ} (hr : Θ γ c H r ∈ T)
    (hs : Θ γ c H s ∈ T) (hrs : r < s) (j : Side) :
    (W γ c j r).run '' Icc 0 (mp γ c j r s) ⊆ pt '' c.interval r s ∧
      (W γ c j s).run '' Icc 0 (mp γ c j s r) ⊆ pt '' c.interval r s := by
  have hne := (theta_mono S hc).1.injective.ne hrs.ne
  have h1 := MoT.Pf.S20_N1.walk_sub G (eta_cont S hc) hr hs ((theta_mono S hc).1 hrs) j
  have h2 := mp_snd (i := j) G hr hs hne
  change (W γ (quantumCurve γ H c) j (Θ γ c H r)).run '' Icc 0 (mp γ (quantumCurve γ H c) j (Θ γ c H r) (Θ γ c H s))
      ⊆ pt '' (quantumCurve γ H c).interval (Θ γ c H r) (Θ γ c H s) ∧
    (W γ (quantumCurve γ H c) j (Θ γ c H s)).run '' Icc 0
        ((W γ (quantumCurve γ H c) j (Θ γ c H r)).merger (W γ (quantumCurve γ H c) j (Θ γ c H s))).2
      ⊆ pt '' (quantumCurve γ H c).interval (Θ γ c H r) (Θ γ c H s) at h1
  rw [h2] at h1
  simp only [mp] at h1 ⊢
  rwa [walk_eta' S hc, walk_eta' S hc, interval_eta S hc] at h1

omit S hc

/-! ### The identity at a mark -/

/-- The defect at the mark `k`. -/
def defect (γ : ℝ) (c : Contour) (z : ℕ → ℂ) (i : Side) (H : PlaneField) (k : ℕ) : ℝ :=
  coord i (Z γ c H (Θ γ c H (vt c z k))) - netLen γ H (W γ c i (vt c z k)) (W γ c i 0)

/-- A time at which everything holds. -/
def Good (γ : ℝ) (c : Contour) (z : ℕ → ℂ) (i : Side) (H : PlaneField) (r : ℝ) : Prop :=
  GoodWalks γ H (quantumCurve γ H c) (markTimes (quantumCurve γ H c) z ∪ {0} ∪ {Θ γ c H r}) ∧
    coord i (Z γ c H (Θ γ c H r)) = increment γ H (quantumCurve γ H c) i 0 (Θ γ c H r)

theorem coord_cont {g : ℝ → ℝ × ℝ} (hg : Continuous g) (i : Side) : Continuous fun t => coord i (g t) := by
  cases i
  · exact hg.fst
  · exact hg.snd

/-- The defect is the limit of the lengths of the short walks next to the mark. -/
theorem defect_lim (S : Sample γ c z H) (hc : c.atArea) {k : ℕ} {r : ℕ → ℝ}
    (hr : Tendsto r atTop (𝓝 (vt c z k))) (hgt : ∀ j, vt c z k < r j) (hg : ∀ j, Good γ c z i H (r j)) :
    (∀ j, (W γ c i (r j)).run '' Icc 0 (mp γ c i (r j) (vt c z k)) ⊆ pt '' c.interval (vt c z k) (r j) ∧
        mp γ c i (r j) (vt c z k) < 1) ∧
      Tendsto (fun j => ln γ c i H (r j) (mp γ c i (r j) (vt c z k))) atTop (𝓝 (defect γ c z i H k)) := by
  set v := vt c z k with hv
  have hmem : ∀ j, Θ γ c H (r j) ∈ markTimes (quantumCurve γ H c) z ∪ {0} ∪ {Θ γ c H (r j)} := fun j => Or.inr rfl
  have harc : ∀ j, (W γ c i v).run '' Icc 0 (mp γ c i v (r j)) ⊆ pt '' c.interval v (r j) ∧
      (W γ c i (r j)).run '' Icc 0 (mp γ c i (r j) v) ⊆ pt '' c.interval v (r j) := fun j =>
    sub_c S hc (hg j).1 (mark_mem S hc k _) (hmem j) (hgt j) i
  have hpair : ∀ j, mp γ c i (r j) v < 1 := fun j =>
    (merger_c S hc (hg j).1 (hmem j) (mark_mem S hc k _) (hgt j).ne' i).1.2
  refine ⟨fun j => ⟨(harc j).2, hpair j⟩, ?_⟩
  have key : ∀ j, ln γ c i H (r j) (mp γ c i (r j) v) =
      (coord i (Z γ c H (Θ γ c H (r j))) - netLen γ H (W γ c i v) (W γ c i 0)) +
        ln γ c i H v (mp γ c i v (r j)) := by
    intro j
    have h1 := split S hc (hg j).1 (zero_mem S hc _) (hmem j) (mark_mem S hc k _) i
    have h2 := net_tail S hc (hg j).1 (hmem j) (mark_mem S hc k _) (hgt j).ne'
      (merger_c S hc (hg j).1 (hmem j) (mark_mem S hc k _) (hgt j).ne' i)
    rw [(hg j).2, h1, h2]
    ring
  have hZ : Tendsto (fun j => coord i (Z γ c H (Θ γ c H (r j)))) atTop (𝓝 (coord i (Z γ c H (Θ γ c H v)))) :=
    ((coord_cont S.pair.1 i).comp (theta_mono S hc).2.1).continuousAt.tendsto.comp hr
  obtain ⟨u, G0⟩ := good0 S
  have h0 : Tendsto (fun j => ln γ c i H v (mp γ c i v (r j))) atTop (𝓝 0) := by
    have hK := shrink_pt hc.1.1 (l := atTop) (u := fun _ => v) (w := r) (tendsto_const_nhds (x := v)) hr
    have := len_tendsto_zero (i := i) G0 (mark_mem S hc k _) hK (p := fun j => mp γ c i v (r j))
      (Eventually.of_forall fun j => by
        rw [walk_eta' S hc]
        exact (harc j).1)
    simpa only [ln, walk_eta' S hc] using this
  have := (hZ.sub_const (netLen γ H (W γ c i v) (W γ c i 0))).add h0
  rw [add_zero] at this
  exact this.congr fun j => (key j).symm

/-! ### Two fields at once -/

/-- Raising the field by `f` changes the quantum clock by a Lipschitz function of the old one. -/
theorem theta_raise (S : Sample γ c z H) (hc : c.atArea) (hA : AreaReadings γ (restrictField deletedPlane H))
    {f : ℂ → ℝ} (hf : Continuous f) (hs : HasCompactSupport f) :
    ∃ F : ℝ → ℝ, (∃ K, LipschitzWith K F) ∧ ∀ r, Θ γ c (H + regular ⊤ f) r = F (Θ γ c H r) := by
  set η := quantumCurve γ H c with hη
  set w : ℂ → ℝ := fun x => Real.exp (γ * f x) with hw
  have hwc : Continuous w := Real.continuous_exp.comp (continuous_const.mul hf)
  have hηc : Continuous η.η := eta_cont S hc
  have hwη : Continuous fun s => w (η.η s) := hwc.comp hηc
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous hf
  refine ⟨fun u => ∫ s in (0 : ℝ)..u, w (η.η s), ⟨(Real.exp (|γ| * C)).toNNReal, ?_⟩, fun r => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, Real.dist_eq, Real.dist_eq,
      intervalIntegral.integral_interval_sub_left (hwη.intervalIntegrable _ _) (hwη.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.2 ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (by simpa using hC (η.η s)) (abs_nonneg _)
  · have hμ : planeArea γ (H + regular ⊤ f) =
        (planeArea γ H).withDensity fun x => ENNReal.ofReal (w x) :=
      MoT.Pf.S17_N17W.planeArea_add γ H hA f hf hs
    have part : ∀ a b : ℝ, a ≤ b →
        ((planeArea γ (H + regular ⊤ f)) (c.interval a b)).toReal =
          ∫ s in (Θ γ c H a)..(Θ γ c H b), w (η.η s) := by
      intro a b hab
      have hab' : Θ γ c H a ≤ Θ γ c H b := (theta_mono S hc).1.monotone hab
      rw [← interval_eta S hc a b, ← hη]
      have hcomp : IsCompact (η.interval (Θ γ c H a) (Θ γ c H b)) := isCompact_Icc.image hηc
      have hfin : planeArea γ H (η.interval (Θ γ c H a) (Θ γ c H b)) < ⊤ := by
        rw [S.mt _ _ hab']
        exact ENNReal.ofReal_lt_top
      have hint : IntegrableOn w (η.interval (Θ γ c H a) (Θ γ c H b)) (planeArea γ H) := by
        obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hwc.continuousOn
        exact Measure.integrableOn_of_bounded hfin.ne hwc.aestronglyMeasurable
          (ae_restrict_of_forall_mem hcomp.measurableSet hM)
      rw [hμ, withDensity_apply _ hcomp.measurableSet,
        ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun x => (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun x => (Real.exp_pos _).le)]
      exact MoT.Pf.S17_N17W.integral_interval (planeArea γ H) η hηc S.mt w hwc _ _ hab'
    have h00 : Θ γ c H 0 = 0 := (theta_mono S hc).2.2
    show clock (planeArea γ (H + regular ⊤ f)) c r = ∫ s in (0 : ℝ)..(Θ γ c H r), w (η.η s)
    unfold clock
    split_ifs with h
    · rw [part 0 r h, h00]
    · rw [part r 0 (not_le.1 h).le, h00, intervalIntegral.integral_symm, neg_neg]

/-- There are times next to the mark at which both fields are good. -/
theorem exists_good (S : Sample γ c z H) (S' : Sample γ c z (H + regular ⊤ (f : ℂ → ℝ))) (hc : c.atArea)
    (hA : AreaReadings γ (restrictField deletedPlane H)) (hf : Continuous f) (hs : HasCompactSupport f) (i : Side)
    (v : ℝ) :
    ∃ r : ℕ → ℝ, Tendsto r atTop (𝓝 v) ∧
      ∀ j, v < r j ∧ Good γ c z i H (r j) ∧ Good γ c z i (H + regular ⊤ f) (r j) := by
  obtain ⟨F, ⟨K, hK⟩, hF⟩ := theta_raise S hc hA hf hs
  obtain ⟨θ, h1, -, -⟩ := eta_eq S hc
  obtain ⟨θ', h1', -, -⟩ := eta_eq S' hc
  have good_ae : ∀ {G : PlaneField}, Sample γ c z G → ∀ᵐ u : ℝ,
      GoodWalks γ G (quantumCurve γ G c) (markTimes (quantumCurve γ G c) z ∪ {0} ∪ {u}) ∧
        coord i (Z γ c G u) = increment γ G (quantumCurve γ G c) i 0 u := fun SG => by
    filter_upwards [SG.walks, SG.pair.2] with u a b
    exact ⟨a, b i⟩
  set N := {u : ℝ | ¬(GoodWalks γ H (quantumCurve γ H c) (markTimes (quantumCurve γ H c) z ∪ {0} ∪ {u}) ∧
      coord i (Z γ c H u) = increment γ H (quantumCurve γ H c) i 0 u)} with hN
  set N' := {u : ℝ | ¬(GoodWalks γ (H + regular ⊤ f) (quantumCurve γ (H + regular ⊤ f) c)
        (markTimes (quantumCurve γ (H + regular ⊤ f) c) z ∪ {0} ∪ {u}) ∧
      coord i (Z γ c (H + regular ⊤ f) u) =
        increment γ (H + regular ⊤ f) (quantumCurve γ (H + regular ⊤ f) c) i 0 u)} with hN'
  have h0 : volume N = 0 := ae_iff.1 (good_ae S)
  have h0' : volume N' = 0 := ae_iff.1 (good_ae S')
  have hFN : volume (F '' N) = 0 := by
    have := hK.hausdorffMeasure_image_le (d := 1) zero_le_one N
    rw [hausdorffMeasure_real, h0, mul_zero] at this
    exact nonpos_iff_eq_zero.1 this
  have pick : ∀ j : ℕ, ∃ u ∈ Ioo (θ' v) (θ' v + 1 / (j + 1)), u ∉ N' ∪ F '' N := by
    intro j
    by_contra hcon
    push Not at hcon
    have hsub : Ioo (θ' v) (θ' v + 1 / (j + 1)) ⊆ N' ∪ F '' N := fun u hu => hcon u hu
    have h2 := measure_mono_null hsub (measure_union_null h0' hFN)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h2
    have : (0 : ℝ) < 1 / (j + 1) := by positivity
    linarith
  choose u hu hun using pick
  refine ⟨fun j => θ'.symm (u j), ?_, fun j => ⟨?_, ?_, ?_⟩⟩
  · have h2 : Tendsto u atTop (𝓝 (θ' v)) := by
      have h3 : Tendsto (fun j : ℕ => θ' v + 1 / ((j : ℝ) + 1)) atTop (𝓝 (θ' v)) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (θ' v)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun j => (hu j).1.le)
        fun j => (hu j).2.le
    have := (θ'.symm.continuous.tendsto (θ' v)).comp h2
    rwa [θ'.symm_apply_apply] at this
  · have := θ'.symm.strictMono (hu j).1
    rwa [θ'.symm_apply_apply] at this
  · have e : F (Θ γ c H (θ'.symm (u j))) = u j := by
      rw [← hF, ← h1', θ'.apply_symm_apply]
    have hmem : Θ γ c H (θ'.symm (u j)) ∉ N := fun h => hun j (Or.inr ⟨_, h, e⟩)
    exact not_not.1 hmem
  · have e : Θ γ c (H + regular ⊤ f) (θ'.symm (u j)) = u j := by rw [← h1', θ'.apply_symm_apply]
    have hmem : u j ∉ N' := fun h => hun j (Or.inl h)
    have := not_not.1 hmem
    unfold Good
    rwa [e]

/-- The defect is nonnegative, and raising the field by `1` near the mark multiplies it by `e^{γ/2}`. -/
theorem defect_scale (S : Sample γ c z H) (S' : Sample γ c z (H + regular ⊤ (f : ℂ → ℝ))) (hc : c.atArea)
    (hA : AreaReadings γ (restrictField deletedPlane H)) (hf : smooth f) (hs : HasCompactSupport f) (i : Side)
    {k : ℕ} (hfk : f (z k) = 1) :
    0 ≤ defect γ c z i H k ∧
      defect γ c z i (H + regular ⊤ f) k = Real.exp (γ / 2) * defect γ c z i H k := by
  obtain ⟨r, hr, hg⟩ := exists_good S S' hc hA hf.continuous hs i (vt c z k)
  have h1 := defect_lim S hc hr (fun j => (hg j).1) (fun j => (hg j).2.1)
  have h2 := defect_lim S' hc hr (fun j => (hg j).1) (fun j => (hg j).2.2)
  refine ⟨ge_of_tendsto' h1.2 fun j => ENNReal.toReal_nonneg, tendsto_nhds_unique h2.2 ?_⟩
  set θ := Θ γ c H with hθ
  have hth := (theta_mono S hc).2.1
  have h3 := weyl_lim (γ := γ) (h := H) (c := quantumCurve γ H c) (i := i) (eta_cont S hc) hf (l := atTop)
    (t := fun j => θ (r j)) (p := fun j => mp γ c i (r j) (vt c z k)) (u := fun _ => θ (vt c z k))
    (w := fun j => θ (r j)) (τ := θ (vt c z k)) (L := defect γ c z i H k)
    (Eventually.of_forall fun j => ⟨_, (hg j).2.1.1, Or.inr rfl⟩)
    (Eventually.of_forall fun j => (h1.1 j).2)
    (Eventually.of_forall fun j => by
      simp only [W, hθ]
      rw [walk_eta S hc, interval_eta S hc]
      exact (h1.1 j).1)
    tendsto_const_nhds ((hth.tendsto _).comp hr)
    (by rw [hθ, eta_at S hc, eta_through hc]; exact hfk)
    (by
      simp only [W, hθ]
      simp_rw [walk_eta S hc]
      exact h1.2)
  simp only [W, hθ] at h3
  simp_rw [walk_eta S hc] at h3
  exact h3

/-- The bound for the defect, through the walk at `0`. -/
theorem defect_le (S : Sample γ c z H) (hc : c.atArea) (i : Side) {k : ℕ} (hk : vt c z k ≠ 0) :
    defect γ c z i H k ≤ |coord i (Z γ c H (Θ γ c H (vt c z k)))| + ln γ c i H 0 (mp γ c i 0 (vt c z k)) := by
  obtain ⟨u, G⟩ := good0 S
  have h1 := net_tail S hc G (mark_mem S hc k _) (zero_mem S hc _) hk
    (merger_c S hc G (mark_mem S hc k _) (zero_mem S hc _) hk i)
  unfold defect
  rw [h1]
  have h2 := le_abs_self (coord i (Z γ c H (Θ γ c H (vt c z k))))
  have h3 : (0 : ℝ) ≤ ln γ c i H (vt c z k) (mp γ c i (vt c z k) 0) := ENNReal.toReal_nonneg
  linarith

end MoT.Pf.S20_N20_3
