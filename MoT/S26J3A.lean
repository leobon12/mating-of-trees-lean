import IGBlueprint.Lib.N50_2FinYSim
import IGBlueprint.Lib.N72_2FinFrh
import IGBlueprint.S36Jordan
import IGBlueprint.S76QuantumData

/-!
# 26.J3, part A: the order of the seeds in the mirror `σ z = -z̄`

The mirrored field is `-h ∘ σ` (modulo the period): the ray of angle `θ` from `u` is the mirror image of the ray of angle `-θ` from `σ u`. So the two
families of rays change places, and in the logarithmic coordinate (`w ↦ w̄ + π i`) up and down change places. Both changes together keep the order:
`lt_mir`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Real ENNReal Classical

namespace MoT.S26J3

open IGBlueprint IGBlueprint.Lib IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N32_1Fin IGBlueprint.Lib.N32_2Fin IGBlueprint.Lib.N29_11Fin
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)
open IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N43_3Fin (sigma sigma_apply sigma_sigma)

/-! ## Sides of a conjugated line -/

variable {f g : ℝ → ℂ}

theorem down_of_up_conj {z : ℂ} (h : z ∈ upSet fun t => (starRingEnd ℂ) (f t)) : (starRingEnd ℂ) z ∈ downSet f := by
  show ∀ᶠ y : ℝ in atBot, (starRingEnd ℂ) z ∈ connectedComponentIn (range f)ᶜ (y * Complex.I)
  filter_upwards [tendsto_neg_atBot_atTop.eventually h] with y hy
  set g : ℝ → ℂ := fun t => (starRingEnd ℂ) (f t) with hg
  have hbase : (((-y : ℝ) : ℂ) * Complex.I) ∈ (range g)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨z, hy⟩
  have hsub : (starRingEnd ℂ) '' connectedComponentIn (range g)ᶜ (((-y : ℝ) : ℂ) * Complex.I) ⊆ (range f)ᶜ := by
    rintro w ⟨v, hv, rfl⟩ ⟨t, ht⟩
    refine connectedComponentIn_subset _ _ hv ⟨t, ?_⟩
    simp only [hg, ht, Complex.conj_conj]
  refine (isPreconnected_connectedComponentIn.image _ Complex.continuous_conj.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn hbase, by simp⟩ hsub (mem_image_of_mem _ hy)

/-- The sides change places under the conjugation. -/
theorem sides_conj (f : ℝ → ℂ) (z : ℂ) :
    ((starRingEnd ℂ) z ∈ downSet (fun t => (starRingEnd ℂ) (f t)) ↔ z ∈ upSet f) ∧
      ((starRingEnd ℂ) z ∈ upSet (fun t => (starRingEnd ℂ) (f t)) ↔ z ∈ downSet f) := by
  have e : (fun t => (starRingEnd ℂ) ((starRingEnd ℂ) (f t))) = f := funext fun t => Complex.conj_conj _
  refine ⟨⟨fun h => ?_, fun h => down_of_up_conj (by rwa [e])⟩, ⟨fun h => ?_, fun h => N29_5.upSet_of_downSet_conj (by rwa [e])⟩⟩
  · have := N29_5.upSet_of_downSet_conj h; rwa [Complex.conj_conj] at this
  · have := down_of_up_conj h; rwa [Complex.conj_conj] at this

/-- The mirror in the logarithmic coordinate. -/
def io (w : ℂ) : ℂ := (starRingEnd ℂ) w + π * Complex.I

theorem exp_io (w : ℂ) : Complex.exp (io w) = sigma (Complex.exp w) := by
  rw [io, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_conj, sigma_apply]; simp

theorem io_surj (a : ℂ) : ∃ b, io b = a := ⟨(starRingEnd ℂ) (a - π * Complex.I), by simp [io]⟩

/-- The lifts of the mirrored ray. -/
theorem line_mir {E G : PlaneRay} (hE : Nice E) (hG : Nice G) {v : ℂ} (h : ∀ t, pos G v t = sigma (pos E (sigma v) t)) :
    ∃ n : ℤ, ∀ (m : ℤ) (z : ℂ), (io z ∈ downSet (line G (n - m)) ↔ z ∈ upSet (line E m)) ∧
      (io z ∈ upSet (line G (n - m)) ↔ z ∈ downSet (line E m)) := by
  obtain ⟨n, hn⟩ := lifts_differ (f := line G 0) (g := fun t => io (line E 0 t)) (properLine hG 0).cont
    ((Complex.continuous_conj.comp (properLine hE 0).cont).add continuous_const) (fun t => by
      have h1 := exp_line (v := v) hG 0 t
      have h2 := exp_line (v := sigma v) hE 0 t
      rw [h t, ← h2, map_add, sigma_sigma] at h1
      rw [exp_io]; exact add_right_cancel h1) 0
  refine ⟨-n, fun m z => ?_⟩
  have h4 : ∀ t, line G (-n - m) t = (starRingEnd ℂ) (line E m t) + π * Complex.I := fun t => by
    have h6 := line_turn G 0 (-n - m) t
    have h7 := line_turn E 0 m t
    rw [zero_add] at h6 h7
    rw [h6, h7, hn t, map_add]
    have h8 : (starRingEnd ℂ) (turn m) = -turn m := by unfold turn; simp
    have h9 : turn (-n - m) = -turn n - turn m := by unfold turn; push_cast; ring
    rw [h8, h9, io]; ring
  have h5 := N29_1.sides_translate (w := π * Complex.I) (N29_5.properLine_conj (properLine hE m)) (properLine hG (-n - m)) (by
    rw [← range_comp]; exact congrArg range (funext h4)) ((starRingEnd ℂ) z)
  exact ⟨h5.2.trans (sides_conj _ z).1, h5.1.trans (sides_conj _ z).2⟩

/-- **The mirror keeps the order** of the seeds. -/
theorem lt_mir {k k' : ℝ} {u v : ℂ} {e e' g g' : ℂ → PlaneRay} {S S' : Set ℂ} (W : World k e e' S) (W' : World k' g g' S')
    (hS : ∀ u ∈ S', sigma u ∈ S) (hu : u ∈ S') (hv : v ∈ S') (h : ∀ t, pth g v t = sigma (pth e' (sigma v) t))
    (h' : ∀ t, pth g' v t = sigma (pth e (sigma v) t)) : Lt g u v ↔ Lt e (sigma u) (sigma v) := by
  by_cases huv : u = v
  · subst huv; exact ⟨fun h => absurd rfl h.1, fun h => absurd rfl h.1⟩
  have hne : sigma u ≠ sigma v := fun hc => huv (sigma.injective hc)
  refine and_congr (iff_of_true huv hne) ?_
  have nL := W.nL _ (hS v hv)
  have nR := W.nR _ (hS v hv)
  obtain ⟨m₀, hd⟩ := W.alt _ (hS v hv)
  obtain ⟨n, hn⟩ := line_mir nR (W'.nL v hv) h
  obtain ⟨n', hn'⟩ := line_mir nL (W'.nR v hv) h'
  have hD : Alt (g v) (g' v) (m₀ + n - n') := fun m => by
    constructor <;> intro y hy <;> obtain ⟨z, rfl⟩ := io_surj y
    · have h1 := (hd (n' - m - m₀)).1
      rw [show n' - m - m₀ + m₀ = n' - m by ring] at h1
      have h2 := (hn' (n' - m) z).1
      rw [show n' - (n' - m) = m by ring] at h2
      have h3 := (hn (n' - m - m₀) z).1
      rw [show n - (n' - m - m₀) = m + (m₀ + n - n') by ring] at h3
      exact h3.2 (up_sub (properLine nR _) (properLine nL _) h1 (h2.1 hy))
    · have h1 := (hd (n' - m - m₀ - 1)).2
      rw [show n' - m - m₀ - 1 + m₀ = n' - m - 1 by ring, show n' - m - m₀ - 1 + 1 = n' - m - m₀ by ring] at h1
      have h2 := (hn (n' - m - m₀) z).1
      rw [show n - (n' - m - m₀) = m + (m₀ + n - n') by ring] at h2
      have h3 := (hn' (n' - m - 1) z).1
      rw [show n' - (n' - m - 1) = m + 1 by ring] at h3
      exact h3.2 (up_sub (properLine nL _) (properLine nR _) h1 (h2.1 hy))
  rw [idx_shift_iff W (hS v hv) 0 (m₀ + n - 1), (region W (hS u hu) (hS v hv) hne hd (m₀ + n - 1)).1, (region W' hu hv huv hD 0).1,
    show m₀ + n - 1 + 1 - m₀ = n by ring]
  have a1 : ∀ z, io z ∈ upSet (line (g v) 0) ↔ z ∈ downSet (line (e' (sigma v)) n) := fun z => by
    have := (hn n z).2; rwa [sub_self] at this
  have a2 : ∀ z, io z ∈ downSet (line (g' v) (0 + 1 - (m₀ + n - n'))) ↔ z ∈ upSet (line (e (sigma v)) (m₀ + n - 1)) := fun z => by
    have := (hn' (m₀ + n - 1) z).1; rwa [show n' - (m₀ + n - 1) = 0 + 1 - (m₀ + n - n') by ring] at this
  have a3 : ∀ z, Complex.exp (io z) + v = u ↔ Complex.exp z + sigma v = sigma u := fun z => by
    rw [exp_io, ← sigma.injective.eq_iff, map_add, sigma_sigma]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, h3⟩
    obtain ⟨z, rfl⟩ := io_surj a
    exact ⟨z, ⟨(a2 z).1 h2, (a1 z).1 h1⟩, (a3 z).1 h3⟩
  · rintro ⟨z, ⟨h1, h2⟩, h3⟩
    exact ⟨io z, ⟨(a1 z).2 h2, (a2 z).2 h1⟩, (a3 z).2 h3⟩

/-! ## The mirrored field and its rays -/

variable {k : ℝ}

open IGBlueprint.Lib.N43_3Fin.Mir (fl fl_apply fl_shift flq flq_red measurable_flq flq_part mw_top tm tm_apply mass_tm isWP_flq rv tw pre_tw measurable_tw)

/-- The mirrored plane field of the imaginary geometry, in its section. -/
def mp (k : ℝ) (h : PlaneField) : PlaneField := (flq mw_top (sd k).r (reduceField (sd k).r h)).rep

theorem mp_law (hk : flowing k) : MeasurePreserving (mp k) (plaw (sd k)) (plaw (sd k)) := by
  have hr := N21_2.seed_r_pos (good hk)
  have h1 : MeasurePreserving (reduceField (sd k).r) (plaw (sd k)) (wpField (sd k).r) :=
    ⟨N21_2.measurable_reduce _, reduce_law hk⟩
  have h2 : MeasurePreserving ModField.rep (wpField (sd k).r) (plaw (sd k)) :=
    ⟨N21_2.measurable_rep hr, (N28_3.plane_background_law (good hk)).symm⟩
  have h3 : MeasurePreserving (flq mw_top (sd k).r) (wpField (sd k).r) (wpField (sd k).r) :=
    ⟨measurable_flq _, N21_2.isWPField_unique hr (isWP_flq hr (N22_1Fin.isWPField_wpField hr)) (N22_1Fin.isWPField_wpField hr)⟩
  exact h2.comp (h3.comp h1)

theorem nf_mp (hk : flowing k) (u : ℂ) (c : ℝ) (h : PlaneField) :
    nf (sd k).r u c (mp k h) = flq mw_top (sd k).r (nf (sd k).r (sigma u) (-c) h) := by
  have hr := N21_2.seed_r_pos (good hk)
  set r := (sd k).r
  obtain ⟨m, hm⟩ : ∃ m : ℤ, mp k h = shift (fl mw_top h) (m * r) := rep_reduce_ex hr (fl mw_top h)
  have e1 : moveField (⊤ : Window) u c (shift (fl mw_top h) (m * r)) = shift (moveField ⊤ u c (fl mw_top h)) (m * r) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [N25_2Pin.shift_apply, moveField_apply (maps_top u), moveField_apply (maps_top u), N25_2Pin.shift_apply, mass_bk]; ring
  have e2 : moveField (⊤ : Window) u c (fl mw_top h) = fl mw_top (moveField ⊤ (sigma u) (-c) h) := by
    refine N25_2.fld_ext fun φ => ?_
    rw [moveField_apply (maps_top u), fl_apply, fl_apply, moveField_apply (maps_top (sigma u)), mass_tm]
    have : tm mw_top (bk u (maps_top u) φ) = bk (sigma u) (maps_top _) (tm mw_top φ) := by
      ext w
      rw [tm_apply, bk_apply, bk_apply, tm_apply, map_sub sigma, sigma_sigma]
    rw [this]; ring
  show reduceField r _ = flq mw_top r (reduceField r _)
  rw [hm, e1, reduce_shift_int, e2, flq_red]

/-- The path of the ray read from the mirrored field is the mirrored path. -/
theorem eta_mir (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) :
    ∀ᵐ y ∂entrance (sd k), ∀ t : ℚ, (F (flq mw_top (sd k).r y.2)).η t = sigma (y.1.η t) := by
  have hp := good hk
  have hE : IsEntrance (sd k) (entrance (sd k)) := Classical.epsilon_spec (IGBlueprint.n21_2 _ hp).2
  have hm := (IGBlueprint.n21_3 _ hp _ (pre_tw hp rfl (N25_6Fin.flow_r hk.1) hE.2.1)).1
  have hmk := N21_3Fin.measurable_markless (sd k)
  refine ae_all_iff.2 fun t => ?_
  have hS : MeasurableSet {x : PlanePair (sd k) | (F x.2).η t = x.1.η t} :=
    measurableSet_eq_fun ((N27_5.measurable_planeEta t).comp (hF.1.comp measurable_snd)) ((N27_5.measurable_planeEta t).comp measurable_fst)
  have h1 : ∀ᵐ x ∂(entrance (sd k)).map (markless (sd k)), (F x.2).η t = x.1.η t := by
    refine (ae_map_iff hmk.aemeasurable hS).2 ?_
    filter_upwards [hF.2] with x hx
    show (F x.2).η t = x.1.η t
    rw [hx]
  rw [← hm] at h1
  filter_upwards [ae_of_ae_map measurable_tw.aemeasurable (ae_of_ae_map hmk.aemeasurable h1)] with x h2
  exact h2

/-- **The rays of the mirrored field**: the ray of angle `θ` from `u` is the mirror image of the ray of angle `-θ` from `σ u`. -/
theorem ln_mir (hk : flowing k) {F : WPField (sd k).r → PlaneRay} (hF : PlaneVersion (sd k) F) (θ : ℝ) (u : ℂ) :
    ∀ᵐ h ∂plaw (sd k), ∀ t, ln F θ u (mp k h) t = sigma (ln F (-θ) (sigma u) h t) := by
  have h1 := ae_read (good hk) hF (sigma u) (-θ * (sd k).σ) (Q := fun y => ∀ t : ℚ, (F (flq mw_top (sd k).r y.2)).η t = sigma (y.1.η t))
    (eta_mir hk hF)
  filter_upwards [h1, ae_ray hk hF (-θ) (sigma u), (mp_law hk).quasiMeasurePreserving.ae (ae_ray hk hF θ u)] with h h2 n1 n2
  have e : ∀ t : ℝ, (ray F θ u (mp k h)).η t = sigma ((ray F (-θ) (sigma u) h).η t) := fun t => by
    refine congrFun (Continuous.ext_on Rat.denseRange_cast n2.cont (sigma.continuous.comp n1.cont) ?_) t
    rintro _ ⟨q, rfl⟩
    have h3 := h2 q
    rw [neg_mul, ← nf_mp hk] at h3
    refine h3.trans ?_
    show _ = sigma ((F _).η q)
    rw [neg_mul]
  intro t
  show (ray F θ u (mp k h)).η t + u = sigma ((ray F (-θ) (sigma u) h).η t + sigma u)
  rw [e, map_add, sigma_sigma]

end MoT.S26J3
