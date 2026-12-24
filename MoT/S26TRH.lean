import MoT.S26TRHA
import MoT.S26J2
import MoT.S26J1
import MoT.S26F
import MoT.S26DU
import MoT.S26TR5
import MoT.Sk26ta
import MoT.Pf.S27_G1
import MoT.S26B
import MoT.S26DA
import MoT.Sk26tDef

/-!
# 26.TrH: the coupled curves satisfy the hypotheses of 24.L3 (`39-transfer.tex` 355-383, 478-519)

Assembly: what is almost sure for the sample is almost sure for the selected sample and for
all experiments (`transfer`); `sel_side` are the clauses on the selected component, `bead_side` those on one tagged bead. For (R) an offset `Δ` is chosen
after the coupling (`Measure.ae_ae_of_ae_prod`), then rational grid points on both sides of `[c,d]`, 26.J2 and 26.J1.

26.J2 is used in the form `S26J2.n26_J2`, with the hypothesis `0 < v₀`, which we have.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TRH

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

/-- What is almost sure for the sample is almost sure in the coupling, for the selected sample and for all experiments. -/
theorem transfer (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) {v₀ : ℝ≥0} (hv : 0 < v₀)
    {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {p : Ω → Prop} (hp : ∀ᵐ x ∂P, p x) :
    (∀ᵐ w ∂Q, p w.1.1) ∧ ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 := by
  have := hS.coupled.prob
  constructor
  · have hf : Measurable fun w : Joint Ω => w.1.1 := measurable_fst.comp measurable_fst
    have e : Q.map (fun w => w.1.1) = N.map Prod.fst := by rw [← hQ.actual, Measure.map_map measurable_fst measurable_fst]; rfl
    have hac : Q.map (fun w => w.1.1) ≪ P := by rw [e]; exact S26J2.selected_map_ac hN (S26J2.selInt_ne_zero hγ hS hv)
    exact ae_of_ae_map hf.aemeasurable (hac.ae_le hp)
  · refine ae_all_iff.2 fun n => ?_
    have hfn : Measurable fun w : Joint Ω => w.2 n := (measurable_pi_apply n).comp measurable_snd
    have hf : Measurable fun q : Exper Ω => q.1.1 := measurable_fst.comp measurable_fst
    have e : Q.map (fun w => (w.2 n).1.1) = (expLaw P m (futZ γ h ξ) (R n)).map fun q => q.1.1 := by
      rw [← hQ.exper n, Measure.map_map hf hfn]; rfl
    have hac : Q.map (fun w => (w.2 n).1.1) ≪ P := by rw [e]; exact S26J2.exper_map_ac hm.meas hm.clock _
    exact ae_of_ae_map (hf.comp hfn).aemeasurable (hac.ae_le hp)

theorem corr_mem (hγ : γ ∈ Ioo (√2) 2) : 0 < -Real.cos (π * γ ^ 2 / 4) ∧ -Real.cos (π * γ ^ 2 / 4) < 1 := by
  have h0 : 0 < γ := (Real.sqrt_nonneg 2).trans_lt hγ.1
  have h2 : 2 < γ ^ 2 := Real.lt_sq_of_sqrt_lt hγ.1
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2]
  have hpi := Real.pi_pos
  constructor
  · exact neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith))
  · have h5 := Real.strictAntiOn_cos (a := π * γ ^ 2 / 4) (b := π) ⟨by positivity, by nlinarith⟩ ⟨hpi.le, le_rfl⟩ (by nlinarith)
    rw [Real.cos_pi] at h5
    linarith

/-! ## The selected component -/

/-- The path of the mark of a gap of colour `L`: the clauses `pos` to `below` of `Ready`. `hE` and `hin` are 26.Tr5. -/
theorem sel_path {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {k : ℝ≥0 → ℝ≥0} {v : ℝ≥0} (hab : invL k v < invR k v)
    (hj : coord .left (z (invL k v)) < coord .left (z (invR k v))) (hback : coord .right (z (invR k v)) = coord .right (z (invL k v)))
    (hin : ∀ i, ∀ s ∈ Ioo (invL k v) (invR k v), coord i (z (invL k v)) < coord i (z s))
    (hE : ∀ s ∈ Ioo (invL k v) (invR k v), ∃ u ∈ Icc s (invR k v), coord .left (z u) < coord .left (z (invR k v))) :
    let e := onLine (gapMark k z v).1
    let ζ : ℝ := (gapMark k z v).2
    let l := coord .left ((gapMark k z v).1 (gapMark k z v).2)
    0 < l ∧ ContinuousOn e (Icc 0 ζ) ∧ e 0 = 0 ∧ e ζ = (l, 0) ∧ (∀ c, ∀ s ∈ Ioo 0 ζ, 0 < coord c (e s)) ∧
      ∀ s ∈ Ioo 0 ζ, (∀ u ∈ Icc s ζ, coord .left (e s) ≤ coord .left (e u)) → coord .left (e s) < l := by
  intro e ζ l
  set a := invL k v
  set b := invR k v
  have hζ : (gapMark k z v).2 = b - a := rfl
  have hsum : a + (b - a) = b := add_tsub_cancel_of_le hab.le
  have he : ∀ u : ℝ≥0, u ≤ b - a → e u = z (a + u) - z a := fun u hu => by
    show (gapMark k z v).1 (u : ℝ).toNNReal = _
    rw [Real.toNNReal_coe]; exact mark_apply hz v hu
  have hend : e ζ = z b - z a := by
    show e ((b - a : ℝ≥0) : ℝ) = _
    rw [he _ le_rfl, hsum]
  have hl : l = coord .left (z b) - coord .left (z a) := by
    show coord .left ((gapMark k z v).1 (b - a)) = _
    rw [mark_apply hz v le_rfl, ← coord_sub]; exact congrArg (fun t => coord .left (z t - z a)) hsum
  have hmem : ∀ s ∈ Ioo 0 ζ, ∃ u : ℝ≥0, (u : ℝ) = s ∧ u ≤ b - a ∧ a + u ∈ Ioo a b := fun s hs => by
    lift s to ℝ≥0 using hs.1.le
    have h1 : 0 < s := by exact_mod_cast hs.1
    have h2 : s < b - a := by exact_mod_cast hs.2
    exact ⟨s, rfl, h2.le, lt_add_of_pos_right a h1, hsum ▸ (add_lt_add_iff_left a).2 h2⟩
  refine ⟨by rw [hl]; linarith, ?_, ?_, ?_, fun c s hs => ?_, fun s hs hmin => ?_⟩
  · exact ((gapMark k z v).1.continuous.comp continuous_real_toNNReal).continuousOn
  · have := he 0 zero_le
    simpa using this
  · rw [hend, hl]
    refine Prod.ext rfl ?_
    show coord .right (z b - z a) = 0
    rw [coord_sub, hback, sub_self]
  · obtain ⟨u, rfl, hu, hu'⟩ := hmem s hs
    rw [he u hu, coord_sub]
    linarith [hin c _ hu']
  · obtain ⟨s, rfl, hu, hu'⟩ := hmem s hs
    obtain ⟨u, hu1, hu2⟩ := hE _ hu'
    have h1 : u - a ≤ b - a := tsub_le_tsub_right hu1.2 a
    have h2 : s ≤ u - a := le_tsub_of_add_le_left hu1.1
    have h3 := hmin ((u - a : ℝ≥0) : ℝ) ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩
    rw [he _ h1, add_tsub_cancel_of_le (hu'.1.le.trans hu1.1), coord_sub] at h3
    rw [hl]; linarith

/-! ## One tagged bead -/

omit [MeasurableSpace Ω] in
/-- The curve of a tagged bead in the time of `e_n`: a curve of the closed disk with the bound (F) for `e_n`. `hB`, `hF` are 26.B and 26.F for the
bead `(o,c)`; `T/R² = ζ`. -/
theorem bead_side {η : Ω → Contour} {Z : ℝ≥0 → Ω → ℝ × ℝ} {z : ℝ → ℝ × ℝ} {q : Exper Ω} (hz : ∀ t : ℝ≥0, Z t q.1.1 = z t) {M : ℕ}
    {R ζ : ℝ≥0} (hR : 0 < R) (hT : q.1.2 / R ^ 2 = ζ) (hoc : Sk24.tagOpen m Z q < Sk24.tagClose m Z q) (hcT : Sk24.tagClose m Z q ≤ q.1.2)
    {q' : TDisk} (hq' : IsTagDisk γ h η m Z R q q')
    (hB : ∀ (e : Side) (c : ℝ), 0 < c → ∃ d, IsTimedDisk γ (scaleF γ c (h q.1.1)) (turnC e c (η q.1.1))
      (e.select (-(c ^ 2 * Sk24.tagClose m Z q)) (c ^ 2 * Sk24.tagOpen m Z q)) (e.select (-(c ^ 2 * Sk24.tagOpen m Z q)) (c ^ 2 * Sk24.tagClose m Z q)) d ∧
        DiskCurve (c ^ 2 * (Sk24.tagClose m Z q - Sk24.tagOpen m Z q)) 0 (c ^ 2 * (Sk24.tagClose m Z q - Sk24.tagOpen m Z q)) d.curve)
    (hF : ∀ (e : Side) (c : ℝ), 0 < c → ∀ d, IsTimedDisk γ (scaleF γ c (h q.1.1)) (turnC e c (η q.1.1))
      (e.select (-(c ^ 2 * Sk24.tagClose m Z q)) (c ^ 2 * Sk24.tagOpen m Z q)) (e.select (-(c ^ 2 * Sk24.tagOpen m Z q)) (c ^ 2 * Sk24.tagClose m Z q)) d →
        FibreBound M (fun v => turnZ e c z (e.select (-(c ^ 2 * Sk24.tagClose m Z q)) (c ^ 2 * Sk24.tagOpen m Z q) + v)) 0
          (c ^ 2 * (Sk24.tagClose m Z q - Sk24.tagOpen m Z q)) d.curve) :
    DiskCurve ζ (expStart m Z R q) (expStop m Z R q) (tagCurve m Z R q q') ∧
      FibreBound M (onLine (expPath Z R q)) (expStart m Z R q) (expStop m Z R q) (tagCurve m Z R q q') := by
  set o := Sk24.tagOpen m Z q
  set c := Sk24.tagClose m Z q
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hζ : (ζ : ℝ) = q.1.2 / (R : ℝ) ^ 2 := by rw [← hT]; push_cast; rfl
  have e1 : ∀ t : ℝ, -(t / (R : ℝ) ^ 2) = -((R : ℝ)⁻¹ ^ 2 * t) := fun t => by rw [inv_pow]; ring
  have hst : (expStart m Z R q : ℝ) = ζ - (R : ℝ)⁻¹ ^ 2 * c := by
    rw [hζ, expStart, NNReal.coe_div, NNReal.coe_sub hcT, NNReal.coe_pow, inv_pow]; ring
  have hsp : (expStop m Z R q : ℝ) = ζ - (R : ℝ)⁻¹ ^ 2 * o := by
    rw [hζ, expStop, NNReal.coe_div, NNReal.coe_sub (hoc.le.trans hcT), NNReal.coe_pow, inv_pow]; ring
  have hq : IsTimedDisk γ (scaleF γ (R : ℝ)⁻¹ (h q.1.1)) (turnC .left (R : ℝ)⁻¹ (η q.1.1)) (-((R : ℝ)⁻¹ ^ 2 * c)) (-((R : ℝ)⁻¹ ^ 2 * o)) q' := by
    rw [← e1, ← e1]; exact hq'
  have hL : -((R : ℝ)⁻¹ ^ 2 * o) - -((R : ℝ)⁻¹ ^ 2 * c) = (R : ℝ)⁻¹ ^ 2 * (c - o) := by ring
  have hlen : (expStop m Z R q : ℝ) = expStart m Z R q + (R : ℝ)⁻¹ ^ 2 * (c - o) := by rw [hst, hsp]; ring
  obtain ⟨d, hd, hd'⟩ := hB .left (R : ℝ)⁻¹ (inv_pos.2 hR')
  obtain rfl : q' = d := S26DU.n26_D2 _ _ _ _ _ _ _ hq hd
  constructor
  · refine late_curve hd' (fun u hu => (curve_zero hq u hu).trans (curve_zero hq 0 le_rfl).symm) (fun u hu => ?_) (NNReal.coe_nonneg _) hlen ?_
    · have := curve_const hq u (by rw [hL]; exact hu)
      rwa [hL] at this
    · rw [hsp]; have : (0 : ℝ) ≤ (R : ℝ)⁻¹ ^ 2 * o := by positivity
      linarith
  · refine late_links (hF .left (R : ℝ)⁻¹ (inv_pos.2 hR') q' hq) hlen (-turnZ .left (R : ℝ)⁻¹ z (-(q.1.2 / R ^ 2 : ℝ))) fun v hv => ?_
    have h0 : 0 ≤ v := (NNReal.coe_nonneg _).trans hv.1
    have h1 : v ≤ ζ := hv.2.trans (by rw [hsp]; have : (0 : ℝ) ≤ (R : ℝ)⁻¹ ^ 2 * o := by positivity
                                      linarith)
    lift v to ℝ≥0 using h0
    show expPath Z R q (v : ℝ).toNNReal = _
    rw [Real.toNNReal_coe, S26J2.expPath_eq hz hR v (by rw [hT]; exact_mod_cast h1), sub_eq_add_neg]
    congr 2
    show _ = -((R : ℝ)⁻¹ ^ 2 * c) + (v - expStart m Z R q)
    rw [hst, hζ]; ring

/-! ## The piece -/

theorem denseRange_offset (Δ : ℝ) : DenseRange fun k : ℚ => Δ + (k : ℝ) :=
  (Homeomorph.addLeft Δ).surjective.denseRange.comp Rat.denseRange_cast (Homeomorph.addLeft Δ).continuous

/-- **26.TrH.** Almost surely on the coupling the selected component and the tagged beads satisfy all hypotheses of 24.L3 but the convergence of the
areas, from some `n₀` on. -/
theorem n26_TrH : ∀ {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ : ℝ≥0 → Ω → ℝ≥0} {m : ℝ≥0 → Ω → ℝ≥0} {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)} (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q),
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    let Z := futZ γ h ξ
    ∃ M : ℕ, ∀ᵐ w ∂Q, ∀ q, IsSelDisk γ h η ℓ w q → ∀ q' : ℕ → TDisk, (∀ n, IsTagDisk γ h η m Z (R n) (w.2 n) (q' n)) →
      ∃ n₀, Ready M (selMark ℓ Z w).2 (coord .left ((selMark ℓ Z w).1 (selMark ℓ Z w).2)) (onLine (selMark ℓ Z w).1) q.curve
        (fun n => expStart m Z (R (n₀ + n)) (w.2 (n₀ + n))) (fun n => expStop m Z (R (n₀ + n)) (w.2 (n₀ + n))) (fun n => un (n₀ + n))
        (fun n => onLine (expPath Z (R (n₀ + n)) (w.2 (n₀ + n))))
        (fun n => tagCurve m Z (R (n₀ + n)) (w.2 (n₀ + n)) (q' (n₀ + n))) := by
  intro γ σ Ω _ P h ξ ℓ m v₀ N R un Q hγ hS hm hv hN hQ η Z
  have hprob := hS.coupled.prob
  have hQp := hQ.prob
  obtain ⟨M, hF⟩ := S26F.n26_F γ hγ
  refine ⟨M, ?_⟩
  have tr : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → (∀ᵐ w ∂Q, p w.1.1) ∧ ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 := fun hp => transfer hγ hS hm hv hN hQ hp
  have hmem : ∀ᵐ w ∂Q, w.1.2 ∈ selLabels (path ℓ w.1.1) (path Z w.1.1) .left 1 v₀ :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by rw [hQ.actual]; exact hN.mem)
  filter_upwards [(tr hS.bm.cont).1, (tr hS.bm.cont).2, (tr hS.clock).1, (tr (S26TR5.n26_Tr5 hS.pos (corr_mem hγ) hS.bm)).1,
    (tr (MoT.S26DA.n26_D γ hγ P h ξ hS.coupled)).1, (tr (MoT.S26B.n26_B γ hγ P h ξ hS.coupled)).2, (tr (hF P h ξ hS.coupled)).1, (tr (hF P h ξ hS.coupled)).2,
    hmem, hQ.life, hQ.agree, hQ.term, hQ.bead, hQ.start, hQ.stop, Measure.ae_ae_of_ae_prod (S26J2.n26_J2 hγ hS hm hv hN hQ)]
    with w cz czn ck t5 hD hB hFA hFB hsel life agree term bead start stop hJ q hq q' hq'
  obtain ⟨⟨x, v⟩, y⟩ := w
  dsimp only at cz czn ck t5 hD hB hFA hFB hsel life agree term bead start stop hJ
  -- the selected gap
  have hgap : IsGap (ancFree (path Z x)) (invL (path ℓ x) v) (invR (path ℓ x) v) := by
    have h0 : (0 : ℝ≥0) ∈ ancFree (path Z x) := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
    have ck' : IsClock (ancFree (path Z x)) (path ℓ x) := ck
    rw [SGAP.isGap_iff ck' h0, Pf.S27_G1.clock_invR ck' v]
    exact ⟨hsel.1, rfl, rfl⟩
  obtain ⟨j, hj, hback, hin, hE⟩ := t5 _ _ hgap
  have hsize : 1 < coord .left (path Z x (invR (path ℓ x) v)) - coord .left (path Z x (invL (path ℓ x) v)) := by
    rw [← coord_sub]; exact hsel.2.2
  obtain rfl : j = .left := by
    cases j
    · rfl
    · have h1 : coord .left (path Z x (invR (path ℓ x) v)) = coord .left (path Z x (invL (path ℓ x) v)) := hback
      linarith
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := sel_path cz hgap.lt hj.2 hback hin hE
  obtain ⟨d, hd, hdend, hdc⟩ := hD _ _ hgap
  have hq0 : IsTimedDisk γ (h x) (η x) (invL (path ℓ x) v) (invR (path ℓ x) v) q := hq
  obtain rfl : q = d := S26DU.n26_D2 _ _ _ _ _ _ _ hq0 hd
  have hζ : (((selMark ℓ Z ((x, v), y)).2 : ℝ≥0) : ℝ) = invR (path ℓ x) v - invL (path ℓ x) v := NNReal.coe_sub hgap.lt.le
  have hcurve : DiskCurve (selMark ℓ Z ((x, v), y)).2 0 (selMark ℓ Z ((x, v), y)).2 q.curve := by rw [hζ]; exact hdc
  -- one threshold
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (life.and agree)
  have hge : ∀ n, n₀ ≤ n₀ + n := fun n => Nat.le_add_right _ _
  have hsh : Tendsto (fun n => n₀ + n) atTop atTop := tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id
  have hside : ∀ n, n₀ ≤ n → _ := fun n hn => bead_side (γ := γ) (h := h) (η := η) (m := m) (Z := Z) (M := M) (ζ := (selMark ℓ Z ((x, v), y)).2)
    (q := y n) (q' := q' n) (z := lengthPair γ (h (y n).1.1) (η (y n).1.1)) (fun _ => rfl) (hQ.scale.1 n) (hn₀ n hn).1 (bead n).1.lt (bead n).2 (hq' n)
    (hB n _ _ (bead n).1) (hFB n |>.2 _ _ (bead n).1)
  refine ⟨n₀, a1, a2, a3, a4, a5, a6, hcurve, ⟨curve_zero hq0 0 le_rfl, ?_⟩, ?_, ?_, fun n => (hside _ (hge n)).1, ?_, ?_, ?_,
    fun n => ((continuous_exp (czn _) _).comp continuous_real_toNNReal).continuousOn, fun n t ht => ?_, fun ε hε => ?_,
    fun n => (hside _ (hge n)).2, fun c d hc hcd hd' => ?_⟩
  · show cayley (q.2 ((selMark ℓ Z ((x, v), y)).2 : ℝ).toNNReal) = 1
    rw [Real.toNNReal_coe]; exact congrArg cayley hdend
  · rw [hζ]; exact curve_null hq0
  · rw [hζ]; exact ((hFA.1 _ _ hgap) q hq0).2
  · exact (NNReal.tendsto_coe.2 start).comp hsh
  · exact (NNReal.tendsto_coe.2 stop).comp hsh
  · exact (NNReal.tendsto_coe.2 hQ.scale.2.2.2).comp hsh
  · -- equal paths on the window
    refine (hn₀ _ (hge n)).2 ⟨?_, ?_⟩
    · exact NNReal.le_toNNReal_of_coe_le ht.1
    · refine Real.toNNReal_le_iff_le_coe.2 (ht.2.trans ?_)
      rw [NNReal.coe_sub_def]; exact le_max_left _ _
  · -- the terminal control
    filter_upwards [hsh.eventually (term ε hε)] with n hn t ht
    have h1 := hn t.toNNReal ⟨?_, Real.toNNReal_le_iff_le_coe.2 ht.2⟩
    · show dist (expPath Z (R (n₀ + n)) (y (n₀ + n)) t.toNNReal) ((selMark ℓ Z ((x, v), y)).1 ((selMark ℓ Z ((x, v), y)).2 : ℝ).toNNReal) < ε
      rw [Real.toNNReal_coe]; exact h1
    · rw [← NNReal.coe_le_coe, NNReal.coe_sub_def, Real.coe_toNNReal']
      exact max_le_max_right 0 ht.1
  · -- (R): an offset, two grid points, 26.J2, 26.J1
    have hne : (ae (volume.restrict (Icc (0 : ℝ) 1))).NeBot := ae_neBot.2 (by simp [Measure.restrict_eq_zero])
    obtain ⟨Δ, hΔ⟩ := hJ.exists
    obtain ⟨i, hi1, hi2⟩ := exists_rat_btwn (show -Δ < c - Δ by linarith)
    obtain ⟨i', hi1', hi2'⟩ := exists_rat_btwn (show d - Δ < ((selMark ℓ Z ((x, v), y)).2 : ℝ) - Δ by linarith)
    have hii : i < i' := by exact_mod_cast (show (i : ℝ) < i' by linarith)
    filter_upwards [hsh.eventually (hΔ i i' (by linarith) hii (by show Δ + (i' : ℝ) < _; linarith))] with n hn
    exact S26J1.n26_J1 (fun k : ℚ => Δ + (k : ℝ)) (denseRange_offset Δ) _ _ _ _ _ _ _ hcurve (hside _ (hge n)).1 (Δ + i) (Δ + i') (by linarith)
      (by linarith) (hn q hq0 _ (hq' _)) c d (by linarith) hcd (by linarith)

end MoT.S26TRH
