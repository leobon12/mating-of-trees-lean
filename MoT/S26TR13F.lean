import MoT.S26TR13E
import MoT.S26TR5
import MoT.S26TRH
import MoT.S26TR14D
import MoT.Pf.S27_G1
import MoT.S26TR13A
import MoT.S26TR13C
import MoT.S26TR13Def
import MoT.S26TRHA
import MoT.Sk26ta

/-!
# 26.Tr13, part F: the coupling

`coupled_fits`: on the coupling the selected gap (colour `L`, size above one) and its timed disk fit. The convergence is 26.Tr11, along a subsequence.
The good boundary length of the disks in the gaps is a hypothesis here (`hnice`), supplied in part G by `S27CB.ae_nice_gap`: that lemma rests on 26.Tr12, whose proof
imports this file for its tools.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26TR13

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sk26t MoT.For

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}

theorem closure_of {h' : PlaneField} {c : Contour} {a b : ℝ} {q : TDisk} (H : IsTimedDisk γ h' c a b q) {u : ℝ≥0} (hu : (u : ℝ) ≤ b - a) :
    q.2 u ∈ closure half := H.onto ▸ mem_image_of_mem _ hu

/-- The level of a suffix minimum of the jumping coordinate is in `(0,l)`, by 26.Tr5 (also in a join file, `Sk26tJoin.stop_level`). -/
theorem stop_level {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {j : Side} {a b : ℝ≥0} (hab : a < b)
    (hin : ∀ i, ∀ s ∈ Ioo a b, coord i (z a) < coord i (z s)) (hE : ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (z u) < coord j (z b))
    {u : ℝ≥0} {r : ℝ} (hu : IsStop (gapExc z a b) j u r) : r ∈ Ioo 0 (coord j (z b) - coord j (z a)) := by
  have hsum : a + (b - a) = b := add_tsub_cancel_of_le hab.le
  obtain ⟨h1, h2, h3, h4⟩ := hu
  have h2 : u < b - a := h2
  have h5 : a + u ∈ Ioo a b := ⟨lt_add_of_pos_right a h1, hsum ▸ (add_lt_add_iff_left a).2 h2⟩
  rw [S26TR14.gapExc_apply hz, min_eq_left h2.le, S26TRH.coord_sub] at h3
  have h6 := hin j _ h5
  obtain ⟨u', hu', h7⟩ := hE _ h5
  have h8 := h4 (u' - a) ⟨le_tsub_of_add_le_left hu'.1, tsub_le_tsub_right hu'.2 a⟩
  rw [S26TR14.gapExc_apply hz, min_eq_left (tsub_le_tsub_right hu'.2 a), add_tsub_cancel_of_le (h5.1.le.trans hu'.1), S26TRH.coord_sub] at h8
  constructor <;> linarith

/-- What is needed of the clock `m` of the simultaneous minima beside `MinClock`: the record time is a time of simultaneous minimum. -/
def TimeMem (P : Measure Ω) (m : ℝ≥0 → Ω → ℝ≥0) (Z : ℝ≥0 → Ω → ℝ × ℝ) : Prop := ∀ R : ℝ, ∀ᵐ q ∂expLaw P m Z R, q.1.2 ∈ simMin (path Z q.1.1)

theorem coupled_fits (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hmT : TimeMem P m (futZ γ h ξ)) {v₀ : ℝ≥0}
    (hv : 0 < v₀) {N : Measure (Ω × ℝ≥0)} (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}
    (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q)
    (hnice : ∀ᵐ x ∂P, ∀ a b, IsGap (ancFree (futPath γ (h x) (quantumCurve γ (h x) (ξ x)))) a b →
      ∀ q, IsTimedDisk γ (h x) (quantumCurve γ (h x) (ξ x)) a b q → S33P1.Nice γ q.1) :
    ∀ᵐ w ∂Q, ∀ q, IsSelDisk γ h (fun x => quantumCurve γ (h x) (ξ x)) ℓ w q →
      Fits γ (path (futZ γ h ξ) w.1.1) .left (invL (path ℓ w.1.1) w.1.2) (invR (path ℓ w.1.1) w.1.2) q := by
  have hprob := hS.coupled.prob
  set η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x) with hη
  set Z := futZ γ h ξ with hZ
  have tr : ∀ {p : Ω → Prop}, (∀ᵐ x ∂P, p x) → (∀ᵐ w ∂Q, p w.1.1) ∧ ∀ᵐ w ∂Q, ∀ n, p (w.2 n).1.1 :=
    fun hp => S26TRH.transfer hγ hS hm hv hN hQ hp
  have hmem : ∀ᵐ w ∂Q, w.1.2 ∈ selLabels (path ℓ w.1.1) (path Z w.1.1) .left 1 v₀ :=
    ae_of_ae_map (f := Prod.fst) measurable_fst.aemeasurable (by rw [hQ.actual]; exact hN.mem)
  have hTm : ∀ᵐ w ∂Q, ∀ n, (w.2 n).1.2 ∈ simMin (path Z (w.2 n).1.1) := ae_all_iff.2 fun n =>
    ae_of_ae_map (f := fun w : Joint Ω => w.2 n) ((measurable_pi_apply n).comp measurable_snd).aemeasurable (by rw [hQ.exper n]; exact hmT _)
  -- the subsequence
  let B : Option (ℚ × ℚ × ℚ × ℚ) × ℕ → ℕ → Set (Joint Ω) := fun i n => match i.1 with
    | none => {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
        ∃ u ∈ Icc (0 : ℝ) (selMark ℓ Z w).2, 1 / ((i.2 : ℝ) + 1) ≤ ‖tagCurve m Z (R n) (w.2 n) q' u - q.curve u‖}
    | some φ => {w | ∃ q q', IsSelDisk γ h η ℓ w q ∧ IsTagDisk γ h η m Z (R n) (w.2 n) q' ∧
        1 / ((i.2 : ℝ) + 1) ≤ |∫ y, T φ (realPt y) ∂rootLen γ q'.1 - ∫ y, T φ (realPt y) ∂rootLen γ q.1|}
  obtain ⟨hlen, htest⟩ := n26_Tr11b hγ hS hm hv hN hQ
  have hB : ∀ i, Tendsto (fun n => Q (B i n)) atTop (𝓝 0) := by
    rintro ⟨_ | φ, p⟩
    · exact n26_Tr11a hγ hS hm hv hN hQ _ (by positivity)
    · exact htest (T φ) _ (by positivity)
  obtain ⟨φ, hφ, hsub⟩ := exists_seq hB
  filter_upwards [(tr hS.bm.cont).1, (tr hS.clock).1, (tr (S26TR5.n26_Tr5 hS.pos (S26TRH.corr_mem hγ) hS.bm)).1,
    (tr hnice).1, (tr (Pf.S02_C0.ae_eval_zero hS.bm)).2, (tr (S26B.n26_B γ hγ P h ξ hS.coupled)).2,
    (tr (bead_facts hγ hS.coupled)).2, hmem, hTm, hQ.life, hQ.agree, hQ.term, hQ.bead, hQ.start, hQ.stop, hQ.right, hlen, hsub]
    with w cz ck t5 hN' hz0 hBd hF hsel hT life agree term bead start stop right len sub q hq
  obtain ⟨⟨x, v⟩, y⟩ := w
  dsimp only at cz ck t5 hN' hz0 hBd hF hsel hT life agree term bead start stop right len sub
  -- the selected gap
  have hgap : IsGap (ancFree (path Z x)) (invL (path ℓ x) v) (invR (path ℓ x) v) := by
    have h0 : (0 : ℝ≥0) ∈ ancFree (path Z x) := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
    have ck' : IsClock (ancFree (path Z x)) (path ℓ x) := ck
    rw [SGAP.isGap_iff ck' h0, Pf.S27_G1.clock_invR ck' v]
    exact ⟨hsel.1, rfl, rfl⟩
  obtain ⟨j, hj, hback, hin, hE⟩ := t5 _ _ hgap
  have hsize : 1 < coord .left (path Z x (invR (path ℓ x) v)) - coord .left (path Z x (invL (path ℓ x) v)) := by
    rw [← S26TRH.coord_sub]; exact hsel.2.2
  obtain rfl : j = .left := by
    cases j
    · rfl
    · have h1 : coord .left (path Z x (invR (path ℓ x) v)) = coord .left (path Z x (invL (path ℓ x) v)) := hback
      linarith
  set a := invL (path ℓ x) v with ha
  set b := invR (path ℓ x) v with hb
  have hab : a < b := hgap.lt
  have hsum : a + (b - a) = b := add_tsub_cancel_of_le hab.le
  have hq0 : IsTimedDisk γ (h x) (η x) a b q := hq
  have hnice : S33P1.Nice γ q.1 := hN' a b hgap q hq0
  have he : selMark ℓ Z ((x, v), y) = gapExc (path Z x) a b := rfl
  rw [he] at life agree term stop len
  set l := coord .left (path Z x b) - coord .left (path Z x a) with hl
  have hend : coord .left ((gapExc (path Z x) a b).1 (gapExc (path Z x) a b).2) = l := by
    show coord .left ((gapExc (path Z x) a b).1 (b - a)) = _
    rw [S26TR14.gapExc_apply cz, min_self, hsum, S26TRH.coord_sub]
  have hlen' : rootLen γ q.1 univ = ENNReal.ofReal l := by rw [len q hq, hend]
  -- the disks of the beads
  have hR : ∀ n, (0 : ℝ) < R n := fun n => by exact_mod_cast hQ.scale.1 n
  have e1 : ∀ n (t : ℝ), -(t / (R n : ℝ) ^ 2) = -((R n : ℝ)⁻¹ ^ 2 * t) := fun n t => by rw [inv_pow]; ring
  have htag : ∀ n, ∃ q', IsTagDisk γ h η m Z (R n) (y n) q' := fun n => by
    obtain ⟨d, hd, -⟩ := hBd n _ _ (bead n).1 .left (R n : ℝ)⁻¹ (inv_pos.2 (hR n))
    refine ⟨d, ?_⟩
    unfold IsTagDisk
    rw [e1, e1]; exact hd
  choose q' hq' using htag
  have hq'' : ∀ n, IsTimedDisk γ (scaleF γ (R n : ℝ)⁻¹ (h (y n).1.1)) (turnC .left (R n : ℝ)⁻¹ (η (y n).1.1))
      (-((R n : ℝ)⁻¹ ^ 2 * Sk24.tagClose m Z (y n))) (-((R n : ℝ)⁻¹ ^ 2 * Sk24.tagOpen m Z (y n))) (q' n) := fun n => by
    rw [← e1, ← e1]; exact hq' n
  have hbf := fun n => hF n _ _ (bead n).1 _ (hR n) _ (hq'' n)
  have hsmall : ∀ θ : ℝ, 0 < θ → ∃ p : ℕ, 1 / ((p : ℝ) + 1) < θ := fun θ hθ => exists_nat_one_div_lt hθ
  have A : Along γ m Z (gapExc (path Z x) a b) q (R ∘ φ) (un ∘ φ) (y ∘ φ) (fun k => lengthPair γ (h (y (φ k)).1.1) (η (y (φ k)).1.1)) (q' ∘ φ) := {
    pos := fun k => hQ.scale.1 _
    path := fun k t => rfl
    life := hφ.eventually life
    agree := hφ.eventually agree
    term := fun ε hε => hφ.eventually (term ε hε)
    lt := fun k => (bead _).1.lt
    le := fun k => (bead _).2
    window := hQ.scale.2.2.2.comp hφ
    start := start.comp hφ
    stop := stop.comp hφ
    links := fun k => (hbf (φ k)).1
    curve := fun u hu => by
      rw [Metric.tendsto_nhds]
      intro θ hθ
      obtain ⟨p, hp⟩ := hsmall θ hθ
      filter_upwards [sub (none, p)] with k hk
      rw [dist_eq_norm]
      by_contra hc
      exact hk ⟨q, q' (φ k), hq, hq' _, u, ⟨u.2, hu⟩, hp.le.trans (not_lt.1 hc)⟩
    half := fun u hu => closure_of hq0 (by
      have : (u : ℝ) ≤ ((b - a : ℝ≥0) : ℝ) := hu
      rwa [NNReal.coe_sub hab.le] at this)
    half' := fun k u hu => closure_of (hq'' (φ k)) (by
      show (u : ℝ) ≤ -((R (φ k) : ℝ)⁻¹ ^ 2 * _) - -((R (φ k) : ℝ)⁻¹ ^ 2 * _)
      have h1 : (u : ℝ) ≤ (R (φ k) : ℝ)⁻¹ ^ 2 * (Sk24.tagClose m Z (y (φ k)) - Sk24.tagOpen m Z (y (φ k))) := hu
      linarith) }
  have hsub' : ∀ s, a < s → s < b → 0 < s - a ∧ s - a < b - a ∧ (gapExc (path Z x) a b).1 (s - a) = path Z x s - path Z x a := fun s h1 h2 => by
    have h3 : s - a < b - a := tsub_lt_tsub_right_of_le h1.le h2
    refine ⟨tsub_pos_of_lt h1, h3, ?_⟩
    rw [S26TR14.gapExc_apply cz, min_eq_left h3.le, add_tsub_cancel_of_le h1.le]
  refine ⟨fun i s t has hst htb heq hmin => ?_, hlen', fun u r hu => ?_⟩
  · obtain ⟨s1, s2, s3⟩ := hsub' s has (hst.trans_lt htb)
    obtain ⟨t1, t2, t3⟩ := hsub' t (has.trans_le hst) htb
    refine A.core_links i s1 (tsub_le_tsub_right hst a) t2 (by rw [s3, t3, S26TRH.coord_sub, S26TRH.coord_sub, heq]) fun w hw => ?_
    have h1 : a + w ∈ Icc s t := by
      refine ⟨?_, ?_⟩
      · rw [← add_tsub_cancel_of_le has.le]; gcongr; exact hw.1
      · rw [← add_tsub_cancel_of_le (has.le.trans hst)]; gcongr; exact hw.2
    rw [s3, S26TR14.gapExc_apply cz, min_eq_left (hw.2.trans t2.le), S26TRH.coord_sub, S26TRH.coord_sub]
    exact sub_le_sub_right (hmin _ h1) _
  · have hr : r ∈ Ioo 0 l := stop_level cz hab hin hE hu
    have : IsFiniteMeasure (rootLen γ q.1) := ⟨hnice.fin⟩
    have hl' : (rootLen γ q.1).real univ = l := by rw [measureReal_def, hlen', ENNReal.toReal_ofReal (hr.1.trans hr.2).le]
    have hconv : ∀ i, Tendsto (fun k => ∫ y, T i (realPt y) ∂rootLen γ (q' (φ k)).1) atTop (𝓝 (∫ y, T i (realPt y) ∂rootLen γ q.1)) := fun i => by
      rw [Metric.tendsto_nhds]
      intro θ hθ
      obtain ⟨p, hp⟩ := hsmall θ hθ
      filter_upwards [sub (some i, p)] with k hk
      rw [Real.dist_eq]
      by_contra hc
      exact hk ⟨q, q' (φ k), hq, hq' _, hp.le.trans (not_lt.1 hc)⟩
    have hne : ∀ᶠ k in atTop, rootLen γ (q' (φ k)).1 ≠ 0 := by
      have h1 := hconv (0, 0, 0, 0)
      simp only [T_one, ContinuousMap.one_apply, integral_const, smul_eq_mul, mul_one, hl'] at h1
      filter_upwards [h1.eventually_const_lt (hr.1.trans hr.2)] with k hk h0
      simp [h0] at hk
    obtain ⟨X, hX1, hX2⟩ := A.core_tail (γ := γ) (fun k => (hT (φ k) _ (bead (φ k)).2).2) (fun k => by
        have h1 := (bead (φ k)).1.left 0 zero_le
        have h2 : path Z (y (φ k)).1.1 0 = 0 := hz0 (φ k)
        rw [h2] at h1
        exact h1.2) (right.comp hφ) (hne.mono fun k hk => (hbf (φ k)).2 hk) hu hr.1 (by rw [hend]; exact hr.2)
    obtain ⟨p, hp1, hp2⟩ := arc_limit hl' hnice.atom hconv hr hX2 hX1
    rw [hp1]
    exact (bdry_nice hnice hlen' ⟨sub_pos.2 hr.2, by linarith [hr.1]⟩ hp2).symm

end MoT.S26TR13
