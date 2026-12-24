import MoT.Sk25JoinB
import MoT.Sk26JoinB
import MoT.S26TR14
import MoT.S26TR15

/-!
# Section 26: Theorem 26.1 joined from its pieces

`thm26_1` from 26.D, 26.D2, 26.Tr5, 26.Tr7 (`Sk26`), 26.Tr13, 26.Tr14, 26.Tr15 (`Sk26t`), 25.2 (`Sk25.gaps_iff`), 25.Fl2 and the numbered
statements 22.2, 1.13 for the existence of the clock. `Ready.uniform`: the list `Ready` of 26.TrH is all that 24.L3 needs.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Sk26t

open MoT.Sfc MoT.Lev MoT.Sk26 MoT.Sec25Comp
open MoT.S02C9 (Mk)

/-! ## 24.L3 applies to the coupling -/

/-- **24.L3 for the data of 26.TrH**: with the convergence of the areas along the sequence all hypotheses are there. -/
theorem Ready.uniform {M : ℕ} {ζ l : ℝ} {e : ℝ → ℝ × ℝ} {α : ℝ → ℂ} {σ τ un : ℕ → ℝ} {en : ℕ → ℝ → ℝ × ℝ} {β : ℕ → ℝ → ℂ}
    (H : Ready M ζ l e α σ τ un en β) (μ : Measure ℂ) [IsFiniteMeasure μ] (hμ : ∀ x : ℂ, μ {x} = 0)
    (hM : ∀ g : ℂ → ℝ, Continuous g → Tendsto (fun n => ∫ t in σ n..τ n, g (β n t)) atTop (𝓝 (∫ z, g z ∂μ))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ a c : ℂ, ‖a‖ < 1 ∧ ‖c‖ = 1 ∧
      TendstoUniformlyOn (fun k => β (ψ k)) (fun t => Pf.S24_L3.mob a c (α t)) atTop (Icc 0 ζ) ∧
      Tendsto (fun k => β (ψ k) (σ (ψ k))) atTop (𝓝 (Pf.S24_L3.mob a c 1)) ∧
      Tendsto (fun k => β (ψ k) (τ (ψ k))) atTop (𝓝 (Pf.S24_L3.mob a c 1)) ∧
      ∀ g : ℂ → ℝ, Continuous g → ∫ z, g z ∂μ = ∫ t in 0..ζ, g (Pf.S24_L3.mob a c (α t)) := by
  have hζ : 0 < ζ := H.curve.lt
  refine Pf.S24_L3.uniform_convergence ζ l H.pos .left M 1 norm_one e H.path H.zero (by rw [H.jump]; rfl) (by rw [H.jump]; rfl) H.inside
    H.below α H.curve.cont H.curve.onto H.root.1 H.root.2 H.null H.finite σ τ un
    (fun n => ⟨(H.curves n).nonneg, (H.curves n).lt, (H.curves n).le⟩) H.start H.stop H.window β (fun n => (H.curves n).cont)
    (fun n => (H.curves n).onto) (fun n => (H.curves n).before) (fun n => (H.curves n).after) (fun n => (H.curves n).first)
    (fun n => (H.curves n).last) en H.paths H.same H.term H.links (Ioo 0 (ζ / 2)) (fun δ hδ => ?_) (fun u hu => ?_) μ hμ hM
    (fun n => (H.curves n).dense)
  · have h1 : 0 < min δ (ζ / 2) := lt_min hδ (by linarith)
    exact ⟨min δ (ζ / 2) / 2, ⟨by linarith, by linarith [min_le_right δ (ζ / 2)]⟩, ⟨by linarith, by linarith [min_le_left δ (ζ / 2)]⟩⟩
  · filter_upwards [H.ends u (ζ - u) hu.1 (by linarith [hu.2]) (by linarith [hu.1])] with n hn
    exact hn

/-! ## The setting -/

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

theorem Icc_two (hγ : γ ∈ Ioo (√2) 2) : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩

theorem corr_mem (hγ : γ ∈ Ioo (√2) 2) : 0 < corr γ ∧ corr γ < 1 := by
  have h2 := Icc_two hγ
  have h3 : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have h4 : γ ^ 2 < 4 := by nlinarith [hγ.2, h2.1]
  refine ⟨neg_pos.2 (Real.cos_neg_of_pi_div_two_lt_of_lt ?_ ?_), ?_⟩
  · nlinarith [Real.pi_pos]
  · nlinarith [Real.pi_pos]
  · have h := (correlation_mem h2).2.2
    rwa [(correlation_mem h2).1] at h

/-- Every coupled cone and curve has a clock of its ancestor-free times: the setting `Sample` of this section exists. -/
theorem exists_sample (hγ : γ ∈ Ioo (√2) 2) (hC : Coupled γ P h ξ) : ∃ (σ : ℝ) (ℓ : ℝ≥0 → Ω → ℝ≥0), Sample γ σ P h ξ ℓ := by
  have h2 := Icc_two hγ
  have := hC.prob
  obtain ⟨σ, hσ, H⟩ := Sk22.planar_right h2
  have hg : 2 < γ ^ 2 := by
    have := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [hγ.1, Real.sqrt_nonneg 2]
  have hg' : γ ^ 2 < 4 := by nlinarith [hγ.2, h2.1]
  have hK : 4 < kappa' γ ∧ kappa' γ < 8 := by
    unfold kappa'
    constructor
    · rw [lt_div_iff₀ (by linarith)]; linarith
    · rw [div_lt_iff₀ (by linarith)]; linarith
  have hZ := H P h ξ hC
  obtain ⟨ℓ, h1, h3, h4, -⟩ := MoT.Sk02x.join1_13 hK hσ hZ
  have e : kappa' γ / 8 = 2 / γ ^ 2 := by unfold kappa'; ring
  rw [(correlation_mem h2).1] at hZ
  rw [e] at h4
  exact ⟨σ, ℓ, hC, hσ, hZ, h1, h3, h4⟩

/-- The gaps of the ancestor-free set are the intervals `(T_{v-}, T_v)` at the labels. -/
theorem gap_iff_label {z : ℝ≥0 → ℝ × ℝ} {ℓ : ℝ≥0 → ℝ≥0} (H : IsClock (ancFree z) ℓ) (a b : ℝ≥0) :
    IsGap (ancFree z) a b ↔ ∃ v ∈ gapLabels ℓ, a = invL ℓ v ∧ b = invR ℓ v := by
  have h0 : (0 : ℝ≥0) ∈ ancFree z := fun s hs h => absurd (hs.trans h.1) (lt_irrefl _)
  rw [SGAP.isGap_iff H h0]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨ℓ b, h1, h2, h3⟩
  · rintro ⟨v, hv, rfl, rfl⟩
    rw [Pf.S27_G1.clock_invR H v]
    exact ⟨hv, rfl, rfl⟩

/-- The ancestor-free set does not change under a translation of the path. -/
theorem ancFree_incr (Z : ℝ → ℝ × ℝ) : ancFree (Sk25.incrZ Z 0) = ancFree fun t : ℝ≥0 => Z t := by
  have h : ∀ s t, IsAnc (Sk25.incrZ Z 0) s t ↔ IsAnc (fun t : ℝ≥0 => Z t) s t := fun s t => by
    simp [IsAnc, Sk25.incrZ]
  ext t
  simp only [ancFree, mem_ofPred_eq, h]

/-! ## Suffix minima -/

theorem gapExc_apply {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) (a b u : ℝ≥0) : (gapExc z a b).1 u = z (a + min u (b - a)) - z a := by
  have hc : Continuous (piece z a b) := by unfold piece; fun_prop
  show toC (piece z a b) u = _
  rw [toC, dite_eq_left hc]; rfl

theorem coord_sub (j : Side) (p q : ℝ × ℝ) : coord j (p - q) = coord j p - coord j q := by cases j <;> rfl

/-- The level of a suffix minimum of the jumping coordinate is in `(0,l)` (from 26.Tr5). -/
theorem stop_level {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {j : Side} {a b : ℝ≥0} (hab : a < b)
    (hin : ∀ i, ∀ s ∈ Ioo a b, coord i (z a) < coord i (z s)) (hE : ∀ s ∈ Ioo a b, ∃ u ∈ Icc s b, coord j (z u) < coord j (z b))
    {u : ℝ≥0} {v : ℝ} (H : IsStop (gapExc z a b) j u v) : v ∈ Ioo 0 (coord j (z b) - coord j (z a)) := by
  obtain ⟨h1, h2, h3, h4⟩ := H
  have h2 : u < b - a := h2
  have e : a + (b - a) = b := add_tsub_cancel_of_le hab.le
  have hs : a + u ∈ Ioo a b := ⟨lt_add_of_pos_right a h1, e ▸ (add_lt_add_iff_left a).2 h2⟩
  rw [gapExc_apply hz, min_eq_left h2.le, coord_sub] at h3
  have h5 := hin j _ hs
  refine ⟨by linarith, ?_⟩
  have h6 := suffix_lt (z := z) (j := j) hE hs fun w hw => by
    have h7 : w - a ≤ b - a := tsub_le_tsub_right hw.2 a
    have h8 := h4 (w - a) ⟨le_tsub_of_add_le_left hw.1, h7⟩
    rw [gapExc_apply hz, min_eq_left h7, add_tsub_cancel_of_le (hs.1.le.trans hw.1), coord_sub] at h8
    linarith
  linarith

/-- `r(v)` is a suffix minimum at the level `v`, for every `0 < v < l`. -/
theorem stop_lastAt {z : ℝ≥0 → ℝ × ℝ} (hz : Continuous z) {j : Side} {a b : ℝ≥0} (hab : a < b) {v : ℝ}
    (hv : v ∈ Ioo 0 (coord j (z b) - coord j (z a))) : IsStop (gapExc z a b) j (lastAt (gapExc z a b) j v) v := by
  have h0 : coord j ((gapExc z a b).1 0) = 0 := by rw [gapExc_apply hz, coord_sub]; simp
  have hl : coord j ((gapExc z a b).1 (gapExc z a b).2) = coord j (z b) - coord j (z a) := by
    show coord j ((gapExc z a b).1 (b - a)) = _
    rw [gapExc_apply hz, min_self, add_tsub_cancel_of_le hab.le, coord_sub]
  obtain ⟨h1, h2, h3⟩ := (lastAt_spec _ j _ h0 hl).1 v hv
  refine ⟨h1.1, h1.2, h2, fun w hw => ?_⟩
  rcases hw.1.eq_or_lt with e | e
  · exact e ▸ h2.ge
  · exact (h3 w ⟨e, hw.2⟩).le

/-! ## Theorem 26.1 -/

/-- **The component of the gap `(a,b)` lies on the side `j` of the inward chord**: the gap is the filling interval of a component `V` of the
inward chord `Γ` of a bead of the future half, `V` has a closed chart with the root at `∞`, and in each such chart `Γ`, until the birth of `V`, goes round `V`
clockwise for `j = L`, so that `V` is on its right, and counterclockwise for `j = R`, so that `V` is on its left. -/
def OnSide (γ : ℝ) (h : PlaneField) (η : Contour) (j : Side) (a b : ℝ≥0) : Prop :=
  ∃ D p F o e β, Sk25.BeadPath γ h η 0 D p F o e β ∧ ∃ V ∈ (Sk25.inChord p).faces, (a : ℝ) = fillStart β V ∧ (b : ℝ) = fillEnd β V ∧
    (∃ s φ u, Sk25.IsSwallowed (Sk25.bigK γ) (Sk25.inChord p) (Sk25.readIn p) V s φ u) ∧
    ∀ s φ u, Sk25.IsSwallowed (Sk25.bigK γ) (Sk25.inChord p) (Sk25.readIn p) V s φ u →
      ∀ t, (Sk25.inChord p).born V t → Turns j ((Sk25.inChord p).part 0 t) φ

/-- **Theorem 26.1** (`39-transfer` 16-49), for the cone with its curve and any clock `ℓ` of its ancestor-free times, `z` the pair of lengths after time zero. There is
one Borel map `Ψ` with the following properties.

(1) *Law.* Given `𝓢 = σ(Z(T_v) : v ≥ 0)` the rooted disks at all jumps are independent, the one at a jump of size `l` with the law of the disk of perimeter `l` with
one normalized length mark as root (`For.rootedAt γ l`, given for every `l > 0`).

(2) Almost surely the gaps are the intervals `(T_{v-}, T_v)`, and for every gap `(a,b)` there are its jumping colour `j`, its size `l`, and its timed disk `q`: the
component with its field and filling in the centred chart, root at `∞`; there is only one, and it is `Ψ(e, ζ)`. The perimeter is `l`; both ends of the filling are the
root; every scalar link between strictly interior times is an equality in the closed disk; at every strictly interior `u` with `e^j(u) = v = min_{[u,ζ]} e^j` one has
`0 < v < l`, and the curve is at length `v` from the root, clockwise for `j = L`, counterclockwise for `j = R`; `r(v)` is such a time for every `0 < v < l`; and the
component is on the right of the inward chord for `j = L`, on the left for `j = R`. -/
theorem thm26_1 (hγ : γ ∈ Ioo (√2) 2) :
    ∃ Ψ : Mk → TDisk, Measurable Ψ ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
      (∃ σ ℓ, Sample γ σ P h ξ ℓ) ∧ ∀ σ ℓ, Sample γ σ P h ξ ℓ →
        CondIndepMarks P (⨆ v : ℝ≥0, MeasurableSpace.comap (fun x => futZ γ h ξ (invR (path ℓ x) v) x) inferInstance) (fun x => gapLabels (path ℓ x))
          (fun v x => (Ψ (gapMark (path ℓ x) (path (futZ γ h ξ) x) v)).disk γ)
          (fun v x => For.rootedAt γ (gapSize (path ℓ x) (path (futZ γ h ξ) x) v)) ∧
        ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
          let z := futPath γ (h x) η
          (∀ a b, IsGap (ancFree z) a b ↔ ∃ v ∈ gapLabels (path ℓ x), a = invL (path ℓ x) v ∧ b = invR (path ℓ x) v) ∧
          ∀ a b, IsGap (ancFree z) a b → ∃ (j : Side) (l : ℝ) (q : TDisk),
            (0 < l ∧ coord j (z b) = coord j (z a) + l ∧ coord j.opp (z b) = coord j.opp (z a)) ∧
            (∀ q', IsTimedDisk γ (h x) η a b q' ↔ q' = q) ∧ q = Ψ (gapExc z a b) ∧
            For.rootLen γ q.1 univ = ENNReal.ofReal l ∧ (q.2 0 = pole ∧ q.2 (b - a) = pole) ∧
            (∀ (i : Side) (s t : ℝ≥0), a < s → s ≤ t → t < b → coord i (z s) = coord i (z t) → (∀ w ∈ Icc s t, coord i (z s) ≤ coord i (z w)) →
              q.2 (s - a) = q.2 (t - a)) ∧
            (∀ u v, IsStop (gapExc z a b) j u v → v ∈ Ioo 0 l ∧ q.2 u = sidePt γ q.1 j l v) ∧
            (∀ v ∈ Ioo 0 l, IsStop (gapExc z a b) j (lastAt (gapExc z a b) j v) v) ∧
            OnSide γ (h x) η j a b := by
  obtain ⟨Ψ, hΨ, HΨ⟩ := MoT.S26TR7.n26_Tr7 γ hγ
  refine ⟨Ψ, hΨ, fun {Ω} _ P h ξ hC => ⟨exists_sample hγ hC, fun σ ℓ hS => ⟨?_, ?_⟩⟩⟩
  · refine MoT.S26TR15.n26_Tr15b hγ hS (fun v x => Ψ (gapMark (path ℓ x) (path (futZ γ h ξ) x) v)) ?_
    filter_upwards [HΨ P h ξ hC, hS.clock] with x h1 h2 v hv
    exact (h1 _ _ ((gap_iff_label h2 _ _).2 ⟨v, hv, rfl, rfl⟩)).1
  · have := hC.prob
    have hρ : 0 < corr γ ∧ corr γ < 1 := corr_mem hγ
    filter_upwards [HΨ P h ξ hC, hS.clock, MoT.S26TR5.n26_Tr5 hS.pos hρ hS.bm, MoT.S26TR13.n26_Tr13a hγ hS, MoT.S26TR13.n26_Tr13b hγ hS, MoT.S26TR14.n26_Tr14b hγ hS,
      Sk25.gaps_iff hγ P h ξ hC 0, MoT.S25BRC.n25_Fl2_beads hγ P h ξ hC 0, hS.bm.cont] with x h1 h2 h5 h13 h13' h14 hF hB hz
    refine ⟨gap_iff_label h2, fun a b hab => ?_⟩
    obtain ⟨j, hj, hback, hin, hE⟩ := h5 a b hab
    have hq := (h1 a b hab).1
    obtain ⟨p1, p2⟩ := h13' j a b hj _ hq
    obtain ⟨l1, l2⟩ := h13 a b hab _ hq
    refine ⟨j, coord j (futPath γ (h x) (quantumCurve γ (h x) (ξ x)) b) - coord j (futPath γ (h x) (quantumCurve γ (h x) (ξ x)) a), _,
      ⟨sub_pos.2 hj.2, by ring, hback⟩, fun q' => ⟨fun H => MoT.S26DU.n26_D2 γ _ _ _ _ _ _ H hq, fun H => H ▸ hq⟩, rfl, p1, ⟨hq.start, l1⟩, l2,
      fun u v H => ⟨stop_level hz hab.lt hin hE H, p2 u v H⟩, fun v hv => stop_lastAt hz hab.lt hv, ?_⟩
    have hab' : IsGap (ancFree (Sk25.incrZ (lengthPair γ (h x) (quantumCurve γ (h x) (ξ x))) 0)) a b := by
      rw [ancFree_incr]; exact hab
    obtain ⟨D, p, F, o, e, β, hD, V, hV, e1, e2⟩ := (hF a b).1 hab'
    refine ⟨D, p, F, o, e, β, hD, V, hV, e1, e2, ?_, h14 D p F o e β hD V hV j a b hj e1 e2⟩
    obtain ⟨-, -, -, -, -, -, H⟩ := hB.2.2 D p F o e β hD
    obtain ⟨-, s, φ, u, H1, -⟩ := H V hV
    exact ⟨s, φ, u, H1⟩

/-- The side of the rooted filling of a component is the colour of its gap (the form used in 27.3 and 27.6). -/
theorem side_eq_colour (hγ : γ ∈ Ioo (√2) 2) {σ : ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hS : Sample γ σ P h ξ ℓ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      let z := futPath γ (h x) η
      ∀ D p F o e β, Sk25.BeadPath γ (h x) η 0 D p F o e β → ∀ V ∈ (Sk25.inChord p).faces,
        ∀ j a b, IsJumpGap z j a b → (a : ℝ) = fillStart β V → (b : ℝ) = fillEnd β V →
          ∀ s φ u, Sk25.IsSwallowed (Sk25.bigK γ) (Sk25.inChord p) (Sk25.readIn p) V s φ u → Sk25.GoesAs s (Sk25.inChord p) V φ → s = j := by
  filter_upwards [MoT.S26TR14.n26_Tr14b hγ hS] with x hx
  intro η z D p F o e β hD V hV j a b hj e1 e2 s φ u hs ⟨t, ht, hg⟩
  have h1 := hx D p F o e β hD V hV j a b hj e1 e2 s φ u hs t ht
  have h2 : Turns s ((Sk25.inChord p).part 0 t) φ := ⟨h1.1, hg⟩
  cases s <;> cases j
  · rfl
  · exact absurd h1 (not_turns_both hs.inj h2)
  · exact absurd h2 (not_turns_both hs.inj h1)
  · rfl

end MoT.Sk26t
