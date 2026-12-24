import IGBlueprint.CommonGate
import IGBlueprint.Lib.N27_3_SignedUnique
import IGBlueprint.Lib.N27_3FinRule
import IGBlueprint.Lib.N27_5FinGap
import IGBlueprint.Lib.N5_3LiftBase

/-!
# Node 21.O1: the gap of two arcs through one point, read in a chart

`thetaF f e p z` is the lift of `arg (p - z)` on the closed `e`-side of the chart `f`. An arc that
runs on that side before its visit differs from this lift by a whole number of turns (`Reads`), and
this is what `Flattening.gap` compares. On a connected set on the sides of two charts the two lifts
differ by one constant (`theta_const`). `side_lemma` compares the sides of two charts, and
`flat_indep` says that the side and the gap do not depend on the chart.
-/

set_option autoImplicit false

open Set Filter Topology Metric
open scoped Real
open IGBlueprint IGBlueprint.Lib IGBlueprint.Passage IGBlueprint.Flattening

namespace MoT.Pf.S21_O1

noncomputable def thetaF (f : Flattening) (e : Side) (p z : ℂ) : ℝ :=
  Flattening.halfArg e (-f.F z) - f.L z p

/-- The closed `e`-side of a chart. -/
def half (f : Flattening) (e : Side) : Set ℂ := {z | 0 ≤ -e.sign * (f.F z).im}

theorem sign_cases (e : Side) : e.sign = 1 ∨ e.sign = -1 := by
  cases e <;> simp [Side.sign]

theorem sign_opp (e : Side) : e.opp.sign = -e.sign := by
  cases e <;> simp [Side.sign, Side.opp]

theorem opp_opp (e : Side) : e.opp.opp = e := by
  cases e <;> rfl

theorem height_eq (f : Flattening) (e : Side) (b : Passage) (u : ℝ) :
    f.height e b u = -e.sign * (f.F (b.pos u)).im := rfl

theorem halfArg_ofReal (e : Side) {r : ℝ} (hr : 0 < r) :
    Flattening.halfArg e (r : ℂ) = 0 := by
  have h : star (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
  unfold Flattening.halfArg Side.select
  rw [h, Complex.arg_ofReal_of_nonneg hr.le]
  simp

theorem halfArg_neg_ofReal (e : Side) {r : ℝ} (hr : 0 < r) :
    Flattening.halfArg e (-(r : ℂ)) = e.sign * π := by
  have h : star (-(r : ℂ)) = ((-r : ℝ) : ℂ) := by
    rw [star_neg, show star (r : ℂ) = (r : ℂ) from Complex.conj_ofReal r, Complex.ofReal_neg]
  have h' : -(r : ℂ) = ((-r : ℝ) : ℂ) := by rw [Complex.ofReal_neg]
  unfold Flattening.halfArg Side.select
  rw [h, h', Complex.arg_ofReal_of_neg (by linarith : -r < 0)]
  cases e <;> simp [Side.sign]

section Theta

variable {f g : Flattening} {e e' : Side} {p z : ℂ}

theorem ne_zero_of (h0 : f.F p = 0) (hz : z ≠ p) : -f.F z ≠ 0 := by
  rw [neg_ne_zero]
  intro h
  exact hz (f.F.injective (h.trans h0.symm))

theorem argOf_theta (hf : PairLift univ f.F f.L) (h0 : f.F p = 0) (hz : z ≠ p) :
    ArgOf (thetaF f e p z) (p - z) := by
  have hx : ArgOf (p - z).arg (p - z) := N27_3Fin.argOf_arg (sub_ne_zero.2 hz.symm)
  have h1 := N27_3Fin.pairLift_add hf (mem_univ z) (mem_univ p) hx
  rw [h0, zero_sub] at h1
  have h2 : ArgOf (Flattening.halfArg e (-f.F z)) (-f.F z) :=
    N27_5Fin.argOf_halfArg e (ne_zero_of h0 hz)
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff h2 h1
  have h3 := N27_3Fin.argOf_add_turn hx j
  have e1 : thetaF f e p z = (p - z).arg + j * fullTurn := by
    unfold thetaF; linarith
  rwa [e1]

theorem theta_contOn (hf : PairLift univ f.F f.L) (h0 : f.F p = 0) {S : Set ℂ}
    (hS : S ⊆ half f e) (hp : p ∉ S) : ContinuousOn (thetaF f e p) S := by
  have hne : ∀ z ∈ S, z ≠ p := fun z hz h => hp (h ▸ hz)
  refine ContinuousOn.sub ?_ ?_
  · refine (N27_5Fin.halfArg_contOn e).comp f.F.continuous.neg.continuousOn fun z hz => ?_
    refine ⟨?_, ne_zero_of h0 (hne z hz)⟩
    have := hS hz
    simp only [half, mem_ofPred_eq] at this
    rw [Complex.neg_im]
    linarith
  · refine hf.1.comp (f := fun z : ℂ => (z, p)) (by fun_prop) fun z hz => ?_
    exact ⟨mem_univ _, mem_univ _, hne z hz⟩

/-- On a connected set on the sides of two charts the two lifts differ by one constant. -/
theorem theta_const (hf : PairLift univ f.F f.L) (hg : PairLift univ g.F g.L)
    (hf0 : f.F p = 0) (hg0 : g.F p = 0) {S : Set ℂ} (hS : IsPreconnected S)
    (h1 : S ⊆ half f e) (h2 : S ⊆ half g e') (hp : p ∉ S) :
    ∃ c : ℝ, ∀ z ∈ S, thetaF f e p z - thetaF g e' p z = c := by
  rcases S.eq_empty_or_nonempty with h | ⟨z₀, hz₀⟩
  · exact ⟨0, fun z hz => by simp [h] at hz⟩
  have hne : ∀ z ∈ S, z ≠ p := fun z hz h => hp (h ▸ hz)
  refine ⟨thetaF f e p z₀ - thetaF g e' p z₀, fun z hz => ?_⟩
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (argOf_theta (e := e) hf hf0 (hne z₀ hz₀))
    (argOf_theta (e := e') hg hg0 (hne z₀ hz₀))
  have key := N5_3LiftBase.arg_lifts_eqOn hS (f := fun z => p - z)
    (a := thetaF f e p) (b := fun z => thetaF g e' p z + j * fullTurn)
    (theta_contOn hf hf0 h1 hp) ((theta_contOn hg hg0 h2 hp).add continuousOn_const)
    (fun z hz => argOf_theta hf hf0 (hne z hz))
    (fun z hz => N27_3Fin.argOf_add_turn (argOf_theta hg hg0 (hne z hz)) j) hz₀ (by linarith)
  have := key hz
  simp only at this
  rw [this]
  linarith

end Theta

/-- Before its visit the arc is the lift of the chart plus `N` turns. -/
def Reads (f : Flattening) (e : Side) (p : ℂ) (x : Passage) (v : ℝ) (N : ℤ) : Prop :=
  ∀ᶠ u in 𝓝[<] v, x.arg u v = thetaF f e p (x.pos u) + fullTurn * N

theorem reads_unique {f : Flattening} {e : Side} {p : ℂ} {x : Passage} {v : ℝ} {N N' : ℤ}
    (h : Reads f e p x v N) (h' : Reads f e p x v N') : N = N' := by
  obtain ⟨u, h1, h2⟩ := (h.and h').exists
  have h3 : fullTurn * (N : ℝ) = fullTurn * (N' : ℝ) := by linarith
  have ht : fullTurn ≠ 0 := by unfold fullTurn; positivity
  exact_mod_cast mul_left_cancel₀ ht h3

theorem reads_incoming {f : Flattening} {e : Side} {a b : Passage} {s t : ℝ} {m n : ℤ} {p : ℂ}
    (h : f.branches e a b s t m n) (hp : b.pos t = p) : Reads f e p b t n := by
  filter_upwards [h.2] with u hu
  unfold Flattening.angle at hu
  rw [hp] at hu
  unfold thetaF
  linarith

/-- On a straightened arc the lift of the arc plus the lift of the chart is one number of turns. -/
theorem arc_const {f : Flattening} {a : Passage} {s : ℝ} (hf : f.straight a s)
    (ha : a.localArc s) :
    ∃ d > 0, ∃ j : ℤ, N27_3Fin.Straight f.F a.pos s d ∧ ContinuousOn a.pos (Icc (s - d) (s + d)) ∧
      InjOn a.pos (Icc (s - d) (s + d)) ∧ ∀ u ∈ Icc (s - d) (s + d), ∀ v ∈ Icc (s - d) (s + d),
        u < v → a.arg u v + f.L (a.pos u) (a.pos v) = fullTurn * j := by
  obtain ⟨d, hd, h⟩ := N27_3Fin.straight_of hf ha
  obtain ⟨-, hS, hc, hi, hl⟩ := h d hd le_rfl
  set K := Icc (s - d) (s + d) with hK
  have hT : IsPreconnected (secantDomain K) := by
    have : Convex ℝ (secantDomain K) := by
      have e1 : secantDomain K = (LinearMap.fst ℝ ℝ ℝ) ⁻¹' K ∩ (LinearMap.snd ℝ ℝ ℝ) ⁻¹' K ∩
          (LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ) ⁻¹' Ioi 0 := by
        ext z
        simp [secantDomain, sub_pos, and_assoc]
      rw [e1]
      exact (((convex_Icc _ _).linear_preimage _).inter
        ((convex_Icc _ _).linear_preimage _)).inter ((convex_Ioi (0 : ℝ)).linear_preimage _)
    exact this.isPreconnected
  have hne : ∀ z ∈ secantDomain K, a.pos z.1 ≠ a.pos z.2 := fun z hz h =>
    hz.2.2.ne (hi hz.1 hz.2.1 h)
  have h2 : ContinuousOn (fun z : ℝ × ℝ => f.L (a.pos z.1) (a.pos z.2)) (secantDomain K) := by
    have h3 : ContinuousOn (fun z : ℝ × ℝ => (a.pos z.1, a.pos z.2)) (secantDomain K) :=
      (hc.comp continuous_fst.continuousOn fun z hz => hz.1).prodMk
        (hc.comp continuous_snd.continuousOn fun z hz => hz.2.1)
    exact hf.1.1.comp h3 fun z hz => ⟨mem_univ _, mem_univ _, hne z hz⟩
  have harg : ∀ z ∈ secantDomain K,
      ArgOf (a.arg z.1 z.2 + f.L (a.pos z.1) (a.pos z.2)) (f.F (a.pos z.2) - f.F (a.pos z.1)) :=
    fun z hz => N27_3Fin.pairLift_add hf.1 (mem_univ _) (mem_univ _) (hl.2 z hz)
  have hpos : ∀ z ∈ secantDomain K, ArgOf 0 (f.F (a.pos z.2) - f.F (a.pos z.1)) := by
    intro z hz
    obtain ⟨r, hr, he⟩ := hS.diff_pos hz.1 hz.2.1 hz.2.2
    rw [he]
    exact N27_3Fin.argOf_of_pos hr
  have hz₀ : ((s - d, s + d) : ℝ × ℝ) ∈ secantDomain K :=
    ⟨⟨le_rfl, by linarith⟩, ⟨by linarith, le_rfl⟩, show s - d < s + d by linarith⟩
  obtain ⟨j, hj⟩ := N27_3Fin.argOf_diff (harg _ hz₀) (hpos _ hz₀)
  have key := N5_3LiftBase.arg_lifts_eqOn hT
    (f := fun z : ℝ × ℝ => f.F (a.pos z.2) - f.F (a.pos z.1))
    (a := fun z => a.arg z.1 z.2 + f.L (a.pos z.1) (a.pos z.2)) (b := fun _ => fullTurn * j)
    (hl.1.add h2) continuousOn_const harg
    (fun z hz => by
      have h4 := N27_3Fin.argOf_add_turn (hpos z hz) j
      rwa [zero_add, mul_comm] at h4)
    (z₀ := (s - d, s + d)) hz₀ (by dsimp only; rw [mul_comm]; linarith)
  refine ⟨d, hd, j, hS, hc, hi, fun u hu v hv huv => ?_⟩
  exact key (x := (u, v)) ⟨hu, hv, huv⟩

theorem reads_receiver {f : Flattening} {e : Side} {a b : Passage} {s t : ℝ} {m n : ℤ}
    (h : f.branches e a b s t m n) (hf : f.straight a s) (ha : a.localArc s) (e' : Side) :
    Reads f e' (a.pos s) a s m := by
  obtain ⟨d, hd, j, hS, -, -, hj⟩ := arc_const hf ha
  have hjm : j = m := by
    have h1 : ∀ᶠ u in 𝓝[>] s, u ∈ Ioo s (s + d) := Ioo_mem_nhdsGT (by linarith)
    obtain ⟨u, hu1, hu2⟩ := (h.1.and h1).exists
    have h2 := hj s hS.mid u ⟨by linarith [hu2.1], hu2.2.le⟩ hu2.1
    unfold Flattening.angle at hu1
    have h3 : fullTurn * (j : ℝ) = fullTurn * (m : ℝ) := by linarith
    have ht : fullTurn ≠ 0 := by unfold fullTurn; positivity
    exact_mod_cast mul_left_cancel₀ ht h3
  have h1 : ∀ᶠ u in 𝓝[<] s, u ∈ Ioo (s - d) s := Ioo_mem_nhdsLT (by linarith)
  filter_upwards [h1] with u hu
  have huK : u ∈ Icc (s - d) (s + d) := ⟨hu.1.le, by linarith [hu.2]⟩
  have h2 := hj u huK s hS.mid hu.2
  obtain ⟨r, hr, he⟩ := hS.backward huK hu.2
  unfold thetaF
  rw [he, neg_neg, halfArg_ofReal e' hr, ← hjm]
  linarith

/-- The gap read by two integers of turns. -/
theorem gap_reads {f : Flattening} {e : Side} {a b : Passage} {k s t d : ℝ}
    (hab : a.pairedAt b s t) (hf : f.straight a s) (h : f.gap e a b k s t d) :
    ∃ m n : ℤ, (∀ e', Reads f e' (a.pos s) a s m) ∧ Reads f e (a.pos s) b t n ∧
      d = b.offset - a.offset + ((n - m : ℤ) : ℝ) * period k := by
  obtain ⟨m, n, hb, hd⟩ := h
  exact ⟨m, n, fun e' => reads_receiver hb hf hab.1 e', reads_incoming hb hab.2.2.symm, hd⟩

/-- The constant of two charts, seen on an arc that lies in the set before its visit. -/
theorem reads_sub {f g : Flattening} {e e' : Side} {p : ℂ} {x : Passage} {v c : ℝ} {N N' : ℤ}
    {S : Set ℂ} (h : Reads f e p x v N) (h' : Reads g e' p x v N')
    (hS : ∀ᶠ u in 𝓝[<] v, x.pos u ∈ S)
    (hc : ∀ z ∈ S, thetaF f e p z - thetaF g e' p z = c) : c = fullTurn * ((N' : ℝ) - N) := by
  obtain ⟨u, h1, h2, h3⟩ := (h.and (h'.and hS)).exists
  have := hc _ h3
  linarith

/-- Small balls of a chart are neighbourhoods. -/
theorem exists_ball (g : Flattening) {p : ℂ} (hp : g.F p = 0) {U : Set ℂ} (hU : U ∈ 𝓝 p) :
    ∃ r > 0, ∀ z, ‖g.F z‖ < r → z ∈ U := by
  have h1 : g.F.symm 0 = p := by rw [← hp, g.F.symm_apply_apply]
  have h2 : g.F.symm ⁻¹' U ∈ 𝓝 (0 : ℂ) :=
    g.F.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [h1])
  obtain ⟨r, hr, h3⟩ := Metric.mem_nhds_iff.1 h2
  refine ⟨r, hr, fun z hz => ?_⟩
  have := h3 (mem_ball_zero_iff.2 hz)
  rwa [mem_preimage, g.F.symm_apply_apply] at this

theorem half_closure {σ r : ℝ} (hσ : σ = 1 ∨ σ = -1) {w : ℂ} (hw : ‖w‖ < r) (h : 0 ≤ σ * w.im) :
    w ∈ closure {v : ℂ | ‖v‖ < r ∧ 0 < σ * v.im} := by
  let γ : ℝ → ℂ := fun ε => w + ((ε * σ : ℝ) : ℂ) * Complex.I
  have hγ : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 w) := by
    have h0 : Continuous γ := by fun_prop
    have := h0.tendsto 0
    simp only [γ, zero_mul, Complex.ofReal_zero, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto hγ ?_
  have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖γ ε‖ < r := hγ.norm.eventually (eventually_lt_nhds hw)
  filter_upwards [h1, self_mem_nhdsWithin] with ε hε (h2 : 0 < ε)
  refine ⟨hε, ?_⟩
  have him : (γ ε).im = w.im + ε * σ := by simp [γ]
  rw [him]
  rcases hσ with rfl | rfl <;> linarith

/-- If the arc `a`, straight in `f`, lies on one side of the straightening `g` of `b`, and `b`
comes from the `e`-side of `f`, then near the point the other side of `g` lies in the `e`-side. -/
theorem side_lemma {f g : Flattening} {a b : Passage} {s t : ℝ} {e e₁ : Side}
    (hab : a.pairedAt b s t) (hf : f.straight a s) (hg : g.straight b t)
    (ha : ∀ᶠ v in 𝓝 s, 0 ≤ g.height e₁ a v) (hb : f.fromSide e b t) :
    ∃ r > 0, ∀ z, ‖g.F z‖ < r → z ∈ half g e₁.opp → z ∈ half f e := by
  have hp : g.F (a.pos s) = 0 := by rw [hab.2.2]; exact hg.2.1
  obtain ⟨d₀, hd₀, h0⟩ := N27_3Fin.straight_of hf hab.1
  obtain ⟨ε, hε, hεa⟩ := Metric.mem_nhds_iff.1 ha
  set d := min d₀ (ε / 2) with hd
  have hd0 : 0 < d := lt_min hd₀ (by linarith)
  obtain ⟨-, hS, hc, -⟩ := h0 d hd0 (min_le_left _ _)
  have hK : ∀ v ∈ Icc (s - d) (s + d), 0 ≤ g.height e₁ a v := fun v hv => hεa (by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have : d ≤ ε / 2 := min_le_right _ _
    constructor <;> linarith [hv.1, hv.2])
  obtain ⟨r, hr, hon⟩ := exists_ball g hp (hS.on_arc hc)
  set Hd : Set ℂ := {w | ‖w‖ < r ∧ 0 < -e₁.opp.sign * w.im} with hHd
  have hσ : -e₁.opp.sign = 1 ∨ -e₁.opp.sign = -1 := by
    rcases sign_cases e₁.opp with h | h <;> simp [h]
  have hHc : Convex ℝ Hd := by
    have e2 : Hd = ball (0 : ℂ) r ∩ {w | 0 < ((-e₁.opp.sign) • Complex.imLm) w} := by
      ext w
      simp [hHd]
    rw [e2]
    exact (convex_ball _ _).inter (convex_halfSpace_gt ((-e₁.opp.sign) • Complex.imLm).isLinear 0)
  set S : Set ℂ := g.F.symm '' Hd with hSdef
  have hSc : IsPreconnected S := hHc.isPreconnected.image _ g.F.symm.continuous.continuousOn
  have hmem : ∀ z, ‖g.F z‖ < r → 0 ≤ -e₁.opp.sign * (g.F z).im → z ∈ closure S := by
    intro z hz h
    have h1 := half_closure hσ hz h
    have h2 := image_closure_subset_closure_image (s := Hd) g.F.symm.continuous
    have h3 := h2 (mem_image_of_mem _ h1)
    rwa [g.F.symm_apply_apply] at h3
  set φ : ℂ → ℝ := fun z => -e.sign * (f.F z).im with hφ
  have hφc : Continuous φ := continuous_const.mul (Complex.continuous_im.comp f.F.continuous)
  have hφ0 : ∀ z ∈ S, φ z ≠ 0 := by
    rintro z ⟨w, hw, rfl⟩ h
    have him : (f.F (g.F.symm w)).im = 0 := by
      have : -e.sign ≠ 0 := by rcases sign_cases e with h | h <;> simp [h]
      exact (mul_eq_zero.1 h).resolve_left this
    have hz : ‖g.F (g.F.symm w)‖ < r := by rw [g.F.apply_symm_apply]; exact hw.1
    obtain ⟨v, hv, hv'⟩ := hon _ hz him
    have h1 := hK v hv
    rw [height_eq, hv', g.F.apply_symm_apply] at h1
    have h2 := hw.2
    rw [sign_opp, neg_neg] at h2
    linarith
  have hpos : ∃ z ∈ S, 0 < φ z := by
    have hbc : ContinuousAt b.pos t := N27_3Fin.localArc_continuousAt hab.2.1
    have hbt : Tendsto (fun u => g.F (b.pos u)) (𝓝[<] t) (𝓝 0) := by
      have := (g.F.continuous.continuousAt.comp hbc).tendsto
      simp only [Function.comp_def, hg.2.1] at this
      exact this.mono_left nhdsWithin_le_nhds
    have h1 : ∀ᶠ u in 𝓝[<] t, ‖g.F (b.pos u)‖ < r :=
      hbt.norm.eventually (eventually_lt_nhds (by simpa using hr))
    have h2 : ∀ᶠ u in 𝓝[<] t, (g.F (b.pos u)).im = 0 := by
      obtain ⟨-, -, N, hN, -, hre⟩ := hg
      exact mem_nhdsWithin_of_mem_nhds (mem_of_superset hN hre)
    obtain ⟨u, hu, hu1, hu2⟩ := (hb.2.and_eventually (h1.and h2)).exists
    have hcl : b.pos u ∈ closure S := hmem _ hu1 (by rw [hu2, mul_zero])
    have hopen : IsOpen {z | 0 < φ z} := isOpen_lt continuous_const hφc
    obtain ⟨z, hz1, hz2⟩ := mem_closure_iff.1 hcl _ hopen hu
    exact ⟨z, hz2, hz1⟩
  have hall : ∀ z ∈ S, 0 < φ z := by
    intro z hz
    by_contra hcon
    obtain ⟨z₁, hz₁, h1⟩ := hpos
    have hlt : φ z < 0 := lt_of_le_of_ne (not_lt.1 hcon) (hφ0 z hz)
    obtain ⟨z₂, hz₂, h2⟩ := hSc.intermediate_value hz hz₁ hφc.continuousOn ⟨hlt.le, h1.le⟩
    exact hφ0 z₂ hz₂ h2
  refine ⟨r, hr, fun z hz h => ?_⟩
  have hcl : z ∈ closure S := hmem z hz h
  have hclosed : IsClosed {z | 0 ≤ φ z} := isClosed_le continuous_const hφc
  exact closure_minimal (fun w hw => (hall w hw).le) hclosed hcl

/-- The sides of two straightenings of one arc agree near the point, and so does the gap. -/
theorem flat_indep {a b : Passage} {k s t d d' : ℝ} {e : Side} {f f' : Flattening}
    (hab : a.pairedAt b s t) (hf : f.straight a s) (hf' : f'.straight a s) :
    (∀ᶠ z in 𝓝 (a.pos s), 0 ≤ -e.sign * (f.F z).im ↔ 0 ≤ -e.sign * (f'.F z).im) ∧
    (f.fromSide e b t → f.gap e a b k s t d → f'.gap e a b k s t d' → d = d') := by
  have hsides := N27_3Fin.flattening_sides hf hf' hab.1
  refine ⟨?_, fun hfrom h h' => ?_⟩
  · filter_upwards [hsides] with z hz
    cases e
    · show 0 ≤ -(-1 : ℝ) * (f.F z).im ↔ 0 ≤ -(-1 : ℝ) * (f'.F z).im
      rw [neg_neg, one_mul, one_mul, ← not_lt, ← not_lt]
      exact not_congr hz.2
    · show 0 ≤ -(1 : ℝ) * (f.F z).im ↔ 0 ≤ -(1 : ℝ) * (f'.F z).im
      rw [neg_one_mul, neg_one_mul, neg_nonneg, neg_nonneg, ← not_lt, ← not_lt]
      exact not_congr hz.1
  · have hc := N27_3Fin.height_congr (b := b) hf hf' hab e
    have hc' := N27_3Fin.height_congr (b := b) hf hf' hab e.opp
    have hfrom' : f'.fromSide e b t := by
      refine ⟨?_, ?_⟩
      · filter_upwards [hfrom.1, mem_nhdsWithin_of_mem_nhds hc'] with u hu hu'
        rw [N27_3Fin.height_nonneg_iff] at hu ⊢
        rwa [← hu']
      · exact (hfrom.2.and_eventually (mem_nhdsWithin_of_mem_nhds hc)).mono fun u hu => hu.2.1 hu.1
    exact (N27_3.signed_unique (a := a) (b := b) ⟨hab, f, hf, hfrom, h⟩
      ⟨hab, f', hf', hfrom', h'⟩).2

end MoT.Pf.S21_O1
