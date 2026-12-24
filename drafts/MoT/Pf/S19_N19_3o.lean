import MoT.Pf.S19_N19_3
import MoT.SrfCut
import IGBlueprint.Lib.N17_2Chart
import IGBlueprint.Lib.N19_2Geo
import IGBlueprint.Lib.N46_2FinRcA

/-!
# Node 19.N19.3, the order of the blocks and of the banks, at time `0`

Text: Section 19, reading node N19.3: the outward order of the blocks of a half is the order of their banks on the root
walls. Take two blocks `U`, `U'` with `U` entered first. The bank intervals are disjoint, since a bank point with one
preimage in a chart is not a limit of the rest of the half. If the bank of `U'` came first, the walk from a point of `U'`
would merge with the root walk before the bank of `U'` ends, hence before the bank of `U` begins: it would run over the
bank of `U`, and so the cut at a time after all visits of `U` would reach a point which is not a limit of the rest.

`n19_3_order_zero` is proved from these named inputs, none of which is proved here.

* `hfill` (19.N19.2), `hclock` and `harea` (17.N17.3), `h171` (Theorem 17.1 at time `0`): the inputs of `n19_3_blocks`.
* `h18`: the first conclusion of `lemma18_1`.
* `hwalk`: the statement of `n19_4_walk`. `hmarks`, `hbanks`: the statements of `n19_8_marks`, `n19_8_banks`.
-/

set_option autoImplicit false
noncomputable section

namespace MoT.Pf.S19_N19_3o

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped unitInterval ENNReal
open IGBlueprint MoT MoT.Sfc IGBlueprint.Lib.CurveBorel

/-! ### The words of the walk and bank facts -/

/-- A block chart: `b` fills the closed half-plane, and `f` carries it to the outward curve inside `V`. -/
def BlockChart (A : Curve) (V : Region) (f : SphereMap) (b : Curve) : Prop :=
  (∃ x y, ChordChart f V x y) ∧ b.start = pt 0 ∧ b.finish = pole ∧ b.trace = closure half ∧ b.map f = A.inBlock V

/-- The distances from 0 of the points of the ray of side `d` which `b` has filled up to the parameter `u`. -/
def axisSet (b : Curve) (u : ℝ) (d : Side) : Set ℝ :=
  {r | 0 ≤ r ∧ ∀ r' ∈ Icc 0 r, realPt (d.sign * r') ∈ b.run '' Icc 0 u}

def axisEnd (b : Curve) (u : ℝ) (d : Side) : ℝ := sSup (axisSet b u d)

/-- The side of the chart on which the colour `i` of the half `e` is. -/
def chartSide (e i : Side) : Side := e.select i.opp i

/-! ### Curves -/

theorem continuous_run' (c : Curve) : Continuous c.run := IGBlueprint.Lib.N17_2Window.continuous_run c

/-- The trace of a piece of a curve. -/
theorem trace_part (c : Curve) {a b : ℝ} (hab : a ≤ b) : (c.part a b).trace = c.run '' Icc a b := by
  let q : RawCurve := ⟨fun t => c.run (a + (b - a) * t), (continuous_run' c).comp (by fun_prop)⟩
  have h1 : c.part a b = Curve.ofRaw q := IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl
  have h2 : (Curve.ofRaw q).trace = range q := IGBlueprint.Lib.N19_2.trace_ofRaw q
  rw [h1, h2]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, rfl⟩
    refine ⟨a + (b - a) * t, ⟨?_, ?_⟩, rfl⟩
    · nlinarith [t.2.1]
    · nlinarith [t.2.2]
  · rintro _ ⟨t, ht, rfl⟩
    rcases eq_or_lt_of_le hab with h | h
    · refine ⟨0, ?_⟩
      show c.run (a + (b - a) * ((0 : I) : ℝ)) = c.run t
      have : t = a := le_antisymm (h ▸ ht.2) ht.1
      simp [this]
    · have hba : 0 < b - a := sub_pos.2 h
      refine ⟨⟨(t - a) / (b - a), div_nonneg (sub_nonneg.2 ht.1) hba.le,
        (div_le_one hba).2 (by linarith [ht.2])⟩, ?_⟩
      show c.run (a + (b - a) * ((t - a) / (b - a))) = c.run t
      rw [mul_div_cancel₀ _ hba.ne', add_sub_cancel]

/-! ### The outward curve of a half -/

/-- The outward curve of a half of a proper contour, as a raw curve. -/
theorem outward_raw {c : Contour} (hc : c.proper) (e : Side) :
    ∃ pG : RawCurve, outward c 0 e = Curve.ofRaw pG ∧ (∀ q : I, (q : ℝ) < 1 →
      pG q = pt (c.η (e.sign * (q / (1 - q))))) ∧ ∀ q : I, ¬ (q : ℝ) < 1 → pG q = pole := by
  set F : ℝ → Sph := fun t => if t < 1 then pt (c.η (0 + e.sign * t / (1 - t))) else pole with hF
  have hcont : ContinuousOn F unitInterval := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with h1 | h1
    · have : F =ᶠ[𝓝 t] fun t => pt (c.η (0 + e.sign * t / (1 - t))) := by
        filter_upwards [gt_mem_nhds h1] with x hx
        rw [hF]; exact ite_eq_left hx
      refine (ContinuousAt.congr ?_ this.symm).continuousWithinAt
      exact OnePoint.continuous_coe.continuousAt.comp (hc.1.continuousAt.comp
        (continuousAt_const.add ((continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by simp; linarith))))
    · have h2 : F t = pole := by rw [hF]; exact ite_eq_right (by rw [h1]; exact lt_irrefl _)
      subst h1
      intro U hU
      rw [h2] at hU
      have hev : ∀ᶠ t in 𝓝[<] (1 : ℝ), pt (c.η (0 + e.sign * t / (1 - t))) ∈ U := by
        have hdiv : Tendsto (fun t : ℝ => t / (1 - t)) (𝓝[<] 1) atTop := by
          have h0 : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
            refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
            · have h0 : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
              rw [sub_self] at h0
              exact h0.mono_left nhdsWithin_le_nhds
            · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.2 (show t < 1 from ht)
          have h2 := tendsto_inv_nhdsGT_zero.comp h0
          refine Tendsto.atTop_mul_pos one_pos h2 (tendsto_id.mono_left nhdsWithin_le_nhds) |>.congr fun t => ?_
          simp only [Function.comp_apply, id_eq]
          ring
        cases e with
        | left =>
          have h3 : Tendsto (fun t : ℝ => 0 + Side.left.sign * t / (1 - t)) (𝓝[<] 1) atBot := by
            refine (tendsto_neg_atTop_atBot.comp hdiv).congr fun t => ?_
            simp only [Function.comp_apply, show Side.left.sign = (-1 : ℝ) from rfl]
            ring
          exact (hc.2.1.comp h3) hU
        | right =>
          have h3 : Tendsto (fun t : ℝ => 0 + Side.right.sign * t / (1 - t)) (𝓝[<] 1) atTop := by
            refine hdiv.congr fun t => ?_
            simp only [show Side.right.sign = (1 : ℝ) from rfl]
            ring
          exact (hc.2.2.comp h3) hU
      rw [mem_map]
      have hsub : unitInterval ⊆ Iio 1 ∪ {1} := fun x hx => (lt_or_eq_of_le hx.2).imp id id
      refine nhdsWithin_mono 1 hsub ?_
      rw [nhdsWithin_union, mem_sup]
      constructor
      · filter_upwards [hev, self_mem_nhdsWithin] with t ht ht1
        have ht3 : t < 1 := ht1
        show F t ∈ U
        rw [hF]
        simp only [ite_eq_left ht3]
        exact ht
      · rw [nhdsWithin_singleton, mem_pure]
        show F 1 ∈ U
        rw [h2]
        exact mem_of_mem_nhds hU
  obtain ⟨p, hp⟩ : ∃ p : RawCurve, ∀ u : I, p u = F u :=
    ⟨⟨fun u => F u, hcont.comp_continuous continuous_subtype_val fun u => u.2⟩, fun _ => rfl⟩
  refine ⟨p, IGBlueprint.Lib.N17_2Chart.ofFun_eq hp, fun q hq => ?_, fun q hq => ?_⟩
  · rw [hp q, hF]; simp only [ite_eq_left hq, zero_add]; rw [mul_div_assoc]
  · rw [hp q, hF]; exact ite_eq_right hq

theorem sign_sign (e : Side) (x : ℝ) : e.sign * (e.sign * x) = x := by
  cases e <;> simp [Side.sign]

theorem strictMono_sign {τ : ℝ ≃o ℝ} (e : Side) : StrictMono fun x => e.sign * τ (e.sign * x) := by
  intro a b hab
  cases e
  · have h : τ (-b) < τ (-a) := τ.strictMono (by linarith)
    simpa [Side.sign] using h
  · simpa [Side.sign] using τ.strictMono hab

/-- A change of clock which fixes `0` does not change the outward curves at `0`. -/
theorem outward_retime {c : Contour} (hc : c.proper) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0) (e : Side) :
    outward (retime c τ) 0 e = outward c 0 e := by
  obtain ⟨p, hp, hp1, hp2⟩ := outward_raw hc e
  obtain ⟨q, hq, hq1, hq2⟩ := outward_raw (MoT.Pf.S19_N19_3.proper_retime hc τ) e
  set y : ℝ → ℝ := fun x => e.sign * τ (e.sign * x) with hy
  have hym : StrictMono y := strictMono_sign e
  have hy0 : y 0 = 0 := by simp [hy, h0]
  have hynn : ∀ x, 0 ≤ x → 0 ≤ y x := fun x hx => hy0 ▸ hym.monotone hx
  set f : ℝ → ℝ := fun u => y (u / (1 - u)) / (1 + y (u / (1 - u))) with hf
  have hx : ∀ u : I, (u : ℝ) < 1 → 0 ≤ (u : ℝ) / (1 - u) := fun u hu => div_nonneg u.2.1 (by linarith)
  have hfI : ∀ u : I, (u : ℝ) < 1 → 0 ≤ f u ∧ f u < 1 := fun u hu => by
    have h1 := hynn _ (hx u hu)
    exact ⟨div_nonneg h1 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩
  let φ : I → I := fun u =>
    if h : (u : ℝ) < 1 then ⟨f u, (hfI u h).1, (hfI u h).2.le⟩ else 1
  have hφlt : ∀ u : I, (u : ℝ) < 1 → (φ u : ℝ) = f u := fun u hu => by simp only [φ, dite_eq_left hu]
  have hφ1 : ∀ u : I, ¬ (u : ℝ) < 1 → φ u = 1 := fun u hu => by simp only [φ, dite_eq_right hu]
  have hφm : StrictMono φ := by
    intro a b hab
    have hab' : (a : ℝ) < b := hab
    have ha : (a : ℝ) < 1 := hab'.trans_le b.2.2
    show (φ a : ℝ) < φ b
    rw [hφlt a ha]
    by_cases hb : (b : ℝ) < 1
    · rw [hφlt b hb]
      have hx' : (a : ℝ) / (1 - a) < b / (1 - b) := by
        rw [div_lt_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      have h1 := hym hx'
      have h2 := hynn _ (hx a ha)
      have h3 := hynn _ (hx b hb)
      simp only [hf]
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [hφ1 b hb]
      exact (hfI a ha).2
  have hφs : Function.Surjective φ := by
    intro v
    by_cases hv : (v : ℝ) < 1
    · have hv' : (0 : ℝ) < 1 - v := by linarith
      set w : ℝ := v / (1 - v) with hw
      have hw0 : 0 ≤ w := div_nonneg v.2.1 hv'.le
      set x : ℝ := e.sign * τ.symm (e.sign * w) with hxdef
      have hyx : y x = w := by
        simp only [hy, hxdef, sign_sign, τ.apply_symm_apply]
      have hx0 : 0 ≤ x := by
        rw [← hym.le_iff_le, hy0, hyx]
        exact hw0
      have hx1 : (0 : ℝ) < 1 + x := by linarith
      let u : I := ⟨x / (1 + x), div_nonneg hx0 hx1.le, (div_le_one hx1).2 (by linarith)⟩
      have hu : (u : ℝ) < 1 := (div_lt_one hx1).2 (by linarith)
      refine ⟨u, Subtype.ext ?_⟩
      rw [hφlt u hu]
      have hux : (u : ℝ) / (1 - u) = x := by
        show x / (1 + x) / (1 - x / (1 + x)) = x
        field_simp
        ring
      simp only [hf, hux, hyx, hw]
      field_simp
      ring
    · refine ⟨1, ?_⟩
      rw [hφ1 1 (lt_irrefl _)]
      exact Subtype.ext (le_antisymm (not_lt.1 hv) v.2.2)
  rw [hp, hq]
  refine IGBlueprint.Lib.N46_2Fin.ofRaw_comp (hφm.orderIsoOfSurjective φ hφs) fun u => ?_
  show q u = p (φ u)
  by_cases hu : (u : ℝ) < 1
  · have h1 : (φ u : ℝ) < 1 := by rw [hφlt u hu]; exact (hfI u hu).2
    have h2 := hynn _ (hx u hu)
    have h3 : (φ u : ℝ) / (1 - φ u) = y ((u : ℝ) / (1 - u)) := by
      rw [hφlt u hu]
      simp only [hf]
      have : (1 : ℝ) + y ((u : ℝ) / (1 - u)) ≠ 0 := by positivity
      field_simp
      ring
    rw [hq1 u hu, hp1 _ h1, h3]
    simp only [hy, sign_sign]
    rfl
  · rw [hq2 u hu, hφ1 u hu, hp2 1 (lt_irrefl _)]

/-- Every component of an open half has a block chart. -/
theorem blockChart_of_isHalf {γ : ℝ} {h : PlaneField} {c : Contour} (hc : c.proper) {τ : ℝ ≃o ℝ} (h0 : τ 0 = 0)
    {e : Side} {r : RawChain (Dec hWin 1)} (hr : IsHalf γ h (retime c τ) 0 e r) {U : Region}
    (hU : IsComp (onSphere (win (halfImage c 0 e))) U) : ∃ f b, BlockChart (outward c 0 e) U f b := by
  have hhalf : halfImage (retime c τ) 0 e = halfImage c 0 e := by
    have h0' : τ 0 = 0 := h0
    cases e
    · show (c.η ∘ τ) '' Iic 0 = c.η '' Iic 0
      rw [image_comp, τ.image_Iic, h0']
    · show (c.η ∘ τ) '' Ici 0 = c.η '' Ici 0
      rw [image_comp, τ.image_Ici, h0']
  obtain ⟨W, hW1, hW2⟩ := hr
  obtain ⟨n, ⟨hn, hWn⟩, -⟩ := hW2 U (by rw [hhalf]; exact hU)
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  obtain ⟨-, -, f, x, y, hch, -, hs, hfin, htr, hmap⟩ := hW1 n l p hp
  rw [hWn] at hch hmap
  rw [outward_retime hc h0] at hmap
  exact ⟨f, p.2 0, ⟨x, y, hch⟩, hs, hfin, htr, hmap⟩

/-! ### The two bank intervals -/

theorem realPt_mem_closure_half (x : ℝ) : realPt x ∈ closure half := by
  have h : (x : ℂ) ∈ closure H := by
    have : closure H = {z : ℂ | 0 ≤ z.im} := Complex.closure_setOfPred_lt_im 0
    rw [this]
    show (0 : ℝ) ≤ (x : ℂ).im
    simp
  exact image_closure_subset_closure_image OnePoint.continuous_coe ⟨_, h, rfl⟩

/-- A point of a wall of a chart is in the closure of the region. -/
theorem chart_bank_mem {F : SphereMap} {U : Region} {x y : Sph} (hF : ChordChart F U x y) (r : ℝ) :
    F (realPt r) ∈ closure U := by
  obtain ⟨⟨⟨-, -, hbij, -, -⟩, hcont⟩, -, -⟩ := hF
  have := hcont.image_closure ⟨_, realPt_mem_closure_half r, rfl⟩
  rwa [hbij.image_eq] at this

/-- The bank property of a chart of `U` inside the half `K`, on the wall of side `s`. -/
def Banks (K : Set Sph) (F : SphereMap) (U : Region) (s : Side) : Prop :=
  ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → ∃ r ∈ Ioo r₁ r₂, F (realPt (s.sign * r)) ∉ closure (K \ closure U)

/-- The banks of two disjoint open regions on one wall are in disjoint time intervals. -/
theorem banks_disjoint {A : Curve} {K : Set Sph} {F F' : SphereMap} {U U' : Region} {s : Side}
    {a b a' b' : ℝ} {u u' : ℝ → ℝ} (hR : RunsAlong F s A a b u) (hR' : RunsAlong F' s A a' b' u')
    (hch' : ∃ x y, ChordChart F' U' x y) (hb : Banks K F U s) (hsub : U' ⊆ K \ closure U) :
    b ≤ a' ∨ b' ≤ a := by
  obtain ⟨-, hab, -, -, hum, hui, hF⟩ := hR
  obtain ⟨-, hab', -, -, -, hui', hF'⟩ := hR'
  by_contra hcon
  rw [not_or, not_le, not_le] at hcon
  set c := max a a' with hc
  set d := min b b' with hd
  have hcd : c < d := max_lt (lt_min hab hcon.2) (lt_min hcon.1 hab')
  have hac : a ≤ c := le_max_left _ _
  have hdb : d ≤ b := min_le_left _ _
  have h1 : c + (d - c) / 3 ∈ u '' Ioi 0 := by
    rw [hui]; exact ⟨by linarith, by linarith⟩
  have h2 : c + 2 * (d - c) / 3 ∈ u '' Ioi 0 := by
    rw [hui]; exact ⟨by linarith, by linarith⟩
  obtain ⟨x₁, hx₁, h1⟩ := h1
  obtain ⟨x₂, hx₂, h2⟩ := h2
  have h12 : x₁ < x₂ := (hum.lt_iff_lt hx₁ hx₂).1 (by rw [h1, h2]; linarith)
  obtain ⟨r, hr, hnot⟩ := hb x₁ x₂ (le_of_lt hx₁) h12
  have hr0 : r ∈ Ioi (0 : ℝ) := lt_trans (show (0 : ℝ) < x₁ from hx₁) hr.1
  have hur1 : c + (d - c) / 3 < u r := h1 ▸ hum hx₁ hr0 hr.1
  have hur2 : u r < c + 2 * (d - c) / 3 := h2 ▸ hum hr0 hx₂ hr.2
  have hmem : u r ∈ u' '' Ioi 0 := by
    rw [hui']
    exact ⟨lt_of_le_of_lt (le_max_right a a') (by linarith),
      lt_of_lt_of_le (show u r < d by linarith) (min_le_right b b')⟩
  obtain ⟨y, hy, hyu⟩ := hmem
  obtain ⟨z, w, hzw⟩ := hch'
  have heq : F (realPt (s.sign * r)) = F' (realPt (s.sign * y)) := by
    rw [hF r hr0, hF' y hy, hyu]
  refine hnot ?_
  rw [heq]
  exact closure_minimal (hsub.trans subset_closure) isClosed_closure (chart_bank_mem hzw _)

/-- The parameters of the root walk along the bank of the chart do not pass the end of the bank interval: they would
give an interval of repeated visits, which has positive length and measure zero. -/
theorem tau_le {A : Curve} {ν : Measure ℝ} (hsimp : ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0)
    (hfull : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b)) {F : SphereMap} {s : Side} {a b : ℝ} {u : ℝ → ℝ}
    (hR : RunsAlong F s A a b u) {c : ℝ} (hc : 0 < c) {τ : ℝ → ℝ} (hτm : StrictMonoOn τ (Ici 0))
    (hτ : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ A.run (τ r) = F (realPt (s.sign * (c * r)))) :
    ∀ r, 0 ≤ r → τ r ≤ b := by
  obtain ⟨ha, hab, hb1, -, hum, hui, hF⟩ := hR
  intro r hr
  by_contra hcon
  rw [not_le] at hcon
  set r₀ := max r 1 with hr₀
  have hr₀0 : 0 < r₀ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hτr₀ : b < τ r₀ := lt_of_lt_of_le hcon (hτm.monotoneOn hr hr₀0.le (le_max_left _ _))
  have hcr₀ : c * r₀ ∈ Ioi (0 : ℝ) := mul_pos hc hr₀0
  have hv₀ : u (c * r₀) ∈ Ioo a b := hui ▸ mem_image_of_mem u hcr₀
  have hsub : Ioo (u (c * r₀)) b ⊆ {a ∈ unitInterval | A.run a ∈ A.multiple} := by
    intro v hv
    have hvmem : v ∈ u '' Ioi 0 := by
      rw [hui]; exact ⟨hv₀.1.trans hv.1, hv.2⟩
    obtain ⟨x, hx, rfl⟩ := hvmem
    have hxr : c * r₀ < x := (hum.lt_iff_lt hcr₀ hx).1 hv.1
    have hr' : r₀ < x / c := by
      rw [lt_div_iff₀ hc, mul_comm]; exact hxr
    have hx0 : 0 ≤ x / c := hr₀0.le.trans hr'.le
    have hcx : c * (x / c) = x := mul_div_cancel₀ x hc.ne'
    have hτx : b < τ (x / c) := hτr₀.trans (hτm hr₀0.le hx0 hr')
    have huI : u x ∈ unitInterval := ⟨(ha.trans (hv₀.1.trans hv.1).le), (hv.2.le.trans hb1)⟩
    refine ⟨huI, ?_⟩
    have hrun : A.run (τ (x / c)) = A.run (u x) := by
      rw [(hτ _ hx0).2, hcx, hF x hx]
    have hne : τ (x / c) ≠ u x := (hv.2.trans hτx).ne'
    show 1 < A.visits (A.run (u x))
    exact Set.one_lt_encard_iff.2 ⟨u x, τ (x / c), ⟨huI, rfl⟩, ⟨(hτ _ hx0).1, hrun⟩, hne.symm⟩
  have h1 := hfull (u (c * r₀)) b (ha.trans hv₀.1.le) hv₀.2 hb1
  exact absurd (measure_mono_null hsub hsimp) h1.ne'

/-! ### The banks come in the order of the blocks -/

theorem half_mono {c : Contour} {e : Side} {s : ℝ} (hs : 0 ≤ s) :
    halfImage c (e.sign * s) e ⊆ halfImage c 0 e := by
  cases e
  · have h : Side.left.sign * s ≤ 0 := by simp [Side.sign, hs]
    exact image_mono (Iic_subset_Iic.2 h)
  · have h : (0 : ℝ) ≤ Side.right.sign * s := by simp [Side.sign, hs]
    exact image_mono (Ici_subset_Ici.2 h)

theorem cut_subset (c : Contour) (t : ℝ) (e : Side) : MoT.Sfc.cut c t ⊆ halfImage c t e := by
  cases e
  · exact inter_subset_left
  · exact inter_subset_right

theorem half_regular {c : Contour} (hF : MoT.ContourFacts c) (t : ℝ) (e : Side) :
    halfImage c t e = closure (interior (halfImage c t e)) := by
  cases e
  · exact hF.past_regular t
  · exact hF.future_regular t

theorem halves_disjoint {c : Contour} (hF : MoT.ContourFacts c) (t : ℝ) (e : Side) :
    Disjoint (interior (halfImage c t e)) (interior (halfImage c t e.opp)) := by
  cases e
  · exact hF.disjoint t
  · exact (hF.disjoint t).symm

/-- A block whose visits all come before `s` does not meet the interior of the half beyond `s`. -/
theorem block_disjoint {c : Contour} (hF : MoT.ContourFacts c) {e : Side} {V : Set ℂ} (hV : IsOpen V)
    (hVsub : V ⊆ halfImage c 0 e) {s : ℝ} (hs : 0 < s)
    (hbefore : ∀ d, 0 < d → c.η (e.sign * d) ∈ V → d < s) :
    Disjoint V (interior (halfImage c (e.sign * s) e)) := by
  have hsub : V ⊆ halfImage c (e.sign * s) e.opp := by
    intro w hw
    have hw' := hVsub hw
    cases e with
    | left =>
      obtain ⟨t, ht, rfl⟩ := hw'
      have ht' : t ≤ 0 := ht
      refine ⟨t, ?_, rfl⟩
      show Side.left.sign * s ≤ t
      rcases ht'.lt_or_eq with h | h
      · have := hbefore (-t) (by linarith) (by simpa [Side.sign] using hw)
        simp [Side.sign]; linarith
      · simp [Side.sign, h, hs.le]
    | right =>
      obtain ⟨t, ht, rfl⟩ := hw'
      have ht' : 0 ≤ t := ht
      refine ⟨t, ?_, rfl⟩
      show t ≤ Side.right.sign * s
      rcases ht'.lt_or_eq with h | h
      · have := hbefore t h (by simpa [Side.sign] using hw)
        simp [Side.sign]; linarith
      · simp [Side.sign, ← h, hs.le]
  exact (halves_disjoint hF _ e).symm.mono_left (interior_maximal hsub hV)

/-- The bank of the block entered first comes first on the wall. -/
theorem bank_le {c : Contour} (hF : MoT.ContourFacts c) {e : Side} {A : Curve} (hpole : A.times pole = {1})
    {ν : Measure ℝ} (hsimp : ν {a ∈ unitInterval | A.run a ∈ A.multiple} = 0)
    (hfull : ∀ a b, 0 ≤ a → a < b → b ≤ 1 → 0 < ν (Ioo a b))
    {V V' : Set ℂ} (hV : IsOpen V) (hV' : IsOpen V') (hVsub : V ⊆ interior (halfImage c 0 e))
    (hV'sub : V' ⊆ interior (halfImage c 0 e)) (hVV' : Disjoint V V')
    (horder : ∀ s, 0 < s → c.η (e.sign * s) ∈ V → ∀ s', 0 < s' → c.η (e.sign * s') ∈ V' → s < s')
    {F F' : SphereMap} {a b a' b' : ℝ} {u u' : ℝ → ℝ} (hR : RunsAlong F .left A a b u)
    (hR' : RunsAlong F' .left A a' b' u') (hch' : ∃ x y, ChordChart F' (pt '' V') x y)
    (hbanks : Banks (pt '' halfImage c 0 e) F (pt '' V) .left)
    {k : ℝ} (hk : 0 < k) {τ : ℝ → ℝ} (hτm : StrictMonoOn τ (Ici 0))
    (hτ : ∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ A.run (τ r) = F' (realPt (Side.left.sign * (k * r))))
    (hwalk : ∃ s, 0 < s ∧ c.η (e.sign * s) ∈ V' ∧ ∃ (B : Curve) (m : ℝ × ℝ) (X : ℝ), m ∈ B.tailPairs A ∧ 0 ≤ X ∧
      m.2 = τ X ∧ ∀ w, pt w ∈ B.trace → w ∈ MoT.Sfc.cut c (e.sign * s)) :
    b ≤ a' := by
  have hopen : IsOpen (pt '' V) := OnePoint.isOpenEmbedding_coe.isOpenMap _ hV
  have hopen' : IsOpen (pt '' V') := OnePoint.isOpenEmbedding_coe.isOpenMap _ hV'
  have hsub' : pt '' V' ⊆ pt '' halfImage c 0 e \ closure (pt '' V) := by
    intro x hx
    refine ⟨image_mono (hV'sub.trans interior_subset) hx, fun hcl => ?_⟩
    have hd : Disjoint (pt '' V') (pt '' V) := (disjoint_image_of_injective OnePoint.coe_injective hVV'.symm)
    exact (hd.closure_right hopen').le_bot ⟨hx, hcl⟩
  rcases banks_disjoint hR hR' hch' hbanks hsub' with h | h
  · exact h
  exfalso
  obtain ⟨s, hs, hsV', B, m, X, hm, hX, hmX, hcut⟩ := hwalk
  have hτX : τ X ≤ b' := tau_le hsimp hfull hR' hk hτm hτ X hX
  obtain ⟨ha, hab, hb1, -, hum, hui, hFu⟩ := hR
  obtain ⟨r, hr, hnot⟩ := hbanks 1 2 zero_le_one one_lt_two
  have hr0 : r ∈ Ioi (0 : ℝ) := lt_trans one_pos hr.1
  have hv : u r ∈ Ioo a b := hui ▸ mem_image_of_mem u hr0
  have hvI : u r ∈ unitInterval := ⟨ha.trans hv.1.le, hv.2.le.trans hb1⟩
  obtain ⟨hm1, hm2, hpart⟩ := hm
  have hx : A.run (u r) ∈ B.trace := by
    have h1 : A.run (u r) ∈ (A.part m.2 1).trace := by
      rw [trace_part A hm2.2.le]
      exact ⟨u r, ⟨by rw [hmX]; exact (hτX.trans h).trans hv.1.le, hvI.2⟩, rfl⟩
    rw [← hpart, trace_part B hm1.2.le] at h1
    obtain ⟨t, ht, hrun⟩ := h1
    exact ⟨t, ⟨hm1.1.le.trans ht.1, ht.2⟩, hrun⟩
  have hne : A.run (u r) ≠ pole := by
    intro hp
    have : u r ∈ A.times pole := ⟨hvI, hp⟩
    rw [hpole] at this
    exact (hv.2.trans_le hb1).ne this
  obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hne
  have hw' : pt w = A.run (u r) := hw
  have hwcut := hcut w (hw' ▸ hx)
  have hwhalf : w ∈ closure (interior (halfImage c (e.sign * s) e)) :=
    half_regular hF _ e ▸ cut_subset c _ e hwcut
  have hdisj : Disjoint V (interior (halfImage c (e.sign * s) e)) :=
    block_disjoint hF hV (hVsub.trans interior_subset) hs fun d hd hdV => horder d hd hdV s hs hsV'
  have hsub : pt '' interior (halfImage c (e.sign * s) e) ⊆ pt '' halfImage c 0 e \ closure (pt '' V) := by
    intro x hx'
    refine ⟨image_mono (interior_subset.trans (half_mono hs.le)) hx', fun hcl => ?_⟩
    have hd : Disjoint (pt '' interior (halfImage c (e.sign * s) e)) (pt '' V) :=
      (disjoint_image_of_injective OnePoint.coe_injective hdisj.symm)
    exact (hd.closure_right (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior)).le_bot ⟨hx', hcl⟩
  apply hnot
  rw [hFu r hr0, ← hw']
  exact closure_mono hsub (image_closure_subset_closure_image OnePoint.continuous_coe ⟨w, hwhalf, rfl⟩)

/-! ### Distinct blocks are entered at distinct times -/

theorem firstIn_lt_lastIn {A : Curve} {U : Region} (hU : IsOpen U) (hA : A.singleBlock U) :
    A.firstIn U < A.lastIn U := by
  obtain ⟨⟨t, ht⟩, hcl, -⟩ := hA
  have hsub : A.inRegion U ⊆ Icc (A.firstIn U) (A.lastIn U) := hcl ▸ subset_closure
  have h1 : A.run ⁻¹' U ∈ 𝓝 t := (hU.preimage (continuous_run' A)).mem_nhds ht.2
  obtain ⟨l, u, htlu, hsub1⟩ := mem_nhds_iff_exists_Ioo_subset.1 h1
  have hlo : max l 0 < min u 1 := by
    refine max_lt (lt_min (htlu.1.trans htlu.2) (htlu.1.trans_le ht.1.2))
      (lt_min (ht.1.1.trans_lt htlu.2) one_pos)
  obtain ⟨x, hx1, hx2⟩ := exists_between hlo
  obtain ⟨y, hy1, hy2⟩ := exists_between hx2
  have hmem : ∀ z, max l 0 < z → z < min u 1 → z ∈ A.inRegion U := fun z h1 h2 =>
    ⟨⟨(le_max_right _ _).trans h1.le, h2.le.trans (min_le_right _ _)⟩,
      hsub1 ⟨(le_max_left _ _).trans_lt h1, h2.trans_le (min_le_left _ _)⟩⟩
  have hx := hsub (hmem x hx1 hx2)
  have hy := hsub (hmem y (hx1.trans hy1) hy2)
  exact hx.1.trans_lt (hy1.trans_le hy.2)

/-! ### The theorem at time `0` -/

variable {Ω : Type} [MeasurableSpace Ω]

/-- **19.N19.3, the order, at time `0`.** -/
theorem n19_3_order_zero (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour)
    (hC : Coupled γ P h ξ)
    (hfill : MoT.Pf.S19_N19_2.Fillings γ)
    (hclock : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      MeasureTime (planeArea γ (h x)) η ∧ η.proper ∧ Function.Surjective η.η ∧ η.atMark 0 ∧ η.η 0 = 0 ∧
        ∃ τ : ℝ ≃o ℝ, (∀ t, τ t = clock (planeArea γ (h x)) (ξ x) t) ∧ τ 0 = 0 ∧ ξ x = retime η τ)
    (harea : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      planeArea γ (h x) = volume.map η.η ∧ MoT.ContourFacts η ∧
        planeArea γ (h x) {z | (η.η ⁻¹' {z}).Nontrivial} = 0 ∧ ∀ t, planeArea γ (h x) (MoT.Sfc.cut η t) = 0)
    (h171 : let η := fun x => quantumCurve γ (h x) (ξ x)
      let X := fun x => onSphere₁ γ (h x) (η x)
      let Y := fun x => onSphere₁ γ (rerootField γ (h x) (η x) 0) (reroot (η x) 0)
      AEMeasurable X P ∧ AEMeasurable Y P ∧ P.map X = P.map Y)
    (h18 : ∀ (z : ℕ → ℂ) (T : ℕ → ℝ) (n : ℕ), ∀ᵐ x ∂P, ∀ᵐ s : Fin n → ℝ,
      GoodWalks γ (h x) (quantumCurve γ (h x) (ξ x))
        (markTimes (quantumCurve γ (h x) (ξ x)) z ∪ range T ∪ range s))
    (hwalk : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (b : Curve), IsComp (onSphere (win (halfImage η 0 e))) V →
        BlockChart (outward η 0 e) V f b → ∀ i : Side,
        let d := chartSide e i
        let B₀ := walk (γ ^ 2) η 0 i
        ∃ τ : ℝ → ℝ, StrictMonoOn τ (Ici 0) ∧
          (∀ r, 0 ≤ r → τ r ∈ unitInterval ∧ B₀.run (τ r) = f (realPt (d.sign * r))) ∧
          ∀ᵐ s : ℝ, 0 < s → pt (η.η (e.sign * s)) ∈ V →
            ∀ u ∈ unitInterval, ∀ z ∈ half, b.run u = z → f z = pt (η.η (e.sign * s)) →
              let B := walk (γ ^ 2) η (e.sign * s) i
              let m := B.merger B₀
              let X := axisEnd b u d
              BddAbove (axisSet b u d) ∧ 0 < X ∧ IsLeast (B.tailPairs B₀) m ∧ m.2 = τ X ∧
                ∃ α : Curve, α.start = z ∧ α.finish = realPt (d.sign * X) ∧
                  α.trace ⊆ b.run '' Icc 0 u ∩ b.run '' Icc u 1 ∧ α.map f = B.part 0 m.1)
    (hmarks : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p : Piece) (f : SphereMap) (b : Curve),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → BlockChart (outward η 0 e) p.U f b →
        ∃ a : ℝ, 0 < a ∧ EqOn f (p.F ∘ dilation a) (closure half))
    (hbanks : ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (V : Region) (f : SphereMap) (y z : Sph), IsComp (onSphere (win (halfImage η 0 e))) V →
        ChordChart f V y z → ∀ (d : Side) (r₁ r₂ : ℝ), 0 ≤ r₁ → r₁ < r₂ →
          ∃ r ∈ Ioo r₁ r₂, (∀ w ∈ closure half, f w = f (realPt (d.sign * r)) → w = realPt (d.sign * r)) ∧
            f (realPt (d.sign * r)) ∉ closure (pt '' halfImage η 0 e \ closure V)) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ (e : Side) (p p' : Piece),
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p →
        IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) p' →
        IsComp (onSphere (win (halfImage η 0 e))) p.U → IsComp (onSphere (win (halfImage η 0 e))) p'.U →
        p.U ≠ p'.U →
        (p.a .left < p'.a .left ↔ (outward η 0 e).firstIn p.U < (outward η 0 e).firstIn p'.U) := by
  have hblocks := MoT.Pf.S19_N19_3.n19_3_blocks γ hγ P h ξ hC 0 hfill hclock harea h171
  obtain ⟨r, -, hr, -⟩ := hfill P h ξ hC
  have hgood := h18 (fun _ => 0) (fun _ => 0) 1
  filter_upwards [hclock, harea, hblocks, hr, hgood, hwalk, hmarks, hbanks] with x h1 h2 h3 h4 h5 h6 h7 h8
  intro η
  obtain ⟨-, hc, hsurj, -, -, τt, -, hτt0, hξ⟩ := h1
  obtain ⟨-, hshape, -, -⟩ := h2
  intro e p p' hp hp' hU hU' hne
  set A := outward η 0 e with hA
  set i : Side := e.select .right .left with hi
  set B₀ := walk (γ ^ 2) η 0 i with hB₀
  have hd : chartSide e i = .left := by
    rw [hi]; cases e <;> rfl
  have hwall : walk (γ ^ 2) η 0 (e.select (Side.left).opp .left) = B₀ := by
    rw [hB₀, hi]; cases e <;> rfl
  have hopen : ∀ U, IsComp (onSphere (win (halfImage η 0 e))) U → IsOpen U := fun U hU => by
    obtain ⟨y, -, rfl⟩ := MoT.Pf.S19_N19_3.isComp_iff.1 hU
    exact OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_interior.connectedComponentIn
  have hmp := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have hgoodt : ∀ᵐ t : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ t ∈ S ∧ GoodWalks γ (h x) η S := by
    filter_upwards [hmp.quasiMeasurePreserving.ae h5] with t ht
    exact ⟨_, Or.inl (Or.inr ⟨0, rfl⟩), Or.inr ⟨0, rfl⟩, ht⟩
  have hgoods : ∀ᵐ s : ℝ, ∃ S : Set ℝ, (0 : ℝ) ∈ S ∧ e.sign * s ∈ S ∧ GoodWalks γ (h x) η S := by
    cases e
    · have := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hgoodt
      filter_upwards [this] with s hs
      simpa [Side.sign] using hs
    · simpa [Side.sign] using hgoodt
  obtain ⟨-, S₀, h0S, -, hG⟩ := hgoodt.exists
  have hends := (hG.ends 0 h0S i).2.2
  have hcommon := hG.common 0 h0S i
  have hsimple := hG.simple 0 h0S i
  -- one block entered before another
  have key : ∀ q q' : Piece,
      IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) q →
      IsPiece planeRegion (fun s => walk (γ ^ 2) η 0 (e.select s.opp s)) q' →
      IsComp (onSphere (win (halfImage η 0 e))) q.U → IsComp (onSphere (win (halfImage η 0 e))) q'.U →
      q.U ≠ q'.U → A.firstIn q.U < A.firstIn q'.U → q.a .left < q'.a .left := by
    intro q q' hq hq' hV hV' hVne hlt
    have hch : ChordChart q.F q.U _ _ := (hq.2 .left).1
    have hR : RunsAlong q.F .left B₀ (q.a .left) (q.b .left) (q.u .left) := hwall ▸ (hq.2 .left).2
    have hch' : ChordChart q'.F q'.U _ _ := (hq'.2 .left).1
    have hR' : RunsAlong q'.F .left B₀ (q'.a .left) (q'.b .left) (q'.u .left) := hwall ▸ (hq'.2 .left).2
    obtain ⟨y, -, hU⟩ := MoT.Pf.S19_N19_3.isComp_iff.1 hV
    obtain ⟨y', -, hU'⟩ := MoT.Pf.S19_N19_3.isComp_iff.1 hV'
    set V := connectedComponentIn (interior (halfImage η 0 e)) y with hVdef
    set V' := connectedComponentIn (interior (halfImage η 0 e)) y' with hV'def
    have horder : ∀ s, 0 < s → η.η (e.sign * s) ∈ V → ∀ s', 0 < s' → η.η (e.sign * s') ∈ V' → s < s' := by
      intro s hs hsV s' hs' hs'V
      refine (h3 e).2.2.1 q.U q'.U hV hV' hlt s ⟨hs, ?_⟩ s' ⟨hs', ?_⟩
      · rw [zero_add, hU]; exact mem_image_of_mem _ hsV
      · rw [zero_add, hU']; exact mem_image_of_mem _ hs'V
    have hdisj : Disjoint V V' := by
      refine disjoint_left.2 fun z hz hz' => hVne ?_
      rw [hU, hU', show V = V' from (connectedComponentIn_eq hz).trans (connectedComponentIn_eq hz').symm]
    have hbanks : Banks (pt '' halfImage η 0 e) q.F q.U .left := fun r₁ r₂ h1 h2 => by
      obtain ⟨t, ht, -, hn⟩ := h8 e q.U q.F _ _ hV hch .left r₁ r₂ h1 h2
      exact ⟨t, ht, hn⟩
    -- the chart of the later block
    have h4' : IsHalf γ (h x) (retime η τt) 0 e (r e x) := by
      have := h4 e
      rwa [hξ] at this
    obtain ⟨f, b, hbc⟩ := blockChart_of_isHalf hc hτt0 h4' hV'
    obtain ⟨k, hk, heq⟩ := h7 e q' f b hq' hV' hbc
    obtain ⟨τ, hτm, hτ, hae⟩ := h6 e q'.U f b hV' hbc i
    rw [hd] at hτ hae
    have hτ' : ∀ t, 0 ≤ t → τ t ∈ unitInterval ∧ B₀.run (τ t) = q'.F (realPt (Side.left.sign * (k * t))) := by
      intro t ht
      refine ⟨(hτ t ht).1, (hτ t ht).2.trans ?_⟩
      rw [heq (realPt_mem_closure_half _)]
      show q'.F (dilation k (realPt (Side.left.sign * t))) = _
      congr 1
      show pt ((k : ℂ) * ((Side.left.sign * t : ℝ) : ℂ)) = pt ((Side.left.sign * (k * t) : ℝ) : ℂ)
      congr 1
      push_cast
      ring
    -- a time in the later block
    have hwalk' : ∃ s, 0 < s ∧ η.η (e.sign * s) ∈ V' ∧ ∃ (B : Curve) (m : ℝ × ℝ) (X : ℝ), m ∈ B.tailPairs B₀ ∧
        0 ≤ X ∧ m.2 = τ X ∧ ∀ w, pt w ∈ B.trace → w ∈ MoT.Sfc.cut η (e.sign * s) := by
      set J : Set ℝ := Ioi 0 ∩ (fun s => η.η (e.sign * s)) ⁻¹' V' with hJ
      have hJo : IsOpen J := isOpen_Ioi.inter ((isOpen_interior.connectedComponentIn).preimage
        (hc.1.comp (continuous_const.mul continuous_id)))
      have hJne : J.Nonempty := by
        have hV'o : IsOpen V' := isOpen_interior.connectedComponentIn
        have hy'V : y' ∈ V' := by
          obtain ⟨z, hz⟩ : V'.Nonempty := by
            obtain ⟨t, ht⟩ := ((h3 e).1 q'.U hV').1.1
            obtain ⟨z, hz, -⟩ := (show (outward η 0 e).run t ∈ pt '' V' from hU' ▸ ht.2)
            exact ⟨z, hz⟩
          exact mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨z, hz⟩)
        obtain ⟨z, hzV, hz0⟩ : ∃ z ∈ V', z ≠ η.η 0 := by
          have : (V' \ {η.η 0}).Nonempty := by
            have hinf : V'.Infinite := infinite_of_mem_nhds y' (hV'o.mem_nhds hy'V)
            exact (hinf.sdiff (finite_singleton _)).nonempty
          obtain ⟨z, hz⟩ := this
          exact ⟨z, hz.1, hz.2⟩
        have hzh : z ∈ halfImage η 0 e := interior_subset (connectedComponentIn_subset _ _ hzV)
        have : ∃ s, 0 < s ∧ η.η (e.sign * s) = z := by
          cases e with
          | left =>
            obtain ⟨t, ht, rfl⟩ := hzh
            have ht' : t < 0 := lt_of_le_of_ne ht fun h => hz0 (h ▸ rfl)
            exact ⟨-t, neg_pos.2 ht', by simp [Side.sign]⟩
          | right =>
            obtain ⟨t, ht, rfl⟩ := hzh
            have ht' : 0 < t := lt_of_le_of_ne ht fun h => hz0 (h ▸ rfl)
            exact ⟨t, ht', by simp [Side.sign]⟩
        obtain ⟨s, hs, rfl⟩ := this
        exact ⟨s, hs, hzV⟩
      have : (ae (volume.restrict J)).NeBot := ae_restrict_neBot.2 (hJo.measure_pos volume hJne).ne'
      obtain ⟨s, hsJ, hsw, hsg⟩ := ((ae_restrict_mem hJo.measurableSet).and
        (ae_restrict_of_ae (s := J) (hae.and hgoods))).exists
      have hsV' : pt (η.η (e.sign * s)) ∈ q'.U := by rw [hU']; exact mem_image_of_mem _ hsJ.2
      obtain ⟨⟨_, _, hcf⟩, -, -, htr, -⟩ := hbc
      have hbij := hcf.1.1.2.2.1
      obtain ⟨z, hz, hfz⟩ := hbij.surjOn hsV'
      have hzt : z ∈ b.trace := htr ▸ subset_closure hz
      obtain ⟨u, hu, hbu⟩ := (show z ∈ b.run '' unitInterval from hzt)
      obtain ⟨-, hXpos, hm, hmX, -⟩ := hsw hsJ.1 hsV' u hu z hz hbu hfz
      obtain ⟨S, -, hsS, hGs⟩ := hsg
      refine ⟨s, hsJ.1, hsJ.2, _, _, _, hm.1, hXpos.le, hmX, fun w hw => ?_⟩
      rw [hGs.frontier _ hsS]
      revert hw
      generalize i = j
      cases j
      · exact fun hw => Or.inl hw
      · exact fun hw => Or.inr hw
    have hb : q.b .left ≤ q'.a .left :=
      bank_le hshape hends hsimple hcommon.2.2.1 isOpen_interior.connectedComponentIn
        isOpen_interior.connectedComponentIn (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
        hdisj horder hR hR' ⟨_, _, hU' ▸ hch'⟩ (hU ▸ hbanks) hk hτm hτ' hwalk'
    exact hR.2.1.trans_le hb
  have hfirst : A.firstIn p.U ≠ A.firstIn p'.U := by
    intro heq
    have h1 := firstIn_lt_lastIn (hopen _ hU) ((h3 e).1 _ hU).1
    have h2 := firstIn_lt_lastIn (hopen _ hU') ((h3 e).1 _ hU').1
    have hd := (h3 e).2.1 _ _ hU hU' hne
    rw [← hA] at hd
    rw [← heq] at hd h2
    obtain ⟨y, hy1, hy2⟩ := exists_between (lt_min h1 h2)
    exact hd.le_bot (show y ∈ _ ∩ _ from
      ⟨⟨hy1, hy2.trans_le (min_le_left _ _)⟩, ⟨hy1, hy2.trans_le (min_le_right _ _)⟩⟩)
  constructor
  · intro hab
    rcases lt_or_gt_of_ne hfirst with h | h
    · exact h
    · exact absurd (key p' p hp' hp hU' hU hne.symm h) (not_lt.2 hab.le)
  · exact key p p' hp hp' hU hU' hne

end MoT.Pf.S19_N19_3o
