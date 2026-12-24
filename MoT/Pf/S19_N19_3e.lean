import MoT.Pf.S19_N19_3c
import MoT.Pf.S19_N19_3a

/-!
# The loop of a curve: from `Fill` at the time `0` to `Fine`, and back after re-rooting
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology Metric
open scoped unitInterval
open IGBlueprint MoT.Sfc IGBlueprint.Lib.CurveBorel

namespace MoT.Pf.S19_N19_3

/-! ### The logit -/

def lg (u : ℝ) : ℝ := Real.log (u / (1 - u))

def logistic (s : ℝ) : ℝ := Real.exp s / (1 + Real.exp s)

theorem logistic_mem (s : ℝ) : logistic s ∈ Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos s
  exact ⟨div_pos h (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

theorem lg_logistic (s : ℝ) : lg (logistic s) = s := by
  have h := Real.exp_pos s
  have h1 : (1 : ℝ) + Real.exp s ≠ 0 := by linarith
  have : logistic s / (1 - logistic s) = Real.exp s := by
    unfold logistic
    have h2 : 1 - Real.exp s / (1 + Real.exp s) = 1 / (1 + Real.exp s) := by
      field_simp
      ring
    rw [h2]
    field_simp
  rw [lg, this, Real.log_exp]

theorem lg_strictMono : StrictMonoOn lg (Ioo (0 : ℝ) 1) := by
  intro a ha b hb hab
  have h1 : 0 < 1 - a := by linarith [ha.2]
  have h2 : 0 < 1 - b := by linarith [hb.2]
  refine Real.log_lt_log (div_pos ha.1 h1) ?_
  rw [div_lt_div_iff₀ h1 h2]
  nlinarith

theorem logistic_lg {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : logistic (lg u) = u :=
  lg_strictMono.injOn (logistic_mem _) hu (by rw [lg_logistic])

theorem logistic_strictMono : StrictMono logistic := fun a b hab => by
  refine (lg_strictMono.lt_iff_lt (logistic_mem a) (logistic_mem b)).1 ?_
  rwa [lg_logistic, lg_logistic]

theorem logistic_zero : logistic 0 = 1 / 2 := by
  unfold logistic
  rw [Real.exp_zero]
  norm_num

/-! ### The loop as a raw curve -/

def loopFun (c : Contour) (u : ℝ) : Sph := if u ∈ Ioo (0 : ℝ) 1 then pt (c.η (lg u)) else pole

theorem continuousOn_loopFun {c : Contour} (hc : c.proper) : ContinuousOn (loopFun c) (Icc 0 1) := by
  have hlog : ∀ u ∈ Ioo (0 : ℝ) 1, ContinuousAt (fun v => pt (c.η (lg v))) u := by
    intro u hu
    have h1 : (1 : ℝ) - u ≠ 0 := by linarith [hu.2]
    have h2 : u / (1 - u) ≠ 0 := (div_pos hu.1 (by linarith [hu.2])).ne'
    exact (OnePoint.continuous_coe.comp hc.1).continuousAt.comp
      ((continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1).log h2)
  have h0 : loopFun c 0 = pole := if_neg (by simp)
  have h1 : loopFun c 1 = pole := if_neg (by simp)
  intro u hu
  rcases eq_or_lt_of_le hu.1 with hu0 | hu0
  · subst hu0
    have : ContinuousWithinAt (loopFun c) (Ioi 0) 0 := by
      have hev : (fun v => pt (c.η (lg v))) =ᶠ[𝓝[>] (0 : ℝ)] loopFun c := by
        filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
        exact (if_pos hv).symm
      have hdiv : Tendsto (fun v : ℝ => v / (1 - v)) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : ContinuousAt (fun v : ℝ => v / (1 - v)) 0 :=
            continuousAt_id.div (continuousAt_const.sub continuousAt_id) (by norm_num)
          have := this.tendsto
          simp only [sub_zero, div_one] at this
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with v hv
          exact div_pos hv.1 (by linarith [hv.2])
      show Tendsto (loopFun c) (𝓝[>] 0) (𝓝 (loopFun c 0))
      rw [h0]
      exact ((hc.2.1.comp (Real.tendsto_log_nhdsGT_zero.comp hdiv))).congr' hev
    exact (continuousWithinAt_Ioi_iff_Ici.1 this).mono Icc_subset_Ici_self
  rcases eq_or_lt_of_le hu.2 with hu1 | hu1
  · subst hu1
    have : ContinuousWithinAt (loopFun c) (Iio 1) 1 := by
      have hev : (fun v => pt (c.η (lg v))) =ᶠ[𝓝[<] (1 : ℝ)] loopFun c := by
        filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with v hv
        exact (if_pos hv).symm
      have hsub : Tendsto (fun v : ℝ => 1 - v) (𝓝[<] 1) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun v : ℝ => 1 - v) (𝓝 1) (𝓝 0) :=
            (show Continuous (fun v : ℝ => 1 - v) by fun_prop).tendsto' 1 0 (by norm_num)
          exact this.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with v hv
          exact sub_pos.2 (mem_Iio.1 hv)
      have hdiv : Tendsto (fun v : ℝ => v / (1 - v)) (𝓝[<] 1) atTop := by
        have h2 : Tendsto (fun v : ℝ => (1 - v)⁻¹) (𝓝[<] 1) atTop := tendsto_inv_nhdsGT_zero.comp hsub
        have h3 : Tendsto (fun v : ℝ => v) (𝓝[<] 1) (𝓝 1) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa only [div_eq_mul_inv] using h3.pos_mul_atTop one_pos h2
      show Tendsto (loopFun c) (𝓝[<] 1) (𝓝 (loopFun c 1))
      rw [h1]
      exact ((hc.2.2.comp (Real.tendsto_log_atTop.comp hdiv))).congr' hev
    exact (continuousWithinAt_Iio_iff_Iic.1 this).mono Icc_subset_Iic_self
  · have hmem : u ∈ Ioo (0 : ℝ) 1 := ⟨hu0, hu1⟩
    have hev : (fun v => pt (c.η (lg v))) =ᶠ[𝓝 u] loopFun c := by
      filter_upwards [isOpen_Ioo.mem_nhds hmem] with v hv
      exact (if_pos hv).symm
    exact ((hlog u hmem).congr hev).continuousWithinAt

def loopRaw (c : Contour) (hc : c.proper) : RawCurve :=
  ⟨fun u => loopFun c u, (continuousOn_loopFun hc).comp_continuous continuous_subtype_val fun u => u.2⟩

theorem loop_eq {c : Contour} (hc : c.proper) : loop c = Curve.ofRaw (loopRaw c hc) :=
  IGBlueprint.Lib.N17_2Chart.ofFun_eq fun _ => rfl

/-- The parameter of the time `s` on the loop. -/
def lpar (s : ℝ) : I := ⟨logistic s, Ioo_subset_Icc_self (logistic_mem s)⟩

theorem loopRaw_lpar {c : Contour} (hc : c.proper) (s : ℝ) : loopRaw c hc (lpar s) = pt (c.η s) := by
  show loopFun c (logistic s) = _
  rw [loopFun, if_pos (logistic_mem s), lg_logistic]

theorem loopRaw_eq_pt {c : Contour} (hc : c.proper) {u : I} {z : ℂ} (h : loopRaw c hc u = pt z) :
    (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ u = lpar (lg u) ∧ c.η (lg u) = z := by
  change loopFun c u = pt z at h
  unfold loopFun at h
  split_ifs at h with hu
  · exact ⟨hu, Subtype.ext (logistic_lg hu).symm, OnePoint.coe_injective h⟩
  · exact absurd h.symm (OnePoint.coe_ne_infty z)

theorem lpar_mem_side {e : Side} {s : ℝ} (hs : 0 ≤ s) : lpar (e.sign * s) ∈ sideSet e (lpar 0) := by
  cases e
  · exact logistic_strictMono.monotone (show Side.sign .left * s ≤ 0 by simp [Side.sign, hs])
  · exact logistic_strictMono.monotone (show (0 : ℝ) ≤ Side.sign .right * s by simp [Side.sign, hs])

theorem sign_lg_nonneg {e : Side} {u : I} (hu : (u : ℝ) ∈ Ioo (0 : ℝ) 1) (h : u ∈ sideSet e (lpar 0)) :
    0 ≤ e.sign * lg u := by
  have hu' : (u : ℝ) = logistic (lg u) := (logistic_lg hu).symm
  cases e
  · have h1 : logistic (lg u) ≤ logistic 0 := hu' ▸ h
    rw [logistic_strictMono.le_iff_le] at h1
    simp only [Side.sign]
    norm_num
    exact h1
  · have h1 : logistic 0 ≤ logistic (lg u) := hu' ▸ h
    rw [logistic_strictMono.le_iff_le] at h1
    simpa [Side.sign] using h1

/-- The side of the loop before or after the time `0` covers the half. -/
theorem cover_loopRaw {c : Contour} (hc : c.proper) (h0 : firstZero (loopRaw c hc) = lpar 0) (e : Side) :
    cover (loopRaw c hc) e = halfImage c 0 e := by
  unfold cover
  rw [h0]
  ext w
  constructor
  · rintro ⟨u, hu, huw⟩
    obtain ⟨hu1, -, hw⟩ := loopRaw_eq_pt hc huw
    have := mem_half (c := c) (t := 0) (e := e) (sign_lg_nonneg hu1 hu)
    rwa [zero_add, sign_mul_sign, hw] at this
  · intro hw
    have : ∃ s, 0 ≤ s ∧ c.η (e.sign * s) = w := by
      cases e
      · obtain ⟨r, hr, rfl⟩ := hw
        refine ⟨-r, neg_nonneg.2 hr, ?_⟩
        simp [Side.sign]
      · obtain ⟨r, hr, rfl⟩ := hw
        refine ⟨r, hr, ?_⟩
        simp [Side.sign]
    obtain ⟨s, hs, rfl⟩ := this
    exact ⟨lpar (e.sign * s), lpar_mem_side hs, loopRaw_lpar hc _⟩

theorem firstZero_of_zeros {p : RawCurve} {a : I} (h : {u : I | p u = pt 0} = {a}) : firstZero p = a := by
  unfold firstZero
  rw [h, sInf_singleton]

/-- At the time `0`: `Fill` on both sides gives `Fine` of the loop. -/
theorem fine_of_fill {c : Contour} (hc : c.proper) (hF : MoT.ContourFacts c) (h0 : c.η 0 = 0) (hm : c.atMark 0)
    (hfill : ∀ e, Fill c 0 e) : Fine (loopRaw c hc) := by
  have hpre : c.η ⁻¹' {0} = {0} := by
    have h1 : (0 : ℝ) ∈ c.η ⁻¹' {0} := h0
    have h2 : c.η ⁻¹' {0} = {c.through 0} := hm
    rw [h2] at h1 ⊢
    rw [mem_singleton_iff.1 h1]
  have hz : {u : I | loopRaw c hc u = pt 0} = {lpar 0} := by
    refine Subset.antisymm (fun u hu => ?_) ?_
    · obtain ⟨-, h1, h2⟩ := loopRaw_eq_pt hc hu
      have : lg u ∈ c.η ⁻¹' {0} := h2
      rw [hpre, mem_singleton_iff] at this
      rw [mem_singleton_iff, h1, this]
    · rintro _ rfl
      show loopRaw c hc (lpar 0) = pt 0
      rw [loopRaw_lpar, h0]
  have hfz : firstZero (loopRaw c hc) = lpar 0 := firstZero_of_zeros hz
  refine ⟨?_, by unfold OneVisit; rw [hz]; exact ordConnected_singleton⟩
  intro e a ha b hb s hsab x y hx hy hxy w hw
  rw [cover_loopRaw hc hfz] at hxy ⊢
  rw [hfz] at ha hb
  have hxi : x ∈ interior (halfImage c 0 e) := connectedComponentIn_nonempty_iff.1 ⟨y, hxy⟩
  have h00 : (0 : ℂ) ∉ interior (halfImage c 0 e) := fun h => by
    refine not_opp hF h ?_
    have := mem_half (c := c) (t := 0) (e := e.opp) (le_refl (0 : ℝ))
    rwa [mul_zero, add_zero, h0] at this
  have hpos : ∀ u ∈ sideSet e (lpar 0), ∀ z ∈ interior (halfImage c 0 e), loopRaw c hc u = pt z →
      (u : ℝ) ∈ Ioo (0 : ℝ) 1 ∧ 0 < e.sign * lg u ∧ c.η (e.sign * (e.sign * lg u)) = z := by
    intro u hu z hz' huz
    obtain ⟨hu1, -, h2⟩ := loopRaw_eq_pt hc huz
    refine ⟨hu1, (sign_lg_nonneg hu1 hu).lt_of_ne fun h => ?_, by rw [sign_mul_sign, h2]⟩
    have : lg u = 0 := (mul_eq_zero.1 h.symm).resolve_left (sign_ne e)
    rw [this, h0] at h2
    exact h00 (h2 ▸ hz')
  have hyi : y ∈ interior (halfImage c 0 e) := connectedComponentIn_subset _ _ hxy
  obtain ⟨ha1, hpa, haz⟩ := hpos a ha x hxi hx
  obtain ⟨hb1, hpb, hbz⟩ := hpos b hb y hyi hy
  obtain ⟨hs1, -, hsz⟩ := loopRaw_eq_pt hc hw
  -- the time of `s` lies between those of `a` and `b`
  have hbetween : lg s ∈ uIcc (lg a) (lg b) := by
    have hsab' : (s : ℝ) ∈ uIcc (a : ℝ) b := by
      rcases mem_uIcc.1 hsab with h | h
      · exact mem_uIcc.2 (Or.inl ⟨h.1, h.2⟩)
      · exact mem_uIcc.2 (Or.inr ⟨h.1, h.2⟩)
    have hmono : MonotoneOn lg (uIcc (a : ℝ) b) :=
      lg_strictMono.monotoneOn.mono (ordConnected_Ioo.uIcc_subset ha1 hb1)
    exact hmono.image_uIcc_subset (mem_image_of_mem lg hsab')
  have hside : e.sign * lg s ∈ uIcc (e.sign * lg a) (e.sign * lg b) := by
    rcases mem_uIcc.1 hbetween with h | h <;> cases e <;>
      simp only [Side.sign, mem_uIcc, neg_one_mul, one_mul, neg_le_neg_iff] <;> tauto
  have hmin : 0 < min (e.sign * lg a) (e.sign * lg b) := lt_min hpa hpb
  have hboth : ∀ r, r = e.sign * lg a ∨ r = e.sign * lg b →
      c.η (0 + e.sign * r) ∈ connectedComponentIn (interior (halfImage c 0 e)) x := by
    rintro r (rfl | rfl)
    · rw [zero_add, haz]
      exact mem_connectedComponentIn hxi
    · rw [zero_add, hbz]
      exact hxy
  have := hfill e _ (e.sign * lg s) _ hmin hside.1 hside.2 x (hboth _ (min_choice _ _))
    (hboth _ (max_choice _ _))
  rwa [zero_add, sign_mul_sign, hsz] at this

/-- `Fine` of the loop of a curve with one visit of `0` at the time `0` gives `Fill` there. -/
theorem fill_of_fine {c : Contour} (hc : c.proper) (hz : {u : I | loopRaw c hc u = pt 0} = {lpar 0})
    (hfine : Fine (loopRaw c hc)) (e : Side) : Fill c 0 e := by
  intro s₁ s s₂ h1 h12 h23 x hx1 hx2
  have hfz : firstZero (loopRaw c hc) = lpar 0 := firstZero_of_zeros hz
  have hxi : x ∈ interior (halfImage c 0 e) := connectedComponentIn_nonempty_iff.1 ⟨_, hx1⟩
  have hcc := connectedComponentIn_eq hx1
  rw [zero_add] at hx1 hx2 hcc ⊢
  have hbetween : lpar (e.sign * s) ∈ uIcc (lpar (e.sign * s₁)) (lpar (e.sign * s₂)) := by
    have hm := logistic_strictMono.monotone
    cases e
    · refine mem_uIcc.2 (Or.inr ⟨?_, ?_⟩)
      · exact hm (show Side.sign .left * s₂ ≤ Side.sign .left * s by simp [Side.sign, h23])
      · exact hm (show Side.sign .left * s ≤ Side.sign .left * s₁ by simp [Side.sign, h12])
    · refine mem_uIcc.2 (Or.inl ⟨?_, ?_⟩)
      · exact hm (show Side.sign .right * s₁ ≤ Side.sign .right * s by simp [Side.sign, h12])
      · exact hm (show Side.sign .right * s ≤ Side.sign .right * s₂ by simp [Side.sign, h23])
  have := hfine.1 e (lpar (e.sign * s₁)) (hfz ▸ lpar_mem_side h1.le) (lpar (e.sign * s₂))
    (hfz ▸ lpar_mem_side (h1.le.trans (h12.trans h23))) (lpar (e.sign * s)) hbetween
    (c.η (e.sign * s₁)) (c.η (e.sign * s₂)) (loopRaw_lpar hc _) (loopRaw_lpar hc _)
    (by rw [cover_loopRaw hc hfz, ← hcc]; exact hx2) (c.η (e.sign * s)) (loopRaw_lpar hc _)
  rw [cover_loopRaw hc hfz, ← hcc] at this
  exact this

end MoT.Pf.S19_N19_3
