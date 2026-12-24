import MoT.S04B2
import MoT.S03F3
import MoT.S05M6
import MoT.SrfGroup

/-!
# B2 with the lateral field: `eq:excursion` for the radial path and the lateral field together

The lateral field is stationary (`S03F3`) and independent of the radial path, so it may be read from the first hit of `r` too. The result is word
for word the statement `Anc.anc_4_text_excursion`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.S04B2

open MoT.Anc

theorem conf_scale {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) (T : ℝ) : Conf (mulChart (Real.exp T : ℝ)) U U := by
  cases hv
  · exact conf_mul_half (Real.exp_pos T)
  · exact conf_mul_plane (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')

/-- The lateral fields are stationary. -/
theorem lat_stationary {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) (T : ℝ) :
    (gaussField U G).map (S03F1.comp U (mulChart (Real.exp T : ℝ))) = gaussField U G := by
  cases hv
  · exact (S03F3.symm_half.1 _ (Real.exp_pos T)).2
  · exact (S03F3.symm_plane.1 _ (Complex.ofReal_ne_zero.2 (Real.exp_pos T).ne')).2

theorem lat_pos {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) : 0 < v := by cases hv <;> norm_num

theorem comp_eq_chg {U V : Window} (f : ℂ → ℂ) (h : Fld U) : S03F1.comp V f h = chg 0 V f h := by
  have : corr 0 f = fun _ => 0 := by funext z; simp [corr, Q, QuantumZipper.Qc]
  rw [chg, this, S03F1.comp]

/-- The field read from a random place is measurable. -/
theorem measurable_read {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {Ω : Type} [MeasurableSpace Ω] {T : Ω → ℝ} (hT : Measurable T) :
    Measurable fun p : Ω × Fld U => S03F1.comp U (mulChart (Real.exp (T p.1) : ℝ)) p.2 := by
  let F : Ω → ℂ → ℂ := fun ω => mulChart (Real.exp (T ω) : ℝ)
  have hz : ∀ z ∈ points U, Measurable fun ω => F ω z := by
    intro z _
    have h1 : Measurable fun ω => ((Real.exp (T ω) : ℝ) : ℂ) := Complex.measurable_ofReal.comp hT.exp
    exact h1.mul_const z
  have h : Measurable fun q : Fld U × Ω => chg 0 U (F q.2) q.1 := S05M6.measurable_chg_family 0 (fun ω => conf_scale hv (T ω)) hz
  have e : (fun p : Ω × Fld U => S03F1.comp U (mulChart (Real.exp (T p.1) : ℝ)) p.2) =
      (fun q : Fld U × Ω => chg 0 U (F q.2) q.1) ∘ Prod.swap := funext fun p => comp_eq_chg (F p.1) p.2
  rw [e]
  exact h.comp measurable_swap

/-- The place of the first hit, as a measurable function. -/
def pl (v c r : ℝ) (q : TwoSided × ℝ) : ℝ := -(Lev.lastVisit (cp v c q.1.2.1) (q.2 - r) : ℝ)

theorem measurable_pl (v c r : ℝ) : Measurable (pl v c r) := by
  have h : Measurable fun q : TwoSided × ℝ => (q.2 - r, cp v c q.1.2.1) :=
    (measurable_snd.sub_const r).prodMk ((measurable_cp v c).comp measurable_fst.snd.fst)
  exact ((measurable_splitP2.comp h).fst.fst.coe_nnreal_real).neg

/-- Put the field last. -/
theorem mp_rearr {A B C : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] (a : Measure A) (b : Measure B) (c : Measure C)
    [SFinite a] [SFinite b] [SFinite c] :
    MeasurePreserving (fun q : (A × B) × C => ((q.1.1, q.2), q.1.2)) ((a.prod b).prod c) ((a.prod c).prod b) := by
  have h1 := measurePreserving_prodAssoc a b c
  have h2 : MeasurePreserving (Prod.map id Prod.swap) (a.prod (b.prod c)) (a.prod (c.prod b)) :=
    (MeasurePreserving.id a).prod Measure.measurePreserving_swap
  exact ((measurePreserving_prodAssoc a c b).symm _).comp (h2.comp h1)

/-- **`eq:excursion`, first-hit description, for the radial path and the lateral field together** (statement of `Anc.anc_4_text_excursion`): the
mass of `{H ≥ r}` is `exp (-2cr/v)`, and seen from the first hit of `r` the path is `r - R^{v,c}` before, and Brownian motion from `r` with drift
`-c` after, independent of each other and of the lateral field. -/
theorem excursion {U : Window} {G : ℂ → ℂ → ℝ} {v : ℝ} (hv : Lat U G v) {c : ℝ} (hc : 0 < c) (r : ℝ) :
    maxInt v c (Ici r) = ENNReal.ofReal (Real.exp (-(2 * c * r / v))) ∧
    HasLawOn (((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2})
      (fun q => seenFrom (fun x => q.2 + hat v c q.1.1 x) q.1.2 (firstTime (fun x => q.2 + hat v c q.1.1 x) r) 0)
      (ENNReal.ofReal (Real.exp (-(2 * c * r / v))) • (fieldSample U G).map fun p => (toR (firstDown v c r p.1), p.2)) := by
  have hv0 := lat_pos hv
  refine ⟨mass_ge hv0 hc r, ?_⟩
  set k := ENNReal.ofReal (Real.exp (-(2 * c * r / v)))
  set S := (excM v c).restrict {q | r ≤ q.2} with hS
  have hset : {q : (TwoSided × Fld U) × ℝ | r ≤ q.2} = univ ×ˢ Ici r := by ext q; simp
  have hsrc : ((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2} =
      (twoSided.prod (gaussField U G)).prod ((maxInt v c).restrict (Ici r)) := by
    rw [hset, ← Measure.prod_restrict, Measure.restrict_univ, fieldSample]
  have hre : MeasurePreserving (fun q : (TwoSided × Fld U) × ℝ => ((q.1.1, q.2), q.1.2))
      (((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2}) (S.prod (gaussField U G)) := by
    rw [hsrc, hS, excM_restrict]; exact mp_rearr _ _ _
  have hch : MeasurePreserving (ch v c r) S (k • twoSided.map fun b => toR (firstDown v c r b)) := ⟨measurable_ch v c r, map_ch hv0 hc r⟩
  have : SFinite S := by rw [hS, excM_restrict]; infer_instance
  have hsk := hch.skew_product (μc := gaussField U G) (μd := gaussField U G)
    (g := fun q Y => S03F1.comp U (mulChart (Real.exp (pl v c r q) : ℝ)) Y) (measurable_read hv (measurable_pl v c r))
    (ae_of_all _ fun q => lat_stationary hv _)
  have hm := hsk.comp hre
  have hae : (fun q : (TwoSided × Fld U) × ℝ => seenFrom (fun x => q.2 + hat v c q.1.1 x) q.1.2 (firstTime (fun x => q.2 + hat v c q.1.1 x) r) 0)
      =ᵐ[((fieldSample U G).prod (maxInt v c)).restrict {q | r ≤ q.2}]
      fun q => (ch v c r (q.1.1, q.2), S03F1.comp U (mulChart (Real.exp (pl v c r (q.1.1, q.2)) : ℝ)) q.1.2) := by
    filter_upwards [hre.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst.ae (ae_first_hit hv0 hc r))] with q ⟨_, _, h3, h4⟩
    refine Prod.ext ?_ ?_
    · rw [← h3]
      show toR (fun x => _ - 0) = _
      simp only [sub_zero]
      rfl
    · show S03F1.comp U (mulChart (Real.exp (firstTime (exc v c (q.1.1, q.2)) r) : ℝ)) q.1.2 = _
      rw [h4]; rfl
  refine ⟨⟨_, hm.measurable, hae⟩, ?_⟩
  rw [Measure.map_congr hae]
  refine hm.map_eq.trans ?_
  have hR : (twoSided.map fun b => toR (firstDown v c r b)) = twoSided.map fun b => two r (fd v c b) := by
    refine Measure.map_congr ?_
    filter_upwards [ae_twoSided hv0 hc] with b hb using toR_firstDown r hb.1 hb.2.2.1
  have hR2 : ((fieldSample U G).map fun p => (toR (firstDown v c r p.1), p.2)) = (fieldSample U G).map fun p => (two r (fd v c p.1), p.2) := by
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_twoSided hv0 hc)] with p hp
    rw [toR_firstDown r hp.1 hp.2.2.1]
  have hmt : Measurable fun b => two r (fd v c b) := (continuous_two r).measurable.comp (mp_fd v c).measurable
  have h := Measure.map_prod_map twoSided (gaussField U G) hmt measurable_id
  rw [Measure.map_id] at h
  rw [Measure.prod_smul_left, hR, hR2, h]
  rfl

end MoT.S04B2
