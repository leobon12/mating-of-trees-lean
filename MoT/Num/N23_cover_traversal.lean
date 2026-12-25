import MoT.Num.N23_cover_defs
import MoT.Pf.S19_N1e

/-! # 23.6 (the covering): the frontier walk of the whole plane runs through the passage of its ray

The lifted ray of a sample is a proper line: it is defined at all real times and is injective. So every time of the passage is a
local arc, and the branch of the plane is the exponential of this line in another time, without rest. This is
`MoT.N23.Cover.Traversal`. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.N23.CoverT

open MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N34_3 MoT.Pf.S19_N1

local notation "I01" => unitInterval

/-- Behind a sample of the plane stands a generated ray which runs to infinity. -/
lemma ae_wallRay {k : ℝ} (hk : flowing k) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField}
    {L : Ω → Ray} {θ : ℝ} (hl : ordinarySample P (.plane (period k)) k 0 θ h L) :
    ∀ᵐ x ∂P, ∃ e : PlaneRay, WallRay (L x) e := by
  obtain ⟨hflow, -, hper⟩ := IGBlueprint.Lib.N34_4.band_parameters k hk.1 hk.2
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := IGBlueprint.Lib.PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; exact hk.2
  have hsl : RaySample (.plane p.r) p P 0 θ h L := by rw [hper]; exact hl.2.2
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Tendsto e.η atTop (Bornology.cobounded ℂ) ∧
      IGBlueprint.Lib.N29_1.LogProps e := by
    obtain ⟨F, hF⟩ := IGBlueprint.Lib.N24_5.exists_F hgood
    filter_upwards [hF, IGBlueprint.Lib.N29_1.ae_logProps hgood hq] with e he hlog
    exact ⟨he.1, he.2.2.2.1, hlog⟩
  filter_upwards [IGBlueprint.Lib.N34_3.ae_sample hgood hsl hQ] with x ⟨e, hqe, i, hL⟩
  exact ⟨e, hqe.1, hqe.2.1, hqe.2.2, i, hL⟩

/-- A clock of the unit interval on the whole line. -/
def unit (σ : ℝ) : ℝ := Real.exp σ / (1 + Real.exp σ)

lemma unit_mem (σ : ℝ) : unit σ ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.exp_pos σ
  have h2 : (0 : ℝ) < 1 + Real.exp σ := by linarith
  exact ⟨div_pos h1 h2, (div_lt_one h2).2 (by linarith)⟩

lemma unit_strictMono : StrictMono unit := by
  intro s t hst
  have h := Real.exp_lt_exp.2 hst
  have hs := Real.exp_pos s
  have ht := Real.exp_pos t
  unfold unit
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

lemma continuous_unit : Continuous unit :=
  Real.continuous_exp.div (continuous_const.add Real.continuous_exp) fun σ => by
    have := Real.exp_pos σ
    positivity

lemma logit_unit (σ : ℝ) : IGBlueprint.Lib.N34_3.logit (unit σ) = σ := by
  have h1 : (0 : ℝ) < 1 + Real.exp σ := by have := Real.exp_pos σ; linarith
  unfold IGBlueprint.Lib.N34_3.logit unit
  have h2 : 1 - Real.exp σ / (1 + Real.exp σ) = 1 / (1 + Real.exp σ) := by
    field_simp
    ring
  have h3 : Real.exp σ / (1 + Real.exp σ) / (1 / (1 + Real.exp σ)) = Real.exp σ := by
    field_simp
  rw [h2, h3, Real.log_exp]

/-- The traversal of one sampled ray. -/
lemma traversal_of {L : Ray} {e : PlaneRay} (hw : WallRay L e) (k θ : ℝ) :
    let a := Passage.ray ⊤ 0 L k θ
    a.I = univ ∧ (∀ σ, a.localArc σ) ∧
      ∃ τ : ℝ → ℝ, StrictMono τ ∧ Continuous τ ∧ Ioo (0 : ℝ) 1 ⊆ range τ ∧
        ∀ σ, τ σ ∈ Ioo (0 : ℝ) 1 ∧ (planeBranch 0 L).run (τ σ) = pt (a.pos σ) := by
  intro a
  obtain ⟨i, hi⟩ := hw.turn
  have hU : around (⊤ : Window) 0 = ⊤ := if_pos rfl
  set b : Passage := Passage.logLine (around ⊤ 0) L (Seed.flow k 0 0) θ 0 with hb
  have hab : a = b.project 0 := rfl
  have hI : b.I = univ := by
    show {t | Ray.live (around ⊤ 0) L t} = univ
    rw [hU, hi]
    exact IGBlueprint.Lib.N29_1.live_set_sequence hw.log.toTipProps i
  have hpos : ∀ t, b.pos t = IGBlueprint.deck i (e.tipLog t) := by
    intro t
    show IGBlueprint.deck 0 (Ray.logPath (around ⊤ 0) L t) = _
    rw [hU, hi, IGBlueprint.Lib.N29_1.logPath_sequence hw.log.toTipProps]
    simp [IGBlueprint.deck]
  obtain ⟨hline, hexp⟩ := line_of (a := b) hw i hpos
  have harc : ∀ σ, a.localArc σ := fun σ => by
    rw [hab]
    exact IGBlueprint.Lib.N29_1.project_localArc_of_logSecants hI
      ⟨hline.cont, hline.inj, hline.bot, hline.top⟩ rfl 0 σ
  have hbr : planeBranch 0 L = planeBranch 0 e.sequence := by
    rw [hi, ← IGBlueprint.Lib.PlaneTurn.sequence_addIndex, IGBlueprint.Lib.PlaneTurn.planeBranch_addIndex]
  -- the clock of the branch
  obtain ⟨φ, hφ⟩ := run_planeBranch hline hw.gen hw.lim hexp
  have hL : ∀ x y : I01, x < y → ¬ ∀ t ∈ Icc x y, lineRaw b hline t = lineRaw b hline x :=
    fun x y hxy h => hxy.ne' (lineRaw_injective hline (h y ⟨hxy.le, le_rfl⟩))
  have hLn : (Curve.ofRaw (lineRaw b hline)).Nontrivial := by
    refine ⟨pt (-1), ?_, pt 1, ?_, pt_neg_one_ne⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
      exact ⟨0, lineFun_zero b⟩
    · rw [IGBlueprint.Lib.N15_3G1Cut.trace_ofRaw]
      exact ⟨1, lineFun_one b⟩
  obtain ⟨ψ, hψ⟩ := run_ofRaw_of_nowhereConstant hL hLn
  set χ : I01 ≃o I01 := ψ.trans φ with hχ
  set u : ℝ → I01 := fun σ => ⟨unit σ, (unit_mem σ).1.le, (unit_mem σ).2.le⟩ with hu
  set τ : ℝ → ℝ := fun σ => (χ (u σ) : ℝ) with hτ
  have hu0 : ∀ σ, (0 : I01) < u σ := fun σ => (unit_mem σ).1
  have hu1 : ∀ σ, u σ < (1 : I01) := fun σ => (unit_mem σ).2
  have h0 : χ 0 = 0 := by
    have := χ.map_bot
    exact this
  have h1 : χ 1 = 1 := by
    have := χ.map_top
    exact this
  have humono : StrictMono u := fun s t hst => unit_strictMono hst
  have huc : Continuous u := continuous_unit.subtype_mk _
  refine ⟨hI, harc, τ, fun s t hst => ?_, ?_, ?_, fun σ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · exact χ.strictMono (humono hst)
  · exact continuous_subtype_val.comp (χ.continuous.comp huc)
  · intro t ht
    set v : I01 := χ.symm ⟨t, ht.1.le, ht.2.le⟩ with hv
    have hχv : χ v = ⟨t, ht.1.le, ht.2.le⟩ := χ.apply_symm_apply _
    have hv0 : (0 : ℝ) < v := by
      have : χ 0 < χ v := by rw [h0, hχv]; exact ht.1
      exact χ.lt_iff_lt.1 this
    have hv1 : (v : ℝ) < 1 := by
      have : χ v < χ 1 := by rw [h1, hχv]; exact ht.2
      exact χ.lt_iff_lt.1 this
    obtain ⟨w, hw01, hwl⟩ : ∃ w ∈ Ioo (0 : ℝ) 1, unit (IGBlueprint.Lib.N34_3.logit v) = w ∧ w = v := by
      refine ⟨v, ⟨hv0, hv1⟩, ?_, rfl⟩
      exact logit_injOn (unit_mem _) ⟨hv0, hv1⟩ (logit_unit _)
    refine ⟨IGBlueprint.Lib.N34_3.logit v, ?_⟩
    have : u (IGBlueprint.Lib.N34_3.logit v) = v := Subtype.ext (hwl.1.trans hwl.2)
    show (χ (u _) : ℝ) = t
    rw [this, hχv]
  · have : χ 0 < χ (u σ) := χ.strictMono (hu0 σ)
    rw [h0] at this
    exact this
  · have : χ (u σ) < χ 1 := χ.strictMono (hu1 σ)
    rw [h1] at this
    exact this
  · have h2 := hφ (ψ (u σ))
    rw [packedLine_eq hline, hψ, lineRaw_apply, lineFun_mid b (unit_mem σ), expPacked_packed,
      logit_unit] at h2
    rw [hbr]
    refine h2.trans ?_
    show pt (Complex.exp (b.pos σ)) = pt (Complex.exp (b.pos σ) + 0)
    rw [add_zero]

end MoT.N23.CoverT

namespace MoT.N23.Piece

open MoT.N23.CoverT

/-- **The frontier walk of the whole plane is a change of clock of the passage of its ray.** -/
theorem cover_traversal (k : ℝ) (hk : IGBlueprint.flowing k) : MoT.N23.Cover.Traversal k := by
  intro Ω _ P h L θ _ hs
  filter_upwards [ae_wallRay hk hs] with x ⟨e, hw⟩
  have key := traversal_of hw k θ
  dsimp only at key ⊢
  obtain ⟨hI, harc, τ, hm, hc, hr, hτ⟩ := key
  rw [hI]
  refine ⟨ordConnected_univ, fun σ _ => harc σ, τ, hm.strictMonoOn _, hc.continuousOn, ?_,
    fun σ _ => hτ σ⟩
  rwa [image_univ]

end MoT.N23.Piece
