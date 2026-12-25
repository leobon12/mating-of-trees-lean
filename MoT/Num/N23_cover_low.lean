import MoT.Num.N23_cover_core
import MoT.Num.N23_cover_traversal
import IGBlueprint.Lib.N23_1SimpleLift
import IGBlueprint.Lib.N28_4FinContact

/-! # 23.6 (the rays), the covering for `k ≤ 8/3`

For `k ≤ 8/3` the ray of the plane is simple, so every time of it is a time of first visit. The core of the covering then
covers the piece over every interval of times, and the frontier walk is a change of clock of the passage of the ray. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT MoT.Sfc IGBlueprint.Lib IGBlueprint.Lib.N34_3 MoT.Pf.S19_N1 MoT.N23.Cover MoT.N23.CoverT

/-- A simple curve on the line which starts from the origin at time `-∞` and avoids it does not come back to its value at
the time `σ` away from the times near `σ`. -/
lemma simple_fresh {η : ℝ → ℂ} (hc : Continuous η) (h0 : Tendsto η atBot (𝓝 0)) (hi : Function.Injective η)
    (hne : ∀ t, η t ≠ 0) (σ : ℝ) : ∀ N ∈ 𝓝 σ, η σ ∉ closure (η '' (Iic σ \ N)) := by
  intro N hN hmem
  obtain ⟨l, u, hσ, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hN
  have hr : 0 < ‖η σ‖ / 2 := half_pos (norm_pos_iff.2 (hne σ))
  have hsmall : ∀ᶠ t in atBot, η t ∈ Metric.closedBall (0 : ℂ) (‖η σ‖ / 2) :=
    h0.eventually (Metric.closedBall_mem_nhds _ hr)
  obtain ⟨M, hM⟩ := eventually_atBot.1 hsmall
  set K : Set ℂ := Metric.closedBall 0 (‖η σ‖ / 2) ∪ η '' Icc M l with hK
  have hKc : IsClosed K := Metric.isClosed_closedBall.union (isCompact_Icc.image hc).isClosed
  have hsubK : η '' (Iic σ \ N) ⊆ K := by
    rintro _ ⟨t, ⟨htσ, htN⟩, rfl⟩
    have htl : t ≤ l := by
      by_contra h
      exact htN (hsub ⟨lt_of_not_ge h, lt_of_le_of_lt htσ hσ.2⟩)
    by_cases htM : t ≤ M
    · exact Or.inl (hM t htM)
    · exact Or.inr ⟨t, ⟨(lt_of_not_ge htM).le, htl⟩, rfl⟩
  rcases closure_minimal hsubK hKc hmem with h | ⟨t, ht, he⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at h
    linarith
  · exact absurd (hi he ▸ ht.2 : σ ≤ l) (not_le.2 hσ.1)

/-- **The covering of the frontier ray of the whole plane for `k ≤ 8/3`.** -/
theorem cover_low (k : ℝ) (hk : flowing k) : LowPieces k := by
  intro hk8 S hS Ω _ P h L θ _ hl
  have hcore := cover_core k hk S hS P h L 0 θ hl
  obtain ⟨hflow, -, hper⟩ := IGBlueprint.Lib.N34_4.band_parameters k hk.1 hk.2
  set p := Seed.flow k 0 0 with hpd
  have hgood : p.good := IGBlueprint.Lib.PlaneTurn.flow_good hflow
  have hpq : p.q = k := rfl
  have hq : p.q < 4 := by rw [hpq]; exact hk.2
  have hsl : RaySample (.plane p.r) p P 0 θ h L := by rw [hper]; exact hl.2.2
  have hav : avoid p.q ≤ p.ρ := by
    have hρ : p.ρ = 2 - k := IGBlueprint.Lib.N28_4Fin.rho_flow k
    rw [hρ, hpq]
    show k / 2 - 2 ≤ 2 - k
    linarith
  have hQ : ∀ᵐ e ∂p.rayLaw, e.generated ∧ Function.Injective e.η ∧ (∀ t, e.η t ≠ 0) ∧
      Tendsto e.η atTop (Bornology.cobounded ℂ) ∧ IGBlueprint.Lib.N29_1.LogProps e := by
    obtain ⟨F, hF⟩ := IGBlueprint.Lib.N24_5.exists_F hgood
    filter_upwards [hF, IGBlueprint.Lib.N29_1.ae_logProps hgood hq,
      IGBlueprint.Lib.N23_1.ae_simple_lift_of_avoid hgood hq hav] with e he hlog hs
    exact ⟨he.1, hs.2.1, hs.2.2.1, he.2.2.2.1, hlog⟩
  filter_upwards [hcore, IGBlueprint.Lib.N34_3.ae_sample hgood hsl hQ] with x hx ⟨e, ⟨hgen, hinj, hne, hlim, hlog⟩, i, hL⟩
  intro s hs
  have hw : WallRay (L x) e := ⟨hgen, hlim, hlog, i, hL⟩
  obtain ⟨-, hpos⟩ := passage_pos hw 0 k θ
  have htr := traversal_of hw k θ
  dsimp only at htr
  set a := Passage.ray ⊤ 0 (L x) k θ with ha
  obtain ⟨hI, harc, τ, hτm, hτc, hτr, hτ⟩ := htr
  have hfun : a.pos = e.η := funext fun σ => (hpos σ).trans (add_zero _)
  have hηc : Continuous e.η := by
    refine continuous_iff_continuousAt.2 fun t => ?_
    exact (hgen (t + 1)).2.2.1.continuousAt (Iic_mem_nhds (lt_add_one t))
  have h0 : Tendsto e.η atBot (𝓝 0) := (hgen 0).1
  have hfresh : ∀ σ, a.fresh σ := by
    intro σ
    refine ⟨harc σ, ⟨by rw [hI]; trivial, (le_rfl : σ ≤ σ)⟩, ?_⟩
    rw [hI, univ_inter, hfun]
    exact simple_fresh hηc h0 hinj hne σ
  obtain ⟨σ, hσ⟩ := hτr hs
  set u : ℝ := σ - 1 with hu
  set v : ℝ := σ + 1 with hv
  have hfi : a.freshInterval u v :=
    ⟨by rw [hu, hv]; linarith, by rw [hI]; exact subset_univ _, fun t _ => hfresh t⟩
  have hpc : Continuous fun y : unitInterval => pt (a.pos (u + (v - u) * (y : ℝ))) := by
    rw [hfun]
    exact OnePoint.continuous_coe.comp
      (hηc.comp (continuous_const.add (continuous_const.mul continuous_subtype_val)))
  set p₀ : RawCurve := ⟨_, hpc⟩ with hp₀
  have hpiece : a.piece u v = Curve.ofRaw p₀ := by
    have hex : ∃ q : RawCurve, ∀ y : unitInterval, q y = pt (a.pos (u + (v - u) * (y : ℝ))) := ⟨p₀, fun _ => rfl⟩
    show Curve.ofRaw (Classical.epsilon fun q : RawCurve => ∀ y : unitInterval,
      q y = pt (a.pos (u + (v - u) * (y : ℝ)))) = _
    congr 1
    exact ContinuousMap.ext fun y => Classical.epsilon_spec hex y
  have huv : v - u = 2 := by rw [hu, hv]; ring
  have hsub : Icc ((1 : ℝ) / 2 - 1 / 4) (1 / 2 + 1 / 4) ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc (by norm_num) (by norm_num)
  have hinjp : InjOn (fun y => p₀ (projIcc 0 1 zero_le_one y)) (Icc ((1 : ℝ) / 2 - 1 / 4) (1 / 2 + 1 / 4)) := by
    intro y hy z hz hyz
    have h1 : pt (a.pos (u + (v - u) * (projIcc (0 : ℝ) 1 zero_le_one y : ℝ))) =
        pt (a.pos (u + (v - u) * (projIcc (0 : ℝ) 1 zero_le_one z : ℝ))) := hyz
    rw [projIcc_of_mem _ (hsub hy), projIcc_of_mem _ (hsub hz), hfun] at h1
    have h2 := hinj (OnePoint.coe_injective h1)
    dsimp only at h2
    rw [huv] at h2
    linarith
  obtain ⟨φ, hφm, hφc, hφ0, -, hφr⟩ := raw_clock p₀ (by norm_num : (0 : ℝ) < 1 / 4) hsub hinjp
  set r : ℝ → ℝ := fun y => (y - u) / (v - u) with hr
  have hrm : MapsTo r (Icc (σ - 1 / 2) (σ + 1 / 2)) (Icc ((1 : ℝ) / 2 - 1 / 4) (1 / 2 + 1 / 4)) := by
    intro y hy
    have : r y = (y - σ + 1) / 2 := by
      show (y - u) / (v - u) = _
      rw [huv, hu]
      ring
    rw [this]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hrs : StrictMono r := fun y z hyz =>
    div_lt_div_of_pos_right (by linarith) (by rw [huv]; norm_num)
  have hrc : Continuous r := (continuous_id.sub continuous_const).div_const _
  have hrσ : r σ = 1 / 2 := by
    show (σ - u) / (v - u) = 1 / 2
    rw [huv, hu]
    ring
  set g : ℝ → ℝ := fun y => φ (r y) with hg
  have hgσ : g σ ∈ Ioo (0 : ℝ) 1 := by
    show φ (r σ) ∈ _
    rw [hrσ]
    exact hφ0
  have key : PieceAt S (planeBranch 0 (L x)) (τ σ) := by
    refine pieceAt_transfer (S := S) (B := a.piece u v) (F := id) (W := univ) (g := g) (h := τ) (x₀ := σ)
      (d := 1 / 2) isOpen_univ differentiableOn_id (injOn_id _) (fun z _ => by simp) (by norm_num)
      (hφm.comp (hrs.strictMonoOn _) hrm) (hφc.comp hrc.continuousOn hrm) (hτm.strictMonoOn _) hτc.continuousOn
      (hτ σ).1 (fun y hy => ?_) (hx u v hfi (g σ) hgσ)
    refine ⟨a.pos y, mem_univ _, ?_, (hτ y).2⟩
    rw [hpiece]
    show (Curve.ofRaw p₀).run (φ (r y)) = pt (a.pos y)
    rw [hφr]
    show pt (a.pos (u + (v - u) * (projIcc (0 : ℝ) 1 zero_le_one (r y) : ℝ))) = pt (a.pos y)
    rw [projIcc_of_mem _ (hsub (hrm hy))]
    have : u + (v - u) * r y = y := by
      show u + (v - u) * ((y - u) / (v - u)) = y
      rw [mul_div_cancel₀ _ (by rw [huv]; norm_num)]
      ring
    show pt (a.pos (u + (v - u) * r y)) = pt (a.pos y)
    rw [this]
  rwa [hσ] at key

end MoT.N23.Piece
