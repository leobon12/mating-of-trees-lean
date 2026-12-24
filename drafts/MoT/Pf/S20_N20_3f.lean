import MoT.Pf.S20_N20_3a
import MoT.Pf.S20_N20_3b
import MoT.Pf.S20_N20_3d

/-!
# Node 20.N20.3, one curve and almost every field

The curve `c` is fixed and the field runs through the cone field. If the facts of `Sample` hold almost surely, then

* at every mark the continuous pair is the net length up to the merger with the walk at `0`;
* at the landing time of the merger of the walks at two marks it is the value at the first mark minus the length up to
  the merger.

Both defects are nonnegative, are bounded by a measurable finite function and are multiplied by `e^{γ/2}` when the field
is raised by `1` near a point away from `0`, so they vanish.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real

namespace MoT.Pf.S20_N20_3

open MoT MoT.Sfc MoT.Pf.S19_N5a MoT.Pf.S20_N20_3a MoT.Pf.S20_N20_3b

variable {γ : ℝ} {c : Contour} {z : ℕ → ℂ} {H : PlaneField} {i : Side}

/-- A walk passes through the point of a time of single visit only if it starts there. -/
theorem walk_point (S : Sample γ c z H) (hc : c.atArea) {T : Set ℝ} (G : GoodWalks γ H (quantumCurve γ H c) T)
    {r u q : ℝ} (hr : Θ γ c H r ∈ T) (hu : Θ γ c H u ∈ T) (hq : q ∈ Ico (0 : ℝ) 1)
    (h : (W γ c i r).run q = pt (c.η u)) : u = r := by
  have hmem : c.η u ∈ (walk (γ ^ 2) (quantumCurve γ H c) (Θ γ c H r) i).finiteTrace := by
    rw [walk_eta S hc]
    exact ⟨q, ⟨hq.1, hq.2.le⟩, h⟩
  have hcut : c.η u ∈ MoT.Sfc.cut (quantumCurve γ H c) (Θ γ c H r) := by
    rw [G.frontier _ hr]
    cases i
    · exact Or.inl hmem
    · exact Or.inr hmem
  have hsingle := G.single _ hu
  have key : ∀ x, (quantumCurve γ H c).η x = c.η u → x = Θ γ c H u := fun x hx => by
    have : x ∈ (quantumCurve γ H c).η ⁻¹' {(quantumCurve γ H c).η (Θ γ c H u)} := by
      rw [mem_preimage, mem_singleton_iff, eta_at S hc]
      exact hx
    rwa [hsingle] at this
  obtain ⟨⟨x, hx, ex⟩, ⟨y, hy, ey⟩⟩ := hcut
  rw [key x ex] at hx
  rw [key y ey] at hy
  exact (theta_mono S hc).1.injective (le_antisymm hx hy)

/-- The facts used of one field: `Sample` and the identity at every mark. -/
def Full (γ : ℝ) (c : Contour) (z : ℕ → ℂ) (i : Side) (H : PlaneField) : Prop :=
  Sample γ c z H ∧ ∀ k, defect γ c z i H k = 0

/-- At a mark the continuous pair is the net length, split at another mark. -/
theorem mark_split (F : Full γ c z i H) (hc : c.atArea) (k l : ℕ) :
    coord i (Z γ c H (Θ γ c H (vt c z k))) =
      coord i (Z γ c H (Θ γ c H (vt c z l))) + netLen γ H (W γ c i (vt c z k)) (W γ c i (vt c z l)) := by
  obtain ⟨S, h0⟩ := F
  obtain ⟨u, G⟩ := good0 S
  have hz : ∀ j, coord i (Z γ c H (Θ γ c H (vt c z j))) = netLen γ H (W γ c i (vt c z j)) (W γ c i 0) := fun j =>
    sub_eq_zero.1 (h0 j)
  have h1 := split S hc G (zero_mem S hc _) (mark_mem S hc k _) (mark_mem S hc l _) i
  have h2 : increment γ H (quantumCurve γ H c) i 0 (Θ γ c H (vt c z k)) =
      netLen γ H (W γ c i (vt c z k)) (W γ c i 0) := by
    have e0 : (0 : ℝ) = Θ γ c H 0 := (theta_mono S hc).2.2.symm
    conv_lhs => rw [e0]
    unfold increment
    rw [walk_eta S hc, walk_eta S hc]
  rw [hz k, hz l, ← h2, h1]

variable (hγ : γ ∈ Ioo 0 2) (hc : c.atArea) (hz0 : c.through 0 = 0)
  (hS : ∀ᵐ H ∂coneField γ (4 - γ ^ 2), Sample γ c z H)
include hγ hc hS

omit hc in
/-- `Sample` holds for the raised field too. -/
theorem sample_shift {f : ℂ → ℝ} (hf : Lateral f) :
    ∀ᵐ H ∂coneField γ (4 - γ ^ 2), Sample γ c z (H + regular ⊤ f) := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  exact ae_of_ae_map (IGBlueprint.Lib.N25_2.measurable_add_fld _).aemeasurable ((cone_shift_ac hγ hW hf).ae_le hS)

omit hγ hc in
/-- Some field satisfies `Sample`. -/
theorem sample_exists : ∃ H, Sample γ c z H := by
  exact hS.exists

include hz0

/-- **At every mark the continuous pair is the net length.** -/
theorem mark_identity (hA : ∀ᵐ H ∂coneField γ (4 - γ ^ 2), AreaReadings γ (restrictField deletedPlane H))
    (hZ0 : ∀ᵐ H ∂coneField γ (4 - γ ^ 2), Z γ c H 0 = 0) (k : ℕ)
    (hZm : AEMeasurable (fun H => coord i (Z γ c H (Θ γ c H (vt c z k)))) (coneField γ (4 - γ ^ 2)))
    (hlm : ∀ d ∈ Ico (0 : ℝ) 1, AEMeasurable (fun H => ln γ c i H 0 d) (coneField γ (4 - γ ^ 2))) :
    ∀ᵐ H ∂coneField γ (4 - γ ^ 2), defect γ c z i H k = 0 := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  rcases eq_or_ne (z k) 0 with hzk | hzk
  · have hv : vt c z k = 0 := by
      show c.through (z k) = 0
      rw [hzk, hz0]
    filter_upwards [hS, hZ0] with H S h0
    unfold defect netLen
    rw [hv, (theta_mono S hc).2.2, h0, ite_eq_left rfl]
    cases i <;> simp [coord, Side.select]
  have hv : vt c z k ≠ 0 := fun h => hzk <| by
    have h1 := eta_through hc (z k)
    have h2 := eta_through hc 0
    rw [show c.through (z k) = 0 from h] at h1
    rw [hz0] at h2
    rw [← h1, h2]
  obtain ⟨H0, S0⟩ := sample_exists hS
  have hd : mp γ c i 0 (vt c z k) ∈ Ico (0 : ℝ) 1 := by
    obtain ⟨u, G⟩ := good0 S0
    have h := (merger_c S0 hc G (zero_mem S0 hc _) (mark_mem S0 hc k _) hv.symm i).1
    exact ⟨h.1.le, h.2⟩
  obtain ⟨f0, hf0, hfy0, -⟩ := exists_lateral_bumps hzk
  have hnn : ∀ᵐ H ∂coneField γ (4 - γ ^ 2), 0 ≤ defect γ c z i H k := by
    filter_upwards [hS, sample_shift hγ hS (hf0 0), hA] with H S S' hAH
    exact (defect_scale S S' hc hAH (hf0 0).smooth (hf0 0).compact i (hfy0 0)).1
  have h0 := eq_zero_of_scaling hγ hW hzk (fun H => ENNReal.ofReal (defect γ c z i H k))
    (fun H => ENNReal.ofReal (|coord i (Z γ c H (Θ γ c H (vt c z k)))| + ln γ c i H 0 (mp γ c i 0 (vt c z k))))
    (hZm.norm.add (hlm _ hd)).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (by
      filter_upwards [hS] with H S
      exact ENNReal.ofReal_le_ofReal (defect_le S hc i hv))
    (fun f hf hfy => by
      filter_upwards [hS, sample_shift hγ hS hf, hA] with H S S' hAH
      rw [(defect_scale S S' hc hAH hf.smooth hf.compact i hfy).2, ENNReal.ofReal_mul (Real.exp_pos _).le])
  filter_upwards [h0, hnn] with H h1 h2
  exact le_antisymm (ENNReal.ofReal_eq_zero.1 h1) h2

/-- **At the landing time of the merger of the walks at two marks the value drops by the length up to the merger.** -/
theorem no_jump (hfull : ∀ᵐ H ∂coneField γ (4 - γ ^ 2), ∀ k, defect γ c z i H k = 0) {n m : ℕ} {τ0 : ℝ} {a b : ℕ → ℕ}
    (hv : vt c z n < vt c z m) (hτ : τ0 ∈ Icc (vt c z n) (vt c z m))
    (hp : pt (c.η τ0) = (W γ c i (vt c z n)).run (mp γ c i (vt c z n) (vt c z m)))
    (hab : ∀ q, vt c z (a q) ∈ Icc (vt c z n) τ0 ∧ vt c z (b q) ∈ Icc τ0 (vt c z m))
    (hta : Tendsto (fun q => vt c z (a q)) atTop (𝓝 τ0)) (htb : Tendsto (fun q => vt c z (b q)) atTop (𝓝 τ0))
    (hside : ∀ q, vt c z (a q) = vt c z n ∨
      mp γ c i (vt c z n) (vt c z (a q)) < mp γ c i (vt c z n) (vt c z m))
    (hjoin : ∀ q, mp γ c i (vt c z n) (vt c z (b q)) = mp γ c i (vt c z n) (vt c z m))
    (hZτ : AEMeasurable (fun H => coord i (Z γ c H (Θ γ c H τ0))) (coneField γ (4 - γ ^ 2)))
    (hlm : ∀ d ∈ Ico (0 : ℝ) 1, AEMeasurable (fun H => ln γ c i H 0 d) (coneField γ (4 - γ ^ 2))) :
    ∀ᵐ H ∂coneField γ (4 - γ ^ 2), coord i (Z γ c H (Θ γ c H τ0)) =
      coord i (Z γ c H (Θ γ c H (vt c z n))) - ln γ c i H (vt c z n) (mp γ c i (vt c z n) (vt c z m)) := by
  have hW : (0 : ℝ) < 4 - γ ^ 2 := by nlinarith [hγ.1, hγ.2]
  set s := vt c z n with hs
  set t := vt c z m with ht
  set M := mp γ c i s t with hM
  have hFull : ∀ᵐ H ∂coneField γ (4 - γ ^ 2), Full γ c z i H := by
    filter_upwards [hS, hfull] with H a b using ⟨a, b⟩
  have hshift : ∀ f, Lateral f → ∀ᵐ H ∂coneField γ (4 - γ ^ 2), Full γ c z i (H + regular ⊤ f) := fun f hf =>
    ae_of_ae_map (IGBlueprint.Lib.N25_2.measurable_add_fld _).aemeasurable ((cone_shift_ac hγ hW hf).ae_le hFull)
  -- facts of the walks, read at one good field
  obtain ⟨H0, F0⟩ := hFull.exists
  have S0 : Sample γ c z H0 := F0.1
  obtain ⟨u0, G0⟩ := good0 S0
  have hmk := fun k => mark_mem (z := z) S0 hc k {u0}
  have h00 := zero_mem (z := z) S0 hc {u0}
  have hst : s ≠ t := hv.ne
  have hMm := merger_c S0 hc G0 (hmk n) (hmk m) hst i
  have hM1 : M < 1 := hMm.1.2
  have hτs : τ0 ≠ s := by
    intro h
    have e : (W γ c i t).run (mp γ c i t s) = pt (c.η s) := by
      have e1 : (W γ c i s).run M = (W γ c i t).run (mp γ c i t s) := by
        have h1 := congrArg Curve.start hMm.2.2
        rwa [IGBlueprint.Lib.N31_6.start_part, IGBlueprint.Lib.N31_6.start_part] at h1
      rw [← e1, ← hp, h]
    exact hst (walk_point (z := z) S0 hc G0 (hmk m) (hmk n) ⟨hMm.2.1.1.le, hMm.2.1.2⟩ e)
  have hsτ : s < τ0 := lt_of_le_of_ne hτ.1 hτs.symm
  have hy : c.η τ0 ≠ 0 := by
    intro h
    have hs0 : Θ γ c H0 τ0 = 0 := by
      have h1 := G0.single _ h00
      have : Θ γ c H0 τ0 ∈ (quantumCurve γ H0 c).η ⁻¹' {(quantumCurve γ H0 c).η (Θ γ c H0 0)} := by
        rw [mem_preimage, mem_singleton_iff, eta_at S0 hc, eta_at S0 hc, h]
        have h2 := eta_through hc 0
        rw [hz0] at h2
        exact h2.symm
      rw [h1] at this
      rw [mem_singleton_iff.1 this, (theta_mono S0 hc).2.2]
    have hτ00 : τ0 = 0 :=
      (theta_mono S0 hc).1.injective (hs0.trans (theta_mono S0 hc).2.2.symm)
    have e : (W γ c i s).run M = pt (c.η 0) := by rw [← hp, hτ00]
    exact hτs (hτ00.trans (walk_point (z := z) S0 hc G0 (hmk n) h00 ⟨hMm.1.1.le, hM1⟩ e))
  have hsw : ∀ q, s < vt c z (b q) := fun q => hsτ.trans_le (hab q).2.1
  have hcq : ∀ q, ∃ c' ∈ Ioo (0 : ℝ) 1, (c', M) ∈ (W γ c i (vt c z (a q))).tailPairs (W γ c i s) ∧
      vt c z (a q) ≠ vt c z (b q) ∧ mp γ c i (vt c z (a q)) (vt c z (b q)) = c' := by
    intro q
    have hsu : Θ γ c H0 (vt c z (a q)) = Θ γ c H0 s ∨
        mp γ (quantumCurve γ H0 c) i (Θ γ c H0 s) (Θ γ c H0 (vt c z (a q))) <
          mp γ (quantumCurve γ H0 c) i (Θ γ c H0 s) (Θ γ c H0 t) := by
      simp only [mp, walk_eta' S0 hc]
      exact (hside q).imp (fun h => congrArg _ h) id
    have hne := (theta_mono S0 hc).1.injective.ne hst
    have hne' := (theta_mono S0 hc).1.injective.ne (hsw q).ne
    obtain ⟨c', hc', h'⟩ := side_pos (i := i) G0 (hmk n) (hmk m) (hmk (a q)) hne hsu
    have hwm : mp γ (quantumCurve γ H0 c) i (Θ γ c H0 s) (Θ γ c H0 (vt c z (b q))) =
        mp γ (quantumCurve γ H0 c) i (Θ γ c H0 s) (Θ γ c H0 t) := by
      simp only [mp, walk_eta' S0 hc]
      exact hjoin q
    obtain ⟨h1, h2⟩ := meet_eq G0 (hmk n) (hmk m) (hmk (a q)) (hmk (b q)) hne hsu hne' hwm h'
    refine ⟨c', hc', ?_, fun h => h1 (congrArg _ h), ?_⟩
    · simp only [mp, walk_eta' S0 hc] at h'
      exact h'
    · simp only [mp, walk_eta' S0 hc] at h2
      exact h2
  choose c' hc' htail hne hmp using hcq
  have huw : ∀ q, vt c z (a q) < vt c z (b q) := fun q =>
    lt_of_le_of_ne ((hab q).1.2.trans (hab q).2.1) (hne q)
  set A : PlaneField → ℝ := fun H =>
    coord i (Z γ c H (Θ γ c H τ0)) - coord i (Z γ c H (Θ γ c H s)) + ln γ c i H s M with hAdef
  have hlim : ∀ H, Full γ c z i H →
      Tendsto (fun q => ln γ c i H (vt c z (a q)) (c' q)) atTop (𝓝 (A H)) := by
    intro H F
    have S : Sample γ c z H := F.1
    obtain ⟨u, G⟩ := good0 S
    have hZc : Continuous fun r => coord i (Z γ c H (Θ γ c H r)) :=
      (coord_cont S.pair.1 i).comp (theta_mono S hc).2.1
    have h1 : Tendsto (fun q => coord i (Z γ c H (Θ γ c H (vt c z (a q))))
        - coord i (Z γ c H (Θ γ c H s)) + ln γ c i H s M) atTop (𝓝 (A H)) :=
      (((hZc.tendsto τ0).comp hta).sub_const _).add_const _
    refine h1.congr fun q => ?_
    rw [mark_split F hc (a q) n, ← hs, add_sub_cancel_left]
    rcases eq_or_ne (vt c z (a q)) s with h | h
    · have hcM : c' q = M := by
        have h2 := hmp q
        rw [h] at h2
        have h3 := hjoin q
        unfold mp at h2 h3
        rw [← h2]
        exact h3
      unfold netLen
      rw [h, ite_eq_left rfl, hcM, zero_add]
    · rw [net_tail S hc G (mark_mem S hc (a q) _) (mark_mem S hc n _) h (htail q)]
      ring
  have hscale : ∀ f, Lateral f → f (c.η τ0) = 1 →
      ∀ᵐ H ∂coneField γ (4 - γ ^ 2), A (H + regular ⊤ f) = Real.exp (γ / 2) * A H := by
    intro f hf hfy
    filter_upwards [hFull, hshift f hf] with H F F'
    have S : Sample γ c z H := F.1
    have h3 := weyl_lim (γ := γ) (h := H) (c := quantumCurve γ H c) (i := i) (eta_cont S hc) hf.smooth (l := atTop)
      (t := fun q => Θ γ c H (vt c z (a q))) (p := c') (u := fun q => Θ γ c H (vt c z (a q)))
      (w := fun q => Θ γ c H (vt c z (b q))) (τ := Θ γ c H τ0) (L := A H)
      (Eventually.of_forall fun q => by
        obtain ⟨u, G⟩ := good0 S
        exact ⟨_, G, mark_mem S hc (a q) _⟩)
      (Eventually.of_forall fun q => (hc' q).2)
      (Eventually.of_forall fun q => by
        obtain ⟨u, G⟩ := good0 S
        have h4 := (sub_c S hc G (mark_mem S hc (a q) _) (mark_mem S hc (b q) _) (huw q) i).1
        rw [hmp q] at h4
        simp only [walk_eta' S hc, interval_eta S hc]
        exact h4)
      (((theta_mono S hc).2.1.tendsto _).comp hta) (((theta_mono S hc).2.1.tendsto _).comp htb)
      (by rw [eta_at S hc]; exact hfy)
      (by
        simp only [walk_eta' S hc]
        exact hlim H F)
    simp only [walk_eta' S hc] at h3
    exact tendsto_nhds_unique (hlim _ F') h3
  have hA0 : ∀ H, Full γ c z i H → 0 ≤ A H := fun H F =>
    ge_of_tendsto' (hlim H F) fun _ => ENNReal.toReal_nonneg
  -- the bound, through a walk at `0` chosen from the walks alone
  have hbound : ∃ d ∈ Ico (0 : ℝ) 1, ∀ H, Full γ c z i H →
      A H ≤ |coord i (Z γ c H (Θ γ c H τ0))| + ln γ c i H 0 d := by
    have key : ∀ d, (∀ H, Full γ c z i H →
        ln γ c i H s M - coord i (Z γ c H (Θ γ c H s)) ≤ ln γ c i H 0 d) → ∀ H, Full γ c z i H →
        A H ≤ |coord i (Z γ c H (Θ γ c H τ0))| + ln γ c i H 0 d := by
      intro d hd H F
      have h1 := le_abs_self (coord i (Z γ c H (Θ γ c H τ0)))
      have h2 := hd H F
      simp only [hAdef]
      linarith
    have hZs : ∀ H, Full γ c z i H →
        coord i (Z γ c H (Θ γ c H s)) = netLen γ H (W γ c i s) (W γ c i 0) := fun H F => sub_eq_zero.1 (F.2 n)
    rcases eq_or_ne s 0 with h0 | h0
    · refine ⟨M, ⟨hMm.1.1.le, hM1⟩, key M fun H F => ?_⟩
      rw [hZs H F]
      unfold netLen
      rw [h0, ite_eq_left rfl, sub_zero]
    have hab0 : (mp γ c i s 0, mp γ c i 0 s) ∈ (W γ c i s).tailPairs (W γ c i 0) := by
      have h1 := (merger_mem (i := i) G0 (hmk n) h00 ((theta_mono S0 hc).1.injective.ne h0)).1
      simp only [mp, walk_eta' S0 hc] at h1
      exact h1
    have hZs' : ∀ H, Full γ c z i H → ∀ p q, (p, q) ∈ (W γ c i s).tailPairs (W γ c i 0) →
        coord i (Z γ c H (Θ γ c H s)) = ln γ c i H s p - ln γ c i H 0 q := by
      intro H F p q hpq
      have S : Sample γ c z H := F.1
      obtain ⟨u, G⟩ := good0 S
      rw [hZs H F]
      exact net_tail S hc G (mark_mem S hc n _) (zero_mem S hc _) h0 hpq
    rcases le_or_gt M (mp γ c i s 0) with hle | hlt
    · refine ⟨_, ⟨hab0.2.1.1.le, hab0.2.1.2⟩, key _ fun H F => ?_⟩
      have S : Sample γ c z H := F.1
      obtain ⟨u, G⟩ := good0 S
      have hfin : wallLen γ H (W γ c i s) (Icc 0 (mp γ c i s 0)) ≠ ⊤ := by
        have h1 := len_lt_top (i := i) G (mark_mem S hc n _) hab0.1.2
        simp only [W, walk_eta' S hc] at h1
        exact h1.ne
      have h2 : ln γ c i H s M ≤ ln γ c i H s (mp γ c i s 0) :=
        ENNReal.toReal_mono hfin (measure_mono (Icc_subset_Icc_right hle))
      rw [hZs' H F _ _ hab0]
      linarith
    · have hd0 : ∃ q ∈ Ico (mp γ c i 0 s) 1, (M, q) ∈ (W γ c i s).tailPairs (W γ c i 0) := by
        have h1 := fwdL (i := i) G0 (hmk n) h00 (p := mp γ c i s 0) (q := mp γ c i 0 s) (p' := M)
          (by simp only [W, walk_eta' S0 hc]; exact hab0) hlt.le hM1
        simp only [W, walk_eta' S0 hc] at h1
        exact h1
      obtain ⟨q, hq, hq'⟩ := hd0
      refine ⟨q, ⟨hab0.2.1.1.le.trans hq.1, hq.2⟩, key q fun H F => ?_⟩
      rw [hZs' H F _ _ hq']
      linarith
  obtain ⟨d, hd, hAd⟩ := hbound
  have h0 := eq_zero_of_scaling hγ hW hy (fun H => ENNReal.ofReal (A H))
    (fun H => ENNReal.ofReal (|coord i (Z γ c H (Θ γ c H τ0))| + ln γ c i H 0 d))
    (hZτ.norm.add (hlm d hd)).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (by
      filter_upwards [hFull] with H F
      exact ENNReal.ofReal_le_ofReal (hAd H F))
    (fun f hf hfy => by
      filter_upwards [hscale f hf hfy] with H h
      show ENNReal.ofReal (A (H + regular ⊤ f)) = _
      rw [h, ENNReal.ofReal_mul (Real.exp_pos _).le])
  filter_upwards [h0, hFull] with H h1 F
  have h2 := le_antisymm (ENNReal.ofReal_eq_zero.1 h1) (hA0 H F)
  simp only [hAdef] at h2
  linarith

end MoT.Pf.S20_N20_3
