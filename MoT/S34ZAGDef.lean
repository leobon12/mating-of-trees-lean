import MoT.S34ZAF
import MoT.S31B1
import MoT.S31B2A
import MoT.S31B2B
import MoT.S31B3
import MoT.S31B5A
import MoT.S31B5B
import MoT.S34ZAE

/-! # Definitions and lemmas for `S34ZAG` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal

namespace MoT.S34ZA

open MoT.S29N0 MoT.S35J3 MoT.Zip

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## The clock of one sample -/

/-- The clock is an increasing homeomorphism, `qnt` its inverse. -/
structure GoodClock (γ : ℝ) (x : HField × Curve) : Prop where
  chord : x.2 ∈ Chords
  cont : Continuous (qnt γ x)
  mono : StrictMono (qnt γ x)
  left : ∀ u, natClock γ x (qnt γ x u) = u
  right : ∀ t, qnt γ x (natClock γ x t) = t

theorem ae_goodClock (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, GoodClock γ (h ω, c ω) := by
  filter_upwards [S31B4.ae_clock hγ H, S33P4.clock_iff hγ H] with ω h1 ⟨_, h2⟩
  have hm : StrictMono (qnt γ (h ω, c ω)) := h1.qnt ▸ h1.time.mono
  have hl : ∀ u, natClock γ (h ω, c ω) (qnt γ (h ω, c ω) u) = u := fun u => by
    refine le_antisymm ((h2 _ _).2 le_rfl) (hm.le_iff_le.1 ((h2 _ _).1 le_rfl))
  refine ⟨⟨_, h1.drives⟩, h1.qnt ▸ h1.time.cont, hm, hl, fun t => ?_⟩
  obtain ⟨u, rfl⟩ := S31B4.time_surj h1.time t
  rw [← h1.qnt, hl]

/-! ## The process -/

theorem ae_net (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, ∀ e, IsCadlag (netPath γ (h ω, c ω) e) := by
  refine ae_all_iff.2 fun e => ?_
  filter_upwards [((MoT.Sk33.n33_2 hγ H).1 e).cadlag] with ω hω
  have : netPath γ (h ω, c ω) e = fun t => -(Lev.path (fun u ω => -netPath γ (h ω, c ω) e u) ω t) := by
    funext t; simp [Lev.path]
  rw [this]
  exact hω.continuous_comp continuous_neg

theorem jump_neg {y : ℝ≥0 → ℝ} (hy : IsCadlag y) (t : ℝ≥0) : Lev.jump (fun s => -y s) t = -Lev.jump y t := by
  rcases eq_or_ne t 0 with rfl | ht
  · have h : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
    rw [Lev.jump, Lev.jump, leftLim_eq_of_eq_bot _ h, leftLim_eq_of_eq_bot _ h]; ring
  · have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, pos_iff_ne_zero.2 ht⟩
    rw [Lev.jump, Lev.jump, leftLim_eq_of_tendsto (hy.tendsto_nhdsLT_leftLim t).neg]; ring

/-- The time from the count of the jumps. -/
def Counts (p C : ℝ) (y : ℝ≥0 → ℝ) : Prop :=
  ∀ t : ℝ≥0, Tendsto (fun δ : ℝ => C * δ ^ p * ({r | r ≤ t ∧ δ < -Lev.jump y r}.ncard : ℝ)) (𝓝[>] 0) (𝓝 (t : ℝ))

theorem const_nonneg {p : ℝ} (hp : 1 < p ∧ p < 2) : 0 ≤ p / Lev.cStable p := by
  have h1 : 0 < Real.Gamma (2 - p) := Real.Gamma_pos_of_pos (by linarith [hp.2])
  have h2 : 0 < p * (p - 1) := mul_pos (by linarith [hp.1]) (by linarith [hp.1])
  exact div_nonneg (by linarith [hp.1]) (div_pos h2 h1).le

theorem ae_counts (hγ : Zip.Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ e, Counts (pIdx γ) (pIdx γ / Lev.cStable (pIdx γ)) (netPath γ (h ω, c ω) e) := by
  have := H.prob
  refine ae_all_iff.2 fun e => ?_
  filter_upwards [MoT.S27F8.jumpClock (pIdx_eq hγ).2 ((MoT.Sk33.n33_2 hγ H).1 e), ae_net hγ H] with ω h1 h2 t
  have h3 := (tendstoLocallyUniformlyOn_univ.2 h1).tendsto_at (mem_univ t)
  refine h3.congr fun δ => ?_
  have h4 : ∀ r, Lev.jump (Lev.path (fun u ω => -netPath γ (h ω, c ω) e u) ω) r = -Lev.jump (netPath γ (h ω, c ω) e) r := fun r =>
    jump_neg (h2 e) r
  simp only [h4]

/-! ## The second sample -/

/-- The rule of the length for the field of a sample, 3.1 and 3.A4. -/
theorem ae_rule (hγ : Zip.Range γ) (H : Setting γ P h c) : ∀ᵐ ω ∂P, LenRule γ (h ω) := by
  have hg : γ ∈ Ioo (0 : ℝ) 2 := S33P4.range_mem hγ
  have hW : γ ^ 2 / 2 ≤ topW γ := (range_facts.2 γ hγ).2.2.2.2.1.le
  have := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h1 : ∀ᵐ f ∂thickField γ (topW γ), LenRule γ f :=
    ((MoT.Sk03.lem3_1 hg).2.1 hWin {0}ᶜ _ (Anc.flatEdge_half isOpen_compl_singleton) ((MoT.Sk03.text_fields hg).2.2.2.2.2.1 _ hW).2).mono
      fun _ hf => LenRule.of hf
  exact HasLawOn.ae H.law (Measure.quasiMeasurePreserving_fst.ae h1)

/-- **At a fixed time the cut surface is a dilation of a second sample**, with everything which is used. -/
theorem second (hγ : Zip.Range γ) (H : Setting γ P h c) (v : ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ x' s, Second γ (h ω, c ω) x' v s := by
  obtain ⟨h', c', S⟩ := MoT.S31B2A.shifted_sample hγ H v
  have hT := MoT.S31B2B.triple hγ H v S
  have hM := MoT.S31B1.middle_restarts hγ H S.setting v (hT.mono fun ω hω => hω.forest)
  have hE : ∀ᵐ ω ∂P, deco γ (cutNat γ (h ω, c ω) v) = deco γ (h' ω, c' ω) := by
    filter_upwards [MoT.S31B3.glue_map hγ H S.setting v hT hM, S31B4.glue_conformal hγ H S.setting v, MoT.S31B5A.actual_cut hγ H S.setting v]
      with ω ⟨q, hq⟩ h4 h5
    exact h5 q hq (h4 q hq).1 (h4 q hq).2
  filter_upwards [hE, S.lists, MoT.S31B5B.actual_lists hγ H v S hT hE, ae_goodClock hγ H, ae_goodClock hγ S.setting, MoT.S34J1.cut_clock' hγ H, ae_rule hγ S.setting,
    MoT.S33P4.removed hγ S.setting, MoT.S33J1.chord_match hγ S.setting, (MoT.Sk33.n33_2 hγ S.setting).2.1, ae_counts hγ S.setting]
    with ω h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  obtain ⟨s, hs, h12⟩ := exists_dl h1
  have hl : ∀ e, cutList γ (dl γ s (h' ω, c' ω)) e = cutList γ (h' ω, c' ω) e := fun e => by
    have h13 := h3.1.trans h2.symm
    rw [h12] at h13
    cases e
    · exact congrArg Prod.fst h13
    · exact congrArg Prod.snd h13
  have hp : ∀ e, netPath γ (cutNat γ (h ω, c ω) v) e = netPath γ (h' ω, c' ω) e := fun e => by
    rw [h12]; unfold netPath; rw [hl]
  have hc := ((h6 v).1).1
  have hmono : StrictMono (natClock γ (cutNat γ (h ω, c ω) v)) := fun a b hab => by
    refine (add_lt_add_iff_left v).1 ?_
    rw [← hc, ← hc, ← h4.mono.lt_iff_lt, h4.right, h4.right]
    gcongr
  have hθ : ∀ w, w ≤ natClock γ (dl γ s (h' ω, c' ω)) (s ^ 2 * qnt γ (h' ω, c' ω) w) := fun w => by
    have two := fun U b b' hb hb' => ((h9 .left).1 U b b' hb hb').2.1
    refine le_theta (const_nonneg (pIdx_eq hγ).2) (y := netPath γ (h' ω, c' ω) .left)
      (θ := fun w => natClock γ (dl γ s (h' ω, c' ω)) (s ^ 2 * qnt γ (h' ω, c' ω) w)) ?_ (fun r hr => ?_) (h11 .left) w
    · rw [← h12]
      exact fun a b hab => hmono (mul_lt_mul_of_pos_left (h5.mono hab) (pow_pos hs 2))
    · exact jump_theta h5.chord hs two ⟨_, h10 .left⟩ (hl _) h5.right hr
  refine ⟨(h' ω, c' ω), s, hs, h12, h5.chord, h7, fun w => ?_, fun e t => ?_, h8⟩
  · rw [← qnt_cut h4.mono.monotone hc, h12]
    exact clock_dl_le h5.cont hθ w
  · rw [← hp]
    exact ((h3.2 e).1 t).1

end MoT.S34ZA
