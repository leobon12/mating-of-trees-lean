import MoT.S29N3AF

/-!
# Lemma 29.2, part A: interior visits of the chord, on one sample and almost surely

* `cut_vec`: a cut point of the closed chain is a point of its bank.
* `once_det`: if the contour visits its point of time `u` once, and this point is on neither line, then the chord is at the time `t u` at an interior point
  which it visits once (deterministic).
* `ae_once`: almost surely this is so for almost every `u` (text: "The assertion on interior visits follows by Fubini from the singleton observation at
  prescribed `u`"). The Fubini step is clause 5 of 29.N2 for a random time which is independent of the forest.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S29AR

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1
open MoT.S29N3A (place place_mem place_bead place_ext one_visit Pre)
open MoT.S29N3B (before before_le pos_zero vec_behind mid_labels)

variable {γ : ℝ} {s : Side}

/-- **A cut point of the chain lies on the bank**, at the position where the beads before it end. -/
theorem cut_vec {r : RawChain HField} (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j)
    (hf : ∀ n y, (r n).isSome → 0 < y → bankPos γ r s n y < ⊤) (hc : ∀ n, ContinuousOn (fun y => bankVec γ r s y n) (Ici 0))
    {S : Set ℕ} (hS : IsPrefix r S) : ∃ y : ℝ, 0 ≤ y ∧ ∀ n, bankVec γ r s y n = (cutPt r S).2.1 n := by
  obtain ⟨h1, i₀, hi₀, hi₀S⟩ := hS
  set E : ℝ≥0∞ := ⨆ j : {j // (r j).isSome ∧ j ∈ S}, (before γ r s j + bankTotal γ (fieldAt r j) s) with hE
  have hle : ∀ n, (r n).isSome → n ∉ S → E ≤ before γ r s n := fun n hn hnS => iSup_le fun ⟨j, hj, hjS⟩ => by
    refine before_le hj (lt_of_le_of_ne (not_lt.1 fun h => hnS (h1 j n hj hn hjS h)) fun h => hnS ?_)
    rwa [← hl j n hj hn h]
  have hfin : E < ⊤ := (hle i₀ hi₀ hi₀S).trans_lt
    (((pos_zero (γ := γ) (r := r) (s := s) (n := i₀)).symm.le.trans (S31B4.bankPos_mono r s i₀ zero_le_one)).trans_lt (hf i₀ 1 hi₀ one_pos))
  refine ⟨E.toReal, ENNReal.toReal_nonneg, fun n => ?_⟩
  by_cases hn : (r n).isSome
  · by_cases hnS : n ∈ S
    · have h2 : (cutPt r S).2.1 n = pole := ite_eq_left ⟨hn, hnS⟩
      rw [h2]
      have h3 : ∀ᶠ y in 𝓝[>] E.toReal, bankVec γ r s y n = pole := by
        filter_upwards [self_mem_nhdsWithin] with y hy
        refine vec_behind hn (lt_of_le_of_lt (le_iSup (fun j : {j // (r j).isSome ∧ j ∈ S} => before γ r s j + bankTotal γ (fieldAt r j) s) ⟨n, hn, hnS⟩) ?_)
        exact (ENNReal.lt_ofReal_iff_toReal_lt hfin.ne).2 hy
      have h4 : Tendsto (fun y => bankVec γ r s y n) (𝓝[>] E.toReal) (𝓝 (bankVec γ r s E.toReal n)) :=
        (hc n E.toReal ENNReal.toReal_nonneg).tendsto.mono_left (nhdsWithin_mono _ fun y (hy : E.toReal < y) => ENNReal.toReal_nonneg.trans hy.le)
      exact tendsto_nhds_unique h4 (tendsto_const_nhds.congr' (h3.mono fun y hy => hy.symm))
    · have h2 : (cutPt r S).2.1 n = pt 0 := ite_eq_right fun h => hnS h.2
      rw [h2]; unfold bankVec
      rw [ite_eq_left hn, ite_eq_left]
      rw [ENNReal.ofReal_toReal hfin.ne, pos_zero]; exact hle n hn hnS
  · have h2 : (cutPt r S).2.1 n = pt 0 := ite_eq_right fun h => hn h.1
    rw [h2]; unfold bankVec; rw [ite_eq_right hn]

/-- A point of the closed chain all of whose coordinates are marks is a point of the bank. -/
theorem mark_vec {r : RawChain HField} (hl : ∀ i j, (r i).isSome → (r j).isSome → lab r i = lab r j → i = j)
    (hf : ∀ n y, (r n).isSome → 0 < y → bankPos γ r s n y < ⊤) (hc : ∀ n, ContinuousOn (fun y => bankVec γ r s y n) (Ici 0))
    {q : Pos} (hq : q ∈ pts γ r (noForest γ)) (hm : ∀ n, q.2.1 n = pt 0 ∨ q.2.1 n = pole) : ∃ y : ℝ, 0 ≤ y ∧ ∀ n, bankVec γ r s y n = q.2.1 n := by
  rcases hq with rfl | ((⟨i, z, hi, hz, rfl⟩ | ⟨S, hS, rfl⟩) | ⟨s, G, t, h, -⟩) | ⟨s, G, v, z, h, -⟩
  · refine ⟨0, le_rfl, fun n => ?_⟩
    show _ = pt 0
    unfold bankVec
    split_ifs with h1 h2 h3
    · rfl
    · exact absurd (by simp) h2
    · exact absurd (by simp) h2
    · rfl
  · have h0 : pt z = pt 0 := (by simpa [beadPt] using hm i : pt z = pt 0 ∨ pt z = pole).resolve_right (OnePoint.coe_ne_infty _)
    obtain ⟨y, hy, h1⟩ := cut_vec (S := {j | lab r j < lab r i}) hl hf hc ⟨fun a b _ _ ha hab => lt_trans hab ha, i, hi, fun h => lt_irrefl (lab r i) h⟩
    refine ⟨y, hy, fun n => (h1 n).trans ?_⟩
    simp only [cutPt, beadPt, h0, mem_ofPred_eq]
    by_cases hn : n = i
    · subst hn; simp
    · rw [ite_eq_right hn]
  · exact cut_vec hl hf hc hS
  · simp [noForest] at h
  · simp [noForest] at h

variable {x : HField × Curve} {t N : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos} {u : ℝ≥0}

/-- **An interior point, visited once.** -/
theorem once_det (S : Pre γ x t N d φ) (hO : OneVisit (forestOf γ x) u) (hL : ∀ s, ¬ OnLine (forestOf γ x) s u) : OnceAt (capOf x.2) (t u) := by
  have W := S.glue
  by_cases hm : ∀ n, (place γ x φ u).2.1 n = pt 0 ∨ (place γ x φ u).2.1 n = pole
  · exfalso
    have hf : ∀ n y, (forget (mid γ (one x)) n).isSome → 0 < y → bankPos γ (forget (mid γ (one x))) .left n y < ⊤ := by
      rw [W.out]; exact fun n y hn hy => S.fin .left n y hn hy
    have hl : ∀ i j, (forget (mid γ (one x)) i).isSome → (forget (mid γ (one x)) j).isSome → lab (forget (mid γ (one x))) i = lab (forget (mid γ (one x))) j →
        i = j := by
      rw [W.out]; exact fun i j hi hj h => mid_labels W hi hj h
    obtain ⟨y, hy, h1⟩ := mark_vec (s := .left) hl hf (fun n => (S31B4.welded_bank (fun s => S31B4.forest_good γ x s) W.weld .left n).1)
      (place_mem W u) hm
    have h2 : Lev.lineTime (forestOf γ x .left).path y = u := one_visit W hO (place_ext W fun n => by
      rw [← h1 n]; exact (S31B4.welded_bank (fun s => S31B4.forest_good γ x s) W.weld .left n).2 y hy)
    exact hL .left ⟨y, hy, by rw [← h2]; rfl⟩
  · push Not at hm
    obtain ⟨n, h0, h1⟩ := hm
    obtain ⟨l, g, b, hn⟩ := S29N3B.some_of (place_bead W h0 h1).2.1
    exact S29N3A.once_at W S.cont (fun q => ⟨N q, S.right q⟩) S.dense hn hO (S29N3A.inside W S.fin hO hL h0 h1)

/-! ## Almost every time -/

/-- A probability on `[0,∞)` with the null sets of Lebesgue measure. -/
theorem exists_prob : ∃ ρ : Measure ℝ≥0, IsProbabilityMeasure ρ ∧ Lev.leb ≪ ρ := by
  refine ⟨(gaussianReal 0 1).map Real.toNNReal, ⟨by
    rw [Measure.map_apply measurable_real_toNNReal MeasurableSet.univ, preimage_univ, measure_univ]⟩, ?_⟩
  exact (Measure.restrict_le_self.absolutelyContinuous.trans (gaussianReal_absolutelyContinuous' 0 one_ne_zero)).map measurable_real_toNNReal

theorem ae_leb_pos : ∀ᵐ u ∂Lev.leb, 0 < u := by
  rw [Lev.leb, ae_map_iff measurable_real_toNNReal.aemeasurable measurableSet_Ioi, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using Real.toNNReal_pos.2 hv

/-- **One forest: almost every time is good.** -/
theorem ae_good_times (hγ : Range γ) (s : Side) : ∀ᵐ F ∂forestLaw γ s, ∀ᵐ u ∂Lev.leb, S29N2.Good F u := by
  obtain ⟨ρ, hρ, hac⟩ := exists_prob
  have h1 : ∀ᵐ w ∂(forestLaw γ s).prod ρ, ∀ _ : ℕ, 0 < w.2 → S29N2.Good w.1 w.2 := by
    refine S29N2.good_indep hγ _ (fun w : Forest γ s × ℝ≥0 => w.1) (fun w (_ : ℕ) => w.2)
      ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩ (measurable_pi_iff.2 fun _ => measurable_snd).aemeasurable ?_
    exact indepFun_prod (μ := forestLaw γ s) (ν := ρ) (X := id) (Y := fun u (_ : ℕ) => u) measurable_id (measurable_pi_iff.2 fun _ => measurable_id)
  filter_upwards [Measure.ae_ae_of_ae_prod h1] with F hF
  filter_upwards [hac.ae_le hF, ae_leb_pos] with u h2 h3 using h2 0 h3

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- **Interior visits**: almost surely, at almost every contour time the chord is at an interior point which it visits once. -/
theorem ae_once (hγ : Range γ) (H : Setting γ P h c) :
    ∀ᵐ ω ∂P, ∀ᵐ u ∂Lev.leb, OnceAt (capOf (c ω)) (cTime γ (h ω, c ω) u) := by
  filter_upwards [S29N3A.ae_pre hγ H, ae_all_iff.2 fun e => HasLawOn.ae (forest_law hγ H e) (ae_good_times hγ e)] with ω ⟨d, φ, S⟩ h2
  filter_upwards [ae_all_iff.2 h2] with u hu
  exact once_det S (S29N2.oneVisit fun s => (hu s).1) fun s => (hu s).2

end MoT.S29AR
