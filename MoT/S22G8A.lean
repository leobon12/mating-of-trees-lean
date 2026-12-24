import IGBlueprint.Lib.N25_6WindowReadMeas
import IGBlueprint.S76QuantumData
import Mathlib
import MoT.Pf.S22_G1h

/-!
# 22.G8, part A: the inverse of the hydrodynamic map near infinity
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology Metric Complex Function
open QuantumZipper (H)
open InteractingSLE (IsHPHull IsMapOut)
open scoped ComplexConjugate Real

namespace MoT.S22G8

theorem inv_bound {d J : ℂ} (h : ‖d - 1‖ ≤ 1 / 10) (hJ : J * d = 1) : ‖J - 1‖ ≤ 1 / 9 := by
  have h1 : ‖d‖ ≥ 9 / 10 := by
    have := norm_sub_norm_le (1 : ℂ) d
    rw [norm_one, norm_sub_rev] at this; linarith
  have h2 : (J - 1) * d = -(d - 1) := by linear_combination hJ
  have h3 : ‖J - 1‖ * ‖d‖ ≤ 1 / 10 := by rw [← norm_mul, h2, norm_neg]; exact h
  nlinarith [norm_nonneg (J - 1)]

/-- The inverse `J` of the (reflected) map `φ` on `‖w‖ > 10`. -/
theorem exists_inverse {A : Set ℂ} (hA : IsHPHull A) (hc : IsConnected (closure A)) (h0 : (0 : ℂ) ∈ closure A)
    (hd : diam A ≤ 1) {φ : ℂ → ℂ} (hφ : IsMapOut A φ) :
    (∀ z ∈ H, 2 ≤ ‖z‖ → z ∉ A ∧ ‖φ z - z‖ ≤ 2) ∧
    ∃ J : ℂ → ℂ, DifferentiableOn ℂ J {w | 10 < ‖w‖} ∧
      (∀ w, 10 < ‖w‖ → ‖J w - w‖ ≤ 2 ∧ ‖deriv J w - 1‖ ≤ 1 / 9 ∧ (w.im = 0 → (J w).im = 0)) ∧
      (∀ w ∈ H, 10 < ‖w‖ → J w ∈ H \ A ∧ φ (J w) = w) ∧
      ∀ z ∈ H, 2 ≤ ‖z‖ → 10 < ‖φ z‖ → J (φ z) = z := by
  obtain ⟨α, β, G, hα, hβ, -, hspan, hGφ, hGd, hGb, hGc, -, hGt⟩ := Pf.S22_G1h.hull_exterior hA hc h0 hφ
  have hdA : 0 ≤ diam A := diam_nonneg
  set K : Set ℂ := closure A ∪ conj '' closure A with hK
  have hKs : ∀ z ∈ K, ‖z‖ ≤ 1 := by
    have h1 : ∀ z ∈ closure A, ‖z‖ ≤ 1 := fun z hz => by
      have := dist_le_diam_of_mem (hA.2.1.closure) hz h0
      rw [diam_closure, dist_zero_right] at this
      exact this.trans hd
    rintro z (hz | ⟨y, hy, rfl⟩)
    · exact h1 z hz
    · rw [Complex.norm_conj]; exact h1 y hy
  have hfar : ∀ z : ℂ, 2 ≤ ‖z‖ → z ∈ Kᶜ := fun z hz h => by linarith [hKs z h]
  have hsq : diam A ^ 2 ≤ 1 := by nlinarith
  have hest : ∀ z : ℂ, 2 ≤ ‖z‖ → ‖G z - z‖ ≤ 3 / 2 ∧ ‖deriv G z - 1‖ ≤ 6 / ‖z‖ ^ 2 := fun z hz => by
    obtain ⟨h1, h2⟩ := hGt z (by linarith)
    have hz0 : 0 < ‖z‖ := by linarith
    constructor
    · refine h1.trans ((div_le_iff₀ hz0).2 ?_); nlinarith
    · refine h2.trans ?_; gcongr; linarith
  have hopen : IsOpen Kᶜ := by
    have himg : conj '' closure A = conj ⁻¹' closure A :=
      congrFun (image_eq_preimage_of_inverse (f := conj) (g := conj) conj_conj conj_conj) _
    rw [hK, himg]
    exact (isClosed_closure.union (isClosed_closure.preimage continuous_conj)).isOpen_compl
  have hup : ∀ z ∈ H, 2 ≤ ‖z‖ → z ∈ H \ A := fun z hz h2 => ⟨hz, fun h => hfar z h2 (Or.inl (subset_closure h))⟩
  -- every `w` with `‖w‖ > 10` is a value at a point with `‖z‖ > 2`
  have hsurj : {w : ℂ | 10 < ‖w‖} ⊆ G '' {z | 2 < ‖z‖} := by
    have hpre : IsPreconnected {w : ℂ | 10 < ‖w‖} := QuantumZipper.CA.Topo.isPreconnected_setOf_lt_norm 10
    have hO2 : IsOpen {z : ℂ | 2 < ‖z‖} := isOpen_lt continuous_const continuous_norm
    have hopen2 : IsOpen (G '' {z | 2 < ‖z‖}) :=
      SmallGammaGeodesics.CC.isOpen_image_conf hO2 (hGd.mono fun z hz => hfar z (le_of_lt hz))
        (hGb.injOn.mono fun z hz => hfar z (le_of_lt hz))
    refine hpre.subset_of_closure_inter_subset hopen2 ⟨G 20, ?_, 20, by simp only [mem_ofPred_eq, RCLike.norm_ofNat]; norm_num, rfl⟩ ?_
    · have h1 := (hest 20 (by rw [RCLike.norm_ofNat]; norm_num)).1
      have h2 := norm_sub_norm_le (20 : ℂ) (G 20)
      rw [norm_sub_rev] at h2
      have h3 : ‖(20 : ℂ)‖ = 20 := by simp
      show (10 : ℝ) < ‖G 20‖
      linarith
    · rintro w ⟨hw, hw10⟩
      obtain ⟨u, hu, hul⟩ := mem_closure_iff_seq_limit.1 hw
      choose z hz hzu using hu
      have hzb : ∃ R, ∀ n, z n ∈ closedBall (0 : ℂ) R := by
        obtain ⟨R, hR⟩ := hul.norm.bddAbove_range
        refine ⟨R + 2, fun n => ?_⟩
        rw [mem_closedBall_zero_iff]
        have h1 := (hest (z n) (le_of_lt (hz n))).1
        rw [hzu] at h1
        have h2 := norm_sub_norm_le (z n) (u n)
        rw [norm_sub_rev] at h2
        have h3 : ‖u n‖ ≤ R := hR ⟨n, rfl⟩
        linarith
      obtain ⟨R, hR⟩ := hzb
      obtain ⟨z', -, s, hs, hsl⟩ := (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hR
      have hz' : 2 ≤ ‖z'‖ := ge_of_tendsto' hsl.norm fun n => le_of_lt (hz _)
      have hGz : G z' = w := by
        have hcont := (hGd.continuousOn.continuousAt (hopen.mem_nhds (hfar z' hz'))).tendsto.comp hsl
        refine tendsto_nhds_unique hcont ((hul.comp hs.tendsto_atTop).congr fun n => ?_)
        exact (hzu _).symm
      refine ⟨z', lt_of_le_of_ne hz' fun h => ?_, hGz⟩
      have h1 := (hest z' hz').1
      rw [hGz] at h1
      have h2 := norm_sub_norm_le w z'
      have h3 : (10 : ℝ) < ‖w‖ := hw10
      linarith
  set J := invFunOn G Kᶜ with hJ
  have hJG : ∀ z ∈ Kᶜ, J (G z) = z := fun z hz => hGb.injOn.leftInvOn_invFunOn hz
  have hJw : ∀ w : ℂ, 10 < ‖w‖ → 2 < ‖J w‖ ∧ G (J w) = w := fun w hw => by
    obtain ⟨z, hz, rfl⟩ := hsurj hw
    rw [hJG z (hfar z (le_of_lt hz))]
    exact ⟨hz, rfl⟩
  have hJ2 : ∀ w : ℂ, 10 < ‖w‖ → ‖J w - w‖ ≤ 3 / 2 := fun w hw => by
    obtain ⟨h1, h2⟩ := hJw w hw
    have := (hest (J w) h1.le).1
    rwa [h2, norm_sub_rev] at this
  have hJd : ∀ w : ℂ, 10 < ‖w‖ → DifferentiableAt ℂ J w := fun w hw => by
    obtain ⟨h1, h2⟩ := hJw w hw
    have := Pf.S22_G1.differentiableAt_invFunOn hopen hGd hGb.injOn (hfar _ h1.le)
    rwa [h2] at this
  refine ⟨fun z hz h2 => ⟨(hup z hz h2).2, ?_⟩, J, fun w hw => (hJd w hw).differentiableWithinAt, fun w hw => ⟨?_, ?_, ?_⟩,
    fun w hwH hw => ?_, fun z hz h2 h10 => ?_⟩
  · rw [← hGφ (hup z hz h2)]; exact (hest z h2).1.trans (by norm_num)
  · exact (hJ2 w hw).trans (by norm_num)
  · obtain ⟨h1, h2⟩ := hJw w hw
    have h8 : 8 ≤ ‖J w‖ := by
      have := norm_sub_norm_le w (J w)
      rw [norm_sub_rev] at this
      linarith [hJ2 w hw]
    have hGa : DifferentiableAt ℂ G (J w) := (hGd _ (hfar _ h1.le)).differentiableAt (hopen.mem_nhds (hfar _ h1.le))
    have hcomp : HasDerivAt (fun x => G (J x)) (deriv G (J w) * deriv J w) w :=
      hGa.hasDerivAt.comp w (hJd w hw).hasDerivAt
    have hid : HasDerivAt (fun x => G (J x)) 1 w := by
      refine (hasDerivAt_id w).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hw] with x hx
      exact (hJw x hx).2
    refine inv_bound (d := deriv G (J w)) ((hest _ h1.le).2.trans ?_) (by rw [mul_comm]; exact hcomp.unique hid)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  · intro him
    obtain ⟨h1, h2⟩ := hJw w hw
    have hm := hfar _ h1.le
    have h3 : G (conj (J w)) = G (J w) := by rw [hGc _ hm, h2, conj_eq_iff_im.2 him]
    have h4 : conj (J w) ∈ Kᶜ := hfar _ (by rw [Complex.norm_conj]; exact h1.le)
    exact conj_eq_iff_im.1 (hGb.injOn h4 hm h3)
  · -- the upper half goes to the upper half
    obtain ⟨h1, h2⟩ := hJw w hw
    have hw' : 0 < w.im := hwH
    have key : 0 < (J w).im := by
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with hlt | heq
      · have h3 : conj (J w) ∈ H := by show 0 < (conj (J w)).im; rw [conj_im]; linarith
        have h4 := hup _ h3 (by rw [Complex.norm_conj]; exact h1.le)
        have h5 : 0 < (φ (conj (J w))).im := hφ.1.2.mapsTo h4
        rw [← hGφ h4, hGc _ (hfar _ h1.le), h2, conj_im] at h5
        linarith
      · have h3 := hGc _ (hfar _ h1.le)
        rw [conj_eq_iff_im.2 heq, h2] at h3
        linarith [conj_eq_iff_im.1 h3.symm]
    have hm := hup _ key h1.le
    exact ⟨hm, by rw [← hGφ hm, h2]⟩
  · rw [← hGφ (hup z hz h2)]; exact hJG z (hfar z h2)

end MoT.S22G8
