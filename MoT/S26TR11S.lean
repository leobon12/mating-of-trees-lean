import MoT.S26TR11I
import MoT.S26TR11Q
import MoT.S26TR11R
import MoT.S26TR11H

/-!
# 26.Tr11, part S: good samples of the coupling

`sample_ae`: on almost every sample, along each sequence on which the observables of the tagged beads converge to those of a disk, all of 26.Tr11 holds along a
subsequence. `good_all`: such sequences exist inside each infinite set of good events.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical BoundedContinuousFunction

namespace MoT.S26TR11

open MoT.Sfc MoT.Lev MoT.Sk24 MoT.Sk26 MoT.Sk24t MoT.Sk26t MoT.Pf.S24_N10

variable {γ σ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour} {ℓ m : ℝ≥0 → Ω → ℝ≥0}
  {v₀ : ℝ≥0} {N : Measure (Ω × ℝ≥0)} {R un : ℕ → ℝ≥0} {Q : Measure (Joint Ω)}

/-- `Rec` gives back the fields of the disks of all gaps from their areas. -/
def Gives (γ : ℝ) (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour) (Rec : Measure ℂ → HField) : Prop :=
  ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
    ∀ a b : ℝ≥0, IsGap (ancFree (futPath γ (h x) η)) a b →
      ∃ q, IsTimedDisk γ (h x) η a b q ∧ q.2 (b - a) = pole ∧ DiskCurve (b - a) 0 (b - a) q.curve ∧ Rec (qArea γ q.1) = q.1

/-- The conclusions of 26.Tr11 on one sample along the sequence `s`, for the disks `q` and `q' n`. -/
structure Good (γ : ℝ) (h : Ω → PlaneField) (ξ : Ω → Contour) (ℓ m : ℝ≥0 → Ω → ℝ≥0) (R : ℕ → ℝ≥0) (Rec : Measure ℂ → HField) (w : Joint Ω) (s : ℕ → ℕ)
    (q : TDisk) (q' : ℕ → TDisk) : Prop where
  back : Rec (qArea γ q.1) = q.1
  mass : For.rootLen γ q.1 univ = ENNReal.ofReal (coord .left ((selMark ℓ (futZ γ h ξ) w).1 (selMark ℓ (futZ γ h ξ) w).2))
  curve : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ TendstoUniformlyOn (fun k => tagCurve m (futZ γ h ξ) (R (s (ψ k))) (w.2 (s (ψ k))) (q' (s (ψ k)))) q.curve atTop
    (Icc 0 (selMark ℓ (futZ γ h ξ) w).2)
  len : ∀ f : C(Sph, ℝ), Tendsto (fun k => ∫ y, f (realPt y) ∂For.rootLen γ (q' (s k)).1) atTop (𝓝 (∫ y, f (realPt y) ∂For.rootLen γ q.1))

theorem sample_ae (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {O : ℕ → Joint Ω → HField × ℝ}
    (D : TagData γ h ξ m R Q O) {φ : ℕ → C(Sph, ℝ)} (hφ : DenseRange φ) {H : HField → ℝ} {Rec : Measure ℂ → HField} (hRec : Gives γ P h ξ Rec) :
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    ∀ᵐ w ∂Q, ∀ s : ℕ → ℕ, StrictMono s → ∀ k₀, Tame γ k₀ → Rec (qArea γ (S26TR7.cen γ k₀)) = S26TR7.cen γ k₀ →
      Tendsto (fun k => tagObs γ φ H (R (s k)) (atTag γ 1 (O (s k) w))) atTop (𝓝 (diskObs γ φ k₀)) →
      ∀ q, IsSelDisk γ h η ℓ w q → ∀ q' : ℕ → TDisk, (∀ n, IsTagDisk γ h η m (futZ γ h ξ) (R n) (w.2 n) (q' n)) → Good γ h ξ ℓ m R Rec w s q q' := by
  intro η
  have hγ' : γ ∈ Ioo (0 : ℝ) 2 := ⟨(Real.sqrt_nonneg 2).trans_lt hγ.1, hγ.2⟩
  obtain ⟨M, hM⟩ := S26TRH.n26_TrH hγ hS hm hv hN hQ
  filter_upwards [hM, curves_ae hγ hS hm hv hN hQ hRec, D.prop (ae_tame_tag hγ), D.bank, D.lift, hQ.size, hQ.right, hQ.bead]
    with w w1 w2 w3 w4 w5 w6 w7 w8
  intro s hs k₀ h0 hk0 hlim q hq q' hq'
  obtain ⟨n₀, HR⟩ := w1 q hq q' hq'
  have hback : Rec (qArea γ q.1) = q.1 := by
    obtain ⟨⟨p, hp, hp2⟩, -⟩ := w2
    rw [S26DU.n26_D2 _ _ _ _ _ _ _ hq hp]; exact hp2
  have hR : ∀ n, (0 : ℝ) < R n := fun n => by exact_mod_cast hQ.scale.1 n
  have hge : ∀ k, n₀ ≤ s (k + n₀) := fun k => (Nat.le_add_left _ _).trans (hs.id_le _)
  set ν : ℕ → ℕ := fun k => s (k + n₀) - n₀ with hν
  have hνm : StrictMono ν := fun i j hij => by
    have h1 : s (i + n₀) < s (j + n₀) := hs (by omega)
    have h2 := hge i
    simp only [hν]; omega
  have e1 : ∀ k, n₀ + ν k = s (k + n₀) := fun k => by have := hge k; simp only [hν]; omega
  have HR' := ready_sub HR hνm
  simp only [e1] at HR'
  have hab : invL (path ℓ w.1.1) w.1.2 ≤ invR (path ℓ w.1.1) w.1.2 := by have := hq.lt; exact_mod_cast this.le
  have hζ : (((selMark ℓ (futZ γ h ξ) w).2 : ℝ≥0) : ℝ) = (invR (path ℓ w.1.1) w.1.2 : ℝ) - invL (path ℓ w.1.1) w.1.2 := NNReal.coe_sub hab
  rw [hζ] at HR'
  have hlim' : Tendsto (fun k => tagObs γ φ H (R (s (k + n₀))) (atTag γ 1 (O (s (k + n₀)) w))) atTop (𝓝 (diskObs γ φ k₀)) :=
    hlim.comp (tendsto_add_atTop_nat n₀)
  have hst : ∀ n, (expStop m (futZ γ h ξ) (R n) (w.2 n) : ℝ) - expStart m (futZ γ h ξ) (R n) (w.2 n) =
      -(tagOpen m (futZ γ h ξ) (w.2 n) / (R n : ℝ) ^ 2) - -(tagClose m (futZ γ h ξ) (w.2 n) / (R n : ℝ) ^ 2) := fun n => by
    have h1 := (w8 n).2
    have h2 := (w8 n).1.lt.le.trans h1
    unfold expStop expStart
    rw [NNReal.coe_div, NNReal.coe_div, NNReal.coe_sub h1, NNReal.coe_sub h2]
    push_cast; ring
  obtain ⟨k1, ⟨ψ, hψ, k2⟩, k3, k4, k5⟩ := sample_lim hγ' hφ (g := fun k => (O (s (k + n₀)) w).1) (x := fun k => (O (s (k + n₀)) w).2)
    (R := fun k => R (s (k + n₀))) (fun k => (w3 _).1) (fun k => (w3 _).2) (fun k => hR _) h0 hlim' hq (q' := fun k => q' (s (k + n₀))) (fun k => hq' _)
    (fun k => by
      obtain ⟨F, β, L, -, hb⟩ := w5 (s (k + n₀))
      exact tag_field hγ' L hb (hR _) (hq' _)) HR' (fun k => hst _)
  have hcen : S26TR7.cen γ k₀ = q.1 := by rw [← hk0, k1, hback]
  have hl : perimeter γ k₀ = coord .left ((selMark ℓ (futZ γ h ξ) w).1 (selMark ℓ (futZ γ h ξ) w).2) := by
    refine tendsto_nhds_unique k4 ?_
    have h1 : Tendsto (fun n => bankY (futZ γ h ξ) (w.2 n).1 / R n - (bankY (futZ γ h ξ) (w.2 n).1 - tagY m (futZ γ h ξ) (w.2 n)) / R n) atTop
        (𝓝 (coord .left ((selMark ℓ (futZ γ h ξ) w).1 (selMark ℓ (futZ γ h ξ) w).2) - 0)) := (tendsto_const_nhds.congr' (w6.mono fun n hn => hn.symm)).sub w7
    rw [sub_zero] at h1
    have h2 := h1.comp (hs.tendsto_atTop.comp (tendsto_add_atTop_nat n₀))
    refine h2.congr fun k => ?_
    simp only [Function.comp, w4]
    ring
  rw [hcen] at k3 k5
  refine ⟨hback, by rw [k5, hl], ⟨fun k => ψ k + n₀, fun i j hij => Nat.add_lt_add_right (hψ hij) _, by rw [hζ]; exact k2⟩, fun f => ?_⟩
  exact (tendsto_add_atTop_iff_nat n₀).1 (k3 f)

/-- **Good events for all of 26.Tr11.** -/
theorem good_all (hγ : γ ∈ Ioo (√2) 2) (hS : Sample γ σ P h ξ ℓ) (hm : MinClock γ P (futZ γ h ξ) m) (hv : 0 < v₀)
    (hN : IsSelected P ℓ (futZ γ h ξ) .left 1 v₀ N) (hQ : IsCoupling P N ℓ m (futZ γ h ξ) R un Q) {O : ℕ → Joint Ω → HField × ℝ}
    (D : TagData γ h ξ m R Q O) :
    let η : Ω → Contour := fun x => quantumCurve γ (h x) (ξ x)
    ∃ Rec : Measure ℂ → HField, Measurable Rec ∧ Gives γ P h ξ Rec ∧ ∀ ε : ℝ≥0∞, 0 < ε →
      ∃ A : ℕ → Set (Joint Ω), (∀ n, MeasurableSet (A n)) ∧ (∀ n, Q (A n)ᶜ ≤ ε) ∧
        ∀ᵐ w ∂Q, ∀ s : ℕ → ℕ, StrictMono s → (∀ k, w ∈ A (s k)) → ∃ t : ℕ → ℕ, StrictMono t ∧
          ∀ q, IsSelDisk γ h η ℓ w q → ∀ q' : ℕ → TDisk, (∀ n, IsTagDisk γ h η m (futZ γ h ξ) (R n) (w.2 n) (q' n)) →
            Good γ h ξ ℓ m R Rec w (fun k => s (t k)) q q' := by
  intro η
  have := hQ.prob
  obtain ⟨Rec, r1, r2, r3⟩ := rec_both hγ
  have hG : Gives γ P h ξ Rec := r3 P h ξ hS.coupled
  refine ⟨Rec, r1, hG, fun ε hε => ?_⟩
  obtain ⟨-, -, ⟨H, -, hH⟩, -⟩ := Lim.thm24_6 hγ
  set φ : ℕ → C(Sph, ℝ) := TopologicalSpace.denseSeq _ with hφd
  have hφ : DenseRange φ := TopologicalSpace.denseRange_denseSeq _
  have hp : ∀ᵐ k ∂limF γ, Tame γ k ∧ Rec (qArea γ (S26TR7.cen γ k)) = S26TR7.cen γ k :=
    cond_absolutelyContinuous.ae_le ((ae_tame_disk hγ).and r2)
  obtain ⟨A, a1, a2, a3⟩ := good_seq hγ D (hH φ).1 (hH φ).2 hp hε
  refine ⟨A, a1, a2, ?_⟩
  filter_upwards [a3, sample_ae hγ hS hm hv hN hQ D hφ (H := H) hG] with w h1 h2 s hs hA
  obtain ⟨t, ht, k₀, ⟨h3, h4⟩, h5⟩ := h1 s hs hA
  exact ⟨t, ht, fun q hq q' hq' => h2 _ (hs.comp ht) k₀ h3 h4 h5 q hq q' hq'⟩

end MoT.S26TR11
