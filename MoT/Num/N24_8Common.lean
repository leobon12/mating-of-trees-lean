import MoT.Num.N24_8Mixed
import MoT.Num.N24_8Compare

/-!
# 24.8: two hosts with a common end and the same bank, almost surely

`Fine`: what holds almost surely for one host and a dense list of seeds of the disk, in both views. `Cmp`: for almost every pair of samples of two hosts which have the same field in
`V ∩ 𝔻`, all arms agree up to the exit from `V`. `cmp_A`: hosts with a common end `a`. `cmp_B`: hosts with a common end `b`. `cmp_free`: caps which do not meet the circle.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded)

namespace MoT.Num.N24_8

variable {C : Set Sample} {K : ℝ} {V : Set ℂ} {ζ : ℕ → ℂ} {E E' : DiskHost}
  {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- The word without weights is admissible for the stopped arms. -/
theorem bare_stopped {K : ℝ} (hK : K ∈ Ioo (4 : ℝ) 8) : Word.bare.stoppedProfile K := by
  have h0 : ∀ e r, Word.bare.cum e r = 0 := fun e r => by cases e <;> rfl
  have ha : 0 < avoid K := by unfold avoid; linarith [hK.1]
  exact ⟨⟨Lib.N1_3.ordered_bare, fun e r _ => by rw [h0]; norm_num⟩, fun e r _ => by rw [h0]; exact ⟨by norm_num, ha⟩⟩

/-- The word of the view `B`. -/
abbrev wB (K : ℝ) : Word := Word.bare.complement K

theorem wB_stopped (hK : K ∈ Ioo (4 : ℝ) 8) : (wB K).stoppedProfile K := N67_1Fin.compl_stopped (N56_9Fin.twoEnded_of (bare_stopped hK))

theorem hcA (K : ℝ) : ∀ y ∈ (Word.bare.outerSteps K).changes, y = 0 := fun y hy => by
  rw [N65_3Fin.bare_changes] at hy; exact Finset.mem_singleton.1 hy

theorem hcB (K : ℝ) : ∀ y ∈ ((wB K).outerSteps K).changes, y = 0 := fun y hy => by
  by_contra h
  have h1 := (N67_1Fin.outer_compl (K := K) (w := .bare) (y := -y⁻¹) (neg_ne_zero.2 (inv_ne_zero h))).1 (by rw [inv_neg, neg_neg, inv_inv]; exact hy)
  exact neg_ne_zero.2 (inv_ne_zero h) (hcA K _ h1)

/-- **One host, almost surely.** -/
structure Fine (C : Set Sample) (K : ℝ) (ζ : ℕ → ℂ) (E : DiskHost) (g : HField) : Prop where
  a : Host C K .bare (fun j => ivA E (ζ j)) g
  b : Host C K (wB K) (fun j => E.back (ζ j)) (exchangeSigned K g)
  x : ∀ j, stopsExchange K .bare (E.back (ζ j)) g

theorem host_ae {w : Word} (hC : Carrier (dual K) C) (hK : narrow K) (hw : w.stoppedProfile K) {z : ℕ → ℂ} (hz : denseList hWin z) : ∀ᵐ g ∂w.field K, Host C K w z g := by
  have hzH : ∀ i, z i ∈ H := fun i => hz.1 (mem_range_self i)
  have h1 : ∀ᵐ g ∂w.field K, ∀ i, Seat C K w z (-(z i)⁻¹) g := ae_all_iff.2 fun i => seat_ae hC hK hw (N57_2Fin.neg_inv_mem (hzH i)) hz
  filter_upwards [h1, N65_4Fin.rayStep K w hK (N51_3Fin.two_branching hK.1 (N56_9Fin.twoEnded_of hw)) z hz] with g a b
  exact ⟨a, b⟩

theorem dense_view {Φ : SphereMap} {Ψ : ℂ → ℂ} {β : ℂ → ℝ} {c : ℝ} (h : Vw Φ Ψ β c) (hζ : denseList dWin ζ) : denseList hWin fun j => Ψ (ζ j) := by
  refine ⟨by rintro _ ⟨i, rfl⟩; exact h.gb.mapsTo (hζ.1 ⟨i, rfl⟩), fun y hy => ?_⟩
  have hw := h.fb.mapsTo hy
  have h1 := ((h.gd.continuousOn _ hw).mono hζ.1).mem_closure_image (hζ.2 hw)
  rw [h.inv y hy, ← range_comp] at h1
  exact h1

theorem fine_ae (hC : Carrier (dual K) C) (hK : K ∈ Ioo (4 : ℝ) 8) (hE : E.Valid) (hζ : denseList dWin ζ) : ∀ᵐ g ∂Word.bare.field K, Fine C K ζ E g := by
  have hw := bare_stopped hK
  have hB := dense_view (viewB hE) hζ
  have hx : ∀ j, ∀ᵐ g ∂Word.bare.field K, stopsExchange K .bare (E.back (ζ j)) g := fun j =>
    (n67_1 K .bare (E.back (ζ j)) hK hw (hB.1 (mem_range_self j))).2.2.mono fun g h => h.2
  have hl := (n67_1 K .bare (E.back (ζ 0)) hK hw (hB.1 (mem_range_self 0))).2.1
  have h2 : ∀ᵐ g ∂Word.bare.field K, Host C K (wB K) (fun j => E.back (ζ j)) (exchangeSigned K g) :=
    ae_of_ae_map hl.1 (hl.2.symm ▸ host_ae hC hK (wB_stopped hK) hB)
  filter_upwards [host_ae hC hK hw (dense_view (viewA hE) hζ), h2, ae_all_iff.2 hx] with g a b c
  exact ⟨a, b, c⟩

/-- **The links, almost surely.** -/
theorem links_ae {w : Word} {Φ₁ Φ₂ : SphereMap} {Ψ₁ Ψ₂ : ℂ → ℂ} {β₁ β₂ : ℂ → ℝ} {c : ℝ} (hK : 4 < K) (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) (hV : RoundCap V)
    (hne : (V ∩ Metric.ball 0 1).Nonempty) (hζ : ∀ j, ζ j ∈ points dWin) {F : ℂ → ℂ} (hF : EqOn F (Ψ₁ ∘ localCoord Φ₂) H) :
    ∀ᵐ g ∂w.field K, ViewLink K w V ζ Φ₁ Φ₂ Ψ₂ β₁ β₂ F (centeredOut (dual K) g) := by
  have h1 : ∀ s : Side, ∀ᵐ h ∂(w.field K).map (centeredOut (dual K)), _ := fun s => by
    rw [N56_9Fin.out_law]
    exact link_ae (θ := s.θ) (N47_2Fin.dual_flowing hK) (N47_2Fin.outerSteps_valid K w) (h₁.conf h₂ (cap_le hV) (cap_sc hV hne) hF) (low_le h₂ _) (low_le h₁ _)
      (fun j => Ψ₂ (ζ j)) fun j => h₂.gb.mapsTo (hζ j)
  have h2 := fun s => ae_of_ae_map (N56_9Fin.meas_out _).aemeasurable (h1 s)
  filter_upwards [h2 .left, h2 .right] with g a b h₁ hc s j hj
  cases s
  · exact a h₁ hc j hj
  · exact b h₁ hc j hj

/-- **The comparison of two hosts in `V`.** -/
def Cmp (K : ℝ) (V : Set ℂ) (ζ : ℕ → ℂ) (E E' : DiskHost) : Prop :=
  ∃ S S' : Set HField, (∀ᵐ g ∂Word.bare.field K, g ∈ S) ∧ (∀ᵐ g ∂Word.bare.field K, g ∈ S') ∧ ∀ g ∈ S, ∀ g' ∈ S', nrm E K (win V) g = nrm E' K (win V) g' →
    ∀ j, ζ j ∈ V → ∀ s : Side, (E.arm K s (ζ j) g).through (pt '' V)ᶜ = (E'.arm K s (ζ j) g').through (pt '' V)ᶜ

theorem nmem_pt {a : ℂ} (h : a ∉ V) : pt a ∉ pt '' V := fun ⟨p, hp, e⟩ => h ((OnePoint.coe_injective e : p = a) ▸ hp)

/-- The pair of views `A`. -/
theorem two_A {g g' : HField} (hK : 0 < K) (hE : E.Valid) (hE' : E'.Valid) (hV : RoundCap V) (hζ : ∀ j, ζ j ∈ points dWin) (a₁ : E.a ∉ V) (a₂ : E'.a ∉ V) (F : Fine C K ζ E g)
    (F' : Fine C K ζ E' g') (e : nrm E K (win V) g = nrm E' K (win V) g') :
    TwoV C K .bare V ζ (E.f ∘ exchange) (E'.f ∘ exchange) (ivA E) (ivA E') (liA E) (liA E') (-π) g g' (nrm E K (win V) g) :=
  ⟨viewA hE, viewA hE', hV, by rw [endA hE]; exact nmem_pt a₁, by rw [endA hE']; exact nmem_pt a₂, hcA K, hζ, F.a, F'.a, rdA hE hK (cap_le hV) g,
    by rw [e]; exact rdA hE' hK (cap_le hV) g'⟩

/-- The pair of views `B`. -/
theorem two_B {g g' : HField} (hK : 0 < K) (hE : E.Valid) (hE' : E'.Valid) (hV : RoundCap V) (hζ : ∀ j, ζ j ∈ points dWin) (b₁ : E.b ∉ V) (b₂ : E'.b ∉ V) (F : Fine C K ζ E g)
    (F' : Fine C K ζ E' g') (e : nrm E K (win V) g = nrm E' K (win V) g') :
    TwoV C K (wB K) V ζ E.f E'.f E.back E'.back E.α E'.α 0 (exchangeSigned K g) (exchangeSigned K g') (nrm E K (win V) g) :=
  ⟨viewB hE, viewB hE', hV, by rw [hE.chart.1.2.2]; exact nmem_pt b₁, by rw [hE'.chart.1.2.2]; exact nmem_pt b₂, hcB K, hζ, F.b, F'.b, rdB hE hK (cap_le hV) g,
    by rw [e]; exact rdB hE' hK (cap_le hV) g'⟩

theorem low_A {g : HField} (hE : E.Valid) (F : Fine C K ζ E g) (j : ℕ) (s : Side) :
    E.arm K s (ζ j) g = ((stoppedArm K .bare (-(ivA E (ζ j))⁻¹) g s.opp).map exchange).map (E.f ∘ exchange) :=
  armA hE (by have := seat_sub (F.a.seat j) (hcA K) s.opp; rwa [show -(ivA E (ζ j))⁻¹ = E.back (ζ j) from neg_inv_neg_inv _] at this)

theorem aff_eqn {Φ₁ Φ₂ : SphereMap} {Ψ₁ Ψ₂ : ℂ → ℂ} {β₁ β₂ : ℂ → ℝ} {c l τ : ℝ} (h₁ : Vw Φ₁ Ψ₁ β₁ c) (h₂ : Vw Φ₂ Ψ₂ β₂ c) (hl : 0 < l)
    (hΦ : ∀ x ∈ closure half, Φ₁ (mvS l τ x) = Φ₂ x) : EqOn (mv l τ) (Ψ₁ ∘ localCoord Φ₂) H := fun z hz => by
  have h1 := aff_inv h₁ h₂ hl hΦ (h₂.fb.mapsTo hz)
  rw [h₂.inv z hz] at h1; exact h1.symm

variable (hC : Carrier (dual K) C) (hLd : Loaded (dual K) C J Q R) (hK : K ∈ Ioo (4 : ℝ) 8) (hE : E.Valid) (hE' : E'.Valid) (hV : RoundCap V) (hζ : denseList dWin ζ)
include hC hLd hK hE hE' hV hζ

/-- **A cap which does not meet the circle.** -/
theorem cmp_free (hne : (V ∩ Metric.ball 0 1).Nonempty) (a₁ : E.a ∉ V) (a₂ : E'.a ∉ V) (h0 : V ∩ Metric.sphere 0 1 = ∅) : Cmp K V ζ E E' := by
  have hz : ∀ j, ζ j ∈ points dWin := fun j => hζ.1 (mem_range_self j)
  refine ⟨_, _, fine_ae hC hK hE hζ, (fine_ae hC hK hE' hζ).and (links_ae hK.1 (viewA hE) (viewA hE') hV hne hz (fun _ _ => rfl)), fun g F g' F' e j hj s => ?_⟩
  rw [low_A hE F, low_A hE' F'.1]
  exact view_free hK hLd (two_A (by linarith [hK.1]) hE hE' hV hz a₁ a₂ F F'.1 e) F'.2 h0 hj s.opp

/-- **Two hosts with a common end `a`.** -/
theorem cmp_A (hne : (V ∩ Metric.ball 0 1).Nonempty) (a₁ : E.a ∉ V) (b₁ : E.b ∉ V) (b₂ : E'.b ∉ V) (ha : E.a = E'.a) (hs : SameBank E E' V)
    (hc : (V ∩ Metric.sphere 0 1).Nonempty) : Cmp K V ζ E E' := by
  have hz : ∀ j, ζ j ∈ points dWin := fun j => hζ.1 (mem_range_self j)
  have v₁ := viewA hE; have v₂ := viewA hE'
  obtain ⟨l, τ, hl, hΦ⟩ := aff_of v₁ v₂ (by rw [endA hE, endA hE', ha])
  obtain ⟨v₀, hv₀⟩ := hc
  refine ⟨_, _, fine_ae hC hK hE hζ, (fine_ae hC hK hE' hζ).and (links_ae hK.1 v₁ v₂ hV hne hz (aff_eqn v₁ v₂ hl hΦ)), fun g F g' F' e j hj s => ?_⟩
  rw [low_A hE F, low_A hE' F'.1]
  exact view_aff hK hLd (two_A (by linarith [hK.1]) hE hE' hV hz a₁ (ha ▸ a₁) F F'.1 e) hl hΦ F'.2 (beta_eq v₁ v₂ hl hΦ hV hv₀ (lim_A hE hE' hs hv₀))
    (by rw [endB hE]; exact nmem_pt b₁) (by rw [endB hE']; exact nmem_pt b₂) (side_A (side_B hs)) hj s.opp

/-- **Two hosts with a common end `b`.** -/
theorem cmp_B (hne : (V ∩ Metric.ball 0 1).Nonempty) (a₁ : E.a ∉ V) (a₂ : E'.a ∉ V) (b₁ : E.b ∉ V) (hb : E.b = E'.b) (hs : SameBank E E' V)
    (hc : (V ∩ Metric.sphere 0 1).Nonempty) : Cmp K V ζ E E' := by
  have hz : ∀ j, ζ j ∈ points dWin := fun j => hζ.1 (mem_range_self j)
  have v₁ := viewB hE; have v₂ := viewB hE'
  obtain ⟨l, τ, hl, hΦ⟩ := aff_of v₁ v₂ (by rw [hE.chart.1.2.2, hE'.chart.1.2.2, hb])
  obtain ⟨v₀, hv₀⟩ := hc
  have hx := (n67_1 K .bare (E.back (ζ 0)) hK (bare_stopped hK) (v₁.gb.mapsTo (hz 0))).2.1
  have hL : ∀ᵐ g ∂Word.bare.field K, ViewLink K (wB K) V ζ E.f E'.f E'.back E.α E'.α (mv l τ) (centeredOut (dual K) (exchangeSigned K g)) :=
    ae_of_ae_map hx.1 (hx.2.symm ▸ links_ae hK.1 v₁ v₂ hV hne hz (aff_eqn v₁ v₂ hl hΦ))
  refine ⟨_, _, fine_ae hC hK hE hζ, (fine_ae hC hK hE' hζ).and hL, fun g F g' F' e j hj s => ?_⟩
  rw [armB (v₁.gb.mapsTo (hz j)) (F.x j), armB (v₂.gb.mapsTo (hz j)) (F'.1.x j)]
  exact view_aff hK hLd (two_B (by linarith [hK.1]) hE hE' hV hz b₁ (hb ▸ b₁) F F'.1 e) hl hΦ F'.2 (beta_eq v₁ v₂ hl hΦ hV hv₀ (hs v₀ hv₀).2)
    (by rw [hE.chart.1.2.1]; exact nmem_pt a₁) (by rw [hE'.chart.1.2.1]; exact nmem_pt a₂) (side_B hs) hj s

end MoT.Num.N24_8
