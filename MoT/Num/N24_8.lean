import MoT.Num.N24_8Laws
import IGBlueprint.Lib.N78_MxfMea
import IGBlueprint.Lib.N21_2GivenCondDistrib

/-!
# 24.8: comparing two restrictions at a bank

`paper/proof.tex`, lines 12148 to 12437 (label `l:commoncap`). The proof is not the one of the text; 24.7 is not used. The two disks are read in the half-plane with one end at
infinity. Two hosts with a common end differ there by a map `z ↦ l z + τ`, and since an arm is found from the field near it, equal fields in the cap give equal arms up to the exit
(`N24_8Common`). Two hosts with the ends `(a₁, b₁)`, `(a₂, b₂)` are compared through a third one with the ends `(a₁, b₂)` or `(a₂, b₁)`: one of the two has the same bank
(`N24_8Order`, `N24_8Mixed`). If the cap does not meet the circle, the two hosts are compared directly.

Here: `given_fib`, a conditional law given `F` lives on the fibre of `F`; `pick`, almost every value of a restriction is taken at a good sample; `chain`, the comparison
through the third host; and the theorem.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded)

namespace MoT.Num

namespace N24_8

attribute [local instance] LQGMetric.standardBorelSpace_distOn

/-- **A conditional law lives on the fibre.** -/
theorem given_fib {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X} (hF : Measurable F)
    {κ : X → Measure Ω} (hκ : Given P F id κ) {S : Set Ω} (hS : ∀ᵐ ω ∂P, ω ∈ S) : ∀ᵐ x ∂P.map F, IsProbabilityMeasure (κ x) ∧ ∀ᵐ ω ∂κ x, ω ∈ S ∧ F ω = x := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hκ
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  set κ' := h3.mk κ with hκ'
  have hm : Measurable κ' := h3.measurable_mk
  have hT : MeasurableSet {x | κ' x univ = 1} := ((Measure.measurable_coe MeasurableSet.univ).comp hm) (measurableSet_singleton (1 : ℝ≥0∞))
  let Λ : Kernel X Ω := ⟨fun x => if κ' x univ = 1 then κ' x else Measure.dirac ω₀, Measurable.ite hT hm measurable_const⟩
  have hΛ : IsMarkovKernel Λ := ⟨fun x => by
    show IsProbabilityMeasure (if κ' x univ = 1 then κ' x else Measure.dirac ω₀)
    split
    · rename_i h; exact ⟨h⟩
    · infer_instance⟩
  have he : ∀ᵐ x ∂P.map F, κ x = Λ x := by
    filter_upwards [h3.ae_eq_mk, h4] with x a b
    have : κ' x univ = 1 := by rw [hκ', ← a]; exact b.measure_univ
    show κ x = if κ' x univ = 1 then κ' x else _
    rw [ite_eq_left this]; exact a
  have hG : Given P F id Λ := ⟨h1, h2, Λ.measurable.aemeasurable, ae_of_all _ fun x => inferInstance, fun A B hA hB => by
    rw [h5 A B hA hB]
    exact lintegral_congr_ae (ae_restrict_of_ae ((ae_of_ae_map h1 he).mono fun ω hω => by show κ (F ω) B = Λ (F ω) B; rw [hω]))⟩
  have hj := N78_Mxf.joint_of_given hG
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hS)
  have hp : ∀ᵐ q ∂P.map (fun ω => (F ω, id ω)), q.2 ∉ N ∧ F q.2 = q.1 := by
    refine (ae_map_iff (hF.prodMk measurable_id).aemeasurable ((measurable_snd hNm).compl.inter (measurableSet_eq_fun (hF.comp measurable_snd) measurable_fst))).2 ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hN0] with ω hω using ⟨hω, rfl⟩
  rw [hj] at hp
  filter_upwards [Measure.ae_ae_of_ae_compProd hp, he, h4] with x a b c
  refine ⟨c, ?_⟩
  rw [b]
  filter_upwards [a] with ω hω
  exact ⟨by by_contra h; exact hω.1 (hN h), hω.2⟩

/-- **Almost every value is taken at a good sample.** -/
theorem pick {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [MeasurableSpace X] [StandardBorelSpace X] {P : Measure Ω} [IsProbabilityMeasure P] {F : Ω → X}
    (hF : Measurable F) {S : Set Ω} (hS : ∀ᵐ ω ∂P, ω ∈ S) : ∀ᵐ x ∂P.map F, ∃ ω ∈ S, F ω = x := by
  have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  filter_upwards [given_fib hF (N21_2.given_condDistrib hF.aemeasurable measurable_id.aemeasurable) hS] with x h
  have := h.1
  exact h.2.exists

variable {K : ℝ} {V V' : Set ℂ} {ζ : ℕ → ℂ} {E E₁ E₂ : DiskHost} {C : Set Sample}
  {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

theorem restr_meas (hE : E.Valid) (hV : RoundCap V) : Measurable (E.restr K V) :=
  (N27_5.measurable_restrict_window (cap_le hV)).comp (N49_2Fin.field_ext hE.chart.1.1 K hE.lift).1

theorem neg_meas {W : Window} : Measurable fun T : Fld W => -T :=
  N25_2.measurable_fld_iff.2 fun φ => (N25_2.measurable_eval φ).neg

/-- The field in `V` is a function of the field in `V'`. -/
theorem nrm_restr (hV' : RoundCap V') (hVV : V ⊆ V') (g : HField) : nrm E K (win V) g = -restrictField (win V) (E.restr K V' g) := by
  have h : win V ≤ win V' := interior_mono hVV
  unfold nrm DiskHost.restr
  rw [N21_2.restrictField_trans h (cap_le hV')]

/-- The conclusion for the samples `S₁`, `S₂` and the restriction `x`. -/
def Same2 (K : ℝ) (V V' : Set ℂ) (ζ : ℕ → ℂ) (E₁ E₂ : DiskHost) (S₁ S₂ : Set HField) (x : Fld (win V')) : Prop :=
  ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, E₁.restr K V' g₁ = x → E₂.restr K V' g₂ = x → ∀ j, ζ j ∈ V → ∀ s : Side,
    (E₁.arm K s (ζ j) g₁).through (pt '' V)ᶜ = (E₂.arm K s (ζ j) g₂).through (pt '' V)ᶜ

/-- **The comparison through the host `(a₁, b₂)`.** -/
theorem chain (hC : Carrier (dual K) C) (hLd : Loaded (dual K) C J Q R) (hK : K ∈ Ioo (4 : ℝ) 8) (h₁ : E₁.Valid) (h₂ : E₂.Valid) (hV : RoundCap V) (hV' : RoundCap V')
    (hVV : closure V ⊆ V') (hζ : denseList dWin ζ) (hne : (V ∩ Metric.ball 0 1).Nonempty) (hc : (V ∩ Metric.sphere 0 1).Nonempty) (a₁ : E₁.a ∉ V') (b₁ : E₁.b ∉ V')
    (a₂ : E₂.a ∉ V') (b₂ : E₂.b ∉ V') (hs : SameBank E₁ E₂ V') {τ : ℝ} (hf : Fits E₁ E₂.b V' τ) :
    ∃ S₁ S₂ : Set HField, (∀ᵐ g ∂Word.bare.field K, g ∈ S₁) ∧ (∀ᵐ g ∂Word.bare.field K, g ∈ S₂) ∧ ∀ᵐ x ∂E₁.restrLaw K V', Same2 K V V' ζ E₁ E₂ S₁ S₂ x := by
  have hP : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K .bare
  have hVV' : V ⊆ V' := subset_closure.trans hVV
  have hsub : V ∩ Metric.sphere 0 1 ⊆ V' ∩ Metric.sphere 0 1 := inter_subset_inter_left _ hVV'
  set E₃ := mid E₁ E₂.b τ with hE₃
  have h₃ : E₃.Valid := mid_valid h₁ hf.1
  have s13 : SameBank E₁ E₃ V' := mid_bank h₁ hf (side_B hs)
  have s32 : SameBank E₃ E₂ V' := bank_trans h₁ s13 hs
  obtain ⟨S₁, T, m1, m2, H1⟩ := cmp_A hC hLd hK h₁ h₃ hV hζ hne (fun h => a₁ (hVV' h)) (fun h => b₁ (hVV' h)) (fun h => b₂ (hVV' h)) rfl (fun v hv => s13 v (hsub hv)) hc
  obtain ⟨T', S₂, m3, m4, H2⟩ := cmp_B hC hLd hK h₃ h₂ hV hζ hne (fun h => a₁ (hVV' h)) (fun h => a₂ (hVV' h)) (fun h => b₂ (hVV' h)) rfl (fun v hv => s32 v (hsub hv)) hc
  refine ⟨S₁, S₂, m1, m4, ?_⟩
  have mN : ∀ {E : DiskHost}, E.Valid → Measurable (nrm E K (win V)) := fun hE => neg_meas.comp (restr_meas hE hV)
  have p3 : ∀ᵐ y ∂(Word.bare.field K).map (nrm E₃ K (win V)), ∃ g ∈ T ∩ T', nrm E₃ K (win V) g = y := pick (mN h₃) (m2.and m3)
  have p1 := (ac_A h₁ h₃ (by linarith [hK.1]) hV hV' hVV hne a₁ rfl s13 (hc.mono hsub)).ae_le p3
  have mr : Measurable fun x : Fld (win V') => -restrictField (win V) x := neg_meas.comp (N27_5.measurable_restrict_window (interior_mono hVV'))
  have e1 : (Word.bare.field K).map (nrm E₁ K (win V)) = (E₁.restrLaw K V').map fun x => -restrictField (win V) x := by
    show _ = ((Word.bare.field K).map _).map _
    rw [Measure.map_map mr (restr_meas h₁ hV')]
    congr 1; funext g; exact nrm_restr hV' hVV' g
  rw [e1] at p1
  filter_upwards [ae_of_ae_map mr.aemeasurable p1] with x ⟨g₃, hg₃, e₃⟩ g₁ hg₁ g₂ hg₂ e₁ e₂ j hj s
  rw [H1 g₁ hg₁ g₃ hg₃.1 (by rw [e₃, nrm_restr hV' hVV', e₁]) j hj s, H2 g₃ hg₃.2 g₂ hg₂ (by rw [e₃, nrm_restr hV' hVV', e₂]) j hj s]

end N24_8

open N24_8

/-- **24.8.** `K = 16/γ² ∈ (4, 8)`. `V ⋐ V'` are round caps, `E₁`, `E₂` two disks with ordered ends outside a buffer of `V'` and with the same bank on `V'`; `z` a countable list of
seeds in `V`. Let `ν` be absolutely continuous with respect to both laws of the restriction of the field to `V' ∩ 𝔻`, and `κ₁`, `κ₂` the conditional laws of the whole
data given the restriction. For a restriction sampled from `ν` with independent completions, almost surely, for all seeds and both colours, the two directed arms agree
up to the first exit from `V` or to the matching attachment, whichever is first. (`through` stops at the first exit or else at the end of the arm. If one arm
attaches before it leaves `V`, the equality says that the other one attaches there too, at the same point of the same directed bank.) -/
theorem n24_8 (K : ℝ) (hK : K ∈ Ioo (4 : ℝ) 8) (V V' : Set ℂ) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V')
    (E₁ E₂ : DiskHost) (h₁ : EndsOff E₁ V') (h₂ : EndsOff E₂ V') (hE : SameBank E₁ E₂ V') (z : ℕ → ℂ) (hz : ∀ i, z i ∈ V ∩ Metric.ball 0 1)
    (ν : Measure (Fld (win V'))) [IsProbabilityMeasure ν] (hν₁ : ν ≪ E₁.restrLaw K V') (hν₂ : ν ≪ E₂.restrLaw K V')
    (κ₁ κ₂ : Fld (win V') → Measure HField) (hκ₁ : Given (Word.bare.field K) (E₁.restr K V') id κ₁) (hκ₂ : Given (Word.bare.field K) (E₂.restr K V') id κ₂) :
    ∀ᵐ x ∂ν, ∀ᵐ g ∂(κ₁ x).prod (κ₂ x), ∀ (i : ℕ) (s : Side),
      (E₁.arm K s (z i) g.1).through (pt '' V)ᶜ = (E₂.arm K s (z i) g.2).through (pt '' V)ᶜ := by
  have hP : IsProbabilityMeasure (Word.bare.field K) := N7_1F.isProb_word K .bare
  have hVV' : V ⊆ V' := subset_closure.trans hVV
  have hne : (V ∩ Metric.ball 0 1).Nonempty := ⟨z 0, hz 0⟩
  -- a dense list of seeds which contains the given ones
  obtain ⟨d, hd⟩ := N43_1Fin.exists_dense dWin (by rw [dpts]; exact ⟨0, Metric.mem_ball_self one_pos⟩)
  set ζ : ℕ → ℂ := fun n => if Even n then z (n / 2) else d (n / 2) with hζd
  have hζz : ∀ i, ζ (2 * i) = z i := fun i => by
    show (if Even (2 * i) then z (2 * i / 2) else _) = _
    rw [ite_eq_left (even_two_mul i), Nat.mul_div_cancel_left i two_pos]
  have hζ : denseList dWin ζ := by
    refine ⟨?_, hd.2.trans (closure_mono ?_)⟩
    · rintro _ ⟨n, rfl⟩
      show (if Even n then z (n / 2) else d (n / 2)) ∈ _
      split
      · rw [dpts]; exact (hz _).2
      · exact hd.1 (mem_range_self _)
    · rintro _ ⟨n, rfl⟩
      refine ⟨2 * n + 1, ?_⟩
      show (if Even (2 * n + 1) then _ else d ((2 * n + 1) / 2)) = _
      rw [ite_eq_right (Nat.not_even_iff_odd.2 (odd_two_mul_add_one n))]
      congr 1; omega
  obtain ⟨C, hC, J, Q, R, hLd⟩ := N59_1Fin.exists_loaded (N47_2Fin.dual_flowing hK.1).1
  have a₁ : E₁.a ∉ V' := fun h => h₁.2.1 (subset_closure h)
  have b₁ : E₁.b ∉ V' := fun h => h₁.2.2 (subset_closure h)
  have a₂ : E₂.a ∉ V' := fun h => h₂.2.1 (subset_closure h)
  have b₂ : E₂.b ∉ V' := fun h => h₂.2.2 (subset_closure h)
  -- the comparison of samples
  have key : ∃ S₁ S₂ : Set HField, (∀ᵐ g ∂Word.bare.field K, g ∈ S₁) ∧ (∀ᵐ g ∂Word.bare.field K, g ∈ S₂) ∧ ∀ᵐ x ∂ν, Same2 K V V' ζ E₁ E₂ S₁ S₂ x := by
    rcases (V ∩ Metric.sphere 0 1).eq_empty_or_nonempty with h0 | hc
    · obtain ⟨S₁, S₂, m1, m2, H1⟩ := cmp_free hC hLd hK h₁.1 h₂.1 hV hζ hne (fun h => a₁ (hVV' h)) (fun h => a₂ (hVV' h)) h0
      refine ⟨S₁, S₂, m1, m2, ae_of_all _ fun x g₁ hg₁ g₂ hg₂ e₁ e₂ => H1 g₁ hg₁ g₂ hg₂ ?_⟩
      rw [nrm_restr hV' hVV', nrm_restr hV' hVV', e₁, e₂]
    · rcases order_or h₁.1 h₂.1 hV' a₁ b₁ a₂ b₂ (side_B hE) (hc.mono (inter_subset_inter_left _ hVV')) with ⟨τ, hf⟩ | ⟨τ, hf⟩
      · obtain ⟨S₁, S₂, m1, m2, H1⟩ := chain hC hLd hK h₁.1 h₂.1 hV hV' hVV hζ hne hc a₁ b₁ a₂ b₂ hE hf
        exact ⟨S₁, S₂, m1, m2, hν₁.ae_le H1⟩
      · obtain ⟨S₂, S₁, m2, m1, H1⟩ := chain hC hLd hK h₂.1 h₁.1 hV hV' hVV hζ hne hc a₂ b₂ a₁ b₁ (bank_symm hE) hf
        exact ⟨S₁, S₂, m1, m2, Filter.Eventually.mono (hν₂.ae_le H1) fun x hx g₁ hg₁ g₂ hg₂ e₁ e₂ j hj s => (hx g₂ hg₂ g₁ hg₁ e₂ e₁ j hj s).symm⟩
  obtain ⟨S₁, S₂, m1, m2, H1⟩ := key
  filter_upwards [H1, hν₁.ae_le (given_fib (restr_meas h₁.1 hV') hκ₁ m1), hν₂.ae_le (given_fib (restr_meas h₂.1 hV') hκ₂ m2)] with x hx f1 f2
  have := f1.1
  have := f2.1
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae f1.2, Measure.quasiMeasurePreserving_snd.ae f2.2] with g g1 g2 i s
  have := hx g.1 g1.1 g.2 g2.1 g1.2 g2.2 (2 * i) (by rw [hζz]; exact (hz i).1) s
  rwa [hζz] at this

end MoT.Num
