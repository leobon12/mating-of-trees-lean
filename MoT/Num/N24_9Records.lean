import MoT.Num.N24_9Between
import MoT.Num.N24_8
import MoT.Num.N24_9Def

/-!
# 24.9: the records of two samples with the same restriction

`exists_list`: a dense list of distinct seeds which contains the given ones. `whole_ae`: almost every sample of a disk with two ends is good. `key`: the comparison of the arms in the proof of 24.8.
`records_same`: for almost every restriction, all good samples of the two disks with this restriction have the same records.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical
open IGBlueprint.Lib.N62_8Fin (Sample Carrier)
open IGBlueprint.Lib.N59_1Fin (Loaded)

namespace MoT.Num.N24_9

open MoT.Num.N24_8

variable {K : ℝ} {V V' : Set ℂ} {ζ z : ℕ → ℂ} {E E₁ E₂ : DiskHost} {C : Set Sample}

/-- **A dense list of distinct seeds.** -/
theorem exists_list (hz : ∀ i, z i ∈ Metric.ball (0 : ℂ) 1) : ∃ ζ : ℕ → ℂ, denseList dWin ζ ∧ Function.Injective ζ ∧ ∀ i, ∃ a, ζ a = z i := by
  obtain ⟨d, hd⟩ := N43_1Fin.exists_dense dWin (by rw [dpts]; exact ⟨0, Metric.mem_ball_self one_pos⟩)
  set S : Set ℂ := range z ∪ range d with hS
  have hc : S.Countable := (countable_range z).union (countable_range d)
  have hi : S.Infinite := fun hf => by
    have h1 : points dWin ⊆ S := hd.2.trans ((closure_mono subset_union_right).trans hf.isClosed.closure_eq.subset)
    rw [dpts] at h1
    exact (infinite_of_mem_nhds (0 : ℂ) (Metric.ball_mem_nhds 0 one_pos)) (hf.subset h1)
  have := hi.to_subtype
  have := hc.to_subtype
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := ℕ) (β := S)
  refine ⟨fun n => (e n : ℂ), ⟨?_, hd.2.trans (closure_mono ?_)⟩, Subtype.val_injective.comp e.injective, fun i => ?_⟩
  · rintro _ ⟨n, rfl⟩
    rcases (e n).2 with ⟨i, h⟩ | h
    · show (e n : ℂ) ∈ _; rw [← h, dpts]; exact hz i
    · exact hd.1 h
  · rintro _ ⟨n, rfl⟩
    exact ⟨e.symm ⟨d n, Or.inr ⟨n, rfl⟩⟩, by simp⟩
  · exact ⟨e.symm ⟨z i, Or.inl ⟨i, rfl⟩⟩, by simp⟩

/-- **Almost every sample is good**, for each disk with two ends. -/
theorem whole_ae (hC : Carrier (dual K) C) (hK : K ∈ Ioo (4 : ℝ) 8) (hE : E.Valid) (hζ : denseList dWin ζ) (hi : Function.Injective ζ) :
    ∀ᵐ g ∂Word.bare.field K, Whole C K (fun j => E.back (ζ j)) g := by
  have v := viewB hE
  have hd : ∀ j, ζ j ∈ points dWin := fun j => hζ.1 (mem_range_self j)
  have hu : inHalf fun j => E.back (ζ j) := ⟨dense_view v hζ, fun a b h => hi (v.gb.injOn (hd a) (hd b) h)⟩
  have h1 : ∀ᵐ g ∂Word.bare.field K, ∀ q : ℚ, q ≠ 0 → (plainFill K g).visits (realPt q) = 1 := by
    rw [ae_all_iff]; intro q
    by_cases hq : q = 0
    · exact ae_of_all _ fun g h => (h hq).elim
    · filter_upwards [MoT.Pf.S19_N19_8fo.once_narrow K hK.1 hK.2 q (by exact_mod_cast hq)] with g h _ using h
  filter_upwards [smp_ae hK hu, fine_ae hC hK hE hζ, N68_2Fin.ray_rule (w := .bare) hK fun j => N57_2Fin.neg_inv_mem (hu.1.1 (mem_range_self j)), h1] with g a b c d
  exact ⟨a, b.a, c, d⟩

/-- **The images as sets of the sphere.** -/
theorem image_pt (hE : E.Valid) (hζ : denseList dWin ζ) {g : HField} (W : Smp K (fun j => E.back (ζ j)) g) (i j : ℕ) :
    pt '' E.image K (ζ i) (ζ j) g = E.f '' ((plainFill K g).run '' uIcc (tm K (E.back (ζ i)) g) (tm K (E.back (ζ j)) g)) := by
  have v := viewB hE
  have h := W.fill_img v.ext.2 v.inj i j
  simp only [v.up (hζ.1 (mem_range_self i)), v.up (hζ.1 (mem_range_self j))] at h
  have h2 : E.image K (ζ i) (ζ j) g = pt ⁻¹' (E.f '' ((plainFill K g).run '' uIcc (tm K (E.back (ζ i)) g) (tm K (E.back (ζ j)) g))) := congrArg (fun S : Set Sph => pt ⁻¹' S) h
  rw [h2]
  refine image_preimage_eq_of_subset ?_
  rintro _ ⟨x, hx, rfl⟩
  have h1 : x ∈ closure half := by
    have h3 : x ∈ (plainFill K g).trace := image_mono (uIcc_subset_Icc (Smp.tm_mem (u := fun j => E.back (ζ j)) i) (Smp.tm_mem (u := fun j => E.back (ζ j)) j)) hx
    exact W.shape.2.2.2.1 ▸ h3
  obtain ⟨p, -, e⟩ := v.disk h1
  exact ⟨p, e⟩

/-- **The comparison of the arms** in the proof of 24.8: for almost every restriction, any two good samples of the two disks with this restriction have the same arms up to the exit from `V`, for all seeds of the
list in `V` (`Same2`). -/
theorem key (hK : K ∈ Ioo (4 : ℝ) 8) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V') (h₁ : EndsOff E₁ V') (h₂ : EndsOff E₂ V') (hE : SameBank E₁ E₂ V')
    (hne : (V ∩ Metric.ball 0 1).Nonempty) (hζ : denseList dWin ζ) {ν : Measure (Fld (win V'))} (hν₁ : ν ≪ E₁.restrLaw K V') (hν₂ : ν ≪ E₂.restrLaw K V')
    {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
    {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}
    (hC : Carrier (dual K) C) (hLd : Loaded (dual K) C J Q R) :
    ∃ S₁ S₂ : Set HField, (∀ᵐ g ∂Word.bare.field K, g ∈ S₁) ∧ (∀ᵐ g ∂Word.bare.field K, g ∈ S₂) ∧ ∀ᵐ x ∂ν, Same2 K V V' ζ E₁ E₂ S₁ S₂ x := by
  have hVV' : V ⊆ V' := subset_closure.trans hVV
  have a₁ : E₁.a ∉ V' := fun h => h₁.2.1 (subset_closure h)
  have b₁ : E₁.b ∉ V' := fun h => h₁.2.2 (subset_closure h)
  have a₂ : E₂.a ∉ V' := fun h => h₂.2.1 (subset_closure h)
  have b₂ : E₂.b ∉ V' := fun h => h₂.2.2 (subset_closure h)
  rcases (V ∩ Metric.sphere 0 1).eq_empty_or_nonempty with h0 | hc
  · obtain ⟨S₁, S₂, m1, m2, H1⟩ := cmp_free hC hLd hK h₁.1 h₂.1 hV hζ hne (fun h => a₁ (hVV' h)) (fun h => a₂ (hVV' h)) h0
    refine ⟨S₁, S₂, m1, m2, ae_of_all _ fun x g₁ hg₁ g₂ hg₂ e₁ e₂ => H1 g₁ hg₁ g₂ hg₂ ?_⟩
    rw [nrm_restr hV' hVV', nrm_restr hV' hVV', e₁, e₂]
  · rcases order_or h₁.1 h₂.1 hV' a₁ b₁ a₂ b₂ (side_B hE) (hc.mono (inter_subset_inter_left _ hVV')) with ⟨τ, hf⟩ | ⟨τ, hf⟩
    · obtain ⟨S₁, S₂, m1, m2, H1⟩ := chain hC hLd hK h₁.1 h₂.1 hV hV' hVV hζ hne hc a₁ b₁ a₂ b₂ hE hf
      exact ⟨S₁, S₂, m1, m2, hν₁.ae_le H1⟩
    · obtain ⟨S₂, S₁, m2, m1, H1⟩ := chain hC hLd hK h₂.1 h₁.1 hV hV' hVV hζ hne hc a₂ b₂ a₁ b₁ (bank_symm hE) hf
      exact ⟨S₁, S₂, m1, m2, Filter.Eventually.mono (hν₂.ae_le H1) fun x hx g₁ hg₁ g₂ hg₂ e₁ e₂ j hj s => (hx g₂ hg₂ g₁ hg₁ e₂ e₁ j hj s).symm⟩

variable {i j : ℕ} {g₁ g₂ : HField}
  {J : ∀ i : N62_4.DiskRadii, Word × Fld (N62_4.diskRadiiNest i).middle.inside → Curve}
  {Q : N62_4.DiskRadii → (ℕ → ℝ) × Curve → Curve} {R : ∀ i : N62_4.DiskRadii, (ℕ → ℝ) × HField → Fld (N62_4.diskRadiiNest i).middle.inside}

/-- The end `b` is not in the cap. -/
theorem end_off (hVV : closure V ⊆ V') (h : EndsOff E V') : E.f pole ∉ pt '' V := by
  rw [h.1.chart.1.2.2]; exact nmem_pt fun h' => h.2.2 (subset_closure (hVV (subset_closure h')))

/-- The equality of the images, if the first one is in the cap. -/
theorem image_sub (hK : K ∈ Ioo (4 : ℝ) 8) (hV : RoundCap V) (hVV : closure V ⊆ V') (h₁ : EndsOff E₁ V') (h₂ : EndsOff E₂ V') (hLd : Loaded (dual K) C J Q R)
    (hζ : denseList dWin ζ) (W₁ : Whole C K (fun j => E₁.back (ζ j)) g₁) (W₂ : Whole C K (fun j => E₂.back (ζ j)) g₂) (hij : i ≠ j)
    (hi : ∀ s, (E₁.arm K s (ζ i) g₁).through (pt '' V)ᶜ = (E₂.arm K s (ζ i) g₂).through (pt '' V)ᶜ)
    (hj : ∀ s, (E₁.arm K s (ζ j) g₁).through (pt '' V)ᶜ = (E₂.arm K s (ζ j) g₂).through (pt '' V)ᶜ) (h : E₁.image K (ζ i) (ζ j) g₁ ⊆ V) :
    E₁.image K (ζ i) (ζ j) g₁ = E₂.image K (ζ i) (ζ j) g₂ := by
  have hd : ∀ j, ζ j ∈ points dWin := fun j => hζ.1 (mem_range_self j)
  have v₁ := viewB h₁.1; have v₂ := viewB h₂.1
  have opp : ∀ s : Side, s.opp.opp = s := fun s => by cases s <;> rfl
  have low : ∀ (E : DiskHost) (l : ℕ) (g : HField) (s : Side), E.arm K s.opp (ζ l) g = (stoppedArm K .bare (E.back (ζ l)) g s).map E.f := fun E l g s => by
    show (stoppedArm K .bare (E.back (ζ l)) g s.opp.opp).map E.f = _
    rw [opp]
  apply image_injective.2 OnePoint.coe_injective
  have h' := image_mono (f := pt) h
  rw [image_pt h₁.1 hζ W₁.smp] at h'
  refine (image_pt h₁.1 hζ W₁.smp i j).trans (Eq.trans ?_ (image_pt h₂.1 hζ W₂.smp i j).symm)
  exact image_same (u := fun j => E₁.back (ζ j)) (u' := fun j => E₂.back (ζ j)) v₁ v₂ hV (end_off hVV h₁) (end_off hVV h₂) W₁ W₂ (N47_2Fin.dual_flowing hK.1) hLd
    (fun l => (v₁.up (hd l)).trans (v₂.up (hd l)).symm) hij h'
    (fun s => by have := hi s.opp; rwa [low, low] at this) fun s => by have := hj s.opp; rwa [low, low] at this

/-- If each image in the cap is equal to the other image, the records are equal. -/
theorem rec_eq {z z' : ℂ} (c1 : E₁.image K z z' g₁ ⊆ V → E₁.image K z z' g₁ = E₂.image K z z' g₂) (c2 : E₂.image K z z' g₂ ⊆ V → E₂.image K z z' g₂ = E₁.image K z z' g₁) :
    E₁.record K V z z' g₁ = E₂.record K V z z' g₂ := by
  unfold DiskHost.record
  by_cases h : E₁.image K z z' g₁ ⊆ V
  · rw [← c1 h]
  · rw [ite_eq_right h, ite_eq_right fun h' => h (c2 h' ▸ h')]

/-- **The records of two samples.** There are two sets of full measure of good samples; for almost every restriction `x`, a good sample of the first disk and a good sample of the second one with this restriction have the same records, for all pairs of
distinct seeds in `V`. -/
theorem records_same (hK : K ∈ Ioo (4 : ℝ) 8) (hV : RoundCap V) (hV' : RoundCap V') (hVV : closure V ⊆ V') (h₁ : EndsOff E₁ V') (h₂ : EndsOff E₂ V') (hE : SameBank E₁ E₂ V')
    (hne : (V ∩ Metric.ball 0 1).Nonempty) (hζ : denseList dWin ζ) (hi : Function.Injective ζ) {ν : Measure (Fld (win V'))} (hν₁ : ν ≪ E₁.restrLaw K V') (hν₂ : ν ≪ E₂.restrLaw K V') :
    ∃ S₁ S₂ : Set HField, (∀ᵐ g ∂Word.bare.field K, g ∈ S₁) ∧ (∀ᵐ g ∂Word.bare.field K, g ∈ S₂) ∧ ∀ᵐ x ∂ν, ∀ g₁ ∈ S₁, ∀ g₂ ∈ S₂, E₁.restr K V' g₁ = x → E₂.restr K V' g₂ = x →
      ∀ i j, i ≠ j → ζ i ∈ V → ζ j ∈ V → E₁.record K V (ζ i) (ζ j) g₁ = E₂.record K V (ζ i) (ζ j) g₂ := by
  have hk := N47_2Fin.dual_flowing hK.1
  obtain ⟨C, hC, J, Q, R, hLd⟩ := N59_1Fin.exists_loaded hk.1
  obtain ⟨S₁, S₂, m1, m2, H⟩ := key hK hV hV' hVV h₁ h₂ hE hne hζ hν₁ hν₂ hC hLd
  refine ⟨S₁ ∩ {g | Whole C K (fun j => E₁.back (ζ j)) g}, S₂ ∩ {g | Whole C K (fun j => E₂.back (ζ j)) g}, m1.and (whole_ae hC hK h₁.1 hζ hi), m2.and (whole_ae hC hK h₂.1 hζ hi), ?_⟩
  filter_upwards [H] with x hx g₁ hg₁ g₂ hg₂ e₁ e₂ i j hij iV jV
  have T : ∀ l, ζ l ∈ V → ∀ s : Side, (E₁.arm K s (ζ l) g₁).through (pt '' V)ᶜ = (E₂.arm K s (ζ l) g₂).through (pt '' V)ᶜ := hx g₁ hg₁.1 g₂ hg₂.1 e₁ e₂
  exact rec_eq (image_sub hK hV hVV h₁ h₂ hLd hζ hg₁.2 hg₂.2 hij (T i iV) (T j jV))
    (image_sub hK hV hVV h₂ h₁ hLd hζ hg₂.2 hg₁.2 hij (fun s => (T i iV s).symm) fun s => (T j jV s).symm)

end MoT.Num.N24_9
