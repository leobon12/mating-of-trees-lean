import MoT.S24N1DB
import MoT.Sk24Def
import MoT.SGAP
import MoT.Pf.S02_B7

/-!
# 24.N1b2, part C: the counts of the areas of the beads and the local time

The entries of a list with the properties `Lists` are the gaps of the records; so the number of beads of area larger than `δ` before a bead is, up to one,
the number of gaps longer than `δ` up to its closing time, and `GapClock` gives its order `δ^{-β}` with the local time as the factor (`counts`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S24N1D

open MoT.Lev MoT.Sk24
open S05M5 (eq_some len)

variable {X : Type} {γ : ℝ}

/-- `r` lists the same beads as `ρ`, in the same order, and `D` is their area. -/
structure Mirror (γ : ℝ) (D : X → ℝ≥0∞) (r : RawChain X) (ρ : RawChain (Dec hWin 1)) : Prop where
  occ : ∀ n, (r n).isSome ↔ (ρ n).isSome
  order : ∀ n m, (r n).isSome → (r m).isSome → (lab r n < lab r m ↔ lab ρ n < lab ρ m)
  size : ∀ n s p, ρ n = Option.some (s, p) → len D r n = qArea γ p.1 univ

theorem counts {F : Set ℝ≥0} {ℓ : ℝ≥0 → ℝ≥0} {z : ℝ≥0 → ℝ × ℝ} {β : ℝ} (hβ : 0 < β ∧ β < 1) (hC : IsClock F ℓ) (h0 : (0 : ℝ≥0) ∈ F)
    (hG : GapClock β F ℓ) {ρ : RawChain (Dec hWin 1)} (hL : Lists γ ℓ z ρ) {D : X → ℝ≥0∞} {r : RawChain X} (hM : Mirror γ D r ρ) {n : ℕ}
    (hn : (ρ n).isSome) :
    (∀ ε, 0 < ε → (big D r n ε).Finite) ∧
      Tendsto (fun ε : ℝ => ε ^ β * (big D r n ε).ncard) (𝓝[>] 0) (𝓝 (lab ρ n / Real.Gamma (1 - β))) := by
  obtain ⟨hs0, hs⟩ := hL.label n hn
  let v : ℕ → ℝ≥0 := fun i => (lab ρ i).toNNReal
  have hv : ∀ i, (ρ i).isSome → ((v i : ℝ≥0) : ℝ) = lab ρ i := fun i hi => Real.coe_toNNReal _ (hL.label i hi).1.le
  let φ : ℕ → ℝ≥0 × ℝ≥0 := fun i => (invL ℓ (v i), invR ℓ (v i))
  set T := invR ℓ (v n)
  have hR : ∀ w, ℓ (invR ℓ w) = w := Pf.S02_B7.clock_invR hC
  let G : ℝ → Set (ℝ≥0 × ℝ≥0) := fun ε => {g | IsGap F g.1 g.2 ∧ g.2 ≤ T ∧ ε < (g.2 : ℝ) - g.1}
  have hGf : ∀ ε, 0 < ε → (G ε).Finite := fun ε hε => Pf.S02_B7.finite_long_gaps F hε T
  have hgap : ∀ i, (ρ i).isSome → IsGap F (φ i).1 (φ i).2 := fun i hi => by
    refine (SGAP.isGap_iff hC h0 _ _).2 ⟨?_, ?_, ?_⟩
    · show ℓ (invR ℓ (v i)) ∈ _; rw [hR]; exact (hL.label i hi).2
    · show invL ℓ (v i) = invL ℓ (ℓ (invR ℓ (v i))); rw [hR]
    · show invR ℓ (v i) = invR ℓ (ℓ (invR ℓ (v i))); rw [hR]
  have hsome : ∀ i ε, i ∈ big D r n ε → (r i).isSome := fun i ε hi => isSome_of_len hi.2
  have hsz : ∀ i, (ρ i).isSome → ∀ ε : ℝ, 0 < ε → (ENNReal.ofReal ε < len D r i ↔ ε < ((φ i).2 : ℝ) - (φ i).1) := fun i hi ε hε => by
    obtain ⟨⟨s, p⟩, e⟩ := Option.isSome_iff_exists.1 hi
    have hle : (φ i).1 ≤ (φ i).2 := (hgap i hi).lt.le
    have es : lab ρ i = s := by simp [lab, e]
    have ea : len D r i = ((φ i).2 - (φ i).1 : ℝ≥0) := by
      rw [hM.size i s p e, hL.area i s p e]
      show _ = ((invR ℓ (lab ρ i).toNNReal - invL ℓ (lab ρ i).toNNReal : ℝ≥0) : ℝ≥0∞)
      rw [es]
    rw [ea, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hε.le, NNReal.coe_sub hle]
  have hinj : InjOn φ {i | (ρ i).isSome} := fun i hi j hj h => by
    have h1 : v i = v j := by rw [← hR (v i), ← hR (v j)]; exact congrArg ℓ (congrArg Prod.snd h)
    exact (hL.each _ (hL.label i hi).2).unique ⟨hi, (hv i hi).symm⟩ ⟨hj, by rw [← hv j hj]; exact congrArg _ h1.symm⟩
  have hsub : ∀ ε, 0 < ε → φ '' big D r n ε ⊆ G ε := by
    rintro ε hε _ ⟨i, hi, rfl⟩
    have h1 := (hM.occ i).1 (hsome i ε hi)
    refine ⟨hgap i h1, Pf.S02_B7.invR_mono hC ?_, (hsz i h1 ε hε).1 hi.2⟩
    exact Real.toNNReal_le_toNNReal ((hM.order i n (hsome i ε hi) ((hM.occ n).2 hn)).1 hi.1).le
  have hsup : ∀ ε, 0 < ε → G ε ⊆ insert (φ n) (φ '' big D r n ε) := by
    rintro ε hε g ⟨g1, g2, g3⟩
    obtain ⟨a1, a2, a3⟩ := (SGAP.isGap_iff hC h0 _ _).1 g1
    obtain ⟨i, ⟨b1, b2⟩, -⟩ := hL.each _ a1
    have b3 : v i = ℓ g.2 := by show (lab ρ i).toNNReal = _; rw [b2, Real.toNNReal_coe]
    have b4 : φ i = g := Prod.ext (by show invL ℓ (v i) = _; rw [b3]; exact a2.symm) (by show invR ℓ (v i) = _; rw [b3]; exact a3.symm)
    have b5 : ℓ g.2 ≤ v n := by rw [← hR (v n)]; exact hC.mono g2
    have b6 : lab ρ i ≤ lab ρ n := by rw [← hv i b1, ← hv n hn, b3]; exact_mod_cast b5
    rcases b6.lt_or_eq with h | h
    · refine Or.inr ⟨i, ⟨(hM.order i n ((hM.occ i).2 b1) ((hM.occ n).2 hn)).2 h, (hsz i b1 ε hε).2 ?_⟩, b4⟩
      rw [b4]; exact g3
    · refine Or.inl ?_
      rw [← b4]
      show (invL ℓ (lab ρ i).toNNReal, invR ℓ (lab ρ i).toNNReal) = _
      rw [h]
  have hi' : ∀ ε, InjOn φ (big D r n ε) := fun ε => hinj.mono fun i hi => (hM.occ i).1 (hsome i ε hi)
  have hf : ∀ ε, 0 < ε → (big D r n ε).Finite := fun ε hε => ((hGf ε hε).subset (hsub ε hε)).of_finite_image (hi' ε)
  refine ⟨hf, ?_⟩
  have c1 : ∀ ε, 0 < ε → ((big D r n ε).ncard : ℝ) ≤ gapCount F ε T := fun ε hε => by
    have := ncard_le_ncard (hsub ε hε) (hGf ε hε)
    rw [(hi' ε).ncard_image] at this
    exact_mod_cast this
  have c2 : ∀ ε, 0 < ε → (gapCount F ε T : ℝ) ≤ (big D r n ε).ncard + 1 := fun ε hε => by
    have h1 := ncard_le_ncard (hsup ε hε) (((hf ε hε).image φ).insert _)
    have h2 := h1.trans (ncard_insert_le _ _)
    rw [(hi' ε).ncard_image] at h2
    exact_mod_cast h2
  have hΓ : 0 < Real.Gamma (1 - β) := Real.Gamma_pos_of_pos (by linarith [hβ.2])
  have t1 : Tendsto (fun δ : ℝ => δ ^ β * gapCount F δ T) (𝓝[>] 0) (𝓝 (lab ρ n / Real.Gamma (1 - β))) := by
    have h1 := ((tendstoLocallyUniformlyOn_univ.2 hG).tendsto_at (mem_univ T)).div_const (Real.Gamma (1 - β))
    rw [show ((ℓ T : ℝ≥0) : ℝ) = lab ρ n by rw [hR, hv n hn]] at h1
    refine h1.congr fun δ => ?_
    field_simp
  have t2 : Tendsto (fun δ : ℝ => δ ^ β) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 β (Or.inr hβ.1.le)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rwa [Real.zero_rpow hβ.1.ne'] at this
  have t3 := t1.sub t2
  rw [sub_zero] at t3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t3 t1 ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have := mul_le_mul_of_nonneg_left (c2 ε hε) (Real.rpow_nonneg (le_of_lt hε) β)
    linarith
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    exact mul_le_mul_of_nonneg_left (c1 ε hε) (Real.rpow_nonneg (le_of_lt hε) β)

/-- For the index one there are no gaps. -/
theorem no_gaps {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {𝓕 : Filtration ℝ≥0 mΩ} {F : Ω → Set ℝ≥0}
    {Z : ℝ≥0 → Ω → ℝ × ℝ} {ℓ : ℝ≥0 → Ω → ℝ≥0} (hℓ : IsLocalTime 𝓕 F Z 1 ℓ P) : ∀ᵐ x ∂P, gapLabels (path ℓ x) = ∅ := by
  filter_upwards [hℓ.clock, ae_all_iff.2 fun q : ℚ => Pf.S02_B6b.ae_invR_one hℓ (q : ℝ).toNNReal] with x hC hq
  refine eq_empty_of_forall_notMem fun s hs => ?_
  have hs : invL (path ℓ x) s < invR (path ℓ x) s := hs
  have h1 : invR (path ℓ x) s ≤ s := le_of_forall_gt_imp_ge_of_dense fun u hu => by
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (s : ℝ) < u from hu)
    have q0 : (0 : ℝ) ≤ q := s.2.trans q1.le
    refine (Pf.S02_B7.invR_mono hC (show s ≤ (q : ℝ).toNNReal from ?_)).trans ((hq q).le.trans ?_)
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q0]; exact q1.le
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q0]; exact q2.le
  have h2 : s ≤ invL (path ℓ x) s := by
    obtain ⟨t, ht⟩ := (hC.top.eventually_ge_atTop s).exists
    refine le_csInf ⟨t, ht⟩ fun t ht => le_of_forall_lt_imp_le_of_dense fun u hu => ?_
    obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show (u : ℝ) < s from hu)
    have q0 : (0 : ℝ) ≤ q := u.2.trans q1.le
    have q3 : (q : ℝ).toNNReal < path ℓ x t := by
      refine lt_of_lt_of_le ?_ ht
      rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ q0]; exact q2
    have q4 : invR (path ℓ x) (q : ℝ).toNNReal ≤ t := csInf_le (OrderBot.bddBelow _) q3
    rw [hq q] at q4
    refine le_trans ?_ q4
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ q0]; exact q1.le
  exact absurd (hs.trans_le h1) (not_lt.2 h2)

end MoT.S24N1D
