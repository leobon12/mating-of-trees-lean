import MoT.Sec02C9
import MoT.S02C9L
import MoT.S02C9M

/-!
# 2.C9: the sampled path is a pair of independent spectrally positive stable processes (proofs)

The statements are those of `MoT.Sec02C9`, with the same names. Open statements used: `Sec2.gapMeasure` (2.C8b, file `Sec02C8b`) and
`Lev.lemma_2_2` (2.B7).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology MoT.Lev MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02C9

theorem sampled_index : type_of% @Sec2.sampled_index := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, e, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  exact ⟨e, h.h1, h.hp⟩

theorem sampled_moments : type_of% @Sec2.sampled_moments := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ n _ hn
  exact moments (sett_of hσ hρ hZ h𝓕 hβ hℓ hn).2

theorem sampled_stable : type_of% @Sec2.sampled_stable := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c, hc0, hc⟩ := exists_exit h.hG hσ h.hρ' h.hp
  refine ⟨c, hc0, fun a ha => ?_⟩
  have e : (fun v ω => Z (invR (fun t => a * ℓ t ω) v) ω) = fun v => smp Z ℓ (v / a) := by
    funext v ω
    rw [smp, ← invR_mul (path ℓ ω) ha v]
    rfl
  rw [e]
  exact pair_speed (pair h hc0 hc) ha

theorem sampled_jumps : type_of% @Sec2.sampled_jumps := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  exact jumps h

theorem sampled_compensated : type_of% @Sec2.sampled_compensated := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ c hc hs i hi
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c', hc0, hc'⟩ := exists_exit h.hG hσ h.hρ' h.hp
  obtain rfl : c = c' := const_unique hs.fst (pair h hc0 hc').fst
  obtain ⟨b, rfl⟩ : ∃ b, i = cr b := by
    rcases hi with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  exact compensated h hc0 hc' b

theorem sampled_same : type_of% @Sec2.sampled_same := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨n, _, -, h⟩ := exists_sett hσ hρ hZ h𝓕 hβ hℓ
  obtain ⟨c, hc0, hc⟩ := exists_exit h.hG hσ h.hρ' h.hp
  exact same h hc0 hc

theorem sampled_same_sigma : type_of% @Sec2.sampled_same_sigma := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  obtain ⟨Φ, Ψ, hΦ, hΨ, h⟩ := sampled_same hσ hρ hZ h𝓕 hβ hℓ
  have e := iSup_comap_eq (Ω := Ω) (fun v ω => Z (invR (path ℓ ω) v) ω)
  refine ⟨fun A hA => ?_, fun B hB => ?_⟩
  · rw [e] at hA
    exact sigma_same (Y := fun ω => markMeasure (gapLabels (path ℓ ω)) (sampledJump (path ℓ ω) (path Z ω))) hΦ
      (h.mono fun ω hω => hω.1) hA
  · rw [e]
    exact sigma_same (Y := fun ω v => Z (invR (path ℓ ω) v) ω) hΨ (h.mono fun ω hω => hω.2) hB

/-- With the index: `Lev.theorem_2_4`, the case `θ > π/2`. -/
theorem theorem_2_4 : type_of% @Lev.theorem_2_4 := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β hβ ℓ hℓ
  exact ⟨(sampled_index hσ hρ hZ h𝓕 hβ hℓ).1, sampled_stable hσ hρ hZ h𝓕 hβ hℓ⟩

end MoT.S02C9
