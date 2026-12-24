import MoT.S02BSB
import MoT.Sk02x

/-!
# 2.C8b (e): the joint law of a window of the path and of the end point (bridge)

* `n2_C8b_x`: exactly `Sk02x.n2_C8b_x`. The constant is `H = n_1(h)` (`Sec2C8b.gapConst`) of the image of `n` under the whitening map.
* `gapMeasure`: exactly `Sec2.gapMeasure`; it is `Pf.S02_C8b3.gapMeasure`.
From the other group: `Pf.S02_C8b3.isGapMeasure_white` (the image of `n` is their gap measure), `Pf.S02_C8b2.firstHalf` (path, Markov
property, `H > 0`), `ageMeas_eq` (entrance law), `map_exit_gapMeasure` with `exit_axes` (law of the end point). New: `S02BSA`, `S02BSB`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set MoT.Lev MoT.S02C9 MoT.Sk02x MoT.Pf.S02_C0
open scoped NNReal ENNReal

namespace MoT.S02BS

/-- **2.C8b (e)**: under the gap measure, the density of the end point, and the joint law of the end point and of the path during the ages
`[s,s+t]`: entrance density, killed kernel, exit factor. -/
theorem n2_C8b_x : type_of% @Sk02x.n2_C8b_x := by
  intro Ω mΩ P _ σ ρ Z 𝓕 hσ hρ hZ h𝓕 β h0 h1 ℓ hℓ n _ hn
  have hG := MoT.Pf.S02_C8b3.isGapMeasure_white hσ hρ hZ h𝓕 h0 h1 hℓ hn
  have hF := MoT.Pf.S02_C8b2.firstHalf hG
  refine ⟨_, hF.harmInt.1, fun b A hA hA0 => ⟨?_, fun s t hs Φ hΦ => ?_⟩⟩
  · have h := MoT.Pf.S02_C8b3.exit_axes hσ hρ hF.harmInt.1.le (MoT.Pf.S02_C8b2.map_exit_gapMeasure hG) hA hA0
    cases b
    · refine Eq.trans (congrArg n (Set.ext fun q => ?_)) h.2
      exact ⟨fun hq => ⟨hq.1.2, hq.2⟩, fun hq => ⟨⟨hA0 hq.2, hq.1⟩, hq.2⟩⟩
    · refine Eq.trans (congrArg n (Set.ext fun q => ?_)) h.1
      exact ⟨fun hq => ⟨hq.2, hq.1.2⟩, fun hq => ⟨⟨hA0 hq.1, hq.2⟩, hq.1⟩⟩
  · exact joint hσ hρ hF.harmInt.1.le (hF.path.mono fun _ hq => ⟨hq.1, hq.2.2.1⟩) hF.markov hs
      (MoT.Pf.S02_C8b2.ageMeas_eq hG s hs) b hA hA0 hΦ

/-- **2.C8b (b), (c), last clause of (e)**. -/
theorem gapMeasure : type_of% @Sec2.gapMeasure := @MoT.Pf.S02_C8b3.gapMeasure

end MoT.S02BS

#print axioms MoT.S02BS.n2_C8b_x
#print axioms MoT.S02BS.gapMeasure
