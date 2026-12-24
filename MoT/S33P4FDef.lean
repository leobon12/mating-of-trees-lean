import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.Lib.N76_6Fin
import IGBlueprint.Lib.N78_MzkUnc
import IGBlueprint.S53Dual
import MoT.Sk33b
import MoT.ZipItemsDef

/-! # Definitions and lemmas for `S33P4F` -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33P4

open MoT.For MoT.Zip MoT.Sk33

variable {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-! ## The list of a side -/

theorem sum_dirac_congr {ι κ S : Type*} [MeasurableSpace S] {f : ι → S} {g : κ → S} (φ : ι → κ) (hφ : Function.Bijective φ)
    (h : ∀ i, g (φ i) = f i) :
    Measure.sum (fun i => Measure.dirac (f i)) = Measure.sum fun j => Measure.dirac (g j) := by
  ext s hs
  rw [Measure.sum_apply _ hs, Measure.sum_apply _ hs, ← (Equiv.ofBijective φ hφ).tsum_eq fun j => Measure.dirac (g j) s]
  exact tsum_congr fun i => by simp only [Equiv.ofBijective_apply, h]

theorem sum_dirac_add {ι κ S : Type*} [MeasurableSpace S] (f : ι → S) (g : κ → S) :
    Measure.sum (fun i => Measure.dirac (f i)) + Measure.sum (fun j => Measure.dirac (g j)) =
      Measure.sum fun q : ι ⊕ κ => Measure.dirac (Sum.elim f g q) := by
  ext s hs
  rw [Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    Summable.tsum_sum ENNReal.summable ENNReal.summable]
  rfl

/-- The process of the chord on one side is the process of its two records. -/
theorem net_eq {e : Side} {x : HField × Curve} {ch : RawChain HField} {F : Forest γ e}
    (h1 : ∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
      RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b') ∧ perim γ (bubbleField γ x.1 b) = perim γ (bubbleField γ x.1 b'))
    (h2 : ∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U')
    (hM : Matches γ x e ch F) (hS : SideShape γ e ch F) : netPath γ x e = sideProc γ e ch F := by
  let τ : (Lev.jumps F.path) ⊕ {i // (ch i).isSome} → ℝ≥0 :=
    Sum.elim (fun v => Lev.circleTime F.path v 0) fun i => Lev.lineTime F.path (gluedEnd γ e ch i)
  have hτ : Function.Injective τ := by
    rintro (v | i) (w | j) h
    · exact congrArg Sum.inl (Subtype.ext (hS.circle_inj v v.2 w w.2 h))
    · exact absurd h (hS.disjoint v v.2 j j.2)
    · exact absurd h.symm (hS.disjoint w w.2 i i.2)
    · exact congrArg Sum.inr (Subtype.ext (hS.bead_inj i j i.2 j.2 h))
  have key : ∀ q : (Lev.jumps F.path) ⊕ {i // (ch i).isSome}, ∃ U : {U : Set ℂ // ∃ b, IsBubble (capOf x.2) e U b},
      closeNat γ x U.1 = τ q ∧ Zip.entry γ x U.1 U.2.choose =
        Sum.elim (fun v : Lev.jumps F.path => (Lev.circleTime F.path v 0, Lev.jump F.path v, F.disk v))
          (fun i : {i // (ch i).isSome} =>
            (Lev.lineTime F.path (gluedEnd γ e ch i), perim γ (fieldAt ch i), RDisk.mk γ (fieldAt ch i))) q := by
    rintro (v | i)
    · obtain ⟨U, b, hb, -, ht, hm, hl⟩ := hM.circle v v.2
      have hU : ∃ b, IsBubble (capOf x.2) e U b := ⟨b, hb⟩
      obtain ⟨g1, g2⟩ := h1 U _ b hU.choose_spec hb
      exact ⟨⟨U, hU⟩, ht, Prod.ext ht (Prod.ext (g2.trans hl) (g1.trans hm))⟩
    · obtain ⟨U, b, hb, -, ht, hm, hl, -⟩ := hM.bead i i.2
      have hU : ∃ b, IsBubble (capOf x.2) e U b := ⟨b, hb⟩
      obtain ⟨g1, g2⟩ := h1 U _ b hU.choose_spec hb
      exact ⟨⟨U, hU⟩, ht, Prod.ext ht (Prod.ext (g2.trans hl) (g1.trans hm))⟩
  choose φ hφ hφ' using key
  have hL : cutList γ x e = sideList γ e ch F := by
    unfold cutList sideList
    rw [sum_dirac_add]
    refine (sum_dirac_congr φ ⟨fun q q' h => hτ (by rw [← hφ q, ← hφ q', h]), fun U => ?_⟩ hφ').symm
    obtain ⟨b, hb⟩ := U.2
    have : ∃ q, closeNat γ x U.1 = τ q := by
      by_cases ho : b.op = ⊥
      · obtain ⟨v, hv, h⟩ := (hM.all U.1 b hb).1 ho; exact ⟨.inl ⟨v, hv⟩, h⟩
      · obtain ⟨i, hi, h⟩ := (hM.all U.1 b hb).2 ho; exact ⟨.inr ⟨i, hi⟩, h⟩
    obtain ⟨q, hq⟩ := this
    obtain ⟨b', hb'⟩ := (φ q).2
    exact ⟨q, Subtype.ext (h2 _ _ b' b hb' hb ((hφ q).trans hq.symm))⟩
  show downPath γ (cutList γ x e) = _
  rw [hL]; rfl

/-! ## The two records of a side -/

theorem range_mem (hγ : Range γ) : γ ∈ Ioo 0 2 := ⟨(sq_range hγ).1, hγ.2⟩

theorem crit_nonpos (hγ : Range γ) : crit (dual (γ ^ 2)) ≤ 0 := by
  have := (ctr_range hγ).2; unfold ctr at this; unfold crit; linarith

end MoT.S33P4
