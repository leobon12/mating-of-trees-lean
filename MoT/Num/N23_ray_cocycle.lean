import MoT.Num.N23_RayTail
import MoT.Num.N23_RayTimes
import MoT.Num.N23_ray_content

/-! # 23.6: common-tail cancellation

On a common tail the two content measures give the same mass (`mass_tail`), so the difference of the lengths up to two
corresponding points of the tail does not depend on the points. For three rays take one point of the tail far enough on
each; the three differences are read there and add up. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint

namespace MoT.N23.Piece

open MoT.N23 MoT.Pf.S19_N5a

/-- The difference of the lengths up to corresponding points of the tail is the same for all later points. -/
private lemma diff_later {d : ℝ} (hd : 0 < d) {A B : Curve} {mA mB : Measure ℝ} (hA : IsContentMeasure d A mA)
    (hB : IsContentMeasure d B mB) {p q p' q' : ℝ} (h : (p, q) ∈ A.tailPairs B) (h' : (p', q') ∈ A.tailPairs B)
    (hp : p ≤ p') (hq : q ≤ q') (fA : mA (Icc 0 p) ≠ ∞) (fB : mB (Icc 0 q) ≠ ∞) :
    (mA (Icc 0 p')).toReal - (mB (Icc 0 q')).toReal = (mA (Icc 0 p)).toReal - (mB (Icc 0 q)).toReal := by
  have h0 : 0 < p := h.1.1
  have h1 : 0 < q := h.2.1.1
  have f : mA (Icc p p') ≠ ∞ := hA.finite p p' h0 h'.1.2
  have e := mass_tail hd hA hB h h' hp hq
  rw [mass_split hA h0.le hp, mass_split hB h1.le hq, ← e, ENNReal.toReal_add fA f, ENNReal.toReal_add fB f]
  ring

/-- The difference of the lengths of two curves up to their merger. -/
private def netUpTo (m : Curve → Measure ℝ) (A B : Curve) : ℝ :=
  if A = B then 0 else (m A (Icc 0 (A.merger B).1)).toReal - (m B (Icc 0 (A.merger B).2)).toReal

private lemma netUpTo_antisymm {m : Curve → Measure ℝ} {A B : Curve}
    (h : A ≠ B → IsLeast (A.tailPairs B) (A.merger B)) (h' : B ≠ A → IsLeast (B.tailPairs A) (B.merger A)) :
    netUpTo m B A = -netUpTo m A B := by
  unfold netUpTo
  by_cases e : A = B
  · subst e; simp
  have l := h e
  have l' := h' (Ne.symm e)
  have h1 := l'.2 (tail_swap l.1)
  have h2 := l.2 (tail_swap l'.1)
  have s : B.merger A = (A.merger B).swap := le_antisymm h1 ⟨h2.2, h2.1⟩
  rw [ite_eq_right e, ite_eq_right (Ne.symm e), s]
  simp only [Prod.fst_swap, Prod.snd_swap]
  ring

private lemma netUpTo_add {d : ℝ} (hd : 0 < d) {m : Curve → Measure ℝ} {R S T : Curve}
    (hR : IsContentMeasure d R (m R)) (hS : IsContentMeasure d S (m S)) (hT : IsContentMeasure d T (m T))
    (eR : R.run 1 = pole) (tS : S.times pole = {1}) (eT : T.run 1 = pole)
    (hmerge : ∀ A ∈ ({R, S, T} : Set Curve), ∀ B ∈ ({R, S, T} : Set Curve), A ≠ B →
      IsLeast (A.tailPairs B) (A.merger B))
    (hfin : ∀ A ∈ ({R, S, T} : Set Curve), ∀ B ∈ ({R, S, T} : Set Curve), A ≠ B →
      m A (Icc 0 (A.merger B).1) ≠ ∞ ∧ m B (Icc 0 (A.merger B).2) ≠ ∞) :
    netUpTo m T R = netUpTo m S R + netUpTo m T S := by
  have mR : R ∈ ({R, S, T} : Set Curve) := Or.inl rfl
  have mS : S ∈ ({R, S, T} : Set Curve) := Or.inr (Or.inl rfl)
  have mT : T ∈ ({R, S, T} : Set Curve) := Or.inr (Or.inr rfl)
  have self : ∀ A : Curve, netUpTo m A A = 0 := fun A => ite_eq_left rfl
  by_cases hTR : T = R
  · subst hTR
    rw [self, netUpTo_antisymm (m := m) (A := S) (B := T) (hmerge S mS T mT) (hmerge T mT S mS), add_neg_cancel]
  by_cases hSR : S = R
  · subst hSR
    rw [self, zero_add]
  by_cases hTS : T = S
  · subst hTS
    rw [self, add_zero]
  have lTS := hmerge T mT S mS hTS
  have lTR := hmerge T mT R mR hTR
  have lSR := hmerge S mS R mR hSR
  obtain ⟨f1, f2⟩ := hfin T mT S mS hTS
  obtain ⟨g1, g2⟩ := hfin T mT R mR hTR
  obtain ⟨k1, k2⟩ := hfin S mS R mR hSR
  unfold netUpTo
  rw [ite_eq_right hTR, ite_eq_right hSR, ite_eq_right hTS]
  have mTS : ((T.merger S).1, (T.merger S).2) ∈ T.tailPairs S := lTS.1
  have mTR : ((T.merger R).1, (T.merger R).2) ∈ T.tailPairs R := lTR.1
  have mSR : ((S.merger R).1, (S.merger R).2) ∈ S.tailPairs R := lSR.1
  -- one point `y` of `S` after both of its mergers, and the corresponding points of `T` and `R`
  set y : ℝ := max (T.merger S).2 (S.merger R).1 with hy
  have hy1 : y < 1 := max_lt mTS.2.1.2 mSR.1.2
  obtain ⟨x, hx, hxy⟩ := tail_later eT tS mTS (le_max_left _ _ : (T.merger S).2 ≤ y) hy1
  obtain ⟨z, hz, hzy⟩ := tail_later eR tS (tail_swap mSR) (le_max_right _ _ : (S.merger R).1 ≤ y) hy1
  have hyz := tail_swap hzy
  have hxz := tail_trans hxy hyz
  have h0 := lTR.2 hxz
  have eTS := diff_later hd hT hS mTS hxy hx.1 (le_max_left _ _) f1 f2
  have eSR := diff_later hd hS hR mSR hyz (le_max_right _ _) hz.1 k1 k2
  have eTR := diff_later hd hT hR mTR hxz h0.1 h0.2 g1 g2
  linarith

/-- Net lengths between the rays from the times of a countable set and from the marks add up. -/
theorem ray_cocycle (γ : ℝ) (hγ : γ ∈ Ioo 0 2)
    (hrays : ∀ t : ℝ, ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, ∃ μ : Measure ℝ, IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c t i) μ)
    (S : Set ℝ) (hS : S.Countable) (y : ℕ → ℂ) :
    ∀ᵐ c ∂Sfc.curveLaw γ, ∀ i, (∀ s ∈ S ∪ Sfc.markTimes c y, ∀ t ∈ S ∪ Sfc.markTimes c y, rayDist γ c s t i ≠ ∞) →
      Additive γ c i (S ∪ Sfc.markTimes c y) := by
  filter_upwards [rays_merge γ hγ S hS y, ray_content γ hγ hrays S hS y] with c hm hc i hfin r hr s hs t ht
  have cont : ∀ u ∈ S ∪ Sfc.markTimes c y,
      IsContentMeasure (dim γ) (Sfc.walk (γ ^ 2) c u i) (contentOf γ (Sfc.walk (γ ^ 2) c u i)) :=
    fun u hu => Classical.epsilon_spec (hc i u hu)
  have mem : ∀ A ∈ ({Sfc.walk (γ ^ 2) c r i, Sfc.walk (γ ^ 2) c s i, Sfc.walk (γ ^ 2) c t i} : Set Curve),
      ∃ u ∈ S ∪ Sfc.markTimes c y, A = Sfc.walk (γ ^ 2) c u i := by
    rintro A (rfl | rfl | rfl)
    exacts [⟨r, hr, rfl⟩, ⟨s, hs, rfl⟩, ⟨t, ht, rfl⟩]
  show netUpTo (contentOf γ) (Sfc.walk (γ ^ 2) c t i) (Sfc.walk (γ ^ 2) c r i) =
    netUpTo (contentOf γ) (Sfc.walk (γ ^ 2) c s i) (Sfc.walk (γ ^ 2) c r i) +
      netUpTo (contentOf γ) (Sfc.walk (γ ^ 2) c t i) (Sfc.walk (γ ^ 2) c s i)
  refine netUpTo_add (dim_pos γ) (cont r hr) (cont s hs) (cont t ht) (hm i r hr).1.1 (hm i s hs).1.2 (hm i t ht).1.1 ?_ ?_
  · intro A hA B hB hAB
    obtain ⟨u, hu, rfl⟩ := mem A hA
    obtain ⟨v, hv, rfl⟩ := mem B hB
    exact (hm i u hu).2 v hv fun e => hAB (by rw [e])
  · intro A hA B hB hAB
    obtain ⟨u, hu, rfl⟩ := mem A hA
    obtain ⟨v, hv, rfl⟩ := mem B hB
    have h := hfin v hv u hu
    unfold rayDist at h
    dsimp only at h
    rw [ite_eq_right hAB] at h
    exact ENNReal.add_ne_top.1 h

end MoT.N23.Piece
