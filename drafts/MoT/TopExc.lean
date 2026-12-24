import MoT.TopStatements

/-!
# Proof map of Lemma 1.2 and Theorem 1.3 (all nodes open)

* `GoodPair T x y`: what the topology needs from the two paths, without probability.
* E1 to E6: the probability (Lemma 1.2). `ae_goodPair_of_nodes` puts them together.
* D1 to D3: the topology of a good pair (Theorem 1.3), with Proposition 1.1 as the only other input.
Proofs in words: `docs/reading/section-01-lean.md`.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace MoT.Top

/-- `t` is a minimum of `f` on a nondegenerate interval of `[0,T]` which begins or ends at `t`. -/
def OneSidedMin (T : ℝ) (f : ℝ → ℝ) (t : ℝ) : Prop := ∃ s ∈ Icc 0 T, s ≠ t ∧ ∀ u ∈ uIcc s t, f t ≤ f u

/-- A good pair of paths. -/
structure GoodPair (T : ℝ) (x y : ℝ → ℝ) : Prop where
  pos : 0 < T
  contx : ContinuousOn x (Icc 0 T)
  conty : ContinuousOn y (Icc 0 T)
  x0 : x 0 = 0
  xT : x T = 0
  y0 : y 0 = 0
  yT : y T = 0
  xpos : ∀ t ∈ Ioo 0 T, 0 < x t
  ypos : ∀ t ∈ Ioo 0 T, 0 < y t
  notBoth : ∀ t ∈ Ioo 0 T, ¬ (OneSidedMin T x t ∧ OneSidedMin T y t)
  threex : ∀ a b h, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ Icc a b, h ≤ x u) → {t ∈ Icc a b | x t = h}.encard ≤ 3
  threey : ∀ a b h, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ Icc a b, h ≤ y u) → {t ∈ Icc a b | y t = h}.encard ≤ 3

/-! ## Probability -/

section Probability

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- **E1.** An excursion is zero at the ends and almost surely positive in between. -/
theorem excursion_pos (hT : 0 < T) (hX : IsBrownianExcursion T X P) :
    ∀ᵐ ω ∂P, X 0 ω = 0 ∧ X T ω = 0 ∧ ∀ t ∈ Ioo 0 T, 0 < X t ω := by
  sorry

/-- **E2.** On `[a,b] ⊂ (0,T)` the path of an excursion is absolutely continuous with respect to a
Brownian motion with a random starting point: a measurable set of paths which Brownian motion misses
almost surely from every starting point `c` is missed by the excursion. -/
theorem excursion_ac {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < T) (hX : IsBrownianExcursion T X P)
    {E : Set (Icc a b → ℝ)} (hE : MeasurableSet E)
    (hBM : ∀ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B : ℝ≥0 → Ω' → ℝ),
      IsBrownianReal B P' → ∀ c : ℝ, ∀ᵐ ω ∂P', (fun t : Icc a b => c + B (t.1 - a).toNNReal ω) ∉ E) :
    ∀ᵐ ω ∂P, (fun t : Icc a b => X t.1 ω) ∉ E := by
  sorry

/-- **E3.** The reversed excursion is an excursion. -/
theorem IsBrownianExcursion.reverse (hT : 0 < T) (hX : IsBrownianExcursion T X P) :
    IsBrownianExcursion T (fun t => X (T - t)) P := by
  sorry

/-- **E4.** Reflection at the running minimum: `B - min B` has the finite dimensional laws of `|B|`. -/
theorem sub_runningMin_law {B : ℝ≥0 → Ω → ℝ} (hB : IsBrownianReal B P) (I : Finset ℝ≥0) :
    IdentDistrib (fun ω (t : I) => B t.1 ω - sInf ((fun s => B s ω) '' Icc 0 t.1))
      (fun ω (t : I) => |B t.1 ω|) P P := by
  sorry

/-- **E5.** Two independent excursions have no common time which is a one-sided minimum of both. -/
theorem no_common_oneSidedMin (hT : 0 < T) (hX : IsBrownianExcursion T X P)
    (hY : IsBrownianExcursion T Y P) (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ t ∈ Ioo 0 T, ¬ (OneSidedMin T (X · ω) t ∧ OneSidedMin T (Y · ω) t) := by
  sorry

/-- **E6.** A level which bounds an excursion from below on an interval is taken there at most three
times (at the two ends and at one interior minimum). -/
theorem at_most_three (hT : 0 < T) (hX : IsBrownianExcursion T X P) :
    ∀ᵐ ω ∂P, ∀ a b h, 0 ≤ a → a < b → b ≤ T → (∀ u ∈ Icc a b, h ≤ X u ω) →
      {t ∈ Icc a b | X t ω = h}.encard ≤ 3 := by
  sorry

/-- The nodes E1, E5, E6 give a good pair. -/
theorem ae_goodPair_of_nodes (hT : 0 < T) (hX : IsBrownianExcursion T X P)
    (hY : IsBrownianExcursion T Y P) (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, GoodPair T (X · ω) (Y · ω) := by
  filter_upwards [hX.continuousOn, hY.continuousOn, excursion_pos hT hX, excursion_pos hT hY,
    no_common_oneSidedMin hT hX hY hXY, at_most_three hT hX, at_most_three hT hY] with ω h1 h2 h3 h4 h5
    h6 h7
  exact ⟨hT, h1, h2, h3.1, h3.2.1, h4.1, h4.2.1, h3.2.2, h4.2.2, h5, h6, h7⟩

end Probability

/-! ## Topology of a good pair -/

section Deterministic

variable {T : ℝ} {x y : ℝ → ℝ} {C : ℝ}

/-- **D0.** Lemma 1.2 for a good pair. -/
theorem GoodPair.lemma_1_2 (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) :
    (∀ t ∈ Ioo 0 T, ¬ ((∃ a b h, a < b ∧ LowerHoriz T x a b h ∧ (t, x t) ∈ hseg a b h) ∧
        (∃ a b h, a < b ∧ UpperHoriz T y C a b h ∧ (t, C - y t) ∈ hseg a b h))) ∧
      ∀ a b h, a < b → 0 < h → h < C → (LowerHoriz T x a b h ∨ UpperHoriz T y C a b h) →
        {t ∈ Icc 0 T | (vert x y C t ∩ hseg a b h).Nonempty}.encard ≤ 3 := by
  sorry

/-- The boundary of the rectangle. -/
def bdryRect (T C : ℝ) : Set (ℝ × ℝ) := {p ∈ Rect T C | p.1 = 0 ∨ p.1 = T ∨ p.2 = 0 ∨ p.2 = C}

/-- **D1.** The relation is: both on the boundary, or joined in at most three steps; hence it is
closed. -/
theorem GoodPair.rel_iff (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) (p q : Rect T C) :
    matingSetoid T x y C p q ↔ (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C) ∨
      ∃ r s : Rect T C, Joined T x y C p r ∧ Joined T x y C r s ∧ Joined T x y C s q := by
  sorry

theorem GoodPair.isClosed_rel (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) :
    IsClosed {p : Rect T C × Rect T C | matingSetoid T x y C p.1 p.2} := by
  sorry

/-- **D2.** The rectangle with its boundary collapsed is a sphere. -/
theorem exists_collapse (hT : 0 < T) (hC : 0 < C) : ∃ f : Rect T C → S2, Continuous f ∧
    Function.Surjective f ∧ ∀ p q, f p = f q ↔ p = q ∨ (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C) := by
  sorry

/-- **D3.** A class in the open rectangle is an arc, or the union of a horizontal segment with at most
three verticals; its image on the sphere is connected and does not separate, and the same is true of the
boundary point. -/
theorem GoodPair.classes (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C)
    {f : Rect T C → S2} (hf : Continuous f) (hs : Function.Surjective f)
    (hff : ∀ p q, f p = f q ↔ p = q ∨ (p.1 ∈ bdryRect T C ∧ q.1 ∈ bdryRect T C)) (p : Rect T C) :
    IsConnected (f '' {q | matingSetoid T x y C p q}) ∧
      IsConnected (f '' {q | matingSetoid T x y C p q})ᶜ := by
  sorry

/-- **D4.** The conclusion of Theorem 1.3 for a good pair (from D1, D2, D3 and Proposition 1.1). -/
theorem GoodPair.theorem_1_3 (h : GoodPair T x y) (hC : ∀ t ∈ Icc 0 T, x t + y t < C) :
    IsClosed {p : Rect T C × Rect T C | matingSetoid T x y C p.1 p.2} ∧ IsTopSphere (Mating T x y C) ∧
      ∃ φ : Icc 0 T → Mating T x y C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, x t) ∈ Rect T C) (h₂ : (t.1, C - y t) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  sorry

end Deterministic

section Fit

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℝ} {X Y : ℝ → Ω → ℝ}

/-- **The nodes fit:** 1.2 follows from E1, E5, E6, D0. -/
theorem lemma_1_2_of_nodes (hT : 0 < T) (hX : IsBrownianExcursion T X P)
    (hY : IsBrownianExcursion T Y P) (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      (∀ t ∈ Ioo 0 T,
        ¬ ((∃ a b h, a < b ∧ LowerHoriz T (X · ω) a b h ∧ (t, X t ω) ∈ hseg a b h) ∧
          (∃ a b h, a < b ∧ UpperHoriz T (Y · ω) C a b h ∧ (t, C - Y t ω) ∈ hseg a b h))) ∧
      ∀ a b h, a < b → 0 < h → h < C →
        (LowerHoriz T (X · ω) a b h ∨ UpperHoriz T (Y · ω) C a b h) →
        {t ∈ Icc 0 T | (vert (X · ω) (Y · ω) C t ∩ hseg a b h).Nonempty}.encard ≤ 3 := by
  filter_upwards [ae_goodPair_of_nodes hT hX hY hXY] with ω h C hC using h.lemma_1_2 hC

/-- **The nodes fit:** 1.3 follows from E1, E5, E6, D4. -/
theorem theorem_1_3_of_nodes (hT : 0 < T) (hX : IsBrownianExcursion T X P)
    (hY : IsBrownianExcursion T Y P) (hXY : IndepOn T X Y P) :
    ∀ᵐ ω ∂P, ∀ C, (∀ t ∈ Icc 0 T, X t ω + Y t ω < C) →
      IsClosed {p : Rect T C × Rect T C | matingSetoid T (X · ω) (Y · ω) C p.1 p.2} ∧
      IsTopSphere (Mating T (X · ω) (Y · ω) C) ∧
      ∃ φ : Icc 0 T → Mating T (X · ω) (Y · ω) C, Continuous φ ∧ Function.Surjective φ ∧
        ∀ t : Icc 0 T, ∃ (h₁ : (t.1, X t ω) ∈ Rect T C) (h₂ : (t.1, C - Y t ω) ∈ Rect T C),
          φ t = Quotient.mk _ ⟨_, h₁⟩ ∧ φ t = Quotient.mk _ ⟨_, h₂⟩ := by
  filter_upwards [ae_goodPair_of_nodes hT hX hY hXY] with ω h C hC using h.theorem_1_3 hC

end Fit

end MoT.Top
