import IGBlueprint.Lib.N34_4BandLiftProof

/-!
# Node 19.N19.4, the walk in the chart: the two halves of the contour fill one closed band each

Step (b) of the lemma in the logarithmic cover at a point `v` of the block. A continuous lift `g` of the contour at times
before the visit of `v` lies in one closed past band of the two walls from `v`. If it passes over every point which the past
has in an open set `U` of the plane, and its range is closed over `U`, then over `U` its range is the whole closed band. The
same holds for the times after the visit, with the two ray families exchanged.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Real

namespace MoT.Pf.S19_N19_4d

open IGBlueprint IGBlueprint.Lib.N28_2Fin IGBlueprint.Lib.N28_4Fin IGBlueprint.Lib.N29_11Fin IGBlueprint.Lib.N31_6Fin
open IGBlueprint.Lib.N32_1Fin hiding CodeStep
open IGBlueprint.Lib.N32_2Fin (Full)
open IGBlueprint.Lib.N32_3Fin IGBlueprint.Lib.N34_4
open IGBlueprint.Lib.N29_1 (ProperLine upSet downSet)

variable {k : ℝ} {e e' : ℂ → PlaneRay} {S U : Set ℂ} {c : Contour} {T : ℂ → ℝ} {v : ℂ} {d : ℤ}

/-! ### The open bands -/

theorem bnd_disjoint (W : World k e e' S) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) {m n : ℤ}
    (h : (Bnd e e' d m v ∩ Bnd e e' d n v).Nonempty) : m = n := by
  have nL := W.nL v hv
  have mono : Monotone fun c : ℤ => downSet (line (e v) c) :=
    monotone_int_of_le_succ fun c => (sand hd c).1.trans (sand hd c).2
  have key : ∀ m n : ℤ, m < n → ¬ (Bnd e e' d m v ∩ Bnd e e' d n v).Nonempty := by
    rintro m n hmn ⟨a, ha, hb⟩
    have h1 : a ∈ downSet (line (e v) n) := mono (show m + 1 ≤ n by omega) ((sand hd m).2 ha.2)
    exact (properLine nL n).sides.2.2.1.le_bot ⟨hb.1, h1⟩
  rcases lt_trichotomy m n with c | c | c
  · exact absurd h (key m n c)
  · exact c
  · exact absurd (inter_comm _ _ ▸ h) (key n m c)

theorem closure_bnd_turn (W : World k e e' S) (hv : v ∈ S) (m j : ℤ) {a : ℂ} (ha : a ∈ closure (Bnd e e' d m v)) :
    a + turn j ∈ closure (Bnd e e' d (m + j) v) := by
  have e1 : (Homeomorph.addRight (turn j)) '' Bnd e e' d m v = Bnd e e' d (m + j) v := by
    rw [← bnd_shift W hv m, ← bnd_shift W hv (m + j), image_image]
    refine image_congr fun q _ => ?_
    show q + turn m + turn j = q + turn (m + j)
    rw [add_assoc, ← turn_add]
  rw [← e1, ← (Homeomorph.addRight (turn j)).image_closure]
  exact ⟨a, ha, rfl⟩

/-- A point of an open band lies on the past of `v`. -/
theorem mem_past (W : World k e e' S) (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S)
    (hd : Alt (e v) (e' v) d) {n : ℤ} {a : ℂ} (ha : a ∈ Bnd e e' d n v) :
    ∃ t < T v, c.η t = Complex.exp a + v := by
  obtain ⟨b, hb, he, hu⟩ := past_lift W hS F hv
  have hcl := past_band W hS F hv hd hb hu
  rw [← bnd_shift W hv n] at ha
  obtain ⟨q, hq, rfl⟩ := ha
  have h1 : q ∈ closure (range b) := hcl ▸ subset_closure hq
  have h2 : Complex.exp q + v ∈ closure (c.η '' Iio (T v)) := by
    refine map_mem_closure (f := fun a => Complex.exp a + v) (by fun_prop) h1 ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨_, bk_lt _ _, (he x).symm⟩
  obtain ⟨⟨hc, hbot, htop⟩, -, -⟩ := F.area
  have hco : Tendsto c.η (cocompact ℝ) (cocompact ℂ) := by
    have key : ∀ l : Filter ℝ, Tendsto (pt ∘ c.η) l (𝓝 pole) → Tendsto c.η l (cocompact ℂ) := by
      intro l hl
      have e1 : comap pt (𝓝 pole) = cocompact ℂ := by
        have h3 : comap pt (𝓝 pole) = coclosedCompact ℂ := OnePoint.comap_coe_nhds_infty
        rw [h3, coclosedCompact_eq_cocompact]
      rw [← e1, tendsto_comap_iff]; exact hl
    rw [cocompact_eq_atBot_atTop (α := ℝ), tendsto_sup]
    exact ⟨key _ hbot, key _ htop⟩
  have hcm : IsClosedMap c.η := (isProperMap_iff_tendsto_cocompact.2 ⟨hc, hco⟩).isClosedMap
  have h3 : Complex.exp q + v ∈ c.η '' Iic (T v) :=
    closure_minimal (image_mono Iio_subset_Iic_self) (hcm _ isClosed_Iic) h2
  obtain ⟨t, ht, h4⟩ := h3
  have e2 : Complex.exp (q + turn n) = Complex.exp q := exp_turn _ _
  refine ⟨t, lt_of_le_of_ne ht fun h5 => ?_, by rw [h4, e2]⟩
  rw [h5, F.thru.val v hv] at h4
  exact Complex.exp_ne_zero q (add_eq_right.1 h4.symm)

/-! ### A lift of the past -/

/-- **Step (b), the past.** -/
theorem past_fills {X : Type} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] (W : World k e e' S)
    (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) {g : X → ℂ} (hg : Continuous g)
    {τ : X → ℝ} (hτ : Continuous τ) (hlt : ∀ x, τ x < T v) (hlift : ∀ x, Complex.exp (g x) + v = c.η (τ x))
    (hU : IsOpen U) (cover : ∀ t < T v, c.η t ∈ U → ∃ x, Complex.exp (g x) + v = c.η t)
    (closed : ∀ a ∈ closure (range g), Complex.exp a + v ∈ U → a ∈ range g) :
    ∃ n : ℤ, range g ⊆ closure (Bnd e e' d n v) ∧
      closure (Bnd e e' d n v) ∩ (fun a => Complex.exp a + v) ⁻¹' U ⊆ range g := by
  obtain ⟨f, hf, he, hm⟩ := past_into W hS F hv hd 0
  have hpos : ∀ x, 0 < T v - τ x := fun x => sub_pos.2 (hlt x)
  have hs : Continuous fun x => f (Real.log (T v - τ x)) :=
    hf.comp ((continuous_const.sub hτ).log fun x => (hpos x).ne')
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨n, hn⟩ := lifts_differ hg hs (fun x => by
    have h1 := he (Real.log (T v - τ x))
    rw [Real.exp_log (hpos x), sub_sub_cancel, ← hlift x] at h1
    exact (add_right_cancel h1).symm) x₀
  have sub : range g ⊆ closure (Bnd e e' d n v) := by
    rintro _ ⟨x, rfl⟩
    have h1 := closure_bnd_turn W hv 0 n (hm (Real.log (T v - τ x)))
    rwa [zero_add, ← hn x] at h1
  refine ⟨n, sub, ?_⟩
  set U' := (fun a => Complex.exp a + v) ⁻¹' U with hU'
  have hU'o : IsOpen U' := hU.preimage (by fun_prop)
  have open_sub : Bnd e e' d n v ∩ U' ⊆ range g := by
    rintro a ⟨ha, haU⟩
    obtain ⟨t, ht, h1⟩ := mem_past W hS F hv hd ha
    obtain ⟨x, hx⟩ := cover t ht (h1 ▸ haU)
    rw [h1] at hx
    obtain ⟨j, hj⟩ := exists_turn (add_right_cancel hx).symm
    have h2 : a ∈ closure (Bnd e e' d (n + j) v) := hj ▸ closure_bnd_turn W hv n j (sub (mem_range_self x))
    have h3 : (Bnd e e' d n v ∩ Bnd e e' d (n + j) v).Nonempty :=
      mem_closure_iff.1 h2 _ (open_bnd W hv) ha
    have h4 : j = 0 := by have := bnd_disjoint W hv hd h3; omega
    rw [hj, h4, turn_zero, add_zero]
    exact mem_range_self x
  rintro a ⟨ha, haU⟩
  refine closed a ?_ haU
  have h1 : a ∈ closure (U' ∩ Bnd e e' d n v) := hU'o.inter_closure ⟨haU, ha⟩
  rw [inter_comm] at h1
  exact closure_mono open_sub h1

/-! ### A lift of the future -/

/-- **Step (b), the future**: the past of the contour run backwards, in the world with the two ray families exchanged. -/
theorem future_fills {X : Type} [TopologicalSpace X] [PreconnectedSpace X] [Nonempty X] (W : World k e e' S)
    (hS : Dense S) (F : Full e e' S c T) (hv : v ∈ S) (hd : Alt (e v) (e' v) d) {g : X → ℂ} (hg : Continuous g)
    {τ : X → ℝ} (hτ : Continuous τ) (hlt : ∀ x, T v < τ x) (hlift : ∀ x, Complex.exp (g x) + v = c.η (τ x))
    (hU : IsOpen U) (cover : ∀ t, T v < t → c.η t ∈ U → ∃ x, Complex.exp (g x) + v = c.η t)
    (closed : ∀ a ∈ closure (range g), Complex.exp a + v ∈ U → a ∈ range g) :
    ∃ n : ℤ, range g ⊆ closure (Bnd e' e (1 - d) n v) ∧
      closure (Bnd e' e (1 - d) n v) ∩ (fun a => Complex.exp a + v) ⁻¹' U ⊆ range g := by
  refine past_fills (c := rcontour c) (T := fun u => -T u) W.sw hS (full_reverse W F) hv (alt_symm hd) hg
    (τ := fun x => -τ x) hτ.neg (fun x => neg_lt_neg (hlt x)) (fun x => ?_) hU (fun t ht htU => ?_) closed
  · show _ = c.η (- -τ x)
    rw [neg_neg]; exact hlift x
  · exact cover (-t) (lt_neg.1 ht) htU

end MoT.Pf.S19_N19_4d
