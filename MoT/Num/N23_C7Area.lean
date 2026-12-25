import MoT.Num.N23_ContLim

/-! # The content of arcs from the content of squares: the part without squares

A closed set `T` of the plane carries a simple path `g`, defined on the times `(0,1)`, in the open half-plane. Two facts are assumed
of the scaled areas near `T` (`Data`): small balls have small scaled area, and every compact set has a neighbourhood, as close as we
like, on which the scaled area converges. Then every compact arc has a finite content (`Data.arc_limit`), contents add
(`Data.len_add`) and are small for short arcs (`Data.len_small`); so they come from a measure on the times (`Data.exists_measure`).
`Data.upper` and `Data.lower` compare the scaled area of a set with this measure, and `Data.boxMass` gives equality where the
boundary has no mass. -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

namespace MoT.N23.Arcs

/-- The points at distance at most `e^{-r}` from `X`. -/
def near (X : Set ℂ) (r : ℝ) : Set ℂ := {z | Metric.infDist z X ≤ Real.exp (-r)}

/-- The scaled area of the part of `E` near `X`. -/
def area (d : ℝ) (E X : Set ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume (E ∩ near X r) * ENNReal.ofReal (Real.exp ((2 - d) * r))

variable {d r : ℝ} {E E₁ E₂ X X₁ X₂ Y : Set ℂ}

theorem area_mono (h : E ∩ near X r ⊆ E₁ ∩ near X₁ r) : area d E X r ≤ area d E₁ X₁ r :=
  mul_le_mul' (measure_mono h) le_rfl

theorem area_le_add (h : E ∩ near X r ⊆ E₁ ∩ near X₁ r ∪ E₂ ∩ near X₂ r) :
    area d E X r ≤ area d E₁ X₁ r + area d E₂ X₂ r := by
  unfold area
  rw [← add_mul]
  exact mul_le_mul' ((measure_mono h).trans (measure_union_le _ _)) le_rfl

theorem area_le_sum {ι : Type*} (F : Finset ι) (E' X' : ι → Set ℂ)
    (h : E ∩ near X r ⊆ ⋃ i ∈ F, E' i ∩ near (X' i) r) : area d E X r ≤ ∑ i ∈ F, area d (E' i) (X' i) r := by
  unfold area
  rw [← Finset.sum_mul]
  exact mul_le_mul' ((measure_mono h).trans (measure_biUnion_finset_le _ _)) le_rfl

theorem isClosed_near : IsClosed (near X r) :=
  isClosed_le (Metric.continuous_infDist_pt X) continuous_const

theorem mem_near (hX : IsClosed X) (hne : X.Nonempty) {z : ℂ} :
    z ∈ near X r ↔ ∃ p ∈ X, dist z p ≤ Real.exp (-r) := by
  constructor
  · intro h
    obtain ⟨p, hp, e⟩ := hX.exists_infDist_eq_dist hne z
    exact ⟨p, hp, e ▸ h⟩
  · rintro ⟨p, hp, h⟩
    exact (Metric.infDist_le_dist_of_mem hp).trans h

theorem near_mono (h : X ⊆ Y) (hne : X.Nonempty) : near X r ⊆ near Y r := fun _ hz =>
  (Metric.infDist_le_infDist_of_subset h hne).trans hz

theorem ev_small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r : ℝ in atTop, Real.exp (-r) ≤ ε :=
  Real.tendsto_exp_neg_atTop_nhds_zero.eventually (Iic_mem_nhds hε)

theorem exists_limit {c : ℝ → ℝ≥0∞}
    (h : ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ ∃ u : ℝ → ℝ≥0∞, Tendsto u atTop (𝓝 L) ∧
      ∀ᶠ r in atTop, u r ≤ c r ∧ c r ≤ u r + η) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Tendsto c atTop (𝓝 L) := by
  have key : ∀ η : ℝ≥0∞, 0 < η → ∃ L : ℝ≥0∞, L ≠ ∞ ∧ L ≤ liminf c atTop ∧ limsup c atTop ≤ L + η := by
    intro η hη
    obtain ⟨L, hL, u, hu, he⟩ := h η hη
    refine ⟨L, hL, ?_, ?_⟩
    · rw [← hu.liminf_eq]
      exact liminf_le_liminf (he.mono fun r hr => hr.1)
    · have h2 : Tendsto (fun r => u r + η) atTop (𝓝 (L + η)) := hu.add tendsto_const_nhds
      rw [← h2.limsup_eq]
      exact limsup_le_limsup (he.mono fun r hr => hr.2)
  have hle : limsup c atTop ≤ liminf c atTop := by
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨L, -, h1, h2⟩ := key ε (by exact_mod_cast hε)
    exact h2.trans (by gcongr)
  refine ⟨limsup c atTop, ?_, tendsto_of_le_liminf_of_limsup_le hle le_rfl⟩
  obtain ⟨L, hL, -, h2⟩ := key 1 one_pos
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hL, ENNReal.one_ne_top⟩) h2

theorem sep {K C : Set ℂ} (hK : IsCompact K) (hC : IsClosed C) (h : Disjoint K C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ y ∈ C, δ < dist x y := by
  obtain ⟨δ, hδ, h'⟩ := Metric.exists_pos_forall_lt_edist hK hC h
  refine ⟨δ, hδ, fun x hx y hy => ?_⟩
  have := h' x hx y hy
  rw [edist_nndist, ENNReal.coe_lt_coe] at this
  exact_mod_cast this

/-- A simple path in the open half-plane on a closed set, with the two facts on scaled areas. -/
structure Data (d : ℝ) (T : Set ℂ) (g : ℝ → ℂ) : Prop where
  closed : IsClosed T
  cont : ContinuousOn g (Ioo 0 1)
  maps : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ IGBlueprint.H
  sub : ∀ t ∈ Ioo (0 : ℝ) 1, g t ∈ T
  inj : InjOn g (Ioo 0 1)
  rest : ∀ s t : ℝ, 0 < s → t < 1 → IsClosed (T \ g '' Ioo s t)
  esc : ∀ C : Set ℂ, IsCompact C → C ⊆ IGBlueprint.H →
    ∃ s t : ℝ, 0 < s ∧ s < t ∧ t < 1 ∧ C ∩ T ⊆ g '' Ioo s t
  balls : ∀ p ∈ IGBlueprint.H, ∀ η : ℝ≥0∞, 0 < η →
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ r in atTop, area d (Metric.ball p ρ) T r ≤ η
  squares : ∀ K : Set ℂ, IsCompact K → K ⊆ IGBlueprint.H → ∀ ε : ℝ, 0 < ε →
    ∃ (G : Set ℂ) (δ : ℝ), 0 < δ ∧ Metric.cthickening δ K ⊆ G ∧ G ⊆ Metric.cthickening ε K ∧
      ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Tendsto (area d G T) atTop (𝓝 L)

/-- The content of the arc between two times. -/
def len (d : ℝ) (g : ℝ → ℂ) (s t : ℝ) : ℝ≥0∞ := limsup (area d univ (g '' Icc s t)) atTop

namespace Data

variable {T : Set ℂ} {g : ℝ → ℂ}

theorem Icc_sub {s t : ℝ} (hs : 0 < s) (ht : t < 1) : Icc s t ⊆ Ioo (0 : ℝ) 1 := fun _ hu =>
  ⟨hs.trans_le hu.1, hu.2.trans_lt ht⟩

theorem arc_compact (D : Data d T g) {s t : ℝ} (hs : 0 < s) (ht : t < 1) : IsCompact (g '' Icc s t) :=
  isCompact_Icc.image_of_continuousOn (D.cont.mono (Icc_sub hs ht))

theorem arc_sub (D : Data d T g) {s t : ℝ} (hs : 0 < s) (ht : t < 1) : g '' Icc s t ⊆ T := by
  rintro _ ⟨u, hu, rfl⟩
  exact D.sub u (Icc_sub hs ht hu)

theorem arc_H (D : Data d T g) {s t : ℝ} (hs : 0 < s) (ht : t < 1) : g '' Icc s t ⊆ IGBlueprint.H := by
  rintro _ ⟨u, hu, rfl⟩
  exact D.maps u (Icc_sub hs ht hu)

theorem arc_ne {s t : ℝ} (hst : s ≤ t) : (g '' Icc s t).Nonempty := (nonempty_Icc.2 hst).image g

theorem T_ne (D : Data d T g) : T.Nonempty := ⟨g (1 / 2), D.sub _ ⟨by norm_num, by norm_num⟩⟩

/-- Every compact arc has a finite content. -/
theorem arc_limit (D : Data d T g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    ∃ L : ℝ≥0∞, L ≠ ∞ ∧ Tendsto (area d univ (g '' Icc s t)) atTop (𝓝 L) := by
  refine exists_limit fun η hη => ?_
  have hη2 : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨ρ₁, hρ₁, b₁⟩ := D.balls (g s) (D.maps s ⟨hs, hst.trans_lt ht⟩) _ hη2
  obtain ⟨ρ₂, hρ₂, b₂⟩ := D.balls (g t) (D.maps t ⟨hs.trans_le hst, ht⟩) _ hη2
  have hK := D.arc_compact hs ht
  have hKT := D.arc_sub hs ht
  have hKne : (g '' Icc s t).Nonempty := arc_ne hst
  set K := g '' Icc s t with hKdef
  set K₀ := K \ (Metric.ball (g s) (ρ₁ / 2) ∪ Metric.ball (g t) (ρ₂ / 2)) with hK₀def
  have hK₀ : IsCompact K₀ := hK.diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hdis : Disjoint K₀ (T \ g '' Ioo s t) := by
    rw [Set.disjoint_left]
    rintro _ ⟨⟨u, hu, rfl⟩, hn⟩ ⟨-, hn'⟩
    rcases eq_or_lt_of_le hu.1 with h | h
    · exact hn (Or.inl (h ▸ Metric.mem_ball_self (by positivity)))
    rcases eq_or_lt_of_le hu.2 with h' | h'
    · exact hn (Or.inr (h' ▸ Metric.mem_ball_self (by positivity)))
    exact hn' ⟨u, ⟨h, h'⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hsep⟩ := sep hK₀ (D.rest s t hs ht) hdis
  obtain ⟨G, δ, hδ, hG1, hG2, L, hL, hlim⟩ :=
    D.squares K₀ hK₀ (sdiff_subset.trans (D.arc_H hs ht)) (δ₀ / 4) (by positivity)
  refine ⟨L, hL, _, hlim, ?_⟩
  filter_upwards [ev_small (show 0 < δ₀ / 4 by positivity), ev_small hδ, ev_small (half_pos hρ₁), ev_small (half_pos hρ₂),
    b₁, b₂] with r h1 h2 h3 h4 h5 h6
  constructor
  · refine area_mono fun z hz => ⟨mem_univ _, ?_⟩
    obtain ⟨p, hp, hzp⟩ := (mem_near D.closed D.T_ne).1 hz.2
    have hz1 := hG2 hz.1
    rw [hK₀.cthickening_eq_biUnion_closedBall (by positivity)] at hz1
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hz1
    refine (mem_near hK.isClosed hKne).2 ⟨p, ?_, hzp⟩
    by_contra hpK
    have h7 := hsep q hq p ⟨hp, fun h => hpK (image_mono Ioo_subset_Icc_self h)⟩
    have h8 := dist_triangle_left q p z
    have h9 : dist z q ≤ δ₀ / 4 := hzq
    linarith
  · have hB : area d (Metric.ball (g s) ρ₁ ∪ Metric.ball (g t) ρ₂) T r ≤ η := by
      calc _ ≤ area d (Metric.ball (g s) ρ₁) T r + area d (Metric.ball (g t) ρ₂) T r :=
            area_le_add (by rw [union_inter_distrib_right])
        _ ≤ η / 2 + η / 2 := add_le_add h5 h6
        _ = η := ENNReal.add_halves η
    refine (area_le_add (E₁ := G) (X₁ := T) (E₂ := Metric.ball (g s) ρ₁ ∪ Metric.ball (g t) ρ₂) (X₂ := T) ?_).trans
      (add_le_add le_rfl hB)
    rintro z ⟨-, hz⟩
    have hzT := near_mono hKT hKne hz
    obtain ⟨p, hp, hzp⟩ := (mem_near hK.isClosed hKne).1 hz
    by_cases hp0 : p ∈ K₀
    · exact Or.inl ⟨hG1 (Metric.mem_cthickening_of_dist_le z p δ K₀ hp0 (hzp.trans h2)), hzT⟩
    · refine Or.inr ⟨?_, hzT⟩
      have hpb : p ∈ Metric.ball (g s) (ρ₁ / 2) ∪ Metric.ball (g t) (ρ₂ / 2) := by
        by_contra h
        exact hp0 ⟨hp, h⟩
      rcases hpb with h | h
      · left
        have := dist_triangle z p (g s)
        have h' : dist p (g s) < ρ₁ / 2 := h
        show dist z (g s) < ρ₁
        linarith
      · right
        have := dist_triangle z p (g t)
        have h' : dist p (g t) < ρ₂ / 2 := h
        show dist z (g t) < ρ₂
        linarith

theorem tendsto_len (D : Data d T g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    Tendsto (area d univ (g '' Icc s t)) atTop (𝓝 (len d g s t)) := by
  obtain ⟨L, -, h⟩ := D.arc_limit hs hst ht
  unfold len
  rwa [h.limsup_eq]

theorem len_ne_top (D : Data d T g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) : len d g s t ≠ ∞ := by
  obtain ⟨L, hL, h⟩ := D.arc_limit hs hst ht
  unfold len
  rwa [h.limsup_eq]

/-- Contents add over adjacent arcs. -/
theorem len_add (D : Data d T g) {s u t : ℝ} (hs : 0 < s) (hsu : s ≤ u) (hut : u ≤ t) (ht : t < 1) :
    len d g s t = len d g s u + len d g u t := by
  have hu1 : u < 1 := hut.trans_lt ht
  have hu0 : 0 < u := hs.trans_le hsu
  have l1 := D.tendsto_len hs hsu hu1
  have l2 := D.tendsto_len hu0 hut ht
  have l := D.tendsto_len hs (hsu.trans hut) ht
  have hun : g '' Icc s t = g '' Icc s u ∪ g '' Icc u t := by rw [← image_union, Icc_union_Icc_eq_Icc hsu hut]
  have c1 := (D.arc_compact hs hu1).isClosed
  have c2 := (D.arc_compact hu0 ht).isClosed
  have n1 : (g '' Icc s u).Nonempty := arc_ne hsu
  have n2 : (g '' Icc u t).Nonempty := arc_ne hut
  have hnear : ∀ r, near (g '' Icc s t) r = near (g '' Icc s u) r ∪ near (g '' Icc u t) r := by
    intro r
    ext z
    rw [hun, mem_union, mem_near (c1.union c2) (n1.inl), mem_near c1 n1, mem_near c2 n2]
    constructor
    · rintro ⟨p, hp | hp, h⟩
      exacts [Or.inl ⟨p, hp, h⟩, Or.inr ⟨p, hp, h⟩]
    · rintro (⟨p, hp, h⟩ | ⟨p, hp, h⟩)
      exacts [⟨p, Or.inl hp, h⟩, ⟨p, Or.inr hp, h⟩]
  apply le_antisymm
  · refine le_of_tendsto_of_tendsto' l (l1.add l2) fun r => area_le_add ?_
    rw [hnear r, inter_union_distrib_left]
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨ρ, hρ, b⟩ := D.balls (g u) (D.maps u ⟨hu0, hu1⟩) ε (by exact_mod_cast hε)
    have hdis : Disjoint (g '' Icc s u \ Metric.ball (g u) (ρ / 2)) (g '' Icc u t) := by
      rw [Set.disjoint_left]
      rintro _ ⟨⟨a, ha, rfl⟩, hn⟩ ⟨b, hb, hab⟩
      have e := D.inj (Icc_sub hu0 ht hb) (Icc_sub hs hu1 ha) hab
      have e' : a = u := le_antisymm ha.2 (e ▸ hb.1)
      exact hn (e' ▸ Metric.mem_ball_self (by positivity))
    obtain ⟨δ₀, hδ₀, hsep⟩ := sep ((D.arc_compact hs hu1).diff Metric.isOpen_ball) c2 hdis
    refine le_of_tendsto_of_tendsto (l1.add l2) (l.add tendsto_const_nhds) ?_
    filter_upwards [b, ev_small (show 0 < δ₀ / 2 by positivity), ev_small (half_pos hρ)] with r h1 h2 h3
    refine le_trans ?_ (add_le_add le_rfl h1)
    unfold area
    rw [← add_mul, ← add_mul]
    refine mul_le_mul' ?_ le_rfl
    simp only [univ_inter]
    rw [hnear r, ← measure_union_add_inter _ isClosed_near.measurableSet]
    refine add_le_add le_rfl (measure_mono ?_)
    rintro z ⟨hz1, hz2⟩
    refine ⟨?_, near_mono (D.arc_sub hs hu1) n1 hz1⟩
    obtain ⟨p, hp, hzp⟩ := (mem_near c1 n1).1 hz1
    obtain ⟨q, hq, hzq⟩ := (mem_near c2 n2).1 hz2
    by_cases hpb : p ∈ Metric.ball (g u) (ρ / 2)
    · have h4 : dist p (g u) < ρ / 2 := hpb
      have := dist_triangle z p (g u)
      show dist z (g u) < ρ
      linarith
    · have h4 := hsep p ⟨hp, hpb⟩ q hq
      have := dist_triangle_left p q z
      linarith

/-- Short arcs have small content. -/
theorem len_small (D : Data d T g) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {η : ℝ≥0∞} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → |s - u| < ε → |t - u| < ε → len d g s t ≤ η := by
  obtain ⟨ρ, hρ, b⟩ := D.balls (g u) (D.maps u hu) η hη
  have hc : ContinuousAt g u := D.cont.continuousAt (Ioo_mem_nhds hu.1 hu.2)
  obtain ⟨ε, hε, h⟩ := Metric.continuousAt_iff.1 hc (ρ / 2) (by positivity)
  refine ⟨ε, hε, fun s t hs hst ht h1 h2 => ?_⟩
  refine le_of_tendsto (D.tendsto_len hs hst ht) ?_
  filter_upwards [b, ev_small (half_pos hρ)] with r h3 h4
  refine (area_mono ?_).trans h3
  rintro z ⟨-, hz⟩
  refine ⟨?_, near_mono (D.arc_sub hs ht) (arc_ne hst) hz⟩
  obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := (mem_near (D.arc_compact hs ht).isClosed (arc_ne hst)).1 hz
  have h5 : dist (g a) (g u) < ρ / 2 := by
    apply h
    rw [abs_lt] at h1 h2
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2]
  have := dist_triangle z (g a) (g u)
  show dist z (g u) < ρ
  linarith

/-- The signed content from the time `1/2`. -/
def height (d : ℝ) (g : ℝ → ℂ) (u : ℝ) : ℝ :=
  if 1 / 2 ≤ u then (len d g (1 / 2) u).toReal else -(len d g u (1 / 2)).toReal

theorem height_sub (D : Data d T g) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) :
    height d g t - height d g s = (len d g s t).toReal := by
  have h2 : (0 : ℝ) < 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) < 1 := by norm_num
  unfold height
  by_cases a : 1 / 2 ≤ s
  · rw [ite_eq_left (a.trans hst), ite_eq_left a, D.len_add h2 a hst ht,
      ENNReal.toReal_add (D.len_ne_top h2 a (hst.trans_lt ht)) (D.len_ne_top hs hst ht)]
    ring
  · have a' := (not_le.1 a).le
    rw [ite_eq_right a]
    by_cases b : 1 / 2 ≤ t
    · rw [ite_eq_left b, D.len_add hs a' b ht, ENNReal.toReal_add (D.len_ne_top hs a' h1) (D.len_ne_top h2 b ht)]
      ring
    · have b' := (not_le.1 b).le
      rw [ite_eq_right b, D.len_add hs hst b' h1,
        ENNReal.toReal_add (D.len_ne_top hs hst ht) (D.len_ne_top (hs.trans_le hst) b' h1)]
      ring

theorem continuous_height (D : Data d T g) : Continuous fun u : Ioo (0 : ℝ) 1 => height d g u := by
  rw [Metric.continuous_iff]
  intro u ε hε
  obtain ⟨δ, hδ, h⟩ := D.len_small u.2 (η := ENNReal.ofReal (ε / 2)) (by simpa using hε)
  refine ⟨δ, hδ, fun x hx => ?_⟩
  have hx' : |(x : ℝ) - u| < δ := hx
  have h0 : |(u : ℝ) - u| < δ := by simpa using hδ
  have fin : ∀ {a : ℝ≥0∞}, a ≤ ENNReal.ofReal (ε / 2) → a.toReal < ε := fun ha =>
    (ENNReal.toReal_le_of_le_ofReal (by positivity) ha).trans_lt (by linarith)
  rw [Real.dist_eq]
  rcases le_total (x : ℝ) u with hxu | hxu
  · rw [abs_sub_comm, D.height_sub x.2.1 hxu u.2.2, abs_of_nonneg ENNReal.toReal_nonneg]
    exact fin (h x u x.2.1 hxu u.2.2 hx' h0)
  · rw [D.height_sub u.2.1 hxu x.2.2, abs_of_nonneg ENNReal.toReal_nonneg]
    exact fin (h u x u.2.1 hxu x.2.2 h0 hx')

/-- The contents of the arcs come from a measure on the times. -/
theorem exists_measure (D : Data d T g) : ∃ m : Measure ℝ, m (Ioo 0 1)ᶜ = 0 ∧
    (∀ s t : ℝ, 0 < s → s ≤ t → t < 1 → m (Icc s t) = len d g s t) ∧ ∀ t : ℝ, m {t} = 0 := by
  have : CompactIccSpace (Ioo (0 : ℝ) 1) := ⟨fun {a b} => by
    rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
    have : ((↑) : Ioo (0 : ℝ) 1 → ℝ) '' Icc a b = Icc (a : ℝ) b := by
      ext x
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact hy
      · intro hx
        exact ⟨⟨x, a.2.1.trans_le hx.1, hx.2.trans_lt b.2.2⟩, hx, rfl⟩
    rw [this]
    exact isCompact_Icc⟩
  let F : StieltjesFunction (Ioo (0 : ℝ) 1) :=
    { toFun := fun u => height d g u
      mono' := fun a b hab => by
        have := D.height_sub a.2.1 hab b.2.2
        have h0 : 0 ≤ (len d g a b).toReal := ENNReal.toReal_nonneg
        show height d g a ≤ height d g b
        linarith
      right_continuous' := fun x => D.continuous_height.continuousWithinAt }
  have hF : ∀ x, Function.leftLim F x = F x := fun x =>
    ContinuousWithinAt.leftLim_eq (D.continuous_height.continuousWithinAt)
  have hsing : ∀ x, F.measure {x} = 0 := fun x => by
    rw [F.measure_singleton, hF, sub_self, ENNReal.ofReal_zero]
  refine ⟨F.measure.map (↑), ?_, fun s t hs hst ht => ?_, fun t => ?_⟩
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Ioo.compl]
    convert measure_empty (μ := F.measure)
    ext x
    simp
  · rw [Measure.map_apply measurable_subtype_coe measurableSet_Icc]
    have e : ((↑) : Ioo (0 : ℝ) 1 → ℝ) ⁻¹' Icc s t = Icc ⟨s, hs, hst.trans_lt ht⟩ ⟨t, hs.trans_le hst, ht⟩ := by
      ext x
      exact Iff.rfl
    rw [e, F.measure_Icc, hF]
    show ENNReal.ofReal (height d g t - height d g s) = _
    rw [D.height_sub hs hst ht, ENNReal.ofReal_toReal (D.len_ne_top hs hst ht)]
  · rw [Measure.map_apply measurable_subtype_coe (measurableSet_singleton t)]
    by_cases h : t ∈ Ioo (0 : ℝ) 1
    · convert hsing ⟨t, h⟩
      ext x
      simp [Subtype.ext_iff]
    · convert measure_empty (μ := F.measure)
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
      rintro rfl
      exact h x.2

end Data

end MoT.N23.Arcs
