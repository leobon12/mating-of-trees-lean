import MoT.S33J1B
import MoT.S33J1A

/-!
# Pieces 29.N3c, 33.J1, part C: boundary points of a disk of the welding which are visited once (deterministic)

`Idx.touch`: let `U` be the disk of the jump `v`, with the chart `(d.piece n).F ∘ G`. If the boundary point over the real `y` is visited once, at the capacity
time `t u₀`, then the contour time `u₀` is a passage time `τ_v(H)` of the circle of `v`, and `y` is the point of this circle at the height `H`. A few values of
`y` are excluded (`Bad`): at most one for each of five points.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}
  {n : ℕ} {l : ℝ} {g : HField} {b : Fin 1 → Curve} {U : Region} {s : Side} {v : ℝ≥0} {G : SphereMap}

theorem contour_mem (F : Forest γ s) (u : ℝ≥0) : contourPt γ bare F u ∈ filled F :=
  .inr (.inl (.inr ⟨s, F, u, by simp [only], rfl⟩))

theorem disk_mem (F : Forest γ s) (hv : v ∈ Lev.jumps F.path) {z : ℂ} (hz : 0 < z.im) : diskPt γ bare F v (pt z) ∈ filled F :=
  .inr (.inr ⟨s, F, v, z, by simp [only], hv, hz, rfl⟩)

theorem bead_mem {r : RawChain HField} {i : ℕ} (hi : (r i).isSome) {w : Sph} (hw : w ∈ closure half) (hp : w ≠ pole) : beadPt r i w ∈ pts γ r (noForest γ) := by
  obtain ⟨z, rfl⟩ := OnePoint.ne_infty_iff_exists.1 hp
  exact .inr (.inl (.inl (.inl ⟨i, z, hi, N1_1.mem_closure_half hw, rfl⟩)))

theorem continuous_diskPt (F : Forest γ s) (v : ℝ≥0) : Continuous fun w : Sph => diskPt γ bare F v w := by
  unfold diskPt
  refine continuous_const.prodMk (continuous_const.prodMk ?_)
  exact continuous_const.update s (continuous_const.update v continuous_id)

theorem continuous_beadPt (r : RawChain HField) (i : ℕ) : Continuous fun w : Sph => beadPt r i w := by
  unfold beadPt
  refine continuous_const.prodMk (Continuous.prodMk (continuous_pi fun j => ?_) continuous_const)
  by_cases h : j = i
  · simp only [h, ite_true]; exact continuous_id
  · simp only [h, ite_false]; exact continuous_const

/-- The points over the real line on the boundary of a disk of the welding. -/
theorem Idx.real_mem (I : Idx γ x d φ U s v n l g b G) (y : ℝ) : G (realPt y) ∈ closure half ∧ G (realPt y) ∉ half ∩ (d.piece n).F ⁻¹' U ∧
    G (realPt y) ∈ closure (half ∩ (d.piece n).F ⁻¹' U) := by
  have h1 : G (realPt y) ∈ closure (half ∩ (d.piece n).F ⁻¹' U) := by
    rw [N77_3Fin.closure_eq I.chart]; exact mem_image_of_mem _ (N9_8.realPt_mem_closure_half y)
  refine ⟨closure_mono inter_subset_left h1, fun h2 => ?_, h1⟩
  have h3 := N25_6.extended_half_maps_frontier I.chart inter_subset_left (I.chart.1.1.1.frontier_eq ▸ N4_5B.realPt_mem_frontier y)
  rw [I.chart.1.2.1.1.frontier_eq] at h3
  exact h3.2 h2

variable (W : Glue γ x t d φ)
include W

/-- The gluing on the closed disk. -/
theorem Idx.closed (I : Idx γ x d φ U s v n l g b G) {y : ℝ} (hy : G (realPt y) ≠ pole) :
    diskPt γ bare (forestOf γ x s) v (realPt y) ∈ filled (forestOf γ x s) ∧
      φ s (diskPt γ bare (forestOf γ x s) v (realPt y)) = beadPt (forget (mid γ (one x))) n (G (realPt y)) := by
  set F := forestOf γ x s
  set r := forget (mid γ (one x))
  let z : ℕ → ℂ := fun k => (y : ℂ) + ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) * Complex.I
  have hzim : ∀ k, 0 < (z k).im := fun k => by
    have : (z k).im = 1 / ((k : ℝ) + 1) := by
      simp only [z, Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
    rw [this]; positivity
  have hz : Tendsto z atTop (𝓝 (y : ℂ)) := by
    have h1 := (Complex.continuous_ofReal.tendsto (0 : ℝ)).comp tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 := (h1.mul_const Complex.I).const_add (y : ℂ)
    simpa [z] using h2
  have hG : Tendsto (fun k => G (pt (z k))) atTop (𝓝 (G (realPt y))) :=
    (I.chart.2 (realPt y) (N9_8.realPt_mem_closure_half y)).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨(OnePoint.continuous_coe.tendsto _).comp hz, Eventually.of_forall fun k => subset_closure ⟨z k, hzim k, rfl⟩⟩)
  have hB : Tendsto (fun k => beadPt r n (G (pt (z k)))) atTop (𝓝 (beadPt r n (G (realPt y)))) := ((continuous_beadPt r n).tendsto _).comp hG
  have hs : (r n).isSome := bead_some I.bead
  have hK := hB.isCompact_insert_range
  have hKs : insert (beadPt r n (G (realPt y))) (range fun k => beadPt r n (G (pt (z k)))) ⊆ pts γ r (noForest γ) := by
    rintro _ (rfl | ⟨k, rfl⟩)
    · exact bead_mem hs (I.real_mem y).1 hy
    · have h1 := (I.chart.1.2.2.1.mapsTo ⟨z k, hzim k, rfl⟩).1
      exact bead_mem hs (subset_closure h1) (half_ne h1).2
  have hc := (W.weld.proper s _ hKs hK).isClosed
  have hD : Tendsto (fun k => diskPt γ bare F v (pt (z k))) atTop (𝓝 (diskPt γ bare F v (realPt y))) :=
    ((continuous_diskPt F v).tendsto _).comp ((OnePoint.continuous_coe.tendsto _).comp hz)
  have hm : ∀ k, diskPt γ bare F v (pt (z k)) ∈ filled F := fun k => disk_mem F I.jump (hzim k)
  have h1 := hc.mem_of_tendsto hD (Eventually.of_forall fun k => ⟨hm k, mem_preimage.2 (by rw [I.disk _ (hzim k)]; exact .inr ⟨k, rfl⟩)⟩)
  refine ⟨h1.1, ?_⟩
  have h2 := (W.weld.cont s _ h1.1).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hD, Eventually.of_forall hm⟩)
  refine tendsto_nhds_unique h2 (hB.congr fun k => ?_)
  exact (I.disk _ (hzim k)).symm

/-- The two contours are glued at equal times. -/
theorem Glue.both (u : ℝ≥0) (s : Side) : φ s (contourPt γ bare (forestOf γ x s) u) = φ .left (contourPt γ bare (forestOf γ x .left) u) := by
  cases s
  · rfl
  · refine ((W.weld.fibres (.left, contourPt γ bare (forestOf γ x .left) u) (.right, contourPt γ bare (forestOf γ x .right) u)
      (contour_mem _ u) (contour_mem _ u)).2 (.rel _ _ ⟨u, rfl, rfl⟩)).symm

/-- Where the chord is when the contour is at a point of the bead `n`. -/
theorem Glue.run (hn : mid γ (one x) n = some (l, g, b)) {w : Sph} (h0 : w ≠ pt 0) (h1 : w ≠ pole) {u : ℝ≥0} {s : Side}
    (h : φ s (contourPt γ bare (forestOf γ x s) u) = beadPt (forget (mid γ (one x))) n w) : pt ((capOf x.2).η (t u)) = (d.piece n).F w := by
  rw [W.both] at h
  have h2 : (φ .left (contourPt γ bare (forestOf γ x .left) u)).2.1 n = w := by rw [h]; simp [beadPt]
  have h3 := (W.bead n l g b hn).2 u
  simp only [h2] at h3
  exact h3 h0 h1

omit W in
/-- The points of a filled forest. -/
theorem filled_cases {F : Forest γ s} {q : Pos} (hq : q ∈ filled F) :
    q = origin ∨ (∃ u, q = contourPt γ bare F u) ∨ ∃ v ∈ Lev.jumps F.path, ∃ z : ℂ, 0 < z.im ∧ q = diskPt γ bare F v (pt z) := by
  have hF : ∀ {s'' : Side} {F' : Forest γ s''}, only s F s'' = some F' → ∃ h : s'' = s, F' = h ▸ F := fun {s'' F'} h => by
    by_cases hs : s'' = s
    · subst hs
      refine ⟨rfl, ?_⟩
      rw [only, Function.update_self] at h
      exact (Option.some.inj h).symm
    · rw [only, Function.update_of_ne hs] at h; exact absurd h (by simp [noForest])
  rcases hq with h | ((⟨i, z, hi, -⟩ | ⟨S, hS, -⟩) | ⟨s'', F', u, h, rfl⟩) | ⟨s'', F', v', z, h, hv', hz, rfl⟩
  · exact .inl h
  · exact absurd hi (by simp [bare])
  · obtain ⟨-, i, hi, -⟩ := hS; exact absurd hi (by simp [bare])
  · obtain ⟨rfl, rfl⟩ := hF h; exact .inr (.inl ⟨u, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := hF h; exact .inr (.inr ⟨v', hv', z, hz, rfl⟩)

/-- A boundary point of a disk of the welding is on the contour. -/
theorem Idx.on_contour (I : Idx γ x d φ U s v n l g b G) {y : ℝ} (h0 : G (realPt y) ≠ pt 0) (h1 : G (realPt y) ≠ pole)
    (hO : ∀ s', φ s' origin ≠ beadPt (forget (mid γ (one x))) n (G (realPt y))) :
    ∃ s' u, φ s' (contourPt γ bare (forestOf γ x s') u) = beadPt (forget (mid γ (one x))) n (G (realPt y)) := by
  obtain ⟨k1, k2, k3⟩ := I.real_mem y
  obtain ⟨s', q, hq, hqφ⟩ := W.weld.onto _ (bead_mem (bead_some I.bead) k1 h1)
  rcases filled_cases hq with rfl | ⟨u, rfl⟩ | ⟨v', hv', z, hz, rfl⟩
  · exact absurd hqφ (hO s')
  · exact ⟨s', u, hqφ⟩
  · exfalso
    obtain ⟨i, l', g', b', hi, U', G', hU', hG', -, hdisk⟩ := W.weld.disks s' v' hv'
    obtain ⟨rfl, h3⟩ := beadPt_inj ((hdisk z hz).symm.trans hqφ).symm h0 h1
    have hwU : G (realPt y) ∈ U' := by rw [h3]; exact hG'.1.2.2.1.mapsTo ⟨z, hz, rfl⟩
    rw [I.bead] at hi
    simp only [Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨-, -, rfl⟩ := hi
    obtain ⟨p, hp, hp'⟩ := mem_closure_iff.1 k3 U' hG'.1.2.1.1 hwU
    have h4 := S28C3.comp_meet hU' I.comp hp hp'
    exact k2 (h4 ▸ hwU)

/-- If the contour is at the point `Z` only at the time `u`, then the points of the forests over `Z` are the contour points of time `u`. -/
theorem Glue.single {Z : Pos} {u : ℝ≥0} (hu : ∀ (s' : Side) (u' : ℝ≥0), φ s' (contourPt γ bare (forestOf γ x s') u') = Z → u' = u)
    {a c : Side × Pos} (h : Relation.EqvGen (EqualTime (forestOf γ x)) a c) (hZ : φ .left (contourPt γ bare (forestOf γ x .left) u) = Z) :
    a.2 = contourPt γ bare (forestOf γ x a.1) u ↔ c.2 = contourPt γ bare (forestOf γ x c.1) u := by
  induction h with
  | rel a c h =>
    obtain ⟨u', rfl, rfl⟩ := h
    have key : ∀ s₁ s₂ : Side, contourPt γ bare (forestOf γ x s₁) u' = contourPt γ bare (forestOf γ x s₁) u →
        contourPt γ bare (forestOf γ x s₂) u' = contourPt γ bare (forestOf γ x s₂) u := fun s₁ s₂ h => by
      rw [hu s₁ u' (by rw [h, W.both, hZ])]
    exact ⟨key .left .right, key .right .left⟩
  | refl a => exact Iff.rfl
  | symm a c _ ih => exact ih.symm
  | trans a c e _ _ ih1 ih2 => exact ih1.trans ih2

/-- **A point which is visited once.** -/
theorem Idx.touch (I : Idx γ x d φ U s v n l g b G) (hx : IsCadlag (forestOf γ x s).path) (hc : Lev.IsLooptreeCore (forestOf γ x s).path) {y : ℝ} {u₀ : ℝ≥0}
    (h0 : G (realPt y) ≠ pt 0) (h1 : G (realPt y) ≠ pole)
    (hO : ∀ s', φ s' origin ≠ beadPt (forget (mid γ (one x))) n (G (realPt y)))
    (hv : (d.piece n).F (G (realPt y)) = pt ((capOf x.2).η (t u₀))) (honce : ∀ q, (capOf x.2).η q = (capOf x.2).η (t u₀) → q = t u₀) :
    ∃ H ∈ Icc 0 (Lev.jump (forestOf γ x s).path v), H = Lev.height (forestOf γ x s).path v u₀ ∧ (forestOf γ x s).onCircle v H = realPt y ∧
      Lev.circleTime (forestOf γ x s).path v H = u₀ := by
  obtain ⟨m1, m2⟩ := I.closed W h1
  -- a contour time at this point is `u₀`
  have hu : ∀ (s' : Side) (u : ℝ≥0), φ s' (contourPt γ bare (forestOf γ x s') u) = beadPt (forget (mid γ (one x))) n (G (realPt y)) → u = u₀ :=
    fun s' u h => W.time.mono.injective (honce _ (pt_inj ((W.run I.bead h0 h1 h).trans hv)))
  obtain ⟨s', u, hqφ⟩ := I.on_contour W h0 h1 hO
  obtain rfl := hu _ _ hqφ
  have hpt : diskPt γ bare (forestOf γ x s) v (realPt y) = contourPt γ bare (forestOf γ x s) u :=
    (W.single hu ((W.weld.fibres (s', contourPt γ bare (forestOf γ x s') u) (s, diskPt γ bare (forestOf γ x s) v (realPt y)) (contour_mem _ u) m1).1
      (hqφ.trans m2.symm)) (by rw [← W.both u s']; exact hqφ)).1 rfl
  -- read the coordinate of the disk
  have h2 := congrFun (congrFun (congrArg (fun q : Pos => q.2.2) hpt) s) v
  have h3 : realPt y = (forestOf γ x s).onCircle v (Lev.height (forestOf γ x s).path v u) := by
    simp only [diskPt, contourPt, Forest.vec, Function.update_self] at h2
    exact h2
  have hH := height_mem hx (t := u) I.jump
  refine ⟨_, hH, rfl, h3.symm, ?_⟩
  have h4 := circle_contour hx hc I.jump hH
  rw [← h3] at h4
  exact hu s _ (h4 ▸ m2)

end MoT.S33J1
