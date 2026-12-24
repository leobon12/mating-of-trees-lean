import MoT.Sk27Def
import MoT.S27F6H

/-!
# Piece 27.G2, part A: the gluing map exists and is continuous (`40-forest` 660-757), deterministic

`exists_glues`: a map with the formulas `Glues` exists. `glue_cont`: *every* map with these formulas is continuous.

Every point of a filled forest is the point of a time (`cases_time`). Well defined: contour against contour by `g1_access`, circle against contour by
`g1_circle` with `Disks.circle`, each time through `Trace.links`; disk against disk by `Disks.lift`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27GA

open MoT.For MoT.Lev MoT.Sfc MoT.Sk27 MoT.Sec27 MoT.S27F6 MoT.Pf.S27_G1
open MoT.Sec27G1 (Linked recPath IsCut)

variable {γ : ℝ} {m : RawChain (Dec hWin 1)} {F : (s : Side) → Forest γ s} {z : ℝ≥0 → ℝ × ℝ} {ℓ : ℝ≥0 → ℝ≥0} {b : ℝ≥0 → Pos}
  {α : ℝ≥0 → ℝ≥0 → Sph} {idx : ℝ≥0 → ℕ} {emb : ℝ≥0 → SphereMap} {s : Side} {v v' u u' t t' : ℝ≥0}

/-! ## Times -/

theorem link_b (C : HalfCut γ m F z ℓ b α idx emb) {j : Side} (h : Linked (sidePath z j) u u') : b u = b u' :=
  (C.trace.links _ _).2 (.rel _ _ ⟨j, h⟩)

/-- The two ends of a gap have the same point. -/
theorem ends (C : HalfCut γ m F z ℓ b α idx emb) (v : ℝ≥0) : b (invL ℓ v) = b (invR ℓ v) := by
  rcases (Pf.S27_G1.invL_le_invR C.cut.clock v).eq_or_lt with e | hv
  · rw [e]
  obtain ⟨i, h1, -⟩ := C.cut.ends v hv
  refine link_b C (j := i) ((linked_of_le hv.le).2 ⟨h1.symm, fun u hu => ?_⟩)
  rcases hu.1.eq_or_lt with e | h2
  · rw [e]
  rcases hu.2.eq_or_lt with e | h3
  · rw [e]; exact h1.ge
  exact (C.cut.above v i u ⟨h2, h3⟩).le

theorem jump_eq (C : HalfCut γ m F z ℓ b α idx emb) (s : Side) (v : ℝ≥0) :
    jump (F s).path v = sidePath z s (invR ℓ v) - sidePath z s (invL ℓ v) := by rw [C.path s]; exact jump_rec C.cut s v

theorem gap (C : HalfCut γ m F z ℓ b α idx emb) (hv : v ∈ jumps (F s).path) : v ∈ gapLabels ℓ := by
  rw [C.path s] at hv; exact gap_of_jump C.cut hv

theorem side_unique (C : HalfCut γ m F z ℓ b α idx emb) {s' : Side} (h : v ∈ jumps (F s).path) (h' : v ∈ jumps (F s').path) : s' = s := by
  have h2 := (g1_record C.cut).2.2 v
  rw [← C.path, ← C.path] at h2
  cases s <;> cases s' <;> first | rfl | exact absurd ‹v ∈ jumps (F .right).path› (h2 ‹_›)

theorem side_exists (C : HalfCut γ m F z ℓ b α idx emb) (hv : v ∈ gapLabels ℓ) : ∃ s, v ∈ jumps (F s).path := by
  obtain ⟨i, -, h⟩ := C.cut.ends v hv
  refine ⟨i.opp, ?_⟩
  show 0 < jump (F i.opp).path v
  rw [jump_eq C]; linarith

/-! ## The map is well defined -/

/-- Contour against contour. -/
theorem contour_contour (C : HalfCut γ m F z ℓ b α idx emb) (h : contourPt γ bare (F s) t = contourPt γ bare (F s) t') :
    b (invR ℓ t) = b (invR ℓ t') := by
  have key : ∀ {t t' : ℝ≥0}, t < t' → loopDist (F s).path t t' = 0 → b (invR ℓ t) = b (invR ℓ t') := by
    intro t t' ht h
    rw [C.path s] at h
    rw [← ends C t, ← ends C t']
    exact link_b C ((g1_access C.cut s ht).2 h)
  have h0 := (contourPt_inj (C.reg s)).1 h
  rcases lt_trichotomy t t' with h1 | h1 | h1
  · exact key h1 ((contour_eq_iff (C.reg s).path).1 h0)
  · rw [h1]
  · exact (key h1 ((contour_eq_iff (C.reg s).path).1 h0.symm)).symm

/-- Two times of one gap at the same place of the disk. -/
theorem place (C : HalfCut γ m F z ℓ b α idx emb) (hv : v ∈ gapLabels ℓ) (hu : u ∈ Icc (invL ℓ v) (invR ℓ v))
    (hu' : u' ∈ Icc (invL ℓ v) (invR ℓ v)) (h : α v u = α v u') : b u = b u' := by
  rw [C.disks.lift v hv u hu, C.disks.lift v hv u' hu', h]

theorem diskPt_inj {F : Forest γ s} {w w' : Sph} (h : diskPt γ bare F v w = diskPt γ bare F v w') : w = w' := by
  rw [diskPt_eq, diskPt_eq, pos_ext] at h
  simpa using h.2 v

theorem onCircle_ends {F : Forest γ s} (R : Reg F) (hv : v ∈ jumps F.path) {y : ℝ} (hy : y = 0 ∨ y = jump F.path v) : F.onCircle v y = pole := by
  unfold Forest.onCircle
  rw [ite_eq_left hv, bdryPt_eq]
  have h0 : bp (rootLen γ (F.disk v).rep) 0 = pole := bp_zero
  have h1 := (R.disk v hv).bp_end
  rcases hy with rfl | rfl <;> cases s
  · show bp _ (jump F.path v - 0) = pole; rwa [sub_zero]
  · exact h0
  · show bp _ (jump F.path v - jump F.path v) = pole; rwa [sub_self]
  · exact h1

/-- The root of the disk is the contour point of the jump. -/
theorem root_eq {F : Forest γ s} (R : Reg F) (hv : v ∈ jumps F.path) : diskPt γ bare F v pole = contourPt γ bare F v := by
  have h : F.vec v v = pole := onCircle_ends R hv (Or.inr (height_self R.path v))
  rw [← h, diskPt_vec]

/-- Disk against contour. -/
theorem disk_contour (C : HalfCut γ m F z ℓ b α idx emb) (hv : v ∈ jumps (F s).path) (hu : u ∈ Icc (invL ℓ v) (invR ℓ v))
    (h : diskPt γ bare (F s) v (α v u) = contourPt γ bare (F s) t) : b u = b (invR ℓ t) := by
  have R := C.reg s
  have hg := gap C hv
  have hLR := Pf.S27_G1.invL_le_invR C.cut.clock v
  have hcl : α v u ∈ closure half := C.disks.onto v hg ▸ mem_image_of_mem _ hu
  have hm : contourPt γ bare (F s) t ∈ closedDisk (F s) v ∩ range (contourPt γ bare (F s)) := ⟨⟨α v u, hcl, h⟩, t, rfl⟩
  rw [disk_circle R hv] at hm
  obtain ⟨y, hy, hyt⟩ := hm
  have hyt' : contourPt γ bare (F s) (circleTime (F s).path v y) = contourPt γ bare (F s) t := hyt
  have hαy : α v u = (F s).onCircle v y := diskPt_inj (h.trans (hyt'.symm.trans (diskPt_circle R hv hy).symm))
  by_cases he : y = 0 ∨ y = jump (F s).path v
  · rw [onCircle_ends R hv he] at hαy
    rw [place C hg hu ⟨hLR, le_rfl⟩ (hαy.trans (C.disks.root v hg).2.symm)]
    refine contour_contour C (s := s) ?_
    rw [← root_eq R hv, ← hαy, h]
  · have h0 : 0 < y := hy.1.lt_of_ne fun e => he (Or.inl e.symm)
    have h1 : y < jump (F s).path v := hy.2.lt_of_ne fun e => he (Or.inr e)
    rw [← contour_contour C hyt', ← ends C]
    rw [C.path s] at h1 hv ⊢
    obtain ⟨q, hq, hqI, hql⟩ := g1_circle C.cut s hv h0 h1
    have hqv : sidePath z s q = sidePath z s (invL ℓ v) + y := hq.1.2
    have hlt := invR_lt_invL C.cut.clock (passage_access C.cut s h0 h1).1
    have hsuf := ((linked_of_le (hqI.2.trans hlt).le).1 hql).2
    have hαq := C.disks.circle s v (by rw [C.path s]; exact hv) q hqI fun w hw => hsuf w ⟨hw.1, hw.2.trans hlt.le⟩
    have hqy : coord s (z q) - coord s (z (invL ℓ v)) = y := by
      have : coord s (z q) = coord s (z (invL ℓ v)) + y := hqv
      rw [this]; ring
    rw [hqy] at hαq
    rw [place C hg hu ⟨hqI.1.le, hqI.2.le⟩ (hαy.trans hαq.symm)]
    exact link_b C hql

/-- `p` is a point of the filled forest `s` at the time `u` of the curve. -/
def At (F : (s : Side) → Forest γ s) (ℓ : ℝ≥0 → ℝ≥0) (α : ℝ≥0 → ℝ≥0 → Sph) (s : Side) (p : Pos) (u : ℝ≥0) : Prop :=
  (∃ t, p = contourPt γ bare (F s) t ∧ u = invR ℓ t) ∨
    ∃ v ∈ jumps (F s).path, u ∈ Icc (invL ℓ v) (invR ℓ v) ∧ p = diskPt γ bare (F s) v (α v u)

theorem at_unique (C : HalfCut γ m F z ℓ b α idx emb) {p : Pos} (h : At F ℓ α s p u) (h' : At F ℓ α s p u') : b u = b u' := by
  rcases h with ⟨t, rfl, rfl⟩ | ⟨v, hv, hu, rfl⟩ <;> rcases h' with ⟨t', h2, rfl⟩ | ⟨v', hv', hu', h2⟩
  · exact contour_contour C h2
  · exact (disk_contour C hv' hu' h2.symm).symm
  · exact disk_contour C hv hu h2
  · have mem : ∀ {v u : ℝ≥0}, v ∈ jumps (F s).path → u ∈ Icc (invL ℓ v) (invR ℓ v) → diskPt γ bare (F s) v (α v u) ∈ closedDisk (F s) v :=
      fun {v u} hv hu => ⟨_, (C.disks.onto v (gap C hv) ▸ mem_image_of_mem _ hu : α v u ∈ closure half), rfl⟩
    by_cases e : v = v'
    · subst e; exact place C (gap C hv) hu hu' (diskPt_inj h2)
    · exact absurd (h2 ▸ mem hv' hu') (disjoint_left.1 (disk_disk (C.reg s) hv hv' e) (mem hv hu))

/-- **The gluing map exists.** -/
theorem exists_glues (C : HalfCut γ m F z ℓ b α idx emb) : ∃ φ, Glues γ F ℓ b α φ := by
  let φ : Side → Pos → Pos := fun s p => if h : ∃ u, At F ℓ α s p u then b h.choose else origin
  have key : ∀ s p u, At F ℓ α s p u → φ s p = b u := fun s p u h => by
    have hex : ∃ u, At F ℓ α s p u := ⟨u, h⟩
    have e : φ s p = b hex.choose := dite_eq_left hex
    rw [e]; exact at_unique C hex.choose_spec h
  exact ⟨φ, fun s t => key _ _ _ (Or.inl ⟨t, rfl, rfl⟩), fun s v hv u hu => key _ _ _ (Or.inr ⟨v, hv, hu, rfl⟩)⟩

/-! ## Every map with these formulas -/

variable {φ : Side → Pos → Pos}

theorem glue_at (G : Glues γ F ℓ b α φ) {p : Pos} (h : At F ℓ α s p u) : φ s p = b u := by
  rcases h with ⟨t, rfl, rfl⟩ | ⟨v, hv, hu, rfl⟩
  exacts [G.contour s t, G.disk s v hv u hu]

/-- Every point of the filled forest is the point of a time. -/
theorem cases_time (C : HalfCut γ m F z ℓ b α idx emb) {p : Pos} (hp : p ∈ filled (F s)) : ∃ u, At F ℓ α s p u := by
  rw [filled_eq (C.reg s)] at hp
  rcases hp with ⟨t, rfl⟩ | hp
  · exact ⟨_, Or.inl ⟨t, rfl, rfl⟩⟩
  · obtain ⟨v, hv, w, hw, rfl⟩ := mem_iUnion₂.1 hp
    obtain ⟨u, hu, rfl⟩ : w ∈ α v '' Icc (invL ℓ v) (invR ℓ v) := by rw [C.disks.onto v (gap C hv)]; exact hw
    exact ⟨u, Or.inr ⟨v, hv, hu, rfl⟩⟩

theorem at_filled (C : HalfCut γ m F z ℓ b α idx emb) {p : Pos} (h : At F ℓ α s p u) : p ∈ filled (F s) := by
  rw [filled_eq (C.reg s)]
  rcases h with ⟨t, rfl, -⟩ | ⟨v, hv, hu, rfl⟩
  · exact Or.inl ⟨t, rfl⟩
  · exact Or.inr (mem_iUnion₂.2 ⟨v, hv, _, (C.disks.onto v (gap C hv) ▸ mem_image_of_mem _ hu : α v u ∈ closure half), rfl⟩)

/-- Every time is the time of a point. -/
theorem time_cases (C : HalfCut γ m F z ℓ b α idx emb) (u : ℝ≥0) : ∃ s p, At F ℓ α s p u := by
  have hu := mem_level C.cut.clock u
  rcases hu.2.eq_or_lt with e | h
  · exact ⟨.left, _, Or.inl ⟨_, rfl, e⟩⟩
  · obtain ⟨s, hs⟩ := side_exists C (show ℓ u ∈ gapLabels ℓ from hu.1.trans_lt h)
    exact ⟨s, _, Or.inr ⟨_, hs, hu, rfl⟩⟩

/-- A point at a time up to `M` lies in the stage of the label of `M`. -/
theorem at_stage (C : HalfCut γ m F z ℓ b α idx emb) {p : Pos} (h : At F ℓ α s p u) {M : ℝ≥0} (hM : u ≤ M) :
    p.1 ≤ lineCoord (F s).path (ℓ M) := by
  have mono : ∀ {v}, v ≤ ℓ M → lineCoord (F s).path v ≤ lineCoord (F s).path (ℓ M) := fun h =>
    neg_le_neg (inf_mono (C.reg s).path le_rfl zero_le h)
  rcases h with ⟨t, rfl, rfl⟩ | ⟨v, hv, hu, rfl⟩
  · rw [contourPt_fst]
    exact mono ((clock_invR C.cut.clock t).symm.le.trans (C.cut.clock.mono hM))
  · rw [diskPt_eq]
    exact mono ((invL_le_iff C.cut.clock).1 (hu.1.trans hM))

/-! ## Continuity -/

/-- A map is continuous on a compact image if it is so upstairs. -/
theorem cont_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [T2Space Y] {K : Set X} (hK : IsCompact K)
    {g : X → Y} (hg : ContinuousOn g K) {f : Y → Z} (hf : ContinuousOn (f ∘ g) K) : ContinuousOn f (g '' K) := by
  refine continuousOn_iff_isClosed.2 fun A hA => ?_
  obtain ⟨B, hB, hAB⟩ := continuousOn_iff_isClosed.1 hf A hA
  refine ⟨g '' (K ∩ B), ((hK.inter_right hB).image_of_continuousOn (hg.mono inter_subset_left)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨h1, x, hx, rfl⟩
    have : x ∈ B ∩ K := hAB ▸ ⟨h1, hx⟩
    exact ⟨⟨x, ⟨hx, this.1⟩, rfl⟩, x, hx, rfl⟩
  · rintro ⟨⟨x, ⟨hx, hxB⟩, rfl⟩, -⟩
    have : x ∈ f ∘ g ⁻¹' A ∩ K := hAB ▸ ⟨hxB, hx⟩
    exact ⟨this.1, x, hx, rfl⟩

/-- The curve at the retained times is continuous: the ends of a gap have the same point. -/
theorem retained_cont (C : HalfCut γ m F z ℓ b α idx emb) : Continuous fun t => b (invR ℓ t) := by
  have hc := C.cut.clock
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hr : Tendsto (invR ℓ) (𝓝[≥] t) (𝓝 (invR ℓ t)) := by
    refine tendsto_order.2 ⟨fun c h => ?_, fun c h => ?_⟩
    · filter_upwards [self_mem_nhdsWithin] with w hw using h.trans_le (invR_mono hc hw)
    · have h1 : t < ℓ c := not_le.1 fun h' => ((le_invR_iff hc).2 h').not_gt h
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with w hw
      exact not_le.1 fun h' => ((le_invR_iff hc).1 h').not_gt hw
  have h1 : Tendsto (fun t => b (invR ℓ t)) (𝓝[≥] t) (𝓝 (b (invR ℓ t))) := (C.trace.cont.tendsto _).comp hr
  have h2 : Tendsto (fun t => b (invR ℓ t)) (𝓝[<] t) (𝓝 (b (invR ℓ t))) := by
    rcases eq_zero_or_pos t with rfl | ht
    · have : 𝓝[<] (0 : ℝ≥0) = ⊥ := by simp
      rw [this]; exact tendsto_bot
    · rw [← ends C t]; exact (C.trace.cont.tendsto _).comp (tendsto_invR_left hc ht)
  show Tendsto _ (𝓝 t) _
  rw [← nhdsLT_sup_nhdsGE]
  exact h2.sup h1

/-- Only finitely many gaps up to a label are longer than `δ`. -/
theorem long_gaps (C : HalfCut γ m F z ℓ b α idx emb) (T : ℝ≥0) {δ : ℝ≥0} (hδ : 0 < δ) : {v | v ≤ T ∧ invL ℓ v + δ ≤ invR ℓ v}.Finite := by
  have hc := C.cut.clock
  have hlt : ∀ {v w}, invL ℓ v + δ ≤ invR ℓ v → v < w → ⌊invL ℓ v / δ⌋₊ < ⌊invL ℓ w / δ⌋₊ := by
    intro v w hv hvw
    have h1 : invL ℓ v / δ + 1 ≤ invL ℓ w / δ := by
      rw [← div_self hδ.ne', ← add_div]
      gcongr
      exact hv.trans (invR_lt_invL hc hvw).le
    have h2 := Nat.floor_mono h1
    rw [Nat.floor_add_one zero_le] at h2
    omega
  refine Set.Finite.of_injOn (f := fun v => ⌊invL ℓ v / δ⌋₊) (t := Iic ⌊invL ℓ T / δ⌋₊) (fun v hv => ?_) (fun v hv w hw h => ?_) (finite_Iic _)
  · rcases hv.1.eq_or_lt with e | e
    · rw [e]; exact mem_Iic.2 le_rfl
    · exact (hlt hv.2 e).le
  · rcases lt_trichotomy v w with e | e | e
    · exact absurd h (hlt hv.2 e).ne
    · exact e
    · exact absurd h (hlt hw.2 e).ne'

/-- The points of the closed chain alone. -/
theorem pts_form {r : RawChain HField} {p : Pos} (h : p ∈ pts γ r (noForest γ)) : p = (0, p.2.1, fun _ _ => pole) := by
  rcases h with rfl | ((⟨i, w, -, -, rfl⟩ | ⟨S, -, rfl⟩) | ⟨e, G, t, hG, -⟩) | ⟨e, G, v, w, hG, -⟩
  · rfl
  · rfl
  · rfl
  · exact absurd hG (by simp [noForest])
  · exact absurd hG (by simp [noForest])

theorem disk_image (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (hv : v ∈ jumps (F s).path) :
    φ s '' closedDisk (F s) v = b '' Icc (invL ℓ v) (invR ℓ v) := by
  have h : closedDisk (F s) v = (fun u => diskPt γ bare (F s) v (α v u)) '' Icc (invL ℓ v) (invR ℓ v) := by
    show diskPt γ bare (F s) v '' closure half = _
    rw [← C.disks.onto v (gap C hv), image_image]
  rw [h, image_image]
  exact image_congr fun u hu => G.disk s v hv u hu

theorem glue_cont (C : HalfCut γ m F z ℓ b α idx emb) (G : Glues γ F ℓ b α φ) (s : Side) : ContinuousOn (φ s) (filled (F s)) := by
  have R := C.reg s
  let _ : MetricSpace (ℕ → Sph) := TopologicalSpace.metrizableSpaceMetric (ℕ → Sph)
  have hπ : Continuous fun p : Pos => p.2.1 := by fun_prop
  have main : ContinuousOn (fun p => (φ s p).2.1) (filled (F s)) := by
    refine test R ?_ (fun v hv => ?_) fun n ε hε => ?_
    · have h1 : ∀ n : ℝ, ContinuousOn (fun p => (φ s p).2.1) (contourPt γ bare (F s) '' {t | lineCoord (F s).path t ≤ n}) := fun n => by
        refine cont_image (compact_stage R.path n) (contourPt_cont R).continuousOn ?_
        have : ((fun p => (φ s p).2.1) ∘ contourPt γ bare (F s)) = fun t => (b (invR ℓ t)).2.1 := funext fun t => by
          show (φ s _).2.1 = _
          rw [G.contour]
        rw [this]; exact (hπ.comp (retained_cont C)).continuousOn
      rintro p ⟨t, rfl⟩
      have h2 : contourPt γ bare (F s) t ∈ contourPt γ bare (F s) '' {t' | lineCoord (F s).path t' ≤ lineCoord (F s).path t + 1} :=
        ⟨t, by show lineCoord (F s).path t ≤ _; linarith, rfl⟩
      refine (h1 _ _ h2).mono_of_mem_nhdsWithin ?_
      have h3 : {q : Pos | q.1 < lineCoord (F s).path t + 1} ∈ 𝓝 (contourPt γ bare (F s) t) :=
        (isOpen_lt continuous_fst continuous_const).mem_nhds (by rw [mem_ofPred_eq, contourPt_fst]; linarith)
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with q hq hq'
      obtain ⟨t', rfl⟩ := hq'
      exact ⟨t', by rw [contourPt_fst] at hq; exact hq.le, rfl⟩
    · have hg := gap C hv
      have h : closedDisk (F s) v = (fun u => diskPt γ bare (F s) v (α v u)) '' Icc (invL ℓ v) (invR ℓ v) := by
        show diskPt γ bare (F s) v '' closure half = _
        rw [← C.disks.onto v hg, image_image]
      rw [h]
      refine cont_image isCompact_Icc ((diskPt_cont (F s) v).comp_continuousOn (C.disks.cont v hg)) ?_
      refine (hπ.comp C.trace.cont).continuousOn.congr fun u hu => ?_
      show (φ s (diskPt γ bare (F s) v (α v u))).2.1 = (b u).2.1
      rw [G.disk s v hv u hu]
    · set T := lineTime (F s).path n
      have hu : UniformContinuousOn (fun u => (b u).2.1) (Icc 0 (invR ℓ T)) :=
        isCompact_Icc.uniformContinuousOn_of_continuous (hπ.comp C.trace.cont).continuousOn
      obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
      refine (long_gaps C T (δ := ⟨δ, hδ.le⟩) hδ).subset ?_
      rintro v ⟨hv, hn, hd⟩
      have hvT : v ≤ T := time_le R.path hn
      refine ⟨hvT, ?_⟩
      by_contra hc
      rw [not_le] at hc
      refine hd.not_ge (Metric.ediam_le ?_)
      have him : (fun p => (φ s p).2.1) '' closedDisk (F s) v = (fun u => (b u).2.1) '' Icc (invL ℓ v) (invR ℓ v) := by
        rw [← image_image (fun p : Pos => p.2.1) (φ s), disk_image C G hv, image_image]
      rw [him]
      rintro _ ⟨u, hu, rfl⟩ _ ⟨u', hu', rfl⟩
      rw [edist_dist]
      have hR := invR_mono C.cut.clock hvT
      refine ENNReal.ofReal_le_ofReal (h u ⟨zero_le, hu.2.trans hR⟩ u' ⟨zero_le, hu'.2.trans hR⟩ ?_).le
      have hc' : (invR ℓ v : ℝ) < invL ℓ v + δ := by exact_mod_cast hc
      have a1 : (invL ℓ v : ℝ) ≤ u := by exact_mod_cast hu.1
      have a2 : (u : ℝ) ≤ invR ℓ v := by exact_mod_cast hu.2
      have a3 : (invL ℓ v : ℝ) ≤ u' := by exact_mod_cast hu'.1
      have a4 : (u' : ℝ) ≤ invR ℓ v := by exact_mod_cast hu'.2
      rw [NNReal.dist_eq, abs_lt]
      constructor <;> linarith
  have hfull : ContinuousOn (fun p => ((0, (φ s p).2.1, fun _ _ => pole) : Pos)) (filled (F s)) :=
    continuousOn_const.prodMk (main.prodMk continuousOn_const)
  refine hfull.congr fun p hp => ?_
  obtain ⟨u, hu⟩ := cases_time C hp
  show φ s p = (0, (φ s p).2.1, fun _ _ => pole)
  rw [glue_at G hu]
  exact pts_form (C.trace.maps u)

end MoT.S27GA
