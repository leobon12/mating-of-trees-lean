import MoT.S29N1G
import MoT.S29N1J
import MoT.S33P4A
import MoT.SrfOpen

/-!
# Piece 29.N1, part K: the two areas are equal (deterministic)

`disks`: the list of all disks of the two forests as components of `ℍ ∖ η`. `swept_eq`: the area of the disks with a jump before `u` is the area swept by
the chord before `t u`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S29N1

open MoT.For MoT.Zip MoT.Sk28 MoT.S28C1 MoT.S33J1

/-- What almost every sample satisfies. -/
structure Fine (γ : ℝ) (x : HField × Curve) : Prop where
  pos : 0 < γ
  drives : Drives (capOf x.2) x.2
  shape : WallShape x.2
  rough : NoSimplePiece x.2
  dense : ∀ v w : ℝ≥0, v < w → ∃ q ∈ Ioo v w, OneVisit (forestOf γ x) q
  good : ∀ s, (forestOf γ x s).Good
  core : ∀ s, Lev.IsLooptreeCore (forestOf γ x s).path
  one : ∀ s, ∀ v ∈ Lev.jumps (forestOf γ x s).path, ∀ᵐ H ∂volume.restrict (Ioo 0 (Lev.jump (forestOf γ x s).path v)),
    OneVisit (forestOf γ x) (Lev.circleTime (forestOf γ x s).path v H)
  area : AreaReadings γ x.1
  ball : ∀ R, qArea γ x.1 (Metric.ball 0 R) < ⊤

variable {γ : ℝ} {x : HField × Curve} {t : ℝ≥0 → ℝ≥0} {d : CutData} {φ : Side → Pos → Pos}

/-! ## `lateDom` on a component -/

theorem off_open (hd : Drives (capOf x.2) x.2) : IsOpen (IGBlueprint.H \ range (capOf x.2).η) :=
  QuantumZipper.isOpen_H.sdiff (lateTrace_zero (c := x.2) ▸ late_closed hd 0)

theorem comp_open {V : Set ℂ} (hd : Drives (capOf x.2) x.2) (hV : IsComp (IGBlueprint.H \ range (capOf x.2).η) V) : IsOpen V ∧ IsRegion (pt '' V) := by
  obtain ⟨z, hz, rfl⟩ := hV
  have h1 := (off_open hd).connectedComponentIn (x := z)
  exact ⟨h1, OnePoint.isOpenEmbedding_coe.isOpenMap _ h1, (isConnected_connectedComponentIn_iff.2 hz).image _ OnePoint.continuous_coe.continuousOn⟩

theorem pt_late {T : ℝ≥0} {z : ℂ} : pt z ∈ lateSet x.2 T ↔ z ∈ lateTrace x.2 T := by
  constructor
  · rintro (h | ⟨r, hr, e⟩)
    · exact absurd h (OnePoint.coe_ne_infty z)
    · exact ⟨r, hr, pt_inj e⟩
  · rintro ⟨r, hr, rfl⟩; exact .inr ⟨r, hr, rfl⟩

theorem comp_late {V : Set ℂ} (hV : IsComp (IGBlueprint.H \ range (capOf x.2).η) V) (hd : Drives (capOf x.2) x.2) {T : ℝ≥0} {z : ℂ} (hz : z ∈ V) :
    z ∈ lateDom x.2 T ↔ closure (pt '' V) ⊆ pt '' V ∪ lateSet x.2 T := by
  have hVs : V ⊆ IGBlueprint.H \ range (capOf x.2).η := by obtain ⟨w, -, rfl⟩ := hV; exact connectedComponentIn_subset _ _
  have hVe : V = connectedComponentIn (IGBlueprint.H \ range (capOf x.2).η) z := by
    obtain ⟨w, -, rfl⟩ := hV; exact connectedComponentIn_eq hz
  have hVc : IsPreconnected V := hVe ▸ isPreconnected_connectedComponentIn
  have hLr : lateTrace x.2 T ⊆ range (capOf x.2).η := image_subset_range _ _
  have hVL : V ⊆ (lateTrace x.2 T)ᶜ := fun q hq h => (hVs hq).2 (hLr h)
  have hLc := late_closed hd T
  constructor
  · rintro ⟨h1, h2⟩
    have hC : connectedComponentIn (lateTrace x.2 T)ᶜ z = V :=
      Subset.antisymm (hVe ▸ isPreconnected_connectedComponentIn.subset_connectedComponentIn (mem_connectedComponentIn h1) h2)
        (hVc.subset_connectedComponentIn hz hVL)
    intro q hq
    induction q using OnePoint.rec with
    | infty => exact .inr (.inl rfl)
    | coe w =>
      by_cases hw : w ∈ lateTrace x.2 T
      · exact .inr (pt_late.2 hw)
      · left
        have h3 : w ∈ closure V := by
          rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image]; exact hq
        obtain ⟨ε, hε, h4⟩ := Metric.isOpen_iff.1 hLc.isOpen_compl w hw
        obtain ⟨w', h5, h6⟩ := mem_closure_iff.1 h3 _ Metric.isOpen_ball (Metric.mem_ball_self hε)
        rw [← hC] at h6
        have h7 := (convex_ball w ε).isPreconnected.subset_connectedComponentIn h5 h4 (Metric.mem_ball_self hε)
        rw [← connectedComponentIn_eq h6, hC] at h7
        exact ⟨w, h7, rfl⟩
  · intro h
    refine ⟨hVL hz, ?_⟩
    have hO : IsOpen V := (comp_open hd hV).1
    have h1 : connectedComponentIn (lateTrace x.2 T)ᶜ z ⊆ V := by
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hO (isClosed_closure (s := V)).isOpen_compl
        (disjoint_left.2 fun q h2 h3 => h3 (subset_closure h2)) (fun w hw => ?_) ⟨z, mem_connectedComponentIn (hVL hz), hz⟩
      by_cases hw' : w ∈ closure V
      · left
        rw [OnePoint.isOpenEmbedding_coe.isInducing.closure_eq_preimage_closure_image] at hw'
        rcases h hw' with ⟨w', h2, e⟩ | h2
        · exact pt_inj e ▸ h2
        · exact absurd (pt_late.1 h2) (connectedComponentIn_subset _ _ hw)
      · exact .inr hw'
    exact h1.trans hVs

/-! ## The disks -/

/-- The jumps of the two forests. -/
abbrev Jmp (γ : ℝ) (x : HField × Curve) : Type := Σ s : Side, Lev.jumps (forestOf γ x s).path

/-- `V` is the disk of the jump `q`, for the gluing `d, φ`. -/
def IsDisk (d : CutData) (φ : Side → Pos → Pos) (q : Jmp γ x) (V : Set ℂ) : Prop :=
  IsComp (IGBlueprint.H \ range (capOf x.2).η) V ∧ ∃ n l g b G, Idx γ x d φ (pt '' V) q.1 q.2 n l g b G

theorem exists_disk (W : Glue γ x t d φ) (q : Jmp γ x) : ∃ V, IsDisk d φ q V := by
  obtain ⟨s, v, hv⟩ := q
  obtain ⟨n, l, g, b, hn, U₀, G, hU₀, hG, hrep, hdisk⟩ := W.weld.disks s v hv
  obtain ⟨hp, -⟩ := W.piece hn
  have hE := (hp.2 .left).1.1
  have hsub : U₀ ⊆ half := by obtain ⟨z, -, e⟩ := hU₀; rw [e]; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hinj := S28C3.piece_inj W.shape hp
  have e1 : half ∩ (d.piece n).F ⁻¹' ((d.piece n).F '' U₀) = U₀ := by
    refine Subset.antisymm ?_ fun q hq => ⟨hsub hq, mem_image_of_mem _ hq⟩
    rintro q ⟨hq, w, hw, e⟩
    exact hinj (subset_closure (hsub hw)) (subset_closure hq) e ▸ hw
  have h1 : (d.piece n).F '' U₀ ⊆ (d.piece n).U := by
    rintro _ ⟨q, hq, rfl⟩; exact hE.1.2.2.1.mapsTo (hsub hq)
  have h2 : IsComp (half \ x.2.trace) ((d.piece n).F '' U₀) := by
    refine (S28C3.inner W.shape hp h1).2 ?_
    rw [e1, ← W.trace hn]; exact hU₀
  obtain ⟨h3, h4⟩ := S33P4.comp_plane W.drives h2
  have I : Idx γ x d φ ((d.piece n).F '' U₀) s v n l g b G := ⟨hv, hn, h1, by rw [e1]; exact hU₀, by rw [e1]; exact hG, hrep, hdisk⟩
  rw [← h3] at I
  exact ⟨_, h4, n, l, g, b, G, I⟩

theorem comp_eq {V V' : Set ℂ} (h : IsComp (IGBlueprint.H \ range (capOf x.2).η) V) (h' : IsComp (IGBlueprint.H \ range (capOf x.2).η) V') {z : ℂ}
    (hz : z ∈ V) (hz' : z ∈ V') : V = V' := by
  obtain ⟨w, -, rfl⟩ := h
  obtain ⟨w', -, rfl⟩ := h'
  rw [connectedComponentIn_eq hz, connectedComponentIn_eq hz']

/-- Different jumps, different disks. -/
theorem IsDisk.inj (W : Glue γ x t d φ) {q q' : Jmp γ x} {V : Set ℂ} (h : IsDisk d φ q V) (h' : IsDisk d φ q' V) : q = q' := by
  obtain ⟨hV, n, l, g, b, G, I⟩ := h
  obtain ⟨-, n', l', g', b', G', I'⟩ := h'
  have hin : n = n' := by
    obtain ⟨hp, -⟩ := W.piece I.bead
    obtain ⟨hp', -⟩ := W.piece I'.bead
    obtain ⟨w, hw, e⟩ := id hV
    have hw' : pt w ∈ pt '' V := ⟨w, e ▸ mem_connectedComponentIn hw, rfl⟩
    have hU := S28C3.comp_meet hp.1 hp'.1 (I.sub hw') (I'.sub hw')
    have h0 : ∀ k, (d.out k).isSome → d.idx k = 0 := fun k hk => by
      obtain ⟨⟨l1, g1⟩, h1⟩ := Option.isSome_iff_exists.1 hk
      obtain ⟨_, _, _, h2, -⟩ := W.list.1 k l1 g1 h1
      exact (one_some h2).1
    have hs : (d.out n).isSome := by rw [← W.out]; exact bead_some I.bead
    have hs' : (d.out n').isSome := by rw [← W.out]; exact bead_some I'.bead
    exact W.list.2.1 n n' hs hs' ((h0 n hs).trans (h0 n' hs').symm) hU
  subst hin
  have him : ∀ {s : Side} {v : ℝ≥0} {l : ℝ} {g : HField} {b : Fin 1 → Curve} {G : SphereMap}, Idx γ x d φ (pt '' V) s v n l g b G →
      (fun z => φ s (diskPt γ bare (forestOf γ x s) v (pt z))) '' IGBlueprint.H = beadPt (forget (mid γ (one x))) n '' (half ∩ (d.piece n).F ⁻¹' (pt '' V)) := by
    intro s v l g b G I
    rw [← I.chart.1.2.2.1.image_eq]
    ext w; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, (I.disk z hz).symm⟩
    · rintro ⟨_, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩; exact ⟨z, hz, I.disk z hz⟩
  have hu := (W.weld.once n l g b I.bead _ I.comp).unique (y₁ := (q.1, (q.2 : ℝ≥0))) (y₂ := (q'.1, (q'.2 : ℝ≥0))) ⟨I.jump, him I⟩ ⟨I'.jump, him I'⟩
  obtain ⟨s, v, hv⟩ := q
  obtain ⟨s', v', hv'⟩ := q'
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  rfl

/-- When a disk is still untouched. -/
theorem IsDisk.late_iff (F : Fine γ x) (W : Glue γ x t d φ) {q : Jmp γ x} {V : Set ℂ} (h : IsDisk d φ q V) (u : ℝ≥0) {z : ℂ} (hz : z ∈ V) :
    z ∈ lateDom x.2 (t u) ↔ u ≤ q.2 := by
  obtain ⟨hV, n, l, g, b, G, I⟩ := h
  have hR : IsRegion (pt '' V) := (comp_open F.drives hV).2
  rw [comp_late hV F.drives hz]
  refine ⟨fun h1 => not_lt.1 fun h2 => ?_, fun h1 => I.late W hR (F.good _).1.cadlag (F.core _) h1⟩
  exact I.started W hR F.rough F.dense (F.good _).1 (F.core _) (F.one _ _ I.jump) h2 h1

/-- Every point which is left in peace at time `0` is in a disk. -/
theorem cover (W : Glue γ x t d φ) {z : ℂ} (hz : z ∈ lateDom x.2 0) : ∃ (q : Jmp γ x) (V : Set ℂ), IsDisk d φ q V ∧ z ∈ V := by
  have h1 : z ∈ IGBlueprint.H \ range (capOf x.2).η := hz.2 (mem_connectedComponentIn hz.1)
  have hV : IsComp (IGBlueprint.H \ range (capOf x.2).η) (connectedComponentIn (IGBlueprint.H \ range (capOf x.2).η) z) := ⟨z, h1, rfl⟩
  have hzV := mem_connectedComponentIn h1
  have h2 := (comp_late hV W.drives hzV).1 hz
  have hO : ∀ s, ¬ Outer x.2 s (pt '' connectedComponentIn (IGBlueprint.H \ range (capOf x.2).η) z) := by
    rintro s ⟨-, a, b, hab, -, h3⟩
    obtain ⟨y, hy⟩ := nonempty_Ioo.2 hab
    obtain ⟨h4, h5⟩ := h3 (mem_image_of_mem _ hy)
    rcases h2 (frontier_subset_closure h4) with ⟨w, h6, e⟩ | h6
    · have h7 : 0 < w.im := (connectedComponentIn_subset _ _ h6).1
      rw [pt_inj e, Complex.ofReal_im] at h7; exact lt_irrefl _ h7
    · obtain ⟨r, -, e⟩ := pt_late.1 (show pt (y : ℂ) ∈ lateSet x.2 0 from h6)
      exact h5 ((S33P4.real_trace W.drives).2 ⟨r, e⟩)
  obtain ⟨s, v, n, l, g, b, G, I⟩ := exists_idx W (S33P4.comp_sphere W.drives hV) hO
  exact ⟨⟨s, v, I.jump⟩, _, ⟨hV, n, l, g, b, G, I⟩, hzV⟩

end MoT.S29N1
