import MoT.S31B1W

/-!
# Piece 31.B1, part Y: the map of a bead (deterministic)

`exists_spot`: a time at which the chord is in a piece is a time of the bead of this piece, and the contour is at the point of the chart.
`edge_unique`: two maps on a circle disk which agree at the chord near one boundary point agree in the disk.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Classical

namespace MoT.S31B1

open MoT.For MoT.Zip MoT.Sk28 MoT.Sk31 MoT.S28C1 MoT.S33J1 MoT.S31B3 MoT.S34J1

variable {γ : ℝ} {x x' : HField × Curve} {u : ℝ≥0} {d d' : CutData} {φ φ' : Side → Pos → Pos} {t : ℝ≥0 → ℝ≥0} {n : ℕ} {v : ℝ≥0}

theorem piece_plane {p : Piece} (hp : IsPiece half (wall x.2) p) : pt '' (pt ⁻¹' p.U) = p.U :=
  image_preimage_eq_of_subset fun w hw => by
    obtain ⟨z, -, e⟩ := piece_closed hp hw; exact ⟨z, e⟩

theorem piece_chart {p : Piece} (hp : IsPiece half (wall x.2) p) : ChartOn (localCoord p.F) (pt ⁻¹' p.U) ∧ ∀ z ∈ IGBlueprint.H, p.F (pt z) = pt (localCoord p.F z) :=
  chart_local (by rw [piece_plane hp]; exact (hp.2 .left).1.1)

theorem piece_sub {p : Piece} (hp : IsPiece half (wall x.2) p) : pt ⁻¹' p.U ⊆ IGBlueprint.H := fun z hz => by
  obtain ⟨w, hw, e⟩ := piece_closed hp hz; exact S33P4.pt_inj e ▸ hw

theorem piece_isOpen {p : Piece} (hp : IsPiece half (wall x.2) p) : IsOpen (pt ⁻¹' p.U) :=
  (hp.2 .left).1.1.1.2.1.1.preimage OnePoint.continuous_coe

/-- **The time of a bead.** -/
theorem exists_spot (W : Glue γ x t d φ) (F : S29N1.Fine γ x) (hn : (mid γ (one x) n).isSome) (hz : pt ((capOf x.2).η (t v)) ∈ (d.piece n).U) :
    ∃ w ∈ IGBlueprint.H, S29N1.yAt γ x φ n v = pt w ∧ localCoord (d.piece n).F w = (capOf x.2).η (t v) := by
  obtain ⟨T, I, A⟩ := exists_times W F
  have hp := A.piece W hn
  have hi := S28C3.piece_inj W.shape hp
  have hb := (hp.2 .left).1.1.1.2.2.1
  obtain ⟨r, hr, e⟩ := A.param W v
  have hrun : x.2.run r = pt ((capOf x.2).η (t v)) := by rw [A.run r hr, e]
  have hr1 : r ∈ x.2.inRegion (d.piece n).U := ⟨⟨hr.1, hr.2.le⟩, by rw [hrun]; exact hz⟩
  have back : ∀ q ∈ closure half, (d.piece n).F q ∈ (d.piece n).U → q ∈ half := fun q hq h => by
    obtain ⟨q', h1, h2⟩ := hb.surjOn h
    exact hi (subset_closure h1) hq h2 ▸ h1
  have m0 : x.2.firstIn (d.piece n).U ≤ r := csInf_le ⟨0, fun _ h => h.1.1⟩ hr1
  have m1 : r ≤ x.2.lastIn (d.piece n).U := le_csSup ⟨1, fun _ h => h.1.2⟩ hr1
  have hv : v ∈ I n := by
    refine (A.mem_iff W hn hr e).2 ⟨lt_of_le_of_ne m0 fun h => ?_, lt_of_le_of_ne m1 fun h => ?_⟩
    · have h1 := at_first W.shape hp
      rw [h, ← (hp.2 .left).1.2.1] at h1
      exact (half_ne (back _ (OnEdge.mem (.inr ⟨0, by simp [realPt]⟩)) (h1 ▸ hr1.2))).1 rfl
    · have h1 := at_last W.shape hp
      rw [← h, ← (hp.2 .left).1.2.2] at h1
      exact (half_ne (back _ (OnEdge.mem (.inl rfl)) (h1 ▸ hr1.2))).2 rfl
  have hval := (A.bead n hn).val v hv
  obtain ⟨⟨l, g, b⟩, hn'⟩ := Option.isSome_iff_exists.1 hn
  have hcl : S29N1.yAt γ x φ n v ∈ closure half := by
    have P := W.pre F.rough
    obtain ⟨θ, -, t2, t3, -, -, t6⟩ := W.weld.chord n l g b hn'
    have t0 : 0 ≤ θ v := by rw [← t3]; exact t2 zero_le
    rw [show S29N1.yAt γ x φ n v = (b 0).run (θ v) from t6 v]
    rcases le_total (θ v) 1 with h' | h'
    · exact (P.cross n l g b hn').1.2.2 ⟨_, ⟨t0, h'⟩, rfl⟩
    · rw [S29N1.run_ge h']; exact (P.cross n l g b hn').1.2.2 ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  obtain ⟨w, hw, ew⟩ := back _ hcl (by rw [← hval]; exact hz)
  refine ⟨w, hw, ew.symm, S33P4.pt_inj ?_⟩
  rw [← (piece_chart hp).2 w hw, ew, hval]

/-- **The map of a bead.** -/
theorem Both.piece_map (B : Both γ x x' u d d' φ φ') {p' : Piece} (hp' : IsPiece half (wall x'.2) p') : ∃ Q : ℂ → ℂ,
    DifferentiableOn ℂ Q (pt ⁻¹' p'.U) ∧ InjOn Q (pt ⁻¹' p'.U) ∧ MapsTo Q (pt ⁻¹' p'.U) IGBlueprint.H ∧
    restrictField (win (pt ⁻¹' p'.U)) x'.1 = chg γ (win (pt ⁻¹' p'.U)) Q x.1 ∧
    ∀ z ∈ pt ⁻¹' p'.U, z ∈ range (capOf x'.2).η → Q z = onChord γ x x' u z := by
  have W := B.smp.glue
  have W' := B.smp'.glue
  obtain ⟨k', h2, -, h3⟩ := W'.list.2.2.1 0 0 x'.1 (fun _ => x'.2) (by simp [one, RawChain.single]) p' hp'
  have hk' : (mid γ (one x') k').isSome := by rw [← W'.out, forget, RawChain.map] at h2; simpa using h2
  obtain ⟨k, n, n', p, q', ρ, e1, e2, hρ, hf, hs⟩ := B.inside k' hk'
  have hq := W'.piece e2
  have hP := W.piece e1
  rw [← h3]
  set A := pt ⁻¹' (d'.piece k').U with hA
  obtain ⟨⟨hd', hb'⟩, hl'⟩ := piece_chart hq.1
  obtain ⟨⟨hd, hb⟩, hl⟩ := piece_chart hP.1
  have hAo : IsOpen A := piece_isOpen hq.1
  set g := Function.invFunOn (localCoord (d'.piece k').F) IGBlueprint.H with hg
  have hinv := hb'.invOn_invFunOn
  have hB : BijOn g A IGBlueprint.H := (bijOn_comm hinv).2 hb'
  have hgd : DifferentiableOn ℂ g A := fun z hz => by
    have h1 := QuantumZipper.CA.Koebe.hasDerivAt_invFunOn_of_injOn hWin.isOpen hd' hb'.injOn (hB.mapsTo hz)
    rw [hinv.2 hz] at h1
    exact h1.differentiableAt.differentiableWithinAt
  have hsub : points (win A) ⊆ A := fun z hz => interior_subset hz
  have hgc : Conf g (win A) hWin := ⟨hgd.mono hsub, hB.injOn.mono hsub, fun z hz => hB.mapsTo (hsub hz)⟩
  have hc : Conf (localCoord (d.piece k).F) hWin hWin := ⟨hd, hb.injOn, fun z hz => piece_sub hP.1 (hb.mapsTo hz)⟩
  have hc' : Conf (localCoord (d'.piece k').F) hWin hWin := ⟨hd', hb'.injOn, fun z hz => piece_sub hq.1 (hb'.mapsTo hz)⟩
  have hcr := hc.comp hρ
  refine ⟨(localCoord (d.piece k).F ∘ ρ) ∘ g, hcr.diff.comp hgd hB.mapsTo, hcr.inj.comp hB.injOn hB.mapsTo, fun z hz => hcr.maps (hB.mapsTo hz), ?_, ?_⟩
  · rw [hP.2, hq.2, chg_comp γ hc hρ] at hf
    have h1 := congrArg (chg γ (win A) g) hf
    rw [chg_comp γ hc' hgc, chg_comp γ hcr hgc] at h1
    rw [← S03S2.chg_incl γ (show win A ≤ hWin from fun z hz => piece_sub hq.1 (hsub hz)), ← h1]
    have e3 : EqOn (localCoord (d'.piece k').F ∘ g) id (points (win A)) := fun z hz => hinv.2 (hsub hz)
    exact (S03S2.chg_congr' γ e3 x'.1).symm
  · rintro z hz ⟨s, rfl⟩
    obtain ⟨v, rfl⟩ : ∃ v, Zip.qnt γ x' v = s := ⟨_, B.ready'.clock.2.2.2 s⟩
    obtain ⟨w, hw, h1, h2⟩ := exists_spot W' B.fine' hk' hz
    have h4 : g ((capOf x'.2).η (Zip.qnt γ x' v)) = w := by rw [← h2]; exact hinv.1 hw
    have h5 : S29N1.yAt γ x φ k (u + v) = pt (ρ w) := hs v w hw h1
    have h6 := (W.bead k n p.1 p.2 e1).2 (u + v)
    have h7 : (φ .left (contourPt γ bare (forestOf γ x .left) (u + v))).2.1 k = pt (ρ w) := h5
    simp only [h7] at h6
    have h8 := half_ne (mem_image_of_mem pt (hρ.maps hw))
    have h9 := h6 h8.1 h8.2
    rw [hl _ (hρ.maps hw)] at h9
    rw [B.at_time, S33P4.pt_inj h9]
    show localCoord _ (ρ (g _)) = _
    rw [h4]

end MoT.S31B1
