import MoT.S27OAD
import MoT.S27OAFDef

/-!
# Piece 27.O1, part F: two good records with the same surface are equal (deterministic)

The equivalence of the surfaces gives a homeomorphism of the looptrees which carries circles to circles (`Iso.pre`), hence roots to roots; so the
charts of the disks differ by `z ↦ a z + b` (`Iso.affine`), and the disks are equal as rooted disks. Their perimeters agree, and the order of the jumps
(`Match.order`); the clock gives the times, and the jumps give the path (`record_eq`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OA

open MoT.Lev MoT.For MoT.S27F6

variable {γ p : ℝ} {s : Side} {F F' : Forest γ s} {φ φ' : Pos → Pos} {E : ℝ≥0 → ℝ≥0} {v t : ℝ≥0} {Θ : Looptree F.path ≃ₜ Looptree F'.path}

theorem record_eq (H : Reg F) (H' : Reg F') (hS : Stack F.path) (hC : Clocked p F.path) (hC' : Clocked p F'.path)
    (h : SameBeaded γ (glued γ bare (only s F)) (glued γ bare (only s F'))) : F = F' := by
  obtain ⟨φ, φ', E, I⟩ := iso_of_same h
  obtain ⟨Θ, hΘ⟩ := I.loop H H'
  have P := I.pre H H' hΘ
  have hd : ∀ v ∈ jumps F.path, F.disk v = F'.disk (E v) := fun v hv => by
    obtain ⟨a, b, ha, h1, -⟩ := I.affine H H' P hΘ hv
    rw [← RDisk.mk_rep (F.disk v), ← RDisk.mk_rep (F'.disk (E v))]
    exact (Quot.sound ⟨a, b, ha, h1⟩ : RDisk.mk γ (F'.disk (E v)).rep = RDisk.mk γ (F.disk v).rep).symm
  have hj : ∀ v ∈ jumps F.path, jump F.path v = jump F'.path (E v) := fun v hv => by
    have h1 := (H.disk v hv).mass
    have h2 := (H'.disk _ (I.bij.mapsTo hv)).mass
    rw [← hd v hv, h1] at h2
    exact (ENNReal.ofReal_eq_ofReal_iff (H.path.up v) (H'.path.up _)).1 h2
  have M : Match F.path F'.path Θ E := { P with
    dir := fun v hv u u' h0 h1 h2 w hw w' hw' e e' => by
      obtain ⟨a, b, ha, -, h3⟩ := I.affine H H' P hΘ hv
      have hv' := I.bij.mapsTo hv
      have key : ∀ {u w : ℝ}, u ∈ Icc 0 (jump F.path v) → w ∈ Icc 0 (jump F'.path (E v)) → Θ (circlePt F.path v u) = circlePt F'.path (E v) w →
          atInfinity (affChart a b) (bp (rootLen γ (F.disk v).rep) (s.select (jump F.path v - u) u)) =
            bp (rootLen γ (F.disk v).rep) (s.select (jump F.path v - w) w) := fun {u w} hu hw e => by
        have k := (hΘ _ _).1 e
        rw [← diskPt_circle H hv hu, ← diskPt_circle H' hv' hw, h3 _ (onCircle_closure H hv hu)] at k
        have k2 := diskPt_inj k
        unfold Forest.onCircle at k2
        rwa [ite_eq_left hv, ite_eq_left hv', bdryPt_eq, bdryPt_eq, ← hd v hv, ← hj v hv] at k2
      have hw2 := hw
      have hw2' := hw'
      rw [← hj v hv] at hw2 hw2'
      exact dir_of (H.disk v hv) ha s h0 h1 h2 hw2 hw2' (key ⟨h0.le, (h1.trans h2).le⟩ hw e) (key ⟨(h0.trans h1).le, h2.le⟩ hw' e') }
  have hmono : ∀ r ∈ jumps F.path, ∀ t ∈ jumps F.path, r ≤ t ↔ E r ≤ E t := fun r hr t ht => by
    constructor
    · intro h
      rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact (M.order H.path H'.path hS hr ht h).le
    · intro h
      by_contra h1
      exact (M.order H.path H'.path hS ht hr (not_le.1 h1)).not_ge h
  have hE : ∀ r ∈ jumps F.path, E r = r := fun r hr => by
    refine NNReal.coe_injective (tendsto_nhds_unique (hC'.1 (E r)) ((hC.1 r).congr' ?_))
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ' : (0 : ℝ) < δ := hδ
    have h1 : {q | q ≤ E r ∧ δ < jump F'.path q} = E '' {q | q ≤ r ∧ δ < jump F.path q} := by
      ext q
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨q, hq, rfl⟩ := I.bij.surjOn (show q ∈ jumps F'.path from hδ'.trans h2)
        exact ⟨q, ⟨(hmono q hq r hr).2 h1, by rwa [hj q hq]⟩, rfl⟩
      · rintro ⟨q, ⟨h1, h2⟩, rfl⟩
        have hq : q ∈ jumps F.path := hδ'.trans h2
        exact ⟨(hmono q hq r hr).1 h1, by rwa [← hj q hq]⟩
    rw [h1, InjOn.ncard_image (I.bij.injOn.mono fun q hq => hδ'.trans hq.2)]
  have hJ : jumps F.path = jumps F'.path := by
    rw [← I.bij.image_eq]
    exact (image_congr hE).symm ▸ (image_id' _).symm
  have hM : markMeasure (jumps F.path) (jump F.path) = markMeasure (jumps F'.path) (jump F'.path) := by
    rw [← hJ]
    unfold markMeasure
    refine congrArg _ (funext fun q => ?_)
    rw [hj q q.2, hE q q.2]
  refine forest_ext ?_ fun v hv => by rw [hd v hv, hE v hv]
  rw [hC.2, hC'.2, hM]

end MoT.S27OA
