import MoT.S27OAD
import MoT.S27OBDDef

/-!
# Piece 27.O1b, part D: the order of the disks is intrinsic (deterministic)

`Iso2.bf`: an equivalence of two records on the bare line keeps the order `Bf s`, for both sides `s`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Classical

namespace MoT.S27OB

open MoT.Lev MoT.For MoT.S27F6 MoT.Sec27

variable {γ : ℝ} {F F' : (s : Side) → Forest γ s} {Φ : X F ≃ₜ X F'} {T : Dsk → Dsk} {q q' a : Dsk}

theorem Iso2.plc_lt (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (ha : a ∈ Jm (pa F)) (hq : q ∈ Jm (pa F))
    (hq' : q' ∈ Jm (pa F)) (h : Nr (pa F) a q) (h' : Nr (pa F) a q') :
    plc (pa F) a q < plc (pa F) a q' ↔ plc (pa F') (T a) (T q) < plc (pa F') (T a) (T q') := by
  obtain ⟨c, b, hc, -, h3⟩ := I.affine H H' ha
  have ha' := I.bij.mapsTo ha
  have m : ∀ {q}, q ∈ Jm (pa F) → co F' (T a) (T q) = atInfinity (affChart c b) (co F a q) := fun {q} hq => by
    have h1 := congrArg Subtype.val (I.proj H H' ha (rt H q))
    rw [I.root H H' hq] at h1
    exact S27OA.diskPt_inj (h1.trans (h3 _ (co_closure H ha q)))
  have key : ∀ {q q'}, q ∈ Jm (pa F) → q' ∈ Jm (pa F) → Nr (pa F) a q → Nr (pa F) a q' → plc (pa F) a q < plc (pa F) a q' →
      plc (pa F') (T a) (T q) < plc (pa F') (T a) (T q') := fun {q q'} hq hq' h h' hlt => by
    have g := (I.nr H H' ha hq).1 h
    have g' := (I.nr H H' ha hq').1 h'
    have e := m hq
    have e' := m hq'
    rw [on_bp ha h.1, on_bp ha' g.1, ← I.eq_disk H H' ha] at e
    rw [on_bp ha h'.1, on_bp ha' g'.1, ← I.eq_disk H H' ha] at e'
    have p1 := plc_mem g
    have p2 := plc_mem g'
    rw [← I.eq_siz H H' ha] at p1 p2
    exact S27OA.dir_of ((H a.1).disk a.2 ha) hc .right (plc_mem h).1 hlt (plc_mem h').2 ⟨p1.1.le, p1.2.le⟩ ⟨p2.1.le, p2.2.le⟩ e.symm e'.symm
  refine ⟨key hq hq' h h', fun hlt => ?_⟩
  rcases lt_trichotomy (plc (pa F) a q) (plc (pa F) a q') with h1 | h1 | h1
  · exact h1
  · have h2 : co F' (T a) (T q) = co F' (T a) (T q') := by rw [m hq, m hq', (plc_inj H ha h h').2 h1]
    exact absurd ((plc_inj H' ha' ((I.nr H H' ha hq).1 h) ((I.nr H H' ha hq').1 h')).1 h2) hlt.ne
  · exact absurd (key hq' hq h' h h1) hlt.not_gt

/-- **The order of the disks is intrinsic.** -/
theorem Iso2.bf (I : Iso2 F F' Φ T) (H : ∀ s, Reg (F s)) (H' : ∀ s, Reg (F' s)) (s : Side) (hq : q ∈ Jm (pa F)) (hq' : q' ∈ Jm (pa F)) :
    Bf s (pa F) q q' ↔ Bf s (pa F') (T q) (T q') := by
  obtain ⟨g, hg, hb⟩ := I.exists_mono H H'
  have hlt : ∀ {q q'}, q ∈ Jm (pa F) → q' ∈ Jm (pa F) → (bas (pa F) q < bas (pa F) q' ↔ bas (pa F') (T q) < bas (pa F') (T q')) := fun hq hq' => by
    rw [hb _ hq, hb _ hq']
    exact (hg.lt_iff_lt (bas_nonneg H _) (bas_nonneg H _)).symm
  have hsel : ∀ {a}, a ∈ Jm (pa F) → Nr (pa F) a q → Nr (pa F) a q' →
      (s.select (plc (pa F) a q < plc (pa F) a q') (plc (pa F) a q' < plc (pa F) a q) ↔
        s.select (plc (pa F') (T a) (T q) < plc (pa F') (T a) (T q')) (plc (pa F') (T a) (T q') < plc (pa F') (T a) (T q))) := fun {a} ha h h' => by
    cases s
    · exact I.plc_lt H H' ha hq hq' h h'
    · exact I.plc_lt H H' ha hq' hq h' h
  unfold Bf
  rw [hlt hq hq', hlt hq' hq, I.nr H H' hq hq']
  refine or_congr_right (and_congr_right fun _ => or_congr_right ?_)
  constructor
  · rintro ⟨a, ha, h1, h2, h3⟩
    exact ⟨T a, I.bij.mapsTo ha, (I.nr H H' ha hq).1 h1, (I.nr H H' ha hq').1 h2, (hsel ha h1 h2).1 h3⟩
  · rintro ⟨a', ha', h1, h2, h3⟩
    obtain ⟨a, ha, rfl⟩ := I.bij.surjOn ha'
    have g1 := (I.nr H H' ha hq).2 h1
    have g2 := (I.nr H H' ha hq').2 h2
    exact ⟨a, ha, g1, g2, (hsel ha g1 g2).2 h3⟩

end MoT.S27OB
