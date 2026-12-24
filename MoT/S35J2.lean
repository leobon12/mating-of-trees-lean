import MoT.S35J2A
import MoT.S35J2B
import MoT.S35J2C
import MoT.S33J1
import MoT.S33P4FDef
import MoT.S34J1F

/-!
# Piece 35.J2: the disks of the glued side are the marked jumps of the code

`Known.jumps` is the same for one sample on which the facts `Known` hold; `ae_known` says that
almost every sample is such.
Above the line: 33.J1 (disks and times), 33.P3c (the jumps of `Y`). Below: the definition of the code. The root of an exterior bead is the contour
point at `τ_A` by `bank_end`; the root of a disk of a forest is one by `circle_root`, `low_root`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S35J2

open MoT.For MoT.Zip MoT.Sk33 MoT.Sk35

variable {γ : ℝ} {x : HField × Curve} {e : Side} {ch : RawChain HField} {F : Forest γ e} {G : Forest γ e.opp}

/-- **The root of an exterior bead** is the contour point at the end of its glued interval. -/
theorem bead_root (H : GoodExt γ e ch) (hF : Sized F) (hx : Lev.IsGoodPath F.path) {i : ℕ} (hi : (ch i).isSome) :
    For.beadPt ch i pole = contourPt γ ch F (Lev.lineTime F.path (gluedEnd γ e ch i)) := by
  have hy : 0 ≤ gluedEnd γ e ch i := ENNReal.toReal_nonneg
  have h1 : F.vec (Lev.lineTime F.path (gluedEnd γ e ch i)) = fun _ => pole := by
    funext v; rw [Forest.vec, S31B4.line_height hx hy, hF.ends _ (.inl rfl)]
  have h2 : ¬ ∀ j, ch j = none := fun h => by rw [h i] at hi; exact absurd hi (by simp)
  unfold contourPt onBank
  rw [S31B4.line_coord hx hy, h1, ite_eq_right h2, bank_end H hi]
  unfold For.beadPt
  refine Prod.ext rfl (Prod.ext rfl ?_)
  funext s v
  by_cases hs : s = e
  · subst hs
    exact (congrFun (Function.update_self (β := fun _ : Side => ℝ≥0 → Sph) s (fun _ => pole) fun _ _ => pole) v).symm
  · exact (congrFun (Function.update_of_ne (β := fun _ : Side => ℝ≥0 → Sph) hs (fun _ => pole) fun _ _ => pole) v).symm

/-- What is used of one side of one sample. -/
structure Known (γ : ℝ) (x : HField × Curve) (e : Side) (ch : RawChain HField) (F : Forest γ e) (G : Forest γ e.opp) : Prop where
  disk : ∀ U b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U b' →
    RDisk.mk γ (bubbleField γ x.1 b) = RDisk.mk γ (bubbleField γ x.1 b')
  close : ∀ U U' b b', IsBubble (capOf x.2) e U b → IsBubble (capOf x.2) e U' b' → closeNat γ x U = closeNat γ x U' → U = U'
  mat : Matches γ x e ch F
  shape : SideShape γ e ch F
  ext : GoodExt γ e ch
  proc : netPath γ x e = sideProc γ e ch F
  up : Lev.IsGoodPath F.path
  upSize : Sized F
  low : Lev.IsGoodPath G.path
  lowSize : Sized G

variable (K : Known γ x e ch F G)
include K

theorem Known.markAt_eq {U : Set ℂ} {b : Sweep} (hb : IsBubble (capOf x.2) e U b) : markAt γ x e (closeNat γ x U) = RDisk.mk γ (bubbleField γ x.1 b) := by
  have H : ∃ q : Set ℂ × Sweep, IsBubble (capOf x.2) e q.1 q.2 ∧ closeNat γ x q.1 = closeNat γ x U := ⟨(U, b), hb, rfl⟩
  unfold markAt
  rw [dite_eq_left H]
  obtain ⟨h1, h2⟩ := H.choose_spec
  have h3 := K.close _ _ _ _ h1 hb h2
  revert h1
  generalize H.choose.2 = b'
  rw [h3]
  exact fun h1 => K.disk U b' b h1 hb

/-- The jumps of the code at a time `u > 0`. -/
theorem Known.above {u : ℝ≥0} (hj : Lev.jump (sideProc γ e ch F) u < 0) : 0 < u ∧ Lev.jump (sideCode γ x e G).path u = Lev.jump (sideProc γ e ch F) u ∧
    (sideCode γ x e G).mark u = markAt γ x e u := by
  have h0 : 0 < u := by
    refine pos_iff_ne_zero.2 fun h => ?_
    rw [h, Lev.jump, leftLim_eq_of_eq_bot _ (by simp), sub_self] at hj
    exact lt_irrefl _ hj
  refine ⟨h0, ?_, (ite_eq_left (NNReal.coe_nonneg u)).trans (by rw [Real.toNNReal_coe])⟩
  rw [sideCode_path, K.proc]
  exact jump_above K.shape.cadlag h0

/-- **35.J2 on one sample.** -/
theorem Known.jumps : (∀ r ∈ falls (sideCode γ x e G).path, ∃ φ g, DiskAt γ ch F G r φ g) ∧
    ∀ r φ g, DiskAt γ ch F G r φ g → r ∈ falls (sideCode γ x e G).path ∧ RDisk.mk γ g = (sideCode γ x e G).mark r ∧
      perim γ g = -Lev.jump (sideCode γ x e G).path r ∧ φ pole = skel γ ch F G r := by
  have skelUp : ∀ u : ℝ≥0, skel γ ch F G u = contourPt γ ch F u := fun u =>
    (ite_eq_left (NNReal.coe_nonneg u)).trans (by rw [Real.toNNReal_coe])
  constructor
  · intro r hr
    have hr' : Lev.jump (sideCode γ x e G).path r < 0 := hr
    rcases lt_trichotomy r 0 with h | rfl | h
    · obtain ⟨v, rfl⟩ : ∃ v : ℝ≥0, r = -(v : ℝ) := ⟨(-r).toNNReal, by rw [Real.coe_toNNReal _ (by linarith), neg_neg]⟩
      have hv : 0 < v := by have := neg_lt_zero.1 h; exact_mod_cast this
      rw [sideCode_path, jump_below K.low.cadlag hv] at hr'
      exact ⟨_, _, .below v (neg_lt_zero.1 hr')⟩
    · rw [sideCode_path, jump_zero K.low.cadlag (by rw [K.proc]; exact K.shape.zero) K.low.zero] at hr'
      exact absurd hr' (lt_irrefl _)
    · obtain ⟨u, rfl⟩ : ∃ u : ℝ≥0, r = (u : ℝ) := ⟨r.toNNReal, (Real.coe_toNNReal _ h.le).symm⟩
      have hu : 0 < u := by exact_mod_cast h
      have h1 : Lev.jump (sideCode γ x e G).path u = Lev.jump (sideProc γ e ch F) u := by
        rw [sideCode_path, K.proc]; exact jump_above K.shape.cadlag hu
      rw [h1] at hr'
      rcases K.shape.only u hr'.ne with ⟨v, hv, rfl⟩ | ⟨i, hi, rfl⟩
      · exact ⟨_, _, .circle v hv⟩
      · exact ⟨_, _, .bead i hi⟩
  · intro r φ g hD
    cases hD with
    | below v hv =>
      have h0 : 0 < v := S33J1.jump_pos hv
      have h1 : -(v : ℝ) < 0 := neg_lt_zero.2 h0
      have h2 : Lev.jump (sideCode γ x e G).path (-(v : ℝ)) = -Lev.jump G.path v := by rw [sideCode_path]; exact jump_below K.low.cadlag h0
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Lev.jump (sideCode γ x e G).path (-(v : ℝ)) < 0
        rw [h2]; exact neg_lt_zero.2 hv
      · rw [RDisk.mk_rep]
        exact ((ite_eq_right (not_le.2 h1)).trans (by rw [neg_neg, Real.toNNReal_coe])).symm
      · rw [h2, neg_neg]; exact K.lowSize v hv
      · rw [low_root ch K.lowSize hv]
        exact ((ite_eq_right (not_le.2 h1)).trans (by rw [neg_neg, Real.toNNReal_coe])).symm
    | circle v hv =>
      have h0 : 0 < Lev.jump F.path v := hv
      have h1 := K.shape.circle_jump v hv
      obtain ⟨-, h3, h4⟩ := K.above (u := Lev.circleTime F.path v 0) (by rw [h1]; exact neg_lt_zero.2 h0)
      obtain ⟨U, b, hb, -, ht, hm, -⟩ := K.mat.circle v hv
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Lev.jump (sideCode γ x e G).path (Lev.circleTime F.path v 0 : ℝ≥0) < 0
        rw [h3, h1]; exact neg_lt_zero.2 h0
      · rw [h4, RDisk.mk_rep, ← ht, K.markAt_eq hb, hm]
      · rw [h3, h1, neg_neg]; exact K.upSize v hv
      · rw [skelUp]; exact circle_root ch K.upSize K.up.cadlag K.up.core hv
    | bead i hi =>
      obtain ⟨h1, h2⟩ := K.shape.bead_jump i hi
      obtain ⟨-, h3, h4⟩ := K.above (u := Lev.lineTime F.path (gluedEnd γ e ch i)) (by rw [h1]; exact neg_lt_zero.2 h2)
      obtain ⟨U, b, hb, -, ht, hm, -⟩ := K.mat.bead i hi
      refine ⟨?_, ?_, ?_, ?_⟩
      · show Lev.jump (sideCode γ x e G).path (Lev.lineTime F.path (gluedEnd γ e ch i) : ℝ≥0) < 0
        rw [h3, h1]; exact neg_lt_zero.2 h2
      · rw [h4, ← ht, K.markAt_eq hb, hm]
      · rw [h3, h1, neg_neg]
      · rw [skelUp]; exact bead_root K.ext K.upSize K.up hi

omit K

/-! ## Almost every sample -/

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve}

/-- The law of an added forest. (Also in the join file `Sk35JoinA`, which must not be imported here.) -/
theorem low_law (hγ : Range γ) {F : (e : Side) → Ω → Forest γ e.opp} (H : Full γ P h c F) (e : Side) : HasLawOn P (F e) (forestLaw γ e.opp) := by
  have := H.prob
  have hch := isProb_chord (show 0 < ctr γ by linarith [(ctr_range hγ).1])
  have h1 : HasLawOn P (fun ω => (F .left ω, F .right ω)) ((forestLaw γ Side.left.opp).prod (forestLaw γ Side.right.opp)) :=
    HasLawOn.trans' H.law ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩
  cases e
  · exact HasLawOn.trans' (g := Prod.fst) h1 ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  · exact HasLawOn.trans' (g := Prod.snd) h1 ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

theorem ae_forest (hγ : Range γ) (s : Side) : ∀ᵐ F : Forest γ s ∂forestLaw γ s, Lev.IsGoodPath F.path ∧ Sized F := by
  filter_upwards [ae_good (s := s) hγ, forest_perim hγ s] with F h1 h2
  exact ⟨h1.1, fun v hv => h2 v hv _ (RDisk.mk_rep _)⟩

/-- Almost every sample is known. -/
theorem ae_known (hγ : Range γ) {F : (e : Side) → Ω → Forest γ e.opp} (H : Full γ P h c F) :
    ∀ᵐ ω ∂P, ∀ e d, IsExtList γ (h ω, c ω) e d → Known γ (h ω, c ω) e d.out (forestOf γ (h ω, c ω) e) (F e ω) := by
  have HS := H.setting
  have h1 : ∀ᵐ ω ∂P, ∀ e, Lev.IsGoodPath (F e ω).path ∧ Sized (F e ω) := ae_all_iff.2 fun e => HasLawOn.ae (low_law hγ H e) (ae_forest hγ _)
  have h2 : ∀ᵐ ω ∂P, ∀ e, Lev.IsGoodPath (forestOf γ (h ω, c ω) e).path ∧ Sized (forestOf γ (h ω, c ω) e) := ae_all_iff.2 fun e =>
    HasLawOn.ae (S34J1.side_law hγ HS e) (Measure.quasiMeasurePreserving_snd.ae (ae_forest hγ e))
  have h3 := ae_all_iff.2 fun e => S33P4.side_facts hγ HS e
  filter_upwards [h1, h2, h3, S34J1.ext_list hγ HS, S33J1.matched hγ HS] with ω k1 k2 k3 k4 k5 e d hd
  obtain ⟨j1, j2, j3⟩ := k5 e
  obtain ⟨hS, hG⟩ := k3 e d.out ((k4 e).2 d hd)
  exact ⟨fun U b b' hb hb' => (j1 U b b' hb hb').1, j2, j3 d hd, hS, hG,
    S33P4.net_eq (fun U b b' hb hb' => ⟨(j1 U b b' hb hb').1, (j1 U b b' hb hb').2.1⟩) j2 (j3 d hd) hS, (k2 e).1, (k2 e).2, (k1 e).1, (k1 e).2⟩

/-- **Piece 35.J2. The disks of the glued side are the marked jumps of the code**: one for each downward jump, with its size, field and final root,
attached with the root to `P(r)`. Text `49-slide.tex`, lines 24-42, 51-54. -/
theorem marked_jumps : ∀ {γ : ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {h : Ω → HField} {c : Ω → Curve} {F : (e : Side) → Ω → For.Forest γ e.opp} (hγ : Zip.Range γ) (H : Zip.Full γ P h c F),
    ∀ᵐ ω ∂P, ∀ e d, Zip.IsExtList γ (h ω, c ω) e d →
      let s := (figOf h c F ω).code e
      let X := Zip.forestOf γ (h ω, c ω) e
      (∀ r ∈ Zip.falls s.path, ∃ φ g, Zip.DiskAt γ d.out X (F e ω) r φ g) ∧
      ∀ r φ g, Zip.DiskAt γ d.out X (F e ω) r φ g → r ∈ Zip.falls s.path ∧ For.RDisk.mk γ g = s.mark r ∧
        Zip.perim γ g = -Lev.jump s.path r ∧ φ pole = Zip.skel γ d.out X (F e ω) r := by
  intro γ Ω _ P h c F hγ H
  filter_upwards [ae_known hγ H] with ω hω e d hd
  have hc : (figOf h c F ω).code e = sideCode γ (h ω, c ω) e (F e ω) := by cases e <;> rfl
  rw [hc]
  exact (hω e d hd).jumps

end MoT.S35J2
