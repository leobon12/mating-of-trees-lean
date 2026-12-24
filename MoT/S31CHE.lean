import IGBlueprint.Lib.N74_3Fin
import IGBlueprint.S53Dual
import MoT.S31CHD
import MoT.S22C1F
import MoT.S16RBD

/-!
# 31.B1c, part E: the chosen block and chart of an interval; gaps, beads and lengths

`AbsBead.chosen`: the choices `block`, `emb` of the interval of a bead are this bead, up to a dilation. `HalfAt.gap`, `HalfAt.of_gap`: the beads of a list
are the gaps of the common running minima (22.C1). `HalfAt.prefixLen_eq`, `HalfAt.endLen_eq`: the banks before and after a bead, read from the path.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S31CH

open MoT.For MoT.Sfc MoT.Lev
open MoT.S22C1
open MoT.SkB (bankOf)

variable {γ : ℝ} {h : PlaneField} {c : Contour}

/-- A component of the open half as a plane domain. -/
theorem comp_plane {a : ℝ} {U : Set ℂ} : IsComp (interior (c.η '' Ici a)) U ↔ IsComp (Sk25.openHalf c a) (pt '' U) := by
  have hO : Sk25.openHalf c a = pt '' interior (c.η '' Ici a) := rfl
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨pt z, by rw [hO]; exact mem_image_of_mem _ hz, by rw [hO]; exact S12E1.pt_comp hz⟩
  · rintro ⟨_, hz, e⟩
    rw [hO] at hz e
    obtain ⟨z, hz, rfl⟩ := hz
    exact ⟨z, hz, OnePoint.coe_injective.image_injective (e.trans (S12E1.pt_comp hz).symm)⟩

/-- **The choices of an interval.** -/
theorem AbsBead.chosen (hc : ContourFacts c) (hcont : Continuous c.η) {A B : ℝ} {D : Region} {p : Dec hWin 1} {F : SphereMap} {β : ℝ → Sph}
    (H : AbsBead γ h c A B D p F β) :
    (∃ v : ℝ, 0 < v ∧ outBead p = mulDec γ (v : ℂ) (block γ h c A B) ∧
      ∀ z ∈ points hWin, localCoord (F ∘ exchange) z = emb γ h c A B ((v : ℂ) * z)) ∧
    Conf (emb γ h c A B) hWin ⊤ ∧ (block γ h c A B).1 = chg γ hWin (emb γ h c A B) h ∧ pt '' (emb γ h c A B '' points hWin) = D := by
  obtain ⟨D', β', H'⟩ : IsAbs γ h c A B (Classical.epsilon (IsAbs γ h c A B)) :=
    Classical.epsilon_spec (p := IsAbs γ h c A B) ⟨(p, F), D, β, H⟩
  obtain rfl := H.region hc hcont H'
  have hE : Extended ((Classical.epsilon (IsAbs γ h c A B)).2 ∘ exchange) half D := by
    have := S27CB.ext_comp H'.chart H'.pole_notMem S27CB.ext_exchange subset_rfl
    rwa [H'.chart.1.2.2.1.image_eq] at this
  obtain ⟨k, l⟩ := S27CB.conf_of_ext (U := ⊤) hE H'.pole_notMem fun _ _ => trivial
  refine ⟨H.dil H', k, H'.field, ?_⟩
  rw [← hE.1.2.2.1.image_eq, image_image]
  show _ = _ '' (pt '' points hWin)
  rw [image_image]
  exact image_congr fun z hz => (l z hz).symm

namespace HalfAt

variable {Z : ℝ → ℝ × ℝ} {a : ℝ} {r : RawChain (Dec hWin 1)} {V : ℕ → Region} {F : ℕ → SphereMap}
  {o e : ℕ → ℝ≥0} {β : ℕ → ℝ → Sph}

theorem mem_res (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) (t : ℝ≥0) :
    t ∈ simMin (S22C1.half Z a .right) ↔ ∀ n, (r n).isSome → ¬ (o n < t ∧ t < e n) := by
  rw [S.core.simMin_iff hk]
  constructor
  · intro ht n hn h1
    refine ht.2 n hn ?_
    rw [(S.op_eq hn).1, (S.op_eq hn).2]
    exact ⟨NNReal.coe_lt_coe.2 h1.1, NNReal.coe_lt_coe.2 h1.2⟩
  · refine fun ht => ⟨t.2, fun n hn h1 => ht n hn ?_⟩
    rw [(S.op_eq hn).1, (S.op_eq hn).2] at h1
    exact ⟨NNReal.coe_lt_coe.1 h1.1, NNReal.coe_lt_coe.1 h1.2⟩

theorem lt (S : HalfAt γ h c Z a r V F o e β) {n : ℕ} (hn : (r n).isSome) : o n < e n := by
  obtain ⟨⟨l, p⟩, hp⟩ := Option.isSome_iff_exists.1 hn
  exact (S.path n l p hp).lt

/-- A bead is a gap. -/
theorem gap (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) {n : ℕ} (hn : (r n).isSome) :
    IsGap (simMin (S22C1.half Z a .right)) (o n) (e n) := by
  have HI := read_ivl S.core.read hk
  refine ⟨S.lt hn, ?_, ?_, fun t ht h1 => (S.mem_res hk t).1 h1 n hn ht⟩
  · rw [S.core.simMin_iff hk, ← (S.op_eq hn).1]; exact HI.opening hn
  · rw [S.core.simMin_iff hk, ← (S.op_eq hn).2]; exact HI.closing hn

/-- A gap is a bead. -/
theorem of_gap (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) {g d : ℝ≥0} (hg : IsGap (simMin (S22C1.half Z a .right)) g d) :
    ∃ n, (r n).isSome ∧ g = o n ∧ d = e n := by
  obtain ⟨u, hu⟩ := exists_between hg.lt
  have h1 := mt (S.mem_res hk u).2 (hg.empty u hu)
  push Not at h1
  obtain ⟨n, hn, h2, h3⟩ := h1
  have G := S.gap hk hn
  refine ⟨n, hn, le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · exact not_lt.1 fun h => G.empty g ⟨h, hu.1.trans h3⟩ hg.left
  · exact not_lt.1 fun h => hg.empty _ ⟨h, h2.trans hu.2⟩ G.left
  · exact not_lt.1 fun h => hg.empty _ ⟨hu.1.trans h3, h⟩ G.right
  · exact not_lt.1 fun h => G.empty d ⟨h2.trans hu.2, h⟩ hg.right

/-- The bank before a bead. -/
theorem prefixLen_eq (S : HalfAt γ h c Z a r V F o e β) (hk : 2 < γ ^ 2) (s : Side) {n : ℕ} (hn : (r n).isSome) :
    Anc.prefixLen γ (forget r) s n = ENNReal.ofReal (-coord s (S22C1.half Z a .right (o n))) ∧
      Anc.endLen γ (forget r) s n = ENNReal.ofReal (-coord s (S22C1.half Z a .right (e n))) := by
  have HI := read_ivl S.core.read hk
  have hs : bankOf .right s = s := rfl
  have h1 := S.core.bankPos_eq hk s hn 0
  have h2 : bankLen γ (fieldAt (forget r) n) s (Ioc 0 0) = 0 := by rw [Ioc_self, measure_empty]
  have h3 : bankPos γ (forget r) s n 0 = Anc.prefixLen γ (forget r) s n + bankLen γ (fieldAt (forget r) n) s (Ioc 0 0) := rfl
  rw [h3, h2, add_zero, add_zero] at h1
  have h4 := (S.core.res_record hk s (HI.opening hn)).2
  have h5 := (S.core.res_record hk s (HI.closing hn)).2
  have f4 := S.core.upto_lt hk s (HI.opening hn).1
  have f5 := S.core.upto_lt hk s (HI.closing hn).1
  rw [hs] at h4 h5 f4 f5
  constructor
  · rw [coord_half, ← (S.op_eq hn).1, h4, neg_neg, ENNReal.ofReal_toReal f4.ne, h1]
  · rw [coord_half, ← (S.op_eq hn).2, h5, neg_neg, ENNReal.ofReal_toReal f5.ne, HI.upto_closing _ hn, ← h1]
    rfl

end HalfAt

/-- The banks before and after a bead do not depend on the presentation. -/
theorem link_len {r r' : RawChain (Dec hWin 1)} (K : S16RB.Link γ r r') (hr : S16RB.Lens γ r) (s : Side) (n : S16RB.Occ r) :
    Anc.prefixLen γ (forget r') s (K.e n).1 = Anc.prefixLen γ (forget r) s n.1 ∧
      Anc.endLen γ (forget r') s (K.e n).1 = Anc.endLen γ (forget r) s n.1 := by
  have h0 : ∀ (u : RawChain (Dec hWin 1)) k, bankPos γ (forget u) s k 0 = Anc.prefixLen γ (forget u) s k := fun u k => by
    have : bankLen γ (fieldAt (forget u) k) s (Ioc 0 0) = 0 := by rw [Ioc_self, measure_empty]
    show Anc.prefixLen γ (forget u) s k + bankLen γ (fieldAt (forget u) k) s (Ioc 0 0) = _
    rw [this, add_zero]
  have h1 := K.bankPos_eq hr s n 0
  rw [mul_zero, h0, h0] at h1
  refine ⟨h1, ?_⟩
  unfold Anc.endLen
  rw [h1, K.field_eq, (hr.occ n).total (K.pos n)]

end MoT.S31CH
