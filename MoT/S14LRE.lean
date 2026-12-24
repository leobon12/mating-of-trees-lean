import MoT.S14LRC
import MoT.S13XD
import MoT.S27WFDef

/-!
# DMS 1.14, reflection, part E: the mirrored record gives the mirrored space, and is well-formed (deterministic)

`mirror_same`: for every chain `r` and every regular forest `G` of side `s`, the mirror image of `r` with `G` on its bank `s.opp` is the mirrored chain with
the mirrored forest on its bank `s`. `wf_reflect`: the mirrored record is well-formed.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S14LR

open MoT.For MoT.Lev MoT.S13X MoT.S27F6 MoT.S27OC MoT.S34J1

variable {γ : ℝ} {r : RawChain HField} {s : Side}

/-- The mirror of the sphere. -/
abbrev mS : Sph ≃ₜ Sph := Lib.N5_4.mirrorHomeo

theorem mS_pt (z : ℂ) : mS (pt z) = pt (sg z) := Lib.N1_1.mirror_pt z
theorem mS_real (x : ℝ) : mS (realPt x) = realPt (-x) := mir_real x
theorem mS_symm (w : Sph) : mS.symm w = mS w := by rw [Homeomorph.symm_apply_eq]; exact (Lib.N1_1.mirror_mirror w).symm

theorem half_mS : Half mS ∧ Half mS.symm := by
  have h : Half mS := ⟨Lib.N1_1.mirror_pole, fun z hz => ⟨sg z, by rwa [sg_im], mS_pt z⟩, fun z hz => ⟨sg z, by rwa [sg_im], mS_pt z⟩⟩
  refine ⟨h, ⟨(mS_symm _).trans h.pole, fun z hz => ?_, fun z hz => ?_⟩⟩
  · rw [mS_symm]; exact h.pos z hz
  · rw [mS_symm]; exact h.nonneg z hz

theorem mS_zero : mS (pt 0) = pt 0 := by rw [mS_pt]; simp [sg]

theorem bankVec_flip (r : RawChain HField) (t : Side) (y : ℝ) (i : ℕ) :
    bankVec γ (r.map Anc.flip) t.opp y i = mS (bankVec γ r t y i) := by
  by_cases hi : (r i).isSome
  · have e : ∀ x, bankPos γ (r.map Anc.flip) t.opp i x = bankPos γ r t i x := fun x => by rw [bankPos_flip hi, opp_opp]
    unfold bankVec
    simp only [flip_isSome, e, hi, ite_true]
    split_ifs
    · exact mS_zero.symm
    · rw [mS_real, sign_opp]; congr 1; ring
    · exact Lib.N1_1.mirror_pole.symm
  · rw [bankVec_off r t y hi, bankVec_off _ _ y (by rwa [flip_isSome])]
    exact mS_zero.symm

/-- The beads of the mirrored chain. -/
def occE (r : RawChain HField) : Occ r ≃ Occ (r.map Anc.flip) := Equiv.subtypeEquivRight fun i => by rw [flip_isSome]

theorem only_some {G : Forest γ s} {t : Side} {K : Forest γ t} (h : only s G t = some K) : ∃ e : t = s, e ▸ K = G := by
  by_cases ht : t = s
  · subst ht; rw [only_self] at h; exact ⟨rfl, (Option.some.inj h).symm⟩
  · rw [show only s G t = none by simp [only, noForest, Function.update_of_ne ht]] at h; exact absurd h (by simp)

/-- The chosen chart of the mirrored disk. -/
theorem rep_reflect (d : RDisk γ) : ∃ a b : ℝ, 0 < a ∧ (RDisk.reflect γ d).rep = chg γ hWin (affChart a b) (Anc.flip d.rep) := by
  have h : RDisk.mk γ (Anc.flip d.rep) = RDisk.mk γ (RDisk.reflect γ d).rep := by
    rw [RDisk.mk_rep, ← RDisk.reflect_mk, RDisk.mk_rep]
  exact S35S4B.same_of_mk h

/-- **The mirror image of the glued space is the glued space of the mirrored record.** -/
theorem mirror_same (hγ : γ ∈ Ioo 0 2) {G : Forest γ s} (hG : Reg G) (hf : ∀ v ∈ jumps G.path, Full2 γ (G.disk v).rep) (r : RawChain HField) :
    SameBeaded γ (Beaded.reflect (glued γ r (only s G))) (glued γ (r.map Anc.flip) (only s.opp (Forest.reflect G))) := by
  choose a b ha hab using fun v => rep_reflect (G.disk v)
  have hcirc : ∀ v u, (Forest.reflect G).onCircle v u = antiS (a v) (b v) (ha v) (G.onCircle v u) := fun v u => by
    by_cases hv : v ∈ jumps G.path
    · have hv' : v ∈ jumps (Forest.reflect G).path := hv
      unfold Forest.onCircle
      rw [ite_eq_left hv, ite_eq_left hv', bdryPt_eq, bdryPt_eq]
      have e1 : rootLen γ ((Forest.reflect G).disk v).rep = (rootLen γ (G.disk v).rep).map (anti (a v) (b v)) := by
        show rootLen γ (RDisk.reflect γ (G.disk v)).rep = _
        rw [hab v]; exact rootLen_mirror hγ (hf v hv) (b v) (ha v)
      rw [e1]
      have key := fun w => bp_anti (b := b v) (hG.disk v hv) (ha v) w
      cases s
      · have h1 := key (jump G.path v - u)
        rw [sub_sub_cancel] at h1; exact h1
      · exact key u
    · have hv' : v ∉ jumps (Forest.reflect G).path := hv
      unfold Forest.onCircle
      rw [ite_eq_right hv, ite_eq_right hv', antiS_pole]
  have L : Link γ r (r.map Anc.flip) (only s G) (only s.opp (Forest.reflect G)) (occE r) (fun _ => mS) Side.opp fun _ v => antiS (a v) (b v) (ha v) :=
    { half := fun _ => half_mS
      zero := fun _ => mS_zero
      ord := fun i j => by
        show _ ↔ lab (r.map Anc.flip) i.1 < lab (r.map Anc.flip) j.1
        rw [flip_lab, flip_lab]
      bank := fun t y i => bankVec_flip r t y i.1
      invol := opp_opp
      opp := fun _ => rfl
      disk := fun _ v => half_antiS (ha v)
      some := fun t => by cases s <;> cases t <;> simp [only, noForest, Side.opp] <;> rfl
      forest := fun t t' K K' ht hK hK' => by
        obtain ⟨rfl, e1⟩ := only_some hK
        subst ht
        obtain ⟨_, e2⟩ := only_some hK'
        have e1 : K = G := e1
        have e2 : K' = Forest.reflect G := e2
        subst e1 e2
        exact ⟨rfl, hcirc⟩ }
  refine same_of_link (ρ := sg) (g := Anc.flip) L (fun z hz => (mi_half z).1 hz) (fun i => ⟨id, confOnto_id, ?_, fun z _ => ?_⟩) fun t K K' hK hK' v _ => ?_
  · rw [chg_id]; exact (flip_fieldAt i.2).symm
  · show mS (pt (sg z)) = _
    rw [mS_pt, sg_sg]; rfl
  · obtain ⟨rfl, e1⟩ := only_some hK
    obtain ⟨_, e2⟩ := only_some hK'
    have e1 : K = G := e1
    have e2 : K' = Forest.reflect G := e2
    subst e1 e2
    refine ⟨affChart (a v)⁻¹ (-(b v / a v)), S35S4B.confOnto_aff _ (inv_pos.2 (ha v)), S35S4B.same_symm (ha v) (hab v), fun z _ => ?_⟩
    rw [antiS_pt, sg_sg]

/-! ## Well-formed records -/

theorem proper_reflect (hγ : γ ∈ Ioo 0 2) {G : Forest γ s} (hG : Proper G) (hf : ∀ v ∈ jumps G.path, Full2 γ (G.disk v).rep) :
    Proper (Forest.reflect G) := by
  have hL : ∀ v ∈ jumps G.path, Loop (rootLen γ (RDisk.reflect γ (G.disk v)).rep) (jump G.path v) := fun v hv => by
    obtain ⟨a, b, ha, h⟩ := rep_reflect (G.disk v)
    rw [h, rootLen_mirror hγ (hf v hv) b ha]
    exact anti_loop ((S27WF.proper_iff.1 hG).reg.disk v hv) b ha
  exact ⟨hG.path, hG.dense, fun v hv => (hL v hv).mass, fun v hv => (hL v hv).diffuse⟩

theorem chain_reflect {r : RawChain HField} (h : ProperChain γ r) : ProperChain γ (r.map Anc.flip) where
  chart i hi a ha B hB hm := by
    rw [flip_isSome] at hi
    have e : chg γ hWin (mulChart (a : ℂ)) (Anc.flip (fieldAt r i)) = Anc.flip (chg γ hWin (mulChart (a : ℂ)) (fieldAt r i)) := by
      have h1 := flip_aff (γ := γ) 0 ha (fieldAt r i)
      rw [neg_zero, show affChart a 0 = mulChart (a : ℂ) from funext fun z => by simp [affChart, mulChart]] at h1
      exact h1.symm
    have hB' : Neg.neg ⁻¹' B ⊆ ({0}ᶜ : Set ℝ) := fun x hx h0 => hB hx (by rw [show x = 0 from h0]; simp)
    rw [flip_fieldAt hi, e, qLen_flip, qLen_flip, neg_map_apply, neg_map_apply, h.chart i hi a ha _ hB' (measurable_neg hm)]
    congr 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨-x, hx, by simp⟩
    · rintro ⟨x, hx, e⟩; exact ⟨-x, by simpa using hx, by simp only [mul_neg]; rw [show a * x = -y from e, neg_neg]⟩
  diffuse i hi := by
    rw [flip_isSome] at hi
    rw [flip_fieldAt hi, qLen_flip]
    exact diffuse_map continuous_neg neg_neg (neg_map_apply _) (fun z hz => by simpa using hz) (h.diffuse i hi)
  labels i j hi hj he := by
    rw [flip_isSome] at hi hj
    rw [flip_lab, flip_lab] at he
    exact h.labels i j hi hj he
  finite e i hi x := by
    rw [flip_isSome] at hi
    rw [bankPos_flip hi]; exact h.finite _ i hi x
  infinite e y := by
    obtain ⟨i, hi, x, hx⟩ := h.infinite e.opp y
    exact ⟨i, by rwa [flip_isSome], x, by rwa [bankPos_flip hi]⟩

theorem cF_default : cF γ default = default := by
  have h := cF_plain (γ := γ) (fun _ => none)
  exact h

theorem wf_reflect (hγ : γ ∈ Ioo 0 2) {c : Chain (Bead γ)} {G : Forest γ s} (h : WellFormed (c, only s G))
    (hf : ∀ v ∈ jumps G.path, Full2 γ (G.disk v).rep) : WellFormed (cF γ c, only s.opp (Forest.reflect G)) := by
  refine ⟨fun t K hK => ?_, h.chain.imp (fun h1 => ?_) fun ⟨r, h1, h2⟩ => ⟨r.map Anc.flip, ?_, chain_reflect h2⟩⟩
  · obtain ⟨rfl, e1⟩ := only_some hK
    have e1 : K = Forest.reflect G := e1
    rw [e1]; exact proper_reflect hγ (h.forest _ G (only_self _ G)) hf
  · show cF γ c = default
    rw [show c = default from h1, cF_default]
  · show _ = cF γ c
    rw [← show plainBeads γ r = c from h1, cF_plain]

/-- **The surface of the mirrored record is the mirror image of the surface of the record.** -/
theorem isReflection_record (hγ : γ ∈ Ioo 0 2) {c : Chain (Bead γ)} {G : Forest γ s} (h : WellFormed (c, only s G))
    (hf : ∀ v ∈ jumps G.path, Full2 γ (G.disk v).rep) : IsReflection γ (forested (c, G)) (forested (cF γ c, Forest.reflect G)) := by
  obtain ⟨r, hr⟩ : ∃ r, plainBeads γ r = c := by
    rcases h.chain with h1 | ⟨r, h1, -⟩
    · exact ⟨fun _ => none, (show c = default from h1).symm⟩
    · exact ⟨r, h1⟩
  exact ⟨_, _, h, wf_reflect hγ h hf, rfl, rfl, r, r.map Anc.flip, hr, by rw [← hr, cF_plain],
    mirror_same hγ (S27WF.proper_iff.1 (h.forest s G (only_self s G))).reg hf r⟩

end MoT.S14LR
