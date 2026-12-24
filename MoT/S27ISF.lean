import MoT.S27ISA
import MoT.S27OAC
import MoT.S27OADef
import MoT.S27OC
import MoT.S27OCK
import MoT.S27WFDef

/-!
# S27IS, part F: almost every sample is typical; composition of realizations
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27IS

open MoT.For MoT.Lev MoT.S27F6 MoT.S27OC

variable {γ : ℝ} {s : Side}

/-! ## Composition -/

theorem Realizes.symm {A B : Beaded} {Φ : A.X ≃ₜ B.X} {e : A.ι ≃ B.ι} (h : Realizes γ A B Φ e) : Realizes γ B A Φ.symm e.symm := by
  refine ⟨by rw [← h.mark, Φ.symm_apply_apply], fun i => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h.chart (e.symm i)
  rw [e.apply_symm_apply] at h2 h3
  obtain ⟨g, g1, g2, -⟩ := exists_inv h1
  refine ⟨g, g1, ?_, fun z hz => ?_⟩
  · rw [h2, chg_comp γ h1.conf g1.conf]
    conv_lhs => rw [← chg_id γ (B.field i)]
    have he : EqOn (ψ ∘ g) id (points hWin) := g2
    refine Lib.N21_2Fin.pullAdd_congr_window _ (fun z hz => (he hz).symm) fun z hz => ?_
    simp only [corr, he.deriv hWin.isOpen hz]
  · rw [Homeomorph.symm_apply_eq, h3 _ (g1.2.mapsTo hz), g2 z hz]

theorem Realizes.trans {A B C : Beaded} {Φ : A.X ≃ₜ B.X} {e : A.ι ≃ B.ι} {Φ' : B.X ≃ₜ C.X} {e' : B.ι ≃ C.ι} (h : Realizes γ A B Φ e)
    (h' : Realizes γ B C Φ' e') : Realizes γ A C (Φ.trans Φ') (e.trans e') := by
  refine ⟨by simp [h.mark, h'.mark], fun i => ?_⟩
  obtain ⟨ψ, h1, h2, h3⟩ := h.chart i
  obtain ⟨ψ', g1, g2, g3⟩ := h'.chart (e i)
  refine ⟨ψ' ∘ ψ, ConfOnto.comp g1 h1, ?_, fun z hz => ?_⟩
  · rw [h2, g2, chg_comp γ g1.conf h1.conf]; rfl
  · show Φ' (Φ (A.chart i z)) = C.chart (e' (e i)) (ψ' (ψ z))
    rw [h3 z hz, g3 _ (h1.2.mapsTo hz)]

/-- **In one presentation `B` the surface has one reading**: record and positions do not depend on the realization. -/
theorem one_reading {B : Beaded} {F F' : Forest γ s} (T : Typical F) (T' : Typical F') {Φ : (glued γ bare (only s F)).X ≃ₜ B.X}
    {e : (glued γ bare (only s F)).ι ≃ B.ι} {Φ' : (glued γ bare (only s F')).X ≃ₜ B.X} {e' : (glued γ bare (only s F')).ι ≃ B.ι}
    (h : Realizes γ _ B Φ e) (h' : Realizes γ _ B Φ' e') :
    F = F' ∧ (∀ p (hp : p ∈ filled F) (hp' : p ∈ filled F'), Φ ⟨p, hp⟩ = Φ' ⟨p, hp'⟩) ∧
      ∀ v ∈ jumps F.path, ∃ k k', e (.inr ⟨(s, v), k⟩) = e' (.inr ⟨(s, v), k'⟩) := by
  obtain ⟨h1, h2, h3⟩ := rigid T T' (h.trans h'.symm)
  refine ⟨h1, fun p hp hp' => ?_, fun v hv => ?_⟩
  · have k : Φ'.symm (Φ ⟨p, hp⟩) = ⟨p, hp'⟩ := Subtype.ext (h2 ⟨p, hp⟩)
    exact (Homeomorph.symm_apply_eq _).1 k
  · obtain ⟨k, k', h4⟩ := h3 v hv
    exact ⟨k, k', (Equiv.symm_apply_eq _).1 h4⟩

/-! ## Typical samples -/

/-- Almost every forested line is typical. -/
theorem ae_typical (hγ : γ ∈ Ioo (√2) 2) (s : Side) : ∀ᵐ F ∂forestLaw γ s, Typical F := by
  have h1 := S27F6.ae_reg (s := s) hγ
  filter_upwards [h1, ae_good (s := s) hγ, S27OA.ae_stack (index_range hγ) (MoT.S27FO.path_isPosStable (s := s) hγ) (h1.mono fun F h => h.path),
    S27OA.ae_clocked (s := s) hγ] with F a b c d
  exact ⟨⟨a.path, fun u w h => S29N1.exists_jump b.2 h, fun v hv => (a.disk v hv).mass, fun v hv => (a.disk v hv).diffuse⟩, c, d⟩

theorem root_of {r : RawChain HField} {G : Forest γ s} (h : Rooted γ r s G) : ∀ v ∈ jumps G.path, ∃ i, (r i).isSome ∧
    bankPos γ r s.opp i 0 < ENNReal.ofReal (lineCoord G.path v) ∧ ∃ x, ENNReal.ofReal (lineCoord G.path v) < bankPos γ r s.opp i x := fun v hv => by
  obtain ⟨i, hi, h1, h2⟩ := h.root v hv
  rw [← S29N3B.pos_sup] at h2
  exact ⟨i, hi, by rw [S29N3B.pos_zero]; exact h1, lt_iSup_iff.1 h2⟩

theorem rooted_of {r : RawChain HField} {G : Forest γ s} (T : Typical G) (h : ∀ v ∈ jumps G.path, ∃ i, (r i).isSome ∧
    bankPos γ r s.opp i 0 < ENNReal.ofReal (lineCoord G.path v) ∧ ∃ x, ENNReal.ofReal (lineCoord G.path v) < bankPos γ r s.opp i x) : Rooted γ r s G := by
  refine ⟨T.reg, T.proper.dense, fun v hv => ?_⟩
  obtain ⟨i, hi, h1, x, h2⟩ := h v hv
  refine ⟨i, hi, by rw [← S29N3B.pos_zero]; exact h1, h2.trans_le ?_⟩
  rw [← S29N3B.pos_sup]; exact le_iSup (bankPos γ r s.opp i) x

theorem typicalRec_of {x : Chain (Bead γ)} {A : Forests γ} (hA : ∃ s G, A s = some G)
    (h : ∀ s G, A s = some G → Typical G ∧ ∃ r, plainBeads γ r = x ∧ Good γ r ∧ Rooted γ r s G) : TypicalRec (x, A) := by
  refine ⟨?_, fun s G hG => (h s G hG).1, fun s G hG => ?_⟩
  · obtain ⟨s, G, hG⟩ := hA
    obtain ⟨-, r, h1, h2, -⟩ := h s G hG
    exact ⟨r, h1, S27WF.chain_iff.2 h2⟩
  · obtain ⟨-, r, h1, h2, h3⟩ := h s G hG
    exact ⟨r, h1, S27WF.chain_iff.2 h2, root_of h3⟩

/-- Almost every singly forested wedge is typical. -/
theorem ae_single (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W) (s : Side) :
    ∀ᵐ q ∂(wedge γ W).prod (forestLaw γ s), TypicalRec (q.1, only s q.2) := by
  filter_upwards [ae_rooted hγ hW s, Measure.quasiMeasurePreserving_snd.ae (ae_typical hγ s)] with q a b
  exact typicalRec_of ⟨s, q.2, only_self s q.2⟩ (of_only (p := fun t G => Typical G ∧ ∃ r, plainBeads γ r = q.1 ∧ Good γ r ∧ Rooted γ r t G) ⟨b, a⟩)

/-- Almost every doubly forested wedge is typical. -/
theorem ae_double (hγ : γ ∈ Ioo (√2) 2) {W : ℝ} (hW : 0 < W) :
    ∀ᵐ q ∂(wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right)),
      TypicalRec (q.1, both fun | .left => q.2.1 | .right => q.2.2) := by
  have m1 : MeasurePreserving (Prod.map id Prod.fst : Chain (Bead γ) × Forest γ .left × Forest γ .right → Chain (Bead γ) × Forest γ .left)
      ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ((wedge γ W).prod (forestLaw γ .left)) :=
    (MeasurePreserving.id _).prod measurePreserving_fst
  have m2 : MeasurePreserving (Prod.map id Prod.snd : Chain (Bead γ) × Forest γ .left × Forest γ .right → Chain (Bead γ) × Forest γ .right)
      ((wedge γ W).prod ((forestLaw γ .left).prod (forestLaw γ .right))) ((wedge γ W).prod (forestLaw γ .right)) :=
    (MeasurePreserving.id _).prod measurePreserving_snd
  filter_upwards [m1.quasiMeasurePreserving.ae (ae_rooted hγ hW .left), m2.quasiMeasurePreserving.ae (ae_rooted hγ hW .right),
    m1.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (ae_typical hγ .left)),
    m2.quasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd.ae (ae_typical hγ .right))] with q a b c d
  refine typicalRec_of ⟨.left, q.2.1, rfl⟩ fun s G hG => ?_
  cases s
  · obtain rfl := Option.some.inj hG; exact ⟨c, a⟩
  · obtain rfl := Option.some.inj hG; exact ⟨d, b⟩

/-- Typical records in the words of the proof, for every presentation of the background. -/
theorem TypicalRec.good {R : Rec γ} (T : TypicalRec R) {r : RawChain HField} (hr : plainBeads γ r = R.1) :
    Good γ r ∧ ∀ s G, R.2 s = some G → Rooted γ r s G := by
  constructor
  · obtain ⟨r₁, h1, h2⟩ := T.chain
    exact (S27WF.chain_iff.1 h2).same (h1.trans hr.symm)
  · intro s G hG
    obtain ⟨r₁, h1, h2, h3⟩ := T.root s G hG
    exact (rooted_of (T.forest s G hG) h3).same (S27WF.chain_iff.1 h2) (h1.trans hr.symm)

end MoT.S27IS
