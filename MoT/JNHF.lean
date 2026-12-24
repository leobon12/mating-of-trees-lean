import MoT.S19BSC
import MoT.S19BRBD
import MoT.Pf.S19_N5
import MoT.Pf.S23_T10
import MoT.Sec23T9

/-!
# 23.T10 joined

* `lemma19_2_one`: Lemma 19.2 with one function for all couplings and all times. The proof in `Pf/S19_N5.lean` takes the continuous path from 1.10;
  here the reading is `S19BS.core_free` and the continuous path is the one of Theorem 19.3.
* `JNH.T10_half_decoder`: from it and from 23.T9(i) (typed, `Sec23.t23_9`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.JNH

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g MoT.Pf.S19_N5

variable {Ω : Type} [MeasurableSpace Ω] {γ : ℝ} {P : Measure Ω} {h : Ω → PlaneField} {ξ : Ω → Contour}

/-- The increments from a fixed time `a` are the differences of the path of Theorem 19.3: at almost every time. -/
theorem ae_path_from (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (a : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ᵐ t : ℝ, ∀ i, increment γ (h x) η i a t = coord i (lengthPair γ (h x) η t) - coord i (lengthPair γ (h x) η a) := by
  filter_upwards [(MoT.SkB.lemma18_1 γ hγ P h ξ hC (fun _ => 0) (fun n => if n = 0 then 0 else a) 1).1, S19BRB.ae_path hγ hC,
    S19BRB.ae_pathfix hγ hC a] with x h1 h2 h3
  filter_upwards [(volume_preserving_funUnique (Fin 1) ℝ).symm.quasiMeasurePreserving.ae h1, h2.1.2] with t h4 h5 i
  have := Pf.S19_N5a.increment_add h4 (Or.inl (Or.inr ⟨0, by simp⟩)) (Or.inl (Or.inr ⟨1, by simp⟩)) (Or.inr ⟨0, rfl⟩) i (s := 0) (t := a) (u := t)
  rw [h5 i, h3 i, this]
  ring

/-- The same at one fixed time. -/
theorem fix_path_from (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ P h ξ) (a t : ℝ) :
    ∀ᵐ x ∂P, let η := quantumCurve γ (h x) (ξ x)
      ∀ i, increment γ (h x) η i a t = coord i (lengthPair γ (h x) η t) - coord i (lengthPair γ (h x) η a) := by
  filter_upwards [Pf.S23_T10.ae_increment_add γ hγ P h ξ hC 0 a t, S19BRB.ae_pathfix hγ hC a, S19BRB.ae_pathfix hγ hC t] with x h1 h2 h3
  dsimp only
  intro i
  rw [h2 i, h3 i, h1 i]
  ring

/-- **Lemma 19.2 with one function** for all coupled settings and all times. -/
theorem lemma19_2_one : type_of% @Pf.S19_N5.lemma19_2_one := by
  intro γ hγ e u hu
  by_cases hex : Coupled γ (m0 γ) hZ ξZ
  swap
  · refine ⟨fun _ => 0, measurable_const, fun P h ξ hC => absurd (canonical hγ hC).1 hex⟩
  obtain ⟨zm, H, hzi, hHm, hH⟩ := S19BS.core_free γ hγ hex
  have hA := measurable_beadArea hγ
  have hB : ∀ i : Side, Measurable (beadBank γ (e.select i.opp i)) := fun i => measurable_beadBank hγ _
  let g1 : Side → Chain (DBead γ 1) → ℝ := fun i =>
    gc γ u (beadArea γ) (beadBank γ (e.select i.opp i)) (H e i)
  refine ⟨fun c => (g1 .left c, g1 .right c),
    (measurable_gc γ u hA (hB .left) (hHm e .left)).prodMk (measurable_gc γ u hA (hB .right) (hHm e .right)), ?_⟩
  intro Ω _ P h ξ hC a
  refine pull hγ hC (Φ := fun h ξ => ∀ r, IsHalf γ h (quantumCurve γ h ξ) a e r → ∀ i,
    coord i (g1 .left (beads γ r), g1 .right (beads γ r)) =
      increment γ h (quantumCurve γ h ξ) i a (a + e.sign * u)) ?_
  obtain ⟨R, -, hR⟩ := hH a e
  obtain ⟨_, hF⟩ := MoT.Pf.S19_N5r.n19_5_reading γ hγ
  filter_upwards [hR, MoT.Pf.S17_N17_3.quantum_clock γ hγ (m0 γ) hZ ξZ hex, MoT.JNH.n19_3_blocks γ hγ (m0 γ) hZ ξZ hex a,
    (hF (m0 γ) hZ ξZ hex a e).1, hzi a, ae_path_from hγ hex a, fix_path_from hγ hex a (a + e.sign * u), S19BRB.ae_path hγ hex,
    MoT.Pf.S19_N19_U.isHalf_unique γ hγ (m0 γ) hZ ξZ hex a e] with z hz hclock hblocks harea hzz hp hf hc huniq r hr i
  obtain ⟨hhalf, -, hread⟩ := hz
  obtain ⟨hmt, hproper, -⟩ := hclock
  have htile := (frame hhalf hmt hproper.1 (hblocks e) harea).2
  have hcoord : coord i (g1 .left (beads γ r), g1 .right (beads γ r)) = g1 i (beads γ r) := by
    cases i <;> rfl
  rw [hcoord, huniq r (R z) hr hhalf, hf i]
  have hφ : Continuous fun v => coord i (lengthPair γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) (a + e.sign * v)) -
      coord i (lengthPair γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a) :=
    ((continuous_coord i).comp (hc.1.1.comp (continuous_const.add (continuous_const.mul continuous_id)))).sub continuous_const
  refine g0_eq γ u hu hφ ?_
  filter_upwards [Gf_eq γ a e i (zm a) (H e i) z (R z) htile fun n l q hn => hread n l q hn i, (qmp_side a e).ae hzz, (qmp_side a e).ae hp]
    with v k1 k2 k3 hv
  rw [k1 hv, k2 i, k3 i]

/-- **23.T10**, the half decoder. -/
theorem T10_half_decoder : ∀ (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 2),
    ∃ G : Side → (ℝ → ℝ × ℝ) → Chain (DBead γ 1), (∀ e, Measurable (G e)) ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (h : Ω → PlaneField) (ξ : Ω → Contour), Coupled γ P h ξ →
        let η := fun x => quantumCurve γ (h x) (ξ x)
        let Z := fun x => lengthPair γ (h x) (η x)
        ∀ (a : ℝ) (e : Side), ∀ᵐ x ∂P, ∀ r, IsHalf γ (h x) (η x) a e r →
          beads γ r = G e (fun u => if 0 ≤ u then Z x (a + e.sign * u) - Z x a else 0) := fun γ hγ =>
  Pf.S23_T10.T10_half_decoder γ hγ Sec23.t23_9 (lemma19_2_one γ hγ)

end MoT.JNH
