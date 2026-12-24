import MoT.S19BSB
import MoT.Pf.S19_N7a

/-!
# S19BSC: the reading of a bead by one Borel function, without Theorem 19.3

`core_free` is `Pf.S19_N5.core` without its continuous version of the lengths, which there comes from Item 1.10. For each time `a` a
version of the increments from `a`, jointly measurable in the setting and the time, is enough: it comes from Lemma 18.1 (`Pf.S19_N7c`).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S19BS

open MoT MoT.Sfc MoT.Anc MoT.Pf.S19_N5e MoT.Pf.S19_N5f MoT.Pf.S19_N5g MoT.Pf.S19_N5h

/-- For each time `a` a jointly measurable version of the increments from `a`, with the value `0` at `a`. -/
lemma increment_version {γ : ℝ} (hγ : γ ∈ Ioo 0 2) (hC : Coupled γ (m0 γ) hZ ξZ) (a : ℝ) :
    ∃ zm : Z0 × ℝ → ℝ × ℝ, Measurable zm ∧ ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i,
      coord i (zm (z, t)) - coord i (zm (z, a)) = increment γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) i a t := by
  have := hC.prob
  obtain ⟨G, hGm, hGe⟩ := MoT.Pf.S19_N7.aemeasurable_jointD hγ hC
  -- the increment from `0` to `a`
  obtain ⟨c, hcm, hce⟩ : ∃ c : Z0 → ℝ × ℝ, Measurable c ∧ ∀ᵐ z ∂m0 γ, MoT.Pf.S19_N7.Dx γ hZ ξZ 0 a z = c z := by
    by_cases ha : a = 0
    · refine ⟨fun _ => 0, measurable_const, Eventually.of_forall fun z => ?_⟩
      rw [ha]
      exact Prod.ext (increment_self _ _ _ _ _) (increment_self _ _ _ _ _)
    · have hL := (MoT.SkB.lemma18_1 γ hγ (m0 γ) hZ ξZ hC (fun _ => 0) (fun _ => 0) 1).2.1
      have h1 : AEMeasurable (fun z => MoT.Pf.S19_N7.jointD γ hZ ξZ (z, a)) (m0 γ) :=
        (MoT.Pf.S19_N7.measurable_diffLen.comp_aemeasurable ((hL a .left).prodMk (hL 0 .left))).prodMk
          (MoT.Pf.S19_N7.measurable_diffLen.comp_aemeasurable ((hL a .right).prodMk (hL 0 .right)))
      refine ⟨h1.mk _, h1.measurable_mk, ?_⟩
      filter_upwards [MoT.Pf.S19_N7.ae_jointD_fixed hγ hC ha, h1.ae_eq_mk] with z h2 h3
      rw [← h2, h3]
  refine ⟨fun p => if p.2 = a then 0 else G p - c p.1,
    Measurable.ite (measurable_snd (measurableSet_singleton a)) measurable_const (hGm.sub (hcm.comp measurable_fst)), ?_⟩
  filter_upwards [Measure.ae_ae_of_ae_prod hGe, MoT.Pf.S19_N7.ae_jointD hγ hC, hce,
    (MoT.SkB.lemma18_1 γ hγ (m0 γ) hZ ξZ hC (fun _ => 0) (fun k => if k = 0 then 0 else a) 1).1] with z h1 h2 h3 h4
  have h4' := ((volume_preserving_funUnique (Fin 1) ℝ).symm _).quasiMeasurePreserving.ae h4
  filter_upwards [h1, h2, h4', Measure.ae_ne volume a] with t e1 e2 hG hta i
  have hadd := MoT.Pf.S19_N5a.increment_add hG (s := 0) (t := a) (u := t)
    (Or.inl (Or.inr ⟨0, by simp⟩)) (Or.inl (Or.inr ⟨1, by simp⟩)) (Or.inr ⟨0, rfl⟩) i
  have h5 : G (z, t) = MoT.Pf.S19_N7.Dx γ hZ ξZ 0 t z := e1.symm.trans e2
  simp only [ite_eq_right hta, ite_true, h5, ← h3]
  have hsub : ∀ p q : ℝ × ℝ, coord i (p - q) = coord i p - coord i q := fun p q => by cases i <;> rfl
  have h00 : coord i (0 : ℝ × ℝ) = 0 := by cases i <;> rfl
  rw [hsub, h00, MoT.Pf.S19_N7.coord_D, MoT.Pf.S19_N7.coord_D]
  linarith

/-- **The data of the canonical space, without 1.10.** -/
theorem core_free (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (hC0 : Coupled γ (m0 γ) hZ ξZ) :
    ∃ (zm : ℝ → Z0 × ℝ → ℝ × ℝ) (H : Side → Side → DBead γ 1 × ℝ → ℝ),
      (∀ a : ℝ, ∀ᵐ z ∂m0 γ, ∀ᵐ t : ℝ, ∀ i, coord i (zm a (z, t)) - coord i (zm a (z, a)) =
        increment γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) i a t) ∧ (∀ e i, Measurable (H e i)) ∧
      ∀ (a : ℝ) (e : Side), ∃ R : Z0 → RawChain (Dec hWin 1),
        (∀ᵐ z ∂m0 γ, ∀ n l q, R z n = some (l, q) → ∀ s, Good γ s q) ∧
        ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
          IsHalf γ (hZ z) η a e (R z) ∧
          (∀ n l q V, R z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
            l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
            ∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
              filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R z) n).toReal ∧
                0 < v - (before γ (beadArea γ) (R z) n).toReal ∧
                ENNReal.ofReal (v - (before γ (beadArea γ) (R z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
          ∀ n l q, R z n = some (l, q) → ∀ i, ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
            Dfun γ a e i (zm a) z (R z) n w = H e i (DBead.mk γ q, w) := by
  have hprob := hC0.prob
  obtain ⟨F, hF⟩ := MoT.Pf.S19_N5r.n19_5_reading γ hγ
  choose zm hzm hzi using fun a => increment_version hγ hC0 a
  have hR : ∀ (e : Side) (a : ℝ), ∃ R : Z0 → RawChain (Dec hWin 1), Measurable R ∧
      (∀ᵐ z ∂m0 γ, IsHalf γ (hZ z) (quantumCurve γ (hZ z) (ξZ z)) a e (R z)) ∧
      (m0 γ).map (fun z => beads γ (R z)) = halfLaw γ := by
    intro e a
    obtain ⟨r, hr, hhalf, hlaw⟩ := MoT.SkB.prop19_1 γ hγ (m0 γ) hZ ξZ hC0 a
    have hb : ∀ e', AEMeasurable (fun z => beads γ (r e' z)) (m0 γ) := fun e' =>
      (measurable_beads γ 1).comp_aemeasurable (hr e')
    have hhalfprob : IsProbabilityMeasure (halfLaw γ) := MoT.Pf.S19_N7.isProb_halfLaw γ
    have hmarg : (m0 γ).map (fun z => beads γ (r e z)) = halfLaw γ := by
      cases e
      · have h := congrArg (Measure.map Prod.fst) hlaw
        rw [Measure.map_fst_prod, measure_univ, one_smul,
          AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable ((hb .left).prodMk (hb .right))] at h
        exact h
      · have h := congrArg (Measure.map Prod.snd) hlaw
        rw [Measure.map_snd_prod, measure_univ, one_smul,
          AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable ((hb .left).prodMk (hb .right))] at h
        exact h
    refine ⟨(hr e).mk _, (hr e).measurable_mk, ?_, ?_⟩
    · filter_upwards [hhalf, (hr e).ae_eq_mk] with z h1 h2
      rw [← h2]
      exact h1 e
    · rw [← hmarg]
      refine Measure.map_congr ?_
      filter_upwards [(hr e).ae_eq_mk] with z h2
      rw [← h2]
  choose R hRm hRh hRl using hR
  have hgood : ∀ (e : Side) (a : ℝ), ∀ᵐ z ∂m0 γ, ∀ n l q, R e a z n = some (l, q) → ∀ s, Good γ s q := by
    intro e a
    filter_upwards [(ae_allD (measurableSet_goodD hγ .left) (hRm e a) (hRl e a)).2 (ae_goodD hγ .left),
      (ae_allD (measurableSet_goodD hγ .right) (hRm e a) (hRl e a)).2 (ae_goodD hγ .right)] with z h1 h2 n l q hn s
    cases s
    · exact h1 n l q hn
    · exact h2 n l q hn
  have hall : ∀ (e : Side) (a : ℝ), ∀ᵐ z ∂m0 γ, let η := quantumCurve γ (hZ z) (ξZ z)
      (∀ n l q V, R e a z n = some (l, q) → IsComp (onSphere (win (halfImage η a e))) V →
        l = (outward η a e).firstIn V → IsBlock γ (hZ z) (outward η a e) V q →
        ∀ v ∈ {s : ℝ | 0 < s ∧ pt (η.η (a + e.sign * s)) ∈ V},
          filledIn γ (hZ z) η a e V v = v - (before γ (beadArea γ) (R e a z) n).toReal ∧
            0 < v - (before γ (beadArea γ) (R e a z) n).toReal ∧
            ENNReal.ofReal (v - (before γ (beadArea γ) (R e a z) n).toReal) < beadArea γ (DBead.mk γ q)) ∧
        ∀ i n l q, R e a z n = some (l, q) → ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
          Dfun γ a e i (zm a) z (R e a z) n w = F e i (DBead.mk γ q, w) := by
    intro e a
    obtain ⟨h1, h2⟩ := hF (m0 γ) hZ ξZ hC0 a e
    filter_upwards [hRh e a, MoT.Pf.S17_N17_3.quantum_clock γ hγ (m0 γ) hZ ξZ hC0, MoT.JNH.n19_3_blocks γ hγ (m0 γ) hZ ξZ hC0 a,
      h1, h2, hgood e a, hzi a] with z hhalf hclock hblocks harea hread hg hz
    intro η
    obtain ⟨hmt, hproper, -⟩ := hclock
    have hfr := frame hhalf hmt hproper.1 (hblocks e) harea
    refine ⟨fun n l q V hn hV hl hb v hv => ((hfr.1 n l q V hn hV hl hb).2.1 v hv).2, fun i n l q hn => ?_⟩
    obtain ⟨V, hV1, -⟩ := id hhalf
    obtain ⟨hV, hl, hb⟩ := hV1 n l q hn
    refine key hhalf hfr.1 hread (fun n' l' q' hn' => hg n' l' q' hn' _) ?_ hn hV hl hb
    filter_upwards [hz] with t ht using ht i
  -- one Borel function
  have hH : ∀ e i, ∃ H : DBead γ 1 × ℝ → ℝ, Measurable H ∧ ∀ a, ∀ᵐ z ∂m0 γ, ∀ n l q, R e a z n = some (l, q) →
      ∀ᵐ w : ℝ, 0 < w → ENNReal.ofReal w < beadArea γ (DBead.mk γ q) →
        Dfun γ a e i (zm a) z (R e a z) n w = H (DBead.mk γ q, w) := by
    intro e i
    refine borel_reading hγ (R e) (hRm e) (hRl e) (fun a y => Dfun γ a e i (zm a) y.2.1 (R e a y.2.1) y.1 y.2.2) (fun a => ?_)
      (F e i) fun a => (hall e a).mono fun z hz n l q hn => hz.2 i n l q hn
    refine measurable_from_prod_countable_right fun n => ?_
    have hS : ∀ f : DBead γ 1 → ℝ≥0∞, Measurable f →
        Measurable fun y : Z0 × ℝ => (before γ f (R e a y.1) n).toReal := fun f hf =>
      ENNReal.measurable_toReal.comp ((measurable_before γ hf n).comp ((hRm e a).comp measurable_fst))
    have h1 : Measurable fun y : Z0 × ℝ => zm a (y.1, a + e.sign * ((before γ (beadArea γ) (R e a y.1) n).toReal + y.2)) :=
      (hzm a).comp (measurable_fst.prodMk (measurable_const.add (measurable_const.mul
        ((hS _ (measurable_beadArea hγ)).add measurable_snd))))
    have h2 : Measurable fun y : Z0 × ℝ => zm a (y.1, a) := (hzm a).comp (measurable_fst.prodMk measurable_const)
    exact (((measurable_coord i).comp h1).sub ((measurable_coord i).comp h2)).add (hS _ (measurable_beadBank hγ _))
  choose H hHm hHr using hH
  refine ⟨zm, H, hzi, hHm, fun a e => ⟨R e a, hgood e a, ?_⟩⟩
  filter_upwards [hRh e a, hall e a, hHr e .left a, hHr e .right a] with z h1 h2 h3 h4
  refine ⟨h1, h2.1, fun n l q hn i => ?_⟩
  cases i
  · exact h3 n l q hn
  · exact h4 n l q hn

end MoT.S19BS
