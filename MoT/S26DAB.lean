import IGBlueprint.Lib.N11_4SriLan
import MoT.S26DAA
import MoT.S26DAJ
import MoT.S15A21A
import MoT.S25BRAA

/-!
# 26.D, part B: one Borel family of charts of the components of the critical chord

`exists_charts`: countably many Borel maps give, for almost every critical chord, closed charts of all its components with the root at `∞` (25.Fl2,
`S25BRA.n25_Fl2_kernel`: the code of the component of a seed is a Borel function of the chord). `Good0`: in all these charts the field of the
bead has an area of the median chart. `meas_good0`: this is a Borel event of field and chord.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S26DA

open MoT.Sec25Comp

variable {γ : ℝ}

/-- `χ` is a closed chart of the component `V` of the chord `c`, with the root at `∞`. -/
structure RootChart (c : Curve) (V : Region) (χ : SphereMap) : Prop where
  ext : Extended χ half V
  inj : InjOn χ (closure half)
  root : ∃ t, c.born V t ∧ c.run t = χ pole

/-- Charts of the components of the chords in the set `W`: Borel in the chord. -/
structure Charts (K : ℝ) (χ : ℕ → Curve → SphereMap) (W : Set Curve) : Prop where
  meas : MeasurableSet W
  chart : ∀ i p, Measurable fun c => χ i c p
  full : ∀ᵐ c ∂critical K, c ∈ W
  all : ∀ c ∈ W, ∀ V ∈ c.faces, ∃ i, RootChart c V (χ i c)
  comp : ∀ c ∈ W, ∀ i, ∃ V ∈ c.faces, RootChart c V (χ i c)

theorem graph_law {K : ℝ} (hK : narrow K) :
    Measurable (graphPath K (criticalPair K)) ∧
      ((criticalPair K).field K).map (graphPath K (criticalPair K)) = critical K := by
  have h0 : 0 < K := by linarith [hK.1]
  have ho : (criticalPair K).ordered := Lib.N3_2.ordered_adj _ _
  exact ⟨(Lib.N15_6.fieldGraph_graphPath h0 ho).1, S15A21.chordal_eq h0 ho⟩

/-- A property of almost every value of a map holds almost everywhere for its law, measurable or not (disintegration). -/
theorem ae_law {Ω X : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] [MeasurableSpace X] [StandardBorelSpace X]
    {P : Measure Ω} [IsFiniteMeasure P] {G : Ω → X} (hG : Measurable G) {p : X → Prop} (h : ∀ᵐ x ∂P, p (G x)) : ∀ᵐ y ∂P.map G, p y := by
  have hS : ∃ S, MeasurableSet S ∧ (∀ x ∈ S, p (G x)) ∧ ∀ᵐ x ∂P, x ∈ S := by
    obtain ⟨T, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
    exact ⟨Tᶜ, h2.compl, fun x hx => by_contra fun hn => hx (h1 hn), measure_eq_zero_iff_ae_notMem.1 h3⟩
  obtain ⟨S, hS, hp, hSP⟩ := hS
  have hm : MeasurableSet {q : X × Ω | G q.2 = q.1 ∧ q.2 ∈ S} :=
    (measurableSet_eq_fun (hG.comp measurable_snd) measurable_fst).inter (measurable_snd hS)
  have h1 : ∀ᵐ q ∂(P.map G) ⊗ₘ condDistrib id G P, G q.2 = q.1 ∧ q.2 ∈ S := by
    rw [compProd_map_condDistrib hG.aemeasurable aemeasurable_id]
    refine (ae_map_iff (hG.prodMk measurable_id).aemeasurable hm).2 ?_
    filter_upwards [hSP] with x hx using ⟨rfl, hx⟩
  filter_upwards [Measure.ae_ae_of_ae_compProd h1] with y hy
  obtain ⟨x, hx, hxS⟩ := hy.exists
  have hx' : G x = y := hx
  exact hx' ▸ hp x hxS

theorem exists_charts {K : ℝ} (hK : narrow K) : ∃ χ W, Charts K χ W := by
  obtain ⟨z, hz⟩ := Lib.N51_3Fin.exists_inHalf
  have hR := (MoT.S25BRA.n25_Fl2_kernel K hK z hz).1
  have hzH : ∀ i, z i ∈ H := fun i => hz.1.1 (mem_range_self i)
  choose hm f hf hfe using fun i => hR (z i) (hzH i)
  obtain ⟨hG, hlaw⟩ := graph_law hK
  let χ : ℕ → Curve → SphereMap := fun i c => (f i c).2.2.2.2
  let Q : Curve → Prop := fun c => (∀ V ∈ c.faces, ∃ i, RootChart c V (χ i c)) ∧ ∀ i, ∃ V ∈ c.faces, RootChart c V (χ i c)
  have hprob : IsProbabilityMeasure ((criticalPair K).field K) := Lib.N15_8Fin.isProb_field _ _
  have hQ : ∀ᵐ c ∂critical K, Q c := by
    rw [← hlaw]
    refine ae_law hG ?_
    filter_upwards [ae_isBeadComp K hK z hz, ae_all_iff.2 hfe] with g h1 h2
    have key : ∀ i, RootChart (graphPath K (criticalPair K) g) (fusedAt K (criticalPair K) g (z i)).cell (χ i (graphPath K (criticalPair K) g)) := by
      intro i
      have e : χ i (graphPath K (criticalPair K) g) =
          fun p => if p ∈ closure half then (fusedAt K (criticalPair K) g (z i)).chart p else pole := by
        show (f i _).2.2.2.2 = _
        rw [h2 i]; rfl
      have e' : EqOn (χ i (graphPath K (criticalPair K) g)) (fusedAt K (criticalPair K) g (z i)).chart (closure half) := fun p hp => by
        rw [e]; exact ite_eq_left hp
      obtain ⟨t, ht, hpast⟩ := (h1.2 i).born
      refine ⟨Lib.N11_4Sri.ext_congr (h1.2 i).chart e', (h1.2 i).inj.congr e'.symm, t, ht, ?_⟩
      rw [e' Lib.N1_1.pole_mem_closure_half, (h1.2 i).root, ← hpast, Lib.N1_1J.part_finish]
    refine ⟨fun V hV => ?_, fun i => ⟨_, (h1.2 i).face, key i⟩⟩
    rw [h1.1] at hV
    obtain ⟨i, rfl⟩ := hV
    exact ⟨i, key i⟩
  obtain ⟨T, h1, h2, h3⟩ := exists_measurable_superset_of_null (ae_iff.1 hQ)
  have hT : ∀ c ∈ Tᶜ, Q c := fun c hc => by_contra fun hn => hc (h1 hn)
  exact ⟨χ, Tᶜ, h2.compl, fun i p => (measurable_pi_apply p).comp (hf i).snd.snd.snd.snd, measure_eq_zero_iff_ae_notMem.1 h3,
    fun c hc => (hT c hc).1, fun c hc => (hT c hc).2⟩

theorem chart_conf {f : SphereMap} {V : Region} (hf : Extended f half V) (hV : pole ∉ V) {U : Window} (hU : ∀ w, pt w ∈ V → w ∈ points U) :
    Conf (localCoord f) hWin U := by
  have h1 := Lib.N13_1Fin.cc_conformal hV (⟨hf, rfl, rfl⟩ : ChordChart f V (f (pt 0)) (f pole))
  exact ⟨h1.1, h1.2.injOn, fun z hz => hU _ (h1.2.mapsTo hz)⟩

theorem RootChart.conf {c : Curve} {V : Region} {χ : SphereMap} (H : RootChart c V χ) (hV : V ∈ c.faces) :
    Conf (localCoord χ) hWin hWin := by
  have hs : V ⊆ half := by obtain ⟨z, -, rfl⟩ := hV; exact (connectedComponentIn_subset _ _).trans sdiff_subset
  exact chart_conf H.ext (pole_notMem_of_face hV) fun w hw => by
    obtain ⟨z, hz, e⟩ := hs hw
    exact (OnePoint.coe_injective e : z = w) ▸ hz

/-- The chart `i` in the half-plane, corrected outside `W`. -/
def planeChart (χ : ℕ → Curve → SphereMap) (W : Set Curve) (i : ℕ) (c : Curve) : ℂ → ℂ := if c ∈ W then localCoord (χ i c) else id

variable {K : ℝ} {χ : ℕ → Curve → SphereMap} {W : Set Curve}

theorem Charts.conf (H : Charts K χ W) (i : ℕ) (c : Curve) : Conf (planeChart χ W i c) hWin hWin := by
  unfold planeChart
  split_ifs with hc
  · obtain ⟨V, hV, h⟩ := H.comp c hc i
    exact h.conf hV
  · exact ⟨differentiableOn_id, injOn_id _, mapsTo_id _⟩

theorem Charts.measurable (H : Charts K χ W) (i : ℕ) (z : ℂ) : Measurable fun c => planeChart χ W i c z := by
  have e : (fun c => planeChart χ W i c z) = fun c => if c ∈ W then value (χ i c (pt z)) else z := by
    funext c; unfold planeChart; split_ifs <;> rfl
  rw [e]
  exact Measurable.ite H.meas (Lib.N34_4.OfChordMeas.measurable_value.comp (H.chart i _)) measurable_const

/-- Field and chord (the chord drawn in the outward chart, as in `Sk25.chorded`) such that in the charts of all components the area is an area of the
median chart. -/
def Good0 (γ : ℝ) (χ : ℕ → Curve → SphereMap) (W : Set Curve) : Set (Dec hWin 1) :=
  {p | (p.2 0).map exchange ∈ W ∧ ∀ i, chg γ hWin (planeChart χ W i ((p.2 0).map exchange)) (chg γ hWin turn p.1) ∈ Fine γ}

theorem meas_good0 (γ : ℝ) (H : Charts K χ W) : MeasurableSet (Good0 γ χ W) := by
  have hE : Measurable fun p : Dec hWin 1 => (p.2 0).map exchange :=
    Lib.N17_1Fin.measurable_ex.comp ((measurable_pi_apply 0).comp measurable_snd)
  have e : Good0 γ χ W = {p | (p.2 0).map exchange ∈ W} ∩
      ⋂ i, {p | chg γ hWin (planeChart χ W i ((p.2 0).map exchange)) (chg γ hWin turn p.1) ∈ Fine γ} := by
    ext p; simp [Good0]
  rw [e]
  refine (hE H.meas).inter (MeasurableSet.iInter fun i => ?_)
  have h1 := S05M6.measurable_chg_family γ (U := hWin) (V := hWin) (F := planeChart χ W i) (H.conf i) fun z _ => H.measurable i z
  exact (h1.comp (((measurable_chg γ conf_turn).comp measurable_fst).prodMk hE)) (meas_fine γ)

end MoT.S26DA
