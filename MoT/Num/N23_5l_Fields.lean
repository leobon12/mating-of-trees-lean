import MoT.Num.N23_5l_Plane

/-! # Lemma 23.5, local form: which fields it covers

The class of the second sentence contains the free field of the plane on every open set (`loc_plane`), the fields of the thick wedges
(`loc_wedge`), and the fields of the cones away from their point (`loc_cone`). Independence may be replaced by a joint law which is
absolutely continuous to a product (`localAt_ac`). An open set which the chord does not meet is allowed; then both measures are zero (`miss`). `PlaneAt` is the form for a field on the whole
plane which has the local form on `V` only; it follows (`planeAt_of`). -/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal Real Classical
open IGBlueprint MoT.Anc

namespace MoT.N23.Local

/-- The class of `LocalAt` contains the free field of the plane, on every open part of the plane. -/
theorem loc_plane (V : Window) : LocGFF V (planeGFF.map (restrictField V)) :=
  S03S2.loc_rest le_top (S03S2.loc_pinned .plane S03F1.circ_pin.1)

/-- It contains the field of a thick wedge. -/
theorem loc_wedge {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : γ ^ 2 / 2 ≤ W) : LocGFF hWin (thickField γ W) :=
  ((Sk03.text_fields hγ).2.2.2.2.2.1 W hW).1

/-- It contains the field of a cone in every chart which misses the point of the cone. -/
theorem loc_cone {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {W : ℝ} (hW : 0 < W) {V : Window} {ψ : ℂ → ℂ} (hψ : Conf ψ V (offMarks ![0])) :
    LocGFF V (((coneField γ W).map (restrictField (offMarks ![0]))).map (chg γ V ψ)) :=
  (S03S2.closed γ).2.1 ψ hψ ((Sk03.text_fields hγ).2.2.2.2.2.2.2 W hW).1.1

/-- The local form for a joint law of field and curve which is absolutely continuous to a product, in place of independence. -/
theorem localAt_ac {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ≥0} (H : LocalAt γ c) {V : Window} (hV : V ≤ hWin)
    (μ : Measure (Fld V)) [IsProbabilityMeasure μ] (hμ : LocGFF V μ) (L : Measure (Fld V × Curve)) (hac : L ≪ μ.prod (adjLaw (γ ^ 2) 0 0)) :
    ∀ᵐ y ∂L, ∃ m : Measure ℝ, IsContentMeasure (dim γ) y.2 m ∧
      ∀ (W : Window) (φ : ℂ → ℝ), W ≤ V → ContinuousOn φ (points W) →
        Prop235 γ c (restrictField W y.1 + regular W φ) y.2 m := by
  have : IsProbabilityMeasure (adjLaw (γ ^ 2) 0 0) := ChordChaos.prob_chord hγ
  have e1 : (μ.prod (adjLaw (γ ^ 2) 0 0)).map Prod.fst = μ := Measure.map_fst_prod.trans (by simp)
  have e2 : (μ.prod (adjLaw (γ ^ 2) 0 0)).map Prod.snd = adjLaw (γ ^ 2) 0 0 := Measure.map_snd_prod.trans (by simp)
  exact hac.ae_le (H _ (μ.prod (adjLaw (γ ^ 2) 0 0)) V Prod.fst Prod.snd hV measurable_fst.aemeasurable (e1.symm ▸ hμ)
    ⟨measurable_snd.aemeasurable, e2⟩ (indepFun_prod measurable_id measurable_id))

/-- `V` may miss the chord: then both measures are zero. -/
theorem miss {γ : ℝ} {c : ℝ≥0} {V : Window} {k : Fld V} {A : Curve} {m : Measure ℝ} (h : Prop235 γ c k A m) (hV : timesIn A V = ∅) :
    ∃ ν : Measure ℝ, IsLengthIn γ k A ν ∧ ν = 0 := by
  obtain ⟨-, ν, -, h2, -⟩ := h
  exact ⟨ν, h2, Measure.measure_univ_eq_zero.1 (by simpa [hV] using h2.supp)⟩

/-- If the chaos on the smaller window converges, so do the approximations of the field on the larger one. -/
theorem chaos_up {γ : ℝ} {U V : Window} (hVU : V ≤ U) {h : Fld U} {ρ M : Measure ℂ}
    (H : QuantumZipper.IsVagueLimitOn (points V) (chaosOn γ (restrictField V h) ρ) M) :
    QuantumZipper.IsVagueLimitOn (points V) (chaosOn γ h ρ) M := by
  refine S03A2.Vg.congr H fun K hK hKV => ?_
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((S03A2.areaS_fits (γ / 2) V).2 K hK hKV)
  filter_upwards [(tendsto_natCast_atTop_atTop.comp S03A2.two_pow_atTop).eventually_ge_atTop s₀] with j hj
  rw [ChartAux.den_eq γ h ρ hK.measurableSet j, ChartAux.den_eq γ _ ρ hK.measurableSet j]
  refine withDensity_congr_ae ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun t ht => ?_))
  exact congrArg ENNReal.ofReal ((S03A2.areaS (γ / 2)).den_window hVU h fun s hs => hs₀ s (hj.trans hs) t ht)

/-- The local form for a field `h` on the whole plane which on `V` is the free field plus a continuous function. The three may depend on the
sample point in any way. -/
def PlaneAt (γ : ℝ) (c : ℝ≥0) : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (g : Ω → PlaneField) (A : Ω → Curve),
    HasLawOn P g planeGFF → HasLawOn P A (adjLaw (γ ^ 2) 0 0) → IndepFun g A P →
    ∀ᵐ x ∂P, ∃ m : Measure ℝ, IsContentMeasure (dim γ) (A x) m ∧
      ∀ (V : Window) (h : PlaneField) (φ : ℂ → ℝ), V ≤ hWin → ContinuousOn φ (points V) →
        restrictField V h = restrictField V (g x) + regular V φ →
        ∃ (M : Measure ℂ) (ν : Measure ℝ),
          QuantumZipper.IsVagueLimitOn (points V) (chaosSeq γ h (m.map (point (A x)))) M ∧
          (ν (timesIn (A x) V)ᶜ = 0 ∧ (∀ i, ν (Sfc.seen (A x) i)ᶜ = 0) ∧
            ∀ i F J u, Sfc.ShoreChart (A x) i F J u → u '' J ⊆ timesIn (A x) V →
              ν.restrict (u '' J) = ((qLenOn γ J (chg γ hWin (localCoord F) h)).restrict J).map u) ∧
          M = (c : ℝ≥0∞) • ν.map (point (A x))

/-- The form for fields on the plane follows from the first sentence too, with the same constant. -/
theorem planeAt_of {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {c : ℝ≥0} (h5 : StepAt γ c)
    {m : Curve → Measure ℝ} (hm : IsChordContent γ m) : PlaneAt γ c := by
  intro Ω _ P _ g A hg hA hi
  have h1 : AEMeasurable (fun x => restrictField hWin (g x)) P :=
    (Lib.N2_3R.measurable_restrictField le_top).comp_aemeasurable hg.1
  have h2 : P.map (fun x => restrictField hWin (g x)) = planeGFF.map (restrictField hWin) := by
    rw [← hg.2, AEMeasurable.map_map_of_aemeasurable (Lib.N2_3R.measurable_restrictField le_top).aemeasurable hg.1]; rfl
  filter_upwards [localAt_of hγ h5 hm Ω P hWin _ A le_rfl h1 (h2 ▸ loc_plane hWin) hA
    (hi.comp (Lib.N2_3R.measurable_restrictField le_top) measurable_id), ae_of_ae_map hA.1 (hA.2.symm ▸ Piece.ae_openChord γ hγ)]
    with x ⟨m', hc, H⟩ ho
  refine ⟨m', hc, fun V h φ hV hφ e => ?_⟩
  obtain ⟨M, ν, a1, a2, a3⟩ := H V φ hV hφ
  rw [S03S2.rest_rest hV le_top, ← e] at a1 a2
  refine ⟨M, ν, ?_, ⟨a2.supp, a2.seen, fun i F J u hF hJ => ?_⟩, a3⟩
  · rw [chaosSeq_eq]
    refine chaos_up hV ?_
    rwa [S03S2.rest_rest hV le_top]
  · obtain ⟨b1, b2⟩ := a2.chart i F J u hF hJ
    have hfl := (chartWin_flat ho hF hJ).1
    have e1 : chg γ (chartWin F V) (localCoord F) (restrictField V h) =
        restrictField (chartWin F V) (chg γ hWin (localCoord F) h) := by
      rw [S03S2.rest_chg γ (Piece.shore_conf ho hF) (chartWin_le F V), ← S03S2.chg_rest γ (chartWin_conf ho hF V) le_top]
    have b3 := Piece.edge_up (chartWin_le F V) hfl (e1 ▸ b1)
    rw [b2, e1, ← edge_unique (Piece.flat_hWin hF.isOpen) b3, edgeLen_half]

end MoT.N23.Local
