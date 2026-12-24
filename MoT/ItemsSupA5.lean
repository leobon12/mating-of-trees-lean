import MoT.ItemsSupA3
import MoT.ItemsA
import MoT.S25FL3A

/-!
# Supplement to items 1.2 to 1.5: all clauses for every embedding

The closing list states some clauses of Theorems 1.2 to 1.5 for the normal embedding only. Here the wedge or the cone may be given in any
embedding, on any probability space.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Items

/-- What holds for almost every wedge in the normal embedding with its independent curves holds, for a wedge in any embedding, for some list which
presents the same ordered chain of decorated beads; and the beads have different labels, and their areas and lengths are regular. -/
private theorem to_any {γ : ℝ} (hγ : γ ∈ Ioo 0 2) {n : ℕ} (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → RawChain HField} {c : Ω → ℕ → Fin n → Curve}
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (∑ i, w i)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w)))
    {p : (Fin n → Curve) → Prop} (hp : ∀ᵐ c ∂fanLaw γ w, p c) {Q : RawChain (Dec hWin n) → Prop}
    (hQ : ∀ᵐ r ∂rawDecorated γ (∑ i, w i) (fanLaw γ w), Q r) :
    ∀ᵐ ω ∂P, Sk13.RegChain γ (forget (attach (X ω, c ω))) ∧ (∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → p e) ∧
      ∃ r', Q r' ∧ beads γ r' = beads γ (attach (X ω, c ω)) := by
  have hW : 0 < ∑ i, w i := Finset.sum_pos (fun i _ => hw i) ⟨0, Finset.mem_univ _⟩
  have hXm : AEMeasurable X P := measurable_fst.comp_aemeasurable hc.1
  have : IsProbabilityMeasure (P.map X) := (Measure.isProbabilityMeasure_map_iff hXm).2 inferInstance
  have := (MoT.GEN.fanLaw_spec hγ w hw).2.1
  have hr : ∀ᵐ r ∂rawWedge γ (∑ i, w i), Sk13.RegChain γ r := S13V.rep_reg hγ hW (Sk15.represents_wedge hγ hW)
  have e : (P.map X).map (plainBeads γ) = (rawWedge γ (∑ i, w i)).map (plainBeads γ) := by
    rw [AEMeasurable.map_map_of_aemeasurable (measurable_plainBeads γ).aemeasurable hXm]; exact hX.2
  have h0 := MoT.S13R1.same_law hγ e hr
  have h1 := S13R1.ae_forget (μ := fanLaw γ w) h0.1.1
  have h2 := S13S1.ae_beads hγ hw (ρ := P.map X) hp
  have h3 := (h0.2 w hw).2 Q hQ
  have hat : P.map (fun ω => attach (X ω, c ω)) = Anc.decorate (P.map X) (fanLaw γ w) := by
    have := AEMeasurable.map_map_of_aemeasurable (S15O1.measurable_attach (U := hWin) (n := n)).aemeasurable hc.1
    rw [hc.2] at this
    unfold Anc.decorate; rw [asProb_eq]; exact this.symm
  have hatm : AEMeasurable (fun ω => attach (X ω, c ω)) P := S15O1.measurable_attach.comp_aemeasurable hc.1
  rw [← hat] at h1 h2 h3
  filter_upwards [ae_of_ae_map hatm h1, ae_of_ae_map hatm h2, ae_of_ae_map hatm h3] with ω a b d using ⟨a, b, d⟩

/-- **Theorem 1.2 for every embedding** (pages 17 and 18): cut a quantum wedge of weight `W = W₁ + W₂` along an
independent `SLE_κ(W₁ - 2; W₂ - 2)`. "Then the quantum surfaces `W₁` and `W₂` are independent. Moreover, each `W_i` has the law of a quantum wedge
with weight `W_i`."

*In Lean:* as in `item_1_2`: `X` is any random list of fields whose ordered chain of surfaces is a wedge of weight `W₁ + W₂`, in whatever charts,
on any probability space, and the curves `c` are independent of it.
1. The two sides are independent wedges of the weights `W₁`, `W₂`.
2. Almost surely: lists `d` of the pieces of both sides exist; and for all such lists, in every bead every component of the complement of the
   curve is a piece of exactly one side, listed once.

*What is new:* that the lists exist was said for the normal embedding only. Without it the word `sector` could stand for the empty chain. -/
theorem item_1_2_any (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))))) :
    HasLawOn P (fun ω => (sector γ 0 (attach (X ω, c ω)), sector γ 1 (attach (X ω, c ω)))) ((wedge γ W₁).prod (wedge γ W₂)) ∧
    ∀ᵐ ω ∂P, (∃ d : Side → CutData, ∀ s, (d s).Of γ half (walls (sideOf s)) (attach (X ω, c ω))) ∧
      ∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) (attach (X ω, c ω))) →
        ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ (e 0).trace) U →
          ∃! q : Side × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  have h := (item_1_2 γ W₁ W₂ hγ h₁ h₂).1 P X c hX hc
  have k := (MoT.Sk15.join_15_text_kernel γ W₁ W₂ hγ h₁ h₂ P X c hX (by rw [asProb_adjLaw hγ h₁ h₂]; exact hc)).2
  exact ⟨h.1, by filter_upwards [h.2, k] with ω a b using ⟨b.1, a⟩⟩

/-- **Remark 1.3 for every embedding** (page 18): the "linearity of wedge weights under gluing" "can be extended to
multiple wedges".

*In Lean:* as in `item_1_3`, for a wedge in any embedding on any probability space, with independent fans of flow lines in its beads.
1. The `n + 1` sectors are independent wedges of the weights `w₀, …, w_n`.
2. Almost surely: lists of the pieces of all sectors exist; and for all such lists, in every bead each component of the complement of all `n`
   curves together is a piece of exactly one sector, listed once.

*What is new:* clause 2 was said for the normal embedding only. -/
theorem item_1_3_any (γ : ℝ) (hγ : γ ∈ Ioo 0 2) (n : ℕ) (w : Fin (n + 1) → ℝ) (hw : ∀ i, 0 < w i) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin n → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (∑ i, w i)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => fanLaw γ w))) :
    HasLawOn P (fun ω i => sector γ i (attach (X ω, c ω))) (Measure.pi fun i => wedge γ (w i)) ∧
    ∀ᵐ ω ∂P, (∃ d : Fin (n + 1) → CutData, ∀ i, (d i).Of γ half (walls i) (attach (X ω, c ω))) ∧
      ∀ d : Fin (n + 1) → CutData, (∀ i, (d i).Of γ half (walls i) (attach (X ω, c ω))) →
        ∀ i l h e, attach (X ω, c ω) i = some (l, h, e) → ∀ U, IsComp (half \ ⋃ j, (e j).trace) U →
          ∃! q : Fin (n + 1) × ℕ, ((d q.1).out q.2).isSome ∧ (d q.1).idx q.2 = i ∧ ((d q.1).piece q.2).U = U := by
  refine ⟨(item_1_3 γ hγ n w hw).1 P X c hX hc, ?_⟩
  filter_upwards [to_any hγ w hw hX hc (Full.ae_fan hγ w hw) ((item_1_3 γ hγ n w hw).2.mono fun _ h => h.1)] with ω ⟨_, hf, r', ⟨d', hd'⟩, e⟩
  obtain ⟨K⟩ := S13R1.exists_lk e
  exact ⟨⟨fun i => S13R1.moveCut K i (d' i), fun i => S13R1.moveCut_of K (hd' i)⟩,
    fun d hd i l h e hi U hU => Full.lists_all hd hi (hf i l h e hi) hU⟩

/-- **Theorem 1.4 for every embedding** (page 19): "In the construction of Theorem 1.2, both `W` and the interface `η` are uniquely
determined by the `W_i` and may be obtained by a conformal welding of the right side of `W₁` with the left side of `W₂`, where each is
parameterized by `γ`-LQG boundary length."

*In Lean:* as in `item_1_4`, whose clauses 1, 3 and 4 are stated there for the normal embedding. Here `X` is any random list of fields whose
ordered chain of surfaces is a wedge of weight `W₁ + W₂`, in whatever charts, on any probability space; the curves `c` are independent of it, and
`r = attach (X, c)`. (Clause 2, one Borel map which gives back the wedge with its curve, is said for every embedding in `item_1_4` itself.) Almost
surely
0. lists `d` of the pieces of the two sides exist, and for every such `d`:
1. the welding is by length: two points of the two inner banks lie at the same place of the curve exactly when they have the same, finite,
   quantum length from the opening point;
3. there is a common length clock `ℓ i` of the curve in each bead `i`; the given beads with the curve in this clock and the charts of the
   pieces are a realization of the length quotient; and every other realization is the given one, up to a bijection `e` of the target disks with
   the beads which respects the intervals of length, and one dilation in each disk;
4. in each bead the quantum area exists as a limit and gives the curve no mass; the field is in `H^{-1/8}_loc`, and there it is the only
   extension of its restriction to the complement of the curve. -/
theorem item_1_4_any (γ W₁ W₂ : ℝ) (hγ : γ ∈ Ioo 0 2) (h₁ : 0 < W₁) (h₂ : 0 < W₂) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Ω → RawChain HField) (c : Ω → ℕ → Fin 1 → Curve)
    (hX : HasLawOn P (fun ω => plainBeads γ (X ω)) (wedge γ (W₁ + W₂)))
    (hc : HasLawOn P (fun ω => (X ω, c ω)) ((P.map X).prod (Measure.infinitePi fun _ : ℕ => oneCurve (adjLaw (γ ^ 2) (W₁ - 2) (W₂ - 2))))) :
    ∀ᵐ ω ∂P, let r := attach (X ω, c ω)
      (∃ d : Side → CutData, ∀ s, (d s).Of γ half (walls (sideOf s)) r) ∧
      (∀ d : Side → CutData, (∀ s, (d s).Of γ half (walls (sideOf s)) r) → Matched γ (d .left) .right (d .right) .left ∧
        ∃ (ℓ : ℕ → ℝ → ℝ≥0∞) (p₀ : ℕ → ℝ≥0∞ → Sph), Anc.InterfaceClock γ r d ℓ ∧
          (∀ i l h c, r i = some (l, h, c) → ∀ u ∈ unitInterval, p₀ i (ℓ i u) = (c 0).run u) ∧
          Anc.LenRealization γ (fun s => (d s).out) {i | (r i).isSome} (fun i => ℓ i 0) (fun i => ℓ i 1) (fun s => (d s).idx) p₀
            (fun s m => ((d s).piece m).F) ∧
          ∀ I a b t p G, Anc.LenRealization γ (fun s => (d s).out) I a b t p G →
            ∃ e : ℕ → ℕ, BijOn e I {i | (r i).isSome} ∧ (∀ s m, ((d s).out m).isSome → e (t s m) = (d s).idx m) ∧
              ∀ i ∈ I, a i = ℓ (e i) 0 ∧ b i = ℓ (e i) 1 ∧ ∃ x : ℝ, 0 < x ∧
                (∀ l h c, r (e i) = some (l, h, c) → ∀ u ∈ unitInterval, p i (ℓ (e i) u) = dilation x ((c 0).run u)) ∧
                ∀ s m, ((d s).out m).isSome → t s m = i → EqOn (G s m) (dilation x ∘ ((d s).piece m).F) half) ∧
      ∀ i l h c, r i = some (l, h, c) →
        QuantumZipper.IsVagueLimitOn (points hWin) (areaSeq γ h) (qArea γ h) ∧ qArea γ h (c 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) h ∧
        ∀ h' : HField, NegSobolev (1 / 8) h' →
          restrictField (win (H \ (c 0).finiteTrace)) h' = restrictField (win (H \ (c 0).finiteTrace)) h → h' = h := by
  have hv : ∀ i, 0 < (![W₁, W₂] : Fin 2 → ℝ) i := by intro i; fin_cases i <;> assumption
  have hs : ∑ i, (![W₁, W₂] : Fin 2 → ℝ) i = W₁ + W₂ := by simp
  have hfan := MoT.GEN.fanLaw_one hγ h₁ h₂
  have N := item_1_4 γ W₁ W₂ hγ h₁ h₂
  have hQ : ∀ᵐ r ∂rawDecorated γ (∑ i, (![W₁, W₂] : Fin 2 → ℝ) i) (fanLaw γ ![W₁, W₂]),
      (∀ d, Anc.IsCut γ r d → Sup.Welds γ r d) ∧ ∀ i l h c, r i = some (l, h, c) → Sup.FieldOk γ h (c 0) := by
    rw [hs, hfan]
    exact N.2.2.1.and N.2.2.2
  have k := (MoT.Sk15.join_15_text_kernel γ W₁ W₂ hγ h₁ h₂ P X c hX (by rw [asProb_adjLaw hγ h₁ h₂]; exact hc)).2
  rw [← hs] at hX
  rw [← hfan] at hc
  filter_upwards [to_any hγ _ hv hX hc (ae_of_all _ fun _ => trivial) hQ, k] with ω ⟨hr, _, r', ⟨q1, q2⟩, e⟩ k
  obtain ⟨K⟩ := S13R1.exists_lk e.symm
  exact ⟨k.1, fun d hd => ⟨(k.2 d hd).1.seam, Sup.weld_back K hd (q1 _ (S13R1.isCut_move K hd))⟩, Sup.field_back K hr q2⟩

/-- **Theorem 1.5 for every embedding** (page 19): "the quantum surface `W` described by `(ℂ ∖ η, h, 0, ∞)` is a quantum
wedge of weight `W`. Moreover, the pair consisting of `C` and `η` is a.s. determined by `W` and can be obtained by conformally welding the left
boundary of `W` with its right boundary according to `γ`-LQG boundary length."

*In Lean:* as in `item_1_5`, whose clauses 2 to 5 are stated there for the normal embedding. Here `h` is any random field on `ℂ` whose surface is
the cone of weight `W`, on any probability space, and the curve `c` is independent of it. (Clause 1, the law and "determined", is said for every
embedding in `item_1_5` itself.) Almost surely
2. a list `d` of the pieces of the plane cut along the curve exists, and for every such `d`:
3. the two banks of the cut are welded by length;
4. there is a clock `ℓ` of the curve, from `[0,1]` onto `[0,∞]`, which reads the quantum length on either bank; the given pieces with the curve in
   this clock are a realization of the welding; every other one is the given one up to `z ↦ a z`;
5. the quantum area exists and gives the curve no mass; the field is in `H^{-1/8}_loc` and is there the only extension of its restriction to
   the complement of the curve. -/
theorem item_1_5_any (γ W : ℝ) (hγ : γ ∈ Ioo 0 2) (hW : 0 < W) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (h : Ω → PlaneField) (c : Ω → Fin 1 → Curve)
    (hh : HasLawOn P (fun ω => DSphere.mk γ (h ω, (Fin.elim0 : Fin 0 → Curve))) (cone γ W))
    (hc : HasLawOn P (fun ω => (h ω, c ω)) ((P.map h).prod (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)))) :
    ∀ᵐ ω ∂P, (∃ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single (h ω, c ω))) ∧
      (∀ d : CutData, d.Of γ planeRegion slitWalls (RawChain.single (h ω, c ω)) → Matched γ d .left d .right ∧
        ∃ (ℓ : ℝ → ℝ≥0∞) (p₀ : ℝ≥0∞ → Sph), StrictMonoOn ℓ unitInterval ∧ ContinuousOn ℓ unitInterval ∧ ℓ 0 = 0 ∧ ℓ 1 = ⊤ ∧
          (∀ s m x, (d.out m).isSome → 0 < x → ℓ ((d.piece m).u s x) = bankPos γ d.out s m x) ∧
          (∀ u ∈ unitInterval, p₀ (ℓ u) = (c ω 0).run u) ∧ Anc.ConeRealization γ d.out p₀ (fun m => (d.piece m).F) ∧
          ∀ p G, Anc.ConeRealization γ d.out p G →
            ∃ a : ℂ, a ≠ 0 ∧ (∀ u ∈ unitInterval, p (ℓ u) = atInfinity (mulChart a) ((c ω 0).run u)) ∧
              ∀ m, (d.out m).isSome → EqOn (G m) (atInfinity (mulChart a) ∘ (d.piece m).F) half) ∧
      QuantumZipper.IsVagueLimitOn (points deletedPlane) (areaSeq γ (restrictField deletedPlane (h ω))) (planeArea γ (h ω)) ∧
      planeArea γ (h ω) (c ω 0).finiteTrace = 0 ∧ NegSobolev (1 / 8) (h ω) ∧
      ∀ h' : PlaneField, NegSobolev (1 / 8) h' →
        restrictField (win ((c ω 0).finiteTrace)ᶜ) h' = restrictField (win ((c ω 0).finiteTrace)ᶜ) (h ω) → h' = h ω := by
  obtain ⟨-, n2, n3, n4, n5⟩ := item_1_5 γ W hγ hW
  have hA : ∀ᵐ q ∂coneSlit γ W, Sk03.AreaGood γ (restrictField deletedPlane q.1) := by
    have := isProbabilityMeasure_wpTrace hγ hW
    have : SFinite (oneCurve (wpTrace (γ ^ 2) (W - 2) 0)) := by unfold oneCurve; infer_instance
    exact Measure.quasiMeasurePreserving_fst.ae (S25FL3.good_cone hγ W)
  have hG : ∀ᵐ q ∂coneSlit γ W, q ∈ {q | Sup.ConeOk γ q} := by
    filter_upwards [n2, n3, n4, n5, hA] with q a2 a3 a4 a5 a6
    exact ⟨a2, fun d hd => ⟨a3 d hd, a4 d hd⟩, a6, a5.2.1, a5.2.2.1, a5.2.2.2⟩
  obtain ⟨κ, h0, k1, k2⟩ := MoT.S16RA.any_embedding hγ hW hh hc
  filter_upwards [Sk16.transfer k1 k2 hG fun q hq a ha => Sup.good_move hγ hq ha] with ω G
  exact ⟨G.list, G.weld, G.area.lim, G.null, G.sob, G.only⟩

end MoT.Items
