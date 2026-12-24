import MoT.S28C4B
import MoT.S28C4C
import MoT.S16C2LA
import MoT.S16C2LB
import MoT.S13C2J
import MoT.S08S1D

/-!
# Piece 28.C4, part D: the critical chords of one bead, as Borel functions of the curve

* `GoodL`: a list of the pieces between two walls, in which the pieces are Borel functions of the walls; `goodL_of_sel`: 13.C2 gives one.
* `exists_reads`: the part of the curve in the listed piece is a Borel function of walls and curve.
* `given_frame`: the conditional law of the counterflow line given the curves of the frame.
* `bead_law`: curves of the frame and critical chords, with independent critical chords in the empty places, are independent.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S28K1 MoT.S13C2

attribute [local instance] CurveBorel.sphMetric CurveBorel.sph_secondCountable
attribute [-instance] curveTopology

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ}

/-- The pieces `p m a` between the walls `A a`, for `a` in the Borel set `T m`: charts Borel in `a`, different components for different `m`. -/
structure GoodL (A : (Fin n → Curve) → Side → Curve) (p : ℕ → (Fin n → Curve) → Piece) (T : ℕ → Set (Fin n → Curve)) : Prop where
  meas : ∀ m, MeasurableSet (T m)
  chart : ∀ m x, Measurable fun a => (p m a).F x
  piece : ∀ m, ∀ a ∈ T m, IsPiece half (A a) (p m a)
  inj : ∀ m m' a, a ∈ T m → a ∈ T m' → (p m a).U = (p m' a).U → m = m'

section sel

variable {A : (Fin n → Curve) → Side → Curve} {G : Set (Fin n → Curve)} (S : Sel γ hWin A G)

/-- The piece with the number `j` in the list of 13.C2. -/
def pc (j : ℕ) (a : Fin n → Curve) : Piece := (S.σ j a).piece hWin (A a) (S.e j)

theorem goodL_of_sel (hA : ∀ s, Measurable fun c => A c s) : GoodL A (pc S) S.D' := by
  refine ⟨S.meas_D' hA, fun j x => ?_, fun j a ha => (S.code j a ha.1).isPiece, fun j j' a h h' hU => ?_⟩
  · show Measurable fun a => (S.σ j a).map x
    by_cases hx : x ∈ closure half
    · have e : (fun a => (S.σ j a).map x) = fun a => (S.σ j a).2.2.1 ⟨x, hx⟩ := funext fun a => (S.σ j a).map_eq hx
      rw [e]
      exact (continuous_eval_const _).measurable.comp
        (measurable_fst.comp (measurable_snd.comp (measurable_snd.comp (S.measσ j))))
    · have e : (fun a => (S.σ j a).map x) = fun _ => pole := funext fun a => dite_eq_right hx
      rw [e]; exact measurable_const
  · have h4 : pt (S.e j) ∈ onSphere (S05M2.cpt (gap hWin (A a)) (S.e j)) := ⟨_, S05M2.mem_cpt h.2.1, rfl⟩
    have h5 : pt (S.e j) ∈ onSphere (S05M2.cpt (gap hWin (A a)) (S.e j')) := (Set.ext_iff.1 hU _).1 h4
    obtain ⟨y, hy, ey⟩ := h5
    have h6 : S.e j ∈ points (S05M2.cpt (gap hWin (A a)) (S.e j')) := OnePoint.coe_injective ey ▸ hy
    exact (S05M2.existsUnique_lead S.dense h.2.1).unique ⟨h.2, S05M2.mem_cpt h.2.1⟩ ⟨h'.2, h6⟩

end sel

variable {A : (Fin n → Curve) → Side → Curve} {p : ℕ → (Fin n → Curve) → Piece} {T : ℕ → Set (Fin n → Curve)}

/-- **The crossing of the listed piece is a Borel function of walls and curve**, almost everywhere where it is unique. -/
theorem exists_reads (H : GoodL A p T) (M : Measure ((Fin n → Curve) × Curve)) [IsFiniteMeasure M] (m : ℕ) :
    ∃ g : (Fin n → Curve) × Curve → Curve, Measurable g ∧
      ∀ᵐ x ∂M, x.1 ∈ T m → (∃! b, IsCrossing (p m x.1) x.2 b) → IsCrossing (p m x.1) x.2 (g x) := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  let F : (Fin n → Curve) → SphereMap := fun a => if a ∈ T m then (p m a).F else id
  have F1 : ∀ {a}, a ∈ T m → F a = (p m a).F := fun h => ite_eq_left h
  have F0 : ∀ {a}, a ∉ T m → F a = id := fun h => ite_eq_right h
  have hx : ∀ a ∈ T m, Extended (p m a).F half (p m a).U := fun a ha => ((H.piece m a ha).2 .left).1.1
  have hF : ∀ x ∈ closure half, Measurable fun a => F a x := fun x _ => by
    have e : (fun a => F a x) = fun a => if a ∈ T m then (p m a).F x else x := funext fun a => by
      by_cases h : a ∈ T m
      · rw [F1 h, ite_eq_left h]
      · rw [F0 h, ite_eq_right h]; rfl
    rw [e]; exact Measurable.ite (H.meas m) (H.chart m x) measurable_const
  have hc : ∀ a, ContinuousOn (F a) (closure half) := fun a => by
    by_cases h : a ∈ T m
    · rw [F1 h]; exact (hx a h).2
    · rw [F0 h]; exact continuousOn_id
  have hi : ∀ a, InjOn (F a) half := fun a => by
    by_cases h : a ∈ T m
    · rw [F1 h]; exact (hx a h).1.2.2.1.injOn
    · rw [F0 h]; exact injOn_id _
  have ho : ∀ a, IsOpen (F a '' half) := fun a => by
    by_cases h : a ∈ T m
    · rw [F1 h, (hx a h).1.2.2.1.image_eq]; exact (hx a h).1.2.1.1
    · rw [F0 h, image_id]; exact N1_2.isRegion_half.1
  have hG := S16C2L.meas_crossing hF hc hi ho
  have e : ∀ {a : Fin n → Curve} {B b : Curve}, a ∈ T m →
      ((IsChord half (pt 0) pole b ∧ b.map (F a) = B.inBlock (F a '' half)) ↔ IsCrossing (p m a) B b) :=
    fun {a B b} h => by rw [F1 h, (hx a h).1.2.2.1.image_eq]; exact Iff.rfl
  obtain ⟨g, hg, hgM⟩ := S16C2L.exists_section hG M
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgM] with x hx h h3
  obtain ⟨b, hb, hu⟩ := h3
  exact (e h).1 (hx ⟨b, (e h).2 hb, fun b' hb' => hu b' ((e h).1 hb')⟩)

/-! ## The conditional law -/

theorem measurable_wallsBoth (i : Fin (n + 1)) : Measurable fun a : Fin n → Curve => (MoT.walls i a .left, MoT.walls i a .right) :=
  (measurable_walls i .left).prodMk (measurable_walls i .right)

/-- **Given the curves of the frame**, the parts of the counterflow line in the pieces of the middle are independent critical chords. -/
theorem given_frame (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (Fr : Frame γ ρ₁ ρ₂ v f i j) :
    Conditional (adjLaw (dual (γ ^ 2)) ρ₁ ρ₂) f id fun a μ =>
      CriticalBetween (dual (γ ^ 2)) (MoT.walls i a .left, MoT.walls i a .right) μ := by
  obtain ⟨Kb, ⟨k1, k2, k3, k4, k5⟩, hR⟩ := (S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂).2.2.2.2.2.2.2
  obtain ⟨g, hg, hb⟩ := Fr.back
  have hG := measurable_wallsBoth (n := n) i
  set P := adjLaw (dual (γ ^ 2)) ρ₁ ρ₂
  have e1 : ∀ᵐ c ∂P, (MoT.walls i (f c) .left, MoT.walls i (f c) .right) = bothWalls c :=
    Fr.walls.mono fun c hc => by rw [hc]; rfl
  have e2 : P.map bothWalls = (P.map f).map fun a => (MoT.walls i a .left, MoT.walls i a .right) := by
    rw [Measure.map_map hG Fr.meas]; exact Measure.map_congr (e1.mono fun _ h => h.symm)
  rw [e2] at k3 k4 hR
  refine ⟨fun a => Kb (MoT.walls i a .left, MoT.walls i a .right), ⟨Fr.meas.aemeasurable, k2, k3.comp_aemeasurable hG.aemeasurable,
    ae_of_ae_map hG.aemeasurable k4, fun X B hX hB => ?_⟩, ae_of_ae_map hG.aemeasurable hR⟩
  have h5 := k5 (g ⁻¹' X) B (hg hX) hB
  have s1 : ({ω | f ω ∈ X ∧ id ω ∈ B} : Set Curve) =ᵐ[P] {ω | bothWalls ω ∈ g ⁻¹' X ∧ id ω ∈ B} :=
    Filter.eventuallyEqSet_iff.2 (hb.mono fun c hc => by simp only [mem_ofPred_eq, mem_preimage, hc])
  have s2 : (f ⁻¹' X : Set Curve) =ᵐ[P] bothWalls ⁻¹' (g ⁻¹' X) :=
    Filter.eventuallyEqSet_iff.2 (hb.mono fun c hc => by simp only [mem_preimage, hc])
  rw [measure_congr s1, h5, setLIntegral_congr s2]
  exact lintegral_congr_ae (ae_restrict_of_ae (e1.mono fun c hc => by simp only [hc]))

theorem prob_critical (hγ : γ ∈ Ioo 0 2) : IsProbabilityMeasure (critical (dual (γ ^ 2))) := prob_line hγ le_rfl le_rfl

/-- Independence of the condition, without a further variable (`S16C2L.joint_law`). -/
theorem joint_law' {X B Z : Type} [MeasurableSpace X] [MeasurableSpace B] [MeasurableSpace Z] (β : Measure X) [IsProbabilityMeasure β]
    (κ : Kernel X B) [IsMarkovKernel κ] (θ : Measure Z) [IsProbabilityMeasure θ] {c : (X × B) × Z → Z} (hc : Measurable c)
    (h : ∀ᵐ a ∂β, ((κ a).prod θ).map (fun q => c ((a, q.1), q.2)) = θ) :
    ((β ⊗ₘ κ).prod θ).map (fun ω => (ω.1.1, c ω)) = β.prod θ := by
  have h1 := S16C2L.joint_law (Measure.dirac ()) β κ θ hc h
  have m1 : Measurable fun ω : (Unit × (X × B)) × Z => ((ω.1.1, ω.1.2.1), c (ω.1.2, ω.2)) := by fun_prop
  have m2 : Measurable fun q : (Unit × X) × Z => (q.1.2, q.2) := by fun_prop
  have m3 : Measurable fun ω : (X × B) × Z => (ω.1.1, c ω) := by fun_prop
  have m4 : Measurable fun ω : (Unit × (X × B)) × Z => (ω.1.2, ω.2) := by fun_prop
  have h2 : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ],
      (((Measure.dirac ()).prod μ).prod θ).map (fun q => (q.1.2, q.2)) = μ.prod θ := fun {Y} _ μ _ => by
    have := Measure.map_prod_map ((Measure.dirac ()).prod μ) θ measurable_snd measurable_id
    rw [Measure.map_id, Measure.map_snd_prod, measure_univ, one_smul] at this
    exact this.symm
  have h3 := congrArg (Measure.map fun q : (Unit × X) × Z => (q.1.2, q.2)) h1
  rw [h2, Measure.map_map m2 m1] at h3
  rw [← h3, ← h2 (β ⊗ₘ κ), Measure.map_map m3 m4]
  rfl

/-- The critical chords of one bead, with other chords in the empty places. -/
def fillC (T : ℕ → Set (Fin n → Curve)) (g : ℕ → (Fin n → Curve) × Curve → Curve) (f : Curve → Fin n → Curve) (c : Curve) (η : ℕ → Curve)
    (m : ℕ) : Curve := if f c ∈ T m then g m (f c, c) else η m

/-- **One bead**: Borel readings `g` of the critical chords, right for almost every curve; filled up by independent critical chords they are independent
critical chords, and independent of the curves of the frame. -/
theorem bead_law (hγ : γ ∈ Ioo 0 2) (h₁ : crit (dual (γ ^ 2)) ≤ ρ₁) (h₂ : crit (dual (γ ^ 2)) ≤ ρ₂) {v : Fin (n + 1) → ℝ}
    {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} (Fr : Frame γ ρ₁ ρ₂ v f i j) (H : GoodL (MoT.walls i) p T) :
    ∃ g : ℕ → (Fin n → Curve) × Curve → Curve, (∀ m, Measurable (g m)) ∧
      (∀ᵐ c ∂adjLaw (dual (γ ^ 2)) ρ₁ ρ₂, ∀ m, f c ∈ T m → IsCrossing (p m (f c)) c (g m (f c, c))) ∧
      ((adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).prod (Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2)))).map
          (fun q => (f q.1, fillC T g f q.1 q.2)) =
        ((adjLaw (dual (γ ^ 2)) ρ₁ ρ₂).map f).prod (Measure.infinitePi fun _ : ℕ => critical (dual (γ ^ 2))) := by
  have hP := prob_line hγ h₁ h₂
  have hC := prob_critical hγ
  set P := adjLaw (dual (γ ^ 2)) ρ₁ ρ₂
  set μ := critical (dual (γ ^ 2))
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  obtain ⟨K, hK, hR⟩ := given_frame hγ h₁ h₂ Fr
  obtain ⟨κ, hκ, hκK, hM⟩ := N1_1.map_pair_eq_compProd hK
  have pf : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff Fr.meas.aemeasurable).2 inferInstance
  have mpair : Measurable fun c => (f c, c) := Fr.meas.prodMk measurable_id
  have hM' : P.map (fun c => (f c, c)) = P.map f ⊗ₘ κ := hM
  choose g hg hgM using fun m => exists_reads H (P.map fun c => (f c, c)) m
  have hshape := (S28C1.walls γ ρ₁ ρ₂ hγ h₁ h₂).1
  have hread : ∀ᵐ c ∂P, ∀ m, f c ∈ T m → IsCrossing (p m (f c)) c (g m (f c, c)) ∧ g m (f c, c) = pieceRead (p m (f c)) c := by
    filter_upwards [ae_all_iff.2 fun m => ae_of_ae_map mpair.aemeasurable (hgM m), hshape, Fr.walls] with c h1 h2 h3 m hm
    have hp : IsPiece half (wall c) (p m (f c)) := by rw [← h3]; exact H.piece m _ hm
    have h4 := h1 m hm ⟨_, read_crossing h2 hp, fun b hb => crossing_unique h2 hp hb⟩
    exact ⟨h4, crossing_unique h2 hp h4⟩
  refine ⟨g, hg, hread.mono fun c hc m hm => (hc m hm).1, ?_⟩
  -- the same given the curves of the frame
  have hD : ∀ᵐ x ∂P.map f ⊗ₘ κ, ∀ m, x.1 ∈ T m → g m x = pieceRead (p m x.1) x.2 := by
    rw [← hM']
    have hB : MeasurableEmbedding fun c : Curve => (f c, c) := mpair.measurableEmbedding fun a b h => (Prod.mk.inj h).2
    exact hB.ae_map_iff.2 (hread.mono fun c hc m hm => (hc m hm).2)
  have mf : Measurable fun q : ((Fin n → Curve) × Curve) × (ℕ → Curve) => fun m => if q.1.1 ∈ T m then g m q.1 else q.2 m :=
    measurable_pi_iff.2 fun m => Measurable.ite ((measurable_fst.comp measurable_fst) (H.meas m)) ((hg m).comp measurable_fst)
      ((measurable_pi_apply m).comp measurable_snd)
  have h1 := joint_law' (P.map f) κ (Measure.infinitePi fun _ : ℕ => μ) mf (by
    filter_upwards [hκK, hR, Measure.ae_ae_of_ae_compProd hD] with a a1 a2 a3
    rw [← a1] at a2
    obtain ⟨-, c2, c3⟩ := a2
    have ew : pair (MoT.walls i a .left, MoT.walls i a .right) = MoT.walls i a := by funext s; cases s <;> rfl
    rw [ew] at c2 c3
    have key := S16C2L.fill_law (κ a) μ {m | a ∈ T m} (X := fun m c => g m (a, c)) (fun m => (hg m).comp measurable_prodMk_left) fun s hs t ht => by
      let q : Fin s.card → ℕ := fun k => (s.equivFin.symm k).1
      have hq : ∀ k, q k ∈ s := fun k => (s.equivFin.symm k).2
      have hI := c3 s.card (fun k => p (q k) a) (fun k k' h => s.equivFin.symm.injective (Subtype.ext (H.inj _ _ a (hs _ (hq k)) (hs _ (hq k')) h)))
        fun k => H.piece _ a (hs _ (hq k))
      have h1 := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI Finset.univ (sets := fun k => t (q k)) fun k _ => ht _
      have h2 : {B | ∀ m ∈ s, g m (a, B) ∈ t m} =ᵐ[κ a] ⋂ k ∈ (Finset.univ : Finset (Fin s.card)), pieceRead (p (q k) a) ⁻¹' t (q k) := by
        refine Filter.eventuallyEqSet_iff.2 ?_
        filter_upwards [a3] with B hB
        simp only [mem_iInter, mem_preimage, Finset.mem_univ, true_imp_iff]
        refine ⟨fun h k => hB (q k) (hs _ (hq k)) ▸ h _ (hq k), fun h m hm => ?_⟩
        have h4 := h (s.equivFin ⟨m, hm⟩)
        rw [← hB _ (hs _ (hq _))] at h4
        simpa [q] using h4
      have h5 : ∀ k, κ a (pieceRead (p (q k) a) ⁻¹' t (q k)) = μ (t (q k)) := fun k => by
        have h6 := (c2 _ (H.piece _ a (hs _ (hq k)))).1
        rw [← Measure.map_apply_of_aemeasurable h6.1 (ht _), h6.2]
      show κ a {B | ∀ m ∈ s, g m (a, B) ∈ t m} = _
      rw [measure_congr h2, h1, Finset.prod_congr rfl fun k _ => h5 k, ← Finset.prod_coe_sort s fun m => μ (t m)]
      exact Fintype.prod_equiv s.equivFin.symm _ _ fun k => rfl
    exact key)
  rw [← h1, ← hM']
  have h2 := Measure.map_prod_map P (Measure.infinitePi fun _ : ℕ => μ) mpair measurable_id
  rw [Measure.map_id] at h2
  have h3 := Measure.map_map (μ := P.prod (Measure.infinitePi fun _ : ℕ => μ)) ((measurable_fst.comp measurable_fst).prodMk mf)
    (mpair.prodMap measurable_id)
  rw [h2]
  exact h3.symm

end MoT.S28C4
