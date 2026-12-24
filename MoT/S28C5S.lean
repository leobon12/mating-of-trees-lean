import IGBlueprint.S76Quantum
import IGBlueprint.S77Ordered
import LQGMetric.Papers.CONF.S3D112M2
import LQGMetric.Papers.CONF.S3D127A1
import MoT.S16C2LA
import MoT.S16C2LB
import MoT.S13C0
import MoT.S13C2H
import MoT.S13C2I
import MoT.S28K1Def

/-!
# Piece 28.K2, part S: a Borel list of the pieces between two walls, and the chords in them

`exists_wall_list`: for a law of pairs of walls which are good there is a list of the pieces of the plane between them which is Borel in the walls.
`chords_law`: a curve which crosses the pieces with independent chords, given the walls: its crossings of the pieces of the list are Borel
functions of walls and curve, and field, walls and crossings (filled up by spare chords) are independent. This is 16.C2c (`S16C2L`, `S16C3A.crossings`)
with two different walls.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C5

open MoT.S28K1 MoT.S16C2L

attribute [local instance] S13C2.countable_side

/-- Two walls as a pair of curves. -/
def vec (A : Side → Curve) : Fin 2 → Curve := ![A .left, A .right]

/-- The walls of a pair of curves. -/
def duo (v : Fin 2 → Curve) (s : Side) : Curve := s.select (v 0) (v 1)

theorem duo_vec (A : Side → Curve) : duo (vec A) = A := by funext s; cases s <;> rfl

theorem measurable_vec : Measurable vec := measurable_pi_iff.2 fun i => by
  fin_cases i
  · exact measurable_pi_apply Side.left
  · exact measurable_pi_apply Side.right

theorem measurable_duo (s : Side) : Measurable fun v => duo v s := by
  cases s
  · exact measurable_pi_apply (0 : Fin 2)
  · exact measurable_pi_apply (1 : Fin 2)

/-- The pieces `p m A`, for `A` in the Borel set `T m`: pieces between the walls `A`, with charts measurable in `A`, in different domains. -/
structure WallList (p : ℕ → (Side → Curve) → Piece) (T : ℕ → Set (Side → Curve)) : Prop where
  meas : ∀ m, MeasurableSet (T m)
  chart : ∀ m x, Measurable fun A => (p m A).F x
  piece : ∀ m, ∀ A ∈ T m, IsPiece planeRegion A (p m A)
  inj : ∀ m m' A, A ∈ T m → A ∈ T m' → (p m A).U = (p m' A).U → m = m'

/-- A list of pieces depends on field and walls only. -/
theorem of_walls {n n' : ℕ} {γ : ℝ} {K : Region} {A : (Fin n → Curve) → Side → Curve} {A' : (Fin n' → Curve) → Side → Curve} {h : PlaneField}
    {v : Fin n → Curve} {v' : Fin n' → Curve} (e : A v = A' v') {d : CutData} (hd : d.Of γ K A (RawChain.single ((h, v) : Dec ⊤ n))) :
    d.Of γ K A' (RawChain.single ((h, v') : Dec ⊤ n')) := by
  obtain ⟨h1, h2, h3, h4⟩ := hd
  have l0 : ∀ i, lab (RawChain.single ((h, v) : Dec ⊤ n)) i = lab (RawChain.single ((h, v') : Dec ⊤ n')) i := fun i => by
    unfold lab RawChain.single; split_ifs <;> rfl
  refine ⟨fun m l' g hg => ?_, h2, fun i l k c hi p hp => ?_, fun m m' hm hm' => ?_⟩
  · obtain ⟨l, k, c, hi, hp, e1⟩ := h1 m l' g hg
    obtain ⟨h5, h6⟩ := S13C0.single_eq hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    exact ⟨0, h, v', by rw [h5]; rfl, e ▸ hp, e1⟩
  · obtain ⟨rfl, h6⟩ := S13C0.single_eq hi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h6
    exact h3 0 0 h v rfl p (e ▸ hp)
  · rw [← l0, ← l0]; exact h4 m m' hm hm'

/-- A Borel choice between a chart and the identity. -/
theorem meas_pick {X : Type} [MeasurableSpace X] {S : Set X} (hS : MeasurableSet S) {F : X → SphereMap} {x : Sph}
    (hF : Measurable fun A => F A x) : Measurable fun A => (if A ∈ S then F A else id) x := by
  have e : (fun A => (if A ∈ S then F A else id) x) = fun A => if A ∈ S then F A x else x := by funext A; split_ifs <;> rfl
  rw [e]; exact Measurable.ite hS hF measurable_const

/-- **The Borel list of the pieces between two walls.** -/
theorem exists_wall_list (γ : ℝ) {β : Measure (Side → Curve)} [IsFiniteMeasure β] (hβ : ∀ᵐ A ∂β, S13C0.GoodWalls A ∧ (A .left).run 0 = pt 0) :
    ∃ (D : PlaneField → (Side → Curve) → CutData) (p : ℕ → (Side → Curve) → Piece) (T : ℕ → Set (Side → Curve)), WallList p T ∧
      (Measurable fun y : PlaneField × (Side → Curve) => (D y.1 y.2).out) ∧
      ∀ᵐ A ∂β, ∀ h : PlaneField, (D h A).Of γ planeRegion (fun _ => A) (RawChain.single ((h, Fin.elim0) : Dec ⊤ 0)) ∧
        ∀ m, (((D h A).out m).isSome ↔ A ∈ T m) ∧ (D h A).piece m = p m A := by
  obtain ⟨G₀, h1, h2, h3⟩ := ae_iff_exists_measurableSet_conull hβ
  have md : Measurable duo := measurable_pi_iff.2 measurable_duo
  let G : Set (Fin 2 → Curve) := duo ⁻¹' G₀
  have hG : MeasurableSet G := md h2
  obtain ⟨S⟩ := S13C2.exists_Sel (V := ⊤) γ measurable_duo hG fun c hc => (h1 _ hc).1
  let r : PlaneField → (Side → Curve) → RawChain (Dec ⊤ 2) := fun h A => RawChain.single (h, vec A)
  have mr : Measurable fun y : PlaneField × (Side → Curve) => r y.1 y.2 :=
    RawChain.measurable_single.comp (measurable_fst.prodMk (measurable_vec.comp measurable_snd))
  have m0 : Measurable fun A => r 0 A := mr.comp (measurable_const.prodMk measurable_id)
  have ec : ∀ (h h' : PlaneField) A m, (S.dat (r h A) m).2.2 = (S.dat (r h' A) m).2.2 := fun h h' A m => by
    show ((r h A m.unpair.1).getD _).2.2 = ((r h' A m.unpair.1).getD _).2.2
    simp only [r, RawChain.single]; split_ifs <;> rfl
  have ep : ∀ (h h' : PlaneField) A m, (S.data (r h A)).piece m = (S.data (r h' A)).piece m := fun h h' A m => by
    show (S.σ m.unpair.2 (S.dat (r h A) m).2.2).piece ⊤ (duo (S.dat (r h A) m).2.2) (S.e m.unpair.2) = _
    rw [ec h h']; rfl
  have eo : ∀ (h h' : PlaneField) A m, S.Occ (r h A) m → S.Occ (r h' A) m := fun h h' A m ⟨y, hy, hr⟩ => by
    obtain ⟨h5, h6⟩ := S13C0.single_eq (l := y.1) (y := y.2) hr
    exact ⟨(0, h', vec A), by have h7 : vec A = y.2.2 := congrArg Prod.snd h6; show vec A ∈ S.D' m.unpair.2; rw [h7]; exact hy, by rw [h5]; rfl⟩
  have hof : ∀ A ∈ G₀, ∀ h, (S.data (r h A)).Of γ planeRegion duo (r h A) := fun A hA h => by
    have hv : vec A ∈ G := by show duo (vec A) ∈ G₀; rw [duo_vec]; exact hA
    refine S.data_of (S13C0.labelled_single _) (fun j l k c hr => ?_) fun c hc e => ?_
    · obtain ⟨-, h6⟩ := S13C0.single_eq hr
      rw [← (Prod.mk.inj h6).2]; exact hv
    · have h7 : (0 : ℂ) ∈ points (S13C2.gap ⊤ (duo c)) := e ▸ mem_univ _
      refine h7.2 (Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, (h1 _ hc).2⟩)
  have os : ∀ h A m, ((S.data (r h A)).out m).isSome ↔ S.Occ (r h A) m := fun h A m =>
    ⟨S.occ_of, fun hO => by rw [show (S.data (r h A)).out m = _ from S.out_eq hO]; rfl⟩
  refine ⟨fun h A => S.data (r h A), fun m A => (S.data (r 0 A)).piece m, fun m => G₀ ∩ {A | S.Occ (r 0 A) m},
    ⟨fun m => h2.inter (m0 (S.meas_Occ measurable_duo m)), fun m x => ?_, fun m A hA => ?_, fun m m' A hA hA' hU => ?_⟩,
    (S.meas_out measurable_duo).comp mr, ?_⟩
  · have m1 : Measurable fun A => S.σ m.unpair.2 (S.dat (r 0 A) m).2.2 := (S.measσ _).comp ((S.meas_cur m).comp m0)
    show Measurable fun A => (S.σ m.unpair.2 (S.dat (r 0 A) m).2.2).map x
    by_cases hx : x ∈ closure half
    · have e1 : (fun A => (S.σ m.unpair.2 (S.dat (r 0 A) m).2.2).map x) =
          fun A => (S.σ m.unpair.2 (S.dat (r 0 A) m).2.2).2.2.1 ⟨x, hx⟩ := funext fun A => S13C2.Code.map_eq _ hx
      rw [e1]
      exact ((continuous_eval_const (F := C(closure half, Sph)) ⟨x, hx⟩).measurable.comp
        (measurable_fst.comp (measurable_snd.comp measurable_snd))).comp m1
    · have e1 : (fun A => (S.σ m.unpair.2 (S.dat (r 0 A) m).2.2).map x) = fun _ => pole := funext fun A => dite_eq_right hx
      rw [e1]; exact measurable_const
  · obtain ⟨⟨l, f⟩, hlf⟩ := Option.isSome_iff_exists.1 ((os 0 A m).2 hA.2)
    obtain ⟨l', k, c, hr, hp, -⟩ := (hof A hA.1 0).1 m l f hlf
    obtain ⟨-, h6⟩ := S13C0.single_eq hr
    rw [← (Prod.mk.inj h6).2, duo_vec] at hp
    exact hp
  · refine (hof A hA.1 0).2.1 m m' ((os 0 A m).2 hA.2) ((os 0 A m').2 hA'.2) ?_ hU
    have idx : ∀ {k}, S.Occ (r 0 A) k → k.unpair.1 = 0 := fun {k} ⟨y, _, hr⟩ => (S13C0.single_eq (l := y.1) (y := y.2) hr).1
    exact (idx hA.2).trans (idx hA'.2).symm
  · have h4 : ∀ᵐ A ∂β, A ∈ G₀ := mem_ae_iff.2 h3
    filter_upwards [h4] with A hA h
    exact ⟨of_walls (duo_vec A) (hof A hA h), fun m => ⟨(os h A m).trans ⟨fun hO => ⟨hA, eo h 0 A m hO⟩, fun hO => eo 0 h A m hO.2⟩, ep h 0 A m⟩⟩

variable {p : ℕ → (Side → Curve) → Piece} {T : ℕ → Set (Side → Curve)}

/-- The crossing of the piece `m` as a Borel function of the walls and the curve (`S16C2L.exists_reads` for two walls). -/
theorem exists_reads (H : WallList p T) (M : Measure ((Side → Curve) × Curve)) [IsFiniteMeasure M] (m : ℕ) :
    ∃ g : (Side → Curve) × Curve → Curve, Measurable g ∧
      ∀ᵐ x ∂M, x.1 ∈ T m → (∃! b, IsCrossing (p m x.1) x.2 b) → IsCrossing (p m x.1) x.2 (g x) := by
  have : StandardBorelSpace Curve := N56_3Fin.borel_curve
  let F : (Side → Curve) → SphereMap := fun A => if A ∈ T m then (p m A).F else id
  have F1 : ∀ {A}, A ∈ T m → F A = (p m A).F := fun h => ite_eq_left h
  have F0 : ∀ {A}, A ∉ T m → F A = id := fun h => ite_eq_right h
  have hx : ∀ A ∈ T m, Extended (p m A).F half (p m A).U := fun A hA => ((H.piece m A hA).2 .left).1.1
  have hF : ∀ x ∈ closure half, Measurable fun A => F A x := fun x _ =>
    meas_pick (H.meas m) (H.chart m x)
  have hc : ∀ A, ContinuousOn (F A) (closure half) := fun A => by
    by_cases h : A ∈ T m
    · rw [F1 h]; exact (hx A h).2
    · rw [F0 h]; exact continuousOn_id
  have hi : ∀ A, InjOn (F A) half := fun A => by
    by_cases h : A ∈ T m
    · rw [F1 h]; exact (hx A h).1.2.2.1.injOn
    · rw [F0 h]; exact injOn_id _
  have ho : ∀ A, IsOpen (F A '' half) := fun A => by
    by_cases h : A ∈ T m
    · rw [F1 h, (hx A h).1.2.2.1.image_eq]; exact (hx A h).1.2.1.1
    · rw [F0 h, image_id]; exact N1_2.isRegion_half.1
  have hG := meas_crossing hF hc hi ho
  have e : ∀ {A : Side → Curve} {B b : Curve}, A ∈ T m → ((IsChord half (pt 0) pole b ∧ b.map (F A) = B.inBlock (F A '' half)) ↔ IsCrossing (p m A) B b) :=
    fun {A B b} h => by rw [F1 h, (hx A h).1.2.2.1.image_eq]; exact Iff.rfl
  obtain ⟨g, hg, hgM⟩ := exists_section hG M
  refine ⟨g, hg, ?_⟩
  filter_upwards [hgM] with x hx h h3
  obtain ⟨b, hb, hu⟩ := h3
  exact (e h).1 (hx ⟨b, (e h).2 hb, fun b' hb' => hu b' ((e h).1 hb')⟩)

/-- **Given the walls**, the crossings, filled up by independent chords, have the product law (`S16C2L.reads_law` for two walls). -/
theorem reads_law (H : WallList p T) {μ ν : Measure Curve} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {A : Side → Curve}
    (hA : ChordsIn A μ ν) {g : ℕ → Curve → Curve} (hg : ∀ m, Measurable (g m))
    (hgA : ∀ m, A ∈ T m → ∀ᵐ B ∂ν, IsCrossing (p m A) B (g m B)) :
    (ν.prod (Measure.infinitePi fun _ : ℕ => μ)).map (fun q : Curve × (ℕ → Curve) => fun m => if A ∈ T m then g m q.1 else q.2 m) =
      Measure.infinitePi fun _ : ℕ => μ := by
  have he : ∀ m, A ∈ T m → g m =ᵐ[ν] crossing (p m A) := fun m hm => by
    filter_upwards [hgA m hm, hA.1] with B h1 h2 using (h2 _ (H.piece m A hm)).unique h1 (Classical.epsilon_spec (h2 _ (H.piece m A hm)).exists)
  refine fill_law ν μ {m | A ∈ T m} hg fun s hs t ht => ?_
  let q : Fin s.card → ℕ := fun i => (s.equivFin.symm i).1
  have hq : ∀ i, q i ∈ s := fun i => (s.equivFin.symm i).2
  have hI := hA.2.2 s.card (fun i => p (q i) A) (fun i => H.piece _ A (hs _ (hq i))) fun i j h =>
    s.equivFin.symm.injective (Subtype.ext (H.inj _ _ A (hs _ (hq i)) (hs _ (hq j)) h))
  have h1 := iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI Finset.univ (sets := fun i => t (q i)) fun i _ => ht _
  have h2 : {B | ∀ m ∈ s, g m B ∈ t m} =ᵐ[ν] ⋂ i ∈ (Finset.univ : Finset (Fin s.card)), crossing (p (q i) A) ⁻¹' t (q i) := by
    have h3 : ∀ᵐ B ∂ν, ∀ i, g (q i) B = crossing (p (q i) A) B := ae_all_iff.2 fun i => he _ (hs _ (hq i))
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [h3] with B hB
    simp only [mem_iInter, mem_preimage, Finset.mem_univ, true_imp_iff]
    refine ⟨fun h i => hB i ▸ h _ (hq i), fun h m hm => ?_⟩
    have h4 := h (s.equivFin ⟨m, hm⟩)
    rw [← hB] at h4
    simpa [q] using h4
  have h5 : ∀ i, ν (crossing (p (q i) A) ⁻¹' t (q i)) = μ (t (q i)) := fun i => by
    have h6 := hA.2.1 _ (H.piece _ A (hs _ (hq i)))
    rw [← Measure.map_apply_of_aemeasurable h6.1 (ht _), h6.2]
  rw [measure_congr h2, h1, Finset.prod_congr rfl fun i _ => h5 i, ← Finset.prod_coe_sort s fun m => μ (t m)]
  exact Fintype.prod_equiv s.equivFin.symm _ _ fun i => rfl

/-- **The chords in the pieces of the list**: Borel functions of walls and curve, independent of field and walls. -/
theorem chords_law (H : WallList p T) {ζ : Measure PlaneField} [IsProbabilityMeasure ζ] {ν μ : Measure Curve} [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] {w : Curve → Side → Curve} (hw : Measurable w) (hc : Conditional ν w id fun A ρ => ChordsIn A μ ρ)
    (hx : ∀ᵐ c ∂ν, ∀ p, IsPiece planeRegion (w c) p → ∃! b, IsCrossing p c b) :
    ∃ g : ℕ → (Side → Curve) × Curve → Curve, (∀ m, Measurable (g m)) ∧
      (∀ᵐ c ∂ν, ∀ m, w c ∈ T m → IsCrossing (p m (w c)) c (g m (w c, c))) ∧
      ((ζ.prod ν).prod (Measure.infinitePi fun _ : ℕ => μ)).map
        (fun ω => ((ω.1.1, w ω.1.2), fun m => if w ω.1.2 ∈ T m then g m (w ω.1.2, ω.1.2) else ω.2 m)) =
        (ζ.prod (ν.map w)).prod (Measure.infinitePi fun _ : ℕ => μ) := by
  obtain ⟨K, hK, hKc⟩ := hc
  obtain ⟨κ, hκ, hκK, hM⟩ := N1_1.map_pair_eq_compProd hK
  set β := ν.map w with hβ
  have pβ : IsProbabilityMeasure β := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).2 inferInstance
  have mw : Measurable fun c => (w c, c) := hw.prodMk measurable_id
  have hM' : ν.map (fun c => (w c, c)) = β ⊗ₘ κ := hM
  choose g hg hgM using fun m => exists_reads H (β ⊗ₘ κ) m
  have hch : ∀ᵐ A ∂β, ChordsIn A μ (κ A) := by
    filter_upwards [hκK, hKc] with A a b using a ▸ b
  have hread : ∀ᵐ A ∂β, ∀ m, A ∈ T m → ∀ᵐ B ∂κ A, IsCrossing (p m A) B (g m (A, B)) := by
    have h2 : ∀ m, ∀ᵐ A ∂β, ∀ᵐ B ∂κ A, A ∈ T m → (∃! b, IsCrossing (p m A) B b) → IsCrossing (p m A) B (g m (A, B)) :=
      fun m => Measure.ae_ae_of_ae_compProd (hgM m)
    filter_upwards [ae_all_iff.2 h2, hch] with A a b m hm
    filter_upwards [a m, b.1] with B a1 b1 using a1 hm (b1 _ (H.piece m A hm))
  let θ : Measure (ℕ → Curve) := Measure.infinitePi fun _ => μ
  let c : ((Side → Curve) × Curve) × (ℕ → Curve) → ℕ → Curve := fun q m => if q.1.1 ∈ T m then g m q.1 else q.2 m
  have mc : Measurable c := measurable_pi_iff.2 fun m =>
    Measurable.ite ((measurable_fst.comp measurable_fst) (H.meas m)) ((hg m).comp measurable_fst) ((measurable_pi_apply m).comp measurable_snd)
  refine ⟨g, hg, ?_, ?_⟩
  · have h1 : ∀ᵐ c ∂ν, ∀ m, w c ∈ T m → (∃! b, IsCrossing (p m (w c)) c b) → IsCrossing (p m (w c)) c (g m (w c, c)) :=
      ae_all_iff.2 fun m => ae_of_ae_map mw.aemeasurable (by rw [hM']; exact hgM m)
    filter_upwards [h1, hx] with c a b m hm using a m hm (b _ (H.piece m _ hm))
  · have hJ := S16C2L.joint_law ζ β κ θ mc (by
      filter_upwards [hch, hread] with A a b
      convert reads_law H a (g := fun m B => g m (A, B)) (fun m => (hg m).comp measurable_prodMk_left) b)
    have e1 : ((ζ.prod ν).prod θ).map (fun ω => ((ω.1.1, (w ω.1.2, ω.1.2)), ω.2)) = (ζ.prod (β ⊗ₘ κ)).prod θ := by
      have h2 := Measure.map_prod_map ζ ν measurable_id mw
      rw [Measure.map_id, hM'] at h2
      have h3 := Measure.map_prod_map (ζ.prod ν) θ (measurable_id.prodMap mw) measurable_id
      rw [Measure.map_id, ← h2] at h3
      exact h3.symm
    rw [← hJ, ← e1, Measure.map_map (by fun_prop) (by fun_prop)]
    rfl

end MoT.S28C5
