import MoT.S28C4G

/-!
# Piece 28.C4, part H: the joint law (clause 1 of the theorem)

The middle with its traversals is, up to the choice of the list, the Borel list of 13.C2 with the Borel crossings of part D (`mk`). By part E the
chain with the curves of the frame is independent of the crossings (filled up), by `anc_15_text_fan` its sectors are independent wedges, and part F
puts the chords into the list.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint IGBlueprint.Lib
open scoped NNReal ENNReal Real Classical

namespace MoT.S28C4

open MoT.For MoT.S28C1 MoT.S28C3 MoT.S13C0 MoT.S13C2 MoT.Anc MoT.Sk13

variable {γ ρ₁ ρ₂ : ℝ} {n : ℕ}

/-! ## Laws -/

section laws

variable {Ω Ω' A B C : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C]

theorem law_trans {P : Measure Ω} {μ : Measure A} {ν : Measure B} {F : Ω → A} {G : A → B} (h : HasLawOn P F μ) (h' : HasLawOn μ G ν) :
    HasLawOn P (fun ω => G (F ω)) ν := by
  have h1 : AEMeasurable G (P.map F) := by rw [h.2]; exact h'.1
  exact ⟨h1.comp_aemeasurable h.1, by rw [← h'.2, ← h.2]; exact (AEMeasurable.map_map_of_aemeasurable h1 h.1).symm⟩

theorem law_congr {P : Measure Ω} {μ : Measure A} {F G : Ω → A} (h : HasLawOn P F μ) (e : F =ᵐ[P] G) : HasLawOn P G μ :=
  ⟨h.1.congr e, by rw [← Measure.map_congr e]; exact h.2⟩

/-- Back from a sample of the variable. -/
theorem law_back {P : Measure Ω} {X : Ω → Ω'} (hX : Measurable X) {μ : Measure A} {F : Ω' → A} (hF : AEMeasurable F (P.map X))
    (h : HasLawOn P (fun ω => F (X ω)) μ) : HasLawOn (P.map X) F μ :=
  ⟨hF, by rw [AEMeasurable.map_map_of_aemeasurable hF hX.aemeasurable]; exact h.2⟩

/-- The middle entry last. -/
def turnIn (q : A × B × C) : (A × C) × B := ((q.1, q.2.2), q.2.1)
def turnOut (q : (A × C) × B) : A × B × C := (q.1.1, q.2, q.1.2)

theorem measurable_turnIn : Measurable (turnIn : A × B × C → _) := by unfold turnIn; fun_prop
theorem measurable_turnOut : Measurable (turnOut : (A × C) × B → _) := by unfold turnOut; fun_prop

theorem turnIn_law (α : Measure A) (β : Measure B) (δ : Measure C) [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure δ] :
    (α.prod (β.prod δ)).map turnIn = (α.prod δ).prod β := by
  have h1 := Measure.map_prod_map α (β.prod δ) measurable_id _root_.measurable_swap
  rw [Measure.map_id, Measure.prod_swap] at h1
  have h2 := (measurePreserving_prodAssoc α δ β).symm.map_eq
  rw [← h2, h1, Measure.map_map (MeasurableEquiv.measurable _) (measurable_id.prodMap _root_.measurable_swap)]
  rfl

theorem turnOut_law (α : Measure A) (β : Measure B) (δ : Measure C) [IsProbabilityMeasure α] [IsProbabilityMeasure β] [IsProbabilityMeasure δ] :
    ((α.prod δ).prod β).map turnOut = α.prod (β.prod δ) := by
  rw [← turnIn_law α β δ, Measure.map_map measurable_turnOut measurable_turnIn]
  exact Measure.map_id

end laws

/-! ## The Borel middle -/

variable {f : Curve → Fin n → Curve} {i : Fin (n + 1)} {j : Side → Fin (n + 1)} {G : Set (Fin n → Curve)}

/-- The counterflow line in the bead `k`. -/
def lineAt (r : RawChain (Dec hWin 1)) (k : ℕ) : Curve := ((r k).getD ((0, 0, fun _ => default) : ℝ × Dec hWin 1)).2.2 0

theorem measurable_lineAt (k : ℕ) : Measurable fun r => lineAt r k :=
  (measurable_pi_apply 0).comp (measurable_snd.comp (measurable_snd.comp ((meas_getD _).comp (measurable_pi_apply k))))

theorem lineAt_eq {r : RawChain (Dec hWin 1)} {k : ℕ} {l : ℝ} {h : HField} {c : Fin 1 → Curve} (e : r k = some (l, h, c)) : lineAt r k = c 0 := by
  unfold lineAt; rw [e]; rfl

variable (S : Sel γ hWin (MoT.walls i) G) (g : ℕ → (Fin n → Curve) × Curve → Curve) (f)

/-- The chords read in the list. -/
def reads (r : RawChain (Dec hWin 1)) (m : ℕ) : Fin 1 → Curve := one1 (g m.unpair.2 (f (lineAt r m.unpair.1), lineAt r m.unpair.1))

/-- The middle with its traversals, by the Borel list. -/
def mk (r : RawChain (Dec hWin 1)) : RawChain (Dec hWin 1) := attach (S.out (r.map (onCurves (fam f))), reads f g r)

theorem measurable_onCurves (hf : Measurable f) : Measurable fun r : RawChain (Dec hWin 1) => r.map (onCurves (V := hWin) (fam f)) :=
  by
  have h1 : Measurable fun c : Fin 1 → Curve => f (c 0) := hf.comp (measurable_pi_apply 0)
  exact RawChain.measurable_map (measurable_fst.prodMk (h1.comp measurable_snd))

theorem measurable_mk (hf : Measurable f) (hg : ∀ m, Measurable (g m)) : Measurable (mk f S g) :=
  S15O1.measurable_attach.comp (((S.meas_out (measurable_walls i)).comp (measurable_onCurves f hf)).prodMk
    (measurable_pi_iff.2 fun m => measurable_one1.comp ((hg _).comp ((hf.comp (measurable_lineAt _)).prodMk (measurable_lineAt _)))))

theorem onCurves_chainOne (q : RawChain HField × (ℕ → Curve)) : (chainOne q).map (onCurves (fam f)) = attach (q.1, fun k => f (q.2 k)) := by
  funext k
  show ((q.1 k).map _).map _ = (q.1 k).map _
  rcases q.1 k with _ | x <;> rfl

theorem gap_ne (c : Fin n → Curve) : points (gap hWin (MoT.walls i c)) ≠ univ := fun h => by
  have h0 : (0 : ℂ) ∈ points (gap hWin (MoT.walls i c)) := h ▸ mem_univ _
  have h1 : 0 < (0 : ℂ).im := h0.1
  simp at h1

/-- For the sample, the chords of the list are the chords of part E. -/
theorem mk_sample (ω : (RawChain HField × (ℕ → Curve)) × (ℕ → ℕ → Curve)) :
    mk f S g (chainOne ω.1) = attach (S.out (frameChain f ω), chords S.D' g f ω) := by
  unfold mk frameChain
  rw [onCurves_chainOne]
  funext m
  show Option.map (fun q => (q.1, q.2, reads f g (chainOne ω.1) m)) (S.out (attach (ω.1.1, fun k => f (ω.1.2 k))) m) =
    Option.map (fun q => (q.1, q.2, chords S.D' g f ω m)) (S.out (attach (ω.1.1, fun k => f (ω.1.2 k))) m)
  rcases e : S.out (attach (ω.1.1, fun k => f (ω.1.2 k))) m with _ | x
  · rfl
  · have hO := S.occ_of (r := attach (ω.1.1, fun k => f (ω.1.2 k))) (m := m) (by rw [e]; rfl)
    obtain ⟨y, hy, ey⟩ := hO
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 ey
    have h1 : lineAt (chainOne ω.1) m.unpair.1 = ω.1.2 m.unpair.1 :=
      lineAt_eq (l := z.1) (h := z.2) (c := one1 (ω.1.2 m.unpair.1)) (by show Option.map _ _ = _; rw [hz]; rfl)
    have h2 : reads f g (chainOne ω.1) m = chords S.D' g f ω m := by
      unfold reads chords fillC
      rw [h1]
      congr 1
      exact (ite_eq_left (show f (ω.1.2 m.unpair.1) ∈ S.D' m.unpair.2 from hy)).symm
    rw [h2]

/-- **The Borel middle is a middle.** -/
theorem mk_isMiddle {r : RawChain (Dec hWin 1)} (H : ChainOK γ ρ₁ ρ₂ f i j r) (hG : ∀ k l h c, r k = some (l, h, c) → f (c 0) ∈ G)
    (hr : ∀ k l h c, r k = some (l, h, c) → ∀ m, f (c 0) ∈ S.D' m → S28K1.IsCrossing (pc S m (f (c 0))) (c 0) (g m (f (c 0), c 0))) :
    IsMiddle γ half midWalls r (mk f S g r) := by
  have hl : Labelled (r.map (onCurves (fam f))) := by
    intro a b ha hb e
    rw [lab_map, lab_map] at e
    refine H.labelled a b ?_ ?_ e
    · simpa [RawChain.map] using ha
    · simpa [RawChain.map] using hb
  have h1 : (S.data (r.map (onCurves (fam f)))).Of γ half (MoT.walls i) (r.map (onCurves (fam f))) :=
    S.data_of hl (fun k l h c hk => by
      obtain ⟨⟨h', c'⟩, h2, h3⟩ := map_some.1 hk
      have := (Prod.mk.inj h3).2
      rw [← this]; exact hG _ _ _ _ h2) fun c _ => gap_ne c
  refine ⟨_, (H.of_mid _).1 h1, S13R1.forget_attach _, fun m l g' b l' h c hm hk => ?_⟩
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.1 hm
  have hO := S.occ_of (r := r.map (onCurves (fam f))) (m := m) (by rw [show S.out (r.map (onCurves (fam f))) m = _ from hx]; rfl)
  obtain ⟨h2, h3⟩ := S.some_of hO
  have hk' : r m.unpair.1 = some (l', h, c) := hk
  have h4 : r.map (onCurves (fam f)) m.unpair.1 = some (l', h, f (c 0)) := map_some.2 ⟨(h, c), hk', rfl⟩
  have h5 : S.dat (r.map (onCurves (fam f))) m = (l', h, f (c 0)) := Option.some.inj (h2.symm.trans h4)
  have h6 : (S.data (r.map (onCurves (fam f)))).piece m = pc S m.unpair.2 (f (c 0)) := by
    show (S.σ m.unpair.2 (S.dat _ m).2.2).piece hWin (MoT.walls i (S.dat _ m).2.2) _ = _
    rw [h5]; rfl
  rw [h5] at h3
  have h7 := hr _ _ _ _ hk' _ h3
  have h8 : b = one1 (g m.unpair.2 (f (c 0), c 0)) := by
    have := (Prod.mk.inj (Prod.mk.inj e).2).2
    rw [← this]
    show reads f g r m = _
    unfold reads; rw [lineAt_eq hk']
  rw [h6, h8]
  exact h7

end MoT.S28C4
