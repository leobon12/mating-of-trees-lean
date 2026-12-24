import MoT.S33J2
import MoT.S35Z2BA
import MoT.S35J1B
import MoT.Sk33JoinDef

/-!
# Lemma 33.1 for the quantum disks of the text

`Zip.lemma33_1` has marks in a standard Borel space. For the rooted quantum disks `RDisk γ` this is not known. They have a measurable normal form in
the space of fields, which is right with probability one; so the lemma for fields gives the lemma for disks.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.Full

open MoT.Zip MoT.Lev MoT.S33M3 MoT.Pf.S27_F1 MoT.Sec27

/-- Change of the marks in a record. -/
def recMap {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (f : A → B) (q : ℝ≥0 × Measure (ℝ≥0 × ℝ × A)) :
    ℝ≥0 × Measure (ℝ≥0 × ℝ × B) := (q.1, q.2.map fun z => (z.1, z.2.1, f z.2.2))

section
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B] {f : A → B}

/-- The map which changes the mark and keeps time and size. -/
theorem meas3 (hf : Measurable f) : Measurable fun z : ℝ≥0 × ℝ × A => (z.1, z.2.1, f z.2.2) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk (hf.comp (measurable_snd.comp measurable_snd)))

theorem measurable_recMap (hf : Measurable f) : Measurable (recMap f) :=
  measurable_fst.prodMk ((Measure.measurable_map _ (meas3 hf)).comp measurable_snd)

theorem map_sum3 (hf : Measurable f) {ι : Type} (t : ι → ℝ≥0) (l : ι → ℝ) (d : ι → A) :
    (Measure.sum fun i => Measure.dirac (t i, l i, d i)).map (fun z : ℝ≥0 × ℝ × A => (z.1, z.2.1, f z.2.2)) =
      Measure.sum fun i => Measure.dirac (t i, l i, f (d i)) := by
  rw [Measure.map_sum (meas3 hf).aemeasurable]
  exact congrArg _ (funext fun i => Measure.map_dirac' (meas3 hf) _)

theorem recMap_fwd (hf : Measurable f) (X : ℝ≥0 → ℝ) (D : ℝ≥0 → A) (x a : ℝ) : recMap f (fwdRec X D x a) = fwdRec X (fun r => f (D r)) x a :=
  Prod.ext rfl (map_sum3 hf _ _ _)

theorem recMap_back (hf : Measurable f) (X : ℝ≥0 → ℝ) (D : ℝ≥0 → A) (x a : ℝ) : recMap f (backRec X D x a) = backRec X (fun r => f (D r)) x a :=
  Prod.ext rfl (map_sum3 hf _ _ _)

theorem fwd_congr (X : ℝ≥0 → ℝ) {D D' : ℝ≥0 → A} (h : ∀ r ∈ jumps X, D r = D' r) (x a : ℝ) : fwdRec X D x a = fwdRec X D' x a := by
  unfold fwdRec
  exact congrArg _ (congrArg Measure.sum (funext fun r => by rw [h r r.2.1]))

theorem back_congr (X : ℝ≥0 → ℝ) {D D' : ℝ≥0 → A} (h : ∀ r ∈ jumps X, D r = D' r) (x a : ℝ) : backRec X D x a = backRec X D' x a := by
  unfold backRec
  exact congrArg _ (congrArg Measure.sum (funext fun r => by rw [h r r.2.1]))

/-- The process of a list of jumps does not see the marks. -/
theorem compPath_recMap (hf : Measurable f) (p : ℝ) (q : ℝ≥0 × Measure (ℝ≥0 × ℝ × A)) : compPath p (recMap f q).2 = compPath p q.2 := by
  rw [S33J2.compPath_eq, S33J2.compPath_eq]
  show (fun t => Phi 1 p ((q.2.map fun z : ℝ≥0 × ℝ × A => (z.1, z.2.1, f z.2.2)).map S33J2.ts) t) = _
  have e : (q.2.map fun z : ℝ≥0 × ℝ × A => (z.1, z.2.1, f z.2.2)).map S33J2.ts = q.2.map S33J2.ts := by
    rw [Measure.map_map S33J2.measurable_ts (meas3 hf)]; rfl
  rw [e]

/-- `Recovers` under a change of the marks. -/
theorem recovers_marks {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {M : A → B} {N : B → A} (hM : Measurable M) (mN : Measurable N)
    {Y Z : Ω → ℝ≥0 × Measure (ℝ≥0 × ℝ × A)} {Y' Z' : Ω → ℝ≥0 × Measure (ℝ≥0 × ℝ × B)} (h : Recovers P Y Z) (mY : AEMeasurable Y' P)
    (hY : ∀ ω, recMap N (Y' ω) = Y ω) (hZ : (fun ω => recMap M (Z ω)) =ᵐ[P] Z') : Recovers P Y' Z' := by
  obtain ⟨-, g, mg, hg⟩ := h
  refine ⟨mY, fun q => recMap M (g (recMap N q)), (measurable_recMap hM).comp (mg.comp (measurable_recMap mN)), ?_⟩
  filter_upwards [hg, hZ] with ω a1 a2
  rw [← a2, ← a1, ← hY ω]
end

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {p : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- All marks at the jumps are in a set which has probability one for every law `K_l`, `l > 0`. -/
theorem marks_in [IsProbabilityMeasure P] {𝓓 : Type} [MeasurableSpace 𝓓] {κ : ℝ → Measure 𝓓} (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P) {D : ℝ≥0 → Ω → 𝓓}
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D (fun r ω => κ (jump (path X ω) r)))
    {G : Set 𝓓} (mG : MeasurableSet G) (hG : ∀ l, κ l Gᶜ = 0) : ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), D r ω ∈ G := by
  have htot : ∀ᵐ ω ∂P, ∀ j, IsCadlag (path X ω) ∧ total (lev j) (path X ω) = ⊤ := ae_all_iff.2 fun j => ae_total hp hX (lev_pos j)
  have hJ : ∀ j n : ℕ, ∀ᵐ ω ∂P, tm (lev j) n (path X ω) ∈ jumps (path X ω) := fun j n => by
    filter_upwards [htot] with ω h
    obtain ⟨r, -, h2, -, h4⟩ := exists_nth (h 0).1 (lev_pos j) (show ((n + 1 : ℕ) : ℕ∞) ≤ total (lev j) (path X ω) by rw [(h _).2]; exact le_top)
    rw [h4]
    exact (lev_pos _).trans h2
  have hM : ∀ j n : ℕ, ∀ᵐ ω ∂P, D (tm (lev j) n (path X ω)) ω ∈ G := fun j n => by
    have h1 := hD 1 (fun _ ω => tm (lev j) n (path X ω)) (fun _ => (measurable_tm _ _).comp (comap_measurable (path X)))
      ((hJ j n).mono fun ω h _ => h) (.of_forall fun ω a b _ => Subsingleton.elim a b) univ (@MeasurableSet.univ _ (MeasurableSpace.comap (path X) MeasurableSpace.pi))
      (fun _ => Gᶜ) fun _ => mG.compl
    rw [ae_iff]
    simpa [hG] using h1
  filter_upwards [htot, ae_all_iff.2 fun j => ae_all_iff.2 (hM j)] with ω h1 h2 r hr
  obtain ⟨q, hq⟩ := exists_tm (h1 0).1 hr
  rw [hq]; exact h2 _ _

/-- Clauses 3 and 4 of Lemma 33.1: `X'` is the path `X₀` on the line segment `[x, x+a]`, read backwards. -/
def Backwards (X₀ X' : ℝ≥0 → ℝ) (x a : ℝ) : Prop :=
  let S := lineTime X₀ (x + a)
  (∀ r ∈ segJumps X₀ x a, jump X' (S - circleTime X₀ r 0) = jump X₀ r ∧
    (∀ᵐ h' ∂volume.restrict (Ioo 0 (jump X₀ r)), circleTime X' (S - circleTime X₀ r 0) (jump X₀ r - h') = S - circleTime X₀ r h') ∧
    circleTime X' (S - circleTime X₀ r 0) 0 = S - r) ∧
  ∀ᵐ y ∂volume.restrict (Ioo 0 a), lineTime X' (a - y) = S - lineTime X₀ (x + y)

section NormalForm
variable {𝓓 E : Type} [MeasurableSpace 𝓓] [MeasurableSpace E] {N : 𝓓 → E} {M : E → 𝓓} {κ : Kernel ℝ 𝓓} {D : ℝ≥0 → Ω → 𝓓} {G : Set 𝓓}

/-- The normal forms of the marks are independent given the process. -/
theorem condIndep_nf (mN : Measurable N)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D (fun r ω => κ (jump (path X ω) r))) :
    CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) (fun r ω => N (D r ω))
      (fun r ω => κ.map N (jump (path X ω) r)) := fun n V h1 h2 h3 E hE B hB => by
  refine (hD n V h1 h2 h3 E hE (fun i => N ⁻¹' B i) fun i => mN (hB i)).trans ?_
  refine lintegral_congr fun ω => Finset.prod_congr rfl fun i _ => ?_
  exact (Kernel.map_apply' _ mN _ (hB i)).symm

theorem fwd_nf (hM : Measurable M) (hN : ∀ d ∈ G, M (N d) = d) (hin : ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), D r ω ∈ G) (y a : ℝ) :
    (fun ω => recMap M (fwdRec (path X ω) (path (fun r ω => N (D r ω)) ω) y a)) =ᵐ[P] fun ω => fwdRec (path X ω) (path D ω) y a := by
  filter_upwards [hin] with ω hω
  exact (recMap_fwd hM _ _ _ _).trans (fwd_congr _ (fun r hr => hN _ (hω r hr)) _ _)

theorem back_nf (hM : Measurable M) (hN : ∀ d ∈ G, M (N d) = d) (hin : ∀ᵐ ω ∂P, ∀ r ∈ jumps (path X ω), D r ω ∈ G) (y a : ℝ) :
    (fun ω => recMap M (backRec (path X ω) (path (fun r ω => N (D r ω)) ω) y a)) =ᵐ[P] fun ω => backRec (path X ω) (path D ω) y a := by
  filter_upwards [hin] with ω hω
  exact (recMap_back hM _ _ _ _).trans (back_congr _ (fun r hr => hN _ (hω r hr)) _ _)

variable [IsProbabilityMeasure P] [StandardBorelSpace E] [IsMarkovKernel κ]

/-- Lemma 33.1, clauses 1 and 2, for any space of marks which has a measurable normal form in a standard Borel space. -/
theorem records_nf (mN : Measurable N) (hM : Measurable M) (mG : MeasurableSet G) (hN : ∀ d ∈ G, M (N d) = d) (hG : ∀ l, κ l Gᶜ = 0)
    (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D (fun r ω => κ (jump (path X ω) r)))
    {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    IdentDistrib (fun ω => backRec (path X ω) (path D ω) x a) (fun ω => fwdRec (path X ω) (path D ω) 0 a) P P ∧
    Recovers P (fun ω => backRec (path X ω) (path D ω) x a) (fun ω => fwdRec (path X ω) (path D ω) x a) ∧
    Recovers P (fun ω => fwdRec (path X ω) (path D ω) x a) fun ω => backRec (path X ω) (path D ω) x a := by
  have : IsMarkovKernel (κ.map N) := Kernel.IsMarkovKernel.map _ mN
  obtain ⟨h1, h2, h3, -⟩ := MoT.Sk33.n33_1 (κ.map N) hp hX (fun r ω => N (D r ω)) (condIndep_nf mN hD) hx ha
  have hin := marks_in hp hX hD mG hG
  have eF := fwd_nf hM hN hin
  have eB := back_nf hM hN hin x a
  refine ⟨?_, recovers_marks hM mN h2 (((measurable_recMap hM).comp_aemeasurable h2.1).congr eB) (fun ω => recMap_back mN _ _ _ _) (eF x a),
    recovers_marks hM mN h3 (((measurable_recMap hM).comp_aemeasurable h3.1).congr (eF x a)) (fun ω => recMap_fwd mN _ _ _ _) eB⟩
  have h4 := h1.comp (measurable_recMap hM)
  exact ⟨h4.aemeasurable_fst.congr eB, h4.aemeasurable_snd.congr (eF 0 a), (Measure.map_congr eB).symm.trans (h4.map_eq.trans (Measure.map_congr (eF 0 a)))⟩

/-- Lemma 33.1, clauses 3 and 4, for the same marks. -/
theorem backwards_nf (mN : Measurable N) (hp : 1 < p ∧ p < 2) (hX : IsPosStable p 1 X P)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D (fun r ω => κ (jump (path X ω) r)))
    {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    ∀ᵐ ω ∂P, Backwards (path X ω) (compPath p (backRec (path X ω) (path D ω) x a).2) x a := by
  have : IsMarkovKernel (κ.map N) := Kernel.IsMarkovKernel.map _ mN
  obtain ⟨-, -, -, h5⟩ := MoT.Sk33.n33_1 (κ.map N) hp hX (fun r ω => N (D r ω)) (condIndep_nf mN hD) hx ha
  refine h5.mono fun ω a5 => ?_
  have a6 : Backwards (path X ω) (compPath p (backRec (path X ω) (path (fun r ω => N (D r ω)) ω) x a).2) x a := a5
  have e1 : backRec (path X ω) (path (fun r ω => N (D r ω)) ω) x a = recMap N (backRec (path X ω) (path D ω) x a) :=
    (recMap_back mN (path X ω) (path D ω) x a).symm
  rw [e1, compPath_recMap mN p] at a6
  exact a6

end NormalForm

/-- The normal form of the disks of the text: measurable, and right on a measurable set which has probability one for every `rootedAt γ l`. -/
theorem disk_nf {γ : ℝ} (hγ : Range γ) : ∃ (N : For.RDisk γ → HField) (G : Set (For.RDisk γ)), Measurable N ∧ MeasurableSet G ∧
    (∀ d ∈ G, For.RDisk.mk γ (N d) = d) ∧ ∀ l, For.rootedAt γ l Gᶜ = 0 := by
  obtain ⟨A, N, mA, mN, -, sA, iA, cA, n1, n2⟩ := S35Z2B.exists_nf hγ
  have mG : MeasurableSet {d | S34J1.diskSet γ A iA d} := mA
  refine ⟨N, _, mN, mG, Quot.ind fun g => n1 g, fun l => ?_⟩
  have hr : Measurable (For.resize γ l) := (S34J1.measurable_resize γ).comp measurable_prodMk_left
  unfold For.rootedAt
  rw [For.diskAt_eq_resize, Measure.map_apply (For.RDisk.measurable_mk γ) mG.compl, Measure.map_apply hr (For.RDisk.measurable_mk γ mG.compl)]
  exact measure_mono_null (fun f hf hfA => hf ((cA _ f).2 hfA)) (ae_iff.1 sA)

theorem hfield_std : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin

/-- **Lemma 33.1 for the quantum disks of the text**: `X` is the stable process of the text, the marks are rooted quantum disks (`RDisk γ`), given
`X` independent, of the prescribed perimeters (`rootedAt γ l`); `x ≥ 0` and `a > 0` are fixed.
1. The backward record of `[x, x+a]` has the law of the forward record of `[0,a]`.
2. The forward and the backward record determine one another.
3. **[almost surely, all jumps]** With `X'` the process of the backward record and `r' = τ_{x+a} - τ_r(0)`: the jump at `r'` has the same size,
   almost every height `h'` becomes `l - h'` and its time is subtracted from `τ_{x+a}`; so are the times of almost all line points.
4. Reading twice gives back the times of first encounter. -/
theorem lemma33_1_disks [IsProbabilityMeasure P] {γ : ℝ} (hγ : Range γ) (hX : IsPosStable (pIdx γ) 1 X P) (D : ℝ≥0 → Ω → For.RDisk γ)
    (hD : CondIndepMarks P (MeasurableSpace.comap (path X) MeasurableSpace.pi) (fun ω => jumps (path X ω)) D
      (fun r ω => For.rootedAt γ (jump (path X ω) r))) {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    IdentDistrib (fun ω => backRec (path X ω) (path D ω) x a) (fun ω => fwdRec (path X ω) (path D ω) 0 a) P P ∧
    Recovers P (fun ω => backRec (path X ω) (path D ω) x a) (fun ω => fwdRec (path X ω) (path D ω) x a) ∧
    Recovers P (fun ω => fwdRec (path X ω) (path D ω) x a) (fun ω => backRec (path X ω) (path D ω) x a) ∧
    ∀ᵐ ω ∂P, let X₀ := path X ω
      let X' := compPath (pIdx γ) (backRec X₀ (path D ω) x a).2
      let S := lineTime X₀ (x + a)
      (∀ r ∈ segJumps X₀ x a, jump X' (S - circleTime X₀ r 0) = jump X₀ r ∧
        (∀ᵐ h' ∂volume.restrict (Ioo 0 (jump X₀ r)), circleTime X' (S - circleTime X₀ r 0) (jump X₀ r - h') = S - circleTime X₀ r h') ∧
        circleTime X' (S - circleTime X₀ r 0) 0 = S - r) ∧
      ∀ᵐ y ∂volume.restrict (Ioo 0 a), lineTime X' (a - y) = S - lineTime X₀ (x + y) := by
  obtain ⟨N, G, mN, mG, hN, hK⟩ := disk_nf hγ
  have := hfield_std
  have hγ' : γ ∈ Ioo 0 2 := ⟨(sq_range hγ).1, hγ.2⟩
  have : IsMarkovKernel (S35J1.diskKer hγ') := inferInstance
  obtain ⟨h1, h2, h3⟩ := records_nf (κ := S35J1.diskKer hγ') mN (For.RDisk.measurable_mk γ) mG hN hK (pIdx_eq hγ).2 hX hD hx ha
  exact ⟨h1, h2, h3, backwards_nf (κ := S35J1.diskKer hγ') mN (pIdx_eq hγ).2 hX hD hx ha⟩

end MoT.Full
