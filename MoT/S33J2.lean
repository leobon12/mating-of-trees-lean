import MoT.S27FO

/-!
# 33.J2: a list with the law of the jumps of a forest (`S33J2.list_law`)

Text: Section 33 (`paper/parts/47-orient.tex`, 290 to 297): "the process `Y` itself is read from the jump list by compensation".
Main theorem `list_law`.

Proof. `compPath` is the Borel function `Phi` (27.F1) of the times and sizes (`compPath_eq`); under `forestLaw` it gives back the path
(`forest_reads`). The times and sizes in the list `N` are Poisson, so the compensated sum is the stable process. The marks: `transfer`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S33J2

open MoT.Zip MoT.Sk33 MoT.Pf.S27_F1

/-! ## The path from the list -/

section Path

variable {S : Type*} [MeasurableSpace S]

/-- Time and size. -/
def ts (q : ℝ≥0 × ℝ × S) : ℝ≥0 × ℝ := (q.1, q.2.1)

theorem measurable_ts : Measurable (ts (S := S)) := measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-- The compensated sum of a list is the function `Phi` of 27.F1 of its times and sizes. -/
theorem compPath_eq (p : ℝ) (N : Measure (ℝ≥0 × ℝ × S)) : compPath p N = fun t => Phi 1 p (N.map ts) t := by
  funext t
  unfold compPath Phi
  congr 1
  funext n
  have hB : MeasurableSet (Iic t ×ˢ Ioi (un n) : Set (ℝ≥0 × ℝ)) := measurableSet_Iic.prod measurableSet_Ioi
  have hs : {q : ℝ≥0 × ℝ × S | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} = ts ⁻¹' (Iic t ×ˢ Ioi (un n)) := rfl
  have hm : MeasurableSet {q : ℝ≥0 × ℝ × S | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1} := hs ▸ measurable_ts hB
  have h1 : ∫ q in {q : ℝ≥0 × ℝ × S | q.1 ≤ t ∧ (1 / 2 : ℝ) ^ n < q.2.1}, q.2.1 ∂N =
      (∫⁻ x in Iic t ×ˢ Ioi (un n), ENNReal.ofReal x.2 ∂N.map ts).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae, setLIntegral_map hB measurable_size measurable_ts]
    · rfl
    · filter_upwards [ae_restrict_mem hm] with q hq
      exact ((un_pos n).trans hq.2).le
    · exact (measurable_fst.comp measurable_snd).aestronglyMeasurable
  rw [h1]
  unfold Sn mm un
  rw [one_mul]

theorem measurable_compPath (p : ℝ) : Measurable (compPath p : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ) := by
  have e : (compPath p : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ) = fun N t => Phi 1 p (N.map ts) t := funext (compPath_eq p)
  rw [e]
  exact measurable_pi_iff.2 fun t => (measurable_Phi 1 p t).comp (Measure.measurable_map _ measurable_ts)

theorem map_markMeasure {T : Type*} [MeasurableSpace T] (J : Set ℝ≥0) (m : ℝ≥0 → ℝ × T) :
    (Lev.markMeasure J m).map ts = Lev.markMeasure J fun u => (m u).1 := by
  unfold Lev.markMeasure
  rw [Measure.map_sum measurable_ts.aemeasurable]
  congr 1
  funext u
  rw [Measure.map_dirac' measurable_ts]
  rfl

end Path

/-! ## The stable process -/

theorem posStable_congr {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {p c : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hX : Lev.IsPosStable p c X P)
    (h : ∀ᵐ ω ∂P, Lev.path X ω = Lev.path Y ω) : Lev.IsPosStable p c Y P := by
  have ht : ∀ t, X t =ᵐ[P] Y t := fun t => h.mono fun ω h => congrFun h t
  have hYm : ∀ t, AEMeasurable (Y t) P := fun t => (hX.meas t).congr (ht t)
  refine ⟨⟨hYm, ?_, fun n s hs => (hX.indep n s hs).congr fun i => (ht _).sub (ht _), fun s t hst => ?_, ?_⟩, fun t l hl => ?_⟩
  · filter_upwards [hX.zero, ht 0] with ω h1 h2
    rw [← h2, h1]
  · have h1 : IdentDistrib (fun ω => Y t ω - Y s ω) (fun ω => X t ω - X s ω) P P :=
      IdentDistrib.of_ae_eq ((hYm t).sub (hYm s)) ((ht t).symm.sub (ht s).symm)
    exact h1.trans ((hX.stat s t hst).trans (IdentDistrib.of_ae_eq (hX.meas _) (ht _)))
  · filter_upwards [hX.cadlag, h] with ω h1 h2
    exact h2 ▸ h1
  · rw [← hX.laplace t l hl]
    exact integral_congr_ae ((ht t).mono fun ω h => by simp only [h])

variable {γ : ℝ} {e : Side}

/-- Almost surely the path of a forest is the compensated sum of its list. -/
theorem forest_reads (hγ : Range γ) :
    ∀ᵐ F ∂For.forestLaw γ e, Reads (compPath (pIdx γ)) F.path F.disk (encList F) := by
  have hX := MoT.S27FO.path_isPosStable (s := e) hγ
  obtain ⟨N₀, -, -, h⟩ := stable_jumps hX (For.index_range hγ) one_pos
  filter_upwards [h] with F ⟨h1, _, h3, h4⟩
  refine ⟨h1, ?_, rfl⟩
  rw [compPath_eq, encList, map_markMeasure]
  exact h3.trans (by rw [h4]; rfl)

/-- The times and sizes of the list of a forest are Poisson. -/
theorem forest_poisson (hγ : Range γ) :
    Lev.IsPoisson (fun F : For.Forest γ e => (encList F).map ts) (IntSt 1 (pIdx γ)) (For.forestLaw γ e) := by
  have hX := MoT.S27FO.path_isPosStable (s := e) hγ
  obtain ⟨N₀, h0, h2, h⟩ := stable_jumps hX (For.index_range hγ) one_pos
  refine MoT.POIA.of_identDistrib h2 (IdentDistrib.of_ae_eq h0.aemeasurable (h.mono fun F h => ?_))
  show N₀ F = (encList F).map ts
  rw [encList, map_markMeasure]
  exact h.2.2.2

/-- The compensated sum of a list with the law of the list of a forest is the stable process. -/
theorem comp_stable (hγ : Range γ) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Measure (ℝ≥0 × ℝ × For.RDisk γ)} (hN : IdentDistrib N (fun F : For.Forest γ e => encList F) P (For.forestLaw γ e)) :
    Lev.IsPosStable (pIdx γ) 1 (fun u ω => compPath (pIdx γ) (N ω) u) P := by
  have hm := Measure.measurable_map _ (measurable_ts (S := For.RDisk γ))
  have h1 := MoT.POIA.of_identDistrib (forest_poisson (e := e) hγ) (hN.comp hm).symm
  have h2 := hN.aemeasurable_fst.ae_eq_mk
  have h3 := MoT.POIA.of_identDistrib h1 (IdentDistrib.of_ae_eq (hm.comp_aemeasurable hN.aemeasurable_fst) (h2.fun_comp fun M => M.map ts))
  refine posStable_congr (posStable_Phi h3 (hm.comp hN.aemeasurable_fst.measurable_mk) one_pos (For.index_range hγ)) ?_
  filter_upwards [h2] with ω h
  funext t
  show Phi 1 (pIdx γ) ((hN.aemeasurable_fst.mk N ω).map ts) t = compPath (pIdx γ) (N ω) t
  rw [← h, compPath_eq]

/-! ## The disks -/

/-- The law of the rooted disk is a Borel function of its perimeter. -/
theorem rootedAt_meas (γ : ℝ) (A : Set (For.RDisk γ)) (hA : MeasurableSet A) :
    ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ ∀ l, 0 < l → g l = For.rootedAt γ l A := by
  have hs := S04C3.meas_give (S04C3.meas_perimeter γ) (γ / 2)
  have hB := hs (For.RDisk.measurable_mk γ hA)
  set μ : Measure HField := IGBlueprint.normalize (weight ((fieldSample hWin latH).map fun p => beadOf γ (wedgeDrift γ 2) 2 (p, 0))
    fun h => perimeter γ h ^ (2 * wedgeDrift γ 2 / γ)) with hμ
  have hf : SFinite μ := by
    rw [hμ]
    unfold IGBlueprint.normalize weight
    infer_instance
  refine ⟨fun l => μ (Prod.mk l ⁻¹' _), measurable_measure_prodMk_left hB, fun l _ => ?_⟩
  have hl : Measurable fun h : HField => S04C3.give (perimeter γ) (γ / 2) (l, h) := hs.comp measurable_prodMk_left
  rw [For.rootedAt, Measure.map_apply (For.RDisk.measurable_mk γ) hA, diskAt, S04C3.withSize_eq,
    Measure.map_apply hl (For.RDisk.measurable_mk γ hA)]
  rfl

/-- **33.J2, a list with the law of the jumps of a forest.** If a random list `N` has the law of `encList`, then `-Y`,
`Y = downPath γ N`, is the stable process, and whatever marks `m` describe the list, they are, given the path, independent rooted disks
of the perimeters given by the jumps. -/
theorem list_law (hγ : Range γ) (e : Side) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (N : Ω → Measure (ℝ≥0 × ℝ × For.RDisk γ)) (hN : IdentDistrib N (fun F : For.Forest γ e => encList F) P (For.forestLaw γ e)) :
    let Y := fun (u : ℝ≥0) ω => downPath γ (N ω) u
    Lev.IsPosStable (pIdx γ) 1 (fun u ω => -Y u ω) P ∧
    ∀ m : ℝ≥0 → Ω → For.RDisk γ,
      (∀ᵐ ω ∂P, N ω = Lev.markMeasure {u | Lev.jump (Lev.path Y ω) u < 0} fun u => (-Lev.jump (Lev.path Y ω) u, m u ω)) →
      Lev.CondIndepMarks P (MeasurableSpace.comap (Lev.path Y) MeasurableSpace.pi) (fun ω => {u | Lev.jump (Lev.path Y ω) u < 0}) m
        (fun u ω => For.rootedAt γ (-Lev.jump (Lev.path Y ω) u)) := by
  intro Y
  have hst := comp_stable hγ hN
  have hneg : (fun u ω => -Y u ω) = fun u ω => compPath (pIdx γ) (N ω) u := by
    funext u ω
    exact neg_neg _
  refine ⟨hneg ▸ hst, fun m hm => ?_⟩
  set x : Ω → ℝ≥0 → ℝ := fun ω => compPath (pIdx γ) (N ω) with hx
  have hj : ∀ ω u, Lev.jump (Lev.path Y ω) u = -Lev.jump (x ω) u := fun ω u => jump_neg (x ω) u
  have hσ : MeasurableSpace.comap (Lev.path Y) MeasurableSpace.pi = MeasurableSpace.comap x MeasurableSpace.pi := by
    have mn : Measurable fun y : ℝ≥0 → ℝ => fun u => -y u := measurable_pi_iff.2 fun u => (measurable_pi_apply u).neg
    refine le_antisymm ?_ ?_
    · exact measurable_iff_comap_le.1 (mn.comp (comap_measurable x))
    · have e1 : x = (fun y : ℝ≥0 → ℝ => fun u => -y u) ∘ Lev.path Y := by
        funext ω u
        exact (neg_neg _).symm
      exact measurable_iff_comap_le.1 (e1 ▸ mn.comp (comap_measurable (Lev.path Y)))
  simp only [hj, neg_neg, neg_lt_zero] at hm ⊢
  rw [hσ]
  refine transfer (x' := For.Forest.path) (m' := fun r F => F.disk r) hN (measurable_compPath (pIdx γ)) ?_ (forest_reads hγ) (rootedAt_meas γ)
    (MoT.S27FO.disk_condIndep hγ)
  filter_upwards [hst.cadlag, hm] with ω h1 h2
  exact ⟨h1, rfl, h2⟩

end MoT.S33J2
