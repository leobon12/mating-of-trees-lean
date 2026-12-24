import MoT.S33J2B
import MoT.S33P3AA
import MoT.S33P3AD

/-!
# Two obligations on the law of a forest

Main theorems, exactly the types of `ForOpen.lean`:
* `S27FO.path_isPosStable`: under `forestLaw` the path is the stable process with `E e^{-λX_t} = e^{tλ^p}`, `p = 4/γ²`;
* `S27FO.disk_condIndep`: given the path, the disks at the jumps are independent with the laws `rootedAt γ` of the sizes of the jumps.

Both hold for the list of jumps (`S27FO.l1_path`, `S27FO.l1_hasMarks`, parts A to C) and are carried to the forest by `toForest`. The σ-algebra of `Forest`
sees the disks only through the point measure of the pairs (time, disk), whose times are dense. The event "the disk at the time `V` lies in `A`" is
an event of this measure because the size of the jump is the perimeter of its disk (`ae_fit`); this is the only use of the lengths of the disks.

Others stand behind `S33P3A.ae_fine` (24.5) and `GEN.isProb_diskSeed` (Section 3).
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology IGBlueprint
open scoped NNReal ENNReal Real Classical

namespace MoT.S27FO

open MoT.For MoT.Pf.S27_F1

variable {γ : ℝ} {s : Side}

/-! ## The path -/

/-- A process on the target of a map is stable if it is on the source. -/
theorem posStable_of_map {Ω Z : Type} [MeasurableSpace Ω] [MeasurableSpace Z] {P : Measure Ω} {f : Ω → Z} (hf : AEMeasurable f P) {p c : ℝ}
    {X : ℝ≥0 → Z → ℝ} (hm : ∀ t, Measurable (X t)) (hc : MeasurableSet {z | IsCadlag (Lev.path X z)})
    (h : Lev.IsPosStable p c (fun t ω => X t (f ω)) P) : Lev.IsPosStable p c X (P.map f) := by
  have hmap : ∀ {B : Type} [MeasurableSpace B] {g : Z → B}, Measurable g → (P.map f).map g = P.map fun ω => g (f ω) :=
    fun hg => AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hf
  have : IsProbabilityMeasure P := ⟨by
    have := h.laplace 0 0 le_rfl
    simp only [neg_zero, zero_mul, Real.exp_zero, integral_const, smul_eq_mul, mul_one, NNReal.coe_zero, mul_zero] at this
    exact (ENNReal.toReal_eq_one_iff _).1 this⟩
  refine { meas := fun t => (hm t).aemeasurable, zero := ?_, indep := fun n t ht => ?_, stat := fun s t hst => ?_, cadlag := ?_, laplace := fun t l hl => ?_ }
  · exact (ae_map_iff hf (hm 0 (measurableSet_singleton 0))).2 h.zero
  · have h1 := h.indep n t ht
    have h2 : ∀ i : Fin n, Measurable fun z => X (t i.succ) z - X (t i.castSucc) z := fun i => (hm _).sub (hm _)
    have : IsProbabilityMeasure (P.map f) := (Measure.isProbabilityMeasure_map_iff hf).2 this
    refine (iIndepFun_iff_map_fun_eq_pi_map fun i => (h2 i).aemeasurable).2 ?_
    rw [hmap (measurable_pi_iff.2 h2)]
    refine ((iIndepFun_iff_map_fun_eq_pi_map (f := fun (i : Fin n) ω => X (t i.succ) (f ω) - X (t i.castSucc) (f ω))
      fun i => (h2 i).comp_aemeasurable hf).1 h1).trans ?_
    exact congrArg Measure.pi (funext fun i => (hmap (h2 i)).symm)
  · refine ⟨((hm t).sub (hm s)).aemeasurable, (hm _).aemeasurable, ?_⟩
    exact (hmap (g := fun z => X t z - X s z) ((hm t).sub (hm s))).trans ((h.stat s t hst).map_eq.trans (hmap (hm _)).symm)
  · exact (ae_map_iff hf hc).2 h.cadlag
  · rw [← h.laplace t l hl, integral_map hf]
    exact (((hm t).const_mul _).exp).aestronglyMeasurable

/-- **The path of a forest is the stable process**. -/
theorem path_isPosStable : ∀ {γ : ℝ} {s : Side} (hγ : γ ∈ Ioo (√2) 2),
    Lev.IsPosStable (4 / γ ^ 2) 1 (fun t (F : Forest γ s) => F.path t) (forestLaw γ s) := by
  intro γ s hγ
  exact posStable_of_map (MoT.Pf.S27_L1.aemeasurable_toForest hγ) S33P3A.measurable_path S33P3A.measurableSet_cad (l1_path hγ).2

/-! ## The size of a jump is read from its disk -/

/-- Almost every list gives a forest whose jumps have the perimeters of their disks as sizes (the proof of `S33P3A.ae_fit`, which rests on the
open forms of `S27FO.l1_path` and `S27FO.l1_hasMarks`, from the proved ones). -/
theorem ae_fit (hγ : γ ∈ Ioo (√2) 2) (s : Side) {R : RDisk γ → ℝ≥0∞}
    (hR : ∀ g, (∀ a b, 0 < a → rootLen γ (chg γ hWin (affChart a b) g) univ = rootLen γ g univ) → R (RDisk.mk γ g) = rootLen γ g univ) :
    ∀ᵐ r ∂rawForest γ, S33P3A.Fit R (toForest γ s r) := by
  have hX := (l1_path hγ).2
  have : StandardBorelSpace HField := LQGMetric.standardBorelSpace_distOn hWin
  obtain ⟨K, hKM, D, hK, hD, hdisk⟩ := l1_hasMarks hγ
  have hN := f1_marked_poisson (index_range hγ) hX hD
  have hB := (S33P3A.measurable_fine γ).compl
  have hf : Measurable ((S33P3A.fine γ)ᶜ.indicator (1 : ℝ≥0 × ℝ × HField → ℝ≥0∞)) := measurable_one.indicator hB
  have h0 := POIA.lintegral_lintegral hN hf
  rw [lintegral_indicator_one hB, show (Lev.leb.prod (Sec27.levyUp (4 / γ ^ 2) ⊗ₘ K)) (S33P3A.fine γ)ᶜ = 0 from S33P3A.ae_fine hγ K hK,
    lintegral_eq_zero_iff' (POIA.aemeasurable_lintegral hN hf)] at h0
  filter_upwards [h0, hX.cadlag, hdisk] with r h1 h2 h3
  refine ⟨h2, fun v hv => ?_⟩
  have h4 : (Lev.markMeasure (Lev.jumps (rawPath (4 / γ ^ 2) r)) fun v => (Lev.jump (rawPath (4 / γ ^ 2) r) v, D v r)) (S33P3A.fine γ)ᶜ = 0 := by
    rw [← lintegral_indicator_one hB]; exact h1
  obtain ⟨h7, h8⟩ := not_notMem.1 ((S33P3A.marks_zero hB).1 h4 v hv)
  have h9 : R ((toForest γ s r).disk v) = ENNReal.ofReal (Lev.jump (rawPath (4 / γ ^ 2) r) v) := by
    rw [h3 v hv s, ← h8]
    refine hR _ fun a b ha => ?_
    rw [(S33P1.root_aff (S33P1.range_mem hγ) h7.ev b ha).2, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]
  rw [h9]
  exact (ENNReal.toReal_ofReal (le_of_lt (show 0 < Lev.jump (rawPath (4 / γ ^ 2) r) v from hv))).symm

/-! ## The disks -/

section List

variable {S : Type} [MeasurableSpace S]

/-- Time and size of a marked jump. -/
def ts (q : ℝ≥0 × ℝ × S) : ℝ≥0 × ℝ := (q.1, q.2.1)

theorem measurable_ts : Measurable (ts (S := S)) := measurable_fst.prodMk measurable_snd.fst

/-- The path of a list of marked jumps: the compensated sum. -/
def sumPath (p : ℝ) (N : Measure (ℝ≥0 × ℝ × S)) (t : ℝ≥0) : ℝ := Phi 1 p (N.map ts) t

theorem measurable_sumPath (p : ℝ) : Measurable (sumPath p : Measure (ℝ≥0 × ℝ × S) → ℝ≥0 → ℝ) :=
  measurable_pi_iff.2 fun t => (measurable_Phi 1 p t).comp (Measure.measurable_map _ measurable_ts)

theorem map_marks {T : Type} [MeasurableSpace T] {f : ℝ≥0 × S → T} (hf : Measurable f) (J : Set ℝ≥0) (m : ℝ≥0 → S) :
    (Lev.markMeasure J m).map f = Measure.sum fun v : J => Measure.dirac (f (v, m v)) := by
  unfold Lev.markMeasure
  rw [Measure.map_sum hf.aemeasurable]
  exact congrArg _ (funext fun v => Measure.map_dirac' hf _)

theorem map_ts (J : Set ℝ≥0) (m : ℝ≥0 → ℝ × S) : (Lev.markMeasure J m).map ts = Lev.markMeasure J fun v => (m v).1 :=
  map_marks measurable_ts J m

end List

theorem disk_condIndep : ∀ {γ : ℝ} {s : Side} (hγ : γ ∈ Ioo (√2) 2),
    Lev.CondIndepMarks (forestLaw γ s) (MeasurableSpace.comap Forest.path MeasurableSpace.pi) (fun F => Lev.jumps F.path)
      (fun r F => F.disk r) (fun r F => rootedAt γ (Lev.jump F.path r)) := by
  intro γ s hγ
  have hγ' := range_mem hγ
  have hT := MoT.Pf.S27_L1.aemeasurable_toForest (s := s) hγ
  obtain ⟨R, hR, hR'⟩ := S33P3A.exists_perim γ
  have hfit : ∀ᵐ F ∂forestLaw γ s, S33P3A.Fit R F := (ae_map_iff hT (S33P3A.exists_circles hR).1).2 (ae_fit hγ s hR')
  -- the list of a forest, with the sizes read from the disks
  have hg : Measurable fun q : ℝ≥0 × RDisk γ => (q.1, (R q.2).toReal, q.2) :=
    measurable_fst.prodMk ((hR.comp measurable_snd).ennreal_toReal.prodMk measurable_snd)
  let N : Forest γ s → Measure (ℝ≥0 × ℝ × RDisk γ) := fun F =>
    (Lev.markMeasure (Lev.jumps F.path) F.disk).map fun q => (q.1, (R q.2).toReal, q.2)
  have hN : Measurable N := (Measure.measurable_map _ hg).comp S33P3A.measurable_marks
  obtain ⟨N₀, -, -, hst⟩ := stable_jumps (path_isPosStable (s := s) hγ) (index_range hγ) one_pos
  have hx : ∀ᵐ F ∂forestLaw γ s, S33J2.Reads (sumPath (4 / γ ^ 2)) F.path F.disk (N F) := by
    filter_upwards [hfit, hst] with F H h
    have e : N F = Lev.markMeasure (Lev.jumps F.path) fun u => (Lev.jump F.path u, F.disk u) := by
      show (Lev.markMeasure (Lev.jumps F.path) F.disk).map _ = _
      rw [map_marks hg]
      exact congrArg _ (funext fun v => by simp only [H.2 v v.2])
    refine ⟨H.1, ?_, e⟩
    have h1 : F.path = fun t => Phi 1 (4 / γ ^ 2) (N₀ F) t := h.2.2.1
    have h2 : N₀ F = Lev.markMeasure (Lev.jumps F.path) (Lev.jump F.path) := h.2.2.2
    funext t
    show F.path t = Phi 1 (4 / γ ^ 2) ((N F).map ts) t
    rw [e, map_ts, ← h2]
    exact congrFun h1 t
  -- the marks of the list of jumps
  have hraw : Lev.CondIndepMarks (rawForest γ) (MeasurableSpace.comap (fun r => (toForest γ s r).path) MeasurableSpace.pi)
      (fun r => Lev.jumps (toForest γ s r).path) (fun v r => (toForest γ s r).disk v) fun v r => rootedAt γ (Lev.jump (toForest γ s r).path v) := by
    intro n V hV hVJ hVi G hG A hA
    have hB : ∀ i, MeasurableSet (RDisk.mk γ ⁻¹' A i) := fun i => RDisk.measurable_mk γ (hA i)
    have h1 := marks hγ n V hV hVJ hVi G hG (fun i => RDisk.mk γ ⁻¹' A i) hB
    refine Eq.trans (measure_congr ?_) (h1.trans (lintegral_congr fun r => Finset.prod_congr rfl fun i _ => ?_))
    · filter_upwards [regular hγ, hVJ] with r H hj
      refine propext (and_congr Iff.rfl (forall_congr' fun i => ?_))
      show (toForest γ s r).disk (V i r) ∈ A i ↔ RDisk.mk γ (disk (V i r) r) ∈ A i
      rw [Reg.toForest_disk H (hj i)]
    · exact (Measure.map_apply (RDisk.measurable_mk γ) (hA i)).symm
  have hκ : ∀ A : Set (RDisk γ), MeasurableSet A → ∃ g : ℝ → ℝ≥0∞, Measurable g ∧ ∀ l, 0 < l → g l = rootedAt γ l A := fun A hA =>
    ⟨fun l => fieldKer hγ' l (RDisk.mk γ ⁻¹' A), (fieldKer hγ').measurable_coe (RDisk.measurable_mk γ hA),
      fun l _ => (Measure.map_apply (RDisk.measurable_mk γ) hA).symm⟩
  refine S33J2.transfer (m := fun v F => F.disk v) (x := Forest.path) (N := N) (N' := fun r => N (toForest γ s r))
    ⟨hN.aemeasurable, hN.comp_aemeasurable hT, ?_⟩ (measurable_sumPath (4 / γ ^ 2)) hx (ae_of_ae_map hT hx) hκ hraw
  exact AEMeasurable.map_map_of_aemeasurable hN.aemeasurable hT

end MoT.S27FO
