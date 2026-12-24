/-
Measurability of a measure which is read on a family of open intervals.

The family is given by a measurable relation between the sample and a parameter in a standard Borel space. The open set
covered by the intervals is in general not a Borel function of the sample, so the measure is obtained through the
projection theorem: a projection of a measurable set is measurable up to null sets.
-/
import InteractingSLE.Foundations.Measure.AnalyticUniversal
import Mathlib.MeasureTheory.Function.Floor

set_option autoImplicit false
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical

namespace MoT.Pf.S18_N7m

/-! ### Projections -/

theorem exists_code {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] {E : Set (X × Y)} (hE : MeasurableSet E) :
    ∃ (φ : X → ℕ → ℕ) (E' : Set ((ℕ → ℕ) × Y)),
      Measurable φ ∧ MeasurableSet E' ∧ E = Prod.map φ id ⁻¹' E' := by
  induction E, hE using MeasurableSpace.induction_on_inter generateFrom_prod.symm isPiSystem_prod with
  | empty => exact ⟨fun _ _ => 0, ∅, measurable_const, MeasurableSet.empty, by simp⟩
  | basic s hs =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hs
    refine ⟨fun x _ => if x ∈ a then 1 else 0, {p | p.1 0 = 1 ∧ p.2 ∈ b}, ?_, ?_, ?_⟩
    · exact measurable_pi_iff.2 fun _ => Measurable.ite ha measurable_const measurable_const
    · have h1 : Measurable fun p : (ℕ → ℕ) × Y => p.1 0 := (measurable_pi_apply 0).comp measurable_fst
      exact (h1 (measurableSet_singleton 1)).inter (measurable_snd hb)
    · ext ⟨x, y⟩
      by_cases h : x ∈ a <;> simp [Prod.map, h]
  | compl t _ ih =>
    obtain ⟨φ, E', hφ, hE', rfl⟩ := ih
    exact ⟨φ, E'ᶜ, hφ, hE'.compl, rfl⟩
  | iUnion f _ _ ih =>
    choose φ E' hφ hE' he using ih
    set Φ : X → ℕ → ℕ := fun x m => φ (Nat.unpair m).1 x (Nat.unpair m).2
    set ψ : ℕ → (ℕ → ℕ) → ℕ → ℕ := fun n b k => b (Nat.pair n k)
    have hψ : ∀ n x, ψ n (Φ x) = φ n x := fun n x => by
      funext k
      simp [ψ, Φ, Nat.unpair_pair]
    refine ⟨Φ, ⋃ n, Prod.map (ψ n) id ⁻¹' E' n, ?_, ?_, ?_⟩
    · exact measurable_pi_iff.2 fun m => (measurable_pi_apply _).comp (hφ _)
    · refine MeasurableSet.iUnion fun n => ?_
      exact ((measurable_pi_iff.2 fun k => measurable_pi_apply _).prodMap measurable_id) (hE' n)
    · rw [preimage_iUnion]
      refine iUnion_congr fun n => ?_
      rw [he n]
      ext ⟨x, y⟩
      simp [Prod.map, hψ]

/-- A projection of a measurable set is measurable up to null sets. -/
theorem nullMeasurableSet_proj {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] [StandardBorelSpace Y]
    (μ : Measure X) [SFinite μ] {E : Set (X × Y)} (hE : MeasurableSet E) :
    NullMeasurableSet {x | ∃ y, (x, y) ∈ E} μ := by
  obtain ⟨φ, E', hφ, hE', rfl⟩ := exists_code hE
  let := upgradeStandardBorel Y
  have ha : AnalyticSet (Prod.fst '' E') := hE'.analyticSet.image_of_continuous continuous_fst
  have h := InteractingSLE.analyticSet_nullMeasurableSet_of_sFinite ha (μ.map φ)
  have e : {x | ∃ y, (x, y) ∈ Prod.map φ id ⁻¹' E'} = φ ⁻¹' (Prod.fst '' E') := by
    ext x
    simp [Prod.map]
  rw [e]
  exact h.preimage ⟨hφ, Measure.AbsolutelyContinuous.rfl⟩

/-! ### Kernels -/

/-- A measurable family of measures which are finite on the members of a countable cover is an s-finite kernel. -/
theorem sfinite_of_cover {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T] (m : Z → Measure T)
    (hm : Measurable m) (K : ℕ → Set T) (hK : ∀ n, MeasurableSet (K n)) (hfin : ∀ z n, m z (K n) < ⊤)
    (hcov : ∀ z, m z (⋃ n, K n)ᶜ = 0) : IsSFiniteKernel (⟨m, hm⟩ : Kernel Z T) := by
  set D : ℕ → Set T := disjointed K
  have hD : ∀ n, MeasurableSet (D n) := fun n => MeasurableSet.disjointed hK n
  have hDfin : ∀ z n, m z (D n) < ⊤ := fun z n => (measure_mono (disjointed_subset K n)).trans_lt (hfin z n)
  have hmD : ∀ n, Measurable fun z => m z (D n) := fun n => (Measure.measurable_coe (hD n)).comp hm
  set S : ℕ → ℕ → Set Z := fun n j => {z | ⌊(m z (D n)).toReal⌋₊ = j}
  have hS : ∀ n j, MeasurableSet (S n j) := fun n j =>
    (Nat.measurable_floor.comp (Measurable.ennreal_toReal (hmD n))) (measurableSet_singleton j)
  have hmr : ∀ n, Measurable fun z => (m z).restrict (D n) := fun n =>
    Measure.measurable_of_measurable_coe _ fun B hB => by
      simp only [Measure.restrict_apply hB]
      exact (Measure.measurable_coe (hB.inter (hD n))).comp hm
  set κ : ℕ × ℕ → Kernel Z T := fun p =>
    ⟨fun z => if z ∈ S p.1 p.2 then (m z).restrict (D p.1) else 0,
      Measurable.ite (hS p.1 p.2) (hmr p.1) measurable_const⟩
  have hfinκ : ∀ p, IsFiniteKernel (κ p) := fun p => by
    refine ⟨⟨(p.2 : ℝ≥0∞) + 1, by finiteness, fun z => ?_⟩⟩
    change (if z ∈ S p.1 p.2 then (m z).restrict (D p.1) else 0) univ ≤ _
    split_ifs with h
    · rw [Measure.restrict_apply_univ]
      have h1 : (m z (D p.1)).toReal < p.2 + 1 := by
        rw [← h]
        exact Nat.lt_floor_add_one _
      rw [← ENNReal.ofReal_toReal (hDfin z p.1).ne]
      refine (ENNReal.ofReal_le_ofReal h1.le).trans_eq ?_
      rw [ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    · simp
  refine ⟨⟨fun n => κ (Nat.unpair n), fun n => hfinκ _, ?_⟩⟩
  refine Kernel.ext fun z => ?_
  refine Measure.ext fun B hB => ?_
  change m z B = (Kernel.sum fun n => κ (Nat.unpair n)) z B
  rw [Kernel.sum_apply' _ _ hB]
  have e1 : ∑' n, (κ (Nat.unpair n)) z B = ∑' p : ℕ × ℕ, κ p z B :=
    Nat.pairEquiv.symm.tsum_eq fun p => κ p z B
  rw [e1, ENNReal.tsum_prod']
  have e2 : ∀ n, ∑' j, κ (n, j) z B = m z (B ∩ D n) := fun n => by
    rw [tsum_eq_single ⌊(m z (D n)).toReal⌋₊]
    · change (if z ∈ S n _ then (m z).restrict (D n) else 0) B = _
      have : z ∈ S n ⌊(m z (D n)).toReal⌋₊ := rfl
      rw [if_pos this, Measure.restrict_apply hB]
    · intro j hj
      change (if z ∈ S n j then (m z).restrict (D n) else 0) B = 0
      have : z ∉ S n j := fun h => hj h.symm
      rw [if_neg this]
      simp
  rw [tsum_congr e2, ← measure_iUnion (fun i j hij => ?_) fun n => hB.inter (hD n), ← inter_iUnion,
    iUnion_disjointed]
  · have h0 := hcov z
    exact (measure_inter_conull h0).symm
  · exact (disjoint_disjointed K hij).mono inter_subset_right inter_subset_right

/-- An s-finite kernel pushed by a map which depends measurably on the parameter. -/
theorem exists_kernel_map {Z T : Type*} [MeasurableSpace Z] [MeasurableSpace T] (κ : Kernel Z T)
    [IsSFiniteKernel κ] (u : Z → T → T) (hu : Measurable fun p : Z × T => u p.1 p.2) :
    ∃ κ' : Kernel Z T, IsSFiniteKernel κ' ∧ ∀ z, κ' z = (κ z).map (u z) := by
  have huz : ∀ z, Measurable (u z) := fun z => hu.comp measurable_prodMk_left
  have key : ∀ (η : Kernel Z T) [IsSFiniteKernel η], Measurable fun z => (η z).map (u z) := fun η _ => by
    refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    have : (fun z => (η z).map (u z) B) = fun z => η z (Prod.mk z ⁻¹' ((fun p : Z × T => u p.1 p.2) ⁻¹' B)) := by
      funext z
      rw [Measure.map_apply (huz z) hB]
      rfl
    rw [this]
    exact Kernel.measurable_kernel_prodMk_left (hu hB)
  refine ⟨⟨fun z => (κ z).map (u z), key κ⟩, ?_, fun z => rfl⟩
  set η : ℕ → Kernel Z T := fun n => ⟨fun z => (κ.seq n z).map (u z), key _⟩
  have hfin : ∀ n, IsFiniteKernel (η n) := fun n => by
    obtain ⟨C, hC, h⟩ := (κ.isFiniteKernel_seq n).exists_univ_le
    refine ⟨⟨C, hC, fun z => ?_⟩⟩
    change (κ.seq n z).map (u z) univ ≤ C
    rw [Measure.map_apply (huz z) MeasurableSet.univ, preimage_univ]
    exact h z
  refine ⟨⟨η, hfin, ?_⟩⟩
  refine Kernel.ext fun z => ?_
  refine Measure.ext fun B hB => ?_
  change (κ z).map (u z) B = (Kernel.sum η) z B
  rw [Kernel.sum_apply' _ _ hB, Measure.map_apply (huz z) hB]
  conv_lhs => rw [← κ.kernel_sum_seq]
  rw [Kernel.sum_apply' _ _ (huz z hB)]
  exact tsum_congr fun n => (Measure.map_apply (huz z) hB).symm

/-! ### A measure read on a family of open intervals -/

section Cover

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (E : Set (X × Y)) (lo hi : Y → ℝ)

/-- The open set covered by the intervals of the parameters of `x`. -/
def covered (x : X) : Set ℝ := ⋃ y ∈ {y | (x, y) ∈ E}, Ioo (lo y) (hi y)

theorem isOpen_covered (x : X) : IsOpen (covered E lo hi x) := isOpen_biUnion fun _ _ => isOpen_Ioo

/-- A compact interval lies in finitely many of the intervals, with a margin. -/
def Margin {N : ℕ} (p q : ℚ) (ys : Fin N → Y) : Prop :=
  ∃ n : ℕ, ∀ t : ℚ, t ∈ Icc p q → ∃ k, lo (ys k) + 1 / (n + 1) ≤ t ∧ (t : ℝ) ≤ hi (ys k) - 1 / (n + 1)

theorem measurableSet_margin {N : ℕ} (p q : ℚ) (hlo : Measurable lo) (hhi : Measurable hi) :
    MeasurableSet {ys : Fin N → Y | Margin lo hi p q ys} := by
  unfold Margin
  simp only [setOf_exists, setOf_forall]
  refine MeasurableSet.iUnion fun n => MeasurableSet.iInter fun t => MeasurableSet.iInter fun _ =>
    MeasurableSet.iUnion fun k => ?_
  exact (measurableSet_le ((hlo.comp (measurable_pi_apply k)).add measurable_const) measurable_const).inter
    (measurableSet_le measurable_const ((hhi.comp (measurable_pi_apply k)).sub measurable_const))

theorem margin_sub {N : ℕ} {p q : ℚ} (hpq : p ≤ q) {ys : Fin N → Y} (h : Margin lo hi p q ys) :
    ∃ n : ℕ, Icc (p : ℝ) q ⊆ ⋃ k, Icc (lo (ys k) + 1 / (n + 1)) (hi (ys k) - 1 / (n + 1)) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun t ht => ?_⟩
  have hcl : IsClosed (⋃ k, Icc (lo (ys k) + 1 / (n + 1)) (hi (ys k) - 1 / (n + 1))) :=
    isClosed_iUnion_of_finite fun _ => isClosed_Icc
  have hQ : ∀ s : ℚ, s ∈ Icc p q → (s : ℝ) ∈ ⋃ k, Icc (lo (ys k) + 1 / (n + 1)) (hi (ys k) - 1 / (n + 1)) := by
    intro s hs
    obtain ⟨k, hk⟩ := hn s hs
    exact mem_iUnion.2 ⟨k, hk⟩
  rcases hpq.eq_or_lt with rfl | hlt
  · have : t = p := le_antisymm ht.2 ht.1
    rw [this]
    exact hQ p ⟨le_rfl, le_rfl⟩
  · have hlt' : (p : ℝ) < q := by exact_mod_cast hlt
    have hd : Ioo (p : ℝ) q ⊆ closure (Ioo (p : ℝ) q ∩ range ((↑) : ℚ → ℝ)) :=
      Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo
    have h1 : Ioo (p : ℝ) q ⊆ ⋃ k, Icc (lo (ys k) + 1 / (n + 1)) (hi (ys k) - 1 / (n + 1)) := by
      refine hd.trans (closure_minimal ?_ hcl)
      rintro _ ⟨hs, s, rfl⟩
      exact hQ s ⟨by exact_mod_cast hs.1.le, by exact_mod_cast hs.2.le⟩
    have h2 := closure_minimal h1 hcl
    rw [closure_Ioo hlt'.ne] at h2
    exact h2 ht

theorem sub_iff_margin {x : X} {p q : ℚ} (hpq : p ≤ q) :
    Icc (p : ℝ) q ⊆ covered E lo hi x ↔
      ∃ N, ∃ ys : Fin N → Y, (∀ k, (x, ys k) ∈ E) ∧ Margin lo hi p q ys := by
  constructor
  · intro h
    have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
    have key : ∀ t : Icc (p : ℝ) q, ∃ y, ∃ n : ℕ,
        (x, y) ∈ E ∧ (t : ℝ) ∈ Ioo (lo y + 1 / (n + 1)) (hi y - 1 / (n + 1)) := by
      intro t
      obtain ⟨y, hy, hty⟩ := mem_iUnion₂.1 (h t.2)
      have hpos : 0 < min ((t : ℝ) - lo y) (hi y - t) := lt_min (by linarith [hty.1]) (by linarith [hty.2])
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine ⟨y, n, hy, ?_, ?_⟩
      · linarith [min_le_left ((t : ℝ) - lo y) (hi y - t)]
      · linarith [min_le_right ((t : ℝ) - lo y) (hi y - t)]
    choose y n hyn using key
    obtain ⟨F, hcov⟩ := isCompact_Icc.elim_finite_subcover
      (fun t : Icc (p : ℝ) q => Ioo (lo (y t) + 1 / ((n t : ℝ) + 1)) (hi (y t) - 1 / ((n t : ℝ) + 1)))
      (fun _ => isOpen_Ioo) (fun t ht => mem_iUnion.2 ⟨⟨t, ht⟩, (hyn ⟨t, ht⟩).2⟩)
    set M := F.sup n
    refine ⟨F.card, fun k => y (F.equivFin.symm k).1, fun k => (hyn _).1, M, fun t ht => ?_⟩
    have ht' : (t : ℝ) ∈ Icc (p : ℝ) q := ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
    obtain ⟨u, hu, htu⟩ := mem_iUnion₂.1 (hcov ht')
    refine ⟨F.equivFin ⟨u, hu⟩, ?_⟩
    have e : (F.equivFin.symm (F.equivFin ⟨u, hu⟩)).1 = u := by rw [Equiv.symm_apply_apply]
    dsimp only
    rw [e]
    have hle : (1 : ℝ) / (M + 1) ≤ 1 / (n u + 1) := Nat.one_div_le_one_div (Finset.le_sup (f := n) hu)
    exact ⟨by linarith [htu.1], by linarith [htu.2]⟩
  · rintro ⟨N, ys, hE, hm⟩
    obtain ⟨n, hn⟩ := margin_sub lo hi hpq hm
    refine hn.trans (iUnion_subset fun k => ?_)
    have h0 : (0 : ℝ) < 1 / (n + 1) := Nat.one_div_pos_of_nat
    refine Subset.trans (fun t ht => ?_) (subset_biUnion_of_mem (u := fun y => Ioo (lo y) (hi y)) (hE k))
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

variable [StandardBorelSpace Y] (μ : Measure X) [SFinite μ]

theorem nullMeasurableSet_sub (hE : MeasurableSet E) (hlo : Measurable lo) (hhi : Measurable hi) {p q : ℚ}
    (hpq : p ≤ q) : NullMeasurableSet {x | Icc (p : ℝ) q ⊆ covered E lo hi x} μ := by
  have e : {x | Icc (p : ℝ) q ⊆ covered E lo hi x} =
      ⋃ N, {x | ∃ ys : Fin N → Y, (x, ys) ∈ {w : X × (Fin N → Y) | (∀ k, (w.1, w.2 k) ∈ E) ∧ Margin lo hi p q w.2}} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    exact sub_iff_margin E lo hi hpq
  rw [e]
  refine NullMeasurableSet.iUnion fun N => nullMeasurableSet_proj μ ?_
  refine MeasurableSet.inter ?_ (measurable_snd (measurableSet_margin lo hi p q hlo hhi))
  have e2 : {w : X × (Fin N → Y) | ∀ k, (w.1, w.2 k) ∈ E} = ⋂ k, (fun w : X × (Fin N → Y) => (w.1, w.2 k)) ⁻¹' E := by
    ext w; simp
  change MeasurableSet {w : X × (Fin N → Y) | ∀ k, (w.1, w.2 k) ∈ E}
  rw [e2]
  exact MeasurableSet.iInter fun k => (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) hE

/-- The value on a fixed Borel set is measurable up to null sets. -/
theorem aemeasurable_apply (hE : MeasurableSet E) (hlo : Measurable lo) (hhi : Measurable hi)
    (κ : Kernel (X × Y) ℝ) [IsSFiniteKernel κ] (ν : X → Measure ℝ)
    (h0 : ∀ᵐ x ∂μ, ν x (covered E lo hi x)ᶜ = 0)
    (hκ : ∀ᵐ x ∂μ, ∀ y, (x, y) ∈ E → κ (x, y) = (ν x).restrict (Ioo (lo y) (hi y)))
    {B : Set ℝ} (hB : MeasurableSet B) : AEMeasurable (fun x => ν x B) μ := by
  set S : Y → Set ℝ := fun y => Ioo (lo y) (hi y) with hSdef
  set A : (N : ℕ) → (Fin N → Y) → Fin N → Set ℝ := fun N ys k =>
    (B ∩ S (ys k)) \ ⋃ j : Fin N, ⋃ _ : j < k, S (ys j) with hAdef
  set Φ : (N : ℕ) → X × (Fin N → Y) → ℝ≥0∞ := fun N w => ∑ k, κ (w.1, w.2 k) (A N w.2 k) with hΦdef
  set f : X → ℝ≥0∞ := fun x => ⨆ N, ⨆ ys : Fin N → Y, ⨆ _ : ∀ k, (x, ys k) ∈ E, Φ N (x, ys) with hfdef
  have hAm : ∀ N ys k, MeasurableSet (A N ys k) := fun N ys k =>
    (hB.inter measurableSet_Ioo).diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Ioo)
  have hΦ : ∀ N, Measurable (Φ N) := by
    intro N
    refine Finset.measurable_sum _ fun k _ => ?_
    set g : X × (Fin N → Y) → X × Y := fun w => (w.1, w.2 k)
    have hg : Measurable g := measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    have hT : MeasurableSet {z : (X × (Fin N → Y)) × ℝ | z.2 ∈ A N z.1.2 k} := by
      have hS : ∀ j : Fin N, MeasurableSet {z : (X × (Fin N → Y)) × ℝ | z.2 ∈ S (z.1.2 j)} := fun j => by
        have hj : Measurable fun z : (X × (Fin N → Y)) × ℝ => z.1.2 j :=
          (measurable_pi_apply j).comp (measurable_snd.comp measurable_fst)
        exact (measurableSet_lt (hlo.comp hj) measurable_snd).inter (measurableSet_lt measurable_snd (hhi.comp hj))
      have e : {z : (X × (Fin N → Y)) × ℝ | z.2 ∈ A N z.1.2 k} =
          (Prod.snd ⁻¹' B ∩ {z | z.2 ∈ S (z.1.2 k)}) \
            ⋃ j : Fin N, ⋃ _ : j < k, {z | z.2 ∈ S (z.1.2 j)} := by
        ext z
        simp [hAdef]
      rw [e]
      exact ((measurable_snd hB).inter (hS k)).diff
        (MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hS j)
    have := Kernel.measurable_kernel_prodMk_left (κ := κ.comap g hg) hT
    exact this
  have hf : ∀ᵐ x ∂μ, ν x B = f x := by
    filter_upwards [h0, hκ] with x hx0 hxκ
    have hΦx : ∀ (N : ℕ) (ys : Fin N → Y), (∀ k, (x, ys k) ∈ E) → Φ N (x, ys) = ν x (B ∩ ⋃ k, S (ys k)) := by
      intro N ys hys
      have h1 : ∀ k, κ (x, ys k) (A N ys k) = ν x (A N ys k) := fun k => by
        rw [hxκ _ (hys k), Measure.restrict_apply (hAm N ys k)]
        congr 1
        exact inter_eq_left.2 (diff_subset.trans inter_subset_right)
      have h2 : ⋃ k, A N ys k = B ∩ ⋃ k, S (ys k) := by
        ext t
        simp only [hAdef, mem_iUnion, Set.mem_sdiff, mem_inter_iff, not_exists]
        constructor
        · rintro ⟨k, ⟨htB, htS⟩, -⟩
          exact ⟨htB, k, htS⟩
        · rintro ⟨htB, hk⟩
          have hne : (Finset.univ.filter fun k => t ∈ S (ys k)).Nonempty := by
            obtain ⟨k, hk⟩ := hk
            exact ⟨k, by simpa using hk⟩
          refine ⟨(Finset.univ.filter fun k => t ∈ S (ys k)).min' hne,
            ⟨htB, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2⟩, fun j hj htj => ?_⟩
          exact absurd (Finset.min'_le _ j (by simpa using htj)) (not_le.2 hj)
      have h3 : Pairwise (Function.onFun Disjoint (A N ys)) := by
        have : ∀ i j : Fin N, i < j → Disjoint (A N ys i) (A N ys j) := fun i j hij => by
          refine disjoint_left.2 fun t hi hj => hj.2 ?_
          exact mem_iUnion₂.2 ⟨i, hij, hi.1.2⟩
        intro i j hij
        rcases lt_or_gt_of_ne hij with h | h
        exacts [this i j h, (this j i h).symm]
      change ∑ k, κ (x, ys k) (A N ys k) = _
      rw [Finset.sum_congr rfl fun k _ => h1 k, ← h2, measure_iUnion h3 (hAm N ys), tsum_fintype]
    have hcov : ν x B = ν x (B ∩ covered E lo hi x) := (measure_inter_conull hx0).symm
    refine le_antisymm ?_ ?_
    · rw [hcov]
      obtain ⟨T, hT, hTu⟩ := TopologicalSpace.isOpen_iUnion_countable
        (fun y : {y // (x, y) ∈ E} => S y.1) fun _ => isOpen_Ioo
      have hc : covered E lo hi x = ⋃ y ∈ T, S y.1 := by
        rw [hTu]
        ext t
        simp [covered, hSdef]
      rcases T.eq_empty_or_nonempty with rfl | hne
      · rw [hc]
        simp
      obtain ⟨e, rfl⟩ := hT.exists_eq_range hne
      have hmono : Monotone fun N => B ∩ ⋃ k : Fin N, S (e k).1 := by
        intro a b hab
        refine inter_subset_inter_right _ (iUnion_subset fun k => ?_)
        exact subset_iUnion (fun k : Fin b => S (e k).1) (Fin.castLE hab k)
      have hU : B ∩ covered E lo hi x = ⋃ N, B ∩ ⋃ k : Fin N, S (e k).1 := by
        rw [hc, biUnion_range, ← inter_iUnion]
        congr 1
        refine Subset.antisymm (iUnion_subset fun n => ?_) (iUnion_subset fun N => iUnion_subset fun k => ?_)
        · exact subset_iUnion_of_subset (n + 1)
            (subset_iUnion (fun k : Fin (n + 1) => S (e k).1) ⟨n, Nat.lt_succ_self n⟩)
        · exact subset_iUnion (fun n => S (e n).1) k.1
      rw [hU, hmono.measure_iUnion]
      refine iSup_le fun N => ?_
      rw [← hΦx N (fun k => (e k).1) fun k => (e k).2]
      exact le_iSup_of_le N (le_iSup_of_le (fun k => (e k).1) (le_iSup_of_le (fun k => (e k).2) le_rfl))
    · refine iSup_le fun N => iSup_le fun ys => iSup_le fun hys => ?_
      rw [hΦx N ys hys]
      exact measure_mono inter_subset_left
  have hfm : NullMeasurable f μ := by
    refine @measurable_of_Ioi ℝ≥0∞ (NullMeasurableSpace X μ) _ _ _ _ _ _ _ f fun c => ?_
    have e : f ⁻¹' Ioi c = ⋃ N, {x | ∃ ys : Fin N → Y,
        (x, ys) ∈ {w : X × (Fin N → Y) | (∀ k, (w.1, w.2 k) ∈ E) ∧ c < Φ N w}} := by
      ext x
      simp only [mem_preimage, mem_Ioi, hfdef, lt_iSup_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    change NullMeasurableSet (f ⁻¹' Ioi c) μ
    rw [e]
    refine NullMeasurableSet.iUnion fun N => nullMeasurableSet_proj μ ?_
    refine MeasurableSet.inter ?_ (measurableSet_lt measurable_const (hΦ N))
    have e2 : {w : X × (Fin N → Y) | ∀ k, (w.1, w.2 k) ∈ E} =
        ⋂ k, (fun w : X × (Fin N → Y) => (w.1, w.2 k)) ⁻¹' E := by
      ext w; simp
    change MeasurableSet {w : X × (Fin N → Y) | ∀ k, (w.1, w.2 k) ∈ E}
    rw [e2]
    exact MeasurableSet.iInter fun k => (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) hE
  exact hfm.aemeasurable.congr (hf.mono fun x hx => hx.symm)

/-- **A measure read on a measurable family of open intervals is measurable up to null sets.** -/
theorem aemeasurable_of_cover (hE : MeasurableSet E) (hlo : Measurable lo) (hhi : Measurable hi)
    (κ : Kernel (X × Y) ℝ) [IsSFiniteKernel κ] (ν : X → Measure ℝ)
    (h0 : ∀ᵐ x ∂μ, ν x (covered E lo hi x)ᶜ = 0)
    (hκ : ∀ᵐ x ∂μ, ∀ y, (x, y) ∈ E → κ (x, y) = (ν x).restrict (Ioo (lo y) (hi y)))
    (hfin : ∀ᵐ x ∂μ, ∀ y, (x, y) ∈ E → ∀ K ⊆ Ioo (lo y) (hi y), IsCompact K → ν x K < ⊤) :
    AEMeasurable ν μ := by
  have : Nonempty {r : ℚ × ℚ // r.1 ≤ r.2} := ⟨⟨(0, 0), le_rfl⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat {r : ℚ × ℚ // r.1 ≤ r.2}
  set I : ℕ → Set ℝ := fun n => Icc ((e n).1.1 : ℝ) (e n).1.2 with hIdef
  set χ : ℕ → X → Prop := fun n x => I n ⊆ covered E lo hi x with hχdef
  have hχ : ∀ n, NullMeasurableSet {x | χ n x} μ := fun n =>
    nullMeasurableSet_sub E lo hi μ hE hlo hhi (e n).2
  set D : (n : ℕ) → (Fin (n + 1) → Bool) → Set ℝ := fun n s =>
    if s (Fin.last n) = true then I n \ ⋃ j : Fin n, ⋃ _ : s j.castSucc = true, I j else ∅ with hDdef
  set pat : (n : ℕ) → X → Fin (n + 1) → Bool := fun n x j => decide (χ j x) with hpatdef
  have hDm : ∀ n s, MeasurableSet (D n s) := fun n s => by
    simp only [hDdef]
    split_ifs
    · exact measurableSet_Icc.diff (MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => measurableSet_Icc)
    · exact MeasurableSet.empty
  have hρ : ∀ (n : ℕ) (C : Set ℝ), MeasurableSet C → AEMeasurable (fun x => ν x (C ∩ D n (pat n x))) μ := by
    intro n C hC
    have hsum : (fun x => ν x (C ∩ D n (pat n x))) =
        fun x => ∑ s : Fin (n + 1) → Bool, {x | pat n x = s}.indicator (fun x => ν x (C ∩ D n s)) x := by
      funext x
      simp only [indicator_apply, mem_ofPred_eq]
      rw [Finset.sum_ite_eq]
      simp
    rw [hsum]
    refine Finset.aemeasurable_fun_sum _ fun s _ => ?_
    refine AEMeasurable.indicator₀ (aemeasurable_apply E lo hi μ hE hlo hhi κ ν h0 hκ (hC.inter (hDm n s))) ?_
    have e1 : {x | pat n x = s} = ⋂ j : Fin (n + 1), {x | decide (χ j x) = s j} := by
      ext x
      simp [hpatdef, funext_iff]
    rw [e1]
    refine NullMeasurableSet.iInter fun j => ?_
    cases s j
    · have : {x | decide (χ j x) = false} = {x | χ j x}ᶜ := by ext x; simp
      rw [this]; exact (hχ j).compl
    · have : {x | decide (χ j x) = true} = {x | χ j x} := by ext x; simp
      rw [this]; exact hχ j
  set C : Option ℚ → Set ℝ := fun o => o.elim univ fun r => Iic (r : ℝ) with hCdef
  have hCm : ∀ o, MeasurableSet (C o) := fun o => by
    cases o
    exacts [MeasurableSet.univ, measurableSet_Iic]
  have hv : ∀ (n : ℕ) (o : Option ℚ), AEMeasurable (fun x => ν x (C o ∩ D n (pat n x))) μ := fun n o =>
    hρ n _ (hCm o)
  have hall : ∀ᵐ x ∂μ, (ν x (covered E lo hi x)ᶜ = 0 ∧
      (∀ y, (x, y) ∈ E → ∀ K ⊆ Ioo (lo y) (hi y), IsCompact K → ν x K < ⊤)) ∧
      ∀ p : ℕ × Option ℚ, ν x (C p.2 ∩ D p.1 (pat p.1 x)) = (hv p.1 p.2).mk _ x := by
    refine (h0.and hfin).and (ae_all_iff.2 fun p => ?_)
    exact (hv p.1 p.2).ae_eq_mk
  obtain ⟨G, hG, hGm, hG1⟩ : ∃ G : Set X, (∀ x ∈ G, (ν x (covered E lo hi x)ᶜ = 0 ∧
      (∀ y, (x, y) ∈ E → ∀ K ⊆ Ioo (lo y) (hi y), IsCompact K → ν x K < ⊤)) ∧
      ∀ p : ℕ × Option ℚ, ν x (C p.2 ∩ D p.1 (pat p.1 x)) = (hv p.1 p.2).mk _ x) ∧
      MeasurableSet G ∧ ∀ᵐ x ∂μ, x ∈ G := by
    obtain ⟨t, ht, htm, htz⟩ := exists_measurable_superset_of_null (ae_iff.1 hall)
    refine ⟨tᶜ, fun x hx => ?_, htm.compl, ?_⟩
    · by_contra h
      exact hx (ht h)
    · exact measure_eq_zero_iff_ae_notMem.1 htz
  have hfinI : ∀ x ∈ G, ∀ n, χ n x → ν x (I n) < ⊤ := by
    intro x hx n hn
    obtain ⟨N, ys, hys, hm⟩ := (sub_iff_margin E lo hi (e n).2).1 hn
    obtain ⟨k0, hk0⟩ := margin_sub lo hi (e n).2 hm
    have h0' : (0 : ℝ) < 1 / (k0 + 1) := Nat.one_div_pos_of_nat
    have hsub : I n ⊆ ⋃ k, I n ∩ Icc (lo (ys k) + 1 / (k0 + 1)) (hi (ys k) - 1 / (k0 + 1)) := by
      intro t ht
      obtain ⟨k, hk⟩ := mem_iUnion.1 (hk0 ht)
      exact mem_iUnion.2 ⟨k, ht, hk⟩
    refine (measure_mono hsub).trans_lt ((measure_iUnion_fintype_le _ _).trans_lt ?_)
    refine ENNReal.sum_lt_top.2 fun k _ => ?_
    refine (hG x hx).1.2 _ (hys k) _ (fun t ht => ?_) (isCompact_Icc.inter_right isClosed_Icc)
    exact ⟨by linarith [ht.2.1], by linarith [ht.2.2]⟩
  set ρ : ℕ → X → Measure ℝ := fun n x => if x ∈ G then (ν x).restrict (D n (pat n x)) else 0 with hρdef
  have hρfin : ∀ n x, IsFiniteMeasure (ρ n x) := by
    intro n x
    simp only [hρdef]
    split_ifs with hx
    · refine ⟨?_⟩
      rw [Measure.restrict_apply_univ]
      simp only [hDdef]
      split_ifs with hs
      · have hn : χ n x := by simpa [hpatdef] using hs
        exact (measure_mono diff_subset).trans_lt (hfinI x hx n hn)
      · simp
    · infer_instance
  have hρm : ∀ n, Measurable (ρ n) := by
    intro n
    have hval : ∀ o : Option ℚ, Measurable fun x => ρ n x (C o) := by
      intro o
      have e1 : (fun x => ρ n x (C o)) = G.indicator ((hv n o).mk _) := by
        funext x
        by_cases hx : x ∈ G
        · rw [indicator_of_mem hx, hρdef]
          simp only [if_pos hx]
          rw [Measure.restrict_apply (hCm o)]
          exact (hG x hx).2 (n, o)
        · rw [indicator_of_notMem hx, hρdef]
          simp only [if_neg hx]
          rfl
      rw [e1]
      exact (hv n o).measurable_mk.indicator hGm
    have := hρfin n
    refine Measurable.measure_of_isPiSystem (S := range fun r : ℚ => Iic (r : ℝ)) ?_ ?_ ?_ (hval none)
    · rw [BorelSpace.measurable_eq (α := ℝ), Real.borel_eq_generateFrom_Iic_rat]
      congr 1
      ext s
      simp [eq_comm]
    · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ -
      exact ⟨min a b, by simp [Iic_inter_Iic]⟩
    · rintro _ ⟨r, rfl⟩
      exact hval (some r)
  refine ⟨fun x => Measure.sum fun n => ρ n x, ?_, ?_⟩
  · refine Measure.measurable_of_measurable_coe _ fun B hB => ?_
    simp only [Measure.sum_apply _ hB]
    exact Measurable.ennreal_tsum fun n => (Measure.measurable_coe hB).comp (hρm n)
  · filter_upwards [hG1] with x hx
    have hsets : ∀ n, D n (pat n x) = disjointed (fun n => if χ n x then I n else ∅) n := by
      intro n
      rw [disjointed_eq_inter_compl]
      ext t
      simp only [hDdef, hpatdef, Fin.val_last, Fin.val_castSucc, decide_eq_true_eq]
      by_cases hn : χ n x
      · rw [if_pos hn]
        simp only [hn, if_true, Set.mem_sdiff, mem_inter_iff, mem_iInter, mem_compl_iff, mem_iUnion, not_exists]
        refine and_congr_right fun _ => ⟨fun h j hj hm => ?_, fun h j hj hm => ?_⟩
        · by_cases hc : χ j x
          · rw [if_pos hc] at hm
            exact h ⟨j, hj⟩ hc hm
          · rw [if_neg hc] at hm
            exact hm
        · exact h j.1 j.2 (by rw [if_pos hj]; exact hm)
      · rw [if_neg hn]
        simp [hn]
    have hunion : ⋃ n, D n (pat n x) = covered E lo hi x := by
      rw [iUnion_congr hsets, iUnion_disjointed]
      refine Subset.antisymm (iUnion_subset fun n => ?_) fun t ht => ?_
      · split_ifs with h
        exacts [h, empty_subset _]
      · obtain ⟨a, b, htab, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 ((isOpen_covered E lo hi x).mem_nhds ht)
        obtain ⟨p, hap, hpt⟩ := exists_rat_btwn htab.1
        obtain ⟨q, htq, hqb⟩ := exists_rat_btwn htab.2
        have hpq : p ≤ q := by exact_mod_cast (hpt.trans htq).le
        obtain ⟨n, hn⟩ := he ⟨(p, q), hpq⟩
        have hIn : I n = Icc (p : ℝ) q := by simp [hIdef, hn]
        have hc : χ n x := by
          change I n ⊆ _
          rw [hIn]
          exact (Icc_subset_Ioo hap hqb).trans hab
        refine mem_iUnion.2 ⟨n, ?_⟩
        rw [if_pos hc, hIn]
        exact ⟨hpt.le, htq.le⟩
    have hdis : Pairwise (Function.onFun Disjoint fun n => D n (pat n x)) := by
      intro i j hij
      change Disjoint (D i (pat i x)) (D j (pat j x))
      rw [hsets i, hsets j]
      exact disjoint_disjointed _ hij
    have e1 : (fun n => ρ n x) = fun n => (ν x).restrict (D n (pat n x)) := by
      funext n
      simp only [hρdef, if_pos hx]
    change ν x = Measure.sum fun n => ρ n x
    rw [e1, ← Measure.restrict_iUnion hdis fun n => hDm n _, hunion]
    exact (Measure.restrict_eq_self_of_ae_mem (ae_iff.2 (hG x hx).1.1)).symm

end Cover

end MoT.Pf.S18_N7m
